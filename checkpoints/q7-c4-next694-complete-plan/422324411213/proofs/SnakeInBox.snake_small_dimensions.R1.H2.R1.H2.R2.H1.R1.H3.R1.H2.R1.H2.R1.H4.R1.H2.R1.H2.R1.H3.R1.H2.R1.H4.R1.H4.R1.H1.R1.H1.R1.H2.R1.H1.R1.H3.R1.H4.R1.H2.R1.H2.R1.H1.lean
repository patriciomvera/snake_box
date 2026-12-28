import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s2441914 : Store4 := (node (node (node (node (node (lf 286739) (lf 4765294659) (lf 1080995317913796814) (lf 138555109113976)) (node (lf 2214830107) (lf 6375989319) (lf 3260685) (lf 2214830107)) (node (lf 129204361715875) (lf 68725718605901) (lf 3342687) (lf 129204361715875)) (node (lf 11437233557518980268054) (lf 195719646969892) (lf 117659824472116) (lf 11437233557518980268054))) (node (node (lf 1433759) (lf 112163609419970) (lf 203416228479026) (lf 1433759)) (node (lf 6375612447) (lf 6107603027) (lf 3195163) (lf 6375612447)) (node (lf 15906218149) (lf 139103322218709) (lf 3375473) (lf 15906218149)) (node (lf 16711622837) (lf 136905372803273) (lf 138550679928886) (lf 16711622837))) (node (node (lf 12147925139) (lf 1035941177416278210) (lf 2072701) (lf 12147925139)) (node (lf 6509830175) (lf 6376054855) (lf 3309873) (lf 6509830175)) (node (lf 11745452199) (lf 105784551419033653416149022) (lf 3539321) (lf 11745452199)) (node (lf 8389107757) (lf 7315742765) (lf 136352864600136) (lf 8389107757))) (node (node (lf 963870386419851410) (lf 5167996997) (lf 141304157634784) (lf 963870386419851410)) (node (lf 99517413499043) (lf 8120868937) (lf 3547567) (lf 99517413499043)) (node (lf 3691405347) (lf 141302345490653) (lf 1490998) (lf 3691405347)) (node (lf 516127) (lf 62129856929895) (lf 138552827412566) (lf 516127)))) (node (node (node (lf 1597603) (lf 13356277955) (lf 1657386792662171728) (lf 1597603)) (node (lf 6241624093) (lf 16040714443) (lf 3211535) (lf 6241624093)) (node (lf 4094009387) (lf 68725987057741) (lf 3424613) (lf 4094009387)) (node (lf 101717107859607) (lf 1612349146651181126) (lf 131953475846196) (lf 101717107859607))) (node (node (lf 1812111379) (lf 1630279) (lf 17181909224) (lf 1812111379)) (node (lf 6375596055) (lf 6107586627) (lf 3211553) (lf 6375596055)) (node (lf 3288719403) (lf 9298167940976811278492) (lf 3482023) (lf 3288719403)) (node (lf 11584834534455804051482) (lf 136355549880520) (lf 123157785346106) (lf 11584834534455804051482))) (node (node (lf 14295670933) (lf 5436416069) (lf 141304224522429) (lf 14295670933)) (node (lf 15100813469) (lf 14899929238) (lf 3359031) (lf 15100813469)) (node (lf 16040452263) (lf 123710025162959) (lf 3391869) (lf 16040452263)) (node (lf 103916399665309) (lf 68727060930637) (lf 123159530176596) (lf 103916399665309))) (node (node (lf 87970997764232) (lf 6241755205) (lf 3187075) (lf 87970997764232)) (node (lf 56628540137507) (lf 52232909905947) (lf 3342663) (lf 56628540137507)) (node (lf 29140480991253) (lf 1153045214564941984) (lf 1753174) (lf 29140480991253)) (node (lf 4228309039) (lf 7584210991) (lf 131956428636256) (lf 4228309039)))) (node (node (node (lf 147339658756124) (lf 5704818755) (lf 132507057856721) (lf 147339658756124)) (node (lf 10805813397) (lf 8781650092566125297862) (lf 3326223) (lf 10805813397)) (node (lf 7315267629) (lf 105180088500219139439820828) (lf 3424615) (lf 7315267629)) (node (lf 104465886920854) (lf 128108608413863) (lf 109963377180726) (lf 104465886920854))) (node (node (lf 10403094675) (lf 12027664488512367419458) (lf 140754200363192) (lf 10403094675)) (node (lf 12819112095) (lf 6241820741) (lf 3309861) (lf 12819112095)) (node (lf 4228243499) (lf 6510338135) (lf 3506547) (lf 4228243499)) (node (lf 4094124085) (lf 13355938164705535475786) (lf 136351925076026) (lf 4094124085))) (node (node (lf 47832446984211) (lf 128107132035269) (lf 25636356158) (lf 47832446984211)) (node (lf 2886000675) (lf 6510272597) (lf 3359035) (lf 2886000675)) (node (lf 7583703087) (lf 1008928926708908190) (lf 3539325) (lf 7583703087)) (node (lf 1135011022429913260) (lf 110016824881924623630434348) (lf 136353669906516) (lf 1135011022429913260))) (node (node (lf 101165808386184) (lf 14832738507) (lf 3350935) (lf 101165808386184)) (node (lf 127005338427555) (lf 14832853147) (lf 3178833) (lf 127005338427555)) (node (lf 103366442524836) (lf 843875) (lf 1917034) (lf 103366442524836)) (node (lf 105015844192430) (lf 7449927759) (lf 131956831289446) (lf 105015844192430)))) (node (node (node (lf 13691617436) (lf 11953868503918762827842) (lf 8892402629997261095088) (lf 13691617436)) (node (lf 14832345237) (lf 132506252353737) (lf 3162391) (lf 14832345237)) (node (lf 12684992683) (lf 121510733455565) (lf 3457387) (lf 12684992683)) (node (lf 8120639541) (lf 130857387475110) (lf 126456051843126) (lf 8120639541))) (node (node (lf 46732801122323) (lf 127008023060679) (lf 1925339) (lf 46732801122323)) (node (lf 12819095703) (lf 14765695124) (lf 3162411) (lf 12819095703)) (node (lf 7449600047) (lf 6376087631) (lf 3408249) (lf 7449600047)) (node (lf 68723570860085) (lf 7584194667) (lf 123158724870216) (lf 68723570860085))) (node (node (lf 14429708439) (lf 12175256455500821782594) (lf 141304224751841) (lf 14429708439)) (node (lf 1351717) (lf 8120967255) (lf 3375425) (lf 1351717)) (node (lf 16107577516) (lf 6510338141) (lf 3441023) (lf 16107577516)) (node (lf 4228341815) (lf 139104396091565) (lf 126458199326806) (lf 4228341815))) (node (node (lf 10404368998033204142098) (lf 6376005711) (lf 3383707) (lf 10404368998033204142098)) (node (lf 126455515504802) (lf 53332555817045) (lf 3359067) (lf 126455515504802)) (node (lf 846777897163456660) (lf 7181492323) (lf 100067638165556) (lf 846777897163456660)) (node (lf 1441185969646010400) (lf 132507192058063) (lf 136355146301546) (lf 1441185969646010400))))) (node (node (node (node (lf 141841429446674) (lf 5033730115) (lf 1080995317913796782) (lf 141841429446674)) (node (lf 1946378261) (lf 7449862223) (lf 3293453) (lf 1946378261)) (node (lf 1053944578930204834) (lf 68725718605853) (lf 3514795) (lf 1053944578930204834)) (node (lf 11437260579666835849238) (lf 1603340847549022244) (lf 123157382692916) (lf 11437260579666835849238))) (node (node (lf 1695903) (lf 116561655931074) (lf 2039929) (lf 1695903)) (node (lf 2080595991) (lf 5704933443) (lf 3244315) (lf 2080595991)) (node (lf 15906349229) (lf 123709890928797) (lf 3408241) (lf 15906349229)) (node (lf 136351858475188) (lf 136355549880550) (lf 109963645616186) (lf 136351858475188))) (node (node (lf 14295408787) (lf 1646665) (lf 208915598770268) (lf 14295408787)) (node (lf 6509830173) (lf 6376054807) (lf 3375413) (lf 6509830173)) (node (lf 12819226795) (lf 123710025195735) (lf 3187075) (lf 12819226795)) (node (lf 8389107741) (lf 8389533805) (lf 138551887888456) (lf 8389107741))) (node (node (lf 10805764245) (lf 6241755211) (lf 141304157569248) (lf 10805764245)) (node (lf 11544076450) (lf 8120967241) (lf 3490115) (lf 11544076450)) (node (lf 3959840803) (lf 141302345474209) (lf 1523770) (lf 3959840803)) (node (lf 4228341815) (lf 7584211051) (lf 123159932829786) (lf 4228341815)))) (node (node (node (lf 13020446866) (lf 13624713411) (lf 1657386792662171696) (lf 13020446866)) (node (lf 10805813403) (lf 14966972615) (lf 3244303) (lf 10805813403)) (node (lf 7315234859) (lf 68725987057693) (lf 3457381) (lf 7315234859)) (node (lf 104465954168998) (lf 1612349146651181094) (lf 136351522422836) (lf 104465954168998))) (node (node (lf 1812127763) (lf 56629748359235) (lf 140754200363192) (lf 1812127763)) (node (lf 6375858207) (lf 6107586579) (lf 3277089) (lf 6375858207)) (node (lf 4228259887) (lf 9298167940976408625308) (lf 3359091) (lf 4228259887)) (node (lf 11584834533905444192282) (lf 1925227) (lf 126456320278586) (lf 11584834533905444192282))) (node (node (lf 117110136348821) (lf 128106595147973) (lf 1153060608667254972) (lf 117110136348821)) (node (lf 123156108132508) (lf 14430027926) (lf 3408183) (lf 123156108132508)) (node (lf 16040583343) (lf 123710025162911) (lf 3416479) (lf 16040583343)) (node (lf 139100905971885) (lf 68727060930605) (lf 126458065109076) (lf 139100905971885))) (node (node (lf 101165808402580) (lf 7315628109) (lf 3195139) (lf 101165808402580)) (node (lf 56628540203047) (lf 12765570287955625001034) (lf 3162443) (lf 56628540203047)) (node (lf 11363464596172608782372) (lf 9445746397716005126304) (lf 1785946) (lf 11363464596172608782372)) (node (lf 4228309023) (lf 7449960551) (lf 136354475212896) (lf 4228309023)))) (node (node (node (lf 1417373) (lf 5167980613) (lf 141303419314385) (lf 1417373)) (node (lf 12684894365) (lf 62128917192781) (lf 3178773) (lf 12684894365)) (node (lf 4094009381) (lf 123709890978005) (lf 3457383) (lf 4094009381)) (node (lf 1515577) (lf 130857454854342) (lf 116560447045686) (lf 1515577))) (node (node (lf 10403111059) (lf 127007083520195) (lf 2072811) (lf 10403111059)) (node (lf 14966595743) (lf 12544200348022960848916) (lf 3326245) (lf 14966595743)) (node (lf 7449468971) (lf 6510338127) (lf 3539315) (lf 7449468971)) (node (lf 4094124061) (lf 13355938164705535475754) (lf 138550948364346) (lf 4094124061))) (node (node (lf 1252047977422446610) (lf 128106595131529) (lf 210014103650366) (lf 1252047977422446610)) (node (lf 6644129827) (lf 5839167561) (lf 3391803) (lf 6644129827)) (node (lf 7583703085) (lf 1008928926440472734) (lf 3359103) (lf 7583703085)) (node (lf 1135011022429913244) (lf 132507057873101) (lf 138552693194836) (lf 1135011022429913244))) (node (node (lf 50031738724379) (lf 14027432133) (lf 3449251) (lf 50031738724379)) (node (lf 127005875298467) (lf 14967070923) (lf 3342673) (lf 127005875298467)) (node (lf 103366442524820) (lf 876643) (lf 1966192) (lf 103366442524820)) (node (lf 105015844192414) (lf 7449927727) (lf 136354877866086) (lf 105015844192414)))) (node (node (node (lf 385055) (lf 117111478853827) (lf 9445818464107209818288) (lf 385055)) (node (lf 14832607389) (lf 1008921229322191048) (lf 3211543) (lf 14832607389)) (node (lf 11879686309) (lf 139103053766869) (lf 3178861) (lf 11879686309)) (node (lf 12416639157) (lf 136905372803303) (lf 128655075131446) (lf 12416639157))) (node (node (lf 46732801187861) (lf 127008023044291) (lf 1925307) (lf 46732801187861)) (node (lf 14966579351) (lf 14295793812) (lf 3195179) (lf 14966579351)) (node (lf 11879702695) (lf 6376087583) (lf 3424633) (lf 11879702695)) (node (lf 68723570860077) (lf 62129722712109) (lf 126457259802696) (lf 68723570860077))) (node (node (lf 14429905047) (lf 12175328513094859710530) (lf 141304224686305) (lf 14429905047)) (node (lf 3557072931) (lf 8120885321) (lf 3408193) (lf 3557072931)) (node (lf 3691421747) (lf 53332690051153) (lf 3473791) (lf 3691421747)) (node (lf 516155) (lf 1135039063399416012) (lf 128657222615126) (lf 516155))) (node (node (lf 120407194820755) (lf 7449747535) (lf 3178765) (lf 120407194820755)) (node (lf 126456052375714) (lf 68725987057755) (lf 3391835) (lf 126456052375714)) (node (lf 1499191) (lf 7181459523) (lf 102266661453876) (lf 1499191)) (node (lf 1441185969645944864) (lf 132507192058031) (lf 138554169589866) (lf 1441185969645944864))))) (node (node (node (node (lf 1335443) (lf 6644392003) (lf 1080995317913600174) (lf 1335443)) (node (lf 6241361947) (lf 14966989007) (lf 3326221) (lf 6241361947)) (node (lf 3288703019) (lf 53332555767885) (lf 3375461) (lf 3288703019)) (node (lf 105015777091751) (lf 195720318058532) (lf 126455917625396) (lf 105015777091751))) (node (node (lf 1695919) (lf 116561924366530) (lf 25233924152) (lf 1695919)) (node (lf 4228112411) (lf 5704933395) (lf 3277083) (lf 4228112411)) (node (lf 8707709976289488486564) (lf 139103053717709) (lf 3441009) (lf 8707709976289488486564)) (node (lf 33539064487979) (lf 131957033582792) (lf 116560715481146) (lf 33539064487979))) (node (node (lf 117110136283283) (lf 44535120453701) (lf 208915598770236) (lf 117110136283283)) (node (lf 1297089471455674396) (lf 122609976533143) (lf 3391797) (lf 1297089471455674396)) (node (lf 16040452267) (lf 123710025195727) (lf 3219847) (lf 16040452267)) (node (lf 68723570810909) (lf 7584194637) (lf 117661971955796) (lf 68723570810909))) (node (node (lf 12416376981) (lf 5436448837) (lf 141303889133792) (lf 12416376981)) (node (lf 12081004709) (lf 1794139) (lf 3195205) (lf 12081004709)) (node (lf 3959840787) (lf 1153045214564942032) (lf 1638472) (lf 3959840787)) (node (lf 4228341807) (lf 7584211047) (lf 126458870415456) (lf 4228341807)))) (node (node (node (lf 1638537) (lf 13624729795) (lf 141303419363561) (lf 1638537)) (node (lf 10537361557) (lf 16040714439) (lf 3260687) (lf 10537361557)) (node (lf 3288703013) (lf 68725718556749) (lf 3359079) (lf 3288703013)) (node (lf 104465954168982) (lf 1612345298024710182) (lf 138550545711156) (lf 104465954168982))) (node (node (lf 5570224147) (lf 56630151028807) (lf 17181909176) (lf 5570224147)) (node (lf 10805829787) (lf 1744981) (lf 3178789) (lf 10805829787)) (node (lf 7449485359) (lf 1826911) (lf 3391859) (lf 7449485359)) (node (lf 855787295844155546) (lf 59930565173291) (lf 128655343566906) (lf 855787295844155546))) (node (node (lf 954862087519248530) (lf 110514274869385) (lf 25636487262) (lf 954862087519248530)) (node (lf 2617548835) (lf 122060220711062) (lf 3424567) (lf 2617548835)) (node (lf 8781505959783715651750) (lf 122610245099727) (lf 3441021) (lf 8781505959783715651750)) (node (lf 139100905971869) (lf 8389501005) (lf 128657088397396) (lf 139100905971869))) (node (node (lf 101165137297544) (lf 100344827939109294114947140) (lf 3219847) (lf 101165137297544)) (node (lf 1324114368627269666) (lf 12765570287955625000986) (lf 3195211) (lf 1324114368627269666)) (node (lf 11363464596172608782356) (lf 1153045214564843680) (lf 1835104) (lf 11363464596172608782356)) (node (lf 105015911309487) (lf 7449960527) (lf 138553498501216) (lf 105015911309487)))) (node (node (node (lf 1679517) (lf 5704851525) (lf 141303419314353) (lf 1679517)) (node (lf 14832378013) (lf 62128917192777) (lf 3277077) (lf 14832378013)) (node (lf 7315365933) (lf 139103322218715) (lf 3539303) (lf 7315365933)) (node (lf 3825655861) (lf 130857454854310) (lf 117659958689846) (lf 3825655861))) (node (node (lf 84672462880915) (lf 118211393167559) (lf 2072795) (lf 84672462880915)) (node (lf 10671579287) (lf 121510330671253) (lf 3162407) (lf 10671579287)) (node (lf 4228243495) (lf 6510338079) (lf 3252619) (lf 4228243495)) (node (lf 8389107771) (lf 1071986469458493610) (lf 116561655005256) (lf 8389107771))) (node (node (lf 14429642899) (lf 43435877294147) (lf 210014103650366) (lf 14429642899)) (node (lf 11208532131) (lf 8120885333) (lf 3522875) (lf 11208532131)) (node (lf 1369155862660497452) (lf 1004422578034032798) (lf 3383707) (lf 1369155862660497452)) (node (lf 1135011022429847708) (lf 132507057873069) (lf 119861129461846) (lf 1135011022429847708))) (node (node (lf 50031738740763) (lf 14832738501) (lf 3482023) (lf 50031738740763)) (node (lf 127005875364007) (lf 999920078253801626) (lf 3391829) (lf 127005875364007)) (node (lf 101167217803412) (lf 811075) (lf 2031736) (lf 101167217803412)) (node (lf 105015844126878) (lf 110620845065368920025317422) (lf 138553901154406) (lf 105015844126878)))) (node (node (node (lf 647215) (lf 117111747289283) (lf 9445818463007429755056) (lf 647215)) (node (lf 2214846491) (lf 1080978823360118984) (lf 3227927) (lf 2214846491)) (node (lf 12685025453) (lf 121510733455517) (lf 3285391) (lf 12685025453)) (node (lf 136901614297269) (lf 132506789404873) (lf 131953610063926) (lf 136901614297269))) (node (node (lf 1243022086335799314) (lf 127008023109831) (lf 1794235) (lf 1243022086335799314)) (node (lf 14966841503) (lf 120960574849172) (lf 3309867) (lf 14966841503)) (node (lf 12819243183) (lf 6376054863) (lf 3449251) (lf 12819243183)) (node (lf 68723570860061) (lf 8389501035) (lf 128656283091016) (lf 68723570860061))) (node (node (lf 118209782145171) (lf 981897982156300482) (lf 141303956250849) (lf 118209782145171)) (node (lf 3557138469) (lf 6510256201) (lf 3440961) (lf 3557138469)) (node (lf 3959857203) (lf 53332690051105) (lf 3539327) (lf 3959857203)) (node (lf 516151) (lf 1135039063399415980) (lf 131955757547606) (lf 516151))) (node (node (lf 837756402579759250) (lf 5302214727) (lf 3195149) (lf 837756402579759250)) (node (lf 58827831861283) (lf 53332555816989) (lf 3277149) (lf 58827831861283)) (node (lf 11437260579666835947558) (lf 195720318304324) (lf 109963242962996) (lf 11437260579666835947558)) (node (lf 1441185969377509408) (lf 131407411994831) (lf 136355548954736) (lf 1441185969377509408))))) (node (node (node (node (lf 1597587) (lf 97322144410151951708749891) (lf 1974385) (lf 1597587)) (node (lf 6241394717) (lf 13893198023) (lf 3162383) (lf 6241394717)) (node (lf 3020251173) (lf 68725987057749) (lf 3391845) (lf 3020251173)) (node (lf 105015777091735) (lf 1892455) (lf 128654940913716) (lf 105015777091735))) (node (node (lf 13825851550) (lf 116561924391109) (lf 141303956185273) (lf 13825851550)) (node (lf 6375596059) (lf 6107619411) (lf 3178785) (lf 6375596059)) (node (lf 1433647) (lf 139103053717661) (lf 3457393) (lf 1433647)) (node (lf 11584834534455804051498) (lf 136355080093896) (lf 117660227125306) (lf 11584834534455804051498))) (node (node (lf 14295474325) (lf 5436416071) (lf 208915598639164) (lf 14295474325)) (node (lf 15100813471) (lf 14899929286) (lf 3424565) (lf 15100813471)) (node (lf 12819226791) (lf 123710025195679) (lf 3375485) (lf 12819226791)) (node (lf 103916399665325) (lf 7584194605) (lf 119860995244116) (lf 103916399665325))) (node (node (lf 12416458901) (lf 6241787981) (lf 3162371) (lf 12416458901)) (node (lf 1368103) (lf 52233044189211) (lf 3211591) (lf 1368103)) (node (lf 1482805) (lf 1013431976714698912) (lf 1736788) (lf 1482805)) (node (lf 4228341791) (lf 7584211023) (lf 128657893703776) (lf 4228341791)))) (node (node (node (lf 630813) (lf 1613893) (lf 141303419347177) (lf 630813)) (node (lf 12684861595) (lf 16040845519) (lf 3293455) (lf 12684861595)) (node (lf 4094042157) (lf 68725718556701) (lf 3408231) (lf 4094042157)) (node (lf 101167352037526) (lf 131407277777063) (lf 102266795671606) (lf 101167352037526))) (node (node (lf 10134659219) (lf 56630687899719) (lf 16712007864) (lf 10134659219)) (node (lf 10805829783) (lf 51132995624981) (lf 3227941) (lf 10805829783)) (node (lf 3154468903) (lf 6510338139) (lf 3424627) (lf 3154468903)) (node (lf 1548349) (lf 61030076801067) (lf 131953878499386) (lf 1548349))) (node (node (lf 1237015) (lf 128106595147913) (lf 25636487230) (lf 1237015)) (node (lf 2885984291) (lf 122060220711062) (lf 3522871) (lf 2885984291)) (node (lf 1450033) (lf 122610245099679) (lf 3473789) (lf 1450033)) (node (lf 851282596235411612) (lf 8389500973) (lf 131955623329876) (lf 851282596235411612))) (node (node (lf 101165808402568) (lf 13758980293) (lf 3227907) (lf 101165808402568)) (node (lf 100617059360931) (lf 14967087323) (lf 3391821) (lf 100617059360931)) (node (lf 11363464594523139899412) (lf 1153045214430625952) (lf 1884262) (lf 11363464594523139899412)) (node (lf 105015911309471) (lf 7449960495) (lf 128658296356966) (lf 105015911309471)))) (node (node (node (lf 1679533) (lf 5704884293) (lf 9445818464107210014928) (lf 1679533)) (node (lf 12684861589) (lf 12396644407632502292552) (lf 3293461) (lf 12684861589)) (node (lf 11879686315) (lf 123709890977949) (lf 3391851) (lf 11879686315)) (node (lf 8120639543) (lf 127558852591782) (lf 123157516910646) (lf 8120639543))) (node (node (lf 1220629) (lf 127007486189767) (lf 2072763) (lf 1220629)) (node (lf 12819095707) (lf 14765695172) (lf 3227943) (lf 12819095707)) (node (lf 7449468967) (lf 6376087639) (lf 3375481) (lf 7449468967)) (node (lf 33539064504349) (lf 1941613) (lf 117661166649416) (lf 33539064504349))) (node (node (lf 12282224791) (lf 58829979607107) (lf 141304224751857) (lf 12282224791)) (node (lf 93469629776035) (lf 6510272585) (lf 3350935) (lf 93469629776035)) (node (lf 11879694508) (lf 1843297) (lf 3408255) (lf 11879694508)) (node (lf 1564735) (lf 139104396091597) (lf 123159664394326) (lf 1564735))) (node (node (lf 50031738707987) (lf 5436465227) (lf 3547567) (lf 50031738707987)) (node (lf 100067236438178) (lf 1810525) (lf 3424597) (lf 100067236438178)) (node (lf 103366241058964) (lf 811043) (lf 2064508) (lf 103366241058964)) (node (lf 1441185969646010416) (lf 132507192090855) (lf 131957099724906) (lf 1441185969646010416)))) (node (node (node (lf 148439304618014) (lf 117111747322053) (lf 811059) (lf 148439304618014)) (node (lf 4228128799) (lf 5839167571) (lf 3277079) (lf 4228128799)) (node (lf 12684992677) (lf 123709890928845) (lf 3309935) (lf 12684992677)) (node (lf 16711622839) (lf 136904835915977) (lf 136351656640566) (lf 16711622839))) (node (node (lf 1243039678521843730) (lf 963883583378350274) (lf 138554170359994) (lf 1243039678521843730)) (node (lf 1318945) (lf 1761367) (lf 3260721) (lf 1318945)) (node (lf 16040468655) (lf 6376054815) (lf 3473785) (lf 16040468655)) (node (lf 8389107765) (lf 7315742797) (lf 131954818023496) (lf 8389107765))) (node (node (lf 118209782210711) (lf 1053955576194228418) (lf 141304157634800) (lf 118209782210711)) (node (lf 1315079681447600162) (lf 8120967253) (lf 3522881) (lf 1315079681447600162)) (node (lf 3959873587) (lf 6510321697) (lf 1474612) (lf 3959873587)) (node (lf 516143) (lf 1957999) (lf 136353804124246) (lf 516143))) (node (node (lf 981871590655615122) (lf 6375989323) (lf 3244301) (lf 981871590655615122)) (node (lf 10994736874783114616866) (lf 68725718605909) (lf 3318163) (lf 10994736874783114616866)) (node (lf 11437260579666835947542) (lf 195720318304292) (lf 116560312827956) (lf 11437260579666835947542)) (node (lf 1441184869865881632) (lf 131407411994799) (lf 138554572243056) (lf 1441184869865881632))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17442ef82d10bd5 0xb7c16a85d68ba3 0x171416c85c88c07 0x15e22e8c5d10c06) (w 0x16e2301c1970332 0x16da302c2d905b6 0x181630285d705c6 0xb2a303c0490575)) (q (w 0x155429b460980b6 0x182e21084250a56 0x110c306c4730a99 0x1846244801e8c1f) (w 0x7c23585450911 0x3a607480eb0006 0x1112075c239058d 0x18561e18613837e))) (q (q (w 0x132230bc1e3089d 0x186629b84c98aaa 0x11f2233c4670005 0x122423ec01108da) (w 0x187616385d08c37 0x144a23ac4750a15 0x152c29c450b8a52 0x9a310c5070c3f)) (q (w 0xef41d846238296 0xee41d9462586e6 0xa34311462786e6 0x11ac1ba8002851b) (w 0xdc41bf446d88da 0x18a610a83808c47 0x63a315c5550a19 0x187c262462d833a)))) (q (q (q (w 0x18be29e85588c3f 0x1342318c2390595 0x14d425b44d188f2 0x14ec29e8524896f) (w 0x18d62aa85528c67 0x18e622786378a6e 0xb3a27ac54b09e9 0xcbc228463b869e)) (q (w 0x18fe2a585488c7b 0x111a320c23b059d 0x6740c64643836a 0x11e42a984508c8b) (w 0x192631b84508c8f 0x1224250c5450941 0x113a244c01f00f2 0x1092325c4510506))) (q (q (w 0x1092326c4730a76 0x193e2a984790a6e 0xada328c4730a75 0x8e41664653843e) (w 0x195e1d084288cab 0x18e2317c62f089d 0x6231cc42507ca 0x152c28343d987b2)) (q (w 0x1966327844c8a0f 0x1132262c54b0989 0x674216427b84f6 0x19761cd84288cb7) (w 0xe4a32fc147004d 0xcc422846618472 0xdc41f2838a8cc7 0xe361b8838c8ccb))))) (q (q (q (q (w 0x199e1f283710711 0x7d21ebc3d707b1 0x14121ecc0bd028e 0xfc422646698c6a) (w 0x19b610482408cd7 0x1242337c6690899 0x1404238c01f08e2 0x9e613c827a8923)) (q (w 0x6d413dc3c30889 0x19c611783888a03 0x18ac282467386f2 0x19de0d0842e8ceb) (w 0x114233cc1a10859 0x19f6198867b83ba 0x110c33fc6350a8d 0x1a0e0c9842c8d03))) (q (q (w 0xf9423c855308a9 0x68421546858a0a 0x1a1e29c84248857 0x113a344c0e70729) (w 0xfe41c9468b83ba 0xd2411a82cc8d1b 0x107409f84168d1f 0x8de11b8392882f)) (q (w 0x1a32348c2750449 0x4c0e8468d847a 0x9bc11241d183a6 0x150c27541d38416) (w 0x123c27f851e89d7 0x14221fac01f07ea 0x1a4e1be851f8c1e 0x110a34ac1bf088d)))) (q (q (q (w 0x11a42334697877a 0x11a6307853a88cf 0x5aa23dc47b0021 0x14ee0cc815d0362) (w 0x5fa307c3bd0c25 0x186c00f469982b6 0x11ae2a2846a8c37 0xdcc34dc3b906f9)) (q (w 0x1a7e1de84448d3b 0xdf2350c03702e9 0x1a8e1b983bf042e 0xdf2352c1d902fd) (w 0xefe1df86a78426 0x1022354c3eb0715 0x6740b846ab852a 0x1a7c30685088d5b))) (q (q (w 0x1abe198844c8c1b 0xfac1c446b187c6 0x11de23b84de8d67 0xdfa26fc1db0c79) (w 0x3cc1cb46b586e6 0x1ae607983988d6f 0x111a35dc3e30899 0x14ac21046bd835e)) (q (w 0x6c40d4452b88f2 0x1b0629e85108d7f 0x14f426646c38ab2 0x19ec0be8559099b) (w 0x156422646c583ba 0x1132239c51108e6 0x1240d146c787ca 0x16c0cf806e8347)))))) (q (q (q (q (q (w 0x1936326854c8d93 0x11a421246cb888e 0x1b3633f844c88d3 0x1c2367c67f088d) (w 0x155429046d18092 0x154e20485530da7 0x143423c85470885 0x1b560cc842488f3)) (q (w 0x10b236bc1b9088d 0x3641c046d9833e 0x14a428983888db7 0x122e245801e8a27) (w 0x149a36ec1db089d 0x154c35d45278a52 0x1b0c22846df87c6 0x8a416346e18cce))) (q (q (w 0x1b9602d82c88dc7 0x5fa267c4e1099d 0x199a373c54d099a 0x1b9a23cc3c308f2) (w 0x199e0ad8695032a 0x1422289c5130ab5 0x14f427b45098a7a 0x5ae0ae816a89ef)) (q (w 0x19d61c4867506f9 0x121a12fc20b04bd 0xdcc2f744878a86 0x56c2c746e786e2) (w 0x4740e746e982ba 0x14b629684208dd7 0x1bb60af81d902f9 0x7d2377c1b50b59)))) (q (q (q (w 0x2cc16446f1817a 0xb2a059c0910196 0x16c059806f049e 0x5c0e740b3833e) (w 0xc9400c46f3802a 0x18bc2884327864e 0x18be19f84508a23 0x7c60f9802103e1)) (q (w 0x7ce05c80bd0591 0x6a237ac0f30321 0xf7237bc15f03c6 0xe2a1edc3db002e) (w 0xa9c2e3438b86e2 0x1436369850c87bb 0x11322e3c32d058d 0x19fc22246d387d6))) (q (q (w 0x1bee17d84428df3 0x139237ec3b90b99 0x11ac00144e58a8a 0x1bfe16b85b488d7) (w 0x154e14a85530d5d 0x1c062da82e30b91 0x15262a5854904f5 0x120e00884ff0905)) (q (w 0x5f2381c33508a1 0x111a382c139026e 0x1c1e18581c5838a 0x62243c487003d) (w 0x17121e9c3d307aa 0x152c28b43d5854e 0x131e29e84c68a2f 0x102228cc5290a31))))) (q (q (q (q (w 0x37c1bf4245848a 0x97a0b0c41f02c2 0xf84339425f84de 0x14a61b8867487c3) (w 0x42001c46f0005 0x11fc008446f8902 0x46242801088ff 0x7a240c48d003d)) (q (w 0x138c103401f891e 0x9b6277826c840f 0x1082242c52f0841 0x14cc210448d8a62) (w 0x81e28182068843 0x13e2247c4e109a9 0x152c26944d58aaa 0x13862a584fa89a7))) (q (q (w 0x14b2136c54b04d9 0x14f424244e38a96 0x12662a18498890b 0x12e225ac5430969) (w 0x151425d44b98a86 0x13b62a284ec8977 0x12ba24ec5350939 0x14d400144af8a6a)) (q (w 0x12fe28e84be8007 0x1202237c51d08dd 0x13fc24b44818a3a 0x7e27f801e892f) (w 0x42259c4d70965 0x56c0b0401189ae 0x1b412682ba82c3 0x10bc02d80b30596)))) (q (q (q (w 0x9361cf842e8167 0x5d40b9811f01c5 0x1f2277c04509af 0xb642c544f9802a) (w 0x13ba27dc5830b02 0x1740c644ef800a 0x140e0f1845089ff 0x14761e183bd0bed)) (q (w 0x163a296c37306f9 0x6d434f452f8cf6 0x14ce1de837c8a63 0x1aec2cd45358dce) (w 0x114229ec5030b3a 0x14be297854383b6 0xe622a2c3790d51 0x52406b40f181e2))) (q (q (w 0xb8c2b2454b828a 0xef42cd45558ada 0x7640da81f68ceb 0x1c260af817c8d53) (w 0x1c2e19783310ba9 0x1c2c2f183370bad 0x1c2e30184248bc7 0x1842386c1990abd)) (q (w 0x138c2ab44a18942 0x1c461b885030e1f 0x169a24ec49d0915 0x1c4e2d485a505a2) (w 0x10a238ac15d09c5 0x10cc2b84717873e 0x150a38dc3730e33 0x1c6c38ec4e30aae))))))) (q (q (q (q (q (q (w 0x1c3a38dc2a702ba 0x15e438fc54302be 0x1c5c2c283710db2 0x1c6c2c182d70afa) (w 0x1c442fa471b854e 0x170c36c87170b42 0x17b42c682d702ba 0x15a42b582a70e36)) (q (w 0x10cc2fc47118bc6 0x1c6e2b6837305b2 0x1c760ae82a70e39 0x1c860f381e50c35) (w 0x178c38d871d0ad5 0x17822f1c56909f6 0x17b4300871b85b2 0x1bfa2f1c7110bc6))) (q (q (w 0xb4c2dc46ff85a2 0x11ea37fc6ff0b92 0x16c0c644eb89d6 0xdec15484e28e23) (w 0x8a4304860286f7 0x1b043288389084a 0xcbc1f5844d0ab2 0x1c8e0f384508e3b)) (q (w 0x158421286370a05 0x16c31847258c06 0x15bc39285550e4f 0x155619783730e3a) (w 0x13c352819f0ac1 0x1b041c482290596 0xfac2268559099a 0x1c760c9837302ba)))) (q (q (q (w 0x15cc1dc82950dbd 0x15bc38b865d0aca 0x15542ba842d0e3a 0xa562f1856b065e) (w 0x15da2aac70d0849 0xa14ac2950e32 0xa542af42ab8556 0xcb402782c8852b)) (q (w 0xa5614a856c8bc7 0x64c0cf817f0ac1 0x1c5e1fb83928dbf 0x15da099c1330911) (w 0xa5614a8489886a 0x6a238ec0370571 0x1282392c16d0106 0x7dc01480790252))) (q (q (w 0x6c40d481a702da 0x1564263815d03b6 0x157423b855709a6 0x6dc01d816c8943) (w 0xa4c136472982ba 0x5541828255078a 0xc25f846f0422 0x33c03c84a3094a)) (q (w 0x5ac0b6801d0052 0x12840fb81a9034e 0x134c0ae81db0362 0x1ca42ae84770aae) (w 0x7e200ec559098e 0x1142060c1b10182 0xe1200ec1db003a 0x12740294255842a))))) (q (q (q (q (w 0x17e2136c17f0e0a 0x8f4013429386e6 0x5fc2f18450860b 0x1b1a24ec4cb0aae) (w 0x129c06244a18662 0x20604084a3890e 0xe62236c37708d9 0xe7433044bf8472)) (q (w 0x1b1e1b985868997 0x5ba395c4350b19 0xebc07f403b8076 0xeb61d680fe875f) (w 0xcb419886e50ad1 0x1cbe31f849c8e5b 0x151c26384d10e49 0x1b5a383c7070a9a))) (q (q (w 0x6e4383472586b2 0xa4099470782ba 0x5b40d481a7089e 0x151c26384d10c6a) (w 0xcd419987250a9a 0x1c96383815d0372 0x1e434f801b01fd 0x120c23784bd094a)) (q (w 0x41c06780290612 0x5b436b81a9034e 0x131c31f84d302d6 0x1c9422885590aae) (w 0x6e0ae81b90e0e 0x64c386842d0ae9 0xb9414a81db0036 0xc4423784fc8037)))) (q (q (q (w 0x6e00d856c8623 0x1b5c27ec67f08a1 0x76c383c2fb065e 0x6c14a856d0ad6) (w 0xa5619686e48037 0x1c960dd83cf0889 0x157a1acc3590a85 0x57c352401b8036)) (q (w 0x111408581a68e63 0xb7c2b347338376 0x12ee25d80fe8e6b 0x9ac23e47378c22) (w 0xe405381328e73 0x5740b681a9034e 0x1cee21a856a8267 0x1cfe2bb873d865e))) (q (q (w 0x11923a0c0f50731 0x1cfc2a14465880e 0x1d0e03982ec8e7f 0x130239fc73f0ad9) (w 0x4a40aa803f092e 0x5b4086807300ee 0x14ec0d481a703ee 0x57438681db0362)) (q (w 0x155c2698559098e 0xd42094c55d08ee 0x119409443518516 0x1224156801b0ad6) (w 0xbf43a141298e7e 0x1196114860885fb 0x15d2094c1290ae9 0x4a62b681290e6a)))))) (q (q (q (q (q (w 0x6c094844108c1 0x82412582208253 0x119c1bd80fe892f 0xdee01f84930972) (w 0x178225cc3710909 0xa9c271473585ae 0x2cc2b7856906e2 0xdea059c19f049a)) (q (w 0x5b409780d1020e 0x69c0ca86c502d6 0x134c0d4807700e6 0x1ce0ae81b103b6) (w 0x16c16581f306a1 0xb5c2b486e50e22 0x15840cf80b30aca 0x131c21a856b00e6))) (q (q (w 0x57422885590aae 0xab4094857703b6 0x1b82039c5770e7a 0x1c9c165856f0452) (w 0x41c00e40b380b6 0x1564263816b0182 0x134c0d3855d08ee 0x6c40ed84510aae)) (q (w 0x244065401d82ba 0xd3c006806d00de 0x1584372805b0166 0x15a400e8193032a) (w 0x760ed82e505a2 0x15bc02986df0499 0x11ac24d837105a2 0xbac0698565040a)))) (q (q (q (w 0x1dc03a848505ba 0x742b582a105f2 0x134c27081a9034e 0x11442ac8557099a) (w 0x76c22b857302ba 0x1574227401d8362 0x134c26787290266 0x65424e817f098a)) (q (w 0x1b941648561009e 0xcbc19983310ad2 0x1cc2b3801d065a 0x6c2bb81db0362) (w 0x9ea00dc12902ba 0x144c335401d8372 0x15c2039c3f1045a 0x15242ab40758872))) (q (q (w 0x1d2060c1b90167 0x6e42ab863f0d3e 0x13640fc40758ad6 0x5fc33384c906ba) (w 0x13c3968561032a 0x198c19685690592 0x76c383807508a2 0x6e00d81b902ba)) (q (w 0x1d60dc80b308a1 0xeb2059c4c702d9 0x6c2b640d181a6 0x82c13782208037) (w 0x1112097c2b70253 0x111a099c1bb0796 0x7e20ddc30b037a 0xe6c21741f386be))))) (q (q (q (q (w 0x8b600d855e840b 0xee0ae81b70075 0x113a0dbc2d50b9d 0xc8415c426f87c6) (w 0xc2e10a869c84f7 0xd460f283e9089d 0x1aea1aec2d50acd 0xdee34e835f8cd2)) (q (w 0xeb61a58349004d 0x1cda1e5c4f1052d 0x6a406d80dd014e 0x1314269853b034e) (w 0x6c40ae84250a72 0xd44227864b07c6 0x1c340ed864f08a2 0x17ba06dc5750ae6))) (q (q (w 0x37622686bb07ca 0xae21a0c4910681 0xb4c2e144918626 0xb2403183688937) (w 0x18e22c832104f6 0x9cc21482510539 0xaf41b78369050a 0x1b1226cc4590642)) (q (w 0x129c2b084b501da 0x121406283710db2 0x54426c8567053e 0x20c06780bf013a) (w 0x5ac0fc81f7006e 0x131c22c835702da 0x69c2ae84770ab2 0x11442ab84d30352)))) (q (q (q (w 0x15cc0d881db02ba 0x1264029817e817f 0x31436c84a70ac2 0x2fc0418029013a) (w 0xd5c341816d03f2 0x156426684c708b2 0x134c0d4855d08ee 0x76c0ae84510aae)) (q (w 0xd4425140bf8362 0x76c26e855903f2 0x12040a881f682d7 0x14c2ae849f08ee) (w 0x1334136817f089e 0xe436c856102d6 0x76c0ae816d0e52 0x54c25d40538362))) (q (q (w 0x34c0fb861107c6 0x136c0d38351089e 0x131426886350a56 0x159c15080530986) (w 0xcec19b856900c6 0x6c4341856b0672 0x5741ab843503b6 0x15cc05f832d08b2)) (q (w 0x14e11680db0aee 0xbaa031c48f0aa1 0x1c8205fc54709aa 0xd42069c3010606) (w 0x11f424786110aba 0xb9c18083030352 0x6e40ae86d70266 0xc4206dc33b0672)))))))) (q (q (q (q (q (q (q (w 0x6a41e48085810a 0x1b5c222813301b6 0x6e40ae863f09a6 0x5ae1e1857281b7) (w 0x3fe067810701fd 0x5bc0148083007d 0x7c24a84bd01fe 0x69c0d480a70902)) (q (w 0x15342a384c709a2 0x113c32583e3003a 0x1d406d855706a2 0xfe0dc815d06ae) (w 0x121203ac61f02d9 0xe403c82a108da 0x12f407f816f0076 0x120400f8611094a))) (q (q (w 0x13440d381a9014e 0x742a68547098e 0xd44227864b07c6 0x57401f80c108a2) (w 0x14c2b981db0372 0xa84176401d845a 0xee19c844c8073 0x19b201fc20f056d)) (q (w 0x19aa029c2cb0516 0x2ac30840798672 0x143420540838502 0xf0c09a812b0cca) (w 0x11f404140c187ca 0x84c04480c10107 0x110c222844f0226 0x18fc31a862306fa)))) (q (q (q (w 0x149429185210a12 0x36e1f283710786 0xf0c06d82470811 0x9141be40db87ca) (w 0x15642ad85090a4e 0xdc41e180db089a 0x184c06f40db87ca 0x9a404484830962)) (q (w 0x110c2228113019a 0x18fc311837d0cca 0x15642ab85090d82 0xa5a066c3710786) (w 0x80413282310662 0xd6c14b40ff8502 0x11d42a7844304ce 0x13c427480ff06fa))) (q (q (w 0xf0c204848708e2 0x113c06080ab06e2 0x334226828101b6 0x6740c540c187ca) (w 0x1394158821881ff 0xb04118410784d2 0x110c100810709ce 0x148c284863f06fa)) (q (w 0x36c14080c10a4a 0x33422683710786 0x92414b40c187ca 0x4413c835b09e6) (w 0x111420480890226 0x141c31f85250c46 0x11e428786c104d2 0x113406083890a52))))) (q (q (q (q (w 0xf0c1b883e5019a 0x102431984248023 0x336284837c8183 0x36e0e581cd0031) (w 0x684083c04902e5 0x1b405780ca8397 0xddc23341cd80e2 0x164065420186ea)) (q (w 0x113a109c07100da 0x102a0f4c1e90e0a 0x1c0a0a8c1510e0a 0x80c12c421983ce) (w 0x8c613484428407 0x7ac0bf80a908a1 0x5fe1f684868153 0x189a07bc0f70731))) (q (q (w 0x192c1a041eb87c6 0x2bc030424588a2 0x2be0df81f680c3 0x7da123c2810711) (w 0x156433e410d821a 0x96622e865c8493 0xaca132c2ff088d 0xbdc221403d807a)) (q (w 0xa0631f84da84cf 0x1142158c14701f1 0x114204fc09f0142 0xfac22740a1866e) (w 0xd6e19d845085d7 0x11121bac3370d75 0x6321f6c3cf0382 0x38c0bb446780be)))) (q (q (q (w 0x23e047807c88e3 0x1a7223cc3370899 0x1842240c4250c42 0x113c325809f025a) (w 0x12661e686a6892b 0x132a24fc29906c9 0x2ec1a4802707f6 0x1f2251c63101d6)) (q (w 0xbd421e80ad0116 0xaa615482aa8117 0x111c1e481bd08f5 0x72400c42ab8886) (w 0xac40c644a5838e 0xee41d844a7831e 0x12d60da858e8963 0x28225dc0490571))) (q (q (w 0x11ca262c2a70e1e 0xbfc22144d98662 0xef428f853489b7 0x139e1e1869289cb) (w 0x7da274c3bd06fd 0x76c32444f18222 0x144e1f186dc8a1b 0x60a28fc1b50889)) (q (w 0x67c2174521832e 0xc0c180847c8a47 0x14ee32686128a4b 0x7e22a4c15b02d9) (w 0xcbc33d461f810e 0xf1e1e3847a8c43 0x5c2311c0d501c5 0x1a7c1bf81af01b2)))))) (q (q (q (q (q (w 0x1142319c3bd06e6 0xcd619a864983c2 0x113a087c10f02a9 0x1b0c229465d8d9e) (w 0x113c09a838a88a7 0x4ac0aa413587e6 0x602095c1f903fe 0x6e4222405180a2)) (q (w 0x16c0cd818e82ab 0x7fe11b80268303 0x1aca068c10b01a1 0xdcc258410b86f2) (w 0x760b3801c846f 0xde620080250805 0x6a1c5c3ab0a69 0x17c164401b82ce))) (q (q (w 0x5260a480268803 0xdf2201c0b90519 0xcc03e44b186e2 0x19961e185ae8a6b) (w 0x15e2333c1950d49 0x14a233ec57b02be 0x8bc0854683845e 0x1a9e169857c8d4b)) (q (w 0x150a299c3730a65 0x1b1628f86b38cfe 0x8bc36bc3eb0a51 0x1b8636686968dbf) (w 0x14a2381c0f50729 0x8a40854705842a 0x1b7433f851e8e0f 0x45e08b81568e1f)))) (q (q (q (w 0x15f2394c0110b11 0xb6c2c0472d85c2 0x193428f47378afa 0x1cfe1f585868e7b) (w 0x8d61a48235058d 0x97229ac0b50a69 0x1282106c287041a 0x6212ec50b0ab6)) (q (w 0xe52143c31f0646 0x100e0c783970806 0x5e2140c2810a3d 0x752090c1230242) (w 0x5d404dc11f0136 0x117432b4123820e 0x12861b984e882f3 0x48e0cd80490245))) (q (q (w 0x62274c093020d 0x180a18cc31d0632 0x1b7232bc19302ea 0x4323a1c4250c6e) (w 0x454278410d8226 0x113c32583f489e3 0x5c40d181768e8b 0xda620983688347)) (q (w 0xaaa080c101004d 0xcec24386110a4a 0x18fc09984510c96 0x14dc31a83510a72) (w 0x34c24382aa8827 0xea069c1e70266 0xd4420980d307ce 0x14e429b863f0c6a))))) (q (q (q (q (w 0x12140d283b28077 0x34e2ac85570a2e 0x1512099c07708d9 0x62a0d2c3eb08e6) (w 0x21c39c42ab81ea 0x184c34a8111092a 0x15342ac80af03f2 0x197a057c1bf09ba)) (q (w 0xfbc0bf41118d1e 0xd4614382b882ff 0x7fe1ca80f503fd 0x9a209c4af08fd) (w 0x9a1fcc3f907f6 0x2a1fec3ff07fa 0x18c0d444738476 0x664326861480c7))) (q (q (w 0x1496139829c89bb 0x16242c381970901 0x176a30ac58b0af2 0x17aa347c5dd0d3a) (w 0x173a39cc5e70902 0x17ea3a3c5cd06f6 0x17423a4c5ff06f6 0x17923a5c34d068a)) (q (w 0xf8c2a9474d8022 0x1d3e334837c8aa7 0x14241c2475188a2 0x6942fa43858ab2) (w 0x19a435841a58bf6 0x17ec2f683b906fa 0x16fa358c5ff0bc2 0xf82117c5f1045e)))) (q (q (q (w 0x17ec2f685f504ba 0xcc42f4425d8bc2 0xcc42ec43e18bba 0x1d5600887538bca) (w 0x17dc2ee822f0dad 0x372117c51d0be2 0x1b9c28e822f0e9e 0x170c12e85fe81bb)) (q (w 0x1d3e1b285d084bb 0x180417586690715 0x18023abc5f90be6 0x15c23acc5f90a66) (w 0x1d76284875b8716 0x1d7e3ae855908a1 0x10f4012802303e9 0x1d8e12582c68ec3))) (q (q (w 0x1d962d3829f0b49 0x1b403780910099 0x1da634e85fa8ecf 0x17fa3b5c51d06f9) (w 0x1dae3b587698ed2 0x17042ef82d70bd5 0x8b42d945c18c0a 0x1db6046807c8bd7)) (q (w 0x16ac3b7c0110b5d 0x17ac3b9c22d0ee3 0x1dd600d85628bd7 0x9c32f814301ad) (w 0x2f405b82f48eef 0x88a3bbc7770ef3 0x191c282477b8012 0x1df616a87568c8f))))))) (q (q (q (q (q (q (w 0x75c37386470701 0x3c43bfc32d01b2 0xbd421c80270296 0x543bb800500fa) (w 0x83c11281d30ef2 0x1d843bd824b0012 0xf841f287528ef3 0x16c23a9c451089e)) (q (w 0x172a385c22d0e16 0x1df416085cd0216 0x18d431584510ad2 0x1dee37383810a0a) (w 0x14742fd83b90bfd 0x1564284876a8efb 0x1e06373876b88a2 0x10f43bc4783865a))) (q (q (w 0xae402480e48ef3 0x2411080170eee 0x1dde3b0825f0ef2 0x52c3bb824b01e1) (w 0xbd43b682b88eef 0x1ddc107877e8f0b 0x143b0825f0f0a 0x840a3814301ae)) (q (w 0x97a3bbc4390ef2 0x2f405b82f50872 0x1de43bb80268ef3 0x14743a847618ec2) (w 0x1d8621e87608ea3 0x1dde12582090445 0x75600a801703a9 0x15a43bfc2d50b99)))) (q (q (q (w 0x174a3c3c6330f0b 0x64c2b4878705aa 0x155c328863f084a 0x191c22883430ab2) (w 0x1e2621a8757065a 0x1e243c5c08b06cd 0x1c128841b08c2 0x74c1078225044e)) (q (w 0x1e363bb8399086a 0x1e3e03e803108e1 0x11843c7878905e9 0x5c13981d50836) (w 0x75c107878d002a 0x4f401081d30ec2 0x51c0a58399086a 0x9cc11347898eee))) (q (q (w 0x1c27c478d84a2 0x15da27cc223044e 0x109429c85070eb6 0x17323c7c7570e1a) (w 0x17823c8c5bd05c2 0x1e3a3c9c5d305aa 0x17b23cac20f086a 0x1e523cbc5d305be)) (q (w 0x52c1cc81d70f12 0x1d3a3c4c777028e 0x1daa3a7c45f058e 0x75c3a7876b865a) (w 0x52c1cc86e7086a 0x1e341078789028e 0x16c1a9474f8eee 0x109c17a81f1031e))))) (q (q (q (q (w 0xe8420d84f908ba 0x84012878d03a6 0x1d3c0a3814b027a 0x1ac432d87728f13) (w 0x63a3ccc6e708c6 0xd9c213808b0066 0xbd4163879906ca 0x147628e84448067)) (q (w 0x1a6e2fd869b0bfd 0x75c107876b0065 0x1b9c21a878d03a6 0x1ddc0a3814b0732) (w 0x1d541f0403383e2 0xca3b5c6e70d62 0x1db2019c74f0f12 0xdcc35840318062))) (q (q (w 0x1bc417a46b18bf6 0x7d23a7c03303a6 0xce019874f016e 0x156432884250eb1) (w 0x16da05bc64708a2 0x167a323c2d505c2 0x175a3a7c199032a 0xd342e8475985ba)) (q (w 0xce21e80328edb 0xa6e12882730535 0x16b42d884810b5d 0x1e661f585f48f13) (w 0x82411f479b8bf6 0xae23cec399047f 0x97c3cfc2f50062 0x1e8601980250042)))) (q (q (q (w 0x18223bcc0230ef1 0x11841d0839b0cda 0x1e8e14d83530836 0xe9a3cec39d0f39) (w 0x63c017800b0436 0x1e7405b81930572 0x51c3b08025041e 0x943d18343065a)) (q (w 0x4f43d081d703e2 0xcc3bc81f50296 0xe6c3af85768f47 0xcb40eb820f0f46) (w 0x1d7e3bc81f50f42 0xb140c78193016d 0x1e8e196820f0732 0x1d4411683730b59))) (q (q (w 0x83c3d1865b0aee 0x2a3a8c463065a 0x86c3d1c2cb00ba 0xd4c3a883a50496) (w 0x92c11f4751804a 0x8fc1cc8780847f 0xcb43af87510686 0x940a581470f42)) (q (w 0x75c10781f503e2 0xce01987790ec2 0x161211fc3bd0dbd 0xcc41bd46df8e7e) (w 0x16b42d385a90b5e 0xce21a803286f7 0x115239fc21b0b81 0x10f4019475187d6)))))) (q (q (q (q (q (w 0x1a40c380708067 0x1afe0ae86be830f 0x159a361c6c30215 0x742c0475f8c8e) (w 0xf942d747618b4e 0x10e401947798b56 0x1e060cb84248067 0x15323d0c4a502ed)) (q (w 0x6409286bd0eba 0x1dec23080d9062e 0x1e340eb841b05ee 0x4f40a182c7041e) (w 0x52c3bb81470732 0x1a4a18bc03304ea 0xbdc18b86bd8efa 0x51c1cc86e7041e))) (q (q (w 0xc5e019814b0eee 0x174c2f082d50c01 0x1ddc16383170ef7 0x1a4e3738692862f) (w 0x1e9e2bb87a58efa 0x51c1cc83170742 0x1ddc10782f70296 0xc5e0198275044e)) (q (w 0x1d5c34983bd0f09 0x179a349c39d03ae 0x117c1b683e10d3a 0xf7c14880270162) (w 0x1a3c228844f0662 0x15342a385090c6a 0x75c349877d0886 0xdb616382f70ef6)))) (q (q (q (w 0xdb41d0839f0f4d 0x1e3411382f7062e 0xcc13a81d30eee 0x64c0384317841e) (w 0xcac04c8095016e 0x25619681d70686 0x106c3be84fd0885 0x75c04a835306c2)) (q (w 0x9405e832d05ee 0x2562bb813d0296 0x17fc34d86850be9 0xe841cf86e70f4a) (w 0xcb417b81d7012a 0xe7c3d286b0812b 0x1d2c1a2834d0742 0xc5c05e8095004e))) (q (q (w 0x94c3c682f7041e 0x10d40198275044e 0x180427385fc812b 0xc5e38d85ec8133) (w 0xdf423a854f0886 0x1b9a195c77d0132 0x118420d832b0732 0x52e09e81470296)) (q (w 0x494195c5090db5 0x196c3a981d10ab2 0x4f40a181d708c6 0xe841cf81f10dce) (w 0xbdc10782210296 0x125c16383190636 0xc4c012829b04ea 0x61a092c033012a))))) (q (q (q (q (w 0x86c0f880cb001a 0xad41898021024a 0x4960198095063a 0x25416383130b81) (w 0x4f60198275092e 0x7d405c80b100d1 0x94c0198125056a 0x16ca034c095027a)) (q (w 0x4f611685ad09ca 0x7d40f880b90c5a 0xe920a1c39b0562 0x10b420281850732) (w 0x7d40f884630046 0x83c11080090286 0x25418d831305ee 0x4940198275092e))) (q (q (w 0x118c32d412580d2 0xe7c09e81f10287 0x83c03481250742 0x25418d831305ee) (w 0xce01982ef0066 0xca034c497058d 0x66c0ba40338872 0x173417585ca812b)) (q (w 0x169400e857e824b 0x61635785a68297 0x1a3a0c3c34d004d 0x1ce429c83310a0e) (w 0x17e41b9809883a3 0x7c61d082208133 0xca0c3c187058d 0xfac2fb4033887a)))) (q (q (q (w 0xf8c2f741f58be2 0x1bba0fac1f507ca 0x179a158c4470d2e 0x16c218ec5cd05be) (w 0x14fc2a7842502aa 0x5563ad83bd08ea 0x17e406c86570849 0x1424328838b0702)) (q (w 0xad437382b10a9a 0xe06189869086db 0x16c42cf81e30ead 0xbd429a82c887cb) (w 0x4a4110801504ea 0x76c2d644758ec6 0x16c40ed875689cb 0x153e1f586dc89fb))) (q (q (w 0x16ca2fbc4bb0ba1 0x48c348462d83b6 0x11d43ba84fb0bee 0x1a1623a85c08247) (w 0x17dc17b836d0d21 0xe742bb877509f6 0x83c23a81230d0a 0xa4403d80268247)) (q (w 0xe441c780f50016 0x14d40c883a70dea 0x88417a801504e6 0x76c2d5407b8252) (w 0x1394285854506db 0x66c21287950a7e 0x6440c680e70326 0x74c00a82f50a6a))))))))) (q (q (q (q (q (q (q (q (w 0xe4603d839d044a 0x12ec3c781db0ac5 0x1ec1ce84fd0722 0x2b43cf407b841e) (w 0x9cc1c8c2f506ce 0xe0409482210446 0x3ec081814c8253 0xa440568005004e)) (q (w 0x74c00b82f50116 0x5542bd40fb844a 0x1e3c38681db09ca 0x103420a80fb0976) (w 0xd9c1b2857709fa 0x4a41258251073a 0x48c1c0820f00f6 0x1d8c2e8407b8066))) (q (q (w 0x48e3ba84fa8207 0x4a62cd86750a59 0x185a0a6c5330b59 0x17d42fd85a107d6) (w 0x9441b241558b66 0x13bc030806c8523 0x78c0a6406180e2 0x78c2d041298252)) (q (w 0xb8c2d4414d8b66 0x12ec11685b10b46 0x1142206c22305de 0x141c31a81550252) (w 0x15e20aac5390a6e 0x48a20ac1970e9e 0x48e17786090bee 0x7542ac832b02e1)))) (q (q (q (w 0x64c112832b8a5e 0x55438584250976 0xe74373812307ca 0x83c177840d0496) (w 0x1e72091c07b065a 0x55601383fb01ea 0xd0c1a28347074e 0x14e4283812887cb)) (q (w 0x103605b8425029a 0x11d620684bb0c05 0x140c27dc6690a59 0x17e4300859f077a) (w 0x11d623a85338b62 0x83c11183e5065a 0xf9603d81230702 0x18d41c587990899))) (q (q (w 0x139429c85370a0e 0x5c205bc0b7084a 0x64c386818b0c46 0x89400b81d5016e) (w 0x1c3229ac20f065a 0x14d410780b70976 0x19ba29ac381065a 0x18042f9838b07d6)) (q (w 0x83c19685350bf2 0x15dc3ae85588a6b 0xe7429a85458a5e 0x1ec196812307ca) (w 0x164a03dc033041e 0x10d403d412383c6 0x179c272866280f7 0x1ba433e43e58bb6))))) (q (q (q (q (w 0x17de38686588a6b 0x2a331c22d0b62 0x19d6165866f805e 0x163a33ec22d0ac5) (w 0x10e403d468583ba 0x9c3b682f480f7 0x2c03e80f10d27 0x1a760ea81768d37)) (q (w 0x1d8a36dc01701c6 0x1a6c374c5d1069e 0x74c34886db000a 0xea41258225002a) (w 0xc4349469b8746 0x1a4400580f10dd2 0x1742349c24b03a6 0x1a6c34980050cea))) (q (q (w 0x1a4e1d4824b0746 0x1a6e1a38345004d 0x1ba600580f10f16 0x944349869d0082) (w 0xe6431181d30d22 0x5c1d183a90496 0x195c3c441d3844a 0x1340798575045a)) (q (w 0x8b41bd404d8016 0x103433a865686f7 0xb2c196805d0aea 0x134002837b0ec6) (w 0xe643118015041e 0x5c1d183a90496 0x117c1484015844a 0x1032148c3a9009b)))) (q (q (q (w 0x9c07a85750c06 0xa441968347068a 0x83c1cc81d3002a 0x1a441d4824b0746) (w 0x74e08183a8802b 0x35c06c83850899 0x83c196877d0016 0x1401786da8523)) (q (w 0x5141a982cb0522 0x74c14784050042 0xf7c11283a90496 0xbe1d18015071e) (w 0x16c42fc837301a5 0x1a3c28e829f05aa 0x15642ab85090c7e 0xd0c3a48747089a))) (q (q (w 0x83c017804d065a 0xf7c34883a90efa 0x154005402f802a 0xd3c1a680270a96) (w 0xea412587630596 0x52c16a876080ab 0xbc07280550aea 0x561128017002a)) (q (w 0xf82017c6b90015 0x103402ac42503a2 0xbc070865701a7 0x34a017c0990016) (w 0x13bc01a81930312 0xbe04c8399005e 0x38406b811902ed 0x64c02a8658806b)))))) (q (q (q (q (q (w 0xf7c1c7803509ae 0xc641788099005e 0x1d8c25d82f7056a 0xea412583a3041e) (w 0xbbc25d402f802a 0x132017c015005e 0x94412586e905e6 0x156144825e806b)) (q (w 0x51400580e101ad 0x1541c88345080a 0x11400c8035071e 0xbc1c084910096) (w 0x5410f82510746 0xf7c331402f8752 0x9c15c867501e2 0xd3c1a6832d05de))) (q (q (w 0xe8c107837b0ec6 0xbc00a83a90496 0x9c07a8474805f 0x1341968347068a) (w 0xd61d183a9041e 0x1360c880650315 0x1541c8832d08ea 0xe0424880350732)) (q (w 0x92c1d1820f005e 0xcc00a83a904a2 0x1d342f4401580f6 0xd63348128805f) (w 0x166202ac0b709f9 0x5203dc5ab0a06 0x1d421240158872 0x2660af84e280eb)))) (q (q (q (w 0x167200ac4350029 0x104c06f40b783b2 0x175c18385c481a7 0x396128836681c3) (w 0x16a2056c0ad06d5 0x16ba078c6dd030a 0x2b417a414b8d76 0x2d417a40ad868e)) (q (w 0x5de35785a8816b 0x169205ac0bb0169 0x6162d985a9060e 0x6262d6801d0b0d) (w 0x7462d7801d0b11 0x52e29e814b0b59 0x74e27283eb06d9 0x76c2d1425188a2))) (q (q (w 0xa261ae856884bf 0x111c0da86950af5 0x169416a85a68523 0xbce359864285e3) (w 0x17a21b5c1a102e1 0x17821bdc5ff060e 0x1d642e240e181c2 0x15da1c2c6ff0b6e)) (q (w 0x1e7a1c7c56d060e 0xe4614e8023050a 0xe8e2b1801d0abd 0x3fc31181d502e1) (w 0xd9a1f0c017033a 0x52a07dc69101f6 0x3ec1968783006a 0x56421c83790aee))))) (q (q (q (q (w 0x83c11283e1002e 0xe843bb878d0066 0xd600a8223073e 0x15dc2b3838f0d79) (w 0xd410784390dce 0x54111839f0742 0x88c1d083a2806b 0x12ea01ac035002a)) (q (w 0x3ee1d180350702 0xdbc033c0670859 0x3ec0f8845d04e6 0x5401a84910702) (w 0x52e0cf82aa81f7 0x6220acc5090a59 0x52c111c52f09f6 0x8961cd84390efa))) (q (q (w 0x1e92139c4bb0069 0xaae17b85770872 0x3ec2f5820f04e6 0x88413a84ba84e7) (w 0x8bc3aa80dc8703 0x7540e540dd84ba 0x9242d3422f83e2 0x8b43ae85a90b1e)) (q (w 0x8bc33e42498aee 0x3ec00a803504e6 0x19f41cf8380845f 0x5401a80fb045e) (w 0x4d430d4035886a 0x8be306838a81f7 0x173212ec63f0a39 0x10f401a4273860e)))) (q (q (q (w 0xdee1bd85ce8703 0x11321c7c1dd0b39 0xfac2b843e183ea 0x17dc209c56f081b) (w 0x13be33d859a88bf 0xa16142828f0835 0xfec20d813b0731 0x13ee0cb85608733)) (q (w 0x16e229ec2e10b21 0x172a2a5c2df05c2 0x174c2e285b5047e 0xe3a11fc7910c8e) (w 0xe3e22884ef0d76 0x17e42fe835f0a59 0xd7e2fc85fd0772 0x11d2128c2510899))) (q (q (w 0xd1401383fb0e82 0xb7c2b643fb865a 0xfec1d3447586be 0x8fc27e43a7868e) (w 0x5543af8532847f 0x82410783a7047e 0xe0421e8439065a 0x5561a18347068a)) (q (w 0x18fc07387870349 0x15642ab818b0a12 0x94422f85450326 0x86c1ce84fd00aa) (w 0xcc107834302aa 0xe0421e8439065a 0x6962a5870082ab 0x105425d832b044d))))))) (q (q (q (q (q (q (w 0x1540c986050e22 0x83c19686e709fa 0xa6c1cc8026847f 0x1704104834d069e) (w 0x10e40198461047e 0x8fe0aa8381087a 0x18fc3cb86330ae1 0x64c2ac85570a12)) (q (w 0x19f427e805504a2 0x55411f821b073a 0x10f41968381041e 0xa241af40558872) (w 0x83c1a183a90436 0x1d1a0aac439065a 0xea410d832d08ea 0x83c21c805502aa))) (q (q (w 0xd9a02ac4350702 0x154045815586d2 0x8fe1c080070416 0xa6e01882b909f1) (w 0xa6c05a863b0b81 0x82c21e820905ea 0x40e10d81028657 0xe0402a823f0656)) (q (w 0x8c2928366847f 0x10f4003808b0536 0x22c072820b05ea 0x17ea072c0070416) (w 0xb1c2e0429b86e6 0x39408180e50412 0x1561c08055047e 0x19ca033c0670571)))) (q (q (q (w 0x178431683eb08a6 0x3962fd85c30bea 0x3943ae855904a1 0x82410785450c12) (w 0x10f41cd83a1065a 0x10d402a83810872 0x40e296857081cb 0x52e1f0814b071d)) (q (w 0x14243be86e706f9 0x83c11fc3e10ab2 0xcae104800901ee 0x1012139c2730bcd) (w 0xd3c0c3435f851e 0x168c2a985a8830f 0x8b43b0818903a2 0x61c25d83698efa))) (q (q (w 0x61e34d82090436 0xe661a6834f004d 0xe7c07c80ff0ee5 0x1ac4004832b070a) (w 0x61c1cc832b841e 0x61e196869b06be 0x892033c06706dd 0x18cc377435f865a)) (q (w 0x142431f85770a3a 0xd7c0a585590aae 0x19c213832d074a 0x86c10e829d041e) (w 0x88a033c187004a 0xb2c02d84bb0efa 0x824107806706a6 0x61c0108025065a))))) (q (q (q (q (w 0x7541b5822480cf 0x52e00b83a501c6 0x89a066c6e70199 0x8fa0a5c20f0296) (w 0x83c0a5839f065a 0x19c0c3832d0012 0xe0421c80550066 0x922033c43d01ca)) (q (w 0x2d407c81910976 0xb1c0aa879f0042 0x1c0458209041e 0xe6c1058009087a) (w 0x2b622e80ac81cb 0x2b40ea836b0491 0x3e431d80e30322 0x1e3401080b5002e))) (q (q (w 0xe6c07284f9044e 0xbd4104820f0742 0x2b61058009087a 0x19f2072c39106cd) (w 0x2d420280f70c8a 0xe943cf80230042 0x23c00984708297 0x52a018c07d0062)) (q (w 0x82410d821d01ca 0x2421e80070116 0xd9a03ec0ad0416 0x3da045c08b0f1a) (w 0x18ec1d283690c8a 0x8c01080b5080a 0x84195402389f2 0xde42f5876b0062)))) (q (q (q (w 0x22c011839f0ec6 0xbd421e80ad00fa 0x15421c843500ce 0x1c004820b0412) (w 0x8e019820f0702 0xc4c39f403185de 0x16ec17085ca8067 0x19e1d0822680ab)) (q (w 0x5203ec39f044d 0x8c189843d0e7e 0x8c018827500d2 0x4f40d084d6802b) (w 0x7c40048439087a 0xad413a82f7041e 0x5401183130636 0xd410d80dc802b))) (q (q (w 0x125c1638439087a 0xc413a820f002a 0x5601183130636 0x22e2ed877f0bf1) (w 0x10f421c828909f9 0x9d401882270ec6 0x23e10780150046 0x23c033820f0555)) (q (w 0x5600a802304ea 0x52033c4970c39 0x5642a64015886a 0x1df43bd808b0886) (w 0xcc1078227073a 0x10f401a8209058e 0x8c13a82f70872 0x19a019c0150062)))))) (q (q (q (q (q (w 0xc6c18a803104ea 0x19e2019c0230066 0x10f421c836908c6 0x125c18d8313058e) (w 0xcc1cf839b00fa 0x8c13a8031002a 0x8e05785fa802b 0x8c17580af0be9)) (q (w 0xada011c44f0dbe 0x1a0422740318626 0x16d418385b88067 0x6e40ae81a6806b) (w 0x1f60db85dc80cf 0x3a2045c5190ab5 0x1afc33380a30056 0x1b742bd408f82be))) (q (q (w 0x2b636e85a48147 0x2d62d583eb0b59 0x158a06ec60f0b09 0x3741f586dd087a) (w 0x18d429c863f0ae2 0x3762bb85550a6e 0x127a072c2290b8d 0x116c22540e988b6)) (q (w 0x37621a80dc81ef 0x4f6283863f0c65 0x44c13480890105 0x1a7c085813505d6) (w 0x18d4250838b0d2e 0x14dc283863f0a16 0x15a2041c5390a7e 0x42c11482c1058e)))) (q (q (q (w 0x10940c9813d0a1e 0x10d419685770106 0x9f427582028107 0x189413481130112) (w 0x1b84250838b0d3e 0x145c31f85590a12 0x122409ec44d0aae 0x11342ac86c10216)) (q (w 0x37417283eb0106 0x37613f82028107 0x15ba0a5c4350be9 0x12c2041c5710106) (w 0x18fc28383cd0462 0x70c30f844682ab 0x150423b85390c7e 0x61e135837c82b3))) (q (q (w 0x1c82041c4390105 0x10f42d841918376 0xef42f983eb0e1e 0x20c21c86010bf2) (w 0x190c2d54083886a 0x12643928190836f 0x1b0a0c8c5070c7e 0x16f41f5844d027a)) (q (w 0x21e043812a827b 0x6e62db83310b71 0x7c62d4815d0b05 0x80e2d3815d0b01) (w 0x82e0d8819903ed 0xe3210ec15d0a55 0x442f042238452 0x442e942258bba))))) (q (q (q (q (w 0x24c0b942278b9e 0x10e40fa40918122 0x8c621c851c8127 0xc6211fc2f70975) (w 0x6642c241218242 0x1b74345858e8493 0xa76023849084fb 0xac40c2853104e5)) (q (w 0xaae18385ca84e7 0x110c22381b50cc9 0x2c405c806e856b 0x164c16a85948583) (w 0xbd60d8807485df 0xc562d182db0b4d 0x18a0c3c269030d 0x57c0da851f03b2))) (q (q (w 0x9a61f585cc80c7 0x19c218cc3eb0b79 0xd4e373832b8a22 0x15921afc3eb0bb5) (w 0xcae373840d0656 0x854091c1230b49 0x19c428785070252 0xcac2068565029a)) (q (w 0x8543ad41298dce 0x4a609485688657 0x15c410a83bd0dad 0xdae1de870e86d3) (w 0xde62de85a30632 0x8a42b3857706d2 0x20c1d08129058e 0x1734134836a8253)))) (q (q (q (w 0x1a921b4c5d30b4a 0x8541c585050c56 0x169c1af870e86d7 0x176a1afc3bd06d6) (w 0xda41af836b85a6 0x126c2f0435f86f2 0xe221afc36906be 0x18d4315802303a6)) (q (w 0xde2011c5050a12 0x15dc37380230656 0x8a4216819306d2 0x4a41af82c70cb6) (w 0x8ba011c0830742 0x16ec2fa8215036a 0x8c2d585ef0b96 0x52011c0830742))) (q (q (w 0xc4c1b282b70822 0x6441a941298046 0xcc435780730aae 0x17142d285b504d2) (w 0x110a039c6e70b92 0x334341854d01c2 0x8541b583bd07d6 0xc640dc86e0819b)) (q (w 0x1cc06685bd006a 0xfac3718704806b 0xb742f34073877a 0x97c175407380e6) (w 0x151c31a80730b7a 0xe841b4803504e6 0x99c15b40358106 0x14a4287820f0c7e)))))))) (q (q (q (q (q (q (q (w 0x15c41de83eb0216 0x5da039c2c70452 0x169c338850b0ab6 0x3860dc813c819b) (w 0xef41f5870f0199 0x8c373807301c2 0xb9404183a10252 0x176c16b85e6819b)) (q (w 0xb9403980e1019a 0x20c1d081290046 0x168432d822c8047 0x42c28a84cf0e62) (w 0x10b402782290326 0x17b439a82c9058e 0x8c2d985fb0b86 0x15bc09480830742))) (q (q (w 0x1b0408585708047 0xb1c11482b10a9a 0xf941f580f080e7 0x1cc15885470c6a) (w 0x117401a82b705ee 0x8c20780150106 0x8a416385e08047 0x1564360810b0ce2)) (q (w 0x17ec2e1879b0dba 0x1b9c1d080230b66 0x168a011c56f0106 0x684030403585a6) (w 0x10e401140618092 0x1ce06c86a08047 0x8c041c0110ae5 0x3e407f40238aee)))) (q (q (q (w 0x7440088576819b 0x23e0ec808e81b3 0x8e21a80230add 0x161a02ec05d094d) (w 0x8c21440e18772 0x4a6011842e81e3 0x155a09ec19d085d 0x5de14f85430e2a)) (q (w 0x2ba0c8c1950939 0x133433340b38166 0x68433e40af815e 0xbc2f641298252) (w 0x1ccc04281a8805f 0x4a422e80f0810b 0x4a621c86e681e3 0x3c40dcc2270b95))) (q (q (w 0x10bc0ce80d883a3 0x74e078808281b3 0x16640af81290909 0x148c1e1851f0a9a) (w 0x74c2f885d9053e 0x1dc40e880f10046 0x654057412981e2 0x19dc2c440af82be)) (q (w 0x442ce80b7015e 0x13c078802301b2 0x1c3a011c1290592 0x8c2f883c30126) (w 0x15dc078877101e2 0x5b410e84c28047 0x2be22b84288127 0x8a05bc4590851))))) (q (q (q (q (w 0x98406e4023886a 0x37607a830481b3 0x15d2002c00500b9 0xb4c2c8405d8046) (w 0x6e00d871281e3 0x21207ac76f0b65 0x9ac2ab863f09a6 0xbcc0ed86c50a86)) (q (w 0x2160ae85d30362 0x11741d08299082d 0x11fc06780028253 0xabc39981a702de) (w 0x18fc26982a50546 0x15642ab84c7090a 0x6c4186830f0a86 0x5dc2f082f303b6))) (q (q (w 0x5741ab82e5010a 0x10d402e801b065a 0x12140cf853482df 0xedc21886130a9a) (w 0x59c22e81290742 0xd42d9876f0b66 0x1d9401385a5086a 0xd141a3816f0b4e)) (q (w 0x16aa0b7c05d0036 0x5bc2e585d902ee 0x3420b7c05d065a 0x1ccc0338483097a) (w 0xc3c2ab863f09a6 0xbcc3628451061a 0x9c2fa812706da 0xcb4172808506e2)))) (q (q (q (w 0x107c1a2834706ae 0xdc42d54067886a 0x17400d816f00ce 0x1761d0842e8037) (w 0xedc2c481290d4d 0xcb439586c50022 0xd1c1a280270b0a 0x19e2c080230afe)) (q (w 0xb4c1db81290b21 0x1c7c01385a10d8a 0xcb422e865b053e 0x159c0118345068e) (w 0x18fc0da8230810b 0x2142bb85430aae 0x15a41b88023065a 0x17ba033c067086a))) (q (q (w 0xcb436283bd0872 0x19e033814b0046 0xd41d0845d0855 0x16ac2d385b30ede) (w 0x19c2bd85a5086a 0x19e0cf805c806b 0x1a62042c65f031d 0x3842c440d1832a)) (q (w 0x49e0ca855e81c3 0x19f433c843508c5 0x10f433e4129887a 0x15b416e85668297) (w 0x52c33b83a10aca 0x1c42094c1290297 0x21602d819f010a 0x16320b7c2690b95)))))) (q (q (q (q (q (w 0x1a2a0bbc5850e52 0x27c0fc41d183ea 0x76611285d883a7 0x16aa0fac3a50851) (w 0x6c01a40f581ea 0x6e0948423087a 0x114201ac11d0839 0x10f401142258df2)) (q (w 0x6e094801b0686 0xe4a011c3190b75 0xb1a094c3970292 0x22c2274227847a) (w 0xa341ca408b8762 0xe52114c1290cbe 0xe520a2c141028a 0x113209dc13f0276))) (q (q (w 0x244065413f8d9e 0x8b60d0824c8123 0x8be2d787090b39 0x6843038015085d) (w 0x12ec02481a10242 0x5421a83da8243 0x99e0cd818c8463 0x9a63a786030b15)) (q (w 0x14da0b5c16b0aed 0xb842d1426b843a 0xa8e3c08592851b 0xa8c16f87810b2d) (w 0x99e02b82668547 0x54e0a983bb0815 0x976212825d0a71 0x202152c68902f9)))) (q (q (q (w 0x14f42c94081813a 0x1594284830a813b 0xabe28f854d0ae2 0xa5c06f84b309e5) (w 0x8de1f18236852f 0xa46297867f0521 0x12c0d084e900e1 0xa8414f85d480e3)) (q (w 0x36c10f82bc8563 0xc160e580490892 0x2ca187c4630db1 0x93c00640b3837e) (w 0xc661e283c6849f 0x181a029c0530591 0xf72195c4a5043e 0x76c34243318562))) (q (q (w 0xcc415885c4868b 0xcc625a85a08563 0x14ba1a9c39b0ced 0xca21afc5470c6a) (w 0x48430384bb04ea 0x1364338412180e2 0x132c02c83f886cb 0xa0435440598c62)) (q (w 0x1c4405880908503 0x84a048c1a10d92 0x2c60d080710092 0x4a616280bb0251) (w 0x7740ca815b0165 0x6561dc85bc8167 0x24402d824f0599 0xf0c37d42138cee))))) (q (q (q (q (w 0xc2e185859a86d3 0x5ca193c3270571 0x13142c0436b833a 0xe061cd801c86f3) (w 0x4e6226813908a1 0x1cc21c4c4b90ab1 0x18d426485030bc6 0x87c02580188717)) (q (w 0x1c4210fc2b70572 0xeb4167438d8336 0x12c19182b88723 0xb2c09482c68097) (w 0x8ec16383490253 0x10e410683b48647 0xfcc0f2844e841b 0x8405c80cc83cb))) (q (q (w 0xaca05cc19d094e 0x13dc242862902d2 0x442dd40cd8a12 0x3b20b4c5bf0b86) (w 0x110a076c37106ee 0xf6410940bf817e 0x84e0cf87110302 0x10bc21683a108c5)) (q (w 0x3de19080f68727 0x15ba1cac3370a85 0xef42b840118022 0x3ac1478128872f) (w 0x157a094c39f0472 0x1d420b6c53502da 0x1a942b4439983c6 0x159a1d3c5710aca)))) (q (q (q (w 0x15a41d0856505a6 0xa9c2b543b1815e 0x5b4190871c8777 0x14ac16b84c30ada) (w 0x157c15381270362 0xdc429a856b0ac6 0x158421a83b1086e 0x15a4057839b0ade)) (q (w 0x5b605783a10aca 0x77422a83eb0e31 0xb5e2b084cd0ab2 0x156436087070595) (w 0x158c21985710732 0x774068804f086e 0xb5c2af856102da 0x346057839b0ade))) (q (q (w 0xae415d8325092d 0xcb416482c700ca 0x115c33c842d01a2 0xeec2b442c7815e) (w 0x115c36c8435058e 0x15ac150856685af 0x81a16bc43505ae 0x10cc2b8822b04ae)) (q (w 0x10dc0be8563011e 0x108424684cf091e 0xb5c0ad833903ba 0x157c0938371042a) (w 0x10d42b580d10ac2 0x1b64057839b0ade 0x115c33c408f88ae 0x2bc1d08565011e))))))) (q (q (q (q (q (q (w 0xcdc2b5408f8ace 0xb1c030816c81a3 0x23c05783a1001a 0x1982047c4570db2) (w 0x39408540af8252 0x1240e640e58da6 0x2be1cf80ae8253 0x5b623982c50de9)) (q (w 0x8f437280bd0109 0x13fc0b640858c12 0x67c3728609010a 0x2c41b186d0810b) (w 0x32a058c1a10976 0x1bc03682c1008e 0x93c217416d831a 0x16c0cf860902da))) (q (q (w 0x5f6195810682db 0x19e204ac0490129 0x18600680610162 0x2c615383890141) (w 0x1d9a0c6c3490dc9 0x67c00680050122 0x147c0c2400580b6 0x6160ee85788123)) (q (w 0x81e22685430ef1 0x15ac115c2ff0acd 0x1e003807e849f 0x2a020c0410015) (w 0x11400540438086 0x11619080e88017 0x24203fc44104e5 0x21400240918882)))) (q (q (q (w 0x3a61b485ae800b 0x77e1f481df089d 0x3ea12bc1e10c5d 0x4b424340fb82aa) (w 0xbdc01f42738506 0x32c22c81d4807f 0x1c436880570032 0x72c006806d023e)) (q (w 0x93436c8049012a 0x8b4030406d833a 0x72e19d86488197 0x62a0eac6370141) (w 0xfc4123418b8806 0x9d411042478cd6 0x1c422e81cc8583 0x7120e6c0490db2))) (q (q (w 0x5401841c58606 0xc60cd8106802b 0x10020e9c1e103a5 0x5b41d342c58696) (w 0x184c2a686c10ade 0x5b42c042c7872e 0x1b7c2c1858506ca 0x340e68565058e)) (q (w 0x81402e845d0dce 0x1762b0819f0db2 0x18fc1be803f0885 0x12742b0403f8a0e) (w 0xd142bb85010c7e 0x64c2b985630a6a 0x67e21d877c82db 0x56c0ee872f0c25))))) (q (q (q (q (w 0x15840cfc55f033e 0x10bc291816d0326 0x2de05b8577016e 0x15dc2b08127033d) (w 0xe8c05b83a5010a 0x157c1c08562824f 0x49c22c81f5086e 0x4cc1be40b7816e)) (q (w 0xfa428486110682 0x1c3c2a680a707ce 0x140403182150d8a 0x15942bb856702d6) (w 0x15cc15f83570ac2 0x19e404284590ac6 0xe9433b40a7816e 0x29e0538127816e))) (q (q (w 0x774137843b0ae1 0x4ce22185470c6a 0x1ce12a80730565 0x4cc2c8843b0615) (w 0xf0c221854d0a12 0x15cc2b3843d049e 0x15dc0938085014e 0x29e05b867908b2)) (q (w 0x181c1b0831f00d1 0x19e433b80a70976 0xfc2ab4069816e 0x7ac2fd403f83a2) (w 0x45c20c40a78bfe 0x85429640b7828a 0x6840388128822f 0x15c41f1857280e3)))) (q (q (q (w 0x4a616082ba824f 0x19e2099c4370ac5 0x10ec2b14145860a 0x67e22e867882db) (w 0xadc15c806500a5 0x55c00b820c80a7 0x19633f84da802f 0x139c159802908d9)) (q (w 0x984108825a8053 0x29430884ed0052 0x1134228813907ce 0x151c31a854d09ee) (w 0xa617683c30886 0x8b42b980110aed 0x4e61af82b4814b 0x58e1bb81630a55))) (q (q (w 0x11a20e6c1b50d95 0xc0c36541d185ee 0x7d621c856a83d7 0x6600c82870ca5) (w 0xff2102c00b0571 0xe5c234405f80be 0x10f40468006849f 0x2e43378141035a)) (q (w 0x3fc32280d501f2 0x692003c6ad06d6 0xfe40ff408d8e4e 0x3fe1a482268173) (w 0x18d426a86bb0051 0xf0c05f84430a8e 0xeba014c2ff0542 0x138c37b81ab0212)))))) (q (q (q (q (q (w 0x7c016802b097a 0x7a4054828304da 0x185c28181e30e62 0x16c2015c4d302be) (w 0xa1c10f402d85e2 0xed4138820c817f 0x24604884428213 0x49a0a0c3970885)) (q (w 0x2407141ad8872 0xfe438180268013 0x13c39841e38d1a 0x121c1e541ff8596) (w 0x87e2768610841b 0x182113c27308f5 0x7f2030c22d00da 0x120c260406d84e6))) (q (q (w 0x9860ed84c484b7 0x9c62b482d90ad9 0x3e2139c6ab0ac9 0x2f432f40d581aa) (w 0x1a205ec28b031e 0x7409940f9815e 0x116433c855f011e 0x10dc2bb41338aee)) (q (w 0xa1e16885688507 0x15ca145c0af0ada 0x6c2b5832f0052 0x10ec0a042b3855a) (w 0xc1c2ab863f0577 0x12140ad85608583 0x6140df82650a9a 0xa4415082c108a2)))) (q (q (q (w 0x15bc1b88307065e 0xab400d856b0cee 0x15b414582b30742 0x159416e856c830b) (w 0x1b340a04185830a 0xb740114265824e 0x614220830e8047 0xa2c156814a8517)) (q (w 0xa2c1cd85228297 0x19c0114291830a 0xa2c0df813f0876 0x15ac19782f30ac6) (w 0x6142b683070296 0x19c2be40238522 0xa2c0c2802305ba 0x141c240238ada))) (q (q (w 0xab4011819d0726 0x15ca002c1850882 0x8e05780118022 0x19e0ad81dd0321) (w 0x8e00281790045 0x15a4014c3370051 0x10f42b58573015f 0x8e002802302f2)) (q (w 0x157c011801d0ac5 0x140bc8441014a 0x10f4057856a8047 0x142b980690746) (w 0x85406640a58046 0x6fc22385650a9a 0x15ac1b882a105fe 0xab412c801b0ade))))) (q (q (q (w 0x14052855f0046 0x31c02b806e814b 0x140cf80a480df 0x4e2066c573015f) (w 0x2bc19b82650876 0x4fe2b4856b05fe 0x12b408280df04a9 0x121c0d381fb0aca)) (q (w 0x1424268816308ee 0xcf419f83e90102 0x18c2a685470aa2 0x6d428086c50e1e) (w 0xd5c1e1815f053e 0x15a405281670046 0x1421e8563068a 0x33409f856901e2))) (w 0x638046 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,218257487577106),(2,136904231067733),(3,75264118629071868363464885),(4,13087637669),(5,959373385405841557),(8,16108011645),(10,1062977620265361621),(11,71939794188728552522105002),(12,1013427027637010588),(13,136904634491092),(14,16106610741),(15,222656339492894),(17,136902687563861),(20,563012081935900757),(21,1032557456617149014059281473570),(22,1117010369560657978),(23,1135039062929571936),(24,117110606323893),(25,563010433809350718),(26,77380144848956864553525421),(28,12765570287955625025562),(29,1697925786579460155),(30,6896702635951683641015367725449234),(31,594281949503891597112048894007),(32,106664775925909),(33,117111008805013),(34,9335137992517187444937),(37,123709353795741),(38,104465886920853),(40,93694961005834405559975955),(41,8486493184036211065017),(42,1035944475950522470),(44,132506655056073),(46,9187564044874708656182),(47,8818602140153620652183),(48,1121523315103973557),(49,1121513967174262869),(50,1724947384008138837),(51,228712847433781),(52,1121528263711842504),(54,963214068725200084622234615838),(55,1013411083510341768),(56,1121519466813235336),(57,59157542287310640247432157202674688068),(58,4464382312605236477972),(60,210013633863759),(61,14094348402495188680798),(62,1080981572541161584),(63,14020579461491594838141),(65,16107151463),(66,136904701567159),(67,792373507637423628018109480989),(69,4058770143806306730046),(70,8523404686582072402041),(71,16980582641),(72,14020534418896506036332),(73,242661032893111665791353634836),(74,117110270763172),(76,1878054926186668087),(77,1135028614817333413),(78,954873084380127286),(79,25635856415),(80,210012828524606),(81,1720477324317409332),(82,136901278277717),(83,13356577748428912558122),(84,14094708618988599263263),(86,1720491618371223636),(87,136905371918421),(88,463920795237204018),(89,68723168157716),(90,1053968769125048378),(91,72846562344937564434727083),(92,8892375605648637223070),(94,8228144178216016732310),(95,1013427027637084332),(96,4464621033075992297528),(101,1121523315103940789),(104,14630510679),(105,2804139310576214229020),(106,126455515504805),(108,1486240109874995269),(109,139101912670389),(110,8523364145387386757278),(112,1080992565509857332),(114,1720571884666183783),(116,114856808138283408859815994),(117,127008492937417),(118,161634853437479),(122,1135039062929260602),(123,9335137998564702724284),(124,1121528264114577623),(125,8458710699116233602757410766962716),(127,127008694264015),(128,1058459173606678686),(129,195728774103108),(131,117110606332085),(132,8781713157805254959274),(133,196819762864198),(134,1441185969377484837),(135,1369155863465828398),(136,68010010358603125854814358),(139,1603340848153141321),(144,9298280532616427249800),(145,954865387798429759),(146,14094366441084967092286),(147,16108044399),(148,995412629060599956),(149,96725281694003296756662304),(151,120960574906568),(153,16711950460),(154,210030746722351),(156,8855274924975223193692),(157,127558852419759),(158,136904768413877),(160,208922913775708),(161,9298280541413258485941),(162,1139547609218228405),(164,131405465313438),(166,1135009372893577279),(168,911217564834510596294926811183),(169,1657386792662163501),(170,229256563843149),(172,1697925783156621341),(176,13135396890949712240684),(177,227054654545955),(180,1135039062929375304),(181,16913399917),(182,1925178),(183,1053968770869878868),(187,1135039062929211444),(188,136905372737737),(190,959377234099372213),(191,213862461562910),(192,118209782390950),(195,195719647174733),(196,1080992565913092202),(197,1044962119492493478),(198,123709488226487),(202,1053952271551668296),(209,9150544430646875824292),(210,123159531028601),(214,16107921519),(219,14020561426196525269084),(220,1135039062929473620),(221,1711436584387567645),(226,1711436583984865309),(229,25636331551),(230,563016480049291320),(232,995364245246672952),(233,1720550983542964255),(234,207264049455166),(236,1135039062929490006),(239,25636511791),(241,8892375605649576747166),(242,210013633601583),(244,14094708618988599263279),(245,4612231004014105788445),(248,1008908583192756275),(249,11806353107469419905080),(250,1925210),(255,11437949708475417690167),(256,26106159122),(257,963872586918969395),(258,990909029030469794),(259,1720507014487425118),(261,11806461176817845182512),(262,29017208394613598349279262),(265,9187487473233871429813),(268,210013230948383),(270,1860040527677186101),(271,181974409265182),(273,196825936879654),(274,563009333357953084),(275,33551196717980477080977436),(276,1044962120968954014),(277,116556621914203),(278,136904701452469),(279,767595366769121160316886384678),(280,1080992569067528389),(282,123709488226505),(283,199019188805706),(287,14295670877),(290,115455957953430488042815518),(291,1720571877149917263),(292,1035926878462722105),(294,136904701452472),(295,1053911040402358328),(296,1720503715952541790),(299,25636298783),(300,136905372786913),(301,167680623869980),(302,8855491066420986871864),(303,109963645616191),(304,441402797100326962),(306,1080992561818746972),(307,104465887043743),(308,136351657132089),(309,1697910941091848245),(310,51509836397080758508655971241354838034),(311,210014305083454),(312,15034138745),(313,13577704420305493917793),(316,25636249679),(317,139103322153108),(318,210019204644974),(320,4612172439626495483952),(321,1532028),(322,9445818463006825767088),(323,14362091605),(324,14363033721),(326,900822188176351290),(329,136355146301539),(330,14429904991),(331,1947311891813782304175705966288930),(333,138554169589859),(334,123709756711069),(337,1693476619422187641),(338,767594764003532456677125578802),(340,218259165700130),(341,8486457105753718923357),(343,70729539708097373617692731),(344,119861130461267),(346,1711499812279394396),(349,208919759659100),(354,123709488029855),(373,210013902397502),(375,963886880704634934),(376,963886880973070394),(378,4464377809005609107476),(382,104575662488404121520398365),(392,29017651170518961221894172),(394,963880283903303738),(395,1135030265761988729),(396,213312839983132),(398,1053965472335077482),(401,1044962122244219075),(403,139102516510868),(408,1135009372893061174),(410,25636380703),(418,12483739711),(424,123709353722004),(425,136905372786869),(428,210013231226939),(429,210012828319775),(430,14228070487),(438,126456320278591),(442,1720437187243892823),(444,64684172618651991707910194),(445,9298240000219713241181),(450,123159665344712),(453,1860104847563882551),(454,118210252169397),(455,1720507014755827806),(456,1013428126947328150),(457,1135044010329055416),(458,210012828524603),(459,15704498285),(465,16107651252),(467,1612417323822022759),(470,123710025162926),(479,1603340297793282121),(489,132507057873052),(490,963886874597425235),(491,139104396091548),(502,25502392365),(506,33854018603831621241389086),(508,132507192058014),(510,131407411994782),(521,15705358447),(562,14429904967),(563,968378385838825631),(564,563016481123303480),(565,216058464321554),(566,26374594578),(567,220457182003228),(571,3547457),(572,210014103625815),(573,213310356422684),(574,216059135492124),(575,217708402933788),(576,544997684500004920),(577,222656205258780),(578,231453774987314),(579,213860246470686),(581,217708537167902),(586,1765621064811290657),(587,128106796474565),(593,1085494518890553545),(599,3252517),(600,195720318345284),(603,3252519),(605,14765695157),(607,1071983719337238694),(610,441402797100351538),(612,3383607),(614,3449143),(617,3416379),(619,101167217787028),(621,1711436585126027349),(622,68727597834293),(623,210013231210555),(624,3416411),(625,229254751731762),(626,128655343566911),(632,1441211808303480877),(634,3416405),(635,3449173),(637,12214804537),(640,208915598811195),(643,3416421),(644,3449189),(645,3481959),(646,25300811835),(649,210014305083451),(651,3416427),(655,208915598770235),(656,11437526295343385591830),(659,3481969),(662,195720318378052),(663,210019204644958),(666,102266796671027),(669,563016481123008565),(673,25636356155),(676,11363464596172743024660),(679,210013902397499),(682,25234407545),(744,136354475983060),(771,14295793845),(772,14430027959),(773,544989436484976690),(776,215509513912350),(777,208915598770229),(778,74962256307204769859534900),(779,210014103363639),(780,3088695),(781,2878034374362090684444),(784,210013231210551),(787,1630365194897940522),(790,138550948364351),(792,127008023060630),(794,3383679),(795,3137913),(796,544997684231520312),(798,210013231210558),(799,3416445),(800,1040453574143271062),(805,25636233278),(806,25569468472),(807,25703686200),(808,3449209),(810,1040453574143320214),(814,563010432735363132),(815,113262516822174),(822,1035941177416278213),(827,16712007861),(828,17181909173),(829,25636356151),(830,15033909428),(835,27918278712),(842,208915598639157),(849,195720251088973),(858,195720318378020),(859,1044962120432017571),(861,210014305083486),(863,1414164371814653978),(864,3449191),(866,68726725263419),(867,128654940856372),(869,563016480049299512),(874,25233924149),(876,17181909175),(878,25636487227),(882,14899929271),(883,15705358435),(885,851282596235452572),(886,1396148323836420134),(887,1053944575775555645),(888,122608365813934),(889,112712626946228),(891,1414163272303042586),(893,1711436585126076507),(894,1053958868621434964),(902,12080586809),(903,68726859595835),(904,118210252177591),(906,1878054926186668085),(907,1085496718383702214),(910,14765694997),(911,441404446032224311),(912,2878034383708946268188),(913,210013029621791),(914,208915598368813),(915,127008023060663),(918,900818889641467956),(920,1396148323836420118),(923,963880283500650548),(925,2072666),(926,563016481123033144),(928,1071983718196240559),(929,66527835938872),(930,115456548321307236879417374),(941,1603410125640409156),(943,117661972889721),(948,13135216819544397938756),(958,138554573144173),(960,25233924151),(964,74962256307206961366515768),(968,1053958874460004458),(969,1135024768069632121),(973,1135035764393869423),(976,918837140468826260),(977,968382784556425378)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2441914,get4 s2441914 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2441914 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x20605781270e1d 0x202032c0650141 0x15ac21e85630872 0xaba032c3c300ca) (w 0x10f42b18439072e 0xb4c12f40818046 0x194014856b087a 0xa605785730046)) (q (w 0x153428484f700e5 0x15ac15884db05fe 0x16dc04083c3042a 0x18c0ce80290bba) (w 0x2bc0528023055a 0x2bc011800500d2 0x121a011c567000b 0x2ca014c1cb00f2))) (q (q (w 0x3941d340638e3a 0x5e404140658ae2 0x18d42a686c100ca 0x15bc1cb86130a8e) (w 0x19400e816c80cb 0x5414e83d2803b 0x15a200ac45d0852 0x15840ad81dd0162)) (q (w 0x19400e80150ad6 0x19c2b040158046 0x14a032c6950c7e 0x10b400a806505ee) (w 0x740bc802308ba 0x15bc00e845d0db2 0x157423b81f2802b 0x1adc19187a2803b)))) (q (q (q (w 0x49a029c239073a 0xfdc20c40658866 0x1ce1d686e480cf 0x1e61b8824701f5) (w 0xefa040c50d0849 0x594001408386e6 0xe0b184e30916 0xd62052c23f0d95)) (q (w 0x9b200ec1db003a 0x192c0af802b0002 0x135c32080408003 0x8c2bb402b81e6) (w 0x184c2af4023886e 0x2be23c85570c7e 0x40a058c25901f1 0xbdc28482b7041e))) (q (q (w 0xcdc23c82650ab2 0x15a4059c127072e 0x1a066c2590162 0x8d40e3802703da) (w 0x7641d282c5017e 0x11040bb80b3027a 0x8c21d80cd002a 0x8c2b5817b00ba)) (q (w 0xcbc13240078876 0x10ec059c56d05f6 0x172003c0070ad6 0x8c0bd80070876) (w 0x15aa003c43d0506 0x32c011405d887a 0x2bc2b440cb800e 0x96421e856b024e))))) (q (q (q (q (w 0x2c421d80cb0266 0x10dc0598576815f 0x2c602e843b015e 0x15dc05782fb0ad9) (w 0x15b2059c0b1011e 0x2bc00385610c42 0x2cc22185470c6a 0x174058808f0aee)) (q (w 0x10ec1cb8282815f 0xb740ca40af815e 0x1c01f85608163 0xe5c01180af0dce) (w 0x34a01fc2830876 0xecc1c18089019e 0x145c107844507da 0xadc03185090c7e))) (q (q (w 0xbdc2ac855704c6 0x15c4019844f0116 0x1c373856103ba 0x8c21d8397015e) (w 0x104c01f808f0aee 0x1df2003c43b015e 0xe8a011c43b086e 0x4201fc1a1000e)) (q (w 0x46099803f049a 0x89438781ad01a1 0x76c0da856902d6 0x4cc22080070ac6) (w 0x157a008c01100d2 0x440998259002a 0x4422e842d0342 0x56003867c8023)))) (q (q (q (w 0x3400881210022 0x15dc0028567011e 0x442b64005811e 0x18e2198462807f) (w 0x4404783930009 0x1a60038060800b 0x15ac17d832f0271 0x1b72044c007007e)) (q (w 0x158c2a38635035a 0x10e4118408b800e 0x10e403f40af856e 0x22c15a82f7015e) (w 0x1c2bb80110112 0x440a1867706a6 0x1841c2407f86a6 0x1860038011045a))) (q (q (w 0xc62044c0b10df9 0x1c7c17e80770402 0xbe419782a10072 0x22421c856b0ace) (w 0x156c270852704e6 0x2142b086170aae 0x1c2b18069045a 0x23c2b98061007e)) (q (w 0x23c032403980fe 0x18a01cc07f0072 0x440d08679000a 0x5d404d82bc80c3) (w 0x1c40038253020e 0x1240d0842f0022 0x19dc01c83a480c7 0x1584109828680cb)))))) (q (q (q (q (q (w 0x159c150832f0e3e 0x1c2b1801b0ad6 0x184373803f0022 0x51403140078072) (w 0x6840028065000e 0xed2002c011002a 0x4a41024007825e 0x142e8400b8016)) (q (w 0x5600283a88023 0x162a00dc0050be5 0x142ef4039800a 0x1860028600807f) (w 0x17e2031c0050b3d 0x142ba4065800a 0x1c6002861480d3 0x1e2203fc0050345))) (q (q (w 0x141494085800a 0xb6002802c8113 0x192002c00504d1 0x1e4c03040658f22) (w 0x6e124801a8117 0x18a030c31700c1 0xd342b5408f85de 0x2be189856a8137)) (q (w 0x15aa058c3430ad5 0xd3c2b540b3868e 0x33618d856a8197 0xca2068c2e5087d) (w 0xb941aa40d385ca 0x6040a3838c81bf 0x3c6079818a81cb 0x1b92049c15d0125)))) (q (q (q (w 0x2f602d8609017a 0x152207cc4fb00d1 0x40e01c8063000a 0x60402d86f10055) (w 0xae0cd838d01ca 0x26e065809b004d 0xfa065c17f089d 0xa9c10484c903fe)) (q (w 0x40c04982210986 0x18c01c80050de6 0xdc0248563035e 0x18e21b83210572) (w 0x40e20d811d02ad 0x1d0424b80e50de5 0xb1401383f903c6 0xfe43a04105856e))) (q (q (w 0x92c01a4107804e 0x182433680190532 0x112c13d82b7012e 0xa64081403588b6) (w 0x3f607e81aa812f 0x5d40b9811f064d 0x12ea081c0490326 0xdd42d74121864a)) (q (w 0xcdc050854309ca 0x177428985a6824f 0x942093c1270bb6 0x18d431e4129865e) (w 0x15b421283450a6e 0x1a40818031086e 0x33625d80cd0642 0x16a2081c1db0b5d))))) (q (q (q (q (w 0x48406d412f83b6 0x14d417a40cd819a 0x1c40028437010a 0xdc15b820f019a) (w 0x1a4219832104f6 0x216363837880e3 0xf5c07b81af00e9 0x14d40028037008e)) (q (w 0xae406dc437019a 0x1cec2198321010a 0xd1406684370a6a 0x1cc2042c071086e) (w 0xb2c02784250c32 0x36c10485790af6 0x1bcc15b80050442 0xae402383d701ee))) (q (q (w 0x21406684370642 0x224031400580e2 0xadc02383d701ee 0x10cc39d80050572) (w 0x35a002c32100e2 0xa1420d80430292 0x46408f821b04f6 0x3dc15b81cf0dd6)) (q (w 0xdbc06480c707ae 0x116c21b80450532 0xc84066800500e2 0x161c070852c800b) (w 0x156428486510daa 0x10dc107873b024e 0x10cc19082b7019a 0x18dc103406380d2)))) (q (q (q (w 0x18c4164832d084a 0x19b400a822880e3 0x2140388068810b 0x63c0c9804d03da) (w 0x9c13d804301de 0x182410482c5031a 0x18c02d8321056e 0x5741304027800a)) (q (w 0xe401f85630112 0x168c1b980928073 0x6bc01b82db0b7a 0x9ec02383d701ee) (w 0x33421b84330e6e 0xfe013873b054e 0x66401f820300e9 0xdc21b80cd0e6e))) (q (q (w 0x11c1eb80f7035e 0x1cec01c802704f6 0xde0668433086e 0x3dc012828f012d) (w 0x32406383d701be 0xc84022829906de 0x9c01b873b08b6 0xf5c08280f6804b)) (q (w 0x63402382090482 0xadc13d84370c12 0x9400280270642 0xd402383d6806f) (w 0x9ec1908053046a 0x140138025006e 0x9633d8596800b 0x1c52013c0810b51))))))) (q (q (q (q (q (q (w 0x1dc174849508da 0x11dc0d4820b03f2 0x14dc2a084d30c6a 0x4bc0d884250a72) (w 0xcbc0f885a90b06 0xb8c01340358e1a 0x10dc39d870d006a 0x137a01bc0cd000a)) (q (w 0x9c01b85a30c9e 0x10dc39d870d006a 0xd603480cd000a 0x1afa01bc00504e1) (w 0x14e426984e305d2 0x4bc2f28371084a 0x3ac0f885a90b06 0xe6386832d065e))) (q (q (w 0x4a2013c70d004d 0x9c29787270866 0x10dc01b873b0072 0x193c0668005006a) (w 0x1603480cd0e1a 0x1a42b382e10ac9 0x541524027800a 0xd61ab8244802b)) (q (w 0x120413c82170419 0x1414440378182 0xe3201fc0690073 0xf8c13e826f03ae) (w 0x9dc06782968087 0x8dc313840902a6 0x145c29386a30d6a 0x15642ab855b0a12)))) (q (q (q (w 0x59c1f183b90086 0xd5c2b385730ae2 0x6643a140438486 0x11e1d680ea808b) (w 0xda026c3e30311 0x28c137819903c2 0x155201bc3b903be 0xd5c01b85590ca2)) (q (w 0xde2b9804d0486 0xdc2c380450b59 0x10c2b38573009a 0x9c21b803f00d2) (w 0x7e2013c433000a 0x11a01bc1fd021e 0x195201fc2390e82 0xeb2021c03f00be))) (q (q (w 0xfe01f804307fe 0x15a2021c0b10dc9 0xd1407c842503aa 0x1d12022c73b086e) (w 0x3f2023c1e906e6 0x122c27182a905d2 0x17342d283ef02be 0x57c2b1404d89a6)) (q (w 0x13602682a109c6 0x72c026841f008d 0x132413e852f0c96 0xe1c29c85370c6a) (w 0x101c0cb8425032e 0x1cec00284a3013a 0x10dc1a28045004e 0xa8404c80b4808b))))) (q (q (q (q (w 0x14dc31a812504fa 0x1cec21283450a72 0x1143738437000a 0x3e42124047832e) (w 0x166417585590ca2 0x10dc1a280470b36 0x1160348433008a 0xaa023c2d50ad1)) (q (w 0x1360228039086e 0x15c41b9821d0e59 0x155429b82a1051a 0xe402680530ace) (w 0x9c00284370e76 0x153c2ec4027808a 0x94419b85db0b4e 0xe340cd80bc8073))) (q (q (w 0x1140028567008e 0x66432780ac808f 0x80a026c57f02de 0xe42ac848505aa) (w 0x9ac21240398542 0x6e2c2801b0b56 0x14fc28584650215 0x161c38a85ac80a7)) (q (w 0x6c2aa853900a6 0x13415086e70072 0x9c0228005008e 0x1a421984370e76) (w 0xf04086837e8037 0x39c11182ce804f 0x15b201cc18100b6 0x234138401b8036)))) (q (q (q (w 0x159c16f801a808b 0x39404d4005800a 0x14034401b8072 0x17243108592800b) (w 0x11e05482448073 0x13606181b303f1 0x9601c82df0049 0xf52029c6510545)) (q (w 0x3540c0405f8542 0x1640d2406381ca 0x1d605880ea80e3 0x22a03bc0050aed) (w 0xe7405b4081800a 0x7d41cb40858532 0xbec062812a8113 0x12a40df86950396))) (q (q (w 0x714241847d0982 0x150431f863508ee 0xf3c21285390a6e 0x22e2af8077079a) (w 0x157c045853b00ed 0x1dc044853a8117 0x182044c08b0abe 0x9c2030c00500b2)) (q (w 0xc04234408b80b2 0x13742af408d8792 0x87a044c08900ee 0x4c413f80d90156) (w 0x29c11b86bb04de 0x1420385fb0ed2 0x145c29b863503ea 0x24e21285390a0e)))))) (q (q (q (q (q (w 0xa423d81c303d5 0x25e21285370c6a 0x55407d872106b5 0x18fc3928371048e) (w 0x2640de81ea8133 0x18d429f850b0a72 0xdfa04cc4250a6e 0x26e1e784450226)) (q (w 0x70c26080870d95 0x91c09a8079003e 0x96c01b401f86e2 0x7c04f81e102b2) (w 0x18fc04d854108ee 0x14e40aa83710a0e 0x18d429f850b026a 0x11a200fc4250a6e))) (q (q (w 0x7a01bc3cd0612 0x142d9401f880e 0x27600285e0810f 0x17b204fc0050b85) (w 0x142fa40a3800a 0x2a600285fe814f 0x1682055c0050ba5 0x142fd40ad800a)) (q (w 0x2d6002862c8163 0x1e6a05bc0050299 0x141bd40bd800a 0xbe002802e8183) (w 0xa6a061c0050371 0x1419840c9800a 0x33e0028168819b 0x34a06ac00501e9)))) (q (q (q (w 0x1406840d3800a 0x2260448068800b 0x119a008c0710021 0x28404e407183de) (w 0xbec2e440d1816a 0x6ec10c807881af 0x1c3404440d98c7e 0x3a42d4408980d2)) (q (w 0x37e19f872281b7 0x1bec22182ff0b91 0x3a60f3835a81c3 0x16aa077c1670111) (w 0x25200fc0d5003e 0x73206ac08900c6 0x207ac089047e 0x18d4264844f0432))) (q (q (w 0x2dc21285390a6e 0x604380a3015a 0x18fc39280d90ad9 0x7a4199861a81ef) (w 0xdc0dd821902be 0x3dc2f2859900f6 0x14fc285863f0e4a 0x14e429b84c90c6a)) (q (w 0x3540008563084a 0x7d43ad4001857e 0xde05782b7041e 0x6dc0da82e70ded) (w 0xdc2b180990b32 0x134c31f80010a5e 0x14e428385370c6a 0x603b80d5084a))))) (q (q (q (q (w 0xbe01782df0185 0xde2f282ab036d 0x142c2b180990035 0x18fc01b80890a7e) (w 0x6e00084250a72 0x6c05182df0155 0x25c021401b8002 0x18fc04d81550036)) (q (w 0x18d409a85390a0e 0x109429f850b0a6e 0x89c0fb401b86e2 0x1c942a186dd03a6) (w 0xc3431f863508ee 0x14e429b854102b2 0xde0da8425039a 0x16ac1b6807b8b96))) (q (q (w 0xf200dc0010036 0xf44108800f030e 0x124c28d816508d6 0xa40b184e30c22) (w 0x13c40fa82a101d2 0x14e427a85070156 0x91c0f2854108ee 0x18e41b8853f0a16)) (q (w 0x18d436e80bd05d6 0x3bc05384250a6e 0xa840748002801f 0x3c258821103ea) (w 0x91c05a86dd017a 0x141c285863503ca 0x109429c853f0a6e 0xdc400080ab010e)))) (q (q (q (w 0x3e00d8003814e 0x164c091815f008d 0x4d404c80d9006e 0x142c31a84c90e4a) (w 0x14e429f85370c7e 0xd1400082bf084a 0x1ec0078003003e 0xc1a28001003e)) (q (w 0x2bc25d4001801e 0x292007c2710007 0x169c12b80790386 0x141c31f809b0002) (w 0xdc429f850b0a72 0x22421285370c6a 0x76c0e980348037 0x56200fc5d7036a))) (q (q (w 0x6f4052402983b6 0x36400f80df00f2 0x11dc000801b0132 0x141c31f809b0a82) (w 0x14fc28581350a72 0x109429b863506e2 0xa403c401b8112 0x26406c801f01be)) (q (w 0x26c09a801b05e2 0x18fc285863508ee 0x14fc29b85410a0e 0x41b884250a72) (w 0x2841e683108037 0x18fc31a87250a3e 0x14e429b8029003a 0x6d421281cd006e)))))))) (q (q (q (q (q (q (w 0x16ac1b685d9003b 0x2f200dc0010036 0x18d436e80d103ea 0x6c04384250a6e) (w 0x45c2d140018002 0x47c1a8401b8b4a 0x22402480950062 0xa617080aa803f)) (q (w 0x36c17d85010bd1 0x12ec0444035856a 0xf611f82b4806f 0x135a023c08b0001) (w 0x1ee024819b01e2 0x1ea008c0110001 0x93a03dc089073a 0x10417b82330e2e))) (q (q (w 0x15c378806b06ce 0x3c401080c704ce 0xa641ce819b0172 0x860448001008e) (w 0xbfc2d283950b89 0x22402583d28083 0x47408d807e80af 0xe7402b8067017e)) (q (w 0x22202bc0890532 0x15c00280038006 0x1ae00080470042 0x1c5c042813b002d) (w 0xa641ce83f700ce 0x53c140802c802f 0xb605983f90832 0x10640a7828105e1)))) (q (q (q (w 0xb41b380c707f2 0x11a2016c001011e 0xbdc0e640678456 0x19c1cb802d05e2) (w 0xa641ce8059072e 0x11c00b806b0042 0x1b14178402d8002 0x1cc41618568808f)) (q (w 0x11c28f854d099a 0x1641db808f05e2 0x840358001005a 0xb639e82f08043) (w 0xee2d2803b0b9d 0x109429c863f0079 0x30201ec0890042 0x18fc15a80910786))) (q (q (w 0x403a84250a72 0x72023c03d0042 0x16bc01085dd0206 0x6d412e401d8042) (w 0x840fa804705e2 0xfc0204047807a 0x18fc31a82b5006a 0x421285390a6e)) (q (w 0xd6023803d0042 0x11c01a839700cd 0x14042c74035807a 0x18fc2648521045e) (w 0x12fc29c853701ce 0x13c05d83fd084a 0xd1401080eb0c62 0xb401fc001006a))))) (q (q (q (q (w 0xf0c00e4041807a 0xe3a00ec03f0082 0x4075832d0c9e 0x8600e80350042) (w 0xe5c010803d0059 0xbfc06b401d803a 0x40408480068043 0xf4c083823b0016)) (q (w 0xfdc07f804b058a 0xac00040078112 0x3340fb400b8112 0x4dc096804f0306) (w 0x72c19683f50592 0x11dc13e852f0c96 0x14dc2a086350992 0xe1c0058345084a))) (q (q (w 0x420381f50756 0x2c07a83148017 0x74005875f003a 0xbfc01b803a8017) (w 0x18fc0fa82b505ee 0x2e00584250a72 0x224005823f0281 0x3c044402b8c9a)) (q (w 0x1bbc0da801a801f 0xe5c283863f088a 0xac005801d0d0e 0x11ec39080ca8017) (w 0x7603a80808037 0x182015c2df0145 0xb600580010006 0x4016801d0022)))) (q (q (q (w 0x15c06440118016 0x57c02c809d098a 0x4030807b015a 0x4400580b5010e) (w 0xb54251809c8023 0x400880ab0056 0x20c00d40118016 0x7d405880c9004e)) (q (w 0x28c1978335009a 0x1200dc64b0a86 0x3441c580ad000e 0x2d4000801b0006) (w 0x150423b85390a0e 0x27c21285370c6a 0xa400580870022 0x160058011013e))) (q (q (w 0x2c00280930151 0x18d439380d0800f 0x1c00584250a6e 0x12fc04e40118002) (w 0x1bb405083df01ce 0x4405680b70c2e 0x14dc31a84c9000e 0x2c0438001084a)) (q (w 0x34414a85428023 0x109429b8635000e 0x52003c00b010e 0x2dc0af861707be) (w 0x18d42648007015a 0x21c00084250a6e 0x600580050022 0x3941c686f10dc9)))))) (q (q (q (q (q (w 0x1ca002c2710112 0xa22003c08901ca 0x160028007003e 0x600284fb0001) (w 0x2002c2e1019d 0x7bc133400780ba 0x5f4000400b8172 0x15ba008c0890336)) (q (w 0xe5c18e803307d6 0x9c4388843b03ae 0x84044819b0002 0x541ce800a802b) (w 0x2e04480010022 0x4615c82f70575 0x14e431f80890092 0x5627d8001084a))) (q (q (w 0x70c03c401b8016 0x9416f833b0bca 0x45428586350072 0x1b2c29c853f0a6e) (w 0x8427d842508d2 0x1c005801b0116 0x88400980088017 0x181c13a80d30f42)) (q (w 0x22402480010572 0x2c0d280070016 0xedc00b83968013 0x72400c400b88d2) (w 0x22404a8031023e 0x16c03881108027 0x2240cd81810e22 0x40098289002f)))) (q (q (q (w 0x18fc00840138012 0x13ec00084250a72 0x22400980118092 0x70c03c856e8033) (w 0x13ec36581150396 0x14dc234850b0c6a 0x109411585390a7e 0x7740ea401b89f6)) (q (w 0xbfc2c985c5084a 0x6c02c800b09f6 0x1c009801909f6 0x3c3af400b8012) (w 0x3e00580090086 0x8aa009c0dd0721 0xfac0324019803e 0x6bc32e843b00aa))) (q (q (w 0x1c4403181d702e2 0x7c0cd80010512 0x394009401b8112 0x1d7c037818100b6) (w 0x6400d80890336 0x24007801f001a 0x224008800b8016 0x113c062806c801b)) (q (w 0x11ec0ee867b0956 0x164c1f681cb08de 0xaec17f83030602 0x241ab8001000e) (w 0x14dc31a85390c7e 0x13ec212854108ee 0x2603b800d0016 0x2e07080530a99))))) (q (q (q (q (w 0x12415c84fb03a1 0x66c044400d8112 0x460e38088801f 0x222009c0490111) (w 0x25404440198302 0x7601880888037 0x32010c0e50111 0x2400080d50046)) (q (w 0x34004802e801b 0x3cc071400d84e2 0x44138801b0032 0x114000800d003a) (w 0x5600a800d801a 0x200dc4fb08d1 0x2c012c0090046 0x2e00a8007001a))) (q (q (w 0x4400e80230035 0x4c15c835105ee 0x3600580090002 0xb3411e80050185) (w 0x84038865f075a 0x5c00c871100b6 0x2c0048001001e 0x8ac00d4001801a)) (q (w 0x340038001004a 0x4004807c8003 0x1e00f800a800b 0xe00580030acd) (w 0xb54005c0010ad1 0x242b940038006 0xd7400540098786 0x3b40284007800e)))) (q (q (w 0x58430581510402 0x14fc2938507032e 0x11140e085370992 0x17c3c085390c7e) (w 0x12dc257847b0002 0x18fc22281c108fe 0x1404687810a72 0x164c0cb84690606)) (w 0x3400582d5000e 0x1a403b80030012 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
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
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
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
  intro h20 h32 h44 h50 h52 h58 h59 h61 h63 h64 h76 h84 h96 h114 h123 h125
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3905 u20 20) u84 84)
  have u66 := (R (R Z3906 u20 20) u84 84)
  have u3 := (R (R Z3945 u20 20) u84 84)
  have u67 := (R (R Z3946 u20 20) u84 84)
  have u8 := (R (R Z3981 u20 20) u84 84)
  have u72 := (R (R Z3982 u20 20) u84 84)
  have good : Claims4 f s2441914 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u1 Z1644 1),(R Z2853 u127 127),Z4165⟩,⟨(R u6 Z635 6),(R u7 Z1976 7),Z3376,(R u6 Z635 6)⟩,⟨Z1043,Z2337,Z3757,Z1043⟩,⟨(R Z1346 u59 59),(R (R (R u50 Z2565 50) u52 52) u58 58),Z4053,(R Z1346 u59 59)⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1742 u66 66) u114 114),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u71 Z311 71)⟩,⟨(R u7 Z695 7),(R u57 Z2070 57),Z3443,(R u7 Z695 7)⟩,⟨(R u70 Z1102 70),Z2367,Z3826,(R u70 Z1102 70)⟩,⟨(R u76 Z1417 76),Z2690,Z4075,(R u76 Z1417 76)⟩⟩,⟨⟨(R u76 Z450 76),(R Z1795 u67 67),Z3158,(R u76 Z450 76)⟩,⟨(R u32 Z749 32),(R u44 Z2175 44),Z3550,(R u32 Z749 32)⟩,⟨(R u71 Z1148 71),Z2404,Z3864,(R u71 Z1148 71)⟩,⟨(R u32 Z1496 32),(R u50 Z2760 50),Z4110,(R u32 Z1496 32)⟩⟩,⟨⟨(R Z526 u67 67),(R u6 Z1912 6),(R (R Z3313 u96 96) u127 127),(R Z526 u67 67)⟩,⟨Z876,(R u44 Z2237 44),Z3620,Z876⟩,⟨(R u57 Z1231 57),Z2464,(R (R Z4033 u20 20) u84 84),(R u57 Z1231 57)⟩,⟨(R u63 (R u32 Z1544 32) 63),Z2807,Z4130,(R u63 (R u32 Z1544 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u65 Z1670 65),(R (R Z2880 u52 52) u64 64),(R u65 Z33 65)⟩,⟨(R u6 Z653 6),(R u71 Z2000 71),Z3384,(R u6 Z653 6)⟩,⟨(R u6 Z1065 6),Z2343,Z3778,(R u6 Z1065 6)⟩,⟨Z1356,(R (R Z2615 u52 52) u59 59),Z4059,Z1356⟩⟩,⟨⟨(R u1 Z373 1),Z1746,(R (R (R Z3099 u108 108) u122 122) u123 123),(R u1 Z373 1)⟩,⟨(R u7 Z704 7),(R u57 Z2081 57),Z3470,(R u7 Z704 7)⟩,⟨(R u7 Z1113 7),Z2379,Z3830,(R u7 Z1113 7)⟩,⟨(R Z1451 u61 61),(R (R Z2699 u84 84) u114 114),Z4082,(R Z1451 u61 61)⟩⟩,⟨⟨(R u76 Z463 76),(R u44 Z1810 44),Z3200,(R u76 Z463 76)⟩,⟨(R u76 Z778 76),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3572,(R u76 Z778 76)⟩,⟨(R u71 Z1155 71),Z2413,Z3874,(R u71 Z1155 71)⟩,⟨Z1513,Z2767,Z4115,Z1513⟩⟩,⟨⟨(R (R u76 Z575 76) u108 108),(R u6 Z1923 6),Z3318,(R (R u76 Z575 76) u108 108)⟩,⟨Z913,Z2289,Z3651,Z913⟩,⟨Z1277,(R Z2484 u108 108),(R (R Z4038 u20 20) u84 84),Z1277⟩,⟨(R u63 Z1552 63),(R u63 Z2815 63),Z4143,(R u63 Z1552 63)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u50 Z1701 50),Z2897,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u70 Z670 70),Z2005,Z3390,(R u70 Z670 70)⟩,⟨(R u6 Z1073 6),Z2351,Z3787,(R u6 Z1073 6)⟩,⟨(R (R Z1374 u89 89) u123 123),Z2630,Z4065,(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨(R u65 Z399 65),(R Z1768 u3 3),(R (R Z3103 u108 108) u123 123),(R u65 Z399 65)⟩,⟨(R u71 Z720 71),(R u44 Z2128 44),Z3495,(R u71 Z720 71)⟩,⟨(R u7 Z1124 7),(R u63 Z2388 63),Z3840,(R u7 Z1124 7)⟩,⟨(R u32 Z1482 32),(R Z2721 u61 61),Z4087,(R u32 Z1482 32)⟩⟩,⟨⟨Z490,Z1837,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z490⟩,⟨(R u1 Z804 1),(R u44 Z2224 44),Z3589,(R u1 Z804 1)⟩,⟨(R u32 Z1172 32),(R Z2432 u127 127),Z3879,(R u32 Z1172 32)⟩,⟨(R Z1529 u96 96),Z2777,Z4120,(R Z1529 u96 96)⟩⟩,⟨⟨(R (R u76 Z579 76) u108 108),(R u70 Z1940 70),Z3328,(R (R u76 Z579 76) u108 108)⟩,⟨Z937,(R u125 Z2312 125),Z3689,Z937⟩,⟨(R (R Z1317 u89 89) u122 122),(R u57 (R u50 Z2490 50) 57),(R (R Z4043 u20 20) u84 84),(R (R Z1317 u89 89) u122 122)⟩,⟨(R (R Z1582 u96 96) u127 127),(R u63 Z2823 63),Z4154,(R (R Z1582 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z1715 u2 2),Z2908,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u70 Z677 70),Z2054,Z3422,(R u70 Z677 70)⟩,⟨(R u70 Z1091 70),Z2360,Z3806,(R u70 Z1091 70)⟩,⟨(R u32 Z1388 32),(R (R Z2646 u113 113) u123 123),Z4071,(R u32 Z1388 32)⟩⟩,⟨⟨Z431,Z1780,(R u125 (R u121 Z3148 121) 125),Z431⟩,⟨(R u71 Z729 71),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3517,(R u71 Z729 71)⟩,⟨(R u7 Z1130 7),(R u63 Z2396 63),Z3859,(R u7 Z1130 7)⟩,⟨Z1488,(R u50 Z2754 50),Z4105,Z1488⟩⟩,⟨⟨(R u76 Z507 76),(R Z1874 u5 5),Z3302,(R u76 Z507 76)⟩,⟨Z845,(R u44 Z2229 44),Z3614,Z845⟩,⟨(R (R (R Z1215 u72 72) u84 84) u96 96),(R u44 Z2436 44),Z3883,(R (R (R Z1215 u72 72) u84 84) u96 96)⟩,⟨(R u32 Z1535 32),Z2794,Z4126,(R u32 Z1535 32)⟩⟩,⟨⟨(R Z602 u5 5),(R u7 Z1967 7),Z3341,(R Z602 u5 5)⟩,⟨(R (R Z947 u67 67) u84 84),Z2330,Z3733,(R (R Z947 u67 67) u84 84)⟩,⟨(R Z1321 u122 122),(R u57 Z2499 57),Z4048,(R Z1321 u122 122)⟩,⟨(R (R u32 Z1610 32) u64 64),Z2838,Z4159,(R (R u32 Z1610 32) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u1 Z1647 1),(R Z2854 u127 127),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u6 Z638 6),(R u7 Z1978 7),Z3378,(R u6 Z638 6)⟩,⟨(R Z1055 u69 69),Z2339,Z3763,(R Z1055 u69 69)⟩,⟨(R Z1347 u59 59),(R (R u50 Z2566 50) u58 58),Z4055,(R Z1347 u59 59)⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1743 u66 66) u114 114),Z3052,(R u71 Z312 71)⟩,⟨(R u7 Z697 7),(R u57 Z2072 57),Z3445,(R u7 Z697 7)⟩,⟨(R u70 Z1103 70),Z2368,Z3827,(R u70 Z1103 70)⟩,⟨(R (R Z1423 u84 84) u96 96),(R (R Z2695 u84 84) u114 114),Z4078,(R (R Z1423 u84 84) u96 96)⟩⟩,⟨⟨(R u76 Z451 76),Z1799,(R (R (R Z3179 u58 58) u61 61) u64 64),(R u76 Z451 76)⟩,⟨(R u32 Z755 32),(R u44 Z2177 44),Z3563,(R u32 Z755 32)⟩,⟨(R u71 Z1150 71),Z2409,Z3866,(R u71 Z1150 71)⟩,⟨(R u32 Z1497 32),(R u50 Z2764 50),Z4111,(R u32 Z1497 32)⟩⟩,⟨⟨(R u76 Z554 76),(R u6 Z1914 6),(R (R Z3314 u96 96) u127 127),(R u76 Z554 76)⟩,⟨(R (R (R Z894 u66 66) u84 84) u114 114),(R u44 Z2240 44),Z3629,(R (R (R Z894 u66 66) u84 84) u114 114)⟩,⟨(R u57 Z1234 57),Z2477,(R (R Z4034 u20 20) u84 84),(R u57 Z1234 57)⟩,⟨(R u63 Z1547 63),(R u63 Z2808 63),Z4132,(R u63 Z1547 63)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u65 Z1673 65),(R (R Z2881 u52 52) u64 64),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u70 Z661 70),(R u71 Z2002 71),Z3385,(R u70 Z661 70)⟩,⟨(R u6 Z1067 6),Z2345,Z3780,(R u6 Z1067 6)⟩,⟨(R (R Z1370 u89 89) u123 123),(R (R Z2616 u52 52) u59 59),Z4060,(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨(R u1 Z379 1),Z1749,(R (R Z3100 u122 122) u123 123),(R u1 Z379 1)⟩,⟨(R u7 Z706 7),(R u57 Z2083 57),Z3472,(R u7 Z706 7)⟩,⟨(R u7 Z1118 7),Z2381,Z3833,(R u7 Z1118 7)⟩,⟨(R Z1454 u61 61),Z2700,Z4084,(R Z1454 u61 61)⟩⟩,⟨⟨Z466,Z1828,(R Z3210 u122 122),Z466⟩,⟨(R (R Z789 u72 72) u96 96),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3574,(R (R Z789 u72 72) u96 96)⟩,⟨(R u71 Z1156 71),Z2415,Z3875,(R u71 Z1156 71)⟩,⟨Z1525,Z2768,Z4117,Z1525⟩⟩,⟨⟨(R (R u76 Z576 76) u108 108),(R u6 Z1925 6),Z3319,(R (R u76 Z576 76) u108 108)⟩,⟨Z916,(R Z2297 u61 61),Z3661,Z916⟩,⟨(R Z1291 u58 58),Z2485,(R (R Z4039 u20 20) u84 84),(R Z1291 u58 58)⟩,⟨(R u63 Z1553 63),(R u63 Z2817 63),Z4144,(R u63 Z1553 63)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u50 Z1705 50),Z2902,(R u70 Z277 70)⟩,⟨(R u70 Z673 70),Z2025,Z3412,(R u70 Z673 70)⟩,⟨(R u6 Z1074 6),Z2356,Z3789,(R u6 Z1074 6)⟩,⟨Z1375,(R (R Z2641 u113 113) u123 123),Z4066,Z1375⟩⟩,⟨⟨(R u65 Z405 65),Z1775,(R u125 (R u121 Z3136 121) 125),(R u65 Z405 65)⟩,⟨(R u71 Z721 71),(R Z2142 u58 58),Z3496,(R u71 Z721 71)⟩,⟨(R u7 Z1126 7),(R u63 Z2390 63),Z3841,(R u7 Z1126 7)⟩,⟨(R u32 Z1484 32),(R Z2722 u61 61),Z4088,(R u32 Z1484 32)⟩⟩,⟨⟨(R (R Z496 u3 3) u12 12),Z1841,(R (R u63 (R Z3236 u59 59) 63) u64 64),(R (R Z496 u3 3) u12 12)⟩,⟨(R u1 Z811 1),(R u44 Z2225 44),Z3591,(R u1 Z811 1)⟩,⟨(R u32 Z1178 32),(R Z2433 u127 127),Z3880,(R u32 Z1178 32)⟩,⟨(R Z1530 u96 96),Z2782,Z4121,(R Z1530 u96 96)⟩⟩,⟨⟨Z590,(R u70 Z1944 70),Z3333,Z590⟩,⟨Z939,(R u125 Z2316 125),Z3696,Z939⟩,⟨(R (R Z1318 u89 89) u122 122),(R u57 (R u50 Z2493 50) 57),(R (R Z4044 u20 20) u84 84),(R (R Z1318 u89 89) u122 122)⟩,⟨(R (R Z1583 u96 96) u127 127),(R u63 Z2824 63),Z4155,(R (R Z1583 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 Z295 7),Z1721,Z2909,(R u7 Z295 7)⟩,⟨(R u70 Z679 70),(R Z2059 u72 72),Z3424,(R u70 Z679 70)⟩,⟨(R u70 Z1095 70),Z2361,Z3810,(R u70 Z1095 70)⟩,⟨(R u76 Z1404 76),Z2678,Z4072,(R u76 Z1404 76)⟩⟩,⟨⟨Z440,Z1786,(R u125 (R u121 Z3149 121) 125),Z440⟩,⟨(R u71 Z730 71),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3519,(R u71 Z730 71)⟩,⟨(R u71 Z1142 71),(R u63 Z2398 63),Z3860,(R u71 Z1142 71)⟩,⟨Z1490,Z2757,Z4107,Z1490⟩⟩,⟨⟨(R u76 Z510 76),(R Z1875 u5 5),Z3304,(R u76 Z510 76)⟩,⟨(R u50 Z854 50),(R u44 Z2231 44),Z3615,(R u50 Z854 50)⟩,⟨(R u57 Z1220 57),Z2437,Z3884,(R u57 Z1220 57)⟩,⟨(R u63 (R u32 Z1538 32) 63),(R Z2800 u114 114),Z4127,(R u63 (R u32 Z1538 32) 63)⟩⟩,⟨⟨Z619,(R u7 Z1968 7),Z3372,Z619⟩,⟨(R (R Z948 u67 67) u84 84),Z2332,Z3735,(R (R Z948 u67 67) u84 84)⟩,⟨Z1322,(R u57 Z2505 57),Z4049,Z1322⟩,⟨(R (R u32 Z1611 32) u64 64),Z2839,Z4160,(R (R u32 Z1611 32) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u1 Z1659 1),(R Z2856 u127 127),(R u65 Z31 65)⟩,⟨(R u6 Z642 6),(R u71 Z1993 71),Z3380,(R u6 Z642 6)⟩,⟨(R u6 Z1060 6),Z2340,Z3775,(R u6 Z1060 6)⟩,⟨Z1353,(R (R (R u50 Z2567 50) u52 52) u58 58),Z4057,Z1353⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1744 u66 66) u114 114),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u71 Z313 71)⟩,⟨(R u7 Z700 7),(R u57 Z2074 57),Z3446,(R u7 Z700 7)⟩,⟨Z1105,Z2372,Z3828,Z1105⟩,⟨Z1433,(R (R Z2696 u84 84) u114 114),Z4079,Z1433⟩⟩,⟨⟨Z457,Z1800,(R (R (R Z3180 u58 58) u61 61) u64 64),Z457⟩,⟨(R (R Z761 u8 8) u12 12),Z2214,Z3564,(R (R Z761 u8 8) u12 12)⟩,⟨(R u71 Z1152 71),Z2410,Z3868,(R u71 Z1152 71)⟩,⟨Z1500,(R u50 Z2765 50),Z4113,Z1500⟩⟩,⟨⟨(R u76 Z556 76),(R u6 Z1918 6),(R (R Z3315 u96 96) u127 127),(R u76 Z556 76)⟩,⟨(R (R (R Z897 u66 66) u84 84) u114 114),Z2276,Z3633,(R (R (R Z897 u66 66) u84 84) u114 114)⟩,⟨(R u57 Z1235 57),(R Z2482 u108 108),(R (R Z4036 u20 20) u84 84),(R u57 Z1235 57)⟩,⟨(R u63 Z1549 63),(R u63 Z2811 63),Z4141,(R u63 Z1549 63)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R u65 Z1679 65),Z2890,(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84)⟩,⟨(R u70 Z664 70),(R u71 Z2003 71),Z3386,(R u70 Z664 70)⟩,⟨(R u6 Z1069 6),Z2346,Z3784,(R u6 Z1069 6)⟩,⟨(R (R Z1371 u89 89) u123 123),(R (R Z2618 u52 52) u59 59),Z4061,(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨(R u1 Z383 1),Z1752,(R (R (R Z3101 u108 108) u122 122) u123 123),(R u1 Z383 1)⟩,⟨(R u71 Z714 71),Z2117,Z3488,(R u71 Z714 71)⟩,⟨(R u7 Z1120 7),Z2382,Z3835,(R u7 Z1120 7)⟩,⟨(R Z1475 u89 89),Z2707,Z4085,(R Z1475 u89 89)⟩⟩,⟨⟨(R Z472 u66 66),Z1829,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R Z472 u66 66)⟩,⟨(R u1 Z795 1),(R (R Z2221 u108 108) u123 123),Z3575,(R u1 Z795 1)⟩,⟨Z1158,Z2419,Z3876,Z1158⟩,⟨Z1526,(R u50 Z2770 50),Z4118,Z1526⟩⟩,⟨⟨(R (R u76 Z577 76) u108 108),Z1926,Z3320,(R (R u76 Z577 76) u108 108)⟩,⟨(R (R Z921 u3 3) u20 20),(R Z2299 u61 61),Z3663,(R (R Z921 u3 3) u20 20)⟩,⟨(R Z1292 u58 58),(R Z2486 u108 108),(R (R Z4040 u20 20) u84 84),(R Z1292 u58 58)⟩,⟨Z1571,(R u63 Z2820 63),Z4145,Z1571⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u50 Z1707 50),Z2903,(R u70 Z278 70)⟩,⟨(R u70 Z674 70),Z2028,Z3417,(R u70 Z674 70)⟩,⟨(R u6 Z1077 6),Z2358,Z3792,(R u6 Z1077 6)⟩,⟨(R u32 Z1376 32),(R (R Z2642 u113 113) u123 123),Z4067,(R u32 Z1376 32)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1777,(R u125 (R u121 Z3137 121) 125),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z723 71),Z2161,Z3498,(R u71 Z723 71)⟩,⟨(R u7 Z1127 7),(R u63 Z2392 63),Z3854,(R u7 Z1127 7)⟩,⟨(R u32 Z1485 32),(R Z2749 u113 113),Z4102,(R u32 Z1485 32)⟩⟩,⟨⟨(R u76 Z504 76),Z1853,(R u63 (R (R Z3237 u59 59) u61 61) 63),(R u76 Z504 76)⟩,⟨(R u65 Z821 65),(R u44 Z2226 44),Z3596,(R u65 Z821 65)⟩,⟨(R (R Z1186 u8 8) u20 20),(R Z2434 u127 127),Z3881,(R (R Z1186 u8 8) u20 20)⟩,⟨(R Z1531 u96 96),Z2783,Z4123,(R Z1531 u96 96)⟩⟩,⟨⟨Z596,(R u70 Z1949 70),Z3335,Z596⟩,⟨Z942,(R Z2324 u105 105),Z3708,Z942⟩,⟨(R (R Z1319 u89 89) u122 122),(R u57 (R u50 Z2496 50) 57),(R (R Z4045 u20 20) u84 84),(R (R Z1319 u89 89) u122 122)⟩,⟨(R (R Z1584 u96 96) u127 127),Z2829,Z4156,(R (R Z1584 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 Z297 7),Z1724,Z2911,(R u7 Z297 7)⟩,⟨(R u7 Z688 7),(R Z2060 u72 72),Z3425,(R u7 Z688 7)⟩,⟨(R u70 Z1097 70),Z2362,Z3823,(R u70 Z1097 70)⟩,⟨Z1405,Z2679,Z4073,Z1405⟩⟩,⟨⟨(R (R Z442 u2 2) u12 12),Z1789,(R u125 (R u121 Z3150 121) 125),(R (R Z442 u2 2) u12 12)⟩,⟨(R u71 Z732 71),(R (R Z2169 u108 108) u122 122),Z3524,(R u71 Z732 71)⟩,⟨(R u71 Z1144 71),(R u63 Z2399 63),Z3861,(R u71 Z1144 71)⟩,⟨Z1491,(R u50 Z2758 50),Z4108,Z1491⟩⟩,⟨⟨Z516,(R Z1900 u69 69),Z3307,Z516⟩,⟨(R u50 Z863 50),(R u44 Z2234 44),Z3616,(R u50 Z863 50)⟩,⟨(R u57 Z1223 57),Z2439,Z3886,(R u57 Z1223 57)⟩,⟨(R u63 (R u32 Z1541 32) 63),(R Z2801 u114 114),Z4128,(R u63 (R u32 Z1541 32) 63)⟩⟩,⟨⟨(R Z627 u69 69),(R u7 Z1971 7),Z3373,(R Z627 u69 69)⟩,⟨Z1022,Z2333,Z3746,Z1022⟩,⟨(R Z1344 u59 59),(R (R (R u50 Z2562 50) u52 52) u58 58),Z4051,(R Z1344 u59 59)⟩,⟨(R (R u32 Z1612 32) u64 64),Z2844,Z4162,(R (R u32 Z1612 32) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1661,Z2859,(R u65 Z32 65)⟩,⟨(R u6 Z648 6),(R u71 Z1997 71),Z3382,(R u6 Z648 6)⟩,⟨(R u6 Z1063 6),Z2341,Z3776,(R u6 Z1063 6)⟩,⟨Z1354,Z2594,Z4058,Z1354⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z1745 u66 66) u114 114),Z3096,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u7 Z701 7),(R u57 Z2076 57),Z3469,(R u7 Z701 7)⟩,⟨Z1110,Z2374,Z3829,Z1110⟩,⟨(R Z1450 u61 61),(R (R Z2697 u84 84) u114 114),Z4080,(R Z1450 u61 61)⟩⟩,⟨⟨(R u76 Z460 76),(R u44 Z1804 44),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u76 Z460 76)⟩,⟨(R u76 Z772 76),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3566,(R u76 Z772 76)⟩,⟨(R u71 Z1153 71),Z2412,Z3873,(R u71 Z1153 71)⟩,⟨Z1512,(R u50 Z2766 50),Z4114,Z1512⟩⟩,⟨⟨(R u76 Z565 76),(R u6 Z1920 6),Z3317,(R u76 Z565 76)⟩,⟨Z898,Z2280,Z3644,Z898⟩,⟨Z1269,(R Z2483 u108 108),(R (R Z4037 u20 20) u84 84),Z1269⟩,⟨(R u63 Z1550 63),(R u63 Z2814 63),Z4142,(R u63 Z1550 63)⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),Z1693,Z2896,(R u6 Z262 6)⟩,⟨(R u70 Z667 70),(R u71 Z2004 71),Z3388,(R u70 Z667 70)⟩,⟨(R u6 Z1071 6),Z2348,Z3786,(R u6 Z1071 6)⟩,⟨(R (R Z1372 u89 89) u123 123),Z2627,Z4063,(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨(R u65 Z396 65),Z1754,(R (R (R Z3102 u108 108) u122 122) u123 123),(R u65 Z396 65)⟩,⟨(R u71 Z717 71),Z2124,Z3491,(R u71 Z717 71)⟩,⟨(R u7 Z1122 7),(R u63 Z2385 63),Z3837,(R u7 Z1122 7)⟩,⟨Z1481,Z2713,Z4086,Z1481⟩⟩,⟨⟨Z474,Z1835,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z474⟩,⟨(R u1 Z798 1),(R (R Z2222 u105 105) u123 123),Z3579,(R u1 Z798 1)⟩,⟨Z1163,Z2421,Z3877,Z1163⟩,⟨(R Z1528 u96 96),(R u50 Z2771 50),Z4119,(R Z1528 u96 96)⟩⟩,⟨⟨(R (R u76 Z578 76) u108 108),(R u70 Z1938 70),Z3321,(R (R u76 Z578 76) u108 108)⟩,⟨Z935,(R u125 Z2305 125),Z3672,Z935⟩,⟨(R Z1294 u58 58),(R Z2487 u108 108),(R (R Z4042 u20 20) u84 84),(R Z1294 u58 58)⟩,⟨Z1572,(R u63 Z2821 63),Z4153,Z1572⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u50 Z1710 50),Z2906,(R u70 Z279 70)⟩,⟨(R u70 Z676 70),(R Z2033 u8 8),Z3418,(R u70 Z676 70)⟩,⟨(R u70 Z1086 70),Z2359,Z3803,(R u70 Z1086 70)⟩,⟨(R u32 Z1382 32),(R (R Z2644 u113 113) u123 123),Z4069,(R u32 Z1382 32)⟩⟩,⟨⟨Z421,Z1778,(R u125 (R u121 Z3138 121) 125),Z421⟩,⟨(R u71 Z726 71),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3501,(R u71 Z726 71)⟩,⟨(R u7 Z1129 7),(R u63 Z2394 63),Z3858,(R u7 Z1129 7)⟩,⟨Z1487,Z2753,Z4103,Z1487⟩⟩,⟨⟨(R u76 Z506 76),Z1869,Z3301,(R u76 Z506 76)⟩,⟨(R (R Z840 u89 89) u113 113),(R u44 Z2228 44),Z3613,(R (R Z840 u89 89) u113 113)⟩,⟨(R (R (R Z1210 u72 72) u84 84) u96 96),Z2435,Z3882,(R (R (R Z1210 u72 72) u84 84) u96 96)⟩,⟨Z1534,Z2793,Z4124,Z1534⟩⟩,⟨⟨Z599,(R u7 Z1962 7),Z3339,Z599⟩,⟨(R (R Z945 u67 67) u84 84),Z2329,Z3710,(R (R Z945 u67 67) u84 84)⟩,⟨(R (R Z1320 u89 89) u122 122),(R u57 (R u50 Z2497 50) 57),(R (R Z4046 u20 20) u84 84),(R (R Z1320 u89 89) u122 122)⟩,⟨(R (R u32 Z1609 32) u64 64),Z2833,Z4158,(R (R u32 Z1609 32) u64 64)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1730,(R u57 Z2927 57),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u7 Z694 7),(R u57 Z2067 57),Z3427,(R u7 Z694 7)⟩,⟨(R u70 Z1100 70),Z2366,Z3824,(R u70 Z1100 70)⟩,⟨(R u76 Z1411 76),Z2681,Z4074,(R u76 Z1411 76)⟩⟩,⟨⟨(R (R Z443 u2 2) u12 12),(R Z1794 u67 67),(R (R u125 Z3155 125) u127 127),(R (R Z443 u2 2) u12 12)⟩,⟨Z739,Z2170,Z3548,Z739⟩,⟨(R u71 Z1146 71),(R u63 Z2401 63),Z3862,(R u71 Z1146 71)⟩,⟨(R u32 Z1494 32),(R u50 Z2759 50),Z4109,(R u32 Z1494 32)⟩⟩,⟨⟨Z519,(R Z1901 u69 69),(R (R Z3312 u96 96) u127 127),Z519⟩,⟨(R (R Z866 u2 2) u20 20),(R u44 Z2235 44),Z3619,(R (R Z866 u2 2) u20 20)⟩,⟨(R u57 Z1229 57),(R u44 Z2448 44),(R (R Z4032 u20 20) u84 84),(R u57 Z1229 57)⟩,⟨(R u63 (R u32 Z1543 32) 63),Z2806,Z4129,(R u63 (R u32 Z1543 32) 63)⟩⟩,⟨⟨(R Z628 u69 69),(R u7 Z1973 7),Z3375,(R Z628 u69 69)⟩,⟨(R Z1027 u5 5),Z2335,Z3756,(R Z1027 u5 5)⟩,⟨(R Z1345 u59 59),(R (R (R u50 Z2563 50) u52 52) u58 58),Z4052,(R Z1345 u59 59)⟩,⟨(R (R u32 Z1613 32) u64 64),Z2845,Z4163,(R (R u32 Z1613 32) u64 64)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
