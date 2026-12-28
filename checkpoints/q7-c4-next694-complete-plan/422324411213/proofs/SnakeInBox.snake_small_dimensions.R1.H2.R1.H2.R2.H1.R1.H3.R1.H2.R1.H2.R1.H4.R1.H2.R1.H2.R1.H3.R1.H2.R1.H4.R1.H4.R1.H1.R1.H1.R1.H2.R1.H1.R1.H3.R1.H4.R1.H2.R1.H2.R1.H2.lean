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
private def s2472325 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15435874309) (lf 155653) (lf 155653)) (lf 1433647) (lf 62128917192777) (lf 13577312605488510795824)) (node (node (lf 1695903) (lf 16912449553) (lf 1695903) (lf 1695903)) (lf 104465954168998) (lf 52232909905995) (lf 3227907)) (node (node (lf 50029725442067) (lf 138553095848026) (lf 50029725442067) (lf 50029725442067)) (lf 516155) (lf 122610245099679) (lf 3522871)) (node (lf 6644129827) (lf 8486430125394151096454) (lf 1925227) (lf 3178861))) (node (node (node (lf 172037) (lf 12214255623) (lf 172037) (lf 172037)) (lf 16040452267) (lf 6107586627) (lf 811091)) (node (node (lf 1812127763) (lf 116560447045686) (lf 1812127763) (lf 1812127763)) (lf 12416639157) (lf 53332555816989) (lf 3293453)) (node (lf 4093911069) (lf 4228358193) (lf 123710025113761) (lf 3195205)) (node (lf 6912532515) (lf 128106595147913) (lf 8389501035) (lf 3506547))) (node (node (node (lf 1122313) (lf 15704342535) (lf 1122313) (lf 1122313)) (lf 3557187619) (lf 14295793812) (lf 1925307)) (node (node (lf 14295670933) (lf 131953878499386) (lf 14295670933) (lf 14295670933)) (lf 1548349) (lf 123709890977949) (lf 3162395)) (node (lf 2214846487) (lf 13624729795) (lf 7181459523) (lf 3424597)) (node (lf 1333096279248781348) (lf 5436448843) (lf 139104396091597) (lf 3473789))) (node (node (node (lf 1679517) (lf 14227767313) (lf 1679517) (lf 1679517)) (lf 103366442524836) (lf 6510272597) (lf 25636487230)) (node (node (lf 118209782145171) (lf 128657088397396) (lf 118209782145171) (lf 118209782145171)) (lf 68723570810909) (lf 6510338139) (lf 3244331)) (node (lf 12819095703) (lf 1630279) (lf 131407277777063) (lf 3514795)) (node (lf 4094009387) (lf 5302214727) (lf 7449927727) (lf 12080021509)))) (node (node (node (node (lf 1204357) (lf 16107044869) (lf 1204357) (lf 1204357)) (lf 7449485359) (lf 132506252353743) (lf 141303419363561)) (node (node (lf 139273) (lf 109963242962996) (lf 139273) (lf 139273)) (lf 104465886920854) (lf 12765570287955625000986) (lf 3416479)) (node (node (lf 50031738707987) (lf 136354475212896) (lf 50031738707987) (lf 50031738707987)) (lf 516143) (lf 1843297) (lf 3522875)) (node (lf 3557072931) (lf 4899528773) (lf 59930564976683) (lf 3309935))) (node (node (node (lf 1220741) (lf 13422362631) (lf 1220741) (lf 1220741)) (lf 8781505959783715651750) (lf 5704933397) (lf 2039929)) (node (node (lf 10403094675) (lf 126456051843126) (lf 10403094675) (lf 10403094675)) (lf 136351858475188) (lf 68725718605901) (lf 3244303)) (node (lf 6241624093) (lf 1441185969645944864) (lf 1013431976714698912) (lf 3342663)) (node (lf 56628540137507) (lf 936859236700815496) (lf 68726792478765) (lf 3408249))) (node (node (node (lf 368657) (lf 16643981319) (lf 368657) (lf 368657)) (lf 3691405331) (lf 6376054855) (lf 68726792364093)) (node (node (lf 47830836371475) (lf 117661166649416) (lf 47830836371475) (lf 47830836371475)) (lf 8389107771) (lf 123709890928845) (lf 3490079)) (node (lf 4228112411) (lf 5704818755) (lf 7315431461) (lf 3490135)) (node (lf 1333096279248764936) (lf 6241787981) (lf 1135037413930401964) (lf 3408255))) (node (node (node (lf 385041) (lf 14630469649) (lf 385041) (lf 385041)) (lf 846777897163456660) (lf 8120967255) (lf 210014103650366)) (node (node (lf 12416376981) (lf 119861129461846) (lf 12416376981) (lf 12416376981)) (lf 139100906021037) (lf 6376087639) (lf 3457325)) (node (lf 6509830175) (lf 56630687883331) (lf 130857454854310) (lf 3457381)) (node (lf 4094009381) (lf 7449731143) (lf 132507192058031) (lf 12482723845)))) (node (node (node (node (lf 1335431) (lf 16912449541) (lf 1335431) (lf 1335431)) (lf 4228243495) (lf 8855378520966094717072) (lf 141303419314385)) (node (node (lf 1187977) (lf 123157382692916) (lf 1187977) (lf 1187977)) (lf 66524279136309) (lf 14967087323) (lf 3547567)) (node (node (lf 120407194820755) (lf 136354877866086) (lf 120407194820755) (lf 120407194820755)) (lf 4228341791) (lf 6510338081) (lf 3440961)) (node (lf 368677) (lf 44535120437257) (lf 13355938164705535475786) (lf 3441009))) (node (node (node (lf 73735) (lf 14362001415) (lf 73735) (lf 73735)) (lf 7583703085) (lf 6241820693) (lf 140754200363192)) (node (node (lf 46732801122323) (lf 138550679928886) (lf 46732801122323) (lf 46732801122323)) (lf 33539064487979) (lf 68725987057693) (lf 3178773)) (node (lf 10805813397) (lf 4765294659) (lf 1153045214430625952) (lf 3244363)) (node (lf 127005338427555) (lf 58829979623499) (lf 68727060930637) (lf 3506553))) (node (node (node (lf 630813) (lf 12080021521) (lf 630813) (lf 630813)) (lf 1482805) (lf 52232641372183) (lf 17249050845)) (node (node (lf 10256777031044682629126) (lf 128656283091016) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 68723570860077) (lf 139103322218653) (lf 3309863)) (node (lf 86441664369572614550798358) (lf 97926090784102505085681668) (lf 1603340847549022244) (lf 3440987)) (node (lf 10994520702001000833058) (lf 13758980293) (lf 62129856929839) (lf 3539327))) (node (node (node (lf 9961593105864873607174) (lf 15435874321) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11437260579666835947542) (lf 8120868937) (lf 141303956250849)) (node (node (lf 12416458889) (lf 131955757547606) (lf 12416458889) (lf 12416458889)) (lf 851282596235411612) (lf 6376054815) (lf 3424565)) (node (lf 15100813469) (lf 98531217821735768226848774) (lf 136905372803303) (lf 3408231)) (node (lf 11879686315) (lf 16040714443) (lf 1080995317913796782) (lf 14227767301)))) (node (node (node (node (lf 1597603) (lf 1105937) (lf 1597603) (lf 1597603)) (lf 12819243183) (lf 5704933443) (lf 8892402629997261095088)) (node (node (lf 1543675923) (lf 136351522422836) (lf 1543675923) (lf 1543675923)) (lf 466997) (lf 1810525) (lf 3178765)) (node (node (lf 1946378261) (lf 138554169589866) (lf 1946378261) (lf 1946378261)) (lf 105015911309471) (lf 53332555735073) (lf 3391811)) (node (lf 94569074278532) (lf 114912455614661) (lf 1071986469458493610) (lf 3359091))) (node (node (node (lf 1122439) (lf 15033171975) (lf 1122439) (lf 1122439)) (lf 97318457409680) (lf 121510330671253) (lf 2072811)) (node (node (lf 12147925139) (lf 119859250413626) (lf 12147925139) (lf 12147925139)) (lf 11584834534455803985946) (lf 105181121517887267174711324) (lf 3162391)) (node (lf 14832345237) (lf 6644392003) (lf 811043) (lf 3211601)) (node (lf 1035923583015338118) (lf 12175328513094859710530) (lf 110016824881924623630434348) (lf 3375485))) (node (node (node (lf 1417361) (lf 12482723857) (lf 1417361) (lf 1417361)) (lf 11363464596172608782356) (lf 14899929238) (lf 141304224522429)) (node (node (lf 14429642899) (lf 117661971955796) (lf 14429642899) (lf 14429642899)) (lf 8389107765) (lf 9298167940976811278492) (lf 3457321)) (node (lf 14966595743) (lf 918844288368394372) (lf 1612349146651181126) (lf 3277149)) (node (lf 1053944578930204834) (lf 8707854109071898132676) (lf 7449960551) (lf 139269))) (node (node (node (lf 1302663) (lf 16107044881) (lf 1302663) (lf 1302663)) (lf 105015777091751) (lf 1794139) (lf 3162371)) (node (node (lf 101165808402568) (lf 126458467762266) (lf 101165808402568) (lf 101165808402568)) (lf 1135011022027194524) (lf 123710025195679) (lf 3408183)) (node (lf 3422855203) (lf 127008023060679) (lf 136355549880550) (lf 3359083)) (node (lf 12684992677) (lf 8781650092566125297862) (lf 62129856946257) (lf 14630469637))))) (node (node (node (node (node (lf 286739) (lf 15436128358) (lf 286739) (lf 286739)) (lf 3288719403) (lf 101553310987325458780586000) (lf 13577312605488510795824)) (node (node (lf 1695919) (lf 16912621692) (lf 1695919) (lf 1695919)) (lf 104465954168982) (lf 52232909905947) (lf 3260675)) (node (node (lf 50031738724379) (lf 126458870415456) (lf 50031738724379) (lf 50031738724379)) (lf 4228309039) (lf 1008928926708908190) (lf 3359035)) (node (lf 11208532131) (lf 8486466157489704943750) (lf 61030211084363) (lf 3195245))) (node (node (node (lf 303109) (lf 12214919222) (lf 303109) (lf 303109)) (lf 12819226791) (lf 6107586579) (lf 811059)) (node (node (lf 5570224147) (lf 117659958689846) (lf 5570224147) (lf 5570224147)) (lf 136901614297269) (lf 51133398294605) (lf 3326221)) (node (lf 6241394717) (lf 4228358177) (lf 141302345490593) (lf 3342661)) (node (lf 3691372583) (lf 128107132035269) (lf 7315742797) (lf 3539315))) (node (node (node (lf 9740205138888510980100) (lf 15704580202) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 3557187603) (lf 120960574849172) (lf 1794235)) (node (node (lf 117110136348821) (lf 136351925076026) (lf 117110136348821) (lf 117110136348821)) (lf 4094124085) (lf 121510733455565) (lf 3195163)) (node (lf 4228128799) (lf 1613893) (lf 7181459491) (lf 3490133)) (node (lf 1333091880531165192) (lf 5167996997) (lf 139104396091565) (lf 3539325))) (node (node (node (lf 1679533) (lf 14228267092) (lf 1679533) (lf 1679533)) (lf 103366442524820) (lf 5839167561) (lf 25636356158)) (node (node (lf 118209782210711) (lf 131955623329876) (lf 118209782210711) (lf 118209782210711)) (lf 103916399665325) (lf 6510338135) (lf 3260715)) (node (lf 14966579351) (lf 56629748359235) (lf 128108608413863) (lf 3375461)) (node (lf 7315234859) (lf 6375989323) (lf 110620845065368920025317422) (lf 12080685108)))) (node (node (node (node (lf 1335429) (lf 16107217008) (lf 1335429) (lf 1335429)) (lf 3154468903) (lf 132506252353741) (lf 132507192074417)) (node (node (lf 270353) (lf 116560312827956) (lf 270353) (lf 270353)) (lf 1515577) (lf 12765570287955624935450) (lf 3449251)) (node (node (lf 10404224882845128286226) (lf 138553498501216) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 516127) (lf 6510338141) (lf 3350935)) (node (lf 303139) (lf 40136939708425) (lf 61030076801067) (lf 3342703))) (node (node (node (lf 1351813) (lf 13422878792) (lf 1351813) (lf 1351813)) (lf 1450033) (lf 51132995624981) (lf 25233924152)) (node (node (lf 10403111059) (lf 128655075131446) (lf 10403111059) (lf 10403111059)) (lf 1531963) (lf 68725718605853) (lf 3260687)) (node (lf 10805813403) (lf 1441185969377509408) (lf 1153045214564941984) (lf 3408201)) (node (lf 56628540203047) (lf 1044945627757707400) (lf 8389533805) (lf 3424633))) (node (node (node (lf 630801) (lf 16644104312) (lf 630801) (lf 630801)) (lf 3959840803) (lf 6376054807) (lf 208915598770268)) (node (node (lf 47832446984211) (lf 119860189937736) (lf 47832446984211) (lf 47832446984211)) (lf 33539064504365) (lf 139103322218709) (lf 3178785)) (node (lf 6375596059) (lf 5167980613) (lf 195720318304324) (lf 3178841)) (node (lf 58827831877675) (lf 6241755205) (lf 1957999) (lf 3441023))) (node (node (node (lf 647185) (lf 14630920282) (lf 647185) (lf 647185)) (lf 1499191) (lf 8120885321) (lf 141304224751857)) (node (node (lf 12416458903) (lf 123159664394326) (lf 12416458903) (lf 12416458903)) (lf 139100906021021) (lf 6376087631) (lf 3195187)) (node (lf 6509830173) (lf 56630687948871) (lf 127558852591782) (lf 3506533)) (node (lf 7315234853) (lf 7449862223) (lf 131407411994831) (lf 12483338298)))) (node (node (node (node (lf 1597575) (lf 16912523388) (lf 1597575) (lf 1597575)) (lf 7449468967) (lf 8855446076609906966672) (lf 141303419314353)) (node (node (lf 1319057) (lf 126455917625396) (lf 1319057) (lf 1319057)) (lf 466999) (lf 14832853147) (lf 3383707)) (node (node (lf 837756402579759250) (lf 138553901154406) (lf 837756402579759250) (lf 837756402579759250)) (lf 4228309039) (lf 53332689952801) (lf 3473729)) (node (lf 434213) (lf 4899512329) (lf 13355938164705535475754) (lf 3457393))) (node (node (node (lf 188423) (lf 14362402902) (lf 188423) (lf 188423)) (lf 7583703085) (lf 5704818709) (lf 17181909176)) (node (node (lf 46732801187861) (lf 109963645616186) (lf 46732801187861) (lf 46732801187861)) (lf 33539064422427) (lf 68725718556749) (lf 3195157)) (node (lf 12684894365) (lf 5033730115) (lf 843875) (lf 3293515)) (node (lf 127005875298467) (lf 58829979639883) (lf 68727060930605) (lf 3539321))) (node (node (node (lf 630829) (lf 12080783412) (lf 630829) (lf 630829)) (lf 33538661834789) (lf 12617996332616565440534) (lf 17249050813)) (node (node (lf 10256777044238822162438) (lf 131954818023496) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 68723570860061) (lf 139103053717709) (lf 3375401)) (node (lf 10805829787) (lf 117111478853827) (lf 195720318058532) (lf 3490139)) (node (lf 10994736874783114616866) (lf 14832738507) (lf 7584211047) (lf 57349))) (node (node (node (lf 1302673) (lf 15436226662) (lf 1302673) (lf 1302673)) (lf 11437233557518980268054) (lf 8120967241) (lf 141304157634800)) (node (node (lf 87970997764232) (lf 136353804124246) (lf 87970997764232) (lf 87970997764232)) (lf 1135011022429913260) (lf 105784551419033653416149022) (lf 3473717)) (node (lf 1008894837821505680) (lf 127007083520195) (lf 132506789404873) (lf 3424615)) (node (lf 12684992683) (lf 14966972615) (lf 1080995317913600174) (lf 14228168788)))) (node (node (node (node (lf 873787397950718084) (lf 1187975) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040468655) (lf 5704933395) (lf 9445818464107209818288)) (node (node (lf 1812111379) (lf 138550545711156) (lf 1812111379) (lf 1812111379)) (lf 8120639541) (lf 53332555817045) (lf 3195149)) (node (node (lf 4093878299) (lf 136355548954736) (lf 4093878299) (lf 4093878299)) (lf 105015844192430) (lf 12986944728738600452128) (lf 3457347)) (node (lf 98967590576260) (lf 128106595147973) (lf 1941613) (lf 3391859))) (node (node (node (lf 1237127) (lf 15033491552) (lf 1237127) (lf 1237127)) (lf 131953275011216) (lf 14765695172) (lf 2072795)) (node (node (lf 14295408787) (lf 123157785346106) (lf 14295408787) (lf 14295408787)) (lf 11584825526706189451290) (lf 105181121531399715324264476) (lf 3211543)) (node (lf 14832607389) (lf 97322144410151951708749891) (lf 7181492323) (lf 3342673)) (node (lf 1035927981061849222) (lf 12175328519692063703115) (lf 139104396091627) (lf 3391869))) (node (node (node (lf 1679505) (lf 12483436602) (lf 1679505) (lf 1679505)) (lf 11363446580124630417428) (lf 14430027926) (lf 1153060608667254972)) (node (node (lf 12282224791) (lf 119860995244116) (lf 12282224791) (lf 12282224791)) (lf 8389107757) (lf 9298154428528259072156) (lf 3522857)) (node (lf 10671579287) (lf 954873085387358340) (lf 1612349146651181094) (lf 3318163)) (node (lf 1417261) (lf 5436465223) (lf 7449960527) (lf 1187845))) (node (node (node (lf 1433735) (lf 16107315312) (lf 1433735) (lf 1433735)) (lf 105015777091735) (lf 52233044189211) (lf 3187075)) (node (node (lf 101165808386184) (lf 128657491050586) (lf 101165808386184) (lf 101165808386184)) (lf 1564735) (lf 123710025162959) (lf 3424567)) (node (lf 2886000675) (lf 127008023044291) (lf 131957033582792) (lf 3391851)) (node (lf 15906218149) (lf 62128917192783) (lf 62129856946225) (lf 14630821978))))) (node (node (node (node (node (lf 548883) (lf 15704342533) (lf 548883) (lf 548883)) (lf 3288719399) (lf 101553901283135817486237712) (lf 1657386792661942320)) (node (node (lf 927837191354318982) (lf 100067638165556) (lf 927837191354318982) (lf 927837191354318982)) (lf 101167352037526) (lf 50033349713947) (lf 3326211)) (node (node (lf 32437673615379) (lf 128657893703776) (lf 32437673615379) (lf 32437673615379)) (lf 4228309023) (lf 1008928926440472734) (lf 3391803)) (node (lf 93469629776035) (lf 1646665) (lf 61030211084331) (lf 3342701))) (node (node (node (lf 565253) (lf 12482723847) (lf 565253) (lf 565253)) (lf 16040452263) (lf 1744981) (lf 679987)) (node (node (lf 3422773267) (lf 119858981978166) (lf 3422773267) (lf 3422773267)) (lf 16711622839) (lf 68725718605909) (lf 3162383)) (node (lf 4093878293) (lf 1441185969646010416) (lf 141302345474209) (lf 3211591)) (node (lf 6912598055) (lf 128106595131529) (lf 7315742765) (lf 3252619))) (node (node (node (lf 900799099506311300) (lf 16107044871) (lf 900799099506311300) (lf 900799099506311300)) (lf 3959873587) (lf 120960574849172) (lf 138554170359994)) (node (node (lf 7822230220957683957892) (lf 138550948364346) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4094124077) (lf 139103053766869) (lf 3244315)) (node (lf 6375612447) (lf 4899512387) (lf 7315677221) (lf 3359063)) (node (lf 1333096278577676296) (lf 7315497035) (lf 1135039063399416012) (lf 3359103))) (node (node (node (lf 918828892453732484) (lf 14362001425) (lf 918828892453732484) (lf 918828892453732484)) (lf 101167217803412) (lf 8120885333) (lf 210014103650366)) (node (node (lf 7896026205551422750854) (lf 136353669906516) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 103916399665309) (lf 6510338127) (lf 3309867)) (node (lf 14966841503) (lf 56630151028807) (lf 131407143297191) (lf 3391845)) (node (lf 3288703013) (lf 7449731147) (lf 132507192090855) (lf 12214255621)))) (node (node (node (node (lf 1597573) (lf 16643981317) (lf 1597573) (lf 1597573)) (lf 4228243499) (lf 132506252353737) (lf 141303419347177)) (node (node (lf 401425) (lf 117659824472116) (lf 401425) (lf 401425)) (lf 3825655861) (lf 12765561280206010400794) (lf 3482023)) (node (node (lf 10404368998033204142098) (lf 128658296356966) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4228341815) (lf 53332690051153) (lf 3375425)) (node (lf 3557072931) (lf 5436416071) (lf 61030076604459) (lf 3375473))) (node (node (node (lf 1613957) (lf 14227767303) (lf 1613957) (lf 1613957)) (lf 401455) (lf 46734814781461) (lf 141303956185273)) (node (node (lf 84672462880915) (lf 131953610063926) (lf 84672462880915) (lf 84672462880915)) (lf 34638710399027) (lf 68725987057749) (lf 3293455)) (node (lf 10537361557) (lf 1441184869865881632) (lf 9445746397716005126304) (lf 3162443)) (node (lf 88859811120685952352403462) (lf 1044949476249747592) (lf 7584194637) (lf 3449251))) (node (node (node (lf 237573) (lf 16912449543) (lf 237573) (lf 237573)) (lf 3959840787) (lf 5839052823) (lf 208915598770236)) (node (node (lf 47832447049751) (lf 123158724870216) (lf 47832447049751) (lf 47832447049751)) (lf 33539064504349) (lf 123709890928797) (lf 3211553)) (node (lf 6375596055) (lf 5704851525) (lf 195720318304292) (lf 3359067)) (node (lf 58827831894059) (lf 7315497029) (lf 62129856929895) (lf 3473791))) (node (node (node (lf 253959) (lf 15033171985) (lf 253959) (lf 253959)) (lf 34638307680295) (lf 6510256201) (lf 141304224751841)) (node (node (lf 12416458901) (lf 126458199326806) (lf 12416458901) (lf 12416458901)) (lf 139100905971885) (lf 6376087583) (lf 3375413)) (node (lf 10625756950164884652048) (lf 98530627489893313900199942) (lf 1071984270166769830) (lf 3539301)) (node (lf 7315365933) (lf 14966989007) (lf 131407411994799) (lf 13422362629)))) (node (node (node (node (lf 1335443) (lf 139271) (lf 1335443) (lf 1335443)) (lf 7449600047) (lf 5839167571) (lf 9445818464107210014928)) (node (node (lf 1450129) (lf 128654940913716) (lf 1450129) (lf 1450129)) (lf 8120639543) (lf 14967070923) (lf 3211529)) (node (node (lf 981871590655615122) (lf 131957099724906) (lf 981871590655615122) (lf 981871590655615122)) (lf 4228309023) (lf 6510321745) (lf 3522881)) (node (lf 3557138469) (lf 5436416009) (lf 13355929156955920744490) (lf 3482023))) (node (node (node (lf 319495) (lf 14630469639) (lf 319495) (lf 319495)) (lf 925745) (lf 51132995510293) (lf 16712007864)) (node (node (lf 10182836931262867980292) (lf 116560715481146) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 11584834534455804051498) (lf 68725718556701) (lf 3227925)) (node (lf 14832378013) (lf 5033746499) (lf 876643) (lf 3342667)) (node (lf 127005875364007) (lf 58829979607107) (lf 8389501005) (lf 3187075))) (node (node (node (lf 9887797121271134814212) (lf 12214255633) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 29140480991253) (lf 122609976533143) (lf 16980484317)) (node (node (lf 10671546515) (lf 136352864600136) (lf 10671546515) (lf 10671546515)) (lf 4094074925) (lf 139103053717661) (lf 3408169)) (node (lf 10805829783) (lf 117111747289283) (lf 1892455) (lf 3539291)) (node (lf 129204361715875) (lf 14027432133) (lf 7584211023) (lf 1105925))) (node (node (node (lf 1433745) (lf 15704342545) (lf 1433745) (lf 1433745)) (lf 11437260579666835849238) (lf 1549304248956272724) (lf 141304157634784)) (node (node (lf 101165808402580) (lf 138552827412566) (lf 101165808402580) (lf 101165808402580)) (lf 1135011022429913244) (lf 123710025195735) (lf 3522869)) (node (lf 2617548835) (lf 118211393167559) (lf 136904835915977) (lf 3457383)) (node (lf 11879686309) (lf 16040714439) (lf 1076488969238724782) (lf 14362001413)))) (node (node (node (node (lf 1089541) (lf 12080021511) (lf 1089541) (lf 1089541)) (lf 11745452199) (lf 6107619411) (lf 9445818464106941382832)) (node (node (lf 3422724115) (lf 102266795671606) (lf 3422724115) (lf 3422724115)) (lf 8120639541) (lf 53332555817037) (lf 3244301)) (node (node (lf 6241361947) (lf 138554572243056) (lf 6241361947) (lf 6241361947)) (lf 105015844192414) (lf 123710025212113) (lf 3490115)) (node (lf 1368103) (lf 110514274869385) (lf 7584194667) (lf 3424627))) (node (node (node (lf 1368199) (lf 15435874311) (lf 1368199) (lf 1368199)) (lf 3691421747) (lf 120960574849172) (lf 2072763)) (node (node (lf 117110136283283) (lf 126456320278586) (lf 117110136283283) (lf 117110136283283)) (lf 11584834533905444192282) (lf 123709890978005) (lf 3227927)) (node (lf 1302559) (lf 13356277955) (lf 6913024067) (lf 3375445)) (node (lf 3288653861) (lf 981897982156300482) (lf 132507057873101) (lf 3416479))) (node (node (node (lf 1286277) (lf 13422362641) (lf 1286277) (lf 1286277)) (lf 11363464594523139899412) (lf 122060220711062) (lf 7449862207)) (node (node (lf 14429708439) (lf 123159530176596) (lf 14429708439) (lf 14429708439)) (lf 8389107741) (lf 9298167940976408625308) (lf 3162411)) (node (lf 12819095707) (lf 954875284410613892) (lf 1612345298024710182) (lf 3342687)) (node (lf 3288703019) (lf 6376005711) (lf 7449960495) (lf 1089553))) (node (node (node (lf 1695879) (lf 16643981329) (lf 1695879) (lf 1695879)) (lf 101717107859607) (lf 51133398278171) (lf 3195139)) (node (node (lf 50029859676187) (lf 131956025983066) (lf 50029859676187) (lf 50029859676187)) (lf 4228341815) (lf 123710025162911) (lf 3473719)) (node (lf 3422871587) (lf 127008023109831) (lf 136355080093896) (lf 3441003)) (node (lf 15906349229) (lf 62127843418185) (lf 1657386792662171728) (lf 15033171973))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15704563818) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4228259887) (lf 132505178595529) (lf 1657386792527724592)) (node (node (lf 1187857) (lf 102266661453876) (lf 1187857) (lf 1187857)) (lf 855785096552431766) (lf 12765570287955625001034) (lf 3350935)) (node (node (lf 50031738740763) (lf 131956428636256) (lf 50031738740763) (lf 50031738740763)) (lf 516151) (lf 1004422578034032798) (lf 3440955)) (node (lf 1351717) (lf 44535120453701) (lf 59930565173291) (lf 3285391))) (node (node (node (lf 1122437) (lf 12483354682) (lf 1122437) (lf 1122437)) (lf 16040583343) (lf 5704933445) (lf 203416228479026)) (node (node (lf 10134659219) (lf 123157516910646) (lf 10134659219) (lf 10134659219)) (lf 16711622837) (lf 51133398294557) (lf 3211535)) (node (lf 6241361941) (lf 1441185969646010400) (lf 1153045214564942032) (lf 3227975)) (node (lf 6912663591) (lf 1044949476249747652) (lf 68726792478797) (lf 3375481))) (node (node (node (lf 237585) (lf 16107233392) (lf 237585) (lf 237585)) (lf 3691405347) (lf 1761367) (lf 2072701)) (node (node (lf 1237015) (lf 116561655005256) (lf 1237015) (lf 1237015)) (lf 4094124061) (lf 121510733455517) (lf 3277083)) (node (lf 2080595991) (lf 5167947843) (lf 6644342821) (lf 3424599)) (node (lf 1333096279248781320) (lf 5436448837) (lf 1135039063399415980) (lf 3383707))) (node (node (node (lf 253969) (lf 14362484822) (lf 253969) (lf 253969)) (lf 103366241058964) (lf 6510272585) (lf 210014103650366)) (node (node (lf 10805764245) (lf 138552693194836) (lf 10805764245) (lf 10805764245)) (lf 139100906021045) (lf 6510338079) (lf 3326251)) (node (lf 1318945) (lf 56630687899719) (lf 130857454854342) (lf 3424613)) (node (lf 7315267629) (lf 6375989319) (lf 132507192058063) (lf 12214902838)))) (node (node (node (node (lf 1204359) (lf 16644087928) (lf 1204359) (lf 1204359)) (lf 7449468971) (lf 8265082710607389065360) (lf 132507057856721)) (node (node (lf 663569) (lf 119858847760436) (lf 663569) (lf 663569)) (lf 3825655861) (lf 12765570287405265141786) (lf 3514795)) (node (node (lf 102815008776339) (lf 131956831289446) (lf 102815008776339) (lf 102815008776339)) (lf 4228341807) (lf 53332690051105) (lf 3408193)) (node (lf 3557138469) (lf 5436416069) (lf 58830516477995) (lf 3408241))) (node (node (node (lf 1105927) (lf 14228185172) (lf 1105927) (lf 1105927)) (lf 401453) (lf 6241820741) (lf 17181909224)) (node (node (lf 1220629) (lf 136351656640566) (lf 1220629) (lf 1220629)) (lf 34638710399019) (lf 68725987057741) (lf 3326223)) (node (lf 12684861595) (lf 1597507) (lf 1153045214564843680) (lf 3195211)) (node (lf 100617059360931) (lf 1044949476249731208) (lf 7584194605) (lf 3473785))) (node (node (node (lf 368669) (lf 16912539772) (lf 368669) (lf 368669)) (lf 92484965266054652776169490) (lf 52232641470535) (lf 208915598639164)) (node (node (lf 10256632915856606773254) (lf 126457259802696) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 68723570860085) (lf 139103322218701) (lf 3277089)) (node (lf 6375858207) (lf 5704884293) (lf 195719646969892) (lf 3391835)) (node (lf 58827831861283) (lf 7315628109) (lf 7584211051) (lf 3506559))) (node (node (node (lf 385031) (lf 15033573472) (lf 385031) (lf 385031)) (lf 11437260579666835947558) (lf 8120967253) (lf 141304224686305)) (node (node (lf 12416360585) (lf 128657222615126) (lf 12416360585) (lf 12416360585)) (lf 139100905971869) (lf 6376054863) (lf 3391797)) (node (lf 15100813471) (lf 98531217785703672605851654) (lf 130857387475110) (lf 3359079)) (node (lf 90673421238059478307651620) (lf 13893198023) (lf 1080995317913796814) (lf 13422862408)))) (node (node (node (node (lf 1597587) (lf 1187847) (lf 1597587) (lf 1597587)) (lf 11879702695) (lf 6107603027) (lf 9445818464107210014896)) (node (node (lf 1712273) (lf 131953475846196) (lf 1712273) (lf 1712273)) (lf 8120639543) (lf 999920078253801626) (lf 3227913)) (node (node (lf 2214830107) (lf 136355146301546) (lf 2214830107) (lf 2214830107)) (lf 105015911309487) (lf 6510321697) (lf 3547567)) (node (lf 99517413499043) (lf 12101424440460528091144) (lf 13355938164155175485482) (lf 3539313))) (node (node (node (lf 581639) (lf 14630838362) (lf 581639) (lf 581639)) (lf 132503030849709) (lf 12544200348022960848916) (lf 140754200363192)) (node (node (lf 10182981046450943836164) (lf 117660227125306) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 11584834534455804051482) (lf 105180088500219139439820828) (lf 3277077)) (node (lf 12684861589) (lf 5570617411) (lf 811075) (lf 3178833)) (node (lf 819750800901554310) (lf 12175256455500821782594) (lf 8389500973) (lf 3219847))) (node (node (node (lf 1286289) (lf 12215001142) (lf 1286289) (lf 1286289)) (lf 11363464596172608782372) (lf 14899929286) (lf 16980353213)) (node (node (lf 12282159251) (lf 138551887888456) (lf 12282159251) (lf 12282159251)) (lf 4094074909) (lf 8265136760400524181660) (lf 3424553)) (node (lf 12819112095) (lf 117111747322053) (lf 61029808365607) (lf 3178845)) (node (lf 1053937981860438178) (lf 14832738501) (lf 7584210991) (lf 1089543))) (node (node (node (lf 1695889) (lf 15704662122) (lf 1695889) (lf 1695889)) (lf 11437260579116744491030) (lf 1549304248285167688) (lf 141304157569248)) (node (node (lf 101165137297544) (lf 123159932829786) (lf 101165137297544) (lf 101165137297544)) (lf 1135011022429847708) (lf 123710025195727) (lf 3359031)) (node (lf 2885984291) (lf 127007486189767) (lf 136905372803273) (lf 3539303)) (node (lf 12685025453) (lf 16040845519) (lf 1974385) (lf 14362386518)))) (node (node (node (node (lf 73733) (lf 12080701492) (lf 73733) (lf 73733)) (lf 12819226795) (lf 5839151123) (lf 9445818463007429755056)) (node (node (lf 5570207763) (lf 109963377180726) (lf 5570207763) (lf 5570207763)) (lf 991289) (lf 68725987057755) (lf 3260685)) (node (node (lf 2214830101) (lf 138555109113976) (lf 2214830101) (lf 2214830101)) (lf 105015844126878) (lf 141302345490653) (lf 3178821)) (node (lf 3691307043) (lf 128107132035271) (lf 68727060930667) (lf 3473779))) (node (node (node (lf 1630343) (lf 15436144742) (lf 1630343) (lf 1630343)) (lf 3959857203) (lf 14765695124) (lf 1925339)) (node (node (lf 14295474325) (lf 128655343566906) (lf 14295474325) (lf 14295474325)) (lf 855787295844155546) (lf 139103322218715) (lf 3277079)) (node (lf 2214846491) (lf 13624713411) (lf 6913024035) (lf 3391829)) (node (lf 3825524773) (lf 1053955576194228418) (lf 132507057873069) (lf 3441021))) (node (node (node (lf 1417373) (lf 13422960712) (lf 1417373) (lf 1417373)) (lf 11363464596172608667668) (lf 122060220711062) (lf 25636487262)) (node (node (lf 14429905047) (lf 126458065109076) (lf 14429905047) (lf 14429905047)) (lf 68723570810925) (lf 1826911) (lf 3195179)) (node (lf 14966579355) (lf 954875284611965060) (lf 13208364209366475784230) (lf 3490145)) (node (lf 3020251173) (lf 7449747535) (lf 7449927759) (lf 1187973))) (node (node (node (lf 1433759) (lf 16644186232) (lf 1433759) (lf 1433759)) (lf 105015642742935) (lf 51133398212635) (lf 3219847)) (node (node (lf 32437539397651) (lf 136354072559706) (lf 32437539397651) (lf 32437539397651)) (lf 4228341791) (lf 122610245099727) (lf 3506487)) (node (lf 3422904355) (lf 7896134315035445444742) (lf 136355549880520) (lf 3457387)) (node (lf 8707709976289488486564) (lf 62128917192781) (lf 1657386792662171696) (lf 15033475168))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x239447984611211 0x11bc23288ea9243 0x236423488dc9247 0x2212490c9211246) (w 0x2332492c2950536 0x2322493c46908d6 0x249e49388eb08e6 0x116a494c0c10881)) (q (w 0x1a2c3df492b81be 0x1c2497c64b125b 0x1edc35349318d4e 0x24ce00380710cfa) (w 0x115a49ac34d1199 0xb64326493786f2 0x198249dc5ab1273 0x1f1c37b493d861a))) (q (q (w 0x9bc4a0c7a7127f 0x19e43da86989287 0x1a4a2c00700aa 0x19ec05886798cf2) (w 0x15433f869a928f 0x24824a4c6a70d37 0x24d446e494b88ae 0x25360d3826e926b)) (q (w 0x152c4a7c68d0ed1 0x254e3ca877492a3 0x1ef43d449558dfa 0x1b4a4acc76512af) (w 0x1734481495b8f8e 0x257e29a859692bb 0x1de24b0c2270109 0x16842c847798f8e)))) (q (q (q (w 0x61c13349638a6a 0x14d42ce859292cb 0xfd61fa896092cf 0x1a4b0c20303a1) (w 0x19fe33f867d0a6e 0x98a4b4c4170c4d 0x25ae06082a70cb2 0x153a4b6c5330a99)) (q (w 0x1f1c3b7496f869a 0x96c2ae86ed12e3 0x25ce11e828f034e 0x25d611f82cf04ad) (w 0x15aa371c7870dc5 0x18ba4bbc3790aea 0xa8c14249798ce2 0x25f620b87f092f7))) (q (q (w 0x1c9a4abc9570ddd 0x1eb43e547278f4a 0x116a4c0c74712ff 0x8412d498386f2) (w 0x2124c2c23f0046 0x1f6c3ea8319062e 0x1c0e3498702930f 0x1e543d74989856a)) (q (w 0x2636299854e9317 0x263e3d486890eca 0x1e424c8c3650ab1 0x1e9a4c9c7ab0f5a) (w 0x1f1c3e2499592e2 0x19844ccc7a7132f 0x26764a786f29337 0x1ef439f499f8a9e))))) (q (q (q (q (w 0x1d0e34787428e7f 0x1ea43de86ef04b5 0x1bd634886f49343 0x117a4d1c5cb0ad1) (w 0x262c36c49a58a02 0x269e206852e9317 0x1dc24d4c4e10cc5 0x24fc37649ab8d12)) (q (w 0x8f412d826f135b 0x7124d7c0230042 0x26c637b86930da6 0x11624d9c4df0cc5) (w 0x174c40449b589fa 0x1f124dbc6710cc2 0x26e60e2895b92b6 0x1ea44ddc7bd0f75))) (q (q (w 0x26fe1bd845e937b 0x189c37687c70f31 0x270e34686d89383 0xa0a4e2c2c90c9d) (w 0x17ec32649c78546 0x1c3c3df8661064a 0x1a4c344868b0f8a 0x97c37686ef0de2)) (q (w 0x17ee011802105b2 0x1f14349878d0bfd 0x1a4c3e286629393 0x27362ea865e9397) (w 0x1bb24e7c9990cc5 0x15c440449d19396 0x69c0e48801046a 0x1b0a4e9c023003e)))) (q (q (q (w 0x43435386c38f6e 0xfac33046a780e2 0x1eac31549d58cc6 0x69c40049d78d16) (w 0x1c424edc57113b3 0x18aa4eec7ab0f5a 0x278634989df8f4e 0x279633089e38f8a)) (q (w 0x198a360c7b50d81 0x1a2c3d549e793c6 0x6744bb89d893d3 0x1bdc3e3870c93b3) (w 0x27b61ab843a93d7 0x137c4f7c37908b9 0x26de4db86631002 0x19824f8c5770c5d))) (q (q (w 0x174c4cd49f392fe 0x170c032499b8c56 0x27de3de876493eb 0x20224fcc4f508b1) (w 0x278c32f49fb8802 0x1bba4ffc4df13fb 0x26843154a018f7a 0x8c00f81c49343)) (q (w 0x28161ef865e9407 0x18ca503ca010e1d 0x15c43174a098546 0x283611180849417) (w 0x1b52507c3790acd 0x138c3314a1193ee 0x14cc2e9855a9427 0x285e2d58552942b)))))) (q (q (q (q (q (w 0x156250cc5330ab9 0x28762e98a1b8a66 0x27d250fc92d0de1 0x8c4c645c18b82) (w 0x139433349f5804a 0x1a4c3b1854e9443 0x287c3274a238f8a 0xc7a513c25f144b)) (q (w 0x1d8a514c1650446 0x1eb436b4a2b932e 0x28be2ef865e945b 0x286236dc6910db5) (w 0x28c64ef86930ede 0x192a519ca1113e9 0xcf41c04a358b56 0x28e64fa8800946f))) (q (q (w 0x285a51dc9f90ff1 0x71436a86890eca 0x8c00f897b033a 0x20243368811004a) (w 0x28ac32f4a178ce2 0x1c434386ae947b 0x28123aec75d0d5f 0xb2415b4a0587ba)) (q (w 0x29062d5864c947f 0xd9c2ac4a438592 0x2002523c53b148b 0x15c40e28a339466) (w 0x276e011801f13b6 0xcac022816701f1 0x1a2c3e28711136e 0x72436986d70d26)))) (q (q (q (w 0x276c4048677046a 0x1f54011801f003a 0x26de18380c70fb6 0x1da4330868d0f99) (w 0x198c288832a93b7 0x1a4c34587c50e22 0x8d40e486d30dae 0x19ac33688090ffa)) (q (w 0xc1c011801f136e 0x3044b5843e9493 0x18ca4b5c2a70c66 0x292615386351492) (w 0x5b2525c5711471 0x8d4284832b0282 0x1c4452588090cee 0x1b5c344868b0eca))) (q (q (w 0x8c00f81c50daa 0x280a026c04d0fb2 0x1fc20a0c5751466 0x25ac3fe86d788da) (w 0x13415386330cda 0x19ec36581410fda 0x25ec35c82fb033a 0x29243f280d3138e)) (q (w 0x18cc06380010fa6 0x1363fa82a70c6a 0x7223ecc9710ec5 0x280e011801f046a) (w 0x712519c2a70c69 0x1b4c51989d393a6 0xc1c33187c50d26 0x1342258023003e))))) (q (q (q (q (w 0x50423387ec9493 0x285c31a819d0ffa 0x31c52487e512f6 0x18ca026c04d054e) (w 0x1360268a17854e 0x1d1a3a2c7c70e89 0xc1c33147478f5a 0x1164526c4df1493)) (q (w 0x96c37686930f8a 0x8415287e5047a 0x1343f080c70046 0x8c0108a26949f) (w 0x1a4c3e28a4c944f 0x8411e825b0dda 0x261c1414a4d8046 0x27ea4c2c9850fd2))) (q (q (w 0x1cac3b483971496 0x1bbc37986890d1a 0x19ec3a58477130a 0x1f4c3f280d30d72) (w 0xd84012801f0002 0x203422c845b07e6 0x18d452687f5018e 0x1164527804d0fc2)) (q (w 0xe5e3fa80c7101a 0x19ec4db86b901a5 0x1ff423a866d0e96 0x18d400087d3072e) (w 0x640687f5149e 0x6744ec82850fc9 0x129451d40d38282 0x19b440882d9144e)))) (q (q (q (w 0x34c3f6846d0ffa 0x1f8406386350002 0x20343fa8a4f009a 0x34e2718a488003) (w 0x69c2e585691001 0xc1c4d78661033a 0x96c37686930f8a 0xa9431687e5047a)) (q (w 0x1343f080230042 0x27d45088a028283 0x15dc2ba88091002 0x50423387ed0c6a) (w 0xc1c14187e4872f 0x204440485fb05f6 0xe5c3fe866d0ce2 0x1f8406380010282))) (q (q (w 0x274a000c80d009a 0x1b543178023003e 0x8f412d86ef0d12 0x8c01082a50fca) (w 0x4319804d0fc2 0x55c0b94001901a 0x11407c80f70262 0x1f5400e86710aee)) (q (w 0x19da026c0c70fb6 0x15d451c41418a12 0x5044b586d6872f 0x11d629184588283) (w 0x11407c81410ffa 0x1a243b283970fda 0x202411a81c30daa 0x271c4bd819d009a))))))) (q (q (q (q (q (q (w 0x7c00e82930fca 0x31c3ed87d50046 0x414587e10c6a 0x1fc20a0c7f5101a) (w 0x11407b80c108c6 0x1a243b283970fda 0x202411a81c30daa 0x271c4bd819d009a)) (q (w 0x7c00e82930fca 0x31c3ed87d50046 0x20340a0828b0c6a 0x1ee2026c7e10002) (w 0xa2c31a4141932e 0x11de0a0864a872f 0x13600082990099 0x18ca291c19d0509))) (q (q (w 0x1f1433445fb8516 0x1ae63b185d30d26 0x2034000804d0bf5 0x13615386308003) (w 0x1a2436bc7a90c55 0x1d2e0ce85688e57 0x3e23b4c3070cc1 0x1684402447588ea)) (q (w 0x26161868a1292d7 0x159a377c72b0ddd 0xdd422e472b8bce 0x11943f8498789f6) (w 0x187c10d8614935f 0x274e3d7862a936f 0x159a346c6d90d1a 0x138447f46d986ee)))) (q (q (q (w 0x17a430e49d98c76 0x280e1eb835c93f7 0x15a2395c37d0e55 0xbca508c5e90362) (w 0xd72179c2f500be 0x1cb217ac33f07a2 0xc04332472d8f6a 0x289e4ce854c8ccb)) (q (w 0x4241da83b11289 0x73c24484870206 0x1d6c3c44a3b8396 0x293603885e30d5a) (w 0x152c527c92f0ecd 0x294e16c864e94a3 0x19e252ac5a10c95 0xd342a546798cf6))) (q (q (w 0x1eae49787aa8cf7 0x95a34cc69900a9 0x24be14d823f0586 0xcaa52bc19d0ab5) (w 0x24e252cc169060a 0x8f41384a5b8b42 0xedc343873494bb 0x252403846878dce)) (q (w 0x19f63db867c8dcf 0x14d44a4c59d0a95 0x9bc4f986fa94bf 0x298e2d0864c94c3) (w 0x152a532c0af04c9 0x299e29a85a3069e 0x192a534c1a70ab9 0xbf41384a6b895a))))) (q (q (q (q (w 0x29be1a5854a94db 0x12642214a718b46 0x29d62ec855a94e7 0x98253bc4010c0d) (w 0x24b43b34a798546 0x29ee0de85fe925b 0x197a53ec92d14c5 0x1d9c2a64a7f89c6)) (q (w 0x173c53f4a818d16 0x2a162ec85589507 0x1d8c2a64a8786ce 0x1c52544c7c50d26) (w 0xc044d446918d22 0x18ec42d886b0e2b 0x14d42a64a8b8c7a 0x1a243b2854c951b))) (q (q (w 0x2a2432f4a8f8f52 0x6cc2b54a898b9e 0x2a4e0d9856e9523 0x2a1e2b88a8710e5) (w 0x2a2254ac5f50c35 0x197a544c5350b3a 0x172c30c4a978b9e 0x164335865f0b92)) (q (w 0x2a6604b809500b6 0x21fa54dc2350bfd 0x118c42f4a9d88ca 0x3945048a9c953f) (w 0x219c039881b014e 0x39415080fa9543 0x24c04880731036 0x2a9623288669547)))) (q (q (q (w 0x2a9443f82a701f5 0x2a8604980911542 0xea2552c30704e1 0x118c1b0885f06ba) (w 0x1bfc347874908a6 0x29c07d828b154a 0x215c072823d002e 0x1cc40d805b0fbe)) (q (w 0x105404b80930122 0x1a3e063886310ce 0x35c15280c501f5 0x24402b87df0d1e) (w 0x147c55088530126 0x219c54e886309be 0x1184437468f90c6 0x219c431868f0dff))) (q (q (w 0x1d2611a81c68d1f 0x97a550c30704e9 0xe0c1d44aa78326 0xd74231885f0aea) (w 0x1dc40d805b0fbe 0x218c43380970122 0xd741d78a9e9553 0x25c048805b0fbe)) (q (w 0x31400b8aa910c6 0x15c3ef82a701e6 0x1a3c43380930122 0x2aa6160864e8fbf) (w 0x1a3c04987df01f1 0x218c4338a9d0122 0x24414580f88d1f 0x1e6431347df8126)))))) (q (q (q (q (q (w 0xb0c15b4a9d8d26 0x137427a84da9557 0x2ab6347805b00ae 0xa84557c0df01f1) (w 0x2922558c0930122 0x277c559c6930f8a 0x2ac442b829509be 0x18f442d4ab18d1e)) (q (w 0x1a4c3e286630602 0x2ab426f829b13be 0x181a4efcab110a6 0x1b543c781c9072a) (w 0xd342a987650d12 0x64c50b8852872b 0xe561458235072a 0x64c12b899d12dd))) (q (q (w 0x2ac631c88768ecb 0x217c43d83950b3a 0x18bc31985750ae2 0x2ad63d68772872b) (w 0x1eb437d4ab78f96 0x9bc55cc7cb0df7 0x1e6a55dc3071492 0x189c2ad89ab9356)) (q (w 0xa9442b823d034e 0x2af643985330ba6 0x189c11e82a510ad 0x25bc3b186930f32) (w 0x2af443d857710be 0x214c43985330326 0x18cc3178395142e 0x21ac20b89df10fe)))) (q (q (q (w 0x1a3c431851f09ea 0x69c2ad4395955a 0x1e66315887e8d1f 0x197a4efc59b0a95) (w 0x2ab63b9868b0f96 0x135a55ec5d30cbd 0xe5402d80570922 0x19ac2b8861c872b)) (q (w 0x217a30ec097012a 0x64c4b64abf88e6 0x2b0e1a184409583 0x215a154c0c10551) (w 0x2441458295155e 0x2bc5614aaf8126 0x2b1611e82569587 0x140a563c19304ad))) (q (q (w 0x1dc03984c50996 0xa9407c4ac9872a 0x24c0488acb81be 0x2b3e3208876959b) (w 0x166c5604ad1952e 0x18bc2b8861b10e6 0x140a569c097012a 0x2b4c3388ad58922)) (q (w 0xc0442d8ad110f6 0x1d9c32f86630b96 0x1efc349868b0f8a 0x214c16c864f0f72) (w 0x126403b80730546 0x1a2e564888309be 0x18cc568c51f15a9 0x1a2e03b80730d16))))) (q (q (q (q (w 0x1a243d48aaf0c55 0x1efa569ca350f76 0x2b5e3278ad593ae 0x1a2c43f849915a5) (w 0x18aa569cac91106 0x2b4430d4ad98f56 0x197c32585cb0b36 0x1a4c34487c50f76)) (q (w 0x1dc03987a70f52 0x137c24c8097012a 0x2b4c43d8ac91106 0x2b6e0a0865e95a7) (w 0x1e66569868b0f31 0x1e62569c1410c9d 0x1a2e345887f155e 0x214c3ccc0c101f5))) (q (q (w 0x24c048828b0522 0x1a4c3dc8a3495bb 0x1f1c3c64adf8f8a 0x17f4571c7c515c3) (w 0x2b42573c65f15cb 0x95a568c07700e6 0x193c0c987c30dea 0x292416c8ad295d3)) (q (w 0x2bae42b8a1710a6 0x1eae31585ab0f55 0x192c2e5859b0c35 0x1a243e287bb0cbe) (w 0x18ac3d387a90d26 0x21ea344c097012a 0x21fc344c6890f56 0x137c24c828b15d6)))) (q (q (q (w 0x2b443458ac91106 0x126456e86888f8b 0x2b24441839509be 0x1a26568868b10ae) (w 0x1f14344863310fd 0x12f4283468995a2 0xe5403b80730a0a 0x11a443743958d12)) (q (w 0x1a4c3dc864a8d13 0x11a443f468b8ede 0x304551469390de 0xa543ef885701ae) (w 0x2a8e14d862a8f8b 0x95a564c2cf0c9d 0xa9c3cc4a25944a 0x18ca568c0930122))) (q (q (w 0x126456b4add854a 0x2bb6237886295d7 0x219a577cad514a5 0xea442f4af188d2) (w 0x2bd62cf864a95e7 0x1d7a57bc1870a9d 0x1dd42ac475f8ec2 0x1aa403847758f2a)) (q (w 0x2be62ce8a8c8d53 0x214a57dc3010cc1 0x1e543c947c58f8a 0x2bfe3e6860515fb) (w 0x216a580c5d310f5 0x192c4e285a1159e 0x18ac3d487bd0f76 0x2a6a567c8830932)))))))) (q (q (q (q (q (q (q (w 0x2c0e32088770b9e 0xb24582c2350649 0x1c3c581885b0602 0x1eec3ca87bd0f26) (w 0x21ec2d5864b0f82 0x1264567887f0ce2 0x16c26c852f1106 0xe5404b809300ae)) (q (w 0x2c0e320885a959f 0x168430c85e510ed 0x2c1e04b80950b36 0x1f1614d8aaf0f89) (w 0x3ec060829b10a5 0x24c567828b0122 0x2c2e56888529613 0x2b3c584887f0532))) (q (q (w 0x287455b8662959f 0x2c363288ace9613 0x189c32f897f0f39 0x1dc5058a9492ff) (w 0x2a5604b809500ea 0x28ec22b841d10cd 0x1dec50e859306c2 0x1eb43de87730e9e)) (q (w 0x1f6c54b87cb0f92 0x167429a8817010e 0x100457348178b9e 0x205c439857510be) (w 0x2a5443d859d0b9e 0x1954317885b10ee 0x1264270863d0c72 0x132c437886b072a)))) (q (q (q (w 0x21da40bcb0d159e 0x172c2ec861b0b76 0x219a2ddc097012a 0x15641b0846908ae) (w 0x197c3e587ad0ee6 0xe5427085bb152b 0x2b3c265886f10d6 0x205c43f88730a66)) (q (w 0xd4c1c14ae7961a 0x206c03b83ad075e 0x1a221c1c0970122 0x205c43f8acf0996) (w 0x115c1bc8abe8d13 0xe54573868910ce 0x21fc56784cb10de 0x24dc5784689902e))) (q (q (w 0x115a40dc47310be 0x1dcc2ac8abf86c2 0x174c54a4ae78f5a 0x138440d88730a66) (w 0x205c43f868910f6 0x21ac56784cb10de 0x19442974689872a 0x16c34484d709b6)) (q (w 0xe5404b809300ae 0x136e17d866089af 0x12fc2628aed10dd 0xe5422c468989ae) (w 0x206e31f8876902f 0x19ea54ac0df08b1 0x17f233dc5330b56 0x37c42b4acf8b56))))) (q (q (q (q (w 0x1c0638b870095db 0x2bc63df86fb04e1 0x1bda586c9c5048a 0x190c42d46f793c2) (w 0x126414a8b0d13c3 0x2c3642b888309ae 0x205e58680c7102d 0x135c40b830d13c1)) (q (w 0xe5454a481790ae 0x1a264338689102e 0x205e2d5868b1439 0x219c3448acd10fd) (w 0x294c1468af0961b 0x173c40d4af1847a 0x2b7c3304b0f90f6 0x19c443d8307161e))) (q (q (w 0x16c24c84dd0a5e 0x220c04b809300ae 0x21fc26b8b0d10ae 0x21fa56fc3950d12) (w 0x1a2656f868915a2 0x190c42d830d15e1 0x1164063868910a6 0x219c26b83950932)) (q (w 0x1a2658688571106 0x135a3bac7750f99 0x1a263448adf8c76 0x2a6a586c7ad0ecd) (w 0x1f043ca85cf0f26 0x21ec2cf84990c96 0x1e4e43b8adf1106 0x19c443784e31531)))) (q (q (q (w 0x1eec5298b0a9533 0x137454c87c90f7a 0x220c31787930ce2 0x15c02d849915be) (w 0x119c43747938d12 0xd3443184bd1533 0x1efc3d687670a96 0x1a2426b84990c96)) (q (w 0x2b7e2ce85351106 0x217c56f84bf1531 0x1e4c2b8857510f6 0x1e4e34484d710ee) (w 0x1e4e3c9863f09ad 0x14ba3a0c7ad0e81 0x205a54cc0970126 0x21ec344849906ce))) (q (q (w 0x152a56fc79310e6 0x1d9e3d683430ece 0x192c1b087bf0752 0x217c29985ab102e) (w 0x1264338887b15be 0x1e4c43980970122 0x206e2e6881a95bf 0x16c26e8adf0a5d)) (q (w 0xe5404b809300ae 0x28d44414adf9106 0xd9c5794b0f8932 0x2bce04b809106c2) (w 0x1dc43de87bb161d 0x1e4c43985330ab2 0x2bcc1a18a50961f 0x220c29985ab161e)))))) (q (q (q (q (q (w 0x1264344879310e6 0x2c3e11a860695e7 0x1e4c439881b15e5 0x15dc1c1481b89ae) (w 0x18643458a868707 0x21dc2e485f50b42 0x1dc02d85330c7e 0x25c04a807500b2)) (q (w 0xe0c42f888310e6 0x1e4c3448499088e 0x206c43d84d715be 0x1a2425f86fe8d17) (w 0x135c34584c510c6 0x1e4e11f82568d17 0x33c35587870d7d 0x119443140cf80e2))) (q (q (w 0x110a543c4bd1037 0x152a56fc029005a 0xefa579c5590fb2 0x267412b43bf867e) (w 0x25464a8879e9623 0x1562352c7b50d49 0x26ae1b386271356 0x2c4e29985351219)) (q (w 0x2c460c98b111581 0x25461a6895112d1 0x25a611f823d1139 0x22ea58ac1f705e1) (w 0xb42204b1788da 0xf45064b198052 0x1e6e3cd8626941b 0x2c6e12282fd04dd)))) (q (q (q (w 0xb2445f4b1d8526 0x2c860b2831e963f 0x4c40b9815908b1 0x2c961d0845a9647) (w 0xa9406f8b2301f2 0x18403182f09647 0x133c2688064964f 0x13542698064899f)) (q (w 0x8d4180832489a3 0x1dca26ac9071176 0x13c433149f393e6 0xc6a595c3151653) (w 0xa2218dc31d00fe 0xc3415b431d8366 0x18e44704b2d848a 0x1eb43b9855a965f))) (q (q (w 0x154c29b83508ee7 0x18c2e34b318a9a 0x26ec3c745c58b8a 0x156a2e3c5ff0c9a) (w 0x107446d4b338a66 0x1dbe570876e966b 0x197a570c5ab0b8d 0x2ce62708b378bb2)) (q (w 0x75a59dc5cb0acd 0x50432641d78c82 0x2cfe24f864a967b 0x2d06054812d0189) (w 0x1c825a1c59d11c1 0xd8422e47218f6e 0x19f40034b45818e 0x2a5c0a08af48cfb))))) (q (q (q (q (w 0x2d2623388c6968f 0x2b962008ae514fd 0x23725a5c49f11b5 0x29025a6c8c708e6) (w 0x1ea43ddc7bd0f76 0x2d4623588d8969f 0x1a8602a875b0d41 0xc545a9c4e70cc5)) (q (w 0x854109826e96ab 0x2d66170864e96af 0x1a940384b5b8962 0x16f42df80648d4b) (w 0x16fe3de877a8b7b 0x1bc23bdc4e911b5 0x2d7612b86f18f5a 0x1dfa5afc4df0a51))) (q (q (w 0x2d44463477f8f2a 0xe1e1c385fc96a3 0x136a5b0cae30cc1 0xdf42b74b6393c6) (w 0xbd601682f496cb 0x2d021dfc3d1077d 0xac0cc4b418052 0xd7e016835e8333)) (q (w 0xd721acc02d06b1 0xf40dc435d805a 0x6ee01e81ba8373 0x66a0b9c09302e5) (w 0xec072419b8056 0x6de01e81b681cb 0x25821fac03f07e9 0x25411d41dd83ba)))) (q (q (q (w 0x8e604a82388477 0x1042062c0290189 0x25c2094411812e 0x103e04b840e8827) (w 0xd6a022c0390089 0xfc1c0435b805a 0xdfe01f837e8703 0x28da4b0c02d1405)) (q (w 0x8405a4a03807e 0x10160478404816b 0x100a021c01f0085 0x941a84403811e) (w 0xdbe01b836e86a3 0xdb21b8c03706e1 0xd40d6436d806e 0x2de01080b6835b))) (q (q (w 0x3420b6c08b02d9 0x173452340d18066 0x2bce2998af2946f 0x1a4a8c53512a1) (w 0x1a0c00346818d02 0x1e34280068d07 0x152342c69f00a9 0x1a8c02a469d8d3a)) (q (w 0x1a7e355807080ab 0x542038c6ad00e1 0x1ba40f741518d92 0x93e375824e83df) (w 0xcea351c71d0675 0x1c6c19d46ab8e32 0x1ab63cf86268677 0x189a364c79d0c4d))))))) (q (q (q (q (q (q (w 0x1e8c31346e98f42 0x7be3ca81ee8c4f 0x1d4a19dc7950675 0x1d840a846eb8ec2) (w 0x1a8e3b086a282a3 0x1d32384c7170e11 0x1ef438247178f8e 0x1c663de874e8e0b)) (q (w 0x1e6a355c7bd0d55 0x1eb4364471b8f7a 0x1b763da86dc8d93 0x1b7a359c7b70d65) (w 0x1edc39746df8f6e 0x1cbe3db87828e3b 0x1a5a127c7b7049d 0x1e9435a46978f4a))) (q (q (w 0x1af63d286bc8d6b 0x1a0a340c7a50d01 0x1e1c34246838f0e 0x1a7e3c3869e8d0b) (w 0x1c2399c75b0e65 0x1c2c00340718eb6 0x1563858054800f 0x6a01dc03b0035)) (q (w 0x1f5400d407d80fa 0xbe017801a8e17 0x6a01cc0390035 0xfc00d403d807a) (w 0x1e603c801a807f 0x6a03dc07b0035 0x20dc00d474d9032 0x1d4e413801a8e9f)))) (q (q (q (w 0x6a3adc83f0035 0x20ac00d4761903e 0x1e1e421801a8f07 0x6a3cac84b0035) (w 0x213c00d479b9076 0x1e7e411801a8f3b 0x6a3d0c82f0035 0x211c00d47a39066)) (q (w 0x3e00780848037 0x212008c0110109 0xc402140138026 0x9c02240438112) (w 0x21600e870a808b 0xe2017c7d7005d 0x1f743a64039804e 0x1d363fd874e8e17))) (q (q (w 0x1d6a3a7c7eb0ea5 0x1f8c3b047539006 0x1d863f787828eb7 0x1e523c1c8070f0d) (w 0x1ffc3cd4787901e 0x1e6e409879c8f2b 0x1e823cec7e70f3d 0x1fdc3d1479f8fe6)) (q (w 0x6e405801a8f43 0xc923d1c19112d9 0xa4c0d3826f13d6 0xc923d2c24505fa) (w 0x11023d6c2fd0526 0x2c8c22d80f7073a 0x2b1a1cec63501be 0x18d23dac23f0532))))) (q (q (q (q (w 0x7e40cc47b78aea 0x2f43dec26504c6 0x1f560c989748f8f 0x15ba3fdc2a51109) (w 0x44a409c03f007a 0x287c326481980c2 0xb3c2d5881f8faa 0x223423488989047)) (q (w 0x543e348279122 0x1e5423487a08f8f 0x20be07082829057 0x20ce22081390875) (w 0x11241bc7d51109 0x257448240458122 0x1f403c85049077 0xac0148264907f))) (q (q (w 0x211e03f85049087 0x2452425c30d0cc5 0x152a427c5ab0b42 0x292444e495d8a6a) (w 0x2d9e1648a629647 0x2c4c5b4c5a10a95 0x22b454b88aa96d7 0xc043314b6d9096)) (q (w 0x29d2591cb2316df 0xec22d4a758a76 0x15cc2b34b71807e 0x6c60d8856e96e7) (w 0x2dd611082250309 0x1b9a5bbc5a11155 0xc925bcc3ff07f6 0x23fa5bdc2fd0592)))) (q (q (q (w 0x9ba5bec909093e 0x27644844b7f848a 0x138427188e893b3 0x23dc27488ea9703) (w 0xb0c3da4b819702 0x2e0e492862a8f6b 0x1ed25c2c6c31261 0x2e1e18089d193a2)) (q (w 0x1c6a5c4c53311d9 0x11844744b8b8a66 0x2e3e38d87c8971b 0x33a35ec6bd0d51) (w 0x14fc1b740cf861e 0x2e462d287a286df 0x22da0f7c5a503dd 0x22ec45a8b9388c2))) (q (q (w 0x2e5e23088f4972b 0x1e925ccc23f0e35 0x443a647a5846a 0x21ae4358013001e) (w 0x18ba5cdc5711205 0x18e44554b9d8aea 0x2e860848944973f 0x176444b85711125)) (q (w 0x7ba5d1c65f152e 0x644162822f0396 0x1c6c3e48b6e83df 0x2dbc1228b8e974b) (w 0x14cc56e8885174f 0x119c4448b9d1126 0x2ea620e8b871122 0x2ea65d48b87111d)))))) (q (q (q (q (q (w 0x22325d5c6b1016d 0x2ea65c08ba9170e 0x1ea448285350e35 0x107414e862b0c72) (w 0x2eb611f88f71212 0x14d42348639122d 0x10745d24bad975a 0xc3c3734baf847e)) (q (w 0x16941668bb18622 0x198c32f85db0b46 0x23ec2a682571767 0x18e44fb8a01132e) (w 0xa7455187a90f4e 0x20d443488ff0326 0x8fc5d68baf0ff2 0x1a6a5d6c8271702))) (q (q (w 0x2ebe2a689310b46 0xc4418785350bb6 0x197c47782cd0596 0x265c31c82570cc6) (w 0x1ea43d389f71402 0xa745518193047e 0x1fd44328831111a 0x2eb65c08bad11e6)) (q (w 0x247c5dac46911e9 0x2ea65d48bad1216 0x24525d6c6391219 0x18e44684bb78c72) (w 0x14ec2ec897e9773 0x2dc35a86c492ff 0x26c09f8bbb821a 0x96415b8327022e)))) (q (q (q (w 0x8d414c8324977b 0x2f06186894c977f 0x2d225e1c6910fa1 0x118c4664b4988c2) (w 0x1a625a4cb4911ba 0xb0c26a4bc58e5a 0x10840838932978f 0x69c53a4bc98846)) (q (w 0x71c0ba81ac9797 0x63c12b41ad8392 0x37c14142cb8596 0x2f3e5df891a979b) (w 0x2f460d281a11265 0x2f4e2a084210e35 0x28042a78ac304b5 0x18ac3d48bd593ee))) (q (q (w 0x14d40c98bd497af 0xa7411f862b0f52 0x21c441e86e697b3 0x10042e785fc97b7) (w 0x282c46588fd0b3a 0x1e3c54288f9126e 0xd841458bd50ee2 0x14d40c984570c66)) (q (w 0x2e1c26f84e111fe 0x1e4a5ecc23f17b2 0x28044cb854d1766 0x18ac3d487a713ee) (w 0x2ece0c98535053a 0x198a5eccbd91751 0x37c4c14bdd8622 0x2f8614f862a97bf))))) (q (q (q (q (w 0x24045f1c63911f5 0x1e125f2cb8709c2 0x2f923c2c5b900aa 0xacc2454bd997b2) (w 0x168c24e83b10b2a 0x1c6429a82c70d3a 0x9bc3fd4be58b7e 0x1a045f28325037a)) (q (w 0x1f843648bd30846 0xa2c29a8851103a 0x1fea5f2c18b0df6 0x1f2c3e48be5048a) (w 0x7bc18087d10d22 0x2f962708ba30f9a 0x224c44483891509 0x153c44b857113e2))) (q (q (w 0x2f9431785351512 0x2e8c3e58b0d156a 0xe2627086330c5e 0xc04544c29f13cd) (w 0x108e21186809747 0x13841c48ba31131 0x2f9631c88948713 0x2f6444d888f0712)) (q (w 0x13542ec8b9a8713 0xaac18082c30cc2 0x137c063845889ab 0x1c3c3e484d49737) (w 0x8fc0c9853517aa 0x18e448244d58516 0x18cc31784d517b3 0x241429a8bd489ab)))) (q (q (q (w 0xa7431587a90c72 0x64c11f84d51212 0xe261c4890b1122 0x135620c841b0cf1) (w 0x2f9e3e586f10f69 0x1ed25f4c4e1170d 0xc0413889ad935a 0xa2c15280c7114a)) (q (w 0x137c11f863308b2 0x2dbc27088ff09c2 0x2ecc5974be797ce 0x239c41688610fe2) (w 0x1884216854e965f 0x11bc597442d84b6 0xb2e11f82ca965f 0x11bc46d4beb853a))) (q (q (w 0x2f9c59784e117db 0x2f1a597c3891752 0x1c3c29989031416 0x1ed43768a01153a) (w 0x105c2fd823f0556 0xe2459788dd11ee 0x2f9e2f28566978f 0x241c5f7c3790ae6)) (q (w 0x154c23885ad119a 0x241433c8699069e 0x14d405980b11206 0x96c29b85390a66) (w 0x27dc500871b17d6 0x8fc0c9862b0f52 0x105c43687fd1072 0x23dc5e38909053a))))))))) (q (q (q (q (q (q (q (q (w 0xe245d48b2f11ba 0x224c0d38aba965f 0x22243fd8575048a 0x17ec236862f0c66) (w 0x224444784e11116 0x2ea423788989753 0xe24597888b1122 0x2cbe04d8bba8713)) (q (w 0x8b405b86b50d51 0xc94193809b022e 0x1a9a5d4c259056e 0x2b744584bbb841e) (w 0xc041618bbc978f 0x1c143e586f1047e 0x2ef63e886910f92 0x22c25e3c28f178d))) (q (q (w 0x1bb449f8271054a 0x2f1c11f83010f6a 0x23d422c80c70c66 0x18ec5c384df09c6) (w 0x2bc21f4bc78712 0x2fce378825917e3 0x1e4a5fac1930aa5 0x2ea25fbc1930dde)) (q (w 0x2ea611f83010586 0x2ebe29a85dd175d 0x2fe629a85a30b25 0x2fee2d683ff0bf9) (w 0x2ecc5fec63f1231 0x247c4088881109a 0xaec04d810c9767 0x2ffe36186df03a6)))) (q (q (q (w 0x265c49e8a951161 0x2ff2600c8f50f4e 0x2fdc1668c01175e 0x2044440884d0326) (w 0x1ea45008beb13ee 0x137c48f829d0c56 0x2ebe27184e509ce 0x2ff612c8119056d)) (q (w 0xf25d7cbaf1765 0x2eba5d9c013001e 0x2ebe1c48bc70c76 0x26c08682031709) (w 0xadc15a8259064a 0x1bc411f83010586 0x1a443e487050f96 0x2cc12c42038fa2))) (q (q (w 0x2f1e11f82cd170b 0xc9a600c4150d91 0x1b22601c2c302d2 0x23ba2a0c4190a82) (w 0xd342a94c058a6a 0x14462888326980f 0x74a604cacd10cd 0x1af40684c0b8a82)) (q (w 0x70235ec27116ae 0x245a606c2090426 0x2340e44c0f8a6a 0xdf45d94c118112) (w 0x10c0e24c138366 0x198a34bc6970342 0x1be43e482711736 0x305406f88b0982b))))) (q (q (q (q (w 0x198c47a84df08b2 0x1bb450089971426 0x33e18880ce982f 0x19f255ec4e31579) (w 0x241260cc4190836 0x5b260dc9070b9e 0x45c60ec6a50d96 0x52c10783eb022f)) (q (w 0xad43308663064e 0x1c0c4cb870f056e 0xc0411f86ed1402 0x241260fc2990586) (w 0x307c3da4c218bb2 0x2fce5f987ca983f 0x2ebc611c63b1215 0x14e433f4baf8712))) (q (q (w 0x30961bc856e8cff 0x2242613c573141d 0x173c44b4c2988de 0x174c4494c2b912a) (w 0x14d444a4c2d912e 0x30c631d889a985f 0x1f521c4c389175e 0x30ce3df8baf8de2)) (q (w 0x43261ac9530d59 0x8fc5e382590162 0x30e6059825c986f 0x1b8c61dc58b03a5) (w 0x62421486c70d92 0x1e4c1658259186e 0xa6410786f1047e 0x139c3df8479059e)))) (q (q (q (w 0xadc15a86610cc6 0x2b243dc8703132e 0x10a611f82cf095a 0xada371c29d17ed) (w 0x1ee43788703186e 0x1bb261ec23f0f7e 0x262616581e31312 0x193425984b50d32)) (q (w 0x1a943638c3d1592 0x30f611f82cf0d3e 0x12cc61b86c10d31 0x2f1c1658ac9056e) (w 0x1f2437889bb0e0a 0x30f44ea8c378f96 0x97261ec23f059e 0x63c0868c3f8162))) (q (q (w 0x6042c581d3009e 0x1b2438182b7056a 0x8fc3df87b90de2 0x11e414c8c3c831f) (w 0x30f643687fd1072 0xad4620cbaf0e0d 0x310e11f82cf041e 0xb3c6218c370cc1)) (q (w 0x30de43687fd047e 0x30da622c63f1209 0x30de23c8c3d0532 0xb3c0a58c41056d) (w 0x2ebc3e54c3d847e 0xa6461e86631883 0xe241808429186e 0x26c363810c8853)))))) (q (q (q (q (q (w 0x8fc16582590d0a 0x30f6502851a986f 0x2362623c0df01ed 0x74a624c8a1152a) (w 0x2a5447945878b0e 0x2442625c4df09c6 0x2fc412e4c4d8bb2 0x2ef43314c4f8326)) (q (w 0x9ac23c8c4909be 0x262611f898898a3 0x1bc43828c37056d 0x310c33087cb0f92) (w 0x12bc4c4869b1262 0x8fc1678ac90c9a 0x3142629c4e509ce 0x3052620cc411426))) (q (q (w 0x314c46c8c519376 0x1fc423c823f09c6 0x30da62ac82d10c2 0x2b2415b8147095e) (w 0x1bec4dd870504e2 0x198c3e587c90de2 0x11e411f82cf18aa 0x2ff261bc8610fe2)) (q (w 0x1efc3dc86f10e06 0x228461b8bfd96b6 0xa6411f82cf1882 0x31562858ac89883) (w 0x2ff611f82cf17f9 0x126462a8bf30cc5 0x2fce11f82cf1592 0x22ba620cc411866)))) (q (q (q (w 0x31563198c4b9896 0x2da62bc0110f0d 0x1ad40c9825d0136 0x18cc406887d0d3a) (w 0x2d6c32684af03c6 0x26ec11f82cf1592 0x1bc438282b7056a 0x315433187cb0f92)) (q (w 0x3104145828f053a 0xe24180823f059e 0x1a143ac4c418852 0x1bc438344b7896e) (w 0x49c15b8c5984b2 0xf3c4c484b7023a 0x8fc1678ac90c9a 0x310c0a586a698b7))) (q (q (w 0x198c4ea81190136 0x265c12c82b70cc2 0x1efc3dc86f10e06 0x20e411f82cf18b6) (w 0xc0414c886d0ffa 0x10a423c83891882 0x51c050810c8853 0x15440a8006828f)) (q (w 0x198a003c3b90e6a 0x138456486a78282 0x314c3314815893e 0x1bb437a89970f86) (w 0x1fe441a88690faa 0xe241808bfd102a 0x11ec3314c418852 0x1e9c3828997056e))))) (q (q (q (q (w 0x11ec5644c438f52 0x265c3e182b70cc6 0x1f5437686f50e06 0xb3c62088f70602) (w 0x3106214823f0712 0x114a5a5c4ad1695 0x33c33e872706de 0xce408489310d52)) (q (w 0x1b24243848907ca 0x2f34479841d08ce 0x1d1c38b89970cbe 0x22bc56487bf0f72) (w 0x2df4406884910fa 0xc4417d823f11fe 0xe242148c55061e 0x3104145828f053a))) (q (q (w 0x33e620828b0c66 0xce64538add1211 0x310414e828f019e 0x229456e88fe819f) (w 0xa740678339102a 0x31042148389051e 0x24c42da869a819f 0xdbe31f88948673)) (q (w 0x20743f083390bba 0x224427284e710a2 0x4c008875a8673 0x3052214c853001e) (w 0x2a54442875b848a 0x310626f8a9496fb 0x192c16882d30671 0x11b444443398c9e)))) (q (q (q (w 0x69c4a1862a98a7 0x31562db864c9287 0x142c5b74c5d85a2 0x318644889c518bf) (w 0x138c4468a951705 0x27a45b78c6389be 0x22644488c610f7e 0x2e8a630c0cf0712)) (q (w 0x27a4448889918c6 0x31860678c610f96 0x22344dd85fb16f9 0x24f44c284df0672) (w 0x2b74442830d1096 0x91453643399122 0x318e2db87a2930b 0x31844488c5f0671))) (q (q (w 0x271219cc0cf0712 0x51c51f4c659376 0x18cc122828b04e2 0x21443f086990d82) (w 0x51e18684b1095e 0xb4432681e30569 0x9141868147147f 0x1c146328add110a)) (q (w 0x1f2c3e486fb1376 0x224423c8c610672 0x223a0a3c0cf0712 0x1f2219cc8910e2a) (w 0x223c24f833918ca 0xe2406781471122 0x51e36f81d2819f 0x307a19cc3cf0d35))))))) (q (q (q (q (q (q (w 0x2eea1c4c86d1072 0xadc15a80b10296 0x229a5ddc23f04b2 0x23e260fc30d152a) (w 0x2a5449b88a51782 0x24fc31d8b811196 0x18ac26f823f0f4e 0x2f0623984e1053a)) (q (w 0x69c315894116fd 0x22c4489830d18c3 0x235c14e8a95126e 0x137c2398bc111ea) (w 0x276448f4bc189c6 0x7125e0cbc118cf 0xc401a8c698326 0x31b60da856e98d7))) (q (q (w 0x12225e0cbc116dd 0x1bdc1384c6f8206 0x229c60f8459018e 0x137c6118b81152a) (w 0x2f04484829d16de 0x27a455146f7847e 0xa645de4bc18f96 0x1bde5e086f6983f)) (q (w 0x24aa5e0c4a118dd 0x1b740e94c2386c2 0x2e1c37b8c6698df 0x1bdc32386748def) (w 0xe6c1ac46f7819e 0x2a5447a4c67867a 0x2ea2638c4df09c6 0x305c49f87050e1a)))) (q (q (q (w 0x22c41478271182a 0x23d422c80c7152a 0x284c4ea84df09ce 0x2134212823f0cc6) (w 0xc0431d8c1f1102 0x23f25d4c42508f2 0x9c44524c1f8e2a 0x116437d8a95018e)) (q (w 0x137c2708b810e22 0xa6411a8663064a 0x8fc60f83010586 0x307e06786f70cd6) (w 0x1b7433c8bd303a5 0x624639c0b70d62 0xb2c0b5822d0136 0x9643c982b7056a))) (q (q (w 0xb0c14c8327064a 0x23f442288090602 0x1b2263ac705047e 0xb0c5df4c778a66) (w 0x31d463cc301177f 0x1f243e886f10d22 0x33c3358c1f0f96 0x23d260fc4250dee)) (q (w 0x8b46394c7588ce 0xc940c481030212 0x96416582b5056e 0x1bc438286910f26) (w 0x198c3e587c90fa2 0x138418082c30532 0x307c42688111202 0x2ea611f84251752))))) (q (q (q (q (w 0x24c25f4cbe911f9 0x173c41a886917fe 0x6240a584e10bae 0x198c33089d50232) (w 0x9643c982cb056e 0x1c343788705132e 0x8d419287110e1e 0x2fa418082c30532)) (q (w 0x2fa611f866b0c76 0x24f460a87051775 0x31c45e388b10406 0x139427188f5182e) (w 0xa645c384e109ce 0x220447383010586 0x33c5d48be9109a 0x10fa101c6f7047e))) (q (q (w 0x234a37bc0af0932 0x23c5bc4ba988ce 0x215454a88649777 0x84011825c978f) (w 0x8c42d985fe97d3 0xd943ba8a2e97ff 0x126462743658bbe 0x1f2437889bb1592)) (q (w 0x8fc18086630f96 0x2cbc15b4775859e 0x1ee4378870304b2 0xa645fe8bf30f7e) (w 0x1dd427084e70602 0x80c167823f084a 0x2cbe50f82588eeb 0x30e25f9ca1f1591)))) (q (q (q (w 0x106c60c810d0312 0x24c437286c7031e 0x1bc45f480710d3e 0xad410782b70f7e) (w 0x43611f87b90e06 0x20c413b8a951041 0x31220c7c033006a 0x198c5098c3709be)) (q (w 0x236c14c8bbd17fa 0x1eb45e346c7902a 0x137c0c7810d011a 0x284c4ea86610296) (w 0x265c34882b70cc6 0x1ee43e186fb0e06 0x1b1c2568ac90f7e 0x8fc3ba8301102a))) (q (q (w 0x1f22086c203059e 0x173c0a3418f8f76 0x6240a5820f1262 0x19fa101c9d50cc2) (w 0x198a363c193187e 0x1bc412c418f831e 0xadc0578c588eeb 0x8fc24c847b087e)) (q (w 0x161e0c085868f77 0x110a086c10d0711 0xb0c5fb4389815e 0xb3c3714443853a) (w 0x5a41168930902b 0x18ec4474bbd8d36 0x22445d18bc789c2 0x6445984be9821a)))))) (q (q (q (q (q (w 0x22625fbc7210d36 0xd625f4c10d17d2 0x10ec5fec33f07a2 0x14fc0d0855a982f) (w 0x4345f4889a8a7f 0x1a6c2d6860697d3 0x175c2ea89311776 0x307e428881d0fc2)) (q (w 0x6943fd87b71125 0x1a5402181c70346 0x18141ff8b790d36 0x20743f08889183e) (w 0x2bf43e58a2d10a2 0xc9416282c70f9a 0x1a4411a832b02d2 0xffe18086630fa2))) (q (q (w 0x175449885ad0d35 0x100453b86050bae 0xb1c162816907fe 0x20743f083250656) (w 0x1f3457e823510a2 0xc0433187d10d22 0x414064815087ff 0x1c7c352867902d2)) (q (w 0x10941ce8351111a 0x207442987e11122 0xada064c88910a2 0xb1c07f8105849a) (w 0xfec0d28b7917a2 0x19e412686c881ff 0xca4163869909aa 0x32444580ff02d2)))) (q (q (q (w 0x16bc1fd898d0662 0x2a6c30281bf034a 0x2c242998bfb142a 0x1edc44985d30a7e) (w 0x214440e87e11112 0x1f2c55a8b0d0f9e 0x1f3457e87c90e0a 0x8d433187d10d22)) (q (w 0x221414588910602 0x173c5f240c98526 0xffc06484010c0a 0x224433187cd15fa) (w 0x225c5e382350602 0x33c44d8be90cd6 0x71a064c10d1122 0x33a07fc2090426))) (q (q (w 0x54606486470cea 0x28542d58a7b12d9 0xffe2d9864c873b 0xb4c32742d185a2) (w 0x19dc06744d58962 0xc92067c0c90c8e 0x26342ad81bd037e 0xdba2d9c8930a66)) (q (w 0x127c44782c914c6 0x1f3e3e489bb138a 0xa2c53dc517064d 0x2de62b886349613) (w 0xdbe44985d906dd 0xc044488b0916f2 0x2c245bc85b2978f 0x223c21d8343178e))))) (q (q (q (q (w 0x1264256849f1116 0x2ad44dd8691138a 0x1f2c3e487d1161a 0xc0416488910cc6) (w 0x2df414988848b67 0x115c1bc836e9613 0xdbe18087cf0cc2 0x2de424b83ef1405)) (q (w 0x37405f80e90226 0x116421d8457014e 0x1264256888b087e 0x26ec54a8b088f9f) (w 0x22341b787cf138a 0x137c27084e3111e 0x54406783010b66 0xaac08688910192))) (q (q (w 0x33e1618bce8193 0xad20a8c2c31609 0xb2c3c982b70406 0x1c343788705132e) (w 0x33a101c7110e1e 0x28043d9870f0c56 0xc040a840cf8dea 0xd3c2d68bf486df)) (q (w 0x1f3e4a386988b67 0x42408184a31289 0x1cea4a3c48f090e 0x238a584c40300aa) (w 0x14ec38d4b7d88ca 0x2f3e2e78660978f 0x33a5f4c4cb087d 0x33e14c87b50602)))) (q (q (q (w 0x24c04b83950a61 0x1fcc2658444872b 0x2a6260fc029005a 0x64c6084395872a) (w 0x30de1a68a5e9533 0xc3c61cc5d70cc1 0x23c0468604987f 0x313e4a786ac9893)) (q (w 0x2a5a101c20302a1 0x31c652f8c599456 0x31ce27e84fb1765 0x243263dc7370805) (w 0x31f632f8a970ba6 0x23d257cc19315f1 0x14d43b24c7f88c6 0x13ce3ae84f29903))) (q (q (w 0x10fa3aecb0d15f1 0x118c46b4c83897a 0x162c0c08146990b 0x83c1178a9d1262) (w 0xadc33083250906 0x1c0c4cb870f056a 0x13b43da86ed1402 0x8fc31d88fd09d6)) (q (w 0xb0c1808879108a 0x1c3c1b741478532 0x19b42fd87b51402 0xa641014147828e) (w 0x220448e83010586 0x3245c38147109a 0x121a067c0cf047e 0x2ec20a3c7b90e2e)))))))) (q (q (q (q (q (q (q (w 0x2eba0c0c4a90956 0xc0433187cb0532 0xdbe2d586068407 0x316a2c5c08f011a) (w 0x20241678ac90f76 0x142461988e310f2 0x83c49845fb8532 0xadc33089d50296)) (q (w 0x1bb43818997056a 0x12d44c4869b0faa 0x8fc564864d0966 0x1b9460547bb859e) (w 0x83c35480710d02 0x27540c480b10296 0xb2c15a82b70cc2 0x1c0c4cb897504b2))) (q (q (w 0x1eec3df87b90de2 0x17ec14c82cf047e 0xc0443c8809108a 0x47425b42038406) (w 0xb2e3638930841f 0x32410182991045 0x255c12c40cf819e 0x17ee20b84888407)) (q (w 0x197a363c3430711 0xd0c21d47bb89d6 0x255e1f98a029047 0x17942b4498988b6) (w 0x2ebe2758a2e9593 0x302e00880130075 0x9ca619c4df0a4d 0x24c262dc2710422)))) (q (q (q (w 0x17fa643c3e7029e 0x8441038a150ede 0x10ea644c5d30b56 0x192c1a188610932) (w 0x2c344dd854b0cf6 0x16ac62487910f1e 0x1a6c643467b8a66 0x7a41a581291912)) (q (w 0x27d4325864d0cc2 0x26ec4cb896d0a96 0x1e443c7878d161a 0xdc2e985330b56) (w 0xd2c1c685fc8697 0x174c33d85d30b56 0x2bf41c3854a8697 0x197c3e587cd161a))) (q (q (w 0x174c29985ab0696 0x2ad457e839c8697 0x174c3e587cd161a 0xdb42718402870f) (w 0xe361f38331078e 0x192c1e4850d0805 0xe342a5894f0f82 0x1a9435787370e52)) (q (w 0x14cc2d58c490bfa 0xdc3308c89029e 0xe1c32f83e70696 0xa8c140438d8ba6) (w 0x1c842178350873b 0x11241b6467b8796 0x192c198867b0e4a 0x1e3c58689bb0a96))))) (q (q (q (q (w 0xd2c1f3838d0f22 0xe1c32f85330b56 0xe3c201434b8ba6 0x154502850d0e76) (w 0x31242fe812903d2 0x26ec3c8896d0c9a 0x2ad401283cb13ee 0x156457988170ee2)) (q (w 0x174c1c3865f0696 0x1c6a1a5c5ab0a66 0x31521c3c5390482 0x90436442df85be) (w 0x3c3ca438d8a72 0x152a33dc86f0022 0x2b8c54d4721989e 0x95a332c6650e4b))) (q (q (w 0x1e562a6873b8c46 0x2c2240bcb0d0de2 0x192c16e82db0792 0x2fdc39c49f58c9a) (w 0x313c57c4b098806 0x27dc3c74bf78a6a 0x152c644ca9b18ab 0x205a645c5350b9e)) (q (w 0x323616c82990326 0x82e105817b03a1 0x264e2fe89930c55 0x2c4611e82d91621) (w 0x152a647c71b0df1 0x324e3df8c91961a 0x9c264ac40d0759 0x19264bc2fd191e)))) (q (q (q (w 0x24ca177c2ed05de 0xeba64cc36906d6 0x3041314c9b8aee 0x2a3264fc2a7193b) (w 0x138c5914a8d832a 0x328e0ac81729943 0x6a652ca9d0f71 0xd244a24ca78b56)) (q (w 0x32ae0598ca9869e 0x242b88bf70035 0x5ca5fbc00d0016 0x32b607d80f702aa) (w 0x1eb2657c4e91491 0x1efc32647ad846a 0xa40138c469963 0x24e464687be988f))) (q (q (w 0x6c65ac5ab1967 0x3400580090ce2 0x32e611a81c0996f 0x32ee29b85390cf1) (w 0x3ec07b80dd02e5 0x15ac2f481b6997b 0x2c643cf4cbf8ace 0x2a3e547862a9633)) (q (w 0x10d412d4cc18326 0x331631587869987 0x3ca663c30704dd 0x59c0638029004e) (w 0x332e41587869993 0x12642568adf0f3d 0x3336006800b0012 0x333e1898b570cc1)))))) (q (q (q (q (q (w 0x48619581210649 0x2882664ccc9064d 0xc445a94a218baa 0xbfe17f8c0296a7) (w 0x1e9a601c8430fc5 0xccc1db4cd1953a 0x3356259864a99a7 0x2c004800d1631)) (q (w 0x333666687fe99af 0x192a66cc09b0215 0x16d45fa8cdb8796 0x337e0a6866299bb) (w 0x1a9218ac31504e2 0x6dc2b74ce18bb6 0x338e2e78966836f 0xb0c3cd863d0e9d))) (q (q (w 0x2c00482d919cb 0x27542794ce7801a 0x5540724ce98cc6 0x8f41468ae881cb) (w 0x2b7c24c82d90fce 0x242128c1f0f36 0x2a92675c00d0016 0x1f9c11e828d018e)) (q (w 0x2e1616b8b8499db 0xa3418280cd04e1 0x11943c340cd847a 0x1fcc006800b0012) (w 0xb64192430599d6 0x1c44673832499df 0x8b40d1826f0df6 0x1f9c11e828d0606)))) (q (q (q (w 0x2fdc31c8782845b 0x3400580090c5e 0x9bc5c586f88607 0x19b41818753034e) (w 0x1fcc20a823d051a 0x2c004830519d6 0xc0e3f38307001a 0x129427486a714a5)) (q (w 0x9bc0de8cee860b 0x1bc437d869104ae 0xa343e587d11717 0x2fde16c8307047a) (w 0x15044dd893b0bc5 0x59c19387110e1e 0x33b406580f30cfa 0xa4013801d04e2))) (q (q (w 0x198416c823d051a 0x2cac03887891262 0x1f5c1838bf713aa 0x1f9c0d3819f0fba) (w 0x2804165871a8a83 0x1f5c16c801d0df2 0x150413742cb8fba 0x2fdc4ea8b2b0596)) (q (w 0xa3418383030f36 0x1fcc20a87e7047a 0x34005800919d6 0x14d464b422d845a) (w 0x201c3a680c7082e 0x18e431d84590fd6 0x1e8411e828d0c7a 0x24006800b045a))))) (q (q (q (q (w 0x251a165c7e7183e 0xad42a181df0b1e 0x1c645e9871b0f26 0xb0c60a8a010e0a) (w 0x18f431c87eb100e 0xa343ee87d7003a 0x137c3f38307047a 0x13d43a68c1f082e)) (q (w 0x2c11687a10596 0x1b9a0efc009001a 0xf3c0918209028a 0x198c33089d503d6) (w 0x294c12b8cef064e 0x280438887cb1272 0x7437c86fb1376 0x7ae16c87dd0fae))) (q (q (w 0x275418a80990d79 0x1bc44cb82590cc2 0x59c19387110e1a 0x7ac13880c701e6) (w 0x1f5c0148027060e 0x1f9c11e828d0fba 0x77c3cd82d9045a 0x77e004800b001a)) (q (w 0x7ae3f3828d1991 0x7aa116c3e70ab1 0x193c57887c30d22 0xc1c0ef82d9199a) (w 0x18ec3a641eb8fce 0x1bec3e5866309c2 0x9c07980c704e2 0x5cc11e828d0052)))) (q (q (q (w 0xc1c0ef87ff00ba 0x340f5879b0fce 0x11620f5c0090016 0xa401380f31946) (w 0x77c0f580dd00ba 0x77c23087fe80bb 0x2c58c805d0fee 0xc9202ec009001a)) (q (w 0xb5412b81df83ca 0x8d4200860483cb 0xb2e3e580d283d7 0x202c181c6711415) (w 0xc940d382351006 0xa401582670582 0x150602e87e30fce 0xac13382c11991))) (q (q (w 0x9c402e87e30052 0x19ac50545438fce 0x1e26252864e8b1f 0xac3c9c2a704c9) (w 0x331402e87e30052 0x242a1871113d2 0x203a2a1c00d0016 0x1c043d9862b0f26)) (q (w 0x1f8c014802b0a86 0xa2c421454380ba 0x150c3f5c05d0fc6 0x150c18387e68a87) (w 0xac17382668a87 0x190c3a742e78052 0x2400587e7048a 0x1fcc252874d001a))))))) (q (q (q (q (q (q (w 0xb9c3cd849915be 0x342a182450e9e 0x1f8c3f380090016 0xd8c3f7474d80ba) (w 0x1d4c33e840d0aba 0x282c2a089310a5e 0x137c0a281670ce2 0xc9c192880f0412)) (q (w 0x18ac4ea86610cc6 0x2ad44f489970d22 0x193c3df87b90f86 0x1f743eb801d0e9a) (w 0x91c12486230fd6 0x9143a782e70f36 0x24005800d0a86 0x99c16087e7060e))) (q (q (w 0x1743f180290056 0x1f0c3488b048a83 0x29043f383070fd6 0x99c16085410036) (w 0xb9c3cd80290056 0x1f9c2a182450e9e 0x2c006805d0fc6 0x2d421b45418012)) (q (w 0x18ac153880e816b 0xb0432787bf13d2 0x15041328267199a 0x1e6c3f580290056) (w 0x150c122874f05ce 0x3402e87e30fce 0x2512015c0090016 0x106c38d405d8132)))) (q (q (q (w 0x81419242e78492 0x5f40ba8256840b 0x81610882048a83 0x1c3a2a1c4990c95) (w 0x1f9e326874d9376 0xb642e347eb864a 0x88c0dc47ef846a 0x1fde06f89f88fe7)) (q (w 0x201e0a181450cc5 0x198a405cc470055 0xc2c373480f89d2 0x148e06385229087) (w 0x7412182410cf1 0x14dc2a747d78fae 0x8ac30c4345868a 0x27e62ec8660928f))) (q (q (w 0x28ba520c34b0035 0x13b43314adf89de 0xd243eb869895e3 0x763ee801d079a) (w 0x1f5e16e84ab0c9d 0x96c0f682d70039 0x2804560898d04be 0x97a00ec19313ee)) (q (w 0x2a5a3eec2d5032a 0xb6c3264b0589d2 0x13a45d14b198b6e 0x25d65f9897497a7) (w 0x1e6a5f9c2a50055 0x24319866d196e 0x2fce5f9800d0016 0x11843d082a51015))))) (q (q (q (q (w 0xac006800b0012 0x202c5f987fe9017 0x10cc4c6480b99ae 0x18ac3d489f7003a) (w 0x202c3c38cd70326 0x76006800b0012 0xde422e85210751 0x37c079801d1006)) (q (w 0x11943b087ff0f42 0x202c3c3847108de 0x34005800919ae 0xac0168029004e) (w 0xa8460180098532 0x2601580090fc6 0x96a005c0e30505 0x2512006c18d0482))) (q (q (w 0x156a00ec1910316 0x99a013c1a5181a 0x172c2b740298332 0xb609781128057) (w 0x1d82097c4e90cbd 0xa3c588452188d6 0x19600480648f0f 0x16f22e0c0090b81)) (q (w 0x2426745bd8012 0x134600484d0899f 0xfa3f1c0091025 0x245b8403f8012) (w 0xf6004803c8fff 0xea03ec00900f9 0x2403c403b8012 0x200e004883e80f3)))) (q (q (q (w 0x2eca03dc00900f5 0x24609480b8012 0x20fe0048c0a9027 0xbba588c00918e5) (w 0xa3413740098012 0x256452f42ef847a 0x151439d4b718c56 0xb9c12386809767)) (q (w 0x94011855297e7 0x201c10489309807 0x1442605c66113aa 0x193a288c7c30d22) (w 0x1e72285c5110a16 0x215c008800f0026 0x29be2da8a6e8a23 0x153a609c40d0a4d))) (q (q (w 0x307e58686f10e76 0x13ec28885e9184d 0x311e4c1893702c6 0x190c0a9812b0225) (w 0x1084211412b892e 0x16c416986988847 0x30e2639c64b0c9e 0xb940324c39840e)) (q (w 0x1fcc1414c9785c6 0x2f2c45f4cb7850a 0x16742c84cc5913a 0x64c51387b49993) (w 0x3336164889c944f 0x3ec060829b0851 0x1cc03b862b0516 0x335e049809100ea)))))) (q (q (q (q (w 0x141c331830113c1 0x1cc03b852909be 0x265c22380970126 0x2a1c26b4ce78f4e) (w 0x335c40d4a8799ce 0x188c12d481b950e 0x30421f4a878a9e 0x11a440d886e99af)) (q (w 0x339e4cb89cc9037 0x24c04882a101f1 0x10745c7880e99d7 0x33c61228c3499db) (w 0x33ce336834b1105 0x192a67ac4e31559 0x293c5b54cf7894a 0x16ac5284cf98b42))) (q (q (w 0x33f62528af499f7 0x153a67fc5a10a99 0x79c192495992b2 0x1f7c57688669a03) (w 0x18ac40d87df852a 0x340e3e589e915db 0x341643d8ab1152e 0x13d4683c81b10cd)) (q (w 0x342e25f84d69a13 0x25c0498d090a51 0x343611a832c9a13 0x34124e7c301139d) (w 0x24c685809716be 0xe54337866d10fe 0x34162e78afa96bf 0x17f61ee83eb0bf9)))) (q (q (q (w 0x1932685c2db0649 0x33cc4394d0f8592 0xc242f0866099e7 0xffe16d83fe9a23) (w 0x2c0a689c29504e9 0x13d443584a5138a 0x220c03a807300ee 0x1a2c04b852916be)) (q (w 0x1edc54f4b038126 0xa9431a4a9f854e 0x3e405380c49a2b 0x24c048805701f6) (w 0x215c5fb8a489a2f 0x1dc2148d17054a 0x21da68bc07500e6 0x13d4581886b19fa))) (q (q (w 0x220c03a807300ee 0x1a2c04b852916be 0xe54338887b0126 0x2a7c6794b039376) (w 0x198c3e48b0310ce 0x345c1ca867110f6 0x1a2c04b852909be 0x24c5af8883084a)) (w 0x153f 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8053252101),(3,17613853160288775911932482322849480708),(4,1139522868595826832),(5,968378385838825631),(6,1387139475112747028),(7,927837191354343568),(8,927837191689978000),(9,927848737300267152),(13,1080970574069645424),(14,188186834612586615306801168388),(19,108209781791925588638162980),(20,846776247292018836),(21,127006881923183),(22,851282594758877330),(23,106663500726279),(28,106663500726409),(29,106663500767378),(30,106663836401810),(31,109414427410578),(33,17717329929),(34,1638537),(38,140754200363189),(42,15089778950057228369924),(46,12629004707939542162535598595466379268),(50,112161730035856),(56,14942214005766452543494),(60,106663500832914),(61,106664373272722),(62,113812473921682),(66,106663500726277),(90,6896702635951683641015367725449234),(91,1243039678521843730),(98,954862087519248530),(100,15033860155),(102,1396163716932083743),(103,131953475412021),(104,1252047977422446610),(105,210013231177783),(114,963870386621178002),(127,1333126516355489800),(130,11584834534455803854867),(134,123157382389813),(139,237708063293524588113007083526),(144,1441185969377509405),(149,8191345281055142977682),(151,210014103625815),(160,3137917),(163,14056842373115293614154),(168,11806425148020826243125),(182,1297089471455674396),(185,123156108132508),(192,20771073923561113647448597567545327620),(199,563012082137022524),(204,11544076450),(205,12081004709),(214,732949363068074820290539274248),(216,1071983718196175011),(219,8781690619463535542434),(220,126455515504802),(221,126456052375714),(235,842268799374024866),(238,1342104578082299938),(239,11806195463340117303333),(242,96725429042773705840017453),(245,1657386792662081609),(247,233653402034221),(257,13909115278344526905364),(258,1441184869865873447),(261,1342104577746755623),(263,1947341606001797778061369744162820),(278,13208364209366475989071),(284,11879694508),(285,16107577516),(295,118779101842672837326028818),(340,1117009817992872085),(357,230903952105527),(360,1711436585461309485),(367,208915598319661),(371,1878054926387961875),(375,1396149973036736550),(377,138551150198964),(378,14228742341),(383,11806353088777319522335),(385,136905372786913),(386,4612095893827939188789),(394,14094708618988599263263),(397,12819316918),(398,1040435979809480854),(412,118780983586204341577580548),(413,128451984265228652957433923),(418,195717969240100),(421,8389533799),(424,11953868503918762827842),(428,112163609419970),(429,116561655931074),(430,116561924366530),(431,116561924391109),(434,463924643997802569),(438,12027664488512367419458),(439,1657393389933035568),(440,12027736550504854519879),(447,963883583378350274),(448,1035941177416278210),(449,75264524637599770464559249),(451,229253677752355),(452,120960574849045),(454,231452701007907),(458,17181712529),(459,16712007737),(462,1121500773102297254),(479,128656686538949),(506,1076469725167599760),(511,208915598811181),(513,12396644407632502292552),(514,12396716465226540220488),(519,1008921229322191048),(520,1080978823360118984),(521,1080987069898670284),(529,14647124667723489001476),(532,927840490963058740),(534,881506398395621404264207106084),(545,8120655925),(570,9482639882012717138056),(571,210564866211932),(603,1947341606001797778061369811271684),(615,1139534415615328400),(616,1139532216055201936),(618,1711436584387567645),(619,14832844945),(621,25637150830),(633,1947346557762028715567063146561542),(645,4612122919822206402616),(648,927841590474686518),(656,7379571416881771257943),(657,101167350997015),(671,196819964190755),(672,11363464596172608692259),(673,208922041360492),(707,10994750414719189090347),(709,202318529044497),(711,139104932995303),(729,1603343595455750197),(733,9445872508945898004583),(734,1085497818096042128),(735,3416427),(736,1139543212781961360),(738,138554573168874),(739,4612194985665668546608),(765,12765570287955625025562),(766,1657386792527847503),(782,9335174030111373320337),(787,237501088940082),(818,508967238280921147),(828,14351864145614343290884),(829,8265069193209423577184),(830,14499438098204019703812),(831,1769969080590188548),(832,14647012050793696116740),(833,14794586003383372529668),(834,14794631044877875544068),(835,11031558322930829582402),(836,14832246870),(837,16711917713),(838,19932323896),(839,1612349146651181111),(840,3547457),(841,136354475417687),(843,119996808533153929440296995),(844,14315015698961427202052),(845,14499483139698522718212),(846,14610163604140780027908),(847,14794640053176776130566),(848,14942204997467551956996),(849,129660910084843282132140099),(850,14351918195407746891782),(851,25569247294),(852,14610172612439680614406),(853,126034132625999394608021571),(854,233103042428978),(855,15089787958356128956422),(857,3219733),(858,3252501),(860,1607847196291219518),(862,3456766605433942619774236396823993001365864454),(864,3186971),(865,3219739),(867,120960573808661),(868,231453774987314),(875,27918278712),(876,1071984270166843593),(877,3547433),(878,3186987),(879,3219755),(881,66524480495669),(883,1582216129875072045039775274549252),(884,235302065684530),(885,3514715),(887,20737630264),(888,3449141),(890,3547445),(891,14294949909),(893,3449143),(895,123155033808981),(896,3547447),(897,3383611),(898,3416379),(900,3547451),(901,106663500726289),(906,210013231210555),(907,3383643),(908,3416411),(909,229254751731762),(910,3219787),(912,486442641329258546),(914,210564060921964),(915,3252551),(917,1085495069049020623),(918,3187019),(919,3219821),(921,3318091),(925,11363640238757300838436),(927,3416405),(928,3449173),(929,3514709),(930,3383639),(931,3449175),(932,1333127615867043848),(933,130857454854183),(934,3121473),(935,873800593164091450),(937,1035934577795940454),(941,15348659377335051943991),(942,231454781825077),(943,3514721),(944,900826588974825544),(946,29621818855846707309486130),(947,231460418977890),(948,25636487223),(951,3023207),(953,1896075923175522342),(954,15532428756830967447572),(956,3383659),(957,981901273375367252),(959,3481963),(961,1053948976305422442),(962,2515296122368746694291070814126084),(963,563009333961875509),(964,1711436583985127484),(969,136901345706132),(970,107605761626473150496022564),(972,959367887847686280),(973,1135013769598091388),(974,873798394140835894),(975,954869784503271508),(976,963876983758012502),(977,195720318345261),(978,508963386768711735),(981,563016481458847800),(982,1441214007192543287),(986,20670013493),(987,136904701452472),(989,210014103625807),(990,101167217787028),(994,117107720134713),(995,117110337872019),(999,115708633757849303062952971453800430747652),(1002,1387177408666730549),(1003,208915598630941),(1004,2941285),(1006,1387139475112828948),(1007,79722713890873),(1009,1071983717927633042),(1011,176480005750844),(1013,4612172441276031369264),(1015,563012083211141173),(1017,126456656355490),(1019,123709756727479),(1021,1121498024120860724),(1023,118210520432786),(1025,8265145765399547363474),(1027,25635856415),(1029,7600842276523591581840),(1031,210012828524606),(1033,571993285255278369058466283664),(1034,68727597391925),(1035,15532644931812305838116),(1036,923340188796805266),(1037,9731776599),(1039,4612172440176452632629),(1041,14765695045),(1043,1117015867252965428),(1045,8265105222005637136505),(1047,968378385838825619),(1049,14295793821),(1051,93094003535885933092470838),(1053,8634112177563251892320),(1055,7600842271575050961040),(1057,1582216135013080628428638888443908),(1059,1008928926440472751),(1061,210013029621815),(1063,131957099831405),(1077,981897980142665818),(1168,136354475983060),(1169,123159664599125),(1170,100067638714425),(1171,123159665246329),(1172,14295793845),(1173,14430027959),(1174,3121509),(1175,1387175209643450404),(1176,14462598659850004201478),(1177,1582191371073917402547305542893572),(1178,1008922878186094661),(1179,127008492937417),(1180,208915598770229),(1181,208915598811189),(1182,210014103363639),(1183,3383607),(1184,3088695),(1185,4464575970687949660210),(1186,1541626551262151142884897198227460),(1187,8892402629997261094961),(1188,1603343596932317252),(1189,1117015867790098630),(1190,11437445230550160171058),(1191,3481957),(1192,3984978655114875707442),(1193,3481959),(1194,2941239),(1195,1035950523265114309),(1196,207264519061540),(1197,3137833),(1198,195720318378052),(1199,1630363545428901930),(1200,121510263562434),(1201,1630371791967707210),(1202,103366240927781),(1203,1630365194897940522),(1204,102266795630643),(1205,128651249950725),(1206,195720318345252),(1207,1603335349118509092),(1208,3383655),(1209,31133455732197362363564052),(1210,4612100382032457539620),(1211,1121523315238314150),(1212,136905372795105),(1213,1121496924677259414),(1214,116554340130821),(1215,481941791286378546),(1216,3137879),(1217,127008023060630),(1218,1396148323836420118),(1219,1013428127551529110),(1220,8486506694834220736662),(1221,3088681),(1222,195719982514212),(1223,207264854605860),(1224,13208364209366475857993),(1225,4464621033075992297528),(1226,3088743),(1227,3383679),(1228,3137913),(1229,544997684231520312),(1230,2924853),(1231,169881123717156),(1232,4464364296557258113044),(1233,127558852329583),(1234,986406529182982294),(1235,9445818456959444656288),(1236,210013231210558),(1237,33249260510082084213694514),(1238,20871340085),(1239,116556353429509),(1240,1400650272988233736),(1241,25637412926),(1242,123709487833238),(1243,9445818463007429755055),(1244,1724909446158909448),(1245,3416445),(1246,3121529),(1247,1040453574143271062),(1248,169881123831858),(1249,3481897),(1250,208915598639163),(1251,1121500773102297238),(1252,1724940787072729136),(1253,27716730942),(1254,210014304976975),(1255,25300811835),(1256,51681207738421),(1257,28455149624),(1258,25636233278),(1259,28253823032),(1260,1139547060199948383),(1261,23958765630),(1262,3088705),(1263,195728975347780),(1264,14698029114),(1265,25703686200),(1266,66527835963448),(1267,66526762221624),(1268,3449209),(1269,2629943),(1270,120960574922953),(1271,1040453574143320214),(1272,140754200436937),(1273,24092983358),(1274,7707625167041995375460275823181828),(1275,3416421),(1276,210013902397502),(1277,77380144830941916288123055),(1278,66527836225592),(1279,122603667570744),(1280,3416373),(1281,1035941177416278213),(1282,25636249679),(1283,2629941),(1284,140754199961781),(1285,140754200436967),(1286,927846537807249552),(1287,1071984270166909129),(1288,1085495069048692899),(1289,210013231177790),(1290,196820165517350),(1291,17181909173),(1292,196819494158374),(1293,196819964190790),(1294,196820165517382),(1295,3121461),(1296,1720437186572705854),(1297,210563053944868),(1298,37782326334113491792052260),(1299,59380205051957),(1300,122608365813927),(1301,3137893),(1302,3449129),(1303,210013633888335),(1304,544992184458739750),(1305,16712007861),(1306,208915598811228),(1307,13208377722364716834889),(1308,23892639749),(1309,470968576149796767899684002923542193684484),(1310,23958765662),(1311,114859537981652103437107245),(1312,8855310942778535420007),(1313,208915598811195),(1314,13208364209366475923529),(1315,13208364211565834723401),(1316,25636356151),(1317,1603418372716699653),(1318,2271904730338006148787891343589382),(1319,196271215050844),(1320,563009333626634308),(1321,208915598639157),(1322,208915598762076),(1323,1612380483202375778),(1324,11806353087127984930847),(1325,208915598762037),(1326,11437260579666835972118),(1327,195720653922372),(1328,4058562950183015301158),(1329,208915598762044),(1330,101167217803285),(1331,195720251088973),(1332,1612345298024710199),(1333,1711436585126076501),(1334,11437247068867953836054),(1335,1603350193397932105),(1336,1603340297793282121),(1337,117111142907997),(1338,196819762864166),(1339,13577312604388260913200),(1340,1121499673590669476),(1341,11806353107469419905080),(1342,196271215042620),(1343,210014103674967),(1344,231454446207012),(1345,1720437187243941975),(1346,1612347497383739462),(1347,107605761446326966176481300),(1348,8120942654),(1349,210023700635745),(1350,1603340848152879149),(1351,544994935116857380),(1352,1044962120432017571),(1353,1071983718196240547),(1354,14899929271),(1355,210014305083486),(1356,162731479441425),(1357,202317723713644),(1358,227055728476210),(1359,1121520012004859966),(1360,1396146674501730326),(1361,25233924149),(1362,1396146674501828630),(1363,1387141674337476628),(1364,208919893876828),(1365,11584834533905645584410),(1366,24092983390),(1367,118207231762489),(1368,16979730538),(1369,27716730935),(1370,3449191),(1371,3137895),(1372,3137847),(1373,423369154989801510),(1374,1720437186975506519),(1375,14899929159),(1376,195720318345269),(1377,14294753301),(1378,11363464596172743024676),(1379,1387141674337476658),(1380,1085496718383702182),(1381,1121514516997472392),(1382,136903627563153),(1383,1657393389933281360),(1384,136903493329041),(1385,210564866080828),(1386,25569468472),(1387,563016480049299512),(1388,563016481123303480),(1389,25569378398),(1390,17181909175),(1391,210013633830991),(1392,563012083210747952),(1393,3137905),(1394,4169459615997507592265),(1395,15533158427385601515618),(1396,4612100382582213353522),(1397,995364245246279736),(1398,25234120825),(1399,563016480049266741),(1400,210012828319775),(1401,495455339551440964),(1402,1711436585461702748),(1403,195724143509572),(1404,195720653922357),(1405,25636487227),(1406,3481969),(1407,1724940787072499760),(1408,131951127027815),(1410,1720437187243892823),(1411,8892375605644878651501),(1412,484580037020678788696915828548166349881348),(1413,136903493034036),(1414,3449189),(1415,202317723697232),(1416,68010305569549354142023824),(1417,15705358435),(1418,851282596235452572),(1419,1008908576817225786),(1420,25502392365),(1421,1396148323836420134),(1422,170428262178854),(1423,1053944575775555645),(1424,122608365813934),(1425,210019204644958),(1426,1049456924167422089),(1427,112712626946228),(1428,210012559884319),(1429,210012559826975),(1430,1414163272303042586),(1431,14056689230934203318292),(1432,881511234947454604767563907076),(1433,196819964190758),(1434,981901272838471763),(1435,210013902397534),(1436,1720433888440623195),(1437,127558852591727),(1438,210564866211900),(1439,1711436585126076507),(1440,116560313409685),(1441,1053958868621434964),(1442,122060219670551),(1443,563012083009699932),(1444,123159531028567),(1445,981901275388715101),(1446,1008922878186299476),(1447,207266331369532),(1448,963886881912594516),(1449,210013230948383),(1450,210013230915615),(1451,11437481256048577101871),(1452,1711436584051974173),(1453,1711436584387518493),(1454,15532428756830967447588),(1455,16980385937),(1456,24764071998),(1457,105011481526328),(1458,1071983719337287846),(1459,208915598762043),(1460,1603350194002083908),(1461,13135135749246232125508),(1462,14094393464879741386811),(1463,25636356155),(1464,544997684500004920),(1465,1085498367583789254),(1466,131403384914083),(1467,1053942376752324662),(1468,136905372786872),(1469,11806479189566885912624),(1470,1080980466922553431),(1471,11437260581316170539046),(1472,123159933796447),(1473,206720401309817),(1474,11363577186163293044765),(1475,6308716597),(1476,126458199302230),(1477,8783325741675471113229694222639154),(1478,981902373021237333),(1479,210563054059570),(1480,195720251236397),(1481,963872581348925498),(1482,1008923978503766074),(1483,1135024762163830869),(1484,1878054926186668085),(1485,14429184023),(1486,140754200355017),(1487,139100435595318),(1488,123875410563966681466545386598760192196612),(1489,8120942651),(1490,441404446032224306),(1491,441404446032224311),(1492,1080973869248684119),(1493,1747442836787339282),(1494,139103656820838),(1495,210013633863759),(1496,1582216135013560243774555336785924),(1497,11363685296194319745077),(1498,1135024762164027489),(1499,139104327958634),(1500,139101643554888),(1501,2292152470062705267505270049783812),(1502,16118471665022886725381922151936868356),(1503,1441214007326761013),(1504,104575662488404121520398365),(1505,3137857),(1506,12212086874558538317828),(1507,1878059875398467634),(1508,15121652085187000624538223610226065412),(1509,196819762864183),(1510,118210252177591),(1511,210014305083454),(1512,2089281327770965577786467373072388),(1513,66526561099835),(1514,126038375449184045097173028),(1515,64379764447928394629660708),(1516,139103254167648),(1517,4665206772184756009858194104090628),(1518,210013029621791),(1519,127008023060663),(1520,3080313),(1521,139102851514458),(1522,139100301377588),(1523,1085496718383702214),(1524,139103322153108),(1525,1387175209643450413),(1526,981901275120279642),(1527,1085496718316462281),(1528,14765694997),(1529,8458747758735757983043034493796356),(1530,195720318058549),(1531,210564865777717),(1532,1630363545428926506),(1533,1657386792662081613),(1534,13624737989),(1535,1657393389933281325),(1536,1896069325031907378),(1537,23891640325),(1538,128657222557782),(1539,1603340846676647972),(1540,136901479768150),(1541,118488823913956090365214726),(1542,1333126516355489828),(1543,136355146301539),(1544,162731479302161),(1545,9445818456959444811977),(1546,15348659377334850609202),(1547,120960574906568),(1548,14499523693536048365572),(1549,1080992568462663776),(1550,237708063293524588113074192390),(1551,15532464787827211018276),(1552,1053965465556934752),(1553,14429904967),(1554,1071983719337238694),(1555,1085498367583903945),(1556,1008905280698359860),(1557,1080992565509873716),(1558,1080990366486618164),(1559,128654940856372),(1560,120408603852852),(1561,1153045214430625887),(1562,197368914526258),(1563,1603343596932210761),(1564,210014304608303),(1565,90069069184355891866329122),(1566,115465402717925824784883744),(1567,210014304690223),(1568,14429904991),(1569,113944690002938164670849074),(1570,123160000020576),(1571,72846304040971588737613878),(1572,202317723713553),(1573,1116958684795887670),(1574,1117019159479050347),(1575,196269402898482),(1576,14057387292175181996082),(1577,900818888030855220),(1578,3023205),(1579,614080526323379183558149144696),(1580,196270409736286),(1581,11437233557518980341782),(1582,208915598368813),(1583,210013231226939),(1584,4464575970688150994999),(1585,195721459195949),(1586,229256563753019),(1587,128106796474565),(1588,1333096279584325640),(1589,162731479441415),(1590,1071983718196240559),(1591,14352044296198253010978),(1592,62129588387908),(1593,7870515798429806254981881165643780),(1594,1135024762163830857),(1595,231454110531634),(1596,175929444229173),(1597,14315105791298295660616),(1598,1720503715951943774),(1599,1135024762163732553),(1600,32341901949979622952575026),(1601,123709756711060),(1602,1135017065582354517),(1603,118478235523397875182731270),(1604,196270409760876),(1605,62129655603268),(1606,231455587139637),(1607,170980635459634),(1608,231454446207044),(1609,209464213651524),(1610,8892375602350102462600),(1611,918838240383246480),(1612,17115575191167699038926681480905146372),(1613,9187564030580252770440),(1614,117110606332085),(1615,136903493386421),(1616,1720477324451520599),(1617,123160268906652),(1618,209463542431794),(1619,8855310942778535420013),(1620,1724175665335251888982071854546948),(1621,14124447072712326717601454937149063172),(1622,1008907482070941832),(1623,210012828524599),(1624,230905831325756),(1625,8389492789),(1626,8389533749),(1627,1035929081647218838),(1628,1333127615867043876),(1629,1751954682080706564),(1630,8265109720107303731336),(1631,8892375605648435888290),(1632,544994935116857397),(1633,762599174861357561160967536676),(1634,13208922701355639693370),(1635,1396146674501828646),(1636,13355951676603929215050),(1637,9150593984537233211538),(1638,837769594638147638),(1639,14094708618988599263279),(1640,207264519176242),(1641,12175256455500821782597),(1642,1711436585125978189),(1643,14765695157),(1644,10404224882845128286229),(1645,1711436585125912645),(1646,1711563579859771445),(1647,210010881908759),(1648,117572131616617501670113286),(1649,199019188805674),(1650,7158066364011610873909),(1651,227056735207503),(1652,7748118180286484955518932774682630),(1653,100617461874833),(1654,441402797100351538),(1655,11806479191216153337904),(1656,1616846147799179319),(1658,197369719955543),(1659,1711436585126027349),(1660,8634112123137023508548),(1661,563012082405703748),(1663,1603350194002083876),(1664,11806407133622383869997),(1665,25703882873),(1666,210014305083451),(1667,14362484857),(1668,1013430877135446137),(1669,11806479191216153296941),(1670,1441214007192518688),(1671,208915598770235),(1672,25636429871),(1673,11437526295343385591830),(1674,16712007863)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2472325,get4 s2472325 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2472325 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x216c56686430a0d 0x2a7c183830110ae 0x1cc03b868b0a52 0x10da345c0970126) (w 0x1f2c1d487410686 0x215c2388a4910be 0x3e405780df08aa 0x25c049809101f6)) (q (w 0x2a7e26f881b10ce 0x2c0e3458d0310fd 0x31415f801503ad 0x216c07982f91682) (w 0xbec18080df0542 0x2c0c524866310ae 0x137c2528417153e 0x1a24684852910d6))) (q (q (w 0x15c03b881b10ce 0x24403a807300b2 0x220c21280970126 0x15e345887f16be) (w 0xb740ebc4b50c9d 0x218c25e84d685f3 0x12a434d44d780ae 0x2b5449c46898956)) (q (w 0x2d7c4418aaf0d17 0x1cc03b80c10852 0x10fc02b886300ea 0x341c26b805710c6) (w 0x21ec338887f0b42 0x220c32088770b9e 0x96254fc39516be 0x27fc2944b03847a)))) (q (q (q (w 0x24c40d8867155e 0x206e54f84d7012e 0x21ec3e489bb1275 0x2b4421483950ce2) (w 0x1d4039805710c6 0x197c5af888300ee 0x135c04b852909be 0x206c43f8a9f0126)) (q (w 0x15c3e288629037 0x1a445df8b0a8f8b 0x19c443d86630fa2 0x15c431852909be) (w 0xc0404984d7012e 0x15e40d885b072a 0x15c43f87c513ad 0x15c3e58b6e80af))) (q (q (w 0x25c049852909be 0x15e40d885b09ae 0x215a1cac123064d 0xa544f244d78ed2) (w 0x15c37f47c5860e 0x135e4f184d68dff 0x21ba40dc4e11491 0x206a4ebc0571516)) (q (w 0x21aa4f2c49f08ee 0x2a2e4f289ff8c7e 0x69c3b94a9f9106 0x21cc3e585330ee7) (w 0x2b462e585e50cc2 0x15c437859b1515 0x215c039807500ee 0x220c02c805b0b92))))) (q (q (q (q (w 0x17265b08a9a80b7 0x15c4378a9f10ad 0x2a2e039807500ee 0x19d254fc5cf0b91) (w 0x186430d88730ae2 0x25c04a85cb0bb2 0xb244f04b4180ae 0x19843e489bb0c9a)) (q (w 0x21dc54f887b1682 0x1dc4f2886b1516 0x1d4039805710de 0x16c4418857060e) (w 0x9d406380f893c3 0xc1c04980910df6 0x1f2c40d89fe9517 0x18b443981a71516))) (q (q (w 0x186430d86750ae2 0x168443d887715a2 0x220c02d89e10b56 0x25403a807300ee) (w 0xc1c02b886f012e 0x275c02dc8570526 0x21ec33585ba812b 0x173c55845bb8ba6)) (q (w 0x16ec439861d10f6 0x1f2c4f4862b10fe 0x215c14985cb012a 0x167443b409580b6) (w 0x163c43d86390b92 0x25402d8857060e 0x69c4f9855a80b7 0x1a622ddc3070a66)))) (q (q (q (w 0x135c43f45c98b5e 0x2542dd887300b6 0x32202dc8570526 0x194c319409580ae) (w 0xa040d9819904c2 0x216c18f80950546 0x1d403980590c7a 0x1f2c4f48be110fe)) (q (w 0x66202cc05b0cc2 0x127c52a40958306 0x190c43b886b09af 0x1d403980770c82) (w 0x98230ec05710de 0x298c2a682c1030e 0x2c1a329c5a10a6a 0x215e2d5887b0ae2))) (q (q (w 0x21ec43bc2a316f1 0x215c49c8a9b10a6 0x2f8443f80591106 0x1f344f489bb15fa) (w 0x16c33087cb0f92 0x18ac23487de80b3 0x21bc33087cb13d2 0x2b3402d47df80ae)) (q (w 0x2c2a429c7df10fe 0xea41a1854f0326 0x25c04886ff10c6 0x217c43388730a66) (w 0x2ad4233855906c2 0x138c33387cb161a 0x1f7c43f885310ce 0x21bc02c88730a66)))))) (q (q (q (q (q (w 0x138432f405980ae 0x18742708ada812f 0x18f4321888310d6 0x21bc03a807300ee) (w 0x164180885b00ae 0x187602b869280b3 0x139c349c30b0cc5 0x11cc5ef885e8dff)) (q (w 0x1874433805710de 0x1e1230ec87f00b6 0x97c1e682d705b2 0x1f740c98cc1131a) (w 0x3cc67580af0852 0x1d403987db00ee 0x14cc0498091010e 0x2bb43d48a0113ee))) (q (q (w 0x11a44338aaf01be 0x187443985d30bb2 0x16c02b886f10fe 0xe0c580407380b2) (w 0x218c15287b710e6 0x111c233846110be 0x1cc02b886f1812 0x198202bc05b00b2)) (q (w 0x2adc333405995a6 0x1ce4d8827280b7 0x178433082111665 0x1de1a9843a80eb) (w 0x274a043c5ab0f0d 0x3041334091929e 0xe0e0ce89a28127 0x193230ec30705dd)))) (q (q (q (w 0x13945174787859e 0x1eb616487ac8fb7 0x1f7e06f82a10509 0x97c429c243016d) (w 0xa34562485784ae 0x202a42fc2d910b7 0x15c506480b8022 0x219e0b1828890c7)) (q (w 0x3c00980110fc5 0x1b6636c886f80ae 0x4400780130ea5 0x78c2c3475380ae) (w 0x161e01b8c8683c7 0x3322439c53b1509 0x20045ed487b8a6a 0x220e14e8cc090ff))) (q (q (w 0x33a4d8c03517a1 0xdc64c49d384a2 0x76011801c93af 0x2c224f0c62317e5) (w 0x20c2f849ff811e 0x169454645ef8bde 0x28362c08b6a8be3 0x322a086c2510219)) (q (w 0x15c4054a858b3a 0x2a2e07184589017 0xfd2546c2251015 0xf541ae4aaf82c2) (w 0x1e6a558c3ab075a 0x15c0088013001e 0x2b364e087b4958b 0x5463da8a0702a1))))) (q (q (q (q (w 0x23da568c0dd08b1 0x2bb65a588dd094a 0x20fa580c5330a95 0x44a583c057001e) (w 0x16ac4604b098156 0x2d06652864a9617 0x2212536c28d14d9 0x2bca5afc887048a)) (q (w 0xd9c4394b6186ce 0x2efe231888896d7 0x29325b4c53516d1 0x197c243821507ca) (w 0x2f464cb87170cc6 0x2dba5edc5d90b75 0x30266878bf38282 0xd9c643c5d915e5))) (q (q (w 0x5fe0bf81d29917 0x224264cc3f310c5 0x2b6c52a4cc188c2 0x33ae3e486689993) (w 0x33f61868cf38e36 0x2bca681c1b50ad1 0x5046874d07869a 0x5a45dd4d0995f6)) (q (w 0x345e0f8823882d3 0x292268cc34b112d 0x221a68dc64b0282 0x2bf42ff4d1d8192) (w 0x35606a80789a3f 0x9de186824504ed 0x2232690c4711111 0x52c66c4d2388ca)))) (q (q (q (w 0x31ba0a5c48d090e 0x167c34c820502f6 0xadc15a83cf023a 0x271468782d116fe) (w 0x1c144dd82c9048a 0x1a443d3893f0f52 0x11ac446411d8f66 0xb6c119832482f7)) (q (w 0x5ee0bd8888840b 0x8ce315853519a1 0x2252637cad51a1d 0xdd422b4cd18bb2) (w 0x86430c437589f6 0x2c260ad8b0899b3 0xd061f783410779 0xef64a987cd1579))) (q (q (w 0x1d3a1f7c6b30d75 0x15c008800f0026 0x2af618386668e9f 0x34962e9805b1429) (w 0x199c693cab71665 0x132426680648ccf 0xc8412b4d2980ae 0x1b6c37a826f0382)) (q (w 0x153c3b1876d127e 0xa3c0d385330326 0x15ac55785689a57 0x343a557c057050a) (w 0x7ec134474d8e9a 0x4ec17b41fb83fa 0x327413281fd83f2 0x325e02b8c969a5b))))))) (q (q (q (q (q (q (w 0x18aa697c67113e1 0x240a08ec295023a 0x315a698c8a7034e 0x33fa62bc0570026) (w 0x3046964cff8a6a 0x4cc64e4d2d8542 0x131c26180649a67 0x203c48044c380ae)) (q (w 0x179c1bb856c9a6b 0x7b412b4d378ae6 0x19269cc19512da 0x15c1fa406580ae) (w 0x170602b85c087eb 0x133a2dec0570b79 0x15c26844cf80ae 0x4e02b801289a3))) (q (q (w 0x42007c057001d 0x15c409401180ae 0x20fe02b883e9027 0x22588c0571621) (w 0x994492400980ae 0x266457d40578516 0x173c4ed4d3b8c56 0x91c0cf8cc69a7b)) (q (w 0x7a40ef4d3f8526 0x34060f68d0083bf 0x293633089d51499 0xaa613082a904cd) (w 0x1926a0c3b10dcd 0x14aa175c2eb05d2 0x754008452b8c22 0x47617e811c83ab)))) (q (q (q (w 0x1a94498868918e5 0xb4433189d509da 0x265c61f87a91376 0x1a9463946118f4e) (w 0x60618882d10302 0x18440c085d50f75 0x1e9c4dd8997187e 0xac42c941818f52)) (q (w 0x1f2c3e485bf0d92 0x1ed429989c08563 0x1a262ce88ee8c23 0x27062ec8aad14e9) (w 0x172556c1b50501 0x9642a08127079e 0x9c4529893903ca 0x1bec4dd869104de))) (q (q (w 0x1f2c3e487d10de2 0xb64146823d0cc2 0xc94503825680bb 0x302c091833883cb) (w 0xc9c49c8a5303ce 0x1c443df87cb19de 0x14f402e41e785b2 0x123202ec3070aae)) (q (w 0x261c4314339894a 0x281e2ee8ce08a83 0x10fa4dec9bd1389 0x6d436c4c739a52) (w 0x167c68f4ce18ad2 0x3c00887a099df 0x8d42e347a18026 0x179c2f48b068b8f))))) (q (q (q (q (w 0x17b42f58b069a3f 0x1674644854c9a87 0x351e10c861a9a8b 0x3ca6a4c4110a61) (w 0xb641934d4b808a 0x353e1bd803e9a9b 0x10ea6a8c4550511 0x16746444d538a3e)) (q (w 0x167c3f74d5595f2 0x2e860818ba08fdf 0x2c1a0b4c1690655 0x2b5449d4d5781ba) (w 0xf542084d598536 0xf541eb85309ab7 0x2ccc4ca862a9abb 0x64c14c81c4932b))) (q (q (w 0x244c25288f89abf 0x358e1e484b69ac3 0x225c44a829516e1 0x250a6b2c899110a) (w 0x297c4774d67847a 0x2dc44844d6991e2 0x31c44714d6b920a 0x31c448c4d6d91c2)) (q (w 0x11844834d6f923a 0x13fc27b89209ae3 0x35d61a589029ae7 0x152a572c5cf15c9) (w 0x35e63318d779456 0x35ee3e58b0d0aa5 0x35f647984e31211 0x16742a58a2b1505)))) (q (q (q (w 0x247447a89191216 0x199e2ec86669507 0x35fe487836711a5 0x360648789c11229) (w 0x242c48983bd146d 0x241a1dec8f51232 0x23b251bc8f109c6 0xd2c6c1c90309c6)) (q (w 0x23d4271890a9b0b 0x34ae11e8d2a9b0f 0x24544788d7f190d 0x31f26c4c84f121e) (w 0x2c4c4278d891aee 0x235c1de891c98fb 0x8e433a861a877b 0x362e29389209aef))) (q (q (w 0x18aa626cc4d122d 0x28ac506495992b2 0x245c488891f13f2 0x363e2d088829b1b) (w 0x364648b8b69123d 0x153c50681931129 0x2c346cacb131b27 0x365c3e586629b2f)) (q (w 0x20c040831e9b33 0xe6c22b4d9b8c86 0x22dc20a88b49b3b 0x238c20a88f09b3f) (w 0x368e29d855a9b43 0x3dc07c81310189 0x369e52f89189b4b 0x24726d4c84f0a95)))))) (q (q (q (q (q (w 0x36a66d48da79b4e 0x235447984671211 0x3244624dab924e 0x36be09681129b5b) (w 0x22f46d8c34b1181 0x36b46dac0c91b67 0x23146c788be9b6f 0x87c0c24d8f821a)) (q (w 0x125a6dcc01110c6 0x36e46ddc16502ba 0x36f600c835a9b73 0x153c4e5c9cb0ec5) (w 0x61c17d8b131b7f 0x89c0d88dc189be 0x36fe26f8dbe9b87 0x125c31f8dc30021))) (q (q (w 0x1846dc80150226 0xd0c1ae82f51b76 0x366c6de839b0032 0x36f606788989b77) (w 0x198451b85d31b05 0x2e0c4614dc38cc6 0x1ebc5f04b838192 0x3634589854f129e)) (q (w 0x237c2e785ba9b8b 0x371e47088a111c6 0x37264878a851219 0x24726e5cab71795) (w 0x373642789190b3a 0x198c3e58b0d1b51 0x137c6e7cb131b53 0x36ee3218dba9ba3)))) (q (q (q (w 0x66a6e9cb0d19fd 0x18c6dc843f0182 0xefc6dd801906b2 0xe6c0d84db99b36) (w 0x10fa6dcc2271b72 0x37026eac4971b5e 0xefc6ea8db90686 0x87c0c280151b36)) (q (w 0x36e66dd807f0446 0x36e26ddc6770c65 0x18fc1df4db98c7e 0x37060b2815d092e) (w 0x366c6e08db90021 0x36e614a89e29b37 0x366a6bcc84f1af1 0xcf41ad4d9b8c86))) (q (q (w 0x18c17b4dd58736 0x11944704dd780c2 0x376e4f48be09bb3 0x137c5444ddd8f96) (w 0x14a26efc63b1b1a 0x19d46ef8de18256 0xd7c00b83a30c36 0x18ec17a834306ba)) (q (w 0xa26f1cdd50ade 0x125a6f2c1130152 0x18c6eb8de51bbe 0xbec1a18de300c2) (w 0x86403f82f51b36 0x88c113856f0c76 0xf541af4ddf9baa 0x5c40c4de38746))))) (q (q (q (q (w 0x226a40cc35b06be 0x36546f2c8c50f6a 0x18ac3d489f71402 0x23826f3cd8d053e) (w 0x23d26f4c8d108e2 0x379a6f5c8e708ca 0x242a6f6c3430c76 0x37b26f7c8e708de)) (q (w 0x89c2b782fb1bbe 0x362a6efcdd50446 0x36a26c5c67308ae 0xbec6c58df189be) (w 0x89c2b78b130c76 0x378c1a18ddf0446 0x37c2824d8b9baa 0x18b424b831b050a))) (q (q (w 0x15dc30d88190ce2 0x1fc0418de305ea 0x362c11182270432 0x2a0c5048db49bbf) (w 0xa126f9cb130cee 0x14a4316812b0156 0x125c22b8df30a4e 0x37ce427864c8157)) (q (w 0x252648c89491239 0x2aa6fac18714f1 0xbd417d83431be2 0x15bc589863b1bc6) (w 0xc6c6ea8223044e 0x2a0c6c28a368157 0x377c0554df19626 0x2a46d740ab9b16)))) (q (q (q (w 0x246429a8a828153 0xbd459084969507 0x11bc45d4d8b8156 0x57418f4daf916a) (w 0x3642055c0ab1b16 0x198c3e589e90c56 0x11c4464415d9396 0xa3445749cb88ca)) (q (w 0x11b44754d8b8536 0x377e3e486629b23 0x200a6fbc00f0035 0x13fc49048038ffe) (w 0x2ae32180aa9bf3 0x103e1d183d5081d 0x22fc4618b711181 0x37f62ec89129bf7))) (q (q (w 0xcf41bf4dff9232 0x10fa700c56f06ff 0xefc701c4970152 0x3816055808300fe) (w 0x24aa6e0c0811b81 0x19d42bb85711406 0x381e20785050c36 0x15f2700c5731c01)) (q (w 0xa14053807b06a6 0x38040ae828b087e 0x88c6cd80830686 0x20c70384f509be) (w 0x86470282fb0636 0x2ac6e0831f044e 0x23145c3889a9c13 0x15c43388a091b32)))))))) (q (q (q (q (q (q (q (w 0xbec1a18e071c12 0x86411380830636 0x370418f8e0509be 0xa14145815c9c0f) (w 0x137c1a1856f08aa 0x32429a88be9c13 0x24726bccd791c17 0x35e4706c919150a)) (q (w 0x137c1a18e091412 0x38403d4d798cee 0x15ec1cd835308b6 0x35e604185051af2) (w 0x373a1bfc39b06fd 0x35e427a837f0ade 0x88c70284df1c0e 0xc7c18d8083044e))) (q (q (w 0x37046cd82fb0686 0x3c3ff40ab8156 0x16846454d798026 0x334666888929917) (w 0x22ec46084e318e1 0x221a6cdc8bf116e 0x18ec0554dc18326 0x373e1a98daa8157)) (q (w 0x2aa702c5d90cd1 0x9ec07d40ab8c86 0x2e3c4fc427b81e6 0x8fc5554e078a76) (w 0x382655b88729557 0x137c4e58ba31169 0x23c46bf84529c1f 0x22dc4e9888c9c23)))) (q (q (q (w 0x2314067889a9c27 0x22f42e988c0819f 0x36f66de88c29c2b 0x1e7a70bc5f310dd) (w 0x331445e4e1988ca 0x22c45e58912998b 0x2adc4fc4e1b9232 0x2ae31f80aa9c3b)) (q (w 0x225a70fc2950c55 0x99a710c8ad17ee 0x192c4a44e23992e 0x1efa712c9f71376) (w 0x1940ff8aa91bb6 0x371433a81870982 0xbec30d8d8d0932 0x86410f83431bc6))) (q (q (w 0x89c6ea82230ade 0x2942554c0ab07ae 0x12645548dc59b9a 0x88c2b78b130686) (w 0x2aa605582271baa 0x239c47a8465123d 0x375422b8aa91bb7 0x29465898a509553)) (q (w 0x38367068e279b9a 0x88c2b78aa90aee 0x37541a18499044e 0x2aa605583d706be) (w 0x38a6470846511dd 0xbec6c68a510b42 0x297c4824a518ae6 0x55c339852f146e))))) (q (q (q (q (w 0x138c2e583f90026 0x265c6b486630cc2 0x192c3df87b9161a 0x376c17d8a511b9a) (w 0x3832297c4570932 0x2aa429785770aea 0x378c4b0835f0932 0x2ac1eb82f51baa)) (q (w 0xa2c07d452f8686 0x137409c813502ba 0x4d626f82fb09ea 0x186c6e686a70c95) (w 0xbec09a85050a3e 0x20c0b284df0932 0x36fa09ac219044e 0x244c4e0815d037e))) (q (q (w 0x24646b785350ae6 0x4d626f82fb026a 0x24744a486b91225 0x15dc2ba8b131c4e) (w 0x137c24c82fb026a 0x15d47138a82826b 0x35cc27b84ff0aee 0x14bc0b281350026)) (q (w 0x25846f184990686 0x2ac1eb835f074a 0x33ec48d41358c76 0x37347124139923e) (w 0x14be5da890a89bb 0x152c4a787c10c96 0x2c4a353cdcd0272 0x19d430d86a70ade)))) (q (q (q (w 0x1a9e10c8223044e 0x7fc35ccb0d15ed 0x28246e182f30f96 0x86410f82fb0cee) (w 0x15dc2ba831b1626 0x12641a183590d4e 0x319c22b84c3098a 0x12f4041840f07ae)) (q (w 0x9ea0ffc0ab026a 0xd4c18d8173008a 0x10e425e807f03fe 0x7fe0558135098e) (w 0x4d422b84bd1b55 0x86605583d718ce 0xc7c0b0815701e5 0xe9405581ff0872))) (q (q (w 0x2312079c1350432 0x86606488bf19f2 0xc7c18d816112f6 0x15ea10fc5710fe6) (w 0x18cc2f982790ade 0xc7c18d86770102 0xd0c1ac8019043e 0x4d426284bd0932)) (q (w 0x7fc05583d718ce 0x19dc50441ff81e6 0x15d410c831b043f 0xd0c07981ff0aee) (w 0x4d426284bd0932 0x89c6a340f38156 0x2ac24880f2826b 0x3ce63384568157)))))) (q (q (q (q (q (w 0x22c44898c61123d 0x18fc05541ff918a 0x89e15082648157 0x9ee47089f911bd) (w 0xbce45a89d31115 0xc6e473841511e9 0x22da18fc2971285 0x359c45544c794fe)) (q (w 0x13fc58346a7921a 0x138c4fb8d689287 0x2452528cd6b0f52 0x1e3c2ff891d14aa) (w 0x152c4a789f70f82 0x245c29a813894bf 0x2aa62bb83588273 0x250e22b894308b5))) (q (q (w 0x2452055c6430155 0x243257bc90f0bb2 0x2bde57b85d30b9e 0x2ed63278a55163d) (w 0x2384630c46f1209 0x18ac3c388c299f3 0x16844a787af0f82 0x15c31547879b2a)) (q (w 0x28342a78917030e 0x2ed43df8b0d13d2 0xbf40ff4d479626 0x231448f88b1052e) (w 0x351e21c8d4683ff 0x226a6b3c4bd12c1 0xc346c64d6b8326 0x11626b9c8c3115e)))) (q (q (q (w 0xf5c6dfc4971612 0x36745fe835900c2 0x15840da8d769b87 0xf5c24b8b090512) (w 0x15f4030806307aa 0x35de0558bfd06b2 0x3632706c301117d 0x2bea6c6c8c30602)) (q (w 0x335c4904e258bb2 0x38b618088c49c57 0x209c7158d2d12c1 0x15cc5898d8d1b1e) (w 0x34b66e183431aee 0x25826bbcdc31b55 0x209c71584991a8e 0x2c4c6b981ff1b1e))) (q (q (w 0x370c6968d770ae6 0x4440074d2d8686 0x15840da803d07f2 0xa242be831d0ac6) (w 0x125c03083d51612 0x22f2088cbfd06b2 0x254c53a85638602 0x18ac6f687af1c1a)) (q (w 0xa0c0ce828b0542 0x18424b8b090512 0x4442b9835d05ea 0x153c1808dc09a8f) (w 0xa7c31587a913ee 0x36346a38cd71bce 0xd0c08885731626 0x14a40a98e028223))))) (q (q (q (q (w 0x14d42a74d47892e 0x351a6bbc8bf1b82 0x2ff41ac835b07aa 0x7641144dc39ace) (w 0x54c00a800f0376 0x18c24b812b07f2 0x221a0ddc35d05ea 0xa7c1808e0d0f0e)) (q (w 0x184c0dd8cd71bce 0x149c0ff8d8d0c12 0xe6c1d185730a52 0x359c1a181111b86) (w 0x2482088c0ab1a5a 0x363c46141d99b3a 0x25720ffc8270192 0x22fa114c8ab16ee))) (q (q (w 0x176449e43f996d2 0x231448989191162 0x184e1d185268c13 0x3ec3e380e501ed) (w 0x8a418683f881cb 0x231418688b08453 0x22cc23988ba87f3 0x124466b80c91186)) (q (w 0x8a4331478786b6 0x1e9c4fb89970c12 0x362c4424b698f52 0x38ac0ff4d2d852a) (w 0x7fe58984911256 0x375c3e586b904c1 0xa2c1ae86b99646 0x2da45c1862b19ae)))) (q (q (q (w 0x15cc58981ff1ae6 0xd0c24887870736 0x38020ffc11109be 0xa223c3c5e9036a) (w 0x1e1c007883f1016 0x13dc27c857d0f0f 0x27dc114483f89ea 0x57431583f90f52)) (q (w 0x2da466b892496d3 0x35ce515895c9707 0x247c45785a11096 0x2e0c6c7c8c3122e) (w 0xd6c41f84df1707 0x7fc6b380ab0686 0x37f432f41ff8222 0x1e9c4fb8997141a))) (q (q (w 0x5743158e0d0f52 0xd0c26f829f02bb 0x28342ec8a3c907f 0x20fc48b891f1222) (w 0x7fc2b9834309be 0xc3445041118222 0x44631d811083ff 0x23bc4828e0d1425)) (q (w 0x28f627189c0907f 0x18aa4b4c96916bd 0x2adc57d498f931e 0x370e27189fc96bf) (w 0x230c6f3c29f13f9 0x16ec2884ded8192 0x116c05387fe9bfb 0x22f414e898e9c03))))))) (q (q (q (q (q (q (w 0x3244618dc1110e 0x38be183889c9c57 0x125a088c63f0221 0x6c46fcc0111bf2) (w 0x99a718c7e30226 0x18c0cc8e339bae 0x24842808d9c9c6b 0x38d400a8e311c6f)) (q (w 0xd7403082f512c2 0x38c62bc857f0736 0x6c471b80a91bf1 0xe6c17a89610fc6) (w 0x5470089209bf3 0xe6c2bc8e311bf2 0x13dc0084df98afe 0x1f8c0d88de109f2))) (q (q (w 0x37e471980b91bc3 0x25417a89610746 0x15e42bf839b0ade 0x37ea6fcc35d00c6) (w 0x6cc6de80c900ae 0x366a062c7e3018a 0x380402b4d9b8192 0x137c0708dbd16d2)) (q (w 0x546cd8d9d08b6 0x2540308343018a 0x15e42bf839b0ade 0x184a062c35d00c6) (w 0x38c62bf86738ce6 0x6d46de892516d1 0x137c27c84f710de 0x15bc6fc80c51c62)))) (q (q (q (w 0x15fc1cd85790686 0x7642bf40c592c2 0x61c6bd865e90df 0x137c6e68803030a) (w 0x29c71a48038686 0x141422d8803002a 0xfdc2f9807f0442 0xd742bf839b10de)) (q (w 0x15e406285610b96 0x245c29a82b09007 0x37cc20a84651186 0x1f2458689bb1ad2) (w 0x35bc6b6865f0f96 0x200c33984df09ea 0x25842bf8dcd0686 0xea158c0c50b96))) (q (q (w 0x385c5ba80d981b2 0x367422d850109fe 0x200e2bc857f0736 0x36f417984651c25) (w 0xac40cd880305e7 0x3161ae8063018a 0x28da0cdca930fc5 0x2da4158c62b14a2)) (q (w 0x66c0cb80570fc7 0x1f8a02bc1391996 0x1f1c056828b04fa 0x15e09c856f00ae) (w 0x65c0c281f304cd 0xa2c15889fc8337 0x172c2b0819b0f7a 0x130c249813900ae))))) (q (q (q (q (w 0x367466b84990872 0x15fc1cd85790686 0x124466b4057818a 0x19ca02bc0c500ae) (w 0xe8c1cd8de1092a 0x66e1f883be8273 0x88403d81970309 0x66c6a384f70be6)) (q (w 0x2f403281390ac2 0x15c6b38c830186 0x3141ab83a30af2 0x172c6f640578afe) (w 0x2c1c21f8e010362 0x140427f84df0922 0xd0c6cd8d9d08b6 0x3142bf839b0af2))) (q (q (w 0x6d45c1405780ae 0x137c27c84f71c2e 0x15e42bf83430ce6 0xa2407482808273) (w 0x351c26f8b830363 0x320c09c856f0336 0x15e41a180571ace 0x3142bf83a30736)) (q (w 0x241a02bc1110156 0x28ac11440c59aea 0x4e61a588ac8223 0x115a0aec15d1b19) (w 0x44520419b89ea 0xac60078ac50ea6 0xefe45e884b1151 0x15a249c4ad1205)))) (q (q (q (w 0x31c445640578c7e 0x29c01d46739156 0x80e101862a814f 0x22ba3e3c2450e35) (w 0x18ec02b47e3848a 0x200e17e88ac80af 0x21be47584ad11b1 0x29a2515c3a30a51)) (q (w 0x8340e94a4186ce 0x14b20e9c2bb056e 0x131c45d415382a6 0x2a5c46042bb95f6) (w 0x13e40a98496898f 0x56e0ad849682a7 0x56a528ca7f1175 0x12b445a415b82c6))) (q (q (w 0x22da665c8c51176 0x22fc45d88bd147a 0x22fc4e98894947b 0x23044e988969ad3) (w 0x2db426388be9adf 0x38342ec8562898f 0xcb26bac66316db 0xc044594d9b8246)) (q (w 0x240c71288ba9bdb 0x386c55b86089bf3 0xb2416c88868c13 0xb2452988869c03) (w 0x69c58e4e318c9e 0x38ce23288b6963b 0x26f45f04e35916a 0x38de2e98afa937b)))))) (q (q (q (q (q (w 0x38e64e2814115f5 0x9825f9cbf31389 0x124c4894e3b854e 0x247425689068927) (w 0x21be43788f49c7b 0x236271fc49311bd 0x2d265a488c91b22 0xb246c8c23515c1)) (q (w 0x17fa41dc90b1076 0x8d42e689f70f1e 0x20ec25689191292 0x2c4c6e684931c7a) (w 0x64c4cf87b49077 0x1ed444949498a66 0x39064e08562933f 0x104404083ed1c05))) (q (q (w 0x22fc2e987ee9c87 0x1fbe45e88c1110e 0x225c44987a51109 0x1e963f789d30592) (w 0x351a3f7c68f1109 0x375c1304e4589ea 0x18c151839d012a 0x25840dd8528812b)) (q (w 0x374408884c68377 0x17bc30481bb09be 0x254031823b0c7e 0x378c055834306ba) (w 0xd6c2ba85771baa 0x20ec665411180ae 0x2c4c3048dc71b8a 0xd0c33b8a090c7e)))) (q (q (q (w 0xd6c2ba85770222 0x39046d4411180ae 0x2c2424b84df1ad2 0xa041418b13033a) (w 0x18220ddc2a50c7e 0x6ee0dd823b8f4a 0x258405583430c7e 0x15dc1ae806105ea)) (q (w 0x44402b835b0aea 0x4446b38cd68223 0x39c141823a85eb 0x125430985290c5a) (w 0x2ac1a1863f0376 0xe8c0888c831ace 0x320c05f805705ea 0x2f543e440e78222))) (q (q (w 0x158c1a58d888377 0x18fc5898da91c5a 0xf546a38e4509be 0xd0c0738bfd06b2) (w 0x18ca073c1111ace 0xf54298823b81da 0x359c0738aa90ce2 0x39e02b81111906)) (q (w 0x2dd40c38d7b1645 0x25405e8de100f6 0x13e470b84df1b9a 0x320c31f8d4709ee) (w 0xbd61528aac812b 0x35a21adcb0d12b9 0xbd41aecb231ae6 0xe8e2b8863f1b9a))))) (q (q (q (q (w 0x13e41bf8e17012a 0x351c72284df09ee 0x2ff41ac83d50c7e 0x359c07385750ae2) (w 0x15c08880ab0686 0x39e66b8110812b 0x22c41bfc5d30b75 0x389a24ac913123a)) (q (w 0x39c24c84950c7e 0x19dc02b83431412 0x39e04a8db7012a 0x131e1ac83d719ad) (w 0xef46c48d8518f9 0x2aa46eb8c9e877b 0x20ee04188468f4b 0x6c40ce80c91479))) (q (q (w 0xb2c45b48478c7e 0x365c45d8a3d913a 0x211c556c6090192 0x2ad466248478c7e) (w 0x37c59180c90f96 0x13fc26f838108b6 0x10fc31f88471b7e 0x2ff403083d70f4a)) (q (w 0xd0c07385771552 0x25402b81110156 0x39e2e788be80c3 0x3552263c575098d) (w 0x35a46b788870b9e 0x131c3d2c63f0192 0x44404a80610ae2 0x1184476406180ae)))) (q (q (q (w 0x22f4695889c812b 0x18631d80608223 0x237c263c46511d9 0x23845ed88a0908f) (w 0x2f6c4514b0991be 0x1b9a5bac8ed11de 0x2f8448b4bfd80ea 0x244c2ec8de698fb)) (q (w 0x29f45064cc5923e 0x351e0c3855294fb 0x23826b9c9bb1be5 0x190c0304d7b895a) (w 0x36262df85929b0b 0x22a26d4ce3d11c5 0xc1c4564dbf860e 0x2a5c2e789c89b8b))) (q (q (w 0x371e14e89589393 0x247a6eac3071155 0x197a6f0c91714fa 0x11844714e1795ee) (w 0x38f652488aa9c4f 0xfb61f683f70c35 0x17a430d82170add 0x3916238889e9c83)) (q (w 0x391e23784711199 0x23644638c8b11bd 0x322e6f489cb11ce 0x3712724c307115d) (w 0x392e3318e3d152e 0x245c48d8c5912b9 0x198c2ec8dbe9c9b 0x18ac3d3899713fa))))))))) (q (q (q (q (q (q (q (q (w 0x246c2ce8e4c9c9f 0x64c4454e4d922e 0x35d66ba865e9ca3 0x4c2f48c6d1705) (w 0x22ea5c1c4df09ee 0x39342378ba39746 0x39564cb8d749ca7 0x2e0e27c8b830af9)) (q (w 0x363a645cc8b1b19 0x2e0c64587871c1e 0x137c19e80ab0686 0x13dc6c286430c7e) (w 0x35d23c3c4f509f2 0x1e1c2b98d8d1bba 0x190c31f84df0686 0x193c1e7864c8f0f))) (q (q (w 0x2d367238b4c9707 0xd7a645c2971141 0x2f346968cd70d72 0x36340ae828b124e) (w 0x1ae61a184df1626 0x14042078e410025 0x1ae46d5833d09fe 0x190c31f80ab0cea)) (q (w 0x31f2207c7871b0a 0x27a44dd8def0ca6 0xa2c3e587c9161a 0x38ac6c6815d1aea) (w 0x1e1c20783530ae6 0x190c26f8d850686 0xa84140415d8c7e 0x2da233ac1b5081f)))) (q (q (q (w 0x19d47268673052e 0x15fc1a9857905e6 0x13dc27a84f90026 0xbce31f84df0686) (w 0xd4c26f8e531ad9 0x18fc0ae82f30afe 0x190c6c280ab0686 0x168445f415d8c76)) (q (w 0x14ae295852885e7 0x5c19f815d0256 0x10fc40c46739b0a 0x26946d546758152) (w 0xcf424b867502b6 0x76235cc33f0c86 0x19cc35c81d986a6 0x14a2339cd8502ba))) (q (q (w 0x4ac33a80811ab6 0xcfc24b8643002e 0x5c19f812b1456 0x1ae629a89188ceb) (w 0x19d419e84571b55 0x574339867503b2 0x176471e415d9b0a 0x8ec21f41d98cbe)) (q (w 0x18241148d988477 0x39541528763054e 0x19c426f83430c66 0x16c52346738ae2) (w 0x244c47a8e2d0bb2 0x19ca02dc91911ae 0x18ec31f815d0c86 0x2c3466b8d928ce7))))) (q (q (q (q (w 0x2c4c59186090f96 0x365c3e58d748c13 0x182466b892b00b6 0x15dc26f833d0686) (w 0x361431f86430ae2 0x2c346bb405b82ba 0x38ec6ba80c90f96 0xd7c0318dd70332)) (q (w 0x137c00c834300b6 0x19cc0ae85770ae2 0x18ec6c2863f0c86 0x12541a58dc480b7) (w 0x2252304cdc91ba2 0x2c34339cbf512ba 0x392a33acdcd0f96 0x152a17ace1705ea))) (q (q (w 0x2c346e687879626 0x6dc1a18e170f96 0x241a515c33d0032 0x35ec4824a4788da) (w 0x229c25688a096d3 0x13dc27c80129a5b 0x35b61fb85f29ab7 0x22ea4a1c5011285)) (q (w 0x35a46b788b315ca 0x2b966e680c91c26 0xcf41a9894319ae 0x140400949439ab6) (w 0xe746da4d7789fe 0x28ac5a485750372 0x28ae1a18a830032 0x356c6b689431aee)))) (q (q (q (w 0x8ec298494389be 0x2a0e26f83a28477 0x356e6f98653163d 0x24647168a9f1239) (w 0x1f2458689bb1ab6 0x15ec54182f50f96 0x8ec3168dcd09be 0xd4c1aa84110686)) (q (w 0xd7211dc9430106 0x116c06f8cd71b9a 0xcf41a1823b0a0a 0x250c03f808309be) (w 0x375c71d83a28477 0xbd6031857b0332 0xd7a1aecb131921 0xe7217ac34305ea))) (q (q (w 0x1f2c33a8ab514ae 0x18246e48af71c2e 0xbd42ba8b1309be 0x250c26f80190686) (w 0x18fc0ae80ab0476 0x16e321805b1b0a 0x6e41448cd71559 0x14ac701807f02b6)) (q (w 0x4ac19e834308ae 0xcfc00c8643002e 0x19c40a9423b8ae2 0x375c71d8aac82a7) (w 0x26940cc828902a6 0x1fc0ad80630372 0x8ec40c835f1bc6 0xcf41a185770ae2)))))) (q (q (q (q (q (w 0xcfc00c8643092e 0x8ee721852882a7 0x17cc0db89c70f49 0x380c040807f02b6) (w 0x17c01442f58af6 0xa608980a9005a 0xd4c1aa823b05e9 0x190c00b812b067a)) (q (w 0xb60a9833f0032 0x2a60958de30a51 0x15ec57289c7036d 0x1fc0ad85f3134a) (w 0x28aa040c8190102 0x36dc6f8802900fe 0x2042ba8d9d0bde 0x190c0a9802d0152))) (q (q (w 0x18fc31d805b092e 0x6419f833d02ba 0x2ac1a18d85002e 0x373a016c4910053) (w 0x11c446f405b897a 0x2c7444f4081919e 0xd7a054c8b3119e 0x15d41af40ab8aee)) (q (w 0x190c6e780568227 0xf5c0798029097a 0x1ef202bc029005a 0x18fc3218219054e) (w 0x12641a18aa90032 0x12f4262843907ae 0xef202bc0570052 0x18fc321806106a6)))) (q (q (q (w 0xd0c02b8c6708ae 0x12f4262802d07ae 0x376448b40578052 0x54e52988948257) (w 0x23ba0adc1a71141 0x26f471a415d8256 0x69c6d141b79bb6 0x86647688ef1146)) (q (w 0x378411dc2d91131 0x18fc0db8d8c85eb 0xb41af8d9d0c86 0x15c014849907ae) (w 0xc8453e41b78686 0x19847168e0d14be 0x2c4c57b84dd0f92 0x190c31f84991b9a))) (q (q (w 0xf5c0db80ab0686 0x252a02bc0570052 0x18ec02b40ab98ce 0x192c1ad87be80af) (w 0x34a19fcdcd036f 0x6dc0ae435597ee 0xd7c2b98dcd1bb6 0xcf422b805b0686)) (q (w 0x126431f864300c2 0x15c016802907ae 0xb41eb80aa80b7 0xa402d84c5097e) (w 0x18633b8a1680b7 0x115c321863f15ca 0x44c63384c5097a 0x15c02d85750ae2))))) (q (q (q (q (w 0xa601483d7005a 0x210440281e71231 0x79c489402d90ea 0x27e4438883d1002) (w 0xb63308cd1005a 0xa0414480eb0a55 0x27a44cb802c80b7 0x2ae14f8be10f4e)) (q (w 0x1e82075c4bd0875 0x44009800f0a42 0x5760078c568227 0x22520dbc4770cc1) (w 0x2554663435f8d4e 0xe8e0d38bcb047a 0xa7c7278dd506bd 0xc6418b801086bf))) (q (q (w 0x235c1b388f4877b 0x8f452088888823 0x231c25688cc88ef 0x125e57b86608923) (w 0x197c6e285d31b7d 0x12f466b44dd8cc6 0xb3c11f82b48a0b 0x14ae29e85588a43)) (q (w 0xea29ecb7d11e1 0xb242e345ef81ae 0x17ce3bf87cc8b8f 0x22d2304cafb110d) (w 0x176445f467595f6 0x11c445a46a7917a 0x13d463047a59166 0x1f3240cce2911c2)))) (q (q (q (w 0x2bec4a1c23519de 0xf9c34381d09297 0x7a40ba89630b26 0x295453183310796) (w 0x19742d08a7510e6 0x386c6c9807519fe 0xd7c1808dd51b7e 0x26ec4fb80ab1626)) (q (w 0x1ebc4a987a90b7e 0x5d65f087a7132e 0x97a1afca5b1125 0x364c16c8193086a) (w 0x2c4c44a88e102a6 0x190c6e08cfe8d0f 0xa7c4fb8a010d0e 0x2bec5f087a91376))) (q (q (w 0xa7c343835f0bb2 0x1ea450089bb13ee 0x1a1e5f087a7132e 0x2ed415d849900b5) (w 0xd8426f84570c86 0x29d44398de7033a 0x2ac17d835f0bb2 0x1ebc4a987a91376)) (q (w 0x5d45f087a7132e 0xe2412f405b88f2 0xb640c984990686 0x16c44a81531b26) (w 0x27dc14f8b130d0e 0x2f843d48a011376 0x82c1db895e80b7 0x168c36f871d0662))))))) (q (q (q (q (q (q (w 0x220c1f385870a9e 0x35ac15583090be2 0x37fc44d8a7510e6 0x244c48c8e2d198a) (w 0x16fc4a9805b1102 0x2f843d487af13ee 0x16e58984790156 0x13ca055c19319fd)) (q (w 0xf9c0a7815388de 0x254c4fe85590cc2 0x18ac3d389970f5e 0xd7e25e8c1282eb) (w 0x16442cb85a50415 0x161278005076e 0x196a127c66f1825 0x18ec02d43b78cde))) (q (q (w 0x1c7436f800480b7 0xab45318e2c800b 0x190c42c42ad8556 0xcdc1b6468795f6) (w 0x2fe219bc3e7089e 0xab4002805303a2 0x1b7c39383370e36 0x26ec01a85870d52)) (q (w 0x1a1c0a783e70b7e 0x6944fe825108f2 0x17644ca81a1034e 0x1ebc4a988730f52) (w 0x18ac3d3899713f2 0x14e31e8858800b 0x194a002c63b0009 0x12156c9f71376)))) (q (q (q (w 0x165898385053e 0x4a41f08bc519a5 0x298c4b183cb03d2 0x2c346648cff141a) (w 0x1f242df89bb0f96 0x142be43378cbe 0xf8c669400580b6 0xf9e31d891286db)) (q (w 0x10bc2c3c92911bd 0x26ec5068a550686 0x1ea45f0468793ee 0x1c9c34383e68e4f) (w 0x5d2002c05b000a 0x210443a865d0256 0x5340a9412b91c2 0x69c2ae827508a2))) (q (q (w 0x139c3fb890482a7 0x210443a869b1262 0x27544dd82f9100a 0x16d42a541759156) (w 0x5d44774451869e 0x2754498815309e2 0x11e417c812b0d36 0x26ec402884110ea)) (q (w 0x1d43d3893f18c6 0x238422887af12a6 0x2a54477412b93ee 0x4ac14b88ab08ca) (w 0x3832095c4df11c2 0x2d1413a41538c86 0x1ebc4a981a70aba 0x22aa0bac7a7127e))))) (q (q (q (q (w 0x54c0ba865d952a 0x141448284e311de 0xa5c32e415389be 0x138c477815302eb) (w 0x137c0958505120a 0x1ea43d389971232 0x16c589863b18fa 0x210a095c005121a)) (q (w 0x318c228815385f2 0x21d43d489f71376 0x178451788051082 0x38a232ec6630cbe) (w 0x5d6315881902ea 0x265c470865d1231 0x2c4c31d81750f4e 0x277c02b4175921a))) (q (q (w 0x1ea44fb89290686 0x14095817518fa 0x75a002cb1300b6 0x8bc685405b85c2) (w 0xdc01a855c8257 0x16d466d8b0082eb 0x193a0ebc9bb13ee 0x1ea44dd82dd072a)) (q (w 0x152a117c7b30d22 0x17845994395879e 0x18fc002465d834a 0x12c416e864e800b) (w 0x139c498869b0d0f 0x8440e044e789ca 0x81e6068661040e 0x2ec2108c7370809)))) (q (q (q (w 0x32445d440589aa 0x22c046832a8fef 0x318c4968b189033 0x11444968a6a9087) (w 0xc5c0ae495f8b6a 0xdac2ac49a58632 0xc240a949df8bbe 0x28ae3df81e702a7)) (q (w 0x176468486431185 0x247c48b85a11222 0x1631d80050c7e 0x22f24e5c9cb16a1) (w 0x31742024a41938a 0x295e5b78886880b 0x27dc4dd8a6f0809 0x197c19b8e08880b))) (q (q (w 0x1fb442e88d10bb2 0x232427188cc866f 0x22ec11f889094b7 0x22dc11f888c94bf) (w 0xb0c14d832494d7 0x2804216871a9507 0x4c33d442d93ee 0x2aa611f8a9c8cf7)) (q (w 0x26762a7899d10b5 0x2862355c3690d55 0x7ec02b4aad86c2 0x29ce5398a5280af) (w 0x23d204fc09f016d 0x239a572c8f10696 0x98a599c8e30696 0x2312098c1310266)))))) (q (q (q (q (q (w 0x15e2099c91d1c6e 0x18fc57b4005800a 0x2d1631f8df28af3 0x130a5bec49919ad) (w 0x335c060892900ae 0x7ee0fd84c280af 0x2f3427f850110c5 0x224a261ca950fbe)) (q (w 0x1da444e4bc58536 0x2fc6414bf995f6 0x315e4e288b6981b 0x2ed46658b6716d1) (w 0x2da623888d696cf 0x2282630cb1d115d 0x320e45a815b16fe 0x2902648c4ad11bd))) (q (q (w 0x29a2249c8df0926 0xd9c4aacb1d12aa 0x31866308910998b 0x336e6d087c71159) (w 0x329e0078011194d 0x2c2a677cd5708b1 0x342e325864f0592 0x355e0ab816101f1)) (q (w 0x356e45084651145 0x22da6b6c2c30405 0x224a6bbc8b308d6 0xf2c1ca4d7b8a66) (w 0x10a4497874e872b 0x363658e88ac9b0b 0x2a6c4604d8f921e 0x300660088f29b27)))) (q (q (q (w 0x30d61228c3514d1 0x33164638cc51141 0x23826cbc5771691 0x17644684d998bb2) (w 0x36864f98a449b3b 0x17644774da39626 0xd9c61a88aa9b6b 0x367435385d9082a)) (q (w 0x33c45e54c359b32 0x231c459889f082a 0x30d46d08bcb91a2 0x7fc45a4cf19626) (w 0x27dc114834d03ff 0x2f2c1fc8a450ee2 0x8a65898cf1186a 0xd3410c87d91419))) (q (q (w 0x23d447788d91b6a 0xd346ca42199192 0x86611482188fb3 0x8a645a89551141) (w 0x22aa5e5c5a1190d 0x2f2a61ac8bf12aa 0x2f2e5898c35069a 0x3674643c5a11a11)) (q (w 0x2f2c678c8d11166 0x23144aa88b09797 0x115c1b082291796 0x1458985770432) (w 0x23846cc8c868433 0x2daa114c8e7116a 0xd34506876312e2 0x22dc6da8d0892ab))))) (q (q (q (q (w 0x23ba4aac5a112aa 0x8a44aa8a0d88c6 0x321447a495599e2 0x2556114895516d7) (w 0x25c40168b6d0ab1 0xb63b18b0d132e 0x2c4c01687d919e1 0x8fc1618764805b)) (q (w 0xb446288d71136 0xd84319828b0452 0x8644aa84571412 0xb60028b130aee) (w 0x244c1a682c914f9 0x22f448688df119e 0xb60028577005a 0x149c21d860f0051))) (q (q (w 0x368a10cc02d097a 0x29fc1b287c9080a 0x20b44638d9909c6 0x236445a87f110c2) (w 0x192a202cb1311ba 0xd745b087bf10de 0xd3450685a10bb2 0x367452d8cc886bb)) (q (w 0x10141ae88d10922 0x176455f8d0686bb 0x11b448244058b42 0x37b44fc4405880a) (w 0x1ee44cb840511a2 0x15dc114835d16ce 0x150c21d435d800a 0x2bcc3b883431376)))) (q (q (q (w 0x10162d085d910e6 0x22fc0648a091869 0x101622b8361080a 0x27e40ce82fb0739) (w 0xab43b887c914ea 0x254c3e68a508923 0xcda2acc8b7148a 0x34242ac433794b6)) (q (w 0x101419b85a10bb2 0x15dc10c802d1626 0x24122acc479000a 0xcdc2ac88ef08ce) (w 0xb45898479080a 0xb600285770432 0x26144588a090191 0xa2c43987770e02))) (q (q (w 0x115c31980c706c2 0x235c4858c7508b2 0x15dc01688c51232 0x207a016c219000a) (w 0xa2c50b8893059e 0x243448985a10c66 0xb6002802d117a 0x2ad44398a951869)) (q (w 0x115c1b08bb50f7e 0x20fc2ec82ba8433 0x8645da87b9132e 0x2c4c1ae843b0932) (w 0x183401480050ce2 0x115c47a4219805a 0x2ad44398a4506c2 0x235c6ff8afb0f96)))))))) (q (q (q (q (q (q (q (w 0x15dc10c88c51232 0x161a10cc0051626 0x289c53e8893069a 0x233c48985a10592) (w 0xa410c88bd121a 0x15dc589802d0c1a 0x11b4459402d800a 0xaee0d382768433)) (q (w 0x1dc2167c4631165 0x119c45d433797aa 0x101655c827486bb 0x39606082a701c9) (w 0x2452016c63f0059 0x1566151834b0922 0x2c722c3c18714c9 0x18364568cdb0df2))) (q (q (w 0x1832307c4611175 0x1dbc347460d8696 0xb42ac476f9536 0x18fc589860d000a) (w 0x2a7a2acc02d1b62 0x18fc6e689191c5a 0x15662ac802d123a 0x1f660fa81f704cd)) (q (w 0xd2c48a85d91a11 0xb46d8863f1b9a 0x2a5415d88b0903f 0xd8450d87770e02) (w 0x231422c8457018e 0xb448e85590ba6 0x446fb42bb903e 0x207e0dc839c8ab3)))) (q (q (q (w 0x18fc2e280291251 0x239a15dc2bb005a 0x174c48e483f96d6 0x35bc1a580ce92ab) (w 0xaee01682bb12e3 0x241a528c23f1599 0x242a52dc8d308ce 0x3c6d24a6588ce)) (q (w 0x2544814a7d960e 0x2bdc4a5409591be 0x243c489863f121a 0xaee15d88bd005a) (w 0x2a7a53fc37f1139 0x167454d4a9f8b3a 0x183e30788b6959b 0x23aa5b5c0c91179))) (q (q (w 0xdfc6b74b6d88c6 0x2dae064889d16d6 0x32da15dc63b0575 0x167444a4bcb81c2) (w 0x22346aa88ee986b 0x221c6aa88be98eb 0x225c4d68d8c990f 0x18ba66dc8c1121e)) (q (w 0x14cc6624cf18576 0x2fca662c8b511b2 0x341e45e89131b06 0x2f6e4828bdb114d) (w 0x23646c6c4e317e5 0x2e4a6cac8b511ce 0x2b1a5c9cd950192 0x1efc3788a9512d2))))) (q (q (q (q (w 0x3244628e3105b2 0x363444d4ac78516 0xaec31a4d8d911a 0x368615186349b2b) (w 0x1f22114c63f0451 0x10546d1cb6f1732 0x341e71f8d069b6f 0x29b23bac77503cd)) (q (w 0x2e4a536c1e70df6 0x2e4e1538229095a 0x91444d82a31161 0x1f2c3e486c91732) (w 0x361c299841516de 0x2e4c46288e711ea 0x372636481e69727 0x1054153889114be))) (q (q (w 0x22ec47585330602 0x1ff441c886d11ba 0xa2c6838b931216 0x26143fd4b939b2a) (w 0x11640638ac7110e 0x38c43df86fb0516 0x36541538229095a 0x2afc2ae42299726)) (q (w 0x2c740d386fd12a6 0x14cc46282a31162 0x2e4c6ca82291b5a 0x25a460a88a88453) (w 0x29044dd8a95054e 0xa2c4898e3f0ac6 0xa8c31f8bda8abb 0x157411488bb0192)))) (q (q (q (w 0x242a114cd951726 0xa8c24a40c5818a 0x28fc10782b68abb 0x2b1e3388cf0841f) (w 0x326c1d6833d1acd 0x10344d3852701e2 0x2b1c11440f18ce2 0x2b1e31f8b12934f)) (q (w 0x269c5c9cb3311bd 0x18d415189709937 0x269c299860c92e3 0x1b22306c2bb1a2a) (w 0x1efc4548245158e 0x105468a85ab1a1e 0xaec306890f11da 0x18c2306cc9b134e))) (q (q (w 0x18346d946318546 0xa34536460d934e 0x28cc44b4a6d848a 0x21e4456880314da) (w 0x25c41a58809108a 0x116406389a70576 0x15e4684460d8c1a 0x269c306890f0b56)) (q (w 0x18da2bcc9a71b66 0x23d4642867101e2 0x226c2ae863481e3 0x3c409987c91732) (w 0x14cc46282290576 0x239c47a84151226 0x2d7c50e40f18af2 0x25e4099c91d12aa)))))) (q (q (q (q (q (w 0xd8448988c50576 0x8a42bc80f108ae 0x96455486ec81e3 0x1576335862e8453) (w 0x3c22bcc66d0c5d 0x23419640f18c76 0xf0c669460d8116 0xdb61e1836c9007)) (q (w 0x130a409c1b51025 0xaac65044c38542 0x25e60098ca692e3 0xe8a158c0130561) (w 0x13bc67343a38532 0x11de3118476934f 0x302a536cc031661 0xd402e4ac7811a))) (q (q (w 0x27d604789f480bb 0xce24ffcc0313fd 0x14240864339882e 0x2d7e00a8bca9663) (w 0x25b24a5c5cf1295 0x24824b6c5af032a 0xa6412c4bcb81e2 0x1ee437689c50862)) (q (w 0x23cc4728415153a 0x230c48f82c3047e 0x3c4488853301e2 0x118c60988d49817) (w 0x230a642c4bf0cde 0x23cc4728c8513a6 0x2f2e5e58c0b01e2 0x21be323886f17e5)))) (q (q (q (w 0x1e7a605c463113d 0x443b04c858022 0x9623b0c00f0026 0x4345ca4c9b8856) (w 0x3c0098c849943 0x329e6d888c4990b 0x1f244dd8705041d 0xc046048b6f079e)) (q (w 0x1fc447382c317e6 0x26da107c23f10c2 0x26de3388577081a 0x97434e81770d01) (w 0x10642158a3f056a 0x1b244dd87050836 0x2dbc3e587c90de2 0xc0416184b3096a))) (q (q (w 0x1fd441888f517e6 0x11e41078db710ca 0x328426f823f0a12 0x10545d241779796) (w 0x5de31d817684bb 0x1efc36482a512d1 0x15dc2cd86371272 0x23141288671136e)) (q (w 0x18ec16788c51b62 0x22dc6cf874f116a 0x328427b84f902ee 0x36dc45e41779796) (w 0x137c0bb88df11da 0x17466341779796 0x1a8437281e280bb 0x26ec3828a3f0a42))))) (q (q (q (q (w 0x198c25984b50f92 0x8042b18bf31812 0x200443887531226 0x137c23c820f0a66) (w 0x188c27b84f90a12 0x14cc45e41e38c76 0x2f2c650817703c6 0x137c2998da282ef)) (q (w 0x239447984151222 0x78e0bb8bcb1186 0xa9c107cd970c69 0x78c445863b1666) (w 0x226c2568d8c8833 0x34b45f9442b9122 0x1486437825d048a 0x2dbc3a7cab91639))) (q (q (w 0x148626f85211162 0x83a437c5770c69 0x18ec21585210546 0x118420c420f81e2) (w 0x229c122825c8857 0x3c420c84df0856 0x228c3a784dc84bb 0x83c07884df04ba)) (q (w 0x349212ec1e30832 0x10ae1ce819d0602 0x2c846b884df1982 0x148610780f11076) (w 0x1484446842b11e1 0x83c41d8b2104ba 0x3c426f81e30832 0x2542998095172a)))) (q (q (q (w 0x26dc5df40959242 0x30241a5859b112e 0x10a444984df1862 0x3c444584f909ee) (w 0x282466241e3911a 0x3024338859b136e 0x321426f88e71666 0x18ec07884f909ee)) (q (w 0x166c4db889e841f 0x14444588c0908c6 0x19c45048415174e 0x3c427b84f909be) (w 0xb245a2425d841e 0x10665b787c91376 0x10ae30285ad0805 0x19f439c82351536))) (q (q (w 0x2554099836b06d2 0x1064408884d123a 0x2bf4231824d0496 0x2dbc3e587cd0d92) (w 0x3c426f850904ba 0x83e299820f082a 0x1bec5048b1d1145 0x2dbc57287cb0ce2)) (q (w 0x18ec07884df041e 0x18fc48641e383c6 0x3c426f8c090b42 0x1320f1c1e307ce) (w 0x36c416785770ce2 0x18ec45e88b7118a 0xa4c663404d916a 0x78c0268886841f))))))) (q (q (q (q (q (w 0x4e609c88b0809b 0x37220f1c2a510dd 0x97611e8307051a 0x792167cc891581) (w 0x154185824305ae 0x1c7c39186a50cf2 0x277c29f833106a2 0x2ad42a78027143a)) (q (w 0xa642998b0d145a 0xb3c2d785ad046a 0x8f466340278ba6 0xb3e14c88a102b6) (w 0x9721b5c23d0d91 0x17611e828d00ba 0x23821b4c3690a55 0x24721f3c8e3153e))) (q (q (w 0x92434044199536 0x1486597864e89ef 0x25631486430129 0xee01d803d0509) (w 0xa12295c8630509 0x1d3e18b83191016 0x225a41dc28d14b9 0x2b3448749b7986a)) (q (w 0x2cbe70e887294bb 0x247252eca5d1219 0x2cce48c889b1aaa 0x36925d2c863138d) (w 0x130c06f82a516be 0x2efe0f588b28987 0x130a5d2cba512f5 0x37c1528635164a)))) (q (q (q (w 0x1142618094964b 0x116c1d086369797 0x2f2c06f82a50986 0x130e04a863b0cee) (w 0x234a618c46d113d 0x16ec44e4c3588da 0x7fc0ad8d24990b 0x32866c788c09913)) (q (w 0x2dac50b863b0ced 0x104a261c4c30c86 0xf561d683ab07aa 0x7660ec8dbf0cc5) (w 0x193a209c92d0aa1 0x26ec500871b1936 0xb64183828d182a 0x168444a492d847a))) (q (q (w 0x36742dd889e96d7 0x86c11c4c9b919e 0x2f2a660c61f0c2a 0x2c8a04ac095164a) (w 0x32468e889d17ee 0x137c04a863b1b5a 0x229a592c64301e2 0x320a5e5c8bb163a)) (q (w 0x11b40ff88a10526 0x2c8c3e586fb1796 0x320c24989129907 0x1f2437d89bb0152) (w 0x28cc2bb8b230f96 0x130c592863b012a 0x25632180f109be 0x37c152852b1799))))) (q (q (q (q (w 0x210443a86e68153 0x366446f4493900a 0x224c68c889a8987 0x86610c88b48a57) (w 0x2c9611e828d0a41 0x1da209cc1391151 0x201c193476995ee 0x2b9657288ec9907)) (q (w 0x18ba662c46311a1 0x167c4e44cd38af6 0x329e65388bc8b3f 0x18a432181770099) (w 0xe8c3c1404d812a 0x339e0fb861e82ef 0x4c3a981770a21 0x16846ea41778852))) (q (q (w 0x341e231888c99e3 0x2e3a59ecb3d0cc5 0x69c5304b8f847a 0x226c4aa8293047a) (w 0x246268cc9131162 0x164a692c91d153e 0x190c0784d2d8a76 0x13604a804d09ea)) (q (w 0x159a078cd9d119d 0x23826b3c56b151a 0xdf422b4d718b9e 0xf401f856a9b1b) (w 0x16442f98660807b 0x17ce2e7859d0a6a 0x359c43183f50ad1 0x22c41838d2487eb)))) (q (q (q (w 0x35c66b888e29b1f 0x15a263acc7511e1 0x15a2110c21d0442 0x159a10dc21b042e) (w 0x22c26cac3f307ee 0x2b4c32f4d97860e 0x2846508801095a7 0x30da6cec6fb1075)) (q (w 0x4c40b94d9f98aa 0x368e15387b68263 0x36ce4608b7f1159 0x33162e78cc511dd) (w 0x35324cfc99f1179 0x18d24f5c27113d6 0x7ec15389290052 0x7ee66b80c1054e))) (q (w 0xcda6dbc4671165 0x14cc11e8a690326 0x2c9616c8b24866f 0x64c161823f03c9) (w 0x23140a8889a9b93 0xa431d85c482a3 0x374616c82029b9f 0x376648b85a1123d))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8053252101),(2,136355080093915),(3,17613853160288775911932482322849480708),(4,139101912670389),(5,968378385838825631),(6,1387139475112747028),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,22972025709544264563818502),(19,573054283329604450542084096788622836023300),(20,129758010237125),(21,127006881923183),(22,76171219015830337924849850),(23,106663500726279),(28,106663500726409),(29,873799495061880978),(30,1044962120163410066),(31,109414427410578),(33,17717329929),(34,1638537),(38,136904634491092),(41,16979017745),(42,15089778950057228369924),(43,8597218686673765204149),(44,563010432735363132),(45,1711436583582212125),(46,6287856493274704545324279932174340),(48,1135044011402985653),(50,13691617436),(56,14942214005766452543494),(57,16926990841653791002116104),(58,210030746722351),(59,120960574890179),(60,106663500832914),(61,106664373272722),(62,113812473921682),(64,1035944475950522470),(66,106663500726277),(67,563012082740944949),(72,23958855736),(73,117110606307492),(74,1121522766086627540),(75,210014103674971),(79,1243039682212888597),(83,106663500767381),(84,1121514518541164702),(85,195721459228725),(90,6896702635951683641015367725449234),(91,1243039678521843730),(98,1135039062929571936),(100,15033860155),(102,1396163716932083743),(103,1135039059976421500),(104,1252047977422446610),(105,210013231177783),(106,106663500832919),(108,118210520432791),(114,9187442436137817645192),(115,1053944574970290234),(117,123709756711108),(120,1053968770064572488),(121,1049460773398085829),(127,1333126516355489800),(130,11584834534455803854867),(134,15032868917),(136,8486340043497206661173),(137,7896134315033767428217),(139,237708063293524588113007083526),(142,37783396483962196598063108),(144,1441185969377509405),(149,1441220604396503085),(151,210014103625815),(152,1008907483748769950),(153,9298239945236816642107),(154,9445818463005819003055),(156,1135039062929227830),(160,3137917),(163,14056842373115293614154),(165,7018411948854286449054533474811925),(168,76169189635233168191111224),(169,63140865311457343957919810942190796804),(173,954863183473573927),(174,1117005968963780728),(180,3568273055513280444422692717165677079489986564),(182,1297089471455674396),(185,123156108132508),(186,196819494387719),(187,4746653361938957289869944483463314),(189,963880283500650548),(191,10994736877532027912235),(192,933444572722413705096765423620),(199,563012082137022524),(204,11544076450),(205,123709756727494),(214,732949363068074820290539274248),(216,104465886920853),(219,563010433809350718),(220,126455515504802),(221,115762505982459697112170532),(233,6369414459848786694579663816376346),(234,1058459173606678686),(235,229256563843149),(236,1720503715952509022),(238,1342104578082299938),(239,1441185969377484837),(241,136905372541111),(242,18740564065546316900859940),(243,1039907414219230883934222991364),(245,1657386792662081609),(247,233653402034221),(253,136903896244405),(254,1135028614817333413),(255,954865387798429759),(257,4464382312605236477972),(258,11806479219254102523949),(259,1720537789134921764),(261,1342104577746755623),(263,170427993702438),(264,14315177848892333588552),(268,954873084648366138),(269,127558852419759),(271,9298280541413258485941),(272,127558852403371),(275,100617461989524),(276,242661032893111665791353634836),(278,13208364209366475989071),(279,1697925783156621341),(281,544994384287301682),(284,11879694508),(285,1116991672023973949),(295,9335137992517187502281),(302,309514631529439382345565126660),(315,1396148323769171990),(317,14094366441084967092286),(340,9150544430646875824292),(342,1878102211830980715),(344,9298240003517845979294),(349,1049465171914481850),(357,230903952105527),(359,11437936188883395575861),(360,1711436585461309485),(367,208915598319661),(371,1878054926387961875),(373,139101912670395),(375,1396149973036736550),(377,1053944575775580218),(378,623996741834759918932791853124),(380,208915598581789),(383,11806353088777319522335),(385,136905372786913),(386,4612095893827939188789),(394,14094708618988599263263),(397,1135024768069632083),(398,1040435979809480854),(399,544992183921860658),(411,7858776884648553668661),(412,12765709898993914953754),(413,128451984265228652957433923),(415,76171182126788058054099012),(416,119860459299015),(418,195717969240100),(421,8389533799),(424,11953868503918762827842),(426,563003285574180917),(428,112163609419970),(429,231454446280772),(430,1008908576951443514),(431,77380144799411771832705225),(434,463924643997802569),(436,1612349146651091011),(437,1896069324696117301),(438,1486240109874995269),(439,1657393389933035568),(440,12027736550504854519879),(442,123709488226505),(447,7584145463),(448,1035941177416278210),(449,127558851878951),(451,229253677752355),(452,120960574849045),(454,231452701007907),(458,195719647174733),(459,16712007737),(462,1121500773102297254),(465,58830784749621),(475,9335137998564702781628),(478,927846539149631651),(479,14094348402495188680798),(490,72544109475047531433476232),(499,1080992567657136190),(502,9445818463006825767088),(503,2285845),(506,1044962120968954014),(508,1135009372893577279),(511,208915598811181),(513,12396644407632502292552),(514,14130485214428430385174),(519,104465887043750),(520,9298122893429356421191),(521,1715930838233284644),(524,13577938677306045087852),(529,14647124667723489001476),(532,927840490963058740),(533,7464758664006427670311952148135984),(534,126034132639500296744484900),(545,8120655925),(552,1603350193397997645),(570,9482639882012717138056),(571,108206240363843358571290675),(584,75262421497088037241053287),(585,579387977797812130688010534940),(586,1135039062929227900),(587,1720507014756220990),(603,1947341606001797778061369811271684),(609,1053968770869878868),(611,1035945570160394325),(615,139103322218668),(616,139103053717676),(618,1711436584387567645),(619,1711436585058967643),(621,25637150830),(622,1720507014487392350),(627,63140865341173042835425738520096980996),(633,1947346557762028715567063146561542),(635,119988322814695694584037380),(642,123709756711093),(645,4612122919822206402616),(648,927841590474686518),(656,37782326334113491792052244),(657,101167350997015),(661,1135039062929211444),(663,1135030265761988729),(670,1080981572541161584),(671,196819964190755),(672,68010010358603125854814358),(673,208922041360492),(684,8855365003568129228912),(686,139104932995304),(689,126456320278591),(700,139104932921569),(707,101167216762901),(709,202318529044497),(711,139104932995303),(719,563012083009699888),(729,1603343595455750197),(733,7382818871),(734,132507057873052),(735,3416427),(736,139104396091548),(738,138554573168874),(739,563012083211141179),(740,117269973957713831009583108),(759,106664910143639),(760,195720250826797),(761,62129588224062),(765,12765570287955625025562),(766,1657386792527847503),(772,1720477324317409332),(774,175925887434769),(775,1008923976758108218),(776,463915845555757106),(777,77379849651506592546889925),(782,170427993727014),(787,237501088940082),(792,1153058409375260853),(809,14021128878653820608619),(814,24025817135),(818,508967238280921147),(819,481941791286214694),(825,1603410122284826692),(826,1720491618371223636),(828,14351864145614343290884),(829,1008919577906888800),(830,14499438098204019703812),(831,1769969080590188548),(832,14647012050793696116740),(833,14794586003383372529668),(834,14794631044877875544068),(835,208915598680093),(836,1053959968133062742),(837,563016481123008565),(838,19932323896),(839,1612349146651181111),(840,3547457),(841,25636356127),(843,119996808533153929440296995),(844,14315015698961427202052),(845,14499483139698522718212),(846,14610163604140780027908),(847,14794640053176776130566),(848,14942204997467551956996),(849,129660910084843282132140099),(850,14351918195407746891782),(851,1053968769125048378),(852,14610172612439680614406),(853,1032473126219815922666714988611),(854,233103042428978),(855,15089787958356128956422),(857,3219733),(858,3252501),(860,138554169589859),(862,3456766605433942619774236396823993001365864454),(864,3186971),(865,3219739),(867,120960573808661),(868,231453774987314),(875,27918278712),(876,8781695141206379839646),(877,3547433),(878,3186987),(879,3219755),(881,66524480495669),(883,1582216129875072045039775274549252),(884,235302065684530),(885,3514715),(887,20737630264),(888,3449141),(890,3547445),(891,14294949909),(893,3449143),(895,25636380703),(896,3547447),(897,3383611),(898,3416379),(900,3547451),(901,106663500726289),(906,210013231210555),(907,3383643),(908,3416411),(909,229254751731762),(910,3219787),(912,486442641329258546),(914,210564060921964),(915,3407993),(917,1085495069049020623),(918,3187019),(919,3219821),(921,3318091),(925,11363640238757300838436),(927,3416405),(928,3449173),(929,3514709),(930,3383639),(931,3449175),(932,1333127615867043848),(933,130857454854183),(934,176480005750843),(935,7600918848713849757846),(937,1035941175671111782),(941,15348659377335051943991),(942,231454781825077),(943,3514721),(944,927851486079336520),(946,29621818855846707309486130),(947,231460418977890),(948,1720507014756220983),(951,4169459615997910335543),(953,1896075923175522359),(954,20770445092104468548988570633571975172),(956,3383659),(957,981901273375367252),(959,3481963),(961,1053948976305422442),(962,2515296122368746694291070814126084),(963,1603410125640269892),(964,1711436583985127484),(969,136901345706132),(970,107605761626473150496022564),(972,959367887847686280),(973,1135013769598091388),(974,873798394140835894),(975,954869784503271508),(976,963883581633183830),(977,195720318345261),(978,954873084648562746),(981,563016481458847800),(982,1441220607819079735),(986,20670013493),(987,136904701452472),(989,210014103625807),(990,101167217787028),(994,8121073719),(995,1878054926186668087),(999,115708633757849303062952971453800430747652),(1002,1387177408666730549),(1003,208915598630941),(1004,99517682000020),(1005,210013633912911),(1006,1387139475112828948),(1007,118209782390950),(1009,1116992771199557683),(1011,176480005750844),(1013,4612172441276031369264),(1015,108205576281060554392223796),(1017,126456656355490),(1019,123157786034272),(1021,1121498024120860724),(1023,118210520432786),(1025,1486237360290619461),(1027,25635856415),(1029,113261375971486),(1031,210012828524606),(1033,8523364145387386757278),(1034,68727597391925),(1035,15532644931812305838116),(1036,175926021652497),(1037,210013231210551),(1039,75264118629069119181668514),(1041,14765695045),(1043,1117015867252965428),(1045,8265105222005637136505),(1047,968378385838825619),(1049,14295793821),(1051,93094003535885933092470838),(1053,1396149973036736534),(1055,1135024768070254716),(1057,8389451821),(1059,1035945576267456614),(1061,210013029621815),(1063,131957099831405),(1065,10182981060196852531221),(1067,762654483180670909901644791836),(1069,1387141674270367780),(1071,1387177408398270500),(1073,113262516822174),(1075,1004407182790541471),(1077,981897980142665818),(1079,136905372541112),(1081,196819762864198),(1083,1121528813870047413),(1085,1630365194897940554),(1087,569483248557709473859642834972),(1089,66527702040629),(1168,136354475983060),(1169,123159664599125),(1170,100067638714425),(1171,123159665246329),(1172,14295793845),(1173,14430027959),(1174,7932662955530302971957),(1175,1387175209643450404),(1176,14462598659850004201478),(1177,1582191371073917402547305542893572),(1178,1008922878186094661),(1179,127008492937417),(1180,208915598770229),(1181,208915598811189),(1182,210014103363639),(1183,3383607),(1184,3088695),(1185,1724947384343838827),(1186,1541626551262151142884897198227460),(1187,8892402629997261094961),(1188,56629412716597),(1189,68727060914235),(1190,11437445230550160171058),(1191,3481957),(1192,3984978655114875707442),(1193,3481959),(1194,1135039055815106663),(1195,1035950523265114309),(1196,544989435545452580),(1197,3137833),(1198,195720318378052),(1199,563003836001329229),(1200,121510263562434),(1201,1630371791967707210),(1202,103366240927781),(1203,1630365194897940522),(1204,102266796671027),(1205,128651249950725),(1206,1603343596663513133),(1207,1603335349118509092),(1208,1720475119723929659),(1209,31133455732197362363564052),(1210,4612100382032457539620),(1211,1121523315238314150),(1212,8855364992571938938989),(1213,1121496924677259414),(1214,116554340130821),(1215,481941791286378546),(1216,3137879),(1217,127008023060630),(1218,1396148323836420118),(1219,1013428127551529110),(1220,8486506694834220736662),(1221,3088681),(1222,195719982514212),(1223,544992184324522020),(1224,13208364209366475857993),(1225,4464621033075992297528),(1226,544996034964029478),(1227,3383679),(1228,3137913),(1229,544997684231520312),(1230,3615868116210773565476),(1231,1387235141551030374),(1232,4464364296557258113044),(1233,127558852329583),(1234,9150512907099087233144),(1235,227056735150159),(1236,210013231210558),(1237,33249260510082084213694514),(1238,20871340085),(1239,116556353429509),(1240,255039224581416696507137130500),(1241,25637412926),(1242,123709487833238),(1243,1080992565509857332),(1244,1724909446158909448),(1245,3416445),(1246,68727597662267),(1247,1040453574143271062),(1248,58830785069094),(1249,3481897),(1250,208915598639163),(1251,1121500773102297238),(1252,508966138702184496),(1253,117661972889721),(1254,210014304976975),(1255,25300811835),(1256,51681207738421),(1257,16106610741),(1258,25636233278),(1259,2089303612203088261587729672962052),(1260,1139547060199948383),(1261,23958765630),(1262,3088705),(1263,1612345298024849487),(1264,1032561981787847661557481783300),(1265,25703686200),(1266,563009333559517239),(1267,66526762221624),(1268,3449209),(1269,309503750237832158852378001430),(1270,120960574922953),(1271,1040453574143320214),(1272,140754200436937),(1273,24092983358),(1274,940872212773681076105990701060),(1275,3416421),(1276,210013902397502),(1277,77380144830941916288123055),(1278,66527836225592),(1279,7220805242965799401654538937630748),(1280,3416373),(1281,1035941177416278213),(1282,25636249679),(1283,14352066847730554765318),(1284,140754199961781),(1285,140754200436967),(1286,1053959967663104073),(1287,1071984270166909129),(1288,8892375605648972603550),(1289,210013231177790),(1290,196820165517350),(1291,17181909173),(1292,196819494158374),(1293,196819964190790),(1294,196820165517382),(1295,3121461),(1296,1720437186572705854),(1297,210563053944868),(1298,37782326334113491792052260),(1299,59380205051957),(1300,122608365813927),(1301,571695147338808715857160814558268467757060),(1302,3449129),(1303,210013633888335),(1304,544992184458739750),(1305,16712007861),(1306,208915598811228),(1307,1080987070233444447),(1308,23892639749),(1309,470968576149796767899684002923542193684484),(1310,15496228894503076634682),(1311,114859537981652103437107245),(1312,14020561426196525269084),(1313,208915598811195),(1314,13208364209366475923529),(1315,1080987063388119113),(1316,25636356151),(1317,1603418372716699653),(1318,7748157799204035661956604951134214),(1319,196271215050844),(1320,53881573171253),(1321,208915598639157),(1322,208915598762076),(1323,1720477324317278260),(1324,11806353087127984930847),(1325,1080987069293920343),(1326,13577884630819095298150),(1327,1008908583192756275),(1328,4058562950183015301158),(1329,208915598762044),(1330,1135030259721887817),(1331,195720251088973),(1332,1612345298024710199),(1333,963872586918969395),(1334,107606351922296704683540516),(1335,1603350193397932105),(1336,1603340297793282121),(1337,14020484870501961801781),(1338,196819762864166),(1339,13577312604388260913200),(1340,1121499673590669476),(1341,11806353107469419905080),(1342,64080669326895013755601032),(1343,837769593833185338),(1344,231454446207012),(1345,11806461176817845182512),(1346,7584178244),(1347,107605761446326966176481300),(1348,8120942654),(1349,122060220588191),(1350,131405465313438),(1351,544994935116857380),(1352,1044962120432017571),(1353,1071983718196240547),(1354,14899929271),(1355,210014305083486),(1356,162731479441425),(1357,202317723713644),(1358,227055728476210),(1359,7584178238),(1360,1396146674501730326),(1361,25233924149),(1362,1396146674501828630),(1363,1387141674337476628),(1364,1860040527677186101),(1365,1414164371814653978),(1366,196825936879654),(1367,8560329686730864517286),(1368,8560244123836442230920),(1369,27716730935),(1370,3449191),(1371,3137895),(1372,3137847),(1373,423369154989801510),(1374,210014103650359),(1375,14899929159),(1376,195720318345269),(1377,14294753301),(1378,1135020367473262716),(1379,14463967762934093062150),(1380,1085496718383702182),(1381,1121514516997472392),(1382,202317723713643),(1383,1657393389933281360),(1384,14899929247),(1385,563010432869826620),(1386,25569468472),(1387,563016480049299512),(1388,563016481123303480),(1389,25569378398),(1390,17181909175),(1391,210013633830991),(1392,563012083210747952),(1393,3137905),(1394,1135039062929490006),(1395,15533158427385601515618),(1396,4612100382582213353522),(1397,995364245246279736),(1398,1008926177526521949),(1399,563016480049266741),(1400,210012828319775),(1401,495455339551440964),(1402,1711436585461702748),(1403,131957100691567),(1404,195720653922357),(1405,25636487227),(1406,3481969),(1407,1724940787072499760),(1408,195720318345284),(1409,11363464596172743024660),(1410,1720437187243892823),(1411,113261375897751),(1412,1053968770870460500),(1413,1080966173539803194),(1414,3449189),(1415,202317723697232),(1416,8302039254095380144290),(1417,15705358435),(1418,851282596235452572),(1419,1008908576817225786),(1420,25502392365),(1421,1396148323836420134),(1422,170431215001655),(1423,1053944575775555645),(1424,122608365813934),(1425,210019204644958),(1426,563000534647611412),(1427,112712626946228),(1428,210012559884319),(1429,210012559826975),(1430,1414163272303042586),(1431,58830784872510),(1432,6510043189),(1433,9298240005715123994734),(1434,981901272838471763),(1435,210013902397534),(1436,1720433888440623195),(1437,127558852591727),(1438,563009333357953084),(1439,1711436585126076507),(1440,4612172461069388365874),(1441,1053958868621434964),(1442,1711499814493986876),(1443,563012083009699932),(1444,123159665344712),(1445,981901275388715101),(1446,123159531028601),(1447,207266331369532),(1448,963886881912594516),(1449,210013230948383),(1450,210013230915615),(1451,11437481256048577101871),(1452,1711436584051974173),(1453,1711436584387518493),(1454,15532428756830967447588),(1455,1035946124144730259),(1456,4058770141606545268804),(1457,105011481526328),(1458,1071983719337287846),(1459,114857251076368393546711165),(1460,1135017065582633045),(1461,1053941277240696884),(1462,1008923970718310473),(1463,25636356155),(1464,544997684500004920),(1465,1085498367583789254),(1466,1053968771004678230),(1467,1053942376752324662),(1468,136905372786872),(1469,11806479189566885912624),(1470,14295670877),(1471,11437260581316170539046),(1472,123159933796447),(1473,208915598516284),(1474,11363577186163293044765),(1475,6308716597),(1476,126458199302230),(1477,8783325741675471113229694222639154),(1478,981902373021237333),(1479,1724932538856038453),(1480,195720251236397),(1481,1135039062929473620),(1482,1008923978503766074),(1483,1135024762163830869),(1484,1878054926186668085),(1485,14429184023),(1486,140754200355017),(1487,139100435595318),(1488,15121510078609214046209153087049875460),(1489,1008908579233333342),(1490,9187406390848056967318),(1491,441404446032224311),(1492,1080973869248684119),(1493,1747442836787339282),(1494,139103656820838),(1495,210013633863759),(1496,1582216135013560243774555336785924),(1497,11363685296194319745077),(1498,1711496513744511068),(1499,139104327958634),(1500,139101643554888),(1501,2292152470062705267505270049783812),(1502,16118471665022886725381922151936868356),(1503,111228554939907028374265914),(1504,104575662488404121520398365),(1505,3137857),(1506,1035926878462722105),(1507,1878059875398467634),(1508,15121652085187000624538223610226065412),(1509,11437990234283249033312),(1510,118210252177591),(1511,210014305083454),(1512,562165081495519316631958159016609311752198),(1513,66526561099835),(1514,126038375449184045097173028),(1515,64379764447928394629660708),(1516,139103254167648),(1517,1053965470321664096),(1518,210013029621791),(1519,127008023060663),(1520,3080313),(1521,139102851514458),(1522,139100301377588),(1523,1085496718383702214),(1524,139103322153108),(1525,1387175209643450413),(1526,981901275120279642),(1527,1085496718316462281),(1528,14765694997),(1529,68725785722939),(1530,195720318058549),(1531,210564865777717),(1532,210019204644974),(1533,1657386792662081613),(1534,520010941697286677950813439790964336017412),(1535,1657393389933281325),(1536,127248593063336578107744306),(1537,23891640325),(1538,128657222557782),(1539,1603340846676647972),(1540,68726725263419),(1541,900819986871394358),(1542,123709756711069),(1543,136355146301539),(1544,162731479302161),(1545,9445818456959444811977),(1546,15348659377334850609202),(1547,120960574906568),(1548,14499523693536048365572),(1549,1080992568462663776),(1550,237708063293524588113074192390),(1551,15532464787827211018276),(1552,1053965465556934752),(1553,14429904967),(1554,1071983719337238694),(1555,1085498367583903945),(1556,1008905280698359860),(1557,1080992565509873716),(1558,1080990366486618164),(1559,128654940856372),(1560,900819987542482998),(1561,1153045214430625887),(1562,1080973869248684117),(1563,1603343596932210761),(1564,210014304608303),(1565,90069069184355891866329122),(1566,115465402717925824784883744),(1567,210014304690223),(1568,14429904991),(1569,113944690002938164670849074),(1570,123160000020576),(1571,72846304040971588737613878),(1572,202317723713553),(1573,1116958684795887670),(1574,1117021365884354671),(1575,196269402898482),(1576,14057387292175181996082),(1577,900818888030855220),(1578,3023205),(1579,14020489368602487259222),(1580,196270409736286),(1581,11437233557518980341782),(1582,208915598368813),(1583,210013231226939),(1584,11438098344863561875515),(1585,195721459195949),(1586,229256563753019),(1587,128106796474565),(1588,1333096279584325640),(1589,162731479441415),(1590,1071983718196240559),(1591,563016481123033144),(1592,62129588387908),(1593,123709353722004),(1594,8855491115353214140502),(1595,231454110531634),(1596,175929444229173),(1597,14315105791298295660616),(1598,206724830937194),(1599,1135024762163732553),(1600,32341901949979622952575026),(1601,14094753658283743445023),(1602,837769593631858746),(1603,8633913994990391771194),(1604,64079931448088027714011220),(1605,954863184681533497),(1606,231455587139637),(1607,170980635459634),(1608,8486457105753718923357),(1609,209464213651524),(1610,8892375602350102462600),(1611,112162871140533),(1612,1004412131129745566),(1613,1053968770065154120),(1614,117110606332085),(1615,136903493386421),(1616,11438062316066811854960),(1617,123160268906652),(1618,209463542431794),(1619,1135039062929260602),(1620,1724175665335251888982071854546948),(1621,14124447072712326717601454937149063172),(1622,1008907482070941832),(1623,210012828524599),(1624,230905831325756),(1625,8389492789),(1626,8389533749),(1627,1035929081647218838),(1628,1333127615867043876),(1629,1751954682080706564),(1630,8265109720107303731336),(1631,8892375605648435888290),(1632,9445818463007429755052),(1633,762599174861357561160967536676),(1634,8634040106775074431061),(1635,1396146674501828646),(1636,563010433742258268),(1637,9298167936026860560442),(1638,837769594638147638),(1639,14094708618988599263279),(1640,1053968768722395188),(1641,1153058409912516808),(1642,1711436585125978189),(1643,14765695157),(1644,72846562344937562891083951),(1645,8855473085561676660848),(1646,1711563579859771445),(1647,210010881908759),(1648,8781695141206379913374),(1649,199019188805674),(1650,7158066364011610873909),(1651,77380144848956864553525421),(1652,7748118180286484955518932774682630),(1653,228705801322558),(1654,441402797100351538),(1655,122060220776622),(1656,1053942376752324671),(1657,4058725100662133604402),(1658,197369719955543),(1659,1711436585126027349),(1660,1053965472335077482),(1661,563012082405703748),(1662,33249076024624198285975602),(1663,195721459228708),(1664,1441211808303480877),(1665,1071984270166646959),(1666,210014305083451),(1667,963869282008637492),(1668,68726859595835),(1669,1711499812279394396),(1670,1441214007192518688),(1671,208915598770235),(1672,25636429871),(1673,11437526295343385591830),(1674,16712007863),(1675,11879694507),(1676,76171182108805000525217854),(1677,563009333358198839),(1678,123157786034228),(1679,1085498917339250839),(1680,900818889641467956),(1681,963869284424654900),(1682,1135039063197188158),(1683,210563859537958),(1684,123709890928812),(1685,56629412683829),(1686,13355938164705535516714),(1687,136905372737737),(1688,1035951071812124711),(1689,959367887847694493),(1690,14094447499275284439102),(1691,1085494517682479270),(1692,107605761603952953134563373),(1693,66527835938872),(1694,196270409736254),(1695,20804198435),(1696,145655974592827369775372087065332959723524),(1697,1076489519061254295),(1698,508967238213845028),(1699,195724143591492),(1700,633897843965317316849543217312),(1701,109961901424788),(1702,11806479191216153337888),(1703,1040449724778561682),(1704,8228216240208503824550),(1705,1157548814259364036),(1706,62129789820981),(1707,105015709786248),(1708,68727597834293),(1709,963886880704634934),(1710,1153045213423902880),(1711,162731277991944),(1712,9298194960917522522197),(1713,1947341606001797800579367948124164),(1714,74962256307204769859534900),(1715,1044962120969011358),(1716,1080992565913092202),(1717,138550545711141),(1718,4464377809005609107476),(1719,131953879056496),(1720,1080992567657357396),(1721,1878133001713328188),(1722,1720503715952541790),(1723,963880283903303738),(1724,968387181260587166),(1725,126455917600820),(1726,1117015867252473951),(1727,8855473093253559672903),(1728,8855491124144743628838),(1729,1035951073959657567),(1730,762633330742503941761353588772),(1731,1135030265761988703),(1732,15385080012813586153514),(1733,136351656124469),(1734,127008492937423),(1735,1135039063197663356),(1736,68727060938812),(1737,13577884604422763151418),(1738,127558852796623),(1739,138550679928895),(1740,1053958868487168084),(1741,11806335074928565813277),(1742,1896049531674861590),(1743,1661890392088027209),(1744,136904768413877),(1745,136904701452469),(1746,7822248248550400082056),(1747,13135216819544397938756),(1748,9298240000219713241181),(1749,136354475983048),(1750,1135030263883399292),(1751,1008922877246775354),(1752,1080966173539754042),(1753,767595366769121160316886384678),(1754,1053959967998795862),(1755,900822186565754938),(1756,25703686199),(1757,1135044011402985656),(1758,1117024661466939512),(1759,126456051843135),(1760,102266661453861),(1761,544996034561630264),(1762,131953610063935),(1763,544989435545428004),(1764,279255616248520752),(1765,210563658211383),(1766,138554573144173),(1767,1080992569067528389),(1768,4612230984772182491156),(1769,231455587131428),(1770,128655075131455),(1771,138552223965370),(1772,1135043461243666541),(1774,3137657),(1775,27918057534),(1778,1387247236178935932),(1780,1053958874460004458),(1781,1135024768069632121),(1782,109963645616191),(1783,1135030265627771001),(1786,1121499673590669349),(1788,14094348423386178084960),(1789,74962256307206961366515768),(1790,7600878309168632414311),(1791,1135035764393869423),(1792,102266662002749),(1794,1720433888440598590),(1795,481941790480908338),(1797,1053965470590730339),(1798,128655343566911),(1800,6937178365188859002608141187301398),(1802,1080990366889271354),(1803,1720507014756221022),(1804,7822293274650800496727),(1805,13209003792540433301628),(1807,25233924151),(1808,14131286924439724204144),(1809,918837140468826260),(1810,210013902397499),(1811,1080980466318450775),(1812,1053959974776938602),(1814,138550948364351),(1815,102266795712570),(1816,1711470125062791260),(1817,963872582959538234),(1818,963886880973070394),(1820,68726859464763),(1822,1720503712730660958),(1826,900819989153095734),(1828,136351656640575),(1829,1720507014755827806),(1832,116560312827941)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2472325 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28044dd8bb51bc9 0x378653188be9bb7 0xa0a6f1c8831135 0x189415b4de58542) (w 0x37c62df8d2c9bcf 0x24966c589251131 0x21426c5ca1b1225 0xbd448f4df39532)) (q (w 0x241457c889085eb 0x380e55487a69bef 0x22ca704cc5514ed 0xb1434d4e0f88e2) (w 0x384e1a688d4858b 0x379270ec4651061 0x4840b44de581b6 0x2f2e5e5890282d3))) (q (q (w 0x1ea2715c2c9110d 0x9ba6b9c62b1ae6 0x3074195474b8e96 0x2c3a71bc2350346) (w 0x16c466a49f593ea 0x3c008878299ab 0x11c446947838026 0x16a434e4e3b91c6)) (q (w 0x4fc08b45a98b4e 0x4fe72288a0822f 0x1562632c49918c9 0x384c47245598026) (w 0x39062e7887a9c7f 0x1f0a721c6fb03cd 0xc1c52981e71716 0x5047184b8b85b2)))) (q (q (q (w 0x34cc07d4e459646 0x12da07dc0c3054e 0xb8438d869d0846 0x2954531839504a6) (w 0x6342f889bb0a6a 0x23a2129c9f719fe 0x111252ac417082a 0x30432c800906ae)) (q (w 0x34ce7138659993e 0x2b725d4ca171752 0x2ea42848e278cee 0x1dd616c87749753) (w 0x90c33c82d70d31 0x280438d838704be 0xe861d080449c8f 0x2404485849b11cd))) (q (q (w 0x16b42e44e4d95da 0x26264c484588b93 0x371444b883b1159 0x230450e88bc9c9f) (w 0x2c8c5cd8aa49ca7 0x1c344cb87110df6 0x229c27088a4954b 0xc1c6ce87ca9cab)) (q (w 0xd5c4944d9d9492 0x255432f4c97992e 0x27ee10d89fa9caf 0x229259aca551669) (w 0x102c6604e59860e 0x39761a688d69cb7 0x397e48085a111f5 0x23125bbcb771161))))) (q (q (q (q (w 0xc047174de19bc2 0x2cd452a88d89c5f 0x2cd666688b094ab 0x1af2666c6411209) (w 0x15c45194e618142 0x32fe19e8cbe9cc7 0x2402732c9971035 0xb1c1624e6789c2)) (q (w 0x1ee44cb8b22858b 0x39ae2708bf29cd3 0x32c23adc9bb0eb5 0xf5c26c4cb1902e) (w 0x3ec0fd892919ae 0x291667a8a449cdb 0x25e45485d3012d 0x33d60b5811b0659))) (q (q (w 0x260c61380dd1a3d 0x1d363a68b7a9a3f 0x2b2c5e681570261 0x30465e4131854e) (w 0x1f3a65ec2a701f6 0xb5c2d9825b0a6e 0x2c3437886c905aa 0x2aec3e581e5033e)) (q (w 0x64c1838a49047a 0x116a3e7c299046a 0x36566ca8d6702c6 0x39be22a81631acd) (w 0x20ac20685730759 0x3c01f80390226 0x35e2738c0110026 0x64c4c74d798022)))) (q (q (q (w 0xd0c66b8429053a 0x10a44b2898c931f 0x1ea416082d913ee 0x3dc145862b15ae) (w 0x12642658439158a 0x4c0078039160e 0x1d4c4c783430022 0x25963ff87a08873)) (q (w 0x44a1d4c40d0751 0xe421c83a90ffe 0x44009800f007e 0x44c3ff882a8227) (w 0x5740098011001e 0x44c22d8e708227 0x4c007803f160e 0x2592089c15d0022))) (q (q (w 0x3c089879f08ca 0x44e0ae80110026 0x3dc3d080c11c31 0xa2c14d842908b6) (w 0x3c01f8039160e 0x33921d4c0110026 0x1ecc34883271a9a 0x30417d84290c56)) (q (w 0x3e407b828702ce 0xea401c8b071016 0x4c00784650f3e 0xa1e0ae87a10022) (w 0x2be46c286410f05 0x1ea44fb8a010326 0xa1c15084290c56 0x3c1d481130036)))))) (q (q (q (q (q (w 0xa1e0ae80110026 0x2bc1018dd119c9 0x2fa449d8ac48873 0x18ac3d489bb0872) (w 0xea4089801b047a 0x3c232879f1056 0x5743d080110026 0x2b12143c2870a22)) (q (w 0x335c24c84cb0f56 0x10e414384288873 0x1e8441584650f3e 0x3c00981130036) (w 0x1ffc0ae83a90022 0x44e008800f0026 0x1d820aec5771929 0xe401f84631562))) (q (q (w 0x3c3cf8d790f42 0x1b52143c0110026 0x69c29981c1085a 0xa1c2ba87530326) (w 0x1444214823d046a 0x6c14582a5054e 0x19ec231876102ba 0x1e7c6bc87a108c2)) (q (w 0x4c01c803f0226 0xcaa143c011001e 0x13a41838a491786 0x13411a886b0526) (w 0x59c5d28da30a22 0x6c14380f914fa 0x118c33d876102ba 0x1e7c6bc87a108c2)))) (q (q (q (w 0x3c01f8039160e 0x6e08980110026 0xc1c37d87110655 0x304214823d198e) (w 0x2c1c07c80f702ce 0x4c008800f0072 0xa4c11a81a70036 0x57608987b70ea6)) (q (w 0x3c0ae803b0f39 0x37f20aec0130022 0x2e743a985d315ba 0xf415842878226) (w 0xa1c31683d50af2 0x3c01f803902ba 0x17dc08980110026 0x1444043842882bb))) (q (q (w 0x19b45628d15054e 0x4c007803d0ea6 0x19ec089862d0022 0x3c3ff87a108ce) (w 0x5743b080130022 0x25e40c98cb0807b 0x10a414585f705b2 0x3522043c113054e)) (q (w 0x2fa421d80ed1aba 0x19ec043879b0996 0x3c3ff87a108ce 0x17dc00d80130022) (w 0xf601e815d0ec2 0x21e01e86330225 0xc1c146823d0ee9 0x44007803a81db))))) (q (q (q (q (w 0x3b421442878026 0x2c1c07b80c1015e 0x1c2c01c8085005e 0x6c0098011001e) (w 0x2b1414385110563 0x21c233867b0cda 0x1e840ae8761007a 0x4400981130ffe)) (q (w 0x18e40bb403d801e 0x3dc06082b10f36 0x3c01c8b0716f2 0x44c00d80130022) (w 0x6e288803d0ab2 0x1bec0f386390f35 0x1d4c0bb81a704de 0x21401786711416))) (q (q (w 0x4c01e85590e16 0xa2c183800f0022 0x6c1538429047a 0x1d4a017c5110226) (w 0x3c3cd8d2b0b1e 0x156408980130022 0xeac1a18355007a 0x19ec23387610aee)) (q (w 0x6c1538429005e 0xf42ac803f0072 0x44c3ff87a10a22 0x6e00780110026) (w 0x44c00d82a50075 0x3e0098011001e 0x1dca008c23f0c21 0x198453087cb0c46)))) (q (q (q (w 0xa6c0f34013834e 0x1aa42f0855a8037 0x90412186811362 0x69c58d402f8c46) (w 0x335434d4039852e 0xf62d3864a8077 0x117201fc59d11a1 0x28cc09880df0742)) (q (w 0x21e2d58b3e810b 0x3a0aecc371155 0x1e603e807b00f2 0x98a03dc4d1087d) (w 0x2a7c477407d8546 0x9be676888c82ef 0x274a143c41d1355 0x85433142978ae2))) (q (q (w 0x3744c142b18cbe 0x6a42118a9c86ab 0x91449f82770aae 0xea663b87ca8353) (w 0x26121d5c0c117d1 0x265c49f884b1736 0x15ac0ce8a6087ab 0x30c03244298b96)) (q (w 0x10e621d843f06ae 0x2c3a288c2a11799 0x178c32585578792 0x1a6c3c585b503ae) (w 0x15664dd89310d5e 0x24022adc37716e5 0x2c4422f456b89d2 0x17a42f3800e8b1f))))))) (q (q (q (q (q (q (w 0x192c69a88f48b4f 0x1ea43d389bb132e 0x18462e7891a8bd3 0x18b6452849b114d) (w 0x17ac33dc5ed001d 0x1d4e27088cc8e17 0x115a3b0c4e111b9 0x133421f47739b2a)) (q (w 0x39bc22b40c38186 0x115c27d84cd88b6 0x230a3c1c37b0eeb 0xe9a3cdc91f1c72) (w 0x16621d3c37306a6 0x19823cec63f0682 0x207a3cfc5e1061e 0xa8c65b807f02c2))) (q (q (w 0x1ef40cb82f682c3 0x244a17bc22704c6 0x190470b47a19cae 0x35fc50c47ff8ce2) (w 0x174c097480b8696 0x20ae23688ca903f 0x1b244b78255086d 0x233a12acb0d0e82)) (q (w 0x21ae46988d70696 0x7724b2c63d1175 0x16744e489671476 0x1a0437087310772) (w 0x121c62480a507c2 0x1c642df8afd0bf6 0x197c0be87c90f9a 0x174c50e86c902ea)))) (q (q (q (w 0x9455a8417142a 0x2962998349069e 0x2d920becb8f1491 0x323c5bf41dd8bd6) (w 0xd1c34d43e1848a 0xbe401d43478cfa 0xee38887bf040a 0xa220a3c1470c95)) (q (w 0x2b720aac15702aa 0x28a404241578cda 0x2161528bcd0fbe 0xf341a486251c8d) (w 0x2b042a787dd04b6 0x64c29989f71402 0x1a5c65446e18532 0xb5c65446978d3a))) (q (q (w 0x96c006825f0486 0x15dc33b47318fba 0x3a4b7c6350c66 0x2bea4bcc3f302c6) (w 0x19a20f5c1eb15c6 0x56c107498f89d2 0x18e46cc415b9142 0x26ae271888c841f)) (q (w 0x2f3a1dbc4cb076d 0x26c646988d11bda 0x23c44e4c4e916dd 0x1e42514c8c111fa) (w 0x14d46a24a7d9502 0x1c4276836c9503 0xf8c0e886e50e66 0x222461b888a8e67))))) (q (q (q (q (w 0x2b8e0c581d0958b 0x24c436f8a810322 0x16fc4b3887b0766 0x21442ce8a9b0f1e) (w 0x2a7c184830b103a 0x190c4474a819aaa 0x2a066aa88871502 0xde449b83f70999)) (q (w 0x31dc4cf44cd8aea 0x23e2583c9690de2 0x3812588c8ed09d2 0x206c47d4b3f861a) (w 0x1e25b2c8ab120a 0x203c44640ad815a 0x2e3e18088b896ff 0x2f0e44784171115))) (q (q (w 0x233a63bcb871109 0x323e44488b30022 0x22dc446801111d9 0x233c1d18bb8992b) (w 0x26321d1c889113e 0x29a40c98d5f0716 0x1be44fb8533034e 0x233e37e89531386)) (q (w 0x233c3da863d1139 0x15742b885770746 0x33421d1c6f91402 0x254c1d187ef0c72) (w 0x14cc2ae85710dfa 0x1fbe31e88868747 0x25325dcc885163a 0x335614c823d060e)))) (q (q (q (w 0x335431e8c771139 0x3421d1c3a31772 0x20ec34186bf8d7e 0x1a0e18384471a7e) (w 0x224c31e8b871179 0xe8e2ae85710746 0x20ee451841d1149 0x254c34786391b69)) (q (w 0x23b445b8b1d0dfa 0x134c6334bb99146 0x115c074843f0882 0x18cc1d184df08b2) (w 0x31de2ae866b142e 0x23e4227828f066d 0x10741d1888f114a 0x15c463b8bb901ca))) (q (q (w 0x18ec2ae8577008a 0x23ba19bc63d0c42 0xcda227c8ed1382 0x231a19bc66b15ba) (w 0x237a66ac8cb082e 0x236a672c8f9082e 0x19ac56e47618ec2 0x254c107868e9a8b)) (q (w 0x1894310815b0dfa 0x18ec19b8ce51142 0x56e6a2855d0ae2 0x83e14988cf198d) (w 0x22940d38a171786 0x33946a2815b082e 0x19ac312833719aa 0x18ec2ae85770ae2)))))) (q (q (q (q (q (w 0x8f40d3820e82b7 0x229447c888f041f 0x69c1f087ee866f 0x56c149820f060e) (w 0x44088420f8a66 0xd3410788850c7a 0x462ae857102b6 0x24fc29b81090d05)) (q (w 0x1c1c376899d056e 0x444583899f0586 0xd3431e819309da 0x20f44548dbf047a) (w 0x56c00888011126 0x15c431d83370746 0x13a464a40118aba 0xe8c19b80110c7a))) (q (q (w 0x56c31d855d0ae2 0x4462128b488023 0x463358add0021 0x46008866b142d) (w 0x19ac31e8a17191d 0x15dc008857102b6 0x265c38a40118aba 0xbf617e83e0841f)) (q (w 0x1140728b110745 0x15c446f863b0aee 0x237c63b80110aba 0xf86008855d0ae2) (w 0x285c44588cf059d 0x15dc33588c71142 0x461f080110aba 0x14cc5dc84e9066d)))) (q (q (q (w 0x15c431e83e10c76 0x11463b80e50746 0x323c008855d0aee 0x4431e8c7701ca) (w 0x15742bb80450ae2 0x463358add02b6 0x225a0adc3b31a81 0x38c22e42cf958a)) (q (w 0x225c7158d90866f 0x225454f88968747 0x157616c888a87c3 0x19ae11e830703c9) (w 0x1a0e11e82991715 0x48427685d71839 0x29244ea86610656 0x1ee43e189970d22))) (q (q (w 0x39c64347ef860e 0x30b4183801281cf 0x55c45640138aaa 0x1f3a562c011120e) (w 0x1fb442e88cb0ea6 0x314c284846d1052 0x2be23a9cc351862 0x2c1e11a859d1c12)) (q (w 0x283a5c5c37b0acd 0x138c45144cd899a 0x169c2b64bb9914e 0x308661089028adb) (w 0x1332616c0c11959 0x5941fa44cd8aea 0x353c22a831c986b 0x2a540b280a898a7))))) (q (q (q (q (w 0x314a63bc92b06fa 0x2a544958c77105e 0x10a4507482f854a 0x3b2214c57506f2) (w 0x2d7237bca530dee 0x35ba507c1e705b2 0x2ecc4964b5d8c7a 0x26ec37b864d11c6)) (q (w 0x79c16c8c150de2 0xc1c1468b5d123a 0x8f443c88451012 0x1bde41788ad112e) (w 0x342a629c6411229 0x24523adc8c10eb6 0x24743ad8641067e 0x26ec5a2433f8526))) (q (q (w 0x230412282c9182a 0xcfc25288fd0c86 0x238c1a683070526 0x2474469882f115a) (w 0x32f42928798867f 0x291a3adc2a719ae 0x238c19f8a478cda 0x1bdc50b80450eb6)) (q (w 0x2ba219fc4cd11a6 0x18da37bc2d9047a 0x64c5074ae98aea 0x1aa42ed8bb6968b) (w 0x112c34081a30cd2 0x34fc58d80cd0196 0x265c49f83451c9e 0x1ed437986ed129e)))) (q (q (q (w 0x2e74469863d1182 0x8f40c98a0f123a 0x18cc14582a7112e 0x211440488ad060e) (w 0x2b7419f88f110f2 0x32c4320884e976f 0x9446b78c7785b2 0x1bb2647c2990326)) (q (w 0x216e0c9885b1566 0x1bc433c8bab04b5 0x1f2c29b85390196 0x23f440d8ced1b3a) (w 0xc1c42d82d70c76 0x23c44228809047a 0x28dc48382990326 0x2edc647891d0cda))) (q (q (w 0x2fc0b940cb867e 0xa0c07c80f71aae 0x190c40788fc90b7 0x18fc4274ab39c42) (w 0x24e416c878911fa 0x2eae47187bf112e 0x34546b78dc51565 0xcfc47885751b46)) (q (w 0x1e642928cd69567 0x323c44b82a70a4b 0x191c33b8ab3008a 0x368c44b4ab3976e) (w 0x393c2258662991f 0x15d468a8dc51c42 0x323c1288bab0df6 0x23c4471846311a6)))))))) (q (q (q (q (q (q (q (w 0x22b2559cab3067e 0x1edc64782a50196 0x241c233846111a6 0x2edc559891d0cda) (w 0x32da065c33f11e2 0x2d7200ac01501ae 0x34cc48340d784a2 0x225c19fca170cda)) (q (w 0x247206bc91d01ae 0x32c56e8cdb0c7a 0xe8431a4b5d84a2 0x37c152892b10b6) (w 0x137455c894c90b7 0x137648788ad1b8a 0x14cc0c9842d1bbd 0x216c14188e305f6))) (q (q (w 0x243c26e80df054a 0x138406b88f10532 0x241c065863b11fa 0x253648e8b5d0cda) (w 0x1040c989b90cc5 0xa146d282fb033a 0xa9400a885b0506 0x253411e88ad01be)) (q (w 0x32c31d88fd09c2 0x35c478829904a2 0x24745ae866d120e 0x10615d88fc802b) (w 0xa4c26e84df09c2 0x21448388ad048a 0x28cc31e866d1182 0x23c400a8897142e)))) (q (q (q (w 0x56065891d01ae 0x1c4415b8117064d 0x1bec2ef85e10e0a 0xa4c0d38a610df2) (w 0x21144568ca1048a 0x2304180890f10f2 0x11741d08d5681af 0x32dc0d78b21174a)) (q (w 0x37c3ef8283130e 0x28cc4b7850901ae 0xa9c16486470196 0x5446089d3112e) (w 0x11141d280fa8743 0x129447180c105ee 0xa9c2748bf30932 0x225c6d083a111e2))) (q (q (w 0x5432388c113a6 0x15e02b804c85ef 0x32c6d082f711fa 0x23044e98897054e) (w 0x35c55c897085ef 0xe8447882f71942 0x5446082c90196 0xef44c3896e81af)) (q (w 0xa9406f8511196e 0x1f241568c5285ef 0x23f450b84e90ffe 0x23c41528da100ae) (w 0x5432380d705ee 0x2ea448340578196 0x32c17b88f100ae 0x15e06b80150c8e))))) (q (q (q (q (w 0x121c08c83331289 0x32ac12f43a18912 0x64c14c8c7689bb 0x35c00a8057112e) (w 0xa4c11e8b44802b 0x251664b8c9c80af 0x35c2dd864115ed 0x54065890f115a)) (q (w 0x35e72182ee802b 0xc941f4816b1779 0x318c3478a19064e 0x1f0c5868ab50d22) (w 0x69c149864f0f7e 0xa4c37b42ef8a66 0x1bde3208db087d3 0x25360d3828f18d1))) (q (q (w 0x2a524b8c63f11f9 0x2fcc37b49879aa6 0x23c4274843b0932 0x243c07588fd130e) (w 0x540658cd3123a 0x114c291880a8def 0x203c3e58747156a 0x23041808971083a)) (q (w 0x148e469890f06ce 0x148c26f84e90081 0x148e06f89888083 0x148c47886410081) (w 0x32c1528635123a 0x2bdc5b04041802a 0x234c48780411b9a 0x5429188f10686)))) (q (q (q (w 0x119c56240418196 0x23c413588d30082 0x10606580150a46 0x28a2291c0c1044d) (w 0x2452405c0cb0ffe 0x1f2c55a88730dee 0x3ac47e84e91016 0x10456e8a5b02ae)) (q (w 0x32c4878367088e 0x2b2a37bc01511a6 0x2a5400a8ca3008a 0x23c44198add130e) (w 0x285a020c0410dee 0x11407286f78eb6 0x1d6e07d806481cb 0x202e00a804101c9))) (q (q (w 0x5446988cf0c39 0x22b4065890f034e 0x10640588970082 0xea620e83a9101d) (w 0xc143318c4111e1 0x17445687b9132e 0x129452987bf0df6 0x13447e8417121e)) (q (w 0x211402088e30196 0x202e4048879123a 0x31c47884e91c21 0x202c17d8283179a) (w 0x1d1c02e88ad054a 0x202452987bf0df6 0x544878879108a 0x238c48e84a5082e)))))) (q (q (q (q (q (w 0x32c020804d11fa 0x114c4c087fe80bb 0x19dc478836709d2 0x230450480c701be) (w 0xbec1808dc5138e 0x105c00a88d3121e 0x238c065804d11fa 0x1ffe02e88970082)) (q (w 0x2a4405c4fb1529 0x12945f988c10632 0x23f423188f10a22 0x234c02088e3009a) (w 0x19dc62080cb002a 0x17444b891d1412 0x104471846311e2 0x16a202ec01511a6))) (q (q (w 0x1f241b182dd13c2 0x2cbc7038059036e 0x202448a8af7092e 0xd8e4878879108a) (w 0x271471c81a90f71 0x6a42f086a88353 0x31c32088c11c72 0x137c27584ed08b2)) (q (w 0x23c443c88451012 0x22b41b1890f08c6 0x247425287ff00ba 0x238c02688fd082e) (w 0x32c00a88d30082 0x2fcc32088c08353 0x17445683630352 0x105c00a88d30ffe)))) (q (q (q (w 0x23f4471891d094a 0x1760658041009a 0x1145af81311b49 0x334a0d4c0df054a) (w 0x234c52380cb002a 0x17402088e3002a 0x1062848a36802b 0x332a02ec6771739)) (q (w 0xc1c44240cb9a1e 0x197c5b78e1486c7 0x1e8673387a08b53 0x1e200bc0170229) (w 0x2ec03c40b98172 0x38607080788177 0x1e2087c10f00f1 0x132c1274079817a))) (q (q (w 0x45600c8cbe817b 0x19aa127c5330edd 0x191c5b3466b851a 0x1ffe11e89ea8edf) (w 0x35a065c6470195 0x20bc0d440d7851a 0x20261358aa48353 0x38da1d0c0210741)) (q (w 0xde43ba48338526 0x1a942e48b0e8eeb 0x8d452c812102d2 0x152c0c6834691a7) (w 0x10b24b8c67f0a9a 0x96a216c6210c4a 0x2b5a4c0c2430162 0xac32f49879c02))))) (q (q (q (q (w 0x2302015c4df08aa 0xc243304455810e 0x2ca24f0c5d71373 0x6543ca49eb8616) (w 0x2ff23cac5af05aa 0x137c1af4a2983ae 0x3744f7435f9172 0x82435240dd89fa)) (q (w 0x1d5c25c4a4787d6 0x10b41c344b98d4a 0x2cc3984387831a 0x16cc4c0854f0d2e) (w 0x1bc44b681930532 0x21644128b0d145a 0x22f446085330fd2 0x16a2216c8b5070a))) (q (q (w 0x10b43e5469789c2 0x142404a88b90d2e 0x10b60fd804c812b 0x22723abc463116d) (w 0x1674643824f0546 0x18da2e6c8bf0b9a 0x11842bb88bb0ce2 0x29fc19f46379b62)) (q (w 0xa9c31b88c50022 0x14cc135817d110e 0x118c45984e9082e 0x22f445a804d1172) (w 0x23140ab860e867f 0x2274152886f1b62 0x22dc23188b3067e 0x221a19fc8bd116a)))) (q (q (q (w 0x6a445d8085012a 0x6a204ac01102ae 0x36c456e886f0ce2 0x22741528095118a) (w 0x221a04ac33f117a 0x19c44628a1704ba 0x20941bf88c10022 0x22f429987e910b2)) (q (w 0x23042bb88b2867f 0x221c1bf8a3308da 0xcfc45d84e102fa 0x105c45e8533012a) (w 0x25602688b51172 0x18e446085cd1179 0x22fa19fc66d0c66 0x3f4357437f8c72))) (q (q (w 0x12241dc873500aa 0x145420e8369090e 0x167430288b707f6 0x8d432e892b0b5e) (w 0x2fec1b08c851b26 0x2ad438c8afd1ca6 0x1a5c3e587c90f9a 0x174c3f48859104a)) (q (w 0xcfc45d84e11182 0xcfe45e8db1118a 0xcfc1b4c63b1171 0xcfe45e8db1118a) (w 0x33243df84df15cd 0x168429984990c96 0x115c26f8b368a2b 0x2bcc3b1899706c2))))))) (q (q (q (q (q (q (w 0x145421d83430a96 0x18fc45f86a70b42 0x4446288bd0a66 0x101228ac095067e) (w 0x69c7178b230526 0x2c8a202c8bd113a 0xd8450c89530f9a 0x69c20280c708b6)) (q (w 0x9d22e6c8bd113a 0x1ddc14587011c5e 0x31c3388a190c66 0x115c22c88bb06c2) (w 0x69c2e684df09c2 0x145445c833f117a 0xe8412f4457913a 0x9043788c1f0e2e))) (q (q (w 0x1ee42da86250486 0x32cc14c8a250f7e 0x221c6e08e011c62 0x22ec24f8859104a) (w 0x210c04285cd918a 0x183e46288bb09c2 0x183c31bc67115b9 0x22f428a88b908ae)) (q (w 0x1b9a22bc33f0022 0x2d6c56f89eb0562 0x145627187bf0f96 0x1bc460f8ac304bd) (w 0x32cc14c85b50a2a 0x20944438dc11c02 0x7ec42187e910b2 0x19c445d8011118a)))) (q (q (q (w 0x25422b88b715ba 0x36da28ac33f117a 0x22e42e682a312de 0x4446288430a2a) (w 0x2b7433888bb09c6 0x115c45b833f117a 0x173622b8a3d0a2b 0x2864202c44d0809)) (q (w 0x138c0d385cd156a 0x227422b88b7117a 0x1124202444d8a2a 0x22740d38ab51432) (w 0x203c1af4405917a 0x115c45b8e2f1646 0x22ec33880950a2a 0x153a19fc33f089a))) (q (q (w 0x221c6e0894d0726 0x1ddc07289f70db6 0x22cc1b38a690ee2 0x14cc20287cb067e) (w 0x145444e8457116e 0x208a04ac8bd012a 0x2fdc330433f8932 0x35c0ce85690b96)) (q (w 0x2164412889d1c5e 0xd7e44380950fd2 0x27320cdc3790335 0x34541af439389de) (w 0xd7e45d8579118a 0x23141bfca8506fd 0x15c44608887196a 0xd7c2ba88b3069a))))) (q (q (q (q (w 0x2a1445f435f812a 0xdfc46044058c7e 0x22e21bfc0950606 0xdfc46284a5080a) (w 0x22cc18188c1069a 0xd7c6d180951176 0xda4665435f812a 0x10941af85090936)) (q (w 0x20bc4d388b686bf 0x1e344cb8abd113a 0x13941c28095177e 0xcaa1bfc8bb0baa) (w 0x8d444e8e2f0526 0x145c23388b7105e 0x2022202c8bb012a 0x1bdc44e89690526))) (q (q (w 0x119c20288b7105e 0x22d404a8385008a 0x22da202c8bb06be 0x331c066819d12ee) (w 0x25452c87110df6 0x206c0d184b8819b 0x1c3437d8997198e 0x68c55d44498e22)) (q (w 0x143c16a869b1262 0x2094224832b064a 0x8d432387e910b2 0x2bfc510444986be) (w 0x11241fdc3fb0baa 0x22747178235019a 0x368c152888712d2 0x19dc04a87b70516)))) (q (q (q (w 0x101445985750c5e 0x3362fb88bb012a 0x12c425083691189 0x231424e8368880b) (w 0x22ec20280cd095e 0x37042d08412819b 0x23147008e0b1bc2 0x22e431f8343117e)) (q (w 0x22ec00888c5093e 0x25406688c11cc6 0xd7c45a84990876 0xda631c88c4819b) (w 0x39a202ccb51189 0x33418188c10c72 0x23044438405012a 0x33604a80cd0606))) (q (q (w 0x332073cdf50aa5 0x3361af88b516fa 0x1940b9866d1bad 0x7e407d879901b6) (w 0x148c64f804501ee 0xa8c3db8add0182 0x22fa1afc09502e7 0x104e31c8e2f153e)) (q (w 0xd7c224cda301c9 0x3341f4435f812a 0x113420988c4889b 0xd7c44383031182) (w 0x234a209c89d012a 0x2aec57e86910346 0x206c27087cd0fa2 0x19ac16a863b1172)))))) (q (q (q (q (q (w 0x1fa442c88251b82 0xd7c443828f12d2 0xc1c00888c1046a 0x22cc1bf8457913a) (w 0x4446084131176 0xfa61f488c486ff 0x221c44e80cd06fe 0xfec22b437f86be)) (q (w 0x230445d8e2f046a 0xdfc5ce80110cda 0x33444e83e9012a 0xd721bfc35f110e) (w 0x230445b84050cda 0x2de43db88871166 0xdfc1528add105e 0x24da1aec35f012a))) (q (q (w 0x345444e435f89be 0x23121bfc0950ae2 0xdfe1bf8011089a 0x2541bf8e63110d) (w 0x15e41ae8b9486ff 0x8621f4c44d118a 0x23142bc88bb06ba 0x2547178429089a)) (q (w 0xfa4146823d04d6 0x86451988868433 0x331c09088328433 0x265c34883150bfa) (w 0x188c68d86fb15fa 0x1efc3e087b90f86 0x20946858cfb1616 0x22cc1a680cd10b2)))) (q (q (q (w 0xa4c1ae88b50aea 0x230404a8219046a 0x9ac717850906fe 0xd3454288bf06d2) (w 0xd7445a85751166 0xdfc46080950432 0x8642ba88b3162e 0x3361ae88b5012a)) (q (w 0x22d404a882f0ead 0x22cc066889d06ba 0xd7615287b68433 0x254066889d0432) (w 0x3363368b9c812b 0x230a10cc5471985 0x1e221b4c0951b5e 0x13b4349437f85b2))) (q (q (w 0xfee4cc880e87d3 0x2642202c3070035 0x8f418a44138bbe 0x2abc140444d8522) (w 0x28bc2ef822c8503 0x115e1eb8358845b 0x12e64708cf711f5 0x101e2b984070c29)) (q (w 0x285c33881311419 0x32b2287c5a11b9a 0x30456e80fb0ce2 0x234428788e10a2b) (w 0x2ddc5b5886f008a 0xa7c14982991bb2 0x143e1458dcd0b42 0x285c338813118fd))))) (q (q (q (q (w 0x11446b851511ce 0x37645bb889b10de 0x143c14f82930532 0x2342287c28b1b9a) (w 0x168447045178b42 0x17362d088ee8a8f 0x16dc43a8a291219 0x11942a3460f8b42)) (q (w 0x1a5e2d089048d27 0x1a5a373c46b0b99 0x16dc24946f789c6 0x2e2c07047578b42) (w 0x32404a47998b4e 0x208e2d0890c9013 0x2a444c180e30f31 0x213c3ccc57306f2))) (q (q (w 0x15cc2d385669067 0x1a5a4b6c0db109e 0x28442f7497788d2 0x25b41bb837301b6) (w 0x37621bbc84f0ae6 0xd7434b864708d2 0x2ba22f7c8330b9a 0x261a4b6c671054a)) (q (w 0x14a407a84990172 0x218c61a816f0632 0x15cc14182850366 0x376420683770a1e) (w 0x191c42785ef12da 0x5945758528930f 0xb64323850f02de 0x3364007499196d6)))) (q (q (q (w 0x15cc2cd89910b4e 0x213c4b68dd9081a 0x1b8c45f49918c8e 0xafa4d3c2d90b42) (w 0x7c40fb89a7021e 0x159400786190472 0x264418e8289036a 0x37644c382a116d6)) (q (w 0x166c2f7840d12da 0xddc323884f0ae6 0xc642b641f18a2e 0x2ec558427984f2) (w 0x3c08780ad01de 0x2a4413c8289036a 0x1d3c14142798ae6 0x26ec6f0427984f2))) (q (q (w 0x1a5c50980c90f92 0x191c17d89911c02 0x2b22b6c8330b9a 0x376c24c852902be) (w 0xeb407786d70c8e 0x3c4bb840d02de 0xa2415281b51bb2 0x191c287856d0506)) (q (w 0x15cc54888330b9a 0x9e6427837704f2 0x9e405c82a10f79 0x7c442785731522) (w 0xe9c34941f18a2e 0x15cc41985cd081a 0x37646e18697109e 0x172c41985cd0a1e))))))))) (q (q (q (q (q (q (q (q (w 0x213c1b985730ace 0xa9414142798c8e 0x25b406480950632 0xdcc6b3827910ee) (w 0xddc427857303e2 0x179c2ad41f18a2e 0x213c28b81f104f3 0x191c6ec846b03e3)) (q (w 0x1a5a1bbc84f0606 0xdde1bb81f108ce 0xc64144856508b5 0x26d434b8b31012a) (w 0x1734071887716d6 0xeb642785a706ee 0xeb46ec847303e1 0xa2c5b141f18c8e))) (q (q (w 0x172c2b282850512 0x169c1bb85cd01c6 0x191c42783ad1bb2 0x1a5c27e8336875b) (w 0x169c1bb85cd03e2 0x3a0f8c3ad109e 0x15ba19bc4fb09fa 0x320c3ab427f84fe)) (q (w 0x2ed44ea8649079e 0x8bc4dd89970d22 0x18ac3d487a70f66 0x37621d6c6470a1e) (w 0x213c32383ad0ae2 0x8040da83170ad2 0x2a2a0f8c2fb03e2 0xdf40f8800f02ca)))) (q (q (q (w 0x137c54541f19256 0x18ac3d389970cc6 0xa0c14586471bb2 0xeb641781f101c6) (w 0x204c2adc0df0511 0x7c449583ad0acb 0x7c42b2892a875b 0x397c3c485468acb)) (q (w 0x43c05686430176 0x2dac16c83011bc2 0x18ac3d489bb0a22 0xa0c14586471bb2) (w 0xc741d6882f01c6 0xdec0f8856501c6 0xddc2e6410f9256 0x190c179410f821e))) (q (q (w 0x1734613851683e3 0xbce427846908e6 0x2b421bbc50f0c55 0xeb623585cd09fa) (w 0x173428b83550b4d 0x213c234847305e6 0x44c6c685cc85e7 0x1a5c31483ad08d6)) (q (w 0x141472f411385e6 0x1194407854706ab 0x44c28b8c270b9a 0x1bc10980d716d6) (w 0x1a5c4b5884f0402 0x2ddc52484df05e6 0x33c433085cb0c8e 0x14142a3406f821e))))) (q (q (q (q (w 0x309c5b5851708e2 0x5342e68e5f0ffe 0x1d5c4f584ed100e 0xa542da884f00de) (w 0x29244ea82f30d2e 0x19842e5864716ee 0x1d5a037c10f19e2 0x2754037806700d2)) (q (w 0x36e40878cf10b6a 0x1be087864716ee 0x33c4037822f1c3d 0x191c0878b77052a) (w 0x1bc5058dd880df 0x397a089c647109e 0x2fdc04a881b0c86 0x18d41538b6b0192))) (q (q (w 0x1a5c0878b770ae2 0x376442781130ce2 0x252037c64700de 0x1bc411410f8c86) (w 0xbce2558b588227 0x44c0ba896b0c1d 0x151a1d6c06f1626 0x1ca282c69708da)) (q (w 0x18dc34b40738326 0x1bda2b2c84f08ce 0x2daa2b3c84f0ce2 0x1dc438d823d142e) (w 0x119c34b867114d2 0x1bc589884f083a 0x15945bb811306ce 0xa431745698c8e)))) (q (q (q (w 0x198c34b856701d6 0x1bc026859b01a6 0x1f2c55a8a688acf 0x15a472f8cf10ace) (w 0x191c1b3856516ee 0x1596089806f1626 0x43a014c02901d5 0x56405440eb8192)) (q (w 0x24ac02280f907e6 0xe1454a82a501be 0x24aa054c5650b9a 0x64c4ce410f92ae) (w 0x191c0548b771626 0x25322b2c2d900de 0x2bc4e189730716 0x151c42f84410de6))) (q (q (w 0x15941a1834d0a92 0x191c0548b771626 0x14121c5c11300de 0x2dac50b80e50ce2) (w 0x2a41c2884f0716 0x2a5408789288153 0xe14037829b16d6 0x43e32380a91bb2)) (q (w 0x37621c5c2a11939 0x141632380a90dce 0x7622a4c30b1905 0x1a5c27984f5152a) (w 0x193c25584b11cbe 0x16d43ab804705ba 0x1ea44dd8505088e 0x1ebc4a9841302ea)))))) (q (q (q (q (q (w 0x265c688806f1626 0x104e08986470f4e 0x198c5b584ed06a9 0x19c036830b0036) (w 0x1e9c4f48413132e 0x151c239869712d6 0x191c0548dd908e2 0x387c0878b7680db)) (q (w 0x11c42a3806d0c56 0x191c0548dd90a0a 0x2a627e8a8a80db 0x2b5a087c64706ed) (w 0x1d5a1aac2dd0962 0x16d43ed86ff0d0e 0x265c68887a91376 0xdde089810f0f4e))) (q (q (w 0x43c323850f045d 0x104c18081f08827 0xb7432784ab1cbe 0x191c08787a91376) (w 0xcac2e5894683e3 0xeb418588070cc2 0x191c28781f1045a 0x44c0378b130b36)) (q (w 0x265c3d789530f52 0x43c3d986910f4e 0x213c1bb8697081a 0xeb20f8c06d0a2e) (w 0x8b472f83e90fae 0x254c4cb81f1000a 0x1ea43d787a71376 0x1bc5898647021e)))) (q (q (q (w 0x2dda002c6290226 0x28ca037c5771a2a 0x1b428b884f0aee 0x43e32380051bb2) (w 0xc1c087805716d5 0x168443a884112d6 0x145c0028dd900de 0x1b6323884f00da)) (q (w 0x32ca037ccb31111 0x216c446410f80da 0x33444488893148a 0x11428a806f021e) (w 0x2de443786711626 0x1be03682a515ba 0x1b40728cb31109 0x32cc3fd406f80de))) (q (q (w 0x1bc43781f1854e 0xcfc325406f80da 0xcfe4fb89bb0a96 0xae40b6804f02fd) (w 0x252c36586df056e 0xca43528931022e 0xc0411a89eb0baa 0x1a4461f8e010746)) (q (w 0x1ee43e189970e06 0x274c4468851103a 0x343c28480951ade 0x25406785ab0192) (w 0x20bc295417f9ade 0xddc3d6888486ef 0xdde3e18691112e 0x27a41bb8be11131))))) (q (q (q (q (w 0x66c69043778f7e 0xddc68743a3911e 0xbf21bbc8970b56 0x8fc14343ad834e) (w 0x104e6cb8d18850f 0x224c44282930025 0x1bc460a88368027 0x33c52187bf1376)) (q (w 0x5404a89691c5e 0x19046e644b18516 0xc1c62889388a0b 0x145e282850f847a) (w 0x19042a3ca9f1129 0xa2c0f8851706c6 0x345400a84b10a0a 0x34920f8c5790c6a))) (q (q (w 0x7c428bcd970c82 0x15e431a8d150962 0x12c6287854683e3 0x12c22a3ccb51109) (w 0xa4c18386411b9a 0x20bc00a85170a8e 0xdda0f8c1f10af6 0x7c404a80cf13a6)) (q (w 0xdde4ea8e6083e3 0x38bc54f86391ad1 0x540f881570c7a 0xc541bb893c83e3) (w 0x22c41228985165a 0x265c521884d1102 0x1c3437d89bb0e0a 0xdde19287110e1e)))) (q (q (q (w 0x11d64c280c708e9 0x275461f88071839 0x1bec38887cb0656 0xb1c426888108ea) (w 0x14241bb82c9166a 0x5411a8e2f088e 0xdde41780950cda 0xca43118117056d)) (q (w 0x2c3438186910a96 0x1ee43e185d50bae 0x16ac1a68ae10f7e 0x22c445082351486) (w 0x227c59a88551042 0x5428483770526 0x38bc022866d012a 0x7c450b82a7105e))) (q (q (w 0x7c42bd8a3286ef 0x1fba1bbc37708eb 0x21d442082350526 0xc1c5e7864111f6) (w 0x192c3dc89970a12 0x301c2c384368963 0x227c320815c8a8f 0x192c3df8b0d0962)) (q (w 0x23ea0aec5ab0c86 0x396454f84b18c82 0x576321815d094a 0x2284183864107cd) (w 0x20bc1bb801502ba 0x20bc3208d8f08ea 0x285c336837708ea 0x1324079415d83e2))))))) (q (q (q (q (q (q (w 0x57466b89290a3e 0x3ce0f88a171466 0x1da40aec33f0f91 0x2474671891883e3) (w 0xf9e320891886ef 0x2f8223ac6411129 0x18622b2c7010f66 0x27f2110c2211a2e)) (q (w 0x28522b3c5d509d6 0x1eea2b4c81f156e 0x15b61f486a5140e 0x25722c3c3490a9d) (w 0x36fc02b45cd869a 0x20f443888011152 0x183e4aa89128bdf 0x18d2248c2a30921))) (q (q (w 0x15d457b46878052 0xa9c07d8c2c8d27 0x1b2e2e7801481f7 0x12321c7c38f11a1) (w 0x1cd433f83b90202 0xfa424986af1262 0x188443a88051082 0xfa424946e78a6e)) (q (w 0x154c0c886e70956 0x2c3c1fe838f0a96 0x2c3457e89970e2e 0x23443df87c10f72) (w 0xb0464f4191922a 0x22540c8864d0972 0x23ec65a85d50bae 0x173c6e689151232)))) (q (q (q (w 0x35a20c8c0150d26 0x11b447081fb0c86 0xe3e0c8869311a2 0xa46b880f31989) (w 0x1a4c48a838f120a 0x64636581910b8a 0x306a0f2c2c303c9 0x1f3c455815708c2)) (q (w 0x21d447d88ef09d2 0x18ec2e78841100a 0xe3e00a8d710322 0x3cc41787531835) (w 0x9440c8863b071e 0xe3e57b85751ae2 0x285c336846d1835 0x15d400a85cf11a2))) (q (q (w 0xe3c615819115ee 0x173c47d438f9ae2 0x18f46b443fd91fa 0xa640c981ba8973) (w 0x3ec4178c2b16ca 0x35c436588ef01e6 0x18843128417083a 0xff457b8575008a)) (q (w 0x234a0ddc1910c76 0x19ac57e869105aa 0x22ac6ea87cd0fa2 0x21d4402884116ca) (w 0xa640c98509046a 0x142407d84b88d27 0xe3c0c88575008a 0x30aa0ddcaf70376))))) (q (q (q (q (w 0x18f404a8b87054e 0x3cc31988ef09d2 0x15d40dd89050cda 0x2bdc0c8863b07fa) (w 0x1a4c61541918d96 0x173c31a82a5054e 0x15e460d85d50bae 0x30aa0ddc63b0322)) (q (w 0x246465a81911466 0x64600a85cf0376 0x2520ddc4570881 0x196450b438f8c7a) (w 0x20c03f850687fb 0x12e6320809488af 0x2622349c671142d 0x3a621d843f01d2))) (q (q (w 0x1b2e11c80630f39 0x15c456446e78442 0x1bc426e8c1e8def 0x1efc2db82430482) (w 0xb645298cb3144a 0x236226ec1930532 0x13a45f947038ef6 0x50467b474f894a)) (q (w 0x23f427089068283 0x238c5a388e08ea7 0x399c1a588f88eaf 0x1d4e062875309c2) (w 0x33ec21b809b0cfd 0xf0c1a483b88ed3 0x524498871d0ed2 0x197c33182b10baa)))) (q (q (q (w 0x1ee44cb87bf0e82 0x52624485ab0c96 0xee60a387b90e2e 0xd2c2d58d610c95) (w 0x1dee1a589008787 0x1eee5728b1109d2 0x252099cabf0265 0x244c24a813305ee)) (q (w 0xce467287688267 0x1cdc201834f0782 0x2c3c2eb86a51262 0x1d0457e87171536) (w 0xf0c3df87c10f72 0x20f427684eb0b56 0x358447c880110e2 0xe143dd81330696))) (q (q (w 0x137c5c9804d0a12 0x16d452784508267 0x178418489f285ef 0x4cc00a43398cba) (w 0x2546648c528267 0x6421e0c91d17e6 0x2541e084518c82 0x23f448e84a517e6)) (q (w 0xf0a1e0cb93009a 0x21c441e85ab0772 0x33946b088f91002 0x2e4c2e7860f0ba6) (w 0x129c07e85fa8773 0x1cdc39c86a50d36 0x16b42d783db0806 0x8d454d83390c0a)))))) (q (q (q (q (q (w 0x220448089131b16 0x2bf41e18811109a 0x1f3455a89bb0e32 0xee432f87cb0f92) (w 0x1345c981330782 0x3f66d18509070a 0x182099ce691a15 0x4dc03240fd81fa)) (q (w 0x274c45c43b983f2 0x17440e843c1911e 0x1a04199887b0b2a 0x14d4350869d0dca) (w 0x14e41258a9c8787 0x1ce61648ad68b5b 0x1da63ef87f31799 0x1ed23ddc4ab15ad))) (q (q (w 0x18fc03647d79402 0x212440689328fdf 0x208e23288e88fe7 0x20ce0328d2913d9) (w 0x192c16e85b50d41 0x12a435048378c9e 0x10fa350c8370956 0x37fc6c5483780f2)) (q (w 0x216e0608860909f 0x19ec2b7485f88ca 0x2174436837901ba 0x304430847108de) (w 0x37cc42f886503ba 0x23404481c7033a 0x18ac6218ad681bb 0x9144348881061a)))) (q (q (q (w 0x190442c863f0c72 0x18ac4ee860c8cf7 0x99c160867a90e3 0x37cc608818701ba) (w 0x11ac3ef886481bb 0x350a33dc57310ba 0x15bc22d80e381c6 0x217c113487586f2)) (q (w 0x19ec2bf887510ca 0x3740ce818710aa 0x270c6f981c71822 0x224314862b0f5e) (w 0x18e444040dd811a 0x37cc51687910b16 0x37443e857110f2 0xc1c53c88548b17))) (q (q (w 0x193419581870582 0x28b44dd86911822 0x181c3c8878f0f2e 0x162c31c88810b56) (w 0x37443e857110f2 0x376046808b011e 0x343c2c5c64110b1 0x16ac303878f1376)) (q (w 0x234047857110f2 0x19ec14f887c8cf7 0x37631c888101ba 0x21f414e868d1531) (w 0x1a360ce8ac88cf7 0x1e5e3d789c3038e 0x2bf46248383038d 0x2243888713145a))))) (q (q (q (q (w 0x30421c1c0dd011a 0x2f9a389c62b1316 0x18fc2cc83d10682 0x37456443418bca) (w 0x23404481c287a3 0x1f5c2c548758326 0xf440ce88750daa 0x32343c843d190a2)) (q (w 0x21441e888790b56 0x16ac30386391102 0x23404783d110f2 0x162a1e8c6391102) (w 0x22041c1860d0592 0xe5c18188790c72 0x190c434438381ba 0x26ec521808710b2))) (q (q (w 0x21e42d586070f1e 0x23c1c1886d1cc6 0x18e41e88881011a 0x3743cb8be08707) (w 0xe0c43e829f0112 0xdbc43c40dd811a 0x2f843d78afd01ba 0x18e4440808d011e)) (q (w 0x2b6206ec38310fa 0xb04438436f80da 0x11c442d438384ce 0x1c6c136832a87a3) (w 0x21b40cd8869082e 0x1f7c430885508de 0x2194046808b0182 0x6741e8885d10be)))) (q (q (q (w 0x1ecc4e18691038e 0x14d431587a90f5e 0x124c04680890706 0x1a4023806701ba) (w 0xa7c024806b0096 0x6446cf860484db 0x2de442e886110f2 0x23c15387b70182)) (q (w 0x11c0338493011a 0x124035804b00d2 0xe0e06e826d10fa 0x23c1e8c59d0c05) (w 0x124c2fb8191011a 0x12c034804700ce 0x1e4a2c5c04900d6 0x9b6136887d0706))) (q (q (w 0xb6414c87e70c19 0x180e3ae87908707 0x19c24985a10705 0x1ac0258069008e) (w 0x37413688510092 0x124c301858a8707 0x12c034804700ce 0x9b4428804900d6)) (q (w 0x2204008887901ba 0x9b4428867b0706 0x167453e860084db 0xe5c2b888790322) (w 0x9b40c3808d011e 0x19c06e84930a6a 0x1ac0258069008e 0x6441e843838092)))))))) (q (q (q (q (q (q (w 0x33fc440801110f2 0x1b5451689f70f22 0x124c046808f1822 0x12c034804700ce) (w 0x61c1c1804900d6 0x1c4a047c0dd04da 0x21f41368187053e 0x28b46f9408f811e)) (q (w 0xa6416c860d0e22 0x118c43240dd84a2 0x1f7c42e886104db 0xa8c132886f0182) (w 0x61c0ce81a710aa 0x2340448c11038e 0x11c025808f10fe 0x19c034804900d6))) (q (q (w 0x3743888a2d10a2 0x190c09680168707 0x584053821d057e 0xe744e381830372) (w 0x215200bca7900fa 0xbec42c8017060e 0x183440c82c10592 0x374428808f0706)) (q (w 0x1da40c187de814f 0xb0453c846310ca 0xa4c42a828b011e 0xbec288826c825b) (w 0x1e243e186910652 0x21840268869025a 0x21bc42e80450a2a 0x29c145829310aa)))) (q (q (q (w 0x23404580dd10a2 0xb6430640a7811e 0x23c1a5887e81bb 0x12403580470096) (w 0x29c43c806700d2 0x4b626d839c814f 0x4b442889d300a5 0x2854347819d10aa)) (q (w 0x265c3c88ab50a66 0x21e42e98c490f1a 0x21fc05388810022 0x1ac023804b011e) (w 0x14e03380690092 0x21f2053c04501f5 0x2bec4cc80530c56 0x18e442c84930bb2))) (q (q (w 0x12c047887f0c7a 0x1a4024806b008e 0x103c428412d80ce 0x1ecc34882fb01ba) (w 0x71c0d38855033a 0x220431587af1386 0x224029887d025a 0x12c047887f011a)) (q (w 0x1a4024806b008e 0x1a44045832b00ce 0x14c43e862b0f66 0x14c43e829f011a) (w 0x12614687fe808f 0x23fa025c56b11e9 0x2242029c8fd0022 0x91c27b40679356))))) (q (q (q (q (w 0x1ae233883880d3 0x18f43e68afb1049 0x174c50a884d12a6 0x20d2044c0350696) (w 0x197c04a84e10c86 0x157c4a987cd15f6 0x22e2998035006e 0x20d4410802d1b41)) (q (w 0x2dbc38a827709be 0x1c043e68641104a 0xd4019877712a6 0x210450c80110aaa) (w 0x19c441c808b0bb2 0xdc40e8089108a 0x1b6c6af402d806a 0xc401b8a190eee))) (q (q (w 0x2122016c02d006a 0xd401b8a31053e 0xb601680899092 0x20740168a170111) (w 0x5d43bb86db1abe 0xb629980350062 0x22665a8a331039 0x2134044857501e5)) (q (w 0x20f4338866d108a 0x17dc33b8089805a 0x2361bc87728117 0x294c3df8a2d1abd) (w 0x20e401a8031093e 0x18fc089408f8112 0x207404788351966 0x2114016883d1cc6)))) (q (q (q (w 0x1d22045c84d0116 0x2084149881b12b6 0x20f401a8031105e 0x21140448839005a) (w 0x20d2044c08b0022 0x22604580890c76 0x207411e828f00e5 0xcc4178a171042)) (q (w 0x20f404480350062 0x118c4164073805a 0x1aa044c0731062 0xb441e88450606) (w 0x5ca035c0731062 0x32d440e80e50c82 0x1ac2fb884d0b8a 0xe14044802d107a))) (q (q (w 0x2dbc25c88408117 0x23e4cb806b152e 0xa940ab808b0d0d 0x7ec40e861d1042) (w 0x24fc04784e9106a 0x2242338839006a 0x2082045c0731062 0xa4c0c3881d0a46)) (q (w 0x1b4c3a481c30532 0x22403582350116 0x20a2035c0350062 0xb441e806b06ba) (w 0x96421884b68113 0x13a40918d01079e 0x8f414682d90092 0x1f4c6ce8a531272)))))) (q (q (q (w 0x1bb438687b90066 0x12602383071062 0x21340248da31039 0x15d403985090af2) (w 0xb441e806b1052 0xb2a024c0891042 0x8f414682730df6 0x12441c8da3103a)) (q (w 0xd401980891042 0x1cc418802d107a 0x2082024c06b1052 0x32d440e8da11542) (w 0x1edc181828b108a 0xd40198579109a 0x20f403588290aea 0x226024893f005a))) (q (q (w 0x18941398d151041 0xcc01b84e308a6 0x15d40398831006a 0x20e40248745127e) (w 0x20f43db828b0112 0xde0358829005a 0x2a82024c4711051 0xd43d3893f0066)) (q (w 0x9fc4d9845e80d7 0x1d241be88450b4e 0xbec18b8319001e 0xb441e80350062) (w 0x270c3d389970a22 0x1ae03588210f5e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8053252101),(2,128651250049133),(3,17613853160288775911932482322849480708),(4,139101912670389),(5,968378385838825631),(6,1387139475112747028),(7,13825851550),(8,16980582641),(9,1080990366621401140),(10,16712073328),(11,75264118629071868363464885),(13,1039907416395973706229714305028),(14,22972025709544264563818502),(19,573054283329604450542084096788622836023300),(20,1062977620265361621),(21,14094352926437996282007),(22,843783),(23,59485042092702756794626568668030484484),(27,2039815),(28,1396182411851030583),(29,8519585092187681096911793265180676),(30,1711436585058926669),(31,1053952271551668296),(32,1080981565830078559),(33,17717329929),(34,1638537),(35,17),(36,109959283646471),(37,1135026967227105375),(38,136904634491092),(41,1139530560546144346),(42,15089778950057228369924),(43,37781219506949419331272708),(44,563010432735363132),(45,1711436583582212125),(46,9298280541413728583881),(48,1135044011402985653),(50,13691617436),(51,1008923976355536948),(52,14647012062340782800900),(53,13909813408313370935303),(54,15704498285),(55,9187564044874708656182),(56,14942214005766452543494),(58,210030746722351),(59,120960574890179),(60,959373385405841557),(61,139102516510868),(62,1121499673590669460),(64,1035944475950522470),(66,9187487473233871429813),(67,1711436585461620827),(70,127558852731081),(72,23958855736),(73,117110606307492),(74,16711630906),(75,115460902095188253676888118),(79,1243039682212888597),(82,1042379669033146972872030986309),(83,1121519466813391029),(84,123709488029855),(85,195721459228725),(86,873787398487720084),(90,6896702635951683641015367725449234),(91,1243039678521843730),(92,106664775925909),(93,117111008805013),(94,9335137992517187444937),(97,123709353795741),(98,1135039062929571936),(100,15033860155),(101,114856217959600177449631837),(102,1139547610426384585),(103,1135039059976421500),(104,1252047977422446610),(105,210013231177783),(106,106663500832919),(107,309503750200929655257085034500),(108,118210520432791),(112,968380584794800279),(113,8818602140153620652183),(114,1121513418626875573),(115,107603585271028051312738372),(116,8486493184036211065017),(117,136904231837876),(118,37780961243507046200950788),(120,1053968770064572488),(121,1121528263711842504),(125,1121519466813235336),(126,9298280541412453327029),(127,1333126516355489800),(130,11584834534455803854867),(134,15032868917),(135,15704498229),(136,123159665246293),(138,8892375605648368885942),(139,29017097570010325495971846),(142,37783396483962196598063108),(144,1441185969377509405),(149,1441220604396503085),(151,210014103625815),(152,9187487473233670086792),(153,8855274924975223193692),(154,9445818463005819003055),(156,1135039062929227830),(159,954873084380127286),(160,1724947384008138837),(163,37782916783066031587999818),(164,31606366857680927796083677327327200708731223457796),(165,7018411948854286449054533474811925),(168,76169189635233168191111224),(169,63140865311457343957919810942190796804),(170,100616455331999),(171,139104932864183),(173,17780270328602092265278209970992627716),(174,1724995763660750946),(180,435580206971835991750816982075888315187204),(182,1297089471455674396),(185,9187518997331751395509),(187,1053959968132874302),(189,963880283500650548),(190,441404446032191541),(191,9298280541412587421876),(192,933444572722413705096765423620),(199,563012082137022524),(200,136905305702511),(204,11544076450),(205,1040455223679312073),(212,9187487473235616399543),(214,732949363068074820290539274248),(216,104465886920853),(219,563010433809350718),(220,126455515504802),(221,995412629060599956),(233,6369414459848786694579663816376346),(234,1058459173606678686),(235,229256563843149),(236,1720503715952509022),(238,1058472920455176358),(239,1441185969377484837),(241,136905372541111),(242,18740527172058169481756708),(243,1039907414219230883934222991364),(245,508967237542551611),(247,233653402034221),(248,594281949503891597112048894007),(253,136903896244405),(254,1135028614817333413),(255,954865387798429759),(257,4464382312605236477972),(258,11806479219254102523949),(259,1720537789134921764),(261,1342104577746755623),(263,227055661441083),(264,14315177848892333588552),(268,762600988545306953025147281458),(269,127558852419759),(271,9298280541413258485941),(272,72846562344937564434727083),(275,100617461989524),(276,242661032893111665791353634836),(278,1720571877149917263),(279,1697925783156621341),(281,544994384287301682),(284,11879694508),(285,1116991672023973949),(295,508967238280994871),(297,8458074322074875739739718055673860),(298,1042375135155454510495603130421),(302,309514631529439382345565126660),(311,64684172618651991707910194),(316,132506654990537),(317,14094366441084967092286),(319,8781690619464139595927),(320,1044962119492493478),(323,272377942098610451025874083893),(331,1121524415822520373),(340,9150544430646875824292),(342,1878102211830980715),(344,25636356143),(349,1049465171914481850),(354,14499483149046451929092),(359,107603253337730461379420212),(360,1711436585461309485),(367,208915598319661),(371,1878054926387961875),(373,139101912670395),(375,170158299238536498016869720514559618367492),(377,1711436583984865309),(378,76171477274750966666559556),(379,563003835665784909),(380,208915598581789),(382,3615931166055868063782),(383,11806353088777319522335),(385,136905372786913),(386,4612095893827939188789),(394,14094708618988599263263),(397,1135024768069632083),(398,1040435979809480854),(399,544992183921860658),(411,123710025162926),(412,843823),(413,128451984265228652957433923),(415,1878118150991347810),(416,72846488553457669969060010),(418,195717969240100),(419,7971157823259966379557825250639876),(421,8389533799),(424,11953868503918762827842),(426,563016480384811037),(428,112163609419970),(429,231454446280772),(430,136904701452471),(431,127008023060575),(433,100067638239284),(434,463924643997802569),(436,123159530913850),(437,1896069324696117301),(438,1486240109874995269),(439,1053911040402358328),(440,12027736550504854519879),(442,123709488226505),(443,13356577748428912558122),(447,1711436583985127477),(448,1035941177416278210),(451,1878047777616207907),(452,120960574849045),(453,117110606323893),(454,231452701007907),(455,16980582458),(457,210014304919631),(458,195719647174733),(462,1121500773102297254),(464,31606021167544139204145519899826778643484100395014),(465,571996308160109676049000472628),(467,8560329698827103183043),(468,463920795237204018),(469,139103322153141),(470,3800470677031586562103),(475,9335137998564702724284),(476,112162870960277),(478,927846539149631651),(479,14094348402495188680798),(480,1080983769820069978),(481,270890882529158414176164976298085683268927740102885380),(490,1860104847563882551),(496,1080992565509472308),(499,138551015473258),(500,25636331551),(502,9445818463006825767088),(503,2285845),(506,1044962120968954014),(508,1135009372893577279),(509,207264049455166),(510,1139547609218228405),(511,208915598811181),(513,12396644407632502292552),(514,1039907416395942181032322711556),(515,77380144857966264375173321),(520,9298122893429356421191),(521,9298240003516235415676),(524,13577938677306045087852),(529,14647124667723489001476),(532,616563962963207331043430817842),(533,7464758664006427670311952148135984),(534,136904634491061),(540,990909029500231852),(545,8120655925),(548,1121523315103940789),(550,14094708654722727190559),(551,8634112172064418480166),(552,136905305317487),(554,114856808138283408859815994),(555,122610177982639),(570,102816417660980),(571,108206240363843358571290675),(584,9187302806953357303911),(586,1135039062929227900),(587,1720507014756220990),(600,119859317653594),(603,1947341606001797778061369811271684),(604,16712032314),(609,1053968770869878868),(611,1035945570160394325),(614,136904701567177),(615,139103322218668),(616,139103053717676),(618,1711436584387567645),(619,1711436585058967643),(622,37782326446701830725484548),(627,63140865341173042835425738520096980996),(633,1947346557762028715567063146561542),(642,138554572759149),(645,4612122919822206402616),(647,7932662961025914953781),(648,118210252169397),(651,1135039060043546748),(656,37782326334113491792052244),(657,117110270763172),(658,9482639880913205764232),(661,1135039062929211444),(663,1135030265761988729),(670,1080981572541161584),(671,196819964190755),(672,68010010358603125854814358),(673,208922041360492),(675,59157542287310640247432157202674688068),(676,1720550983542964255),(683,1657386792527831117),(684,38094489930212815589380876501730095968543244861444),(685,118210252169382),(686,954862085438341181),(689,126456320278591),(690,2547833),(691,544997683426353208),(692,508963388849315878),(694,117582129751930192332455942),(700,139104932921569),(707,1603335349118459940),(711,68010010345082981123899542),(719,563012083009699888),(723,132507192058014),(724,1720507014487425118),(726,227054654545955),(729,1603343595455750197),(733,7382818871),(734,132507057873052),(735,3416427),(736,139104396091548),(739,563012083211141179),(740,14315182367881767813124),(742,1603340848153141321),(756,113950556639594323089522750),(759,1035927978242785333),(760,195720250826797),(761,62129588224062),(765,12765570287955625025562),(766,1657386792527847503),(772,1720477324317409332),(775,1135039062928752751),(776,1117024657037189227),(777,77379849651506592546889925),(782,170427993727014),(787,237501088940082),(790,8265123229802445840438),(792,1153058409375260853),(795,136905372737719),(809,14021128878653820608619),(812,9482766001495927759029),(814,24025817135),(818,508967238280921147),(819,481941791286214694),(821,270246217769156644),(825,1603410122284826692),(826,1720491618371223636),(828,14351864145614343290884),(830,14499438098204019703812),(831,1769969080590188548),(832,14647012050793696116740),(833,37782326311593841904369668),(834,14794631044877875544068),(836,1053959968133062742),(837,563016481123008565),(838,1085496718383702055),(840,3547457),(841,136905372737717),(843,1053965466496508000),(844,14315015698961427202052),(845,14499483139698522718212),(846,14610163604140780027908),(847,14794640053176776130566),(848,122417759324477207351525380),(849,129660910084843282132140099),(850,14351918195407746891782),(851,1053968769125048378),(852,14610172612439680614406),(853,1032473126219815922666714988611),(854,233103042428978),(855,15089787958356128956422),(857,3219733),(858,3252501),(860,138554169589859),(862,3456766605433942619774236396823993001365864454),(863,1801487131961647122),(864,3186971),(865,3219739),(867,120960573808661),(868,231453774987314),(869,71939794188728552522105002),(875,27918278712),(876,8781695141206379839646),(878,3186987),(879,3219755),(880,1032473125740047420274182766596),(881,66524480495669),(883,40047821170884991263719632430872010926),(884,235302065684530),(885,3514715),(887,20737630264),(888,3449141),(890,3547445),(891,1121528814138876070),(893,3449143),(895,25636380703),(897,981902380738797652),(898,3416379),(900,3547451),(901,131407411994782),(906,210013231210555),(907,3383643),(908,3416411),(909,229254751731762),(910,3219787),(912,486442641329258546),(914,210564060921964),(915,3407993),(917,1085495069049020623),(918,3187019),(919,3219821),(920,51177002013388223837156702477665484804),(921,15786103801519406409080031750452805638),(924,563016480049291320),(925,11363640238757300838436),(927,3416405),(928,3449173),(929,3514709),(931,3449175),(932,1333127615867043848),(933,767594764003532456677125578802),(934,4612172439626495483952),(935,562999987039543355),(937,9298240003519054299231),(939,72544183207936093340794964),(941,9187437927590320767112),(943,3514721),(944,1008926177526276180),(946,29621818855846707309486130),(947,231460418977890),(951,14020579461491594838141),(954,1044962122244219081),(956,3383659),(957,1135026960448938074),(959,3481963),(961,1044962122244219075),(962,2515296122368746694291070814126084),(963,1603410125640269892),(964,1711436583985127484),(970,13135468951292596363309),(972,1085494518219350199),(973,9298276008119837245532),(974,8781713157804114108586),(975,210013633601583),(976,115461714013200604835315809),(977,195720318345261),(978,954873084648562746),(981,563016481458847800),(982,1441220607819079735),(986,20670013493),(987,136904701452472),(989,4612231004014105788445),(990,101167217787028),(994,8121073719),(995,1878054926186668087),(999,2292145043632723589963796396949508),(1002,1387177408666730549),(1003,27984879669),(1004,99517682000020),(1005,210013633912911),(1006,1387139475112828948),(1007,118209782390950),(1009,1116992771199557683),(1013,4612172441276031369264),(1015,14697865325),(1017,5030334710891531416292169246457872),(1019,123157786034272),(1021,1121498024120860724),(1025,1486237360290619461),(1027,25635856415),(1028,136904231567540),(1029,123709488226487),(1031,210012828524606),(1033,8523364145387386757278),(1034,68727597391925),(1035,15532644931812305838116),(1037,210013231210551),(1039,1720437186975457367),(1041,981902374631850069),(1043,1117015867252965428),(1045,981894676439842901),(1047,136904701567159),(1049,1013427027637010588),(1051,990909029030469794),(1053,981902378725433398),(1055,1135024768070254716),(1057,8389451821),(1059,1035945576267456614),(1061,210013029621815),(1063,13209003792540432826438),(1065,10182981060196852531221),(1067,762654483180670909901644791836),(1073,113262516822174),(1075,1004407182790541471),(1077,1135039062929375304),(1079,136905372541112),(1081,196819762864198),(1083,1121528813870047413),(1085,1630365194897940554),(1089,66527702040629),(1127,1400676113860452405),(1168,136354475983060),(1169,123159664599125),(1170,136351657132089),(1171,123159665246329),(1172,14295793845),(1173,14430027959),(1174,7932662955530302971957),(1175,1387175209643450404),(1176,14462598659850004201478),(1178,1008922878186094661),(1179,127008492937417),(1180,208915598770229),(1181,208915598811189),(1182,210014103363639),(1183,3383607),(1184,3088695),(1185,1724947384343838827),(1186,959377234099372213),(1188,56629412716597),(1189,68727060914235),(1191,3481957),(1192,3984978655114875707442),(1193,3481959),(1194,1135039055815106663),(1196,544989435545452580),(1198,195720318378052),(1199,563003836001329229),(1200,121510263562434),(1201,1630371791967707210),(1202,139103254085690),(1203,1630365194897940522),(1204,102266796671027),(1207,1135044010329055416),(1208,65305546098163960627262069445190795268),(1210,4612100382032457539620),(1212,122608902586519),(1213,1121496924677259414),(1214,116554340130821),(1215,481941791286378546),(1216,11363577186163292930067),(1217,127008023060630),(1218,1396148323836420118),(1222,195719982514212),(1223,1720435536902676542),(1225,4464621033075992297528),(1226,544996034964029478),(1227,3383679),(1228,3137913),(1229,544997684231520312),(1231,1387235141551030374),(1232,4464364296557258113044),(1233,127558852329583),(1234,9150512907099087233144),(1236,210013231210558),(1238,20871340085),(1239,116556353429509),(1240,14094393464880950100040),(1243,1080992565509857332),(1244,25636487215),(1245,3416445),(1246,68727597662267),(1247,1040453574143271062),(1248,58830785069094),(1249,3481897),(1250,208915598639163),(1252,210012828524603),(1253,117661972889721),(1255,25300811835),(1256,51681207738421),(1257,16106610741),(1258,25636233278),(1259,2089303612203088261587729672962052),(1260,1139547060199948383),(1261,23958765630),(1263,1612345298024849487),(1264,25636511791),(1265,25703686200),(1266,563009333559517239),(1267,66526762221624),(1268,3449209),(1269,25636298783),(1271,1040453574143320214),(1272,140754200436937),(1274,7708226811039650114541642861576196),(1275,3416421),(1276,210013902397502),(1277,9445818460808339390639),(1278,66527836225592),(1279,7220805242965799401654538937630748),(1280,3416373),(1281,1035941177416278213),(1282,25636249679),(1283,14352066847730554765318),(1284,140754199961781),(1287,2535454721948247244823889212129284),(1289,210013231177790),(1290,196820165517350),(1291,17181909173),(1293,196819964190790),(1294,196820165517382),(1295,3121461),(1297,210563053944868),(1298,37782326334113491792052260),(1299,59380205051957),(1300,4650225384835778486597034837215122237404790788),(1301,571695147338808715857160814558268467757060),(1302,3449129),(1305,16712007861),(1306,208915598811228),(1307,1080987070233444447),(1308,23892639749),(1309,470968576149796767899684002923542193684484),(1311,114859537981652103437107245),(1312,14020561426196525269084),(1313,208915598811195),(1315,117572131562575955409108998),(1316,25636356151),(1317,1603418372716699653),(1318,7748157799204035661956604951134214),(1320,53881573171253),(1321,208915598639157),(1322,119861130461267),(1323,1720477324317278260),(1326,13577884630819095298150),(1327,1008908583192756275),(1328,4058562950183015301158),(1329,208915598762044),(1330,1135030259721887817),(1331,195720251088973),(1333,963872586918969395),(1334,107606351922296704683540516),(1335,1603350193397932105),(1336,1603340297793282121),(1337,14020484870501961801781),(1338,196819762864166),(1339,13577312604388260913200),(1341,11806353107469419905080),(1344,810710062716510266),(1345,11806461176817845182512),(1346,7584178244),(1347,107605761446326966176481300),(1348,8120942654),(1350,131405465313438),(1351,544994935116857380),(1352,1044962120432017571),(1353,1071983718196240547),(1354,14899929271),(1355,210014305083486),(1357,202317723713644),(1358,227055728476210),(1359,7584178238),(1361,25233924149),(1363,1387141674337476628),(1364,1860040527677186101),(1365,1414164371814653978),(1366,196825936879654),(1369,1121528264113758320),(1370,3449191),(1372,3137847),(1376,195720318345269),(1379,14463967762934093062150),(1380,1085496718383702182),(1382,202317723713643),(1383,1657393389933281360),(1385,563010432869826620),(1386,25569468472),(1387,563016480049299512),(1388,563016481123303480),(1389,25569378398),(1390,17181909175),(1392,563012083210747952),(1393,10994520702001000833061),(1394,1135039062929490006),(1398,1008926177526521949),(1399,563016480049266741),(1400,210012828319775),(1402,1711436585461702748),(1403,131957100691567),(1404,195720653922357),(1405,25636487227),(1406,3481969),(1408,195720318345284),(1409,11363464596172743024660),(1410,1720437187243892823),(1411,508965588275109941),(1412,1053968770870460500),(1414,3449189),(1415,202317723697232),(1417,15705358435),(1418,851282596235452572),(1420,25502392365),(1421,1396148323836420134),(1422,170431215001655),(1423,1053944575775555645),(1424,122608365813934),(1425,210019204644958),(1426,563000534647611412),(1427,112712626946228),(1429,210012559826975),(1430,1414163272303042586),(1431,58830784872510),(1432,6510043189),(1433,9298240005715123994734),(1434,1135009372893061174),(1435,210013902397534),(1436,1720433888440623195),(1437,127558852591727),(1438,563009333357953084),(1439,14093794414105383624759),(1440,4612172461069388365874),(1441,1053958868621434964),(1443,563012083009699932),(1444,123159665344712),(1445,981901275388715101),(1446,123159531028601),(1447,207266331369532),(1448,963886881912594516),(1449,210013230948383),(1450,210013230915615),(1451,11437481256048577101871),(1453,1711436584387518493),(1460,1135017065582633045),(1462,1008923970718310473),(1463,25636356155),(1464,544997684500004920),(1465,1085498367583789254),(1466,1053968771004678230),(1467,1135035761172521014),(1469,11806479189566885912624),(1470,14295670877),(1471,14094276341596508635188),(1472,123159933796447),(1473,208915598516284),(1474,11363577186163293044765),(1475,6308716597),(1476,126458199302230),(1478,981902373021237333),(1479,119859250413631),(1480,195720251236397),(1481,1135039062929473620),(1483,1135024762163830869),(1484,1878054926186668085),(1485,14429184023),(1486,140754200355017),(1487,139100435595318),(1488,15121510078609214046209153087049875460),(1489,1008908579233333342),(1491,441404446032224311),(1494,139103656820838),(1495,210013633863759),(1496,1582216135013560243774555336785924),(1497,11363685296194319745077),(1500,1008923976489754678),(1501,2292152470062705267505270049783812),(1504,104575662488404121520398365),(1505,981901279079587892),(1506,1035926878462722105),(1507,1878059875398467634),(1508,15121652085187000624538223610226065412),(1509,11438017276772003266656),(1510,118210252177591),(1511,210014305083454),(1512,562165081495519316631958159016609311752198),(1513,66526561099835),(1514,126038375449184045097173028),(1515,64379764447928394629660708),(1516,139103254167648),(1517,1053965470321664096),(1518,210013029621791),(1519,127008023060663),(1520,3080313),(1521,139102851514458),(1522,139100301377588),(1523,1085496718383702214),(1524,139103322153108),(1525,1387175209643450413),(1526,981901275120279642),(1527,1085496718316462281),(1528,14765694997),(1529,68725785722939),(1530,195720318058549),(1532,210019204644974),(1533,1657386792662081613),(1535,1657393389933281325),(1536,127248593063336578107744306),(1537,23891640325),(1538,128657222557782),(1540,68726725263419),(1541,900819986871394358),(1542,123709756711069),(1543,136355146301539),(1545,9445818456959444811977),(1546,15348659377334850609202),(1547,120960574906568),(1548,14499523693536048365572),(1551,15532464787827211018276),(1552,1053968771675185248),(1553,14429904967),(1554,1071983719337238694),(1555,1085498367583903945),(1556,1008905280698359860),(1559,128654940856372),(1560,900819987542482998),(1561,1153045214430625887),(1563,1603343596932210761),(1564,210014304608303),(1565,90069069184355891866329122),(1566,115465402717925824784883744),(1567,210014304690223),(1568,14429904991),(1570,123160000020576),(1571,72846304040971588737613878),(1573,1116958684795887670),(1574,1117021365884354671),(1575,196269402898482),(1578,3023205),(1579,14020489368602487259222),(1580,196270409736286),(1581,11437233557518980341782),(1582,208915598368813),(1583,210013231226939),(1584,11438098344863561875515),(1585,195721459195949),(1586,229263006474299),(1587,128106796474565),(1589,162731479441415),(1590,1071983718196240559),(1591,563016481123033144),(1592,62129588387908),(1593,123709353722004),(1594,8855491115353214140502),(1596,175929444229173),(1597,14315105791298295660616),(1598,206724830937194),(1599,1135024762163732553),(1600,32341901949979622952575026),(1604,64079931448088027714011220),(1605,954863184681533497),(1608,8486457105753718923357),(1609,209464213651524),(1612,1004412131129745566),(1613,1053968770065154120),(1614,117110606332085),(1618,209463542431794),(1619,1135039062929260602),(1620,1724175665335251888982071854546948),(1622,1008907482070941832),(1623,210012828524599),(1624,4612172440176251281444),(1625,8389492789),(1626,8389533749),(1628,1333127615867043876),(1629,1751954682080706564),(1632,9445818463007429755052),(1635,1396146674501828646),(1636,563010433742258268),(1638,123157852536928),(1639,14094708618988599263279),(1640,1053968768722395188),(1641,1153058409912516808),(1643,14765695157),(1646,1711563579859771445),(1647,210010881908759),(1648,8781695141206379913374),(1651,77380144848956864553525421),(1652,7748118180286484955518932774682630),(1653,228705801322558),(1654,441402797100351538),(1655,122060220776622),(1657,4058725100662133604402),(1658,11806353087127515013147),(1659,1711436585126027349),(1660,1053965472335077482),(1661,563012082405703748),(1662,33249076024624198285975602),(1663,195721459228708),(1664,1441211808303480877),(1665,1071984270166646959),(1666,210014305083451),(1667,963869282008637492),(1668,68726859595835),(1669,1711499812279394396),(1670,1441214007192518688),(1671,208915598770235),(1672,25636429871),(1673,11437526295343385591830),(1674,16712007863),(1677,563009333358198839),(1678,123157786034228),(1679,132506655056073),(1680,900818889641467956),(1681,963869284424654900),(1683,210563859537958),(1684,123709890928812),(1685,56629412683829),(1686,13355938164705535516714),(1687,136905372737737),(1688,1035951071812124711),(1690,14094447499275284439102),(1691,1085494517682479270),(1692,107605761603952953134563373),(1693,66527835938872),(1694,196270409736254),(1695,20804198435),(1699,195724143591492),(1701,109961901424788),(1704,8228216240208503824550),(1706,62129789820981),(1707,105015709786248),(1708,68727597834293),(1709,963886880704634934),(1713,1947341606001797800579367948124164),(1714,74962256307204769859534900),(1716,1080992565913092202),(1717,138550545711141),(1718,4464377809005609107476),(1719,131953879056496),(1720,1080992567657357396),(1721,8855491066420986871864),(1722,1720503715952541790),(1723,963880283903303738),(1725,126455917600820),(1726,1117015867252473951),(1728,8855491124144743628838),(1729,1035951073959657567),(1731,1135030265761988703),(1732,15385080012813586153514),(1734,127008492937423),(1735,1135039063197663356),(1739,138550679928895),(1741,11806335074928565813277),(1742,51680737927190),(1744,136904768413877),(1745,136904701452469),(1747,13135216819544397938756),(1748,9298240000219713241181),(1749,136354475983048),(1750,1135030263883399292),(1753,767595366769121160316886384678),(1757,1135044011402985656),(1758,1117024661466939512),(1759,126456051843135),(1763,544989435545428004),(1764,279255616248520752),(1765,210563658211383),(1766,138554573144173),(1767,1080992569067528389),(1769,231455587131428),(1770,128655075131455),(1772,1135043461243666541),(1774,3137657),(1777,9297969729260382683234),(1778,104465887043743),(1779,11584929111147557642266),(1780,1053958874460004458),(1781,1135024768069632121),(1782,109963645616191),(1783,1135030265627771001),(1784,15385080012813586194474),(1787,13135135745951388278880),(1788,14094348423386178084960),(1789,74962256307206961366515768),(1791,1135035764393869423),(1792,102266662002749),(1793,1697910941091848245),(1798,128655343566911),(1799,900822188176351290),(1801,1117002666804420677),(1803,1720507014756221022),(1805,13209003792540433301628),(1806,117655865040903),(1807,25233924151),(1809,918837140468826260),(1810,210013902397499),(1811,1135044011402985655),(1812,1053959974776938602),(1814,138550948364351),(1815,12483739711),(1816,1711470125062791260),(1817,963872582959538234),(1818,963886880973070394),(1821,1080980472224227440),(1822,1720503712730660958),(1823,1117009269243183173),(1824,199019188805706),(1826,6863008549516570509404),(1828,136351656640575),(1829,1720507014755827806),(1830,1135030266031145053),(1832,116560312827941),(1834,1008926175513010230),(1836,119858981978175),(1837,77380144848956865694507180),(1838,1135017065582338117),(1839,1135035763588440154),(1841,136905372786869),(1842,227055661441079),(1843,1135026961187086431),(1845,563003285910020155),(1846,9298280532616427249800)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2472325 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19842e58c270091 0x21243a48301108a 0xb441e882d006e 0x1ebc4e187a7132e) (w 0x1ac4128031006a 0xb4635881c805b 0x212431587af1386 0x2f7c5a6402d806e)) (q (w 0x212414f802c8093 0xdc4248e1d006e 0x169c670402d905a 0x20740c3852280d7) (w 0x1ebc4e18c6b038a 0x212401a80310c56 0x212414f802d006e 0xc1c689402d806e))) (q (q (w 0xb441080350066 0x21242b280371092 0x13ec6c6402d806e 0xce2a18cd68063) (w 0x265c38b8a970291 0x16ac0a3864b0f72 0x11c01684a5082e 0xaf40f08c3a806b)) (q (w 0x284372871b165a 0xfac35e80710146 0xc344c28ccf062a 0x1c14122893d1096) (w 0x230a01bc047005a 0x1f8c46140719c6a 0x226694843880e7 0x1e72045c5730ee9)))) (q (q (q (w 0x153a047c59907a6 0x33fc47386b91cba 0x28e065864a8143 0x32e44985ef1225) (w 0x235c3f68683113d 0x376023802d1112 0x223447a86831145 0x44e023802d0fea)) (q (w 0x48e01680471475 0x1a6a096c0470d31 0x11c34e4147808e 0x15602380548293) (w 0x1a7a0b0c0470d09 0x1aba0bac02d008e 0x1a920e1c02d008e 0x1aa20e2c047005a))) (q (q (w 0x24c20e3c02d008e 0x19e20f0c02d008e 0xb4340421d805a 0xb40238bc8848f) (w 0x9ce016867c84db 0x9de01680470d79 0x12da15fc02d1775 0xb45d842cb808e)) (q (w 0xb433f4329808e 0xe5e0168c188707 0x721e8c04713ad 0x2b1a00ec02d008e) (w 0xb421143d3805a 0xb40238bd087d7 0x11c0168180881f 0x476023811c8303))))) (q (q (q (q (w 0x108e0168047140d 0x79a218c02d1975 0x2e820f3c047005a 0x293221cc02d008e) (w 0x139a249c047005a 0x54a25bc047005a 0x13ca0a9c02d008e 0x28aa26dc047005a)) (q (w 0x972273c02d008e 0x9a12ec047005a 0x1e12013c047005a 0xb40b444f3808e) (w 0xb4023811682d3 0x11c01687ce822f 0x11c016825289ef 0xb402380ec84a7))) (q (q (w 0xb40238ca881db 0x11c016801a89f7 0x11c016802e8037 0xb40238558805f) (w 0x11c01687308a2b 0xb402386e08a87 0xee023803a8ab3 0xd1e023802d068d)) (q (w 0xb122afc0470b91 0x11c39942c5808e 0xb41774565805a 0x11c34142ef808e) (w 0xb4507456b805a 0x11c06b458b808e 0xb402b40d7805a 0x11c1d04057808e)))) (q (q (q (w 0xb451443a1805a 0xb452345c5808e 0xb44b845c9808e 0xb40ad45ef808e) (w 0xb426e415b808e 0x11c2b644dd808e 0x11c674456d805a 0x11c6b14601805a)) (q (w 0xb402384048c07 0x11c01683c2880b 0x183602387f28787 0x1a2023c0470d41) (w 0x10741b5402d805a 0x244c480889b0a66 0x33b4697847680d3 0x3b444788931af6))) (q (q (w 0x198c3e58ab500d2 0x18a400083070022 0xd9c69788888003 0x224c3a3841d08a6) (w 0x198c6ce87cb111e 0x2232000c3070002 0x1a63fa88f501da 0x13a43fc80ed111d)) (q (w 0x4403480010096 0x1a60e2812c8003 0x223a1b5c21d0259 0x71a23bc88d083a) (w 0x12840a44679848e 0x19ee247848b07d6 0x245a33ecbc102b5 0x1b432546118c22)))))) (q (q (q (q (q (w 0x1a0609482ca8cff 0xf2c340468383d2 0x20042ec88048d0b 0x18460c886108d0f) (w 0x662347c63d1171 0x340c00740198032 0x26120ccc72b0b4e 0x31ea34cc45b018e)) (q (w 0x45c193469b838a 0x2b613e80ac822f 0x9f640d8ab9198d 0x10e234ec71d03c1) (w 0x69c13e469f839e 0xd5c1d2875a8d43 0x29a352c2a70c6a 0x72c0ad46a990de))) (q (q (w 0x172409646af839a 0x1b4e69386608d7b 0x2fd236ac7670875 0xf0236dcb0f18aa) (w 0x212370c0110c7a 0x2e3428486e10c7a 0x23f42bb81a88dc3 0xa9431a88f90696)) (q (w 0x2e343708901105e 0x20aa370c4250a12 0x12e2380c42501fa 0x176417788fb0592) (w 0x23e429985bb12be 0x15ac44787011cc6 0x1b8445287f91cb2 0x240421285091c9a)))) (q (q (q (w 0x14c54f88fa85df 0x25418686390c52 0xbbc37088a50c7a 0xc1c54f8be285df) (w 0xbbc0b988da8dc3 0x1c046e4888e8e03 0x1c065c78095046a 0x2a6c30285af02d1)) (q (w 0x1f343e88afd0d22 0x23e42e9833915f6 0x229411a87f90e02 0x5a65c780950dc2) (w 0x223c56e8659014d 0x18f40b446598532 0x142437088a50cb2 0x7820b4c2ef11b6))) (q (q (w 0x5cc07246598baa 0x2e74053888e8dc3 0xd2c47c8677196a 0x14242fb81691202) (w 0x22920b4c2ef11b6 0x12462ec84910b76 0x23f473188f90962 0x18a40b480531202)) (q (w 0x1c3672f8cb28e03 0x2404380888f0c82 0x1c06314816900a6 0x236c28482a70d51) (w 0x3240b488fd05de 0x5a62848701012a 0x2ac4a787c11271 0x18f472f88fb1202))))) (q (q (q (q (w 0x1a0417383c28d53 0xa8c0c58395114a 0x16fc1568cff0c96 0xb6c16e8b0d1376) (w 0x2a6c57087910f1e 0x23f40c88235150a 0x1fe424888f90606 0x2404155816911ee)) (q (w 0x23ec29a863d1cbe 0x23a20c5c6a9111e 0x3f407988cb08c6 0x5a447b8a170ce2) (w 0x19040c543c391b6 0x16ac11a87ea8317 0x15c42f286168923 0x285c33683c28c2f))) (q (q (w 0x62c0b488f70782 0x368c37043c38bee 0xd2c1e088f90d53 0x2a7c47d86391202) (w 0xf0c2fb818b171e 0xf0434988fc8783 0x162a0b4c16911ee 0x223c0c9823f0532)) (q (w 0x14c4808b8f02d2 0x25431487f90782 0x172419540538316 0x62e32088b682d3) (w 0x4ec0cb835700c9 0x327411387bd0882 0x19666b82a10182 0x2bc2a7834314e5)))) (q (q (q (w 0x4ee16c825f0e76 0x27dc055864111dd 0x205431588b70f52 0xf0614e88f5044f) (w 0xf0431e8b31116d 0x249c032882711d6 0x2682032c6291242 0x399437643c18326)) (q (w 0x228c14882268787 0x172631c8c04844f 0x64c11388f517ae 0x89e451823d0522) (w 0x1ea44fb85c90a9d 0x24133818717c2 0xa4606084410686 0x153c4e2818b1809))) (q (q (w 0x18ac3d489f71376 0x315a0c5c8a3052a 0x1ea40c389bb1c46 0xa4447a8be10316) (w 0x110424c834306ae 0x89c4138cd70182 0x18a4490892700ca 0x62e32088ba80cb)) (q (w 0x89e56c89bd0d2e 0x61c4ac853517b1 0x89c297800904ce 0x2484060834306ae) (w 0x11a43148927053e 0x304220849900ca 0x248466b86291242 0x2bbc29742278c52))))))) (q (q (q (q (q (q (w 0xa461808cec84cf 0x241452f88bb0a6a 0x89c47b86390c7a 0x172631d806508d2) (w 0x371a34bc6390a5d 0x248421e81930686 0x1b863148227104e 0xd045f383990441)) (q (w 0x1ea44fb85530b36 0x24142f285730c56 0x1b8429985351206 0x249c21e83430326) (w 0xa7403284691242 0xd063148227104e 0x6c469b83bd0fed 0x27e466643998366))) (q (q (w 0x67453a8ccc877b 0x22ec1de82fb0362 0x265c3d789530192 0xe64481862b0f4e) (w 0xa740328469124e 0xe663148227104e 0x8f41dec29d0781 0x1942348399114e)) (q (w 0x18a40578227104e 0x18a449083410176 0x1bbc3ea818a8683 0xb6412b418b853a) (w 0x14ba1ccc193053a 0x209c03284690316 0x62e31c8629044e 0x131447b841d0465)))) (q (q (q (w 0x1bd41cc4233853a 0x8cc29780ab0eda 0x11a4490818b120a 0x18a4113882700ca) (w 0xa74133418b8682 0x18f43148227104e 0x194234818b14be 0x62e1a08499044e)) (q (w 0x8741e6871f06a1 0x90c4fb88830a9e 0xef43d486230482 0x2bc0c9829d0c56) (w 0x62c19783530882 0x249c1c289231242 0x209c03284690ffa 0x1a5a0c5c629044e))) (q (q (w 0x64c311854d0b56 0x209c14e80911bee 0x11a40c58907044e 0x1b1a119c62900ca) (w 0x1eac1de85530932 0x8cc2e4852f0b56 0xa7449081930122 0x241c3148227104e)) (q (w 0x19603284690316 0x12441498a091771 0xc042b88a370192 0x2541648b810576) (w 0x190c5c0409189be 0x102048c0910317 0x16ac48340418b56 0x138c47740418082))))) (q (q (q (q (w 0x18fc5c04227920a 0x1046844227844e 0x16040c8818b012a 0x43c0334041844e) (w 0x2462c080910c62 0x27e2075c25101d5 0x19c7318d831b96 0x2ee4020830701d6)) (q (w 0x1061138b810122 0x19dc0648e630859 0x190c04a80410c8e 0xe9421e40419702) (w 0x24636f81e080cf 0x3ae485846d11cd 0x6e20c5c1911665 0x190446241b98306))) (q (q (w 0x66e0cd804c844f 0x365c2fb851702a1 0x244c34686b882a3 0x8ce3508ced04fa) (w 0x242c11986431201 0x23146cb889b047a 0x54448e86710192 0xa9c458862f0516)) (q (w 0x89c35c40c98c6a 0x30545008bd50f6a 0x35ac11e80c911ea 0x365c14582a71136) (w 0x33a064c8b10c6a 0x3242b88d8f0c82 0x233c46b41518892 0x226c209861d0aee)))) (q (q (q (w 0x8ce4588913034e 0x8cc07285770929 0x62a064c1510192 0x19dc292817f0c82) (w 0x15d42b8882f008a 0x32456e82a51a2a 0x1a94694843c82a3 0x1d1c229841112de)) (q (w 0xbec20e8d350f96 0xe7447a804b018e 0x65c0c187df12f6 0x30429180530f7a) (w 0x244c06482a503f6 0x9c3e5418b82a2 0xe142bb891d103e 0x19c453240279022))) (q (q (w 0x23d401388d70af6 0x218a013c0531226 0x8ce1f9828502ca 0x2a5449580df179a) (w 0xa9468a8425004e 0x226c0a880c915ba 0x36b2013c18b1ad6 0x9a0a8c0cf0ce2)) (q (w 0x2b740c581510c86 0x5d436740278192 0x54626680f28193 0x153a0c5c1c50421) (w 0x28140c542118862 0x99e211812c8317 0x68e2eb81a314c1 0x9f650b867101e5)))))) (q (q (q (q (q (w 0x242c47a8d2b1136 0x235c489846d08c6 0x22c401388e71cba 0x239c0798c7e853b) (w 0xa740138e6311ae 0x9c46b80eb1136 0x326064816c81d7 0x190c37a87b50129)) (q (w 0x105c2a789010eda 0x64c01388e70c42 0x24740ce86f68577 0x1c4449f8c791636) (w 0x1d9460f86ed0d72 0x239c72e82c30f6a 0xa3c11e88d7004e 0xa7445880950326))) (q (q (w 0x8ac30b432f81d6 0x2fd435c81c10b36 0x1bf44fb871b1386 0xa3c11e8cc70df2) (w 0x313c05041c18326 0x702050c9190d72 0x19c42b88ac9033a 0x27dc2d981468383)) (q (w 0xb5416b8c1503c2 0x19ac02584ed09d6 0x247411a84f70346 0x11b448580a10382) (w 0xcbc32180531b2e 0x8f414781930576 0x397446b881101d6 0xa74458802711ce)))) (q (q (q (w 0x3ae013883e8143 0x2a541428d571931 0x3ac06f8bcd1256 0x28605082a5008a) (w 0x3ae1f482b103c1 0x2dbc09784511189 0x67414041a380a6 0xa644588cb9054a)) (q (w 0x239c4088d6b09ee 0x15d4013831b123a 0x7060508da31136 0x5f645886b902f9) (w 0x68c3e58a2d0381 0x15620e0c04b11ea 0x35ac44d898d0866 0x2c340e0891301fa))) (q (q (w 0x20440d187cb0f92 0x23d4050802711ce 0x3f4067404b8096 0x9c02586430142) (w 0x8d439b842a8097 0x197c27681c51536 0x1e3c3e4822d0cba 0x2b020d1c5330ee2)) (q (w 0x33c0d189f70a0a 0x14241c289130c1e 0x2474025819b00a6 0x9c05080fd1136) (w 0x12e02580a1099a 0x35ac58680a51319 0x14c72687cb01fa 0x244c02687a10ea6))))) (q (q (q (q (w 0x2474025890b00ba 0x12e050802711ce 0x15dc11e8d151161 0x226a0cdc0a10096) (w 0x28402585771466 0xf9a0cdc19b0347 0x244c6d6819b12fe 0x399c4738053082e)) (q (w 0x944013804d1216 0x2840258d2f0346 0x2fbc417817c8337 0x66c731889b0142) (w 0x9c4738b970096 0x133418d417d9216 0x9e0cd80a1004e 0x28426f89371b0d))) (q (q (w 0x9e013817d0336 0x66c01386711739 0x3902013c0a10096 0x12e3bc8a9d0902) (w 0x16041f083011501 0x274c1c740a18b9e 0x55c00880130022 0x9c33680cd142e)) (q (w 0xa5c0508be48027 0x285c31e8011012a 0x543368cd30af2 0x72c1b540a18022) (w 0x9a066c3b50762 0x276c16741578c7a 0x4c050417d912a 0xb9404a4013804e)))) (q (q (q (w 0xa4c5bd8269195a 0x229c11a8187015e 0x20bc0228553086e 0x240c58687410d22) (w 0x192c29987bf0f86 0x24d42d58cfb1692 0x129420b8425054e 0x2a1462280528143)) (q (w 0x24d473189070142 0xbf425c40a1884a 0x2f6c4538d310526 0x14cc20b8b6d0352) (w 0x284026890300a6 0x143a050c8cd084a 0xa34496858b0a8a 0x22443fe8307047a))) (q (q (w 0x6a445340a18142 0x28621281110142 0x2242088cc3f0c01 0x190c7318095170e) (w 0xd74453419b8082 0x368c4488305060e 0x23ac050819b00a6 0xa9c2b588908337)) (q (w 0x1ff468a886f114e 0x13457680a10aee 0x34c20cdc4250336 0x1ff411e80d70852) (w 0x229c18386350516 0x35e05085770336 0x15dc06b8a331121 0x2842bb8d150142)))))))) (q (q (q (q (q (q (q (w 0x284323805c81af 0x35c32380c501ae 0x286230811280bb 0x35e32384ad1cc6) (w 0x12b406b80fd0141 0x133402e8647084a 0x35e32088088143 0x541a588010069)) (q (w 0x1094026805309c2 0x68e320867e8337 0x70625687c91376 0x70433184dd06c5) (w 0x9a625684e11c8a 0x843f28b250fc1 0x14c2568a3304d2 0x66c2bb8425009a))) (q (q (w 0x2212050c05d0142 0x62c28d419b94a6 0x2fcc0e080948317 0x342a0e0c4ad09c2) (w 0x1343218e011cc6 0x14a134c4250c9e 0x1f244dd82690382 0x206c44f41c1895a)) (q (w 0x172146c1c108da 0xa4c60a429788da 0x25444f88c9048a 0x284c14b86431c5e) (w 0x190c1348e2f1376 0x12b40e0828d05de 0x19fa050c0a100ba 0xd20e0c19115b6)))) (q (q (q (w 0x11b407842698fda 0x26c08c810a81e3 0x2843238e26851b 0x190c7318808852f) (w 0xa7614b8425009a 0xa5c15dc5711a29 0x78c07842cf8142 0xa5c16c8ad30c82)) (q (w 0x14c2708bf3012a 0x28402e84ad053a 0x78c44440f1859e 0xa5c05080f108da) (w 0x6a45a4405d80ba 0x109402e82a312de 0x2e2202ec0a10c8e 0x329452940a188c2))) (q (q (w 0x94010843681e3 0xa5e69780fc83c7 0x14ac14eccb50029 0x109402e8297059f) (w 0x17469784cd0c8e 0x44c274803485df 0x1efc3a081e30c8e 0xd62528417146a)) (q (w 0x190c029801506ba 0x10941778d2f01fa 0x2232177c05d0c8e 0x19040e042fd996a) (w 0x129417e84e90637 0xb3a197c64300a6 0x109469780fd05de 0x252167c05d0c8e))))) (q (q (q (q (w 0xd0616782ef93a6 0xc0431a828b0921 0x14ac44b83518aea 0xb3c04a8e010682) (w 0x34bc323842501fa 0xfa40f040fd80ba 0x265c01d89d513c2 0x5f201dc73d0e82)) (q (w 0x5f607e84250322 0xc0c4498cd10b75 0x43c442836302fa 0xeb425c417d80ba) (w 0x224c6bd82931786 0x5f42128303009a 0x341a0bec05d110a 0x5f407e888901e6))) (q (q (w 0xb3e177817d80ba 0xb3c321803500a5 0x3f402e801501e6 0x1efc1a68254806b) (w 0x129416c864f01ba 0x32c0298533082e 0x191c2128303009a 0x17401a817d01fa)) (q (w 0x191c197817e806b 0x2b7433880f3002a 0xd607e805d006a 0x3e60b780db01f1) (w 0x5f602e86930069 0x52031c0631cb5 0x1904099425582fa 0x12940be84e90382)))) (q (q (q (w 0x26413842cf80a6 0x71c123843704e3 0x14e429b803b0df6 0x175c2ea84ed0c46) (w 0x346c67d82930f7e 0x16ac1a68cf7036e 0x228c46487f5060e 0x14c52a84a5059e)) (q (w 0x124201dc0fd084a 0xb3e45182c90526 0x290c3e186910f59 0xb3c6058643012a) (w 0xec32180951c5e 0x342201dc0fd04aa 0x203a12ac17d0322 0x18fc12a41418282))) (q (q (w 0x5040298643012a 0x6442e342558b56 0x190c04a863f00da 0x118c13442cf82fa) (w 0x37b2134c0fd09d2 0x9a4029864308c6 0x5f400a80fd04aa 0x2c343a0854684ab)) (q (w 0x295467b84a50f7e 0xb3c2d5834d00a6 0xa8c12a88f11192 0xd407e84250076) (w 0x3f402e80f302fa 0xd14017403582fa 0x231c7288299144a 0xfa45d78b931a5e)))))) (q (q (q (q (q (w 0x1ee45868ab5132e 0x9443238a530f7e 0x13446d82d90fe2 0xba01dc03511be) (w 0xd1412b822d07d2 0x2c343788ab5132e 0xa6429987bf0f72 0xfa45d781c480bb)) (q (w 0x1f2c378885681fb 0x58409686b701fa 0x394414c83391086 0x237c16c87f104a2) (w 0x236c01d84a90956 0x3b201dc035009a 0x2c3456040ed97e2 0xa460685bc82fb))) (q (q (w 0x212ac6710c5e 0x612880ed0042 0xe3412183450439 0xc2c3e5858b161a) (w 0x12ac09681c501fa 0xd942da805d14a6 0x32cc19c819309d2 0x228c41d85331086)) (q (w 0x3b616c87e5113e 0x424c83a90225 0x191c076823d060e 0x19c4319828b1a5e) (w 0xa74128825500a6 0x172000c03b021e 0x1efc5868a4b0326 0x9443238a5301ba)))) (q (q (q (w 0x1264074405d85b2 0x954029800100ba 0x19c4319862f021e 0x2b7414e8d2f0076) (w 0x43a000c29d0ce2 0x1bc40f3403b8c82 0x19c4319899f0516 0x1f2440788ed01e6)) (q (w 0xec04a85630fae 0x43c128863f00a6 0x243a01dc0011002 0x401d8cb51a5e) (w 0xee257803c8003 0xa3429082430215 0x71c36183eb0912 0xc2c15882d901d6))) (q (q (w 0x294c3dc87170cc6 0x90405b8258807b 0x1bc416c803d0006 0x3ac3598a530f7e) (w 0x2c6c0cf803680bb 0x1e9c49f89970f52 0xec4251848681bb 0x42e11e8c5a81db)) (q (w 0x244a087c0010025 0x18f44894113975a 0x16ac31c8912833f 0x2bf457c8b0f121a) (w 0x67a10ec6f3129e 0xe2446f42558b56 0x1534311821904b6 0x1b6c3c88343161a))))) (q (q (q (q (w 0x12644cf82550c0e 0x8d40c9829904a2 0x866487821d121e 0x87668688170e21) (w 0x29b45fa84350a85 0x64c14c8b0d0de2 0x85418582be84ab 0x1c443c8832b1536)) (q (w 0xb5402a872304aa 0xa64400821d0252 0x14641e482350326 0x167408940558802) (w 0x43c48180550b56 0x18f44cf4055921e 0x32d43d489131402 0x86402a89110c56))) (q (q (w 0x15614c8251121e 0xb0c489863d1179 0x44489411385b2 0x220c65982199222) (w 0x8760c982990e76 0x1ea43268be10431 0x205c3df821d1402 0x1540c982990226)) (q (w 0x944321899e8227 0x43c481849f00a6 0x86602a80111226 0x1bc43df87ef1271) (w 0x244c24f80530432 0x15408780111206 0xd0c21e88de80ab 0x153c057812709f6)))) (q (q (q (w 0x1cec12f82410486 0x200416c85b704ae 0x28044fb81930932 0x67c14c862b0f52) (w 0x44e0898251133e 0x44e0898a010e4d 0x15608980551221 0x44e3e8869114f5)) (q (w 0x2a443c180e108b5 0x4b2070c3790ae6 0xf7c32681c505b6 0xffc096419f8bf2) (w 0x1ea44dd85d5038a 0x85610a829f0c56 0x7e00f80230391 0x85210cc5b10aad))) (q (q (w 0x8d44e1801f0616 0x18ac3d78afd0432 0xb746cd4215853e 0xcb40a1816c843b) (w 0x2a6c0a386490d9a 0x7c5a5821517fe 0x1ebc57e82191386 0x18ac3d98691043a)) (q (w 0x5b20a1c29f046a 0xcac0a386cd100e 0x86410e8143040a 0x270c4cb8691003e) (w 0x1ebc3d387b315fa 0xa7c5a5862b046a 0x18ac4a08d12803f 0x51a0a1c29f034e))))))) (q (q (q (q (q (q (w 0x25f41f542058966 0x239420b8bc6842b 0x96e4d68c6084ab 0xd4450863f00dd) (w 0x97a134c0111162 0x1bc460f87170742 0x1ee431282410486 0x127c0cd8a250f7e)) (q (w 0x16d413488a51caa 0xa2c0c98cb10b6e 0xb643178671114e 0x22c431a82a7110a) (w 0xf9401e42698022 0x12242438ad30232 0x25d412f86250482 0x64c01ec2d9144a))) (q (q (w 0x1ee437889970e2e 0x395424f819b0f7e 0xa9c3388885114e 0x1f9431a862f0516) (w 0x66e00888b1114a 0xf65298a1f0079 0x19da14ec6390321 0x9a6317863b04d2)) (q (w 0x22b445586111aa9 0x22140088639057f 0x22b2167c629054e 0x22140cd82d5996a) (w 0x66e16788b1054e 0x66c134867105a9 0x221431782cf1162 0x25a40f2419b854e)))) (q (q (q (w 0x796442889d1c5e 0x443148641057d 0x221445080351162 0x64c456823503ca) (w 0x228401a88b10022 0x9a614582a7110a 0x4c45387b71861 0x9a6450803504d2)) (q (w 0xf6c19a8cf5000d 0x18142d7809b037e 0x2874244848717f6 0x2c042a78437142a) (w 0x1a4411a853f150a 0x2ad4052871915fa 0x1f343e88b0d0e82 0x105c04b87cb0f92))) (q (q (w 0x14cc452862d1caa 0x9a4454804d0ba6 0x22b400988a70fca 0x228401a88b10022) (w 0x15c465a8ab2800f 0x18bc009810f012f 0x18ba052ca17110a 0x25e50b8885012e)) (q (w 0x15ec03780a501ad 0x18bc50b8097070a 0x2c1c5cf4097800e 0x25c4588011115a) (w 0x2944538a17110a 0x18cc14581e4812f 0x18bc2bb88ad046a 0x227c50b88850326))))) (q (q (q (q (w 0x6446aa40a5812e 0x292087c8ad1156 0x22b465a88b10c7a 0x221404b889f0aee) (w 0x43a04bca170c5e 0x18d2052c0110c72 0x19c406b410f8336 0x32cc65a8b77115a)) (q (w 0x94404b80a51162 0x15dc1fe8138812f 0x43c003844901ca 0x1c04b8884800f) (w 0x25e2f28618800f 0xb4410c821d0595 0x10944dd8afd0d22 0x7c3d487af0f66))) (q (q (w 0x8d414f8ad70c56 0xb2402988ff0ff2 0x14c41188fe814b 0x14c14f88fe81af) (w 0x23fc09cc62b021f 0x110c47f419b80a6 0xe5434041bf80a6 0x9243d5854b09f6)) (q (w 0x16ac3fc862302f2 0x18ac3d489f703d2 0x16520bcc05311fe 0x1b74396880315c6) (w 0x14d42e883cb025a 0x16ac57a8cff12ba 0xa5418a851483cb 0xe5425b8178843b)))) (q (q (q (w 0x192c10e86230a9a 0xb6c0f289e11492 0xa542d58b4f05ba 0x26ec4fb87f9023a) (w 0x1ebc57e87a90b7e 0x387c3d3893f132e 0x2c3c1ef805311fe 0x1ebc57e85ab1536)) (q (w 0x47602988ff1c3e 0x14c47f87af0271 0x79619b8a9482f3 0x171210ec46b1195) (w 0x163a134c533045a 0x7760ee8a9304fe 0x2f8a13fc5b5028d 0x180215fc997179e))) (q (q (w 0x190445c42cf88d6 0xb5625888b885a3 0x27f2177c41f0e35 0x23fc2e584df021e) (w 0x2a2447f432d80a6 0xcbe17d84df00a6 0xcd602989e711fd 0xa221a0c9cf0c55)) (q (w 0x176447c81b50056 0x2e3c4cb864111f6 0x27f419a87a71cb2 0xcdc19784df0c56) (w 0xae087805311fe 0x265c5b78a9705a9 0x18ac47e84df0f4e 0xd1602988ff021e)))))) (q (q (q (q (q (w 0x343a1a6c193111d 0x874474435d80da 0x87602988ff0056 0x12c203bc077106d) (w 0x265c5b788b9166e 0xd9626f819b0f4e 0xa0c0af80bb0159 0x25e4007831d0512)) (q (w 0x236c1d38b7307e6 0x265c52488a501ae 0x103422b832f0f4e 0x8741b288f90ae6) (w 0x137c196802b068a 0xae02988ff0272 0x18ac3d38e59057d 0xa5401580bd11fa))) (q (q (w 0x2b602988ff114a 0xb041e58d470551 0x14242f4864d0d02 0x2c6472c89f711b6) (w 0x101444787a91376 0x240431589e90ff2 0x14c47f88a5052a 0x1b3c0b6832a8273)) (q (w 0x16d430c81610456 0x8bc2e581390b36 0x396459586611632 0x10344dd89970d22) (w 0x23f43d487a70f66 0x2b4480811d0c56 0x24dc47485090ff2 0x229414a88db0056)))) (q (q (q (w 0x240209cc05311fe 0x15cc47e811d015a 0x2b646d88a50272 0x26ec4cb839313e9) (w 0x18ac57e87a90f4e 0x240408785ab02f2 0x23a41c285090ff2 0x23fc47e802b126e)) (q (w 0x167416a411d80a6 0x2bf44d18a9b15f6 0x18ac3d389970f5e 0x14c47f88fd053e) (w 0x32e403b834c8273 0x1ebc4e1819d0366 0x14c47f829f0c56 0x15bc1cf852880ef))) (q (q (w 0x2bec19585cb02ce 0x4e431e88b9171e 0x1ecc4cb869100ee 0xa7c31582350f4e) (w 0x23fc47e811d0996 0x2b446d802b00a6 0x298c342895c80ef 0x1fe447d80050cfe)) (q (w 0xb42002c05311fe 0x18ac3d489bb1a1e 0x47602988ff021e 0x4742cd86e70c31) (w 0x142f28be71a06 0x1ea44fb89bb1632 0x2b428488ff0c56 0x43c2b9840d00a6))))) (q (q (q (q (w 0xac46d80bd1202 0x2c64002407780ee 0x18ac3d489f71376 0x43c02988ff0a12) (w 0x298c1ca8682800b 0x1fe447d867f19fe 0x18ac3d489bb13ee 0x2b602988ff021e)) (q (w 0x14cc05682c905a1 0x2f4480807711f2 0x476284802b11b6 0xb2c1178641171d) (w 0x193456b85b70b6a 0x1ea44dd80ad023a 0x14243fc85330c56 0x14c47f807711f2))) (q (q (w 0x236c05e8901021e 0x43c4cd411d8056 0x14c47f863d171e 0x23f431c877a8273) (w 0x2b4480415f91f2 0x23f4299815f0272 0x1dc47c8509023a 0xa5439c88b880ef)) (q (w 0x12056c05311fe 0x2e0c16540058c82 0x4763d4822f1376 0x4744dd8705147d) (w 0x914164862b0f52 0x14243fc88b9015a 0x14c47f8307052a 0xeac44740ad800a)))) (q (q (q (w 0x240431e88b9037e 0x29c2056c8db015a 0x824167411d8a6a 0x1a441938325028a) (w 0x265c5b78afb0f66 0x4e6180862b0f4e 0x43c09c82c10715 0x236c28481bf111e)) (q (w 0x14c47f80ad114a 0x240203bc0771196 0x1403b88b90c7a 0x50a002c0771172) (w 0x23e46888601029a 0x198452485cb184e 0x1e9c4cb8509060e 0x232c23288e90336))) (q (q (w 0x1402988ff08e2 0x2a54474407791fa 0x1401588ff08ca 0xae0298077114a) (w 0x91a03bc0d70009 0x16b438d81c7049a 0x35e403832a815b 0x111c2848b8f0222)) (q (w 0x1e9c4cb823500ee 0xac31587b30d22 0x22e402988ff053e 0x2bd425840778c7a) (w 0x2404052801f1172 0x26ec212850900ee 0xa7c015862b0f52 0x1602988ff000a))))))))) (q (q (q (q (q (q (q (q (w 0x91a00fc4231279 0x2df456b402b8486 0x198c0898bf280ef 0x23dc08782c90a16) (w 0x317a052c301000a 0x9da087c3010226 0x275412280370006 0x1ef44df80b8806f)) (q (w 0x37445241118366 0x134c0048be10716 0x11bc23488db19ae 0x1447b81bf111e) (w 0x294480805311fe 0x29602988ff053e 0x22e448086530961 0x26ec4fb82a1014a))) (q (q (w 0x14c47f8be10f52 0x44e05288b90c7a 0x81c25b803b0961 0xb6c4dd89c3132e) (w 0x2b5c3d487af0f4e 0x388c0c3819b066a 0x335c494849907ae 0x29445c87f90182)) (q (w 0x396448088a5052a 0x23fc00288f70226 0x1447b8bed00a6 0x9c2002c05311fe) (w 0x18f4002403b813a 0x1a3a002c0a51172 0x90c1774053814a 0x1604386411387a2)))) (q (q (q (w 0x1444780531202 0x23ec05282d0800b 0x4942af4005800a 0x64c44183bd04ae) (w 0xed41d8836a80a7 0x49604a88c2814b 0x241c4488d551209 0xed40c482728273)) (q (w 0x121c01e80eb0202 0x1c5c2ed805d0912 0xa643dc8ad3132e 0x332201eca5305b2) (w 0xf44458e630986 0x1fc40028e4d0eae 0xd43818a5511c2 0x8d42cf403d804e))) (q (q (w 0x1c0c470863711c6 0x18f401e8027006a 0x2b4a01ec2ab0c86 0x15dc2618da10aba) (w 0x2d1c47181a9099a 0x39343b0803511c2 0x222a02ec027006a 0x19c41818a090002)) (q (w 0x13345c940eb806a 0xf402e80eb01e6 0x18f401380350c86 0x3164055403d8c82) (w 0x2ae392812e80bb 0xab2075c30302a1 0x2a6c17e878f0546 0x64403688f111de))))) (q (q (q (q (w 0xb0407386728203 0x26ec21d864d0686 0x1f2c3e48499161a 0x1b4274812f0382) (w 0x3ac08080e78322 0xc5c00b41018606 0x2241ba82e3001e 0x3684572857b0152)) (q (w 0x4323852b01ce 0x1bc01e86410202 0x190401e800504d6 0xa8c43b8dba802f) (w 0x702073c0170c8e 0x4e4080c49f09c2 0x39c00286410322 0x1ba073c2bb002e))) (q (q (w 0x127c18d406f8c82 0x191c0028753018a 0x9ac03780e7002e 0x2bf452e4017807a) (w 0x360422787cd0ad2 0x9c00881911c2e 0x190c00b8156807b 0x1be1f780d0802f)) (q (w 0x1d8a073c34703c1 0x12e02e85350096 0x64447189430cc1 0x1c183864111c2) (w 0x222a02ec303002e 0x238c4dd8e6314a6 0x1d8440d8b470f92 0x1c02e88dd1c9a)))) (q (q (q (w 0x23843218005002e 0x1760ab86470c82 0x174097c03502ad 0x4e6321800480bb) (w 0x17600b844900b9 0x64400a80ab18e9 0x1741818643000a 0x12a055c0eb0c82)) (q (w 0x241c4488df7047a 0x18f40138101120a 0x2ac02e8017000e 0x162a025c1390c82) (w 0x8f40c9828f060e 0x1c24f87fd1122 0x9c055805d002e 0x2242075c04b0022))) (q (q (w 0xc1c40d87fd00ae 0x265c0558017000e 0x9c075864b0f72 0x4e402e804b0022) (w 0x190403681568097 0x11b401f404b8096 0x237c5a1824e807f 0x5c003812f11c6)) (q (w 0x17632081910096 0x2c4c00b81f1000d 0x1904036805d0096 0x5c584405d82ae) (w 0x4401380350096 0x1982055c64100ba 0x5c5898dbf02ba 0x2ac320806d0096)))))) (q (q (q (q (q (w 0x3ae02e8011004e 0x3ac00b85bb000d 0x9d45cd8e3c81d7 0xcfc14986f90f92) (w 0x1c2ec81a71baa 0x9c03680171626 0x12c07580ab0022 0x39a080c64100ba)) (q (w 0x6f41958121100e 0xca073c54d0a96 0x9d4073894f0f82 0x92426f8459018e) (w 0x305469f812b03b2 0xcfc37c870f0f92 0x9c055806d1626 0x36fc00880cb0d0e))) (q (q (w 0xa4c48685db0bba 0x3ac00b80070202 0xce320805d0096 0x1416c81fb1125) (w 0x240c18389e5167a 0xcc00b80071b06 0x243400880270b42 0x224a02ec6410096)) (q (w 0x1740008671142e 0x1760258011004e 0x5c0038307153d 0x12c486805d121e) (w 0xd2c013405d8c82 0x32e00a805d0c7a 0x39e320863d1b99 0x2252048c09103a1)))) (q (q (q (w 0x2dd41b38b2f142e 0x19c46978c9b060e 0x190400b80070002 0x9c02e80330096) (w 0x1b52075c0cb0022 0x34c68d87cb0932 0x2c4c00b800717b6 0x1904036805d0096)) (q (w 0x4401380eb0082 0x5c5ba80330196 0x2ac019804b0c82 0x12640728e30802f) (w 0xc3460a80e91376 0x254009826b048a 0x18cc6978303002e 0xa9400340338ce2))) (q (q (w 0x3cc33886330066 0x191c000852a8067 0xc04248404b8026 0x35bc1a8804a80bb) (w 0x4c00b80951c02 0x2ae31f80048097 0x17600a82c900b9 0x32e0098017012a)) (q (w 0x7f40fc86a50889 0x1c291838b0182 0x5c02580cb0526 0x5fa025c0130c8e) (w 0x191c149800702e6 0xa2c31a857b01e6 0x17402580170026 0x12e00b80950026))))) (q (q (q (q (w 0xcc23b83ad0ff5 0xa2c317859b0052 0x19c44f88d7b0c66 0x12c18180011126) (w 0xa600b80950026 0x1efc37d8b1d0ff5 0x25444980291a1e 0x4c1818001002e)) (q (w 0xa9c02586710c66 0x602586710c66 0x285c338849111c5 0x5c04a82c90602) (w 0xa60008013006a 0xc0431f8703031d 0x238c00b80950592 0xd40008add0ce2))) (q (q (w 0x238c4a588e10026 0xa4c0038add0ce2 0xd400b80950052 0x9f2014c0010026) (w 0x4c3238029052e 0x39442c540298002 0xa4445823f0532 0xd400083010fe2)) (q (w 0x600b80950026 0x4009c0171011 0xce08382b88053 0x1140008e6d0051) (w 0x4c400340298022 0x1bec3da8b1d1116 0x2d2c4e287bf0de2 0xa446e804d11be)))) (q (q (q (w 0x1140008017012a 0xa60088027006a 0x1142bb8a430029 0x224415380fb0c6a) (w 0x5c04a89bb0fae 0x12e000803511ba 0x11403e81fd00cd 0x5c07d80c10a46)) (q (w 0x224202ecd150002 0x1be45e5805d021a 0x155400b80950096 0x4013803511ba) (w 0x368c02e80e48097 0x237402589030026 0x12e0008027006a 0x322033c3fd014d))) (q (q (w 0x48419589d507d2 0x2f6203ec7110f96 0x5c04a8301153e 0x40258011002a) (w 0x32e31c86768097 0x4008896f0051 0x3ae00b86a881d3 0x1424f84e10265)) (q (w 0x642079c0170096 0x1ee44cb8afb0c7e 0x373a080c017012a 0x1dba086c43b0c7e) (w 0x342c24c810d0c7e 0x9c00080f30202 0x87c5198e63002e 0x12079ce630002))))))) (q (q (q (q (q (q (w 0x1aa45a441018c76 0x43600b80011b46 0x4be2c986af0b21 0x157a01fc03f1685) (w 0x78c5e081090862 0x138420b85fb174e 0x4ce0f588c68263 0x14099849b0261)) (q (w 0x2bf454d803f0c7e 0x1f243e687410e32 0x20bc003893d0f96 0x5c04a80eb1b46) (w 0x4400a810d0096 0x1274245403f81e6 0x4414e40eb8cf6 0x237a01fc0f3007e))) (q (q (w 0x3a406540f39912 0x4153803f142e 0x2e9c05080f28197 0x540268a551702) (w 0x4025801100ce 0x1c01f80cb012a 0x40304067802e 0x13472689c480c3)) (q (w 0x26ec030886f01ca 0x9c0208b230f92 0x4153803f00ce 0x1060658017012a) (w 0x9c02e8e4d17e5 0x18e40008017012a 0x32c020863f1702 0x7f422240418002)))) (q (q (q (w 0x5c1d28c9d04ca 0xa9c31a800101f6 0x4053405d8182 0x28cc01f857a80c3) (w 0x2d0c270866480cf 0x540258017012a 0x13400280410322 0x11840bb40a1807e)) (q (w 0xf40ce839d05f6 0x13845d38007010a 0x140508035082e 0x400b8095009a) (w 0x10458980150096 0xff402e4007807e 0x2362003c067000e 0xd446384670052))) (q (q (w 0x44437802700c2 0x12c01f82a7000e 0x3aa000c0010026 0x1ed444a40078872) (w 0x4e60b85988023 0x245c08481030149 0x56000880d1186 0x225200bc1c30f15)) (q (w 0x1ea42df85931106 0xbd2013cb130c56 0x40c09640298002 0x247c22188c4806b) (w 0x6ec41b403d8002 0x127c448403f80f2 0x11943fa40419136 0x4490404b8fe2))))) (q (q (q (q (w 0x2a5437d8c60809b 0x2fcc4e284df0f7e 0x23545f786411186 0x2394256804d08da) (w 0x1760008909123e 0x15fa030c0010af9 0x448840678002 0x216000889880f3)) (q (w 0x23ca04ac00111c9 0x446a40a18002 0x32e000891e814f 0x22ba072c0011235) (w 0x448b40e98002 0x3ee000880c81e7 0x2762086c0011211 0x462541318002))) (q (q (w 0x5160008d648267 0x36f20a6c0011b55 0x415441518002 0x5760008c7c82af) (w 0x8ea0afc0011bf5 0x472441678002 0x5de0008c0082e7 0x26920bcc00118c1)) (q (w 0x46ec417f8002 0x63e0008e128313 0x1e6a0c8c0011c7d 0x4607419b8002) (w 0x1c60008070834f 0x1ca0d4c0010c19 0x46be40738002 0x6f600089248377)))) (q (q (q (w 0x96a0dfc00104a9 0x462641c18002 0x7466f480f28003 0x32a0ecc7a50249) (w 0x2f1403c41e39bd6 0x7c629780ca83d7 0x3a20fdc9af01f5 0x38462341fd9ab6)) (q (w 0x8762f38406840f 0x28210fcdef0195 0x9427d423b97c2 0x93e01283468493) (w 0x3ea076c41701d9 0x378c065404b8096 0x96e14d879484ab 0x17ba138c49f1cd5))) (q (q (w 0x13fc00242779806 0xa0e25e800484fb 0x12144c4bf0009 0x13d4002428f8982) (w 0xa7627c8004852f 0x12151c5010009 0x11e42814005898a 0xa9e23c8644854b)) (q (w 0x141a154c47909b1 0xa3c29442ad88f2 0x88c288428f82e2 0x6cc14042238fbe) (w 0x8a611f82288503 0x37c49582331529 0xa7c14980e88467 0x105c65287888527)))))) (q (q (q (q (q (w 0xafe5a188e28577 0xb3e079859d01c9 0x1c6c2fd824b0871 0xed424342d18e32) (w 0x52168c71905a2 0x10e216ac1250496 0x2aac09181cf0842 0x8fc3828719056a)) (q (w 0xbbe3e4871485c7 0x432171c30105c6 0x33ca17ac12505de 0xad4555858508fa) (w 0x8fc17182f50e0a 0x14d408680fb010a 0x49418085a50b46 0x2f040818de685c7))) (q (q (w 0x108a17ec7190e0a 0x782019c5850066 0x335c1714303820e 0x4c4160865705c7) (w 0x1a218dc63d0202 0x160c24581070206 0x1a18ec5db0bba 0x165c24381cf0842)) (q (w 0x189424282bc800f 0xb0c1c58084865b 0x122407482d5056a 0x1c2c4832d174e) (w 0x1c1438c85bf063a 0xc6c32d849905ea 0x4c408081250602 0x43407d859b0c7a)))) (q (q (q (w 0x6242d285a30a6a 0xb54679400781e6 0xcb438c82ab0912 0x43427083010e0a) (w 0x93412580a485ab 0x2f0416a847f057a 0x14d407d8589065a 0x43427080f30b4a)) (q (w 0x29638c87050602 0x73c07582b305c5 0x14d407d80a50b2e 0x43427080f30b4a) (w 0x19442df87190556 0xaf2003c0070312 0x784083848f0c4a 0x160c18e84a1028e))) (q (q (w 0x13842ed85dd0b0a 0x3ec00387190e0a 0x43407985a50b46 0xb1418140078602) (w 0xbba052c2b5057a 0x212003c10d000e 0x18f409240eb8532 0x62404a80070567)) (q (w 0x3a40de8b02800f 0x1c08042c5810a 0x1cc67e40078312 0xadc34f82b485ab) (w 0x33cc3e484210e0a 0xb443e442e38cd2 0x4c40808b6f0936 0x14d4312810d01f6))))) (q (q (q (q (w 0xbd6212804c85df 0x121a177c2ef01e5 0x1d4418783110cfa 0x105c24d86c919e6) (w 0xc3e23680a68607 0x3ec00083030201 0x1c1778535021a 0x3cc2d185a50312)) (q (w 0xc0e20b810085df 0xc6e29a80e9174e 0xbd40868bdf061d 0x2c8408842f58636) (w 0x144411187df01be 0x3a18dc2a10223 0xbba13ec2a304fa 0x3cc0c4800705ea))) (q (q (w 0x29a003c1890262 0x4c6086846d1a3e 0xaca151c4230cc1 0x242003c189000e) (w 0x15840e04091841a 0x2ec0c2861f0c36 0xee40f981f7010a 0xd5c1a988330012)) (q (w 0x10ec21f8137024a 0x132c1db863d081a 0x166c0c482cf0cde 0x1a6405041c1800e) (w 0x1bb420e833d127e 0x2c9c162822906b2 0xb040748085037a 0x10fc05780c1024a)))) (q (q (q (w 0x10ec177c63d0996 0xb3c08083b70996 0x1c2cd8189034e 0x13ac0e241c18382) (w 0x16140e6812d0cd2 0xadc15a81070206 0x24f217ac7070f96 0xcb636487cb0b0a)) (q (w 0x46c083801f0259 0x3ec19682bd056a 0x189c38485a50b46 0xc3420b86c90f96) (w 0x3a407981a70202 0x1cc09281c1012a 0x118c053401f8312 0x1b431e80ca8237))) (q (q (w 0x132c0c4401f803e 0x184c1f883d88383 0xcb60e08006856b 0xaca197ca95003d) (w 0x121c2c18cf30602 0x2d219ac6c90ea2 0xb1c0a482490d6a 0xcc01a4149882a)) (q (w 0x1d0438481490572 0x161418e87510eaa 0x93412587c90cd2 0x49418082d1047e) (w 0x169427483350c7a 0x6240d382890b46 0x126400380f301f6 0x25419780a1082a)))))))) (q (q (q (q (q (q (w 0x4e40924033865a 0x5260658bf3006b 0x49418082d119d5 0xa240a442b98c7a) (w 0x379404241498932 0xcd431e8125047e 0xab40b28189034e 0x25405084150932)) (q (w 0x7c01984df0292 0xae20a4c0f3000e 0x169c03c853b0b46 0x76c11b861b0b96) (w 0x13f420b8189099e 0x2540a48297066e 0x126407980fb0b36 0xcc28e851f09be))) (q (q (w 0xce00381c1000e 0x1f2438c80ed05a1 0x52620b83010cd2 0x14ec0ed80fb0566) (w 0x13a440580a08383 0x132c04a80010382 0x3cc1448499099e 0x7c019818900f2)) (q (w 0x118c05041c1800e 0x874053880b0573 0x19bc26580950382 0x1c2cd80330312) (w 0x7dc11c4033803e 0x10242f381c18c36 0x3544636421d8106 0x6d405385270572)))) (q (q (q (w 0x8e42b9860b026a 0x19bc019801f1982 0x219a0dac59b000e 0x15840aa852d02ca) (w 0x6d430d861f0b4e 0xcc003866f003e 0xa6464041558b36 0x240928085047e)) (q (w 0x103420580a705d6 0x196c07982c102aa 0x166c01980070cde 0x2140d38a5082ab) (w 0x55417482ed024a 0x166c003866f0cb6 0x2c9a0aac3030066 0x6646368c670446))) (q (q (w 0x10ec054800f0b4e 0x66636482f482cb 0x8fc0ed81a70b46 0x30405f808505e2) (w 0x3cc16080fb17d2 0x28420e81250602 0x196c10e863d02ca 0x40400f80330cde)) (q (w 0x1c2cd8155012a 0x168c2d2819882ab 0x8fc07980fb034e 0x169c6364199810a) (w 0x5540c441b5801e 0x107466b819882ab 0x19bc32d82c10142 0xc042cd81010066))))) (q (q (q (q (w 0x1c0c4863d024a 0x10341cd8ce68333 0x4dc4958a031066 0x19bc32d8be90876) (w 0xcc2cd8199026f 0x7c003818902aa 0x4042ad82ac8333 0x1fc10b821d8a4e)) (q (w 0x85e337840d026a 0x85c30d82250439 0x1fc337840d026a 0x4944a48084826b) (w 0x18403182eb0012 0x85e0c8866f00f2 0x19bc32d8199026a 0x1c0c4859b0066))) (q (q (w 0x196a09ac155003e 0x166c019866f042e 0x6660aa80070312 0x2820e0c40d0381) (w 0x4dc0928101050e 0x14ec04281990c7a 0x704053800101e6 0x196c09a801f0bea)) (q (w 0x1c0c4866f0066 0x7e0aa80790b36 0xbb420582390c35 0x4d42fa801f0012) (w 0x1c337865b02aa 0x7e2cd80330312 0x1841f682b50c35 0x2417680630472)))) (q (q (q (w 0x1024041866f0cb6 0x8fc61982e280c3 0x18f408081250602 0x168c03c853b01f6) (w 0x196c16080f30b4a 0x21420480010cde 0x5540c4801f00c2 0x7e2cd80070066)) (q (w 0xb3a019c4e90291 0x1904443401f803e 0x18e320812480c3 0x390461c818d0ac9) (w 0x24f42a685f10b26 0x1d8c3bf85ff152e 0x1ab4390878f0f92 0x4d611e871b153a))) (q (q (w 0x33ba0aac46d0219 0x175c32c4189866e 0x17840d586d28333 0x73c15e41ab8626) (w 0xb1c08281a8842f 0x3ec09783b3002a 0x7c2c981cd0b22 0x25200ac12501e6)) (q (w 0x1d62082c0a708c6 0xadc45b412f82c2 0x10ec0c841cd94d6 0x7c29d87210686) (w 0x2a54050421d8b02 0x8e626f84e9044b 0x3ec09280730292 0x73c2768014850f)))))) (q (q (q (q (w 0x3ec09283010292 0x160400f8591076a 0x1c1c3be8d2d0c7a 0x12642c0801f0d92) (w 0x132c04a841703b6 0x133c2ec853b0512 0x18f40ed8286802b 0x126429d85d9002a)) (q (w 0x133c26580950512 0x2842e5898e802b 0x15cc206808b0c2a 0x1f2c3b185cd014e) (w 0x7c0d386c9153a 0x133c2e1866f0b02 0xa242658095082e 0xc34039801500f2))) (q (q (w 0x73e31e812501d2 0x147420681050449 0xcc05042258996 0x8dc0f2403381f6) (w 0x187c30a85cb0066 0x25414484990cde 0x133c2e181db0996 0x69c0e7863d024a)) (q (w 0xce0e782250b02 0x3dc51382a10109 0x1d0c21b80af01be 0x4142e680a10ed6) (w 0x15cc02280a70322 0x4940e781a70066 0x105c00a80790c7a 0x126414484cb012a)))) (w 0xac581003e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,128658296471663),(2,139103053717594),(3,128657893818477),(4,139101912670389),(5,968378385838825631),(6,1387139475112747028),(7,13825851550),(8,1387237340171026491),(9,71939794188740099810328746),(10,9335137992517119574123),(11,201765618565150),(12,13087637669),(13,15495828038394059333636),(14,342309858047131666),(15,15704457325),(19,579425458261558672401073897514),(20,9298212981918336483396),(21,14647012061241271402500),(22,1787965339641208836),(23,886396200846176695743599067140),(24,127008694264015),(26,8053801018),(27,69293757928313710034762203558450749470),(28,1396182411851030583),(29,11437260579666835709971),(30,138550948364341),(31,959376684813295778),(32,9298167918428433375284),(33,17717329929),(34,1638537),(35,14943574136288721600516),(36,8523404686582072402041),(37,14363033605),(38,15034138836),(41,7870337533855223367627615618088964),(42,126450683060277),(43,562984041973194756),(44,563010432735363132),(45,1711436583582212125),(46,9298244509867460690040),(48,129204696334388),(49,15771566138),(50,15034138745),(51,16108036296),(52,23576857594774246886965252),(53,8892375605648637223070),(54,15704498285),(55,1247544377795076114),(56,117661972774970),(57,102266796179507),(58,210030746722351),(59,7859128195660420448312),(60,15436021862),(61,139102516510868),(62,126940753244259870287724590),(64,1035944475950522470),(66,12080578612),(67,1711436585461620827),(68,1013427027637084332),(69,1085494518890553545),(70,127558852731081),(71,8781713157805254959274),(72,23576378033471526839533598),(73,117110606307492),(74,14228062292),(75,72846488553457669969150128),(79,1243039682212888597),(80,14362280022),(81,14020534418896506036332),(82,52174044726973498320237012163330654212),(83,13422755912),(84,123709488029855),(85,1925210),(86,69294386158116081572222012522980687876),(90,6896702635951683641015367725449234),(91,1243039678521843730),(92,106664775925909),(93,117111008805013),(94,9335137992517187444937),(97,123709353795741),(98,1135039062929571936),(100,3542126168214151086108),(101,16912449656),(102,2170443155347414701820859834843140),(103,1135039059976421500),(104,1252047977422446610),(105,210013231177783),(106,106663500832919),(107,14094753658283474944031),(108,118210520432791),(110,1697904342478553143),(112,8892371098751414640823),(113,8818602140153620652183),(114,16107110512),(115,16107659373),(116,12214796342),(117,12080578617),(118,12765628835850292469837),(120,4612127421773908451378),(121,15704457322),(124,1013411083510341768),(125,983045),(126,1752110268680986670),(127,1333126516355489800),(128,2072666),(133,11437233557519181668374),(134,15033368672),(135,436900295172644920),(136,8523364138240628416693),(137,69288098611140460453352136186829979652),(138,8892375605648368885942),(139,792310642240285458700326780955),(141,109959216554069),(142,195720251023433),(144,1441185969377509405),(145,7017978670445036409790575547867140),(146,12483231802),(149,1441220604396503085),(150,1747438439814627332),(151,1571798054347177988),(152,8892371098201658163285),(153,65977208004662),(154,279807698323514003392471425077),(155,42041724011789664612508143797973663927),(156,1531994),(157,940942035618988395768832237604),(159,954873084380127286),(160,4612172457220762148926),(161,544992183921860630),(162,8855491097761027751988),(163,1769956437951479812),(164,18279055402534844832468970962428461060),(165,7018411948854286449054533474811925),(166,15034138824),(168,131953879056504),(169,940872211925049781172272726020),(170,123153356070985),(171,959370086938222756),(173,264946674236686412472698241028),(174,25234849898),(175,8855491099952534732856),(176,1805985234970443780),(178,40047679166778550738654379493327061175),(179,98964436090941),(180,963214068725200084622234615838),(182,1297089471455674396),(185,12214796351),(186,220457316237342),(187,15533122346360974778418),(188,1396242340536844347),(189,963880283500650548),(190,231454446247989),(191,927846539149631608),(192,13909408043658937589764),(196,123709488218286),(197,520009944958878572860203923088322085519390),(199,109959216537669),(200,116561655300165),(204,215511863255070),(205,1135009368732713052),(207,63140865380791959980438915659935744004),(209,208919759659100),(211,15704457315),(212,36270652577777240387076114),(213,6912663599),(214,732949363068074820290539274248),(216,104465886920853),(218,8892371088304913178782),(219,563010433809350718),(220,126455515504805),(221,123159664590943),(222,12215287865),(223,126038338654803130382508082),(224,633898146676459634462482210990),(225,224855362748446),(226,213860246470686),(227,217708537167902),(230,777491029065567685933537919002),(232,128657089167466),(233,6369414459848786694579663816376346),(234,1058459173606678686),(235,229256563843149),(236,116561655840826),(238,39549299812854413521669203224308408494),(239,1441185969377484837),(240,215509513912350),(241,138552828133500),(242,123709488029870),(243,15495828005958063661060),(245,126455917625401),(247,233653402034221),(248,138553499238524),(253,14227791877),(254,117661972742198),(255,954865387798429759),(257,4464382312605236477972),(258,118781573882037241345441796),(259,8892371098751414640694),(261,1342104577746755623),(263,227055661441083),(264,14353170208199186464772),(266,1788045606406217762),(267,94904624722235779904200730),(268,1657393389933142093),(269,127558852419759),(270,66498299316924874498916402),(271,138553499222140),(272,72846562344937564434727083),(273,118209782390959),(275,138554236698682),(276,29621708116834920140546068),(278,1720571877149917263),(279,1697925783156621341),(281,118210319286455),(284,100613367783515),(285,25234686038),(291,1787965338231652356),(292,3136257265096450080786),(295,14499451614501533876242),(297,126035128862781461175377924),(298,1135006070466248802),(301,13135468955694468079661),(302,4612127416274538373124),(307,33551639439835496391606276),(308,8458710699116233602738718129750020),(310,225330175238654026754770034692),(311,64684172618651991707910194),(312,68725987041339),(313,1769950939722170372),(315,118790096345335697382801426),(316,132506654990537),(317,14094366441084967092286),(318,122609976328282),(319,14499703851815465615364),(320,1044962119492493475),(321,123709890928730),(326,1270046982769172501),(327,1013431975908974682),(328,441402797100326962),(329,1491001),(331,123710025162842),(334,123710024704090),(337,1752110268949184542),(338,1008928925903208539),(339,138554170097755),(340,9298167940975871361115),(342,1004420378473513051),(344,25636356143),(345,16979525690),(348,117655797932105),(349,4612127421224354021426),(351,1080992567657341012),(354,11364014103501365280788),(357,237712598388891330329757057028),(362,3772978832725343890813789395181623),(367,208915598319661),(371,1878054926387961875),(375,42041399436281696401849460413415833691),(377,1711436583984865309),(379,563003835665784909),(380,208915598581789),(382,1032471312683530551535730122781),(383,11806353088777319522335),(386,4612095893827939188789),(391,109959216635989),(394,14094708618988599263263),(397,1040449723906318517),(399,544992183921860658),(404,23576857671343687828996100),(411,123710025162926),(412,843823),(413,128451984265228652957433923),(416,66526762197048),(426,563016480384811037),(428,112163609419970),(429,231454446280772),(430,208922913775675),(431,127008023060575),(433,100067638239284),(436,123159530913850),(438,1486240109874995269),(439,1053911040402358328),(440,12027736550504854519879),(442,123709488226505),(443,13356577748428912558122),(447,1711436583985127477),(448,1035941177416278210),(449,216060678782980),(451,1878047777616207907),(453,117110606323893),(458,195719647174733),(459,1769961388371099652),(465,571996308160109676049000472628),(469,139103322153141),(475,9335137998564702724284),(478,66524010659860),(479,14094348402495188680798),(481,169881056796727),(488,255041944849009797557095907332),(489,1765621064811290657),(490,1860104847563882551),(499,138551015473258),(500,25636331551),(502,9445818463006825767088),(506,1044962120968954014),(508,1135009372893577279),(509,207264049455166),(513,12396644407632502292552),(519,8376912496917237589239450678476830),(524,13577938677306045087852),(529,213862461562910),(540,225328059175747842285173432324),(550,14094708654722727190559),(554,114856808138283408859815994),(570,102816417660980),(584,563012079989522488),(585,115456548321307236879417374),(587,1720507014756220990),(609,1053968770869878868),(611,1035945570160394325),(615,139103322218668),(616,139103053717676),(618,1711436584387567645),(619,1711436585058967643),(621,29017724957496355705962526),(622,563000536660877316),(627,8518921544236074624317300536606724),(633,307042983687591149205452980228),(648,118210252169397),(650,567652135047507518371654696788342237003780),(656,37782326334113491792052244),(657,117110270763172),(661,1135039062929211444),(670,1080981572541161584),(671,196819964190755),(672,68010010358603125854814358),(676,1720550983542964255),(689,126456320278591),(690,235231277369251942769885536290),(691,544997683426353208),(694,1752110268949422126),(707,1603335349118459940),(709,37781219511453021240590340),(711,68010010345082981123899542),(723,132507192058014),(724,1720507014487425118),(726,227054654545955),(729,1603343595455750197),(733,7382818871),(734,132507057873052),(735,3416427),(736,139104396091548),(738,69293758047160185673788709002958569476),(742,1603340848153141321),(760,195720250826797),(761,62129588224062),(766,1657386792527847503),(768,115455957953430488042815518),(769,237712598388891333078536126468),(772,1720477324317409332),(775,1135039062928752751),(776,131957099790447),(787,237501088940082),(819,481941791286214694),(826,1720491618371223636),(828,23576488659887275137712132),(831,208922913775708),(832,237712598388891330330898038788),(836,1053959968133062742),(837,563016481123008565),(840,3547457),(845,29017208394613598349279262),(846,181974409265182),(849,129660910084843282132140099),(851,1053968769125048378),(853,1032473126219815922666714988611),(857,3219733),(860,138554169589859),(862,274851403513696068247367155716),(863,1801487131961647122),(864,3186971),(868,231453774987314),(869,71939794188728552522105002),(875,27918278712),(876,8781695141206379839646),(878,3186987),(881,66524480495669),(884,235302065684530),(885,3514715),(888,3449141),(893,3449143),(895,25636380703),(898,3416379),(900,3547451),(901,131407411994782),(906,210013231210555),(908,3416411),(909,229254751731762),(918,3187019),(919,3219821),(924,563016480049291320),(927,3416405),(928,3449173),(933,767594764003532456677125578802),(934,4612172439626495483952),(935,562999987039543355),(943,3514721),(963,1603410125640269892),(964,1711436583985127484),(972,1085494518219350199),(975,210013633601583),(977,195720318345261),(981,563016481458847800),(989,4612231004014105788445),(990,101167217787028),(994,8121073719),(995,1878054926186668087),(1003,27984879669),(1004,99517682000020),(1005,210013633912911),(1006,1387139475112828948),(1007,118209782390950),(1027,25635856415),(1029,123709488226487),(1031,210012828524606),(1033,8523364145387386757278),(1037,210013231210551),(1049,1013427027637010588),(1057,8389451821),(1059,1035945576267456614),(1063,13209003792540432826438),(1065,10182981060196852531221),(1073,113262516822174),(1077,1135039062929375304),(1081,196819762864198),(1085,1630365194897940554),(1089,66527702040629),(1172,14295793845),(1173,14430027959),(1175,1387175209643450404),(1179,127008492937417),(1181,208915598811189),(1182,210014103363639),(1183,3383607),(1184,3088695),(1186,959377234099372213),(1192,3984978655114875707442),(1193,3481959),(1194,1135039055815106663),(1198,195720318378052),(1200,121510263562434),(1201,1630371791967707210),(1202,139103254085690),(1203,1630365194897940522),(1204,102266796671027),(1216,11363577186163292930067),(1217,127008023060630),(1218,1396148323836420118),(1222,195719982514212),(1225,4464621033075992297528),(1226,544996034964029478),(1227,3383679),(1228,3137913),(1229,544997684231520312),(1236,210013231210558),(1240,14094393464880950100040),(1243,1080992565509857332),(1244,25636487215),(1245,3416445),(1248,58830785069094),(1249,3481897),(1250,208915598639163),(1252,210012828524603),(1253,117661972889721),(1256,51681207738421),(1258,25636233278),(1263,1612345298024849487),(1264,25636511791),(1265,25703686200),(1268,3449209),(1269,25636298783),(1271,1040453574143320214),(1275,3416421),(1276,210013902397502),(1277,9445818460808339390639),(1278,66527836225592),(1279,7220805242965799401654538937630748),(1280,3416373),(1281,1035941177416278213),(1282,25636249679),(1293,196819964190790),(1297,210563053944868),(1308,23892639749),(1312,14020561426196525269084),(1313,208915598811195),(1316,25636356151),(1320,53881573171253),(1321,208915598639157),(1323,1720477324317278260),(1327,1008908583192756275),(1331,195720251088973),(1333,963872586918969395),(1335,1603350193397932105),(1339,13577312604388260913200),(1345,11806461176817845182512),(1347,107605761446326966176481300),(1350,131405465313438),(1351,544994935116857380),(1354,14899929271),(1355,210014305083486),(1357,202317723713644),(1359,7584178238),(1361,25233924149),(1363,1387141674337476628),(1364,1860040527677186101),(1365,1414164371814653978),(1366,196825936879654),(1370,3449191),(1376,195720318345269),(1382,202317723713643),(1383,1657393389933281360),(1386,25569468472),(1387,563016480049299512),(1388,563016481123303480),(1392,563012083210747952),(1400,210012828319775),(1403,131957100691567),(1404,195720653922357),(1405,25636487227),(1406,3481969),(1408,195720318345284),(1410,1720437187243892823),(1414,3449189),(1415,202317723697232),(1417,15705358435),(1418,851282596235452572),(1420,25502392365),(1421,1396148323836420134),(1423,1053944575775555645),(1424,122608365813934),(1425,210019204644958),(1427,112712626946228),(1430,1414163272303042586),(1434,1135009372893061174),(1435,210013902397534),(1436,1720433888440623195),(1437,127558852591727),(1438,563009333357953084),(1439,14093794414105383624759),(1440,4612172461069388365874),(1446,123159531028601),(1448,963886881912594516),(1449,210013230948383),(1450,210013230915615),(1451,11437481256048577101871),(1453,1711436584387518493),(1460,1135017065582633045),(1463,25636356155),(1464,544997684500004920),(1466,1053968771004678230),(1470,14295670877),(1471,14094276341596508635188),(1474,11363577186163293044765),(1480,195720251236397),(1481,1135039062929473620),(1484,1878054926186668085),(1489,1008908579233333342),(1491,441404446032224311),(1497,11363685296194319745077),(1510,118210252177591),(1511,210014305083454),(1513,66526561099835),(1518,210013029621791),(1519,127008023060663),(1520,3080313),(1523,1085496718383702214),(1524,139103322153108),(1525,1387175209643450413),(1527,1085496718316462281),(1529,68725785722939),(1532,210019204644974),(1538,128657222557782),(1540,68726725263419),(1545,9445818456959444811977),(1546,15348659377334850609202),(1552,1053968771675185248),(1553,14429904967),(1554,1071983719337238694),(1556,1008905280698359860),(1559,128654940856372),(1563,1603343596932210761),(1566,115465402717925824784883744),(1568,14429904991),(1582,208915598368813),(1585,195721459195949),(1586,229263006474299),(1590,1071983718196240559),(1591,563016481123033144),(1592,62129588387908),(1593,123709353722004),(1605,954863184681533497),(1608,8486457105753718923357),(1609,209464213651524),(1619,1135039062929260602),(1623,210012828524599),(1624,4612172440176251281444),(1625,8389492789),(1639,14094708618988599263279),(1640,1053968768722395188),(1643,14765695157),(1646,1711563579859771445),(1647,210010881908759),(1654,441402797100351538),(1657,4058725100662133604402),(1659,1711436585126027349),(1660,1053965472335077482),(1664,1441211808303480877),(1665,1071984270166646959),(1666,210014305083451),(1668,68726859595835),(1669,1711499812279394396),(1671,208915598770235),(1672,25636429871),(1673,11437526295343385591830),(1677,563009333358198839),(1678,123157786034228),(1679,132506655056073),(1680,900818889641467956),(1681,963869284424654900),(1692,107605761603952953134563373),(1693,66527835938872),(1694,196270409736254),(1701,109961901424788),(1708,68727597834293),(1716,1080992565913092202),(1717,138550545711141),(1718,4464377809005609107476),(1720,1080992567657357396),(1721,8855491066420986871864),(1722,1720503715952541790),(1723,963880283903303738),(1725,126455917600820),(1731,1135030265761988703),(1732,15385080012813586153514),(1739,138550679928895),(1742,51680737927190),(1747,13135216819544397938756),(1748,9298240000219713241181),(1753,767595366769121160316886384678),(1759,126456051843135),(1769,231455587131428),(1774,3137657),(1778,104465887043743),(1784,15385080012813586194474),(1788,14094348423386178084960),(1791,1135035764393869423),(1792,102266662002749),(1793,1697910941091848245),(1798,128655343566911),(1799,900822188176351290),(1805,13209003792540433301628),(1807,25233924151),(1809,918837140468826260),(1810,210013902397499),(1812,1053959974776938602),(1814,138550948364351),(1815,12483739711),(1817,963872582959538234),(1818,963886880973070394),(1821,1080980472224227440),(1824,199019188805706),(1829,1720507014755827806)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2472325 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5243e481cb1be1 0x304a019c3010cd2 0x19bc10e8b3f09be 0xb5409240f7802a) (w 0x3342c9410581d2 0x160400f80fb0b22 0xee01d80b6819b 0x1ea0a4c4e113f9)) (q (w 0xa2c132826303f2 0x134c66b407b8182 0x24a41a1895c839f 0x1f2c586801f01e6) (w 0x335c00280e91036 0x76e31c83ab021a 0x76c26882ed0715 0x2c1446041db99ae))) (q (q (w 0x13a44078b6f1c1a 0x23c468288b6843b 0x35d210ec21d11de 0x1f14453422589c2) (w 0x3745f042379842 0x26a206ec8a71176 0x18ac71787a7132e 0x534223863d01ba)) (q (w 0x132c0ed807b0716 0x123203dccd7000a 0x37e448240dd8c4a 0x18f47174263844a) (w 0x2c4c51189a884cb 0x19406c8983046e 0x11041a1835304ca 0x335c00284d1032e)))) (q (q (q (w 0xe2c5f48093030e 0x18e403d81db0182 0x1ee18088c0800b 0x22049c3011175) (w 0x259a002c005039e 0x25a46b640098122 0x5140de863d02be 0x2bc21d8343000a)) (q (w 0x24631c84cb17d2 0x17cc63884810269 0x3cc00f8611034e 0x214074863901ca) (w 0x40421d8343000a 0x246265809102e6 0x2dfa06cc35f092d 0x30bc137413586c6))) (q (q (w 0xedc1608202828b 0x6f405780bf0b82 0x57e31e800512d2 0x18e42658145087e) (w 0x1431e89690202 0x516048863d1c5e 0x31c31589411309 0xcf4442888708b6)) (q (w 0x10ec0de835902be 0x2fc2e083b7164e 0x1431e84cb087e 0xbba0a2c091028a) (w 0x2fc2e083b7034e 0x4040a2843f0876 0x51626580910c72 0x186c05d8a8d0309))))) (q (q (q (q (w 0x7e41a98be907da 0x10ec1788b1503e6 0x5c40b785c1076e 0x18f405e840d0a62) (w 0x140a280910cde 0x26dc4ae40918996 0x2c344f48aa3112a 0xd0c080821d0f96)) (q (w 0x132c21d80050c7a 0x1431e81510c72 0x18ac4cc85a8828b 0x57e4c1845909be) (w 0x616501806707e9 0x140c2815f02a1 0xa1414581b1062e 0x3c5f480bb035e))) (q (q (w 0x24ac19e80a91016 0x51406f84cb0876 0x13a452b40bb8122 0x120c0e64145911a) (w 0x301416183011552 0xa420a8c4e9116e 0x28409281a7047e 0x14d4114415f810a)) (q (w 0x2bc23588d11166 0x2fc2e083b70582 0x18f431c817b17d2 0x2ec080841d000a) (w 0x6145358202830b 0x18f4002817b0536 0x17041db82c1015e 0x57c05d8be9017e)))) (q (q (q (w 0x1431c863d0202 0x20c1fb81c082bf 0x5bc2e082ad076e 0x2f4206853102e2) (w 0x57c080866f0996 0x5941db40838176 0x2fc19e83810b82 0x2fa431e892b1016)) (q (w 0x24405d84cb0876 0x2fc2e040bd8106 0x132c0708375026e 0x2ec04180bd17d2) (w 0xf0c07440838122 0x29244534091858a 0x2f6041814c8177 0x2e6205fc3411175))) (q (q (w 0x42424183d30706 0x1a4415b8a83064e 0x1e9c3d98705132e 0x24c161862b0f52) (w 0x1ff452f88bb1122 0x2fa084c29f09c2 0x40414f810908e6 0x4de00280830c7a)) (q (w 0x4dc45989e30e29 0x40414f8109017e 0x2fe00280830c7a 0x26401d82ff00dd) (w 0x367437d82fd0d22 0x2443e587c90fa2 0x2141618b2301d2 0xee27081250602)))))) (q (q (q (q (q (w 0x2bc12c820f0dd9 0xfcc15281591a96 0xec49580df152a 0x20c0868447084a) (w 0x214092823f0586 0x2fc0428299000a 0x18f405e80050202 0x1be04180648077)) (q (w 0x1c1438d84831555 0x240c299862b0f52 0x297c45d88910126 0xa7c26f84e1126e) (w 0x2f7c31c82248123 0x4040488ba31646 0x20c01d863d00de 0xee14f89e3000a))) (q (q (w 0xc0408084e113a1 0xec0428125021a 0x1631e8083000a 0x22015c2410055) (w 0x2f3c2e785fd029e 0xb40e34009952e 0x1471d80e48077 0x173c61b867480df)) (q (w 0x265c3d489f71362 0x2572041cbe10f4e 0x2540c783011a7a 0x1bc041801f024a) (w 0x19d2037c63d000a 0x1bc0e840839bba 0x5c2f1406f800a 0x19e033874a802f)))) (q (q (q (w 0x1ba048c0051395 0x1424300406f8c72 0x26632088b48127 0x5fc2f5837d03b9) (w 0x1429e40af862e 0x2fe34488f0817b 0x1a6a004c3870011 0x264c5b88a05069e)) (q (w 0x874396836c8213 0x16fc4cb87371c82 0x1e9c1ee83c70806 0x27f45b889930f52) (w 0xe1414f85cf0c56 0x142400280bd1c52 0xafa05ec63d00de 0x2f405f800508ca))) (q (q (w 0x4941808a9e817b 0x2f405fc0f301ca 0x35c404140bd8c7a 0x23041af8b6e826f) (w 0x2bea0a6cddd15ee 0x566460814d1bba 0x2fe45e782fb0a21 0x2dba0afcddd0b9e)) (q (w 0x5743d3899701b2 0x5640af88bf1c1a 0x56614d8d3a81b3 0x53644b88c1029a) (w 0x35a20aec337126d 0xc2c084415f8b9e 0x27843048bcf0536 0xe142848ddd0b3a))))) (q (q (q (q (w 0x22fa084c14d02be 0x57c084889502b2 0x36606c8137029a 0x1bc31e80bd017e) (w 0x14a037c639000a 0x18ac3d48a01038a 0xde4636815c80a7 0x2f407189ee817b)) (q (w 0x2fc2f68336817f 0xa5c54a40bd817a 0x265c0a88134817f 0xebc08a896081c7) (w 0x7d43ec826101de 0x133c32b86550c3e 0x3c002816f0a62 0x1034337857313f6))) (q (q (w 0xfec5ba40ef84f2 0x38bc07782930c56 0x24403781010c7a 0x265c0718b228123) (w 0x38e3d487a70e0a 0x1194676853511c1 0x25a408080e30476 0x14048863d1c5e)) (q (w 0x14d424940918c72 0x120c10b40e3999e 0x9140e3871b042a 0x1c1447088b50bba) (w 0x1c6c12281d881df 0x38a077c0ef082e 0x27541f480ef0c46 0x265c49f8bf91646)))) (q (q (q (w 0xa542aa87a90f4e 0x4fc2fb82950c56 0x1bc08080050116 0x24631e8e2f0122) (w 0x2fe420b87c70d4d 0x1ea43d3899704f6 0x14080862b1c5e 0xa540488b130c7a)) (q (w 0x27a4149862a81c7 0x22ac45489f90f96 0x24431e8e2f01c6 0x41c13340918c72) (w 0x1634091848f094e 0x176c2ee80a50396 0x3ec274810501da 0x40420a8073024a))) (q (q (w 0x189c37487090dd6 0x29a052c073082a 0x25400f808b12a2 0x294050810101e6) (w 0x254037863d00e6 0x69c0798173000a 0x1f2407b408b8122 0x1cc0808417037e)) (q (w 0x22c03c863d024a 0x3a4002809500de 0x22e31c809101e6 0x24645a8bd311b1) (w 0x40c25383b501b9 0x108c0e3812d048e 0x2bec1f489d50bba 0x265c2d68a67049a))))))) (q (q (q (q (q (q (w 0x27dc38c871b03de 0x8ec3d487af0f4e 0x1fd44778c05116e 0x4040488465082e) (w 0x38ca052c0050c7a 0x18f404880a50602 0xc6a052c101000a 0x38e04580a50c7a)) (q (w 0x24bc555818d04d9 0x177450087051732 0x18ac04187a90bb6 0x222c29a83010536) (w 0x3b63f888e1116a 0x4429a8aa91a41 0x1e9c50084171c1e 0x3840768be10f52))) (q (q (w 0x18f408080a501c6 0x46045806f000a 0x23b2041c4c30105 0x13a447788b71c4a) (w 0x119411d40a59aea 0x38e05287cb13d2 0x3b628882a10465 0x22c002808301c6)) (q (w 0x20e31e81010022 0x130c14d89e30ce9 0x119453540e39116 0x105c05287cb0d92) (w 0x22f4701862a814b 0x21ca077c89303d6 0x3de3d789531846 0x3dc44a8b99117d)))) (q (q (q (w 0x2940778be10f52 0x20c07184171626 0x404008808b000a 0x161c01740118c7a) (w 0x4631c80108107 0x332052c53514a1 0x92c12687c90b7e 0xcc6798669094e)) (q (w 0x14ec180801f01f6 0x1852019c41701e6 0x5bc0b885a70b82 0x29c20685730a62) (w 0x25433780a108c6 0x3b40528084819b 0x105c31e8125019a 0x1404a808b0202))) (q (q (w 0x4403780f3002a 0x49411c8032802b 0x1e400081010c7a 0x4404a808b002a) (w 0x194008c639000a 0x1ea42df8008802b 0x1e9c4cb87af15fa 0xce0b986608013)) (q (w 0x840118a870fc1 0x2bec4b24021804a 0x1532011c7a7132e 0x117a012c5a503be) (w 0x1f7c06f819d155a 0x1a8c238837080df 0x1c6c0168349076a 0x105c29a87a90f62))))) (q (q (q (q (w 0x155446e87fd17c2 0x71c3948049114e 0x13b427585dd0386 0xb627084e911d6) (w 0x2414016802317c1 0x4042708011000a 0x265c31e82628047 0x4040118be10f4e)) (q (w 0x12400a40238022 0x22840248064802b 0x2cdc524800511be 0xb63d389970022) (w 0x29240028015114d 0x240c00887a7132e 0x265c59b802d08de 0x1467c80110f4e))) (q (q (w 0x565f080110046 0x8e037822304f9 0xaca016c1310099 0x105c27080e9174e) (w 0x440868005012a 0xbec0ce866680df 0x1f2a045c5110fbe 0x22c59c808502fa)) (q (w 0x13840378bdf00f2 0x11b40538011021a 0x3cc0d38101009a 0x540868095000e) (w 0x2282002c011000a 0x1802003c8dd1036 0xb1c1934011862a 0x18e4002401582d6)))) (q (q (q (w 0x1c23780ba800b 0x784068810a80df 0x17c4004408b8d76 0x263d489f70b3a) (w 0x29611181b90fbd 0x24da05dcd1f1699 0x347c44440cd852e 0x3462328471111a)) (q (w 0x842071c29708b1 0x33744c0812d0492 0x28041c382df00b6 0x2a8c3d489f71376) (w 0x78c3fa805b8326 0x1423280d10536 0x235c3f6805a81df 0xa6c23880ef1a3e))) (q (q (w 0x2382068c00501a2 0x1ea412987d70132 0x239c14d80998c56 0x142406887f11116) (w 0x145b440d1800a 0x15e0b9805681df 0x1bc42a88433154d 0x59c32687bf161a)) (q (w 0x32c00f81a70532 0x3440428193012a 0x103c3dc40f7800a 0x1b6409e81670f12) (w 0x2ac68184a509d2 0x17dc07b85810bca 0x15cc20a80cb0aaa 0x2540508463014e)))))) (q (q (q (q (q (w 0x97207bc00501a2 0x1406580fb034e 0x5cc18280aa8203 0x105407b80e90202) (w 0x25404280cb0142 0x137207bc00501a2 0x3ec06f80e3094a 0x15a080c0050196)) (q (w 0x1407480cb01f6 0x25404280f70202 0xbe42e2405781a2 0x254c4cb822d07d2) (w 0x1ebc3d385b71376 0x12943158ad90f52 0x226c06f80e3053e 0x144498d7b0fc2))) (q (q (w 0x19fc217854a81a3 0x27dc44d8d7b00da 0x4b207bc0051376 0x33dc0f682f901fa) (w 0x265c07b80ab0f12 0x1ea43d389bb03ae 0x6f4442862b0356 0x348c44d87e101a2)) (q (w 0x34600280571126 0x14cc4088d6b0105 0x140f14083800a 0x75c11684e681ef) (w 0xb7c26381018a66 0x26ec4a989971472 0x1ebc3d389e913ee 0x15c07b862b0f52)))) (q (q (q (w 0x38a081c0d10536 0x20c45880df07d2 0x14299822d047a 0x22c4226808a81c7) (w 0x106c1cb8297152a 0x8b4071871b082e 0xe1c4a98997127e 0x1ea43d787a713ee)) (q (w 0x2044223829b0c56 0x1448980050a66 0x27dc51c805a8117 0xa6c02b862b0f52) (w 0x15c06881030116 0x34614d888a8117 0x239c3f885090131 0x22c44580d1000a))) (q (q (w 0x12d405985208117 0x12cc17b409985c2 0x38e320801e81a3 0x32c659823f024a) (w 0x40e0458005010a 0x59c15d80ab0051 0x1e429980950196 0x1408180570116)) (q (w 0x109c21780f08053 0x25404280cb0052 0x22c02b80790a66 0x16a014c0050206) (w 0x16c48540578ffa 0x30a4002846f0ffa 0x347c026405b8052 0x1f6c37f85c48117))))) (q (q (q (q (w 0x254c4cb82df16b6 0x1ea43d787a71376 0x1fc404588df0c56 0x222c00288e711ba) (w 0x2d3414f802900b6 0xb404a405b8052 0x1e2016c05b0052 0x17400f802d1582)) (q (w 0x12b452987bf161a 0x4340658085012a 0xa6002805b0052 0x129423283a31119) (w 0x226c01488970f56 0x22016c29f000a 0x263d389971a0a 0x246407b80bd16d1))) (q (q (w 0xa6c48e862b0012 0x4b2004c0050052 0x27545c281c50b66 0x22c46cb823d089a) (w 0x24fc12d89e10012 0x1e9c4fb8a01132e 0x204448e862b0f52 0x14016829b0052)) (q (w 0x38ec1bf80cc8013 0x26ec6ac846511e2 0x2414d862b0f52 0x14a004c029005a) (w 0x3444116830b0106 0x247448986610a66 0x265c3d789530c1e 0x1ea44fb8a390f4e)))) (q (q (q (w 0x14295829b0c56 0xb7c080890e805b 0x28e40168d591376 0x27a44fb8953132e) (w 0x18ac3d487af0f4e 0x24002852b0536 0x356447140098052 0xa4004888b11ce)) (q (w 0x1410f8009800a 0x30a42378056805b 0xb614f802d0012 0x1ea43eb813906d1) (w 0x23743d5862b093e 0x222c01488e30012 0xa7c002802d11ce 0x1f5c67b80348013))) (q (q (w 0x16ac04a80851376 0x24065802901ca 0x2814567402d800a 0x10da02bc1e10332) (w 0x51c13b834f0162 0xd24139405b840a 0x2cc04c84370486 0x16e1cb805b096a)) (q (w 0x16c4f0854900ad 0x6340ca8b0d0e82 0x59c49d8cb10f7e 0xb4387878f0f92) (w 0x16ac04a808501f6 0x24065802901ca 0x240754029800a 0x7a416540098052)))))))) (q (q (q (q (q (q (q (w 0xa6094854d072a 0xb607086410289 0x19042498301110d 0xc4054800f0402) (w 0xb4444846b111a 0x265c44b855507d2 0x10342b98220805b 0x168401680aa80b7)) (q (w 0x226c31587a700da 0x10c0d6402d800a 0x223440783090642 0x9ac2aa838501c2) (w 0x11d2041c695132e 0x2a400782010ada 0x2224235888d0062 0x51c09686d10106))) (q (q (w 0x225c3f084a9008e 0x226c7008b19132e 0x380409c80050252 0x226c0168ad90c9a) (w 0x270c3d489bb0f4e 0x3e002862b0f5e 0xac400b83231879 0x5244d484d715ae)) (q (w 0x26ec44d804109c2 0x1bfc3d8875f0f52 0x18ac3d389971122 0x347409c802d800a) (w 0x27fa007c555001e 0x154c30381c90722 0x1ea44fb81e90462 0x18ac3d789c315fa)))) (q (q (q (w 0x27841f481c48083 0x21c2548041025a 0x4a43d389970ace 0x18ac3d489bb0c9a) (w 0x3472020c7ab0b56 0x51c02b40838272 0x12a458c89e107d2 0x1ea44dd87e11136)) (q (w 0x1e9c4cb87af15fa 0x4e47004057800a 0x26ec326812900ae 0x16ac3d5862b0f52) (w 0x3e002889b001e 0x15e15884730315 0x71429a8a6f0259 0x62444482010926))) (q (q (w 0xc44ea822f1a3e 0xd8c58c802d07d2 0x1f8444d8555026a 0x1ea44dd89f7001e) (w 0x225c31587a7132e 0x2ac036402d800a 0x266002889b0117 0x142401480ab185d)) (q (w 0x27dc3f08009084a 0x1ea44dd864d15b2 0x20c002889b0c56 0x180a014c02d0132) (w 0x2c645878a490a1a 0x1eac020864d0252 0x2bf44cb80290b56 0x1ea43d787a71376))))) (q (q (q (q (w 0x226c00484250c56 0x1400788850fc2 0xa609784ba801f 0xb6093812904bd) (w 0xa600288110052 0x4b421189b90ad9 0x141f4881109e6 0xc2427586788107)) (q (w 0x37419384890666 0x46408f86250482 0x2a9c12b854f013a 0xa404182d71766) (w 0x1c6450089f71022 0xfa43d986910f52 0x1431587a7132e 0x142d283e68053))) (q (q (w 0x1b1404d82468133 0x14e429b814b091a 0xf142a78a870c42 0x26e02883cd079e) (w 0x5ac01684e100ad 0x26c04c80830052 0x1c644cb875f07d2 0x1ec415589f71402)) (q (w 0x18ac01e87a90f4e 0x2421288111ad6 0x123a02bc005001e 0x2a9c12b828d0c4a) (w 0x13ac4fe83e50326 0x79c1f4830903c2 0x51c09686c105b2 0x1f5c4cb82f30042)))) (q (q (q (w 0x27dc4dd8a010e32 0x18ac3d487a713d2 0x3c02b85b50b6e 0x1ae4320803c8043) (w 0x14010800f04aa 0x8600780210d16 0x1400781390079 0xf4045868a807b)) (q (w 0x7c2010c021001e 0x19201ec0051a3e 0x2be41f340579a3e 0x1ea44fb800f019e) (w 0x1401085f70c56 0x16c42548ad88107 0x20c6ac800e8133 0x53c34e400f8042))) (q (q (w 0x2f3c10683e306da 0x369c1bb8e41152e 0x2ac00285f71232 0x27dc2df87a7132e) (w 0x1b8a010c62b0f52 0xa426d4083859a 0x2e442ce814f0226 0x24644fe86610a7e)) (q (w 0x1d44088dff109e 0x26341e68533045a 0xa6002891313ee 0x20440418beb09e5) (w 0x226c2fb8227000a 0x244c6b5898d079a 0x14a041c0050b02 0x27f4198814f005e)))))) (q (q (q (q (q (w 0x24743078a1b1336 0x1d411680290106 0x28044a98997131a 0x1ea43d787a713ee) (w 0x24212862b04aa 0x35ac44d88110a12 0x1400789130a66 0x198415785648053)) (q (w 0x2c043d1864d12c6 0x27dc4dd85bf132e 0x1ea43d381a50342 0x18ac4ca89fd004e) (w 0x3c449889519a2 0x2c4c441402780da 0xa4007802700da 0x15241178514804f))) (q (q (w 0xaac70086090602 0x2bf43f080270b02 0x27dc63187b30d22 0x265c11680750f52) (w 0x18ac3d789530f4e 0xa40078d7b1126 0x4b416e87ba805f 0x18ac3d3899701fa)) (q (w 0x9c017806080a7 0x27dc0c9813a804f 0x1ea40048a011376 0x9e01480270c56) (w 0x75c2e2832915e1 0x26ec62e8533045a 0xa416987ba8053 0x265c3d789530f52)))) (q (q (q (w 0x1532014c62b0f4e 0xbe2db864d03d2 0x1862da84af15b1 0x27a4134830b0035) (w 0x1e9c4cb87af12a6 0x26ec29989f7005e 0xb200dc62b0f52 0x28041708ad70326)) (q (w 0x6e00d862b0f52 0x24ac1e283610d45 0xac4588277049e 0x27dc38d823d0486) (w 0xef2016c005028e 0x10940168625013e 0x1acc0e387b10f52 0x1d4299822d03c2))) (q (q (w 0x1e9c4cb87af12a6 0x2dc006402d8c56 0x2804212802d0006 0x1bfc0f086b30f52) (w 0x254c03a8533045a 0x18ac3d389970f5e 0x34e442987dc8007 0x28044fb84250006)) (q (w 0x1bfc0f086b30f52 0x254c03a8533045a 0x18ac3d389970f5e 0xac19888728007) (w 0x2b044c682570b72 0x13c02882d70326 0x71c3d48a0113ee 0x8b437f81e10e5e))))) (q (q (q (q (w 0x1ebc4a980750a66 0x3631587a7132e 0x242c006800300c9 0xe00285f70036) (w 0x1bfc006c35504d1 0xc44d8891005e 0x1ea44dd89f70a66 0x1e9c4cb87af12a6)) (q (w 0x27dc51c80050c56 0x3c004862b0f52 0x15456b4003804e 0x224c002891305b2) (w 0x1712001c00f0006 0x264dd82df16b6 0x137c6c38a951b2d 0x244aa89fd0cc2))) (q (q (w 0x314299822d0dfe 0x265c3d789530a56 0x1ea44fb8a390f4e 0x3c00180270c56) (w 0x4e46534009800a 0x244c48787d7010e 0x18ac3d489bb0012 0x3c00180c50a56)) (q (w 0x9fa001c005004e 0x82c6c440098b6e 0x3e59b89c10f92 0x23d200dc0051189) (w 0x1446b4027800a 0xb6002890a8057 0x2472027c0051225 0x144734055800a)))) (q (q (q (w 0x21e00280ca8107 0x246204dc0051161 0x14408409d800a 0x2c60028e2c813f) (w 0x386a059c00507f1 0x146ff40b7800a 0x32e0028da8818b 0x2e4a067c0051b0d)) (q (w 0x1420c40dd800a 0x3ae00286b881c3 0x21aa078c0051669 0x140cd4101800a) (w 0x4160028d968207 0xaa202ec00500b9 0x141534107800a 0x190400f8cb2800b))) (q (q (w 0x64c2c54109824a 0x214084823f0602 0xe00180fb010e 0x13c0678b370139) (w 0x2ee05d804c819f 0x9a005c3190015 0x20a084c0b1101e 0x2372085c02708ca)) (q (w 0x2d4c1344113893e 0xa08ac9bb09aa 0xa640014119853e 0x22ea001c119010a) (w 0x13c45ee408588aa 0x47e1888af08233 0x4b421c86dd03a5 0xa091c4a90956))))))) (q (q (q (q (q (q (w 0x294291412784a2 0x2df439c41298006 0x2d4c01b412f8006 0x1e9c4cb893f0cc2) (w 0x26c059862b0f52 0x3201bc01b005a 0x227445d8c6316aa 0x265c3d78953117a)) (q (w 0x1ea44fb8a390f4e 0xe4453400d8c56 0xe64dd8c5d022a 0x91466784e500d1) (w 0xefc03084d516a6 0x317401c89031152 0x265c3d789531376 0x27dc51c87a7127e))) (q (q (w 0xdc006862b0f52 0x1e1a006c4470252 0x10ec1a180ab00da 0x318c02940378506) (w 0x254c45e81d700ea 0x28e43d389970f5e 0x2cb201cc7a913ee 0x22a452082c908f6)) (q (w 0x2c8c01b80390052 0x265c38289bb001a 0x1ea44fb8a390f4e 0xc7a006c1290c56) (w 0x4a404d80b3048a 0x36006804f0036 0xde4818c911481 0x254c1b480290045)))) (q (q (q (w 0x28e401b80030f5e 0x18ac3d489f71376 0x11bc0414023801a 0x340118037805a) (w 0x8c02980be8047 0x26ec0178a3903ae 0x265c03a87a913ee 0x18ac3d789530f4e)) (q (w 0x1af419240238a66 0x31745b78afb0a92 0x12cc4dd89970d22 0x1ea43d387b3045e) (w 0xe6164862b0e72 0x22f42b1806191be 0x8e00680231002 0xd2402883950169))) (q (q (w 0x1e0412682730b72 0x16b438d81e10d62 0x2ac20b811f01fa 0x27dc041809f1a02) (w 0x1ecc34887a90e7e 0x1ebc4a9822d0f3e 0x3144fc899b0a66 0x18ac3d3899715f6)) (q (w 0x2b2028c127009e 0xd240558417023e 0x2bec06280511602 0x265c3cf822d0162) (w 0x1ebc3d389f712a6 0x6c04f862b0f52 0x13c299800d0106 0x42011c02300a3))))) (q (q (q (q (w 0x4645081ff048a 0x254c4cb8cdf04d1 0x1ea43d787a7045e 0x227431588430286) (w 0x1a671788bd0fd2 0xa408a80390021 0x24fc51c8c5d00ea 0x27dc4dd8953132e)) (q (w 0x18ac3d487af0f4e 0x1a4717800d088e 0x182008c02300a2 0x3403480111002) (w 0x3601180511c5e 0x194008c28319ad 0x9a416e80768047 0x28e400688b713d6))) (q (q (w 0x1ea44fb89bb005e 0x265c29987af12a6 0x146001862b0f4e 0xb2418085490125) (w 0xc04117406191d6 0x9a4169807680cb 0xa408a80610232 0x1ecc348800d00a2)) (q (w 0x27dc4dd802f1472 0x1ebc4a980750f52 0x18ac3d389970a66 0x19413440518006) (w 0xa408a80610232 0xbc03a80511c6a 0x254c4cb86911472 0x1e9c3d989f71376)))) (q (q (q (w 0x14cc31587a90f5e 0x16d41654029801a 0x265c62e8d0f101e 0x1e9c032810f1376) (w 0x18ac39c80390f52 0x158c476802f8592 0x340148801117a 0x42405580c48053)) (q (w 0x18ac3d3899715f6 0x3600680290036 0xa645a85cd1165 0x127c4dd835d1175) (w 0x1b43158ad90f52 0xe2c0fc8c728073 0x14600180c10a46 0x18601584730059))) (q (q (w 0x241a032c4710105 0x342c042849f1486 0x1d666b800280d3 0x3203bcb7d1a15) (w 0xa043de408580ae 0x32049c0c10542 0x15cc04940ad8176 0x2f9c1b740938006)) (q (w 0x14a405c849906e6 0x379406d8b2101ea 0x1ac140807f02de 0x21420685730542) (w 0x24203fc003001a 0x272446c4091894a 0x16f205ac4a5116a 0x55a05dc0030186)))))) (q (q (q (q (q (w 0x25c04481f703ea 0xc20685730176 0x4600880028113 0x21403f8089000a) (w 0x86c36540bb801a 0x179404b8be700b6 0x1c202dc40d0ae6 0x169c30c822b0e9a)) (q (w 0x1d3471a4071853a 0x5bc2d386190456 0x340fe80710a52 0x2460488ad880e3) (w 0x1c471a84990e71 0x347c036809100da 0x2ec03f840d0ae6 0x1c6006808500b6))) (q (q (w 0x8ea042cc091c69 0x1bec4f489850896 0x38d40428d0f0f7e 0x1c468f859b03fa) (w 0x1c603f80bb001a 0x238a03fcc6f1c69 0x1da042c8b50302 0x1c431587a91376)) (q (w 0x16ac06540778006 0x1ea44dd8d0b0146 0x1c400680cd0c56 0x1ec017409780ee) (w 0x1c4460807111e2 0x38d41648d72805f 0x1dc03880ab012e 0x1a405e80b480f7)))) (q (q (q (w 0x1e9c4dd89971a16 0x1c4006862b0f52 0x1ea034c07b00ee 0x24201cc0690072) (w 0x1a4036803901b2 0xe6038807700f6 0x344c6d98a431139 0x1e9c0ce89bb127e)) (q (w 0x1c2c3158c250f52 0x24dc4c180c702c6 0x3401c8e2f00e2 0x1ee03b807f00d3) (w 0x12c03d85ab005d 0x392a017c07700d2 0x3449b84df13c6 0xe6017803900e2))) (q (q (w 0x1b401c807700fd 0x1294089402f805e 0x75404780128073 0x16f40da837b007e) (w 0x179401880c30152 0xc6c00640138006 0x3c419240318006 0x84c10480c704ea)) (q (w 0xfa426f801708b2 0x1a445fc8b2313aa 0x1e9c3d98997127e 0x15540188e2f0c56) (w 0x342fb80ab0b02 0xc40978d768063 0xbc01889cb005e 0x1d43f880848063))))) (q (q (q (q (w 0x2ac6858499094a 0xc431587a91376 0xc45be867e8063 0xa01fcad50006) (w 0xb2401440238046 0x27dc4dd864d163e 0xc401786d700da 0xca41514029807e)) (q (w 0x33407b402f825a 0xfe237802c8063 0xa400680110079 0x1a401880ad00d3) (w 0x3aa018c029001a 0x347c0138ced0112 0xf4049809b048a 0xa4058801b001a))) (q (q (w 0x137c5d3403d8062 0x2fbc10380eb126e 0x105c01f8465004e 0x34018803d0106) (w 0xba018c0290036 0x2740758025023a 0x138437f80150156 0x27545b7809f005a)) (q (w 0x26c0098004802b 0x54008810907aa 0x1ea44fb80b1001a 0x1e9c4cb87b30d22) (w 0x6c018802b0c56 0xc401580650052 0x8402a40058052 0x422009c029000a)))) (q (q (q (w 0x18ac3d3899717be 0x5600680130052 0x172c0ce8c25004d 0x2cc49e8b1b101e) (w 0x24fc00980150136 0x3431587a7132e 0x2dba00ac0290036 0x265c00981091882)) (q (w 0xa400d862b0f4e 0x24f42e580668027 0x4c04d80b3048a 0x18ac3d38997127e) (w 0x1400a801b001a 0x88c0f240058052 0x137c147400d8006 0x1614f80048027))) (q (q (w 0x3d200ac2950135 0x6e00180b901aa 0xa010c4710201 0x4e400240258222) (w 0x1fc464580408053 0x1ac18c8de48057 0xa844a28004805f 0xa7c56c40318006)) (q (w 0x14320806d007b 0x15cc017403f8072 0xc6018803e805f 0x30421f84990345) (w 0x1ea44dd80658006 0x19e14f80050c56 0x13b448182dd04d1 0x28e4003806f08de))))))))) (q (q (q (q (q (q (q (w 0x7b44fb8953132e 0x2b5c3d487af0f4e 0xe414f862b15b2 0xa4018806700ae) (w 0xd6402f8018800f 0x24a41eb81071c46 0xc0608005087e 0x1c5a68029000e)) (q (w 0x660178002800f 0xbe2cd805b00d9 0xb94419403195b2 0xc291838b03f2) (w 0x210c19c80528073 0x12a43f8829f11be 0xfa41344053894a 0x1e9c0f68953132e))) (q (q (w 0x2b5c16e87a90f5e 0x211c025862b15b2 0x1502025c053053e 0x1f7c5e680df0016) (w 0x12c02bc0030542 0x1c00280190072 0x3fc330405f8052 0x1a546df84930086)) (q (w 0xfa416e800904d2 0x160414f8ad703da 0x254c4cb806d1472 0x1e9c56c89f71386) (w 0x18ac02987a90f5e 0xc1c1fd4009853e 0x129445088d90c56 0x2468f8031053e)))) (q (q (q (w 0x19c14f83850bee 0x26003802900be 0x1c05f80231395 0x204c2c740238012) (w 0x88c00580318366 0x14c5a887df01be 0x1441508005094a 0x17640e840438006)) (q (w 0xb0402c86410102 0x2f3405282fb04c2 0x14415080050096 0x88c018404b8006) (w 0x272c07c87df01be 0x10c02580030542 0x1c0118051008a 0x5b40b440098012))) (q (q (w 0xc1c52486cf0cc2 0x2c641f48161025a 0x12ac25487f11142 0x1401481a3094a) (w 0x1ea44dd80070a12 0x1ecc34887a7132e 0x19c004829f0c56 0x6432080ce800f)) (q (w 0x26a417d81050a22 0x18ac3d38997005a 0x1409c8007053e 0x190405b40098006) (w 0x41440780271a3e 0x1409c80090072 0x1e9c4cb87af12a6 0x184003829f0c56))))) (q (q (q (q (w 0x3ac2a74009800e 0xd0c71181870c82 0x2421f89290992 0x1ea44fb80050182) (w 0xc003829f0c56 0x8e00380370013 0xb6002805701ed 0x3da01bc0ab016d)) (q (w 0x1ebc4a980371a3e 0xde14f862b005a 0x50c0ba82e70d7d 0x347c0278d110a66) (w 0xdc1f4810b09d2 0x41404d89d50cc6 0x265c3d48023005a 0x20c14f862b0f4e))) (q (q (w 0x20c07780070012 0xa003c0070012 0x30400140098542 0xb63de80028047) (w 0xa01bc7df0005 0x144400140399252 0x11629180028087 0xa025c2230005)) (q (w 0x39c002400381da 0xfc0144053800e 0x8406e403f80ce 0x218c19b845d06fa) (w 0x2f3406f804b0016 0x140048057006e 0x86033803f000e 0xf4252802b11c5)))) (q (q (q (w 0x19c014802100a6 0x1c29e4021800e 0x14401f40298042 0xf623589fe8057) (w 0x15e01f80110051 0x193458c82190d01 0x1ea43d789bb15fa 0x1fc414f862b15b2)) (q (w 0x15c01f80110a12 0x67c0a980d680b3 0x2a6c58789e10baa 0x2bf44cb86911632) (w 0x1ecc25984b51376 0x8d43d487af0f4e 0x1fd411d829f0f56 0x15c232805f8042))) (q (q (w 0x15e02b85ab00b2 0x265c0158caf1159 0xa414f862b0f4e 0x15c010800711e2) (w 0x17c46c40598b56 0x8601480590042 0xa7c020405f8056 0xa402f846503f6)) (q (w 0xf2015c0570056 0x142454d8b0f07be 0x1ebc57e89f7007e 0xa404c8e1f0f52) (w 0x228414a8ad90956 0x19c01084650056 0x12010c05700b2 0x60c01640298c82)))))) (q (q (q (q (q (w 0x8e0048023008a 0x266c02780310091 0x2c17d8023053e 0xdc5e680df0096) (w 0x14003800900aa 0xa7c54740058042 0x114014818701d6 0x1407b802100a6)) (q (w 0x144c26d40058042 0x2784524832b100e 0x1f2005c09b020a 0x26c08289e11036) (w 0x8d400a84470016 0x2e010800700aa 0x34c09080c90655 0x26c08289e113d6))) (q (q (w 0x8d44f4800b004e 0x38458783df132e 0x1e9c3d78afd00a6 0x5431587b30d22) (w 0x1c0108055000a 0x3ea003c087000b 0x9c4055400b800a 0x140038125021a)) (q (w 0x7c0008d08802b 0x54010c005000e 0x2cb200ac005024a 0x177c3828711022e) (w 0x5e42dd86f90df6 0xc0416480e90526 0x1c00280790672 0x741dd86aa8047)))) (q (q (q (w 0x5dc4c689df049a 0x1f242178b0d156a 0x842c08b6f0f96 0x4b439680a1082a) (w 0x14cc0688843096a 0x2c003800500f2 0x13c427781e0803b 0x210c25a8147003a)) (q (w 0x14cc06880a10672 0x14003800b00f2 0xeec1a4833a803b 0x1cd412683d10352) (w 0x1ee40e181770b5a 0x177c27887bf0f82 0x740818bf3138a 0xce409280210b02))) (q (q (w 0x105403c853301a2 0x1c00580050142 0x28402880950e9e 0x14240928023001a) (w 0x360028007002a 0x560038c931a1d 0x16ea00ec1390019 0xc32080e90002)) (q (w 0xe002800d00f2 0x2c25984b5028d 0x1b940074021800e 0x1f244dd8b19008e) (w 0x3cc00f8001166e 0xaac03c85330c82 0x28400e84e9001a 0x14003800b0006))))) (q (q (q (q (w 0x302424f808a8003 0x434135813317e6 0xe0028007024a 0x2cf43dc83d50375) (w 0xc04164808b1a1e 0xc14980e9024a 0x4941388007000a 0xe0028007021a)) (q (w 0x374c079400d8272 0x61c0d186410f7e 0x3424f8003008a 0x3e0028007021a) (w 0x3c07480e31a35 0xc006849f09c2 0xe0038005021a 0x319460a400d80a2))) (q (q (w 0x3e003830100ea 0x1f242db87050245 0x302429a85370a72 0x13a46768caf17e6) (w 0x1cc149800f0142 0xb24180800d01d2 0x2c0018011024a 0xd6a001c005000e)) (q (w 0xd0c3df80f3003e 0xc01c80650c82 0x132001c007000a 0x42b98003011a) (w 0xc04a810d061e 0x5401a400d800a 0x644055801f034e 0x1400180011a3e)))) (q (q (q (w 0x34241b98b3a801f 0x1ac092816f0036 0x15cc00480190502 0x4600280070002) (w 0x4942de80131811 0x4206813900b6 0x782009c005000e 0x27ac09585dd0042)) (q (w 0x265c348803313aa 0x5cc05087630eda 0x2542a58005000e 0x324c33f4015800a) (w 0x1c0d380f3002a 0x13c401d4015800a 0x346c5a085dd0bb6 0x541a4842f036e))) (q (q (w 0x3a404a80a1082a 0x2c0d380f302e6 0xa4c0098005000e 0x34000802f0022) (w 0x46c0038003001e 0xc04a800f0142 0x2bc012400f800a 0x2600280090086)) (q (w 0x17401780a70572 0xc04a8001003e 0x2009c007000a 0x4402640158f32) (w 0x4600a80130006 0x5600281550129 0x2c342e6800901e5 0x1294000864b0f7e))))))) (q (q (q (q (w 0x440538015012a 0x14001800f0026 0x4405382b9000e 0x460028003012a) (w 0x2542528bf300c5 0x2d5a009c005000e 0x271400b87bf0df6 0x17dc09280730206)) (q (w 0x3c25280010aaa 0x440748003012a 0x13b43208005000e 0x1684149801309d6) (w 0x44001800f003e 0x152a009c005000e 0x5c1498b570c46 0x3a42aa85f70b02))) (q (q (w 0x468f81910022 0x3ca00ac0050006 0x2c3437d801512ba 0x6dc27584ed0f7e) (w 0x6440098d1b0c96 0x25400784a51a3e 0x5cc001800101d2 0x4e00380050022)) (q (w 0x118c0a0802f014d 0x2540b980130142 0x40068011001e 0xe00280070006) (w 0x36001800501c9 0x3e00685ab000d 0xa4c4078bdf0141 0xb243dc8491132e)))) (q (q (q (w 0x49405583011486 0x340038001000a 0x43400480a08023 0x265c1498a77101e) (w 0x1f043dc849115fa 0xc0452182c9046a 0x16ac00880a70156 0x340028001024a)) (q (w 0x3ca000c641000e 0x3422004c001000a 0xc00081250c22 0x4e40078007000a) (w 0x16fc0ad887a801f 0xc2418582db05ba 0x2b3454f8ae10f1e 0x240068611046a))) (q (w 0x1400180070016 0xf0002 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  intro h20 h32 h44 h50 h52 h58 h59 h61 h63 h64 h76 h84 h96 h114 h123 h125
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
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
  have good : Claims4 f s2472325 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3927,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1110,Z2028,(R Z2882 u52 52)⟩,⟨⟨(R u71 Z312 71),Z4011,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1370 u89 89) u123 123),Z2287,Z3321⟩,⟨⟨Z587,Z4138,Z587,Z587⟩,(R u63 (R u32 Z1538 32) 63),Z2421,Z3579⟩,⟨(R u1 Z811 1),Z1795,Z2700,Z3810⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3949,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1152 71),(R u57 Z2081 57),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z379 1),Z4066,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u76 Z1404 76),Z2333,Z3378⟩,⟨(R u6 Z647 6),(R u32 Z1589 32),Z2470,Z3633⟩,⟨(R u20 Z902 20),Z1835,(R u50 Z2758 50),Z3840⟩⟩,⟨⟨⟨Z141,Z3969,Z141,Z141⟩,(R u57 Z1225 57),(R (R (R Z2167 u105 105) u108 108) u122 122),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R u76 Z463 76),Z4086,(R u76 Z463 76),(R u76 Z463 76)⟩,Z1481,Z2359,Z3441⟩,⟨(R u7 Z691 7),(R u65 Z1679 65),(R u57 Z2505 57),Z3710⟩,⟨(R (R u20 Z973 20) u52 52),(R u6 Z1909 6),Z2793,Z3877⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3993,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z1317 u89 89) u122 122),(R u44 Z2224 44),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z516,Z4118,Z516,Z516⟩,Z1500,(R u63 Z2385 63),Z3521⟩,⟨(R u71 Z729 71),Z1746,Z2627,Z3763⟩,⟨(R u6 Z1065 6),(R u7 Z1971 7),(R u63 Z2824 63),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3931,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1120 7),Z2045,Z2890⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4051,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1374 u89 89) u123 123),(R Z2299 u61 61),Z3331⟩,⟨⟨Z599,Z4144,Z599,Z599⟩,(R u63 (R u32 Z1543 32) 63),Z2435,Z3596⟩,⟨(R u20 Z847 20),(R u44 Z1801 44),Z2710,Z3824⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3955,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1158,(R u44 Z2121 44),Z3052⟩,⟨⟨(R u65 Z399 65),Z4071,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1423 u84 84) u96 96),Z2337,Z3385⟩,⟨(R u6 Z653 6),(R (R u32 Z1611 32) u64 64),(R Z2483 u108 108),Z3651⟩,⟨Z913,(R Z1847 u108 108),Z2762,Z3859⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3973,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u57 Z1232 57),(R u44 Z2175 44),Z3178⟩,⟨⟨Z487,Z4103,Z487,Z487⟩,(R u32 Z1485 32),Z2366,Z3465⟩,⟨(R u7 Z700 7),(R u50 Z1701 50),(R u50 Z2560 50),Z3722⟩,⟨(R (R u20 Z977 20) u52 52),(R u6 Z1920 6),(R Z2804 u114 114),Z3882⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3997,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1321 u122 122),(R u44 Z2229 44),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨(R u76 Z556 76),Z4123,(R u76 Z556 76),(R u76 Z556 76)⟩,Z1516,(R u63 Z2394 63),Z3531⟩,⟨(R u32 Z749 32),Z1760,(R (R Z2642 u113 113) u123 123),Z3780⟩,⟨(R u6 Z1074 6),(R u7 Z1977 7),Z2839,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3935,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1127 7),Z2060,Z2902⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4055,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1379,(R u125 Z2305 125),Z3339⟩,⟨⟨Z619,Z4155,Z619,Z619⟩,(R u63 Z1550 63),(R u44 Z2442 44),Z3616⟩,⟨(R u50 (R u20 Z858 20) 50),Z1812,(R Z2721 u61 61),Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3959,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u20 Z1176 20),(R u44 Z2130 44),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z431,Z4075,Z431,Z431⟩,Z1433,Z2345,Z3412⟩,⟨(R u70 Z670 70),(R u1 Z1644 1),(R Z2487 u108 108),Z3665⟩,⟨Z937,Z1860,Z2767,Z3863⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3983,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1269,Z2188,(R u125 Z3187 125)⟩,⟨⟨(R Z496 u12 12),Z4108,(R Z496 u12 12),(R Z496 u12 12)⟩,Z1490,Z2371,Z3505⟩,⟨Z709,Z1715,(R (R u50 Z2566 50) u58 58),Z3737⟩,⟨(R Z1025 u5 5),(R u70 Z1938 70),Z2810,Z3886⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4003,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1345 u59 59),(R u44 Z2237 44),Z3307⟩,⟨⟨(R u76 Z570 76),Z4128,(R u76 Z570 76),(R u76 Z570 76)⟩,(R Z1528 u96 96),(R u63 Z2401 63),Z3566⟩,⟨(R u76 Z778 76),Z1771,Z2678,Z3786⟩,⟨(R u70 Z1086 70),(R u71 Z2000 71),(R Z2854 u127 127),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3941,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1144 71),(R u57 Z2072 57),Z2908⟩,⟨⟨(R u1 Z370 1),Z4060,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u32 (R u20 Z1386 20) 32),Z2329,Z3372⟩,⟨⟨(R u6 Z638 6),Z4160,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1572,Z2450,Z3623⟩,⟨(R (R Z894 u84 84) u114 114),Z1826,(R Z2749 u113 113),Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3963,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1210 u84 84) u96 96),Z2161,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R u76 Z450 76),Z4081,(R u76 Z450 76),(R u76 Z450 76)⟩,(R Z1452 u61 61),Z2354,Z3422⟩,⟨(R u70 Z677 70),(R u1 Z1659 1),(R u57 (R u50 Z2497 50) 57),Z3690⟩,⟨(R Z947 u84 84),(R Z1875 u5 5),Z2777,Z3873⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3987,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1292 u58 58),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3200⟩,⟨⟨(R u76 Z504 76),Z4113,(R u76 Z504 76),(R u76 Z504 76)⟩,(R u32 Z1494 32),Z2379,Z3512⟩,⟨(R u71 Z721 71),(R Z1742 u114 114),(R (R Z2615 u52 52) u59 59),Z3746⟩,⟨(R Z1055 u69 69),Z1952,(R u63 Z2817 63),Z3899⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4007,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1353,Z2276,Z3317⟩,⟨⟨(R (R u76 Z578 76) u108 108),Z4134,(R (R u76 Z578 76) u108 108),(R (R u76 Z578 76) u108 108)⟩,(R Z1533 u96 96),Z2412,Z3574⟩,⟨(R u1 Z800 1),Z1780,(R (R Z2695 u84 84) u114 114),Z3801⟩,⟨(R u70 Z1100 70),Z2005,Z2862,Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3928,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1113 7),Z2033,(R Z2883 u64 64)⟩,⟨⟨(R u71 Z313 71),Z4012,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1371 u89 89) u123 123),Z2289,Z3323⟩,⟨⟨Z590,Z4141,Z590,Z590⟩,(R u32 Z1539 32),(R Z2432 u127 127),Z3589⟩,⟨(R u65 Z821 65),Z1798,Z2703,Z3811⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3950,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1153 71),(R u57 Z2083 57),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z383 1),Z4067,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1405,Z2334,Z3380⟩,⟨(R u6 Z648 6),(R u32 Z1590 32),Z2471,Z3641⟩,⟨(R u20 Z903 20),Z1837,(R u50 Z2759 50),Z3841⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3970,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u57 Z1226 57),(R (R Z2168 u105 105) u122 122),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z466,Z4087,Z466,Z466⟩,(R u32 Z1482 32),Z2360,Z3443⟩,⟨(R u7 Z694 7),Z1693,(R u57 Z2506 57),Z3713⟩,⟨(R (R u20 Z974 20) u52 52),(R u6 Z1912 6),Z2794,Z3879⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3994,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1318 u89 89) u122 122),(R u44 Z2225 44),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z519,Z4119,Z519,Z519⟩,Z1512,(R u63 Z2388 63),Z3522⟩,⟨(R u71 Z730 71),Z1749,Z2630,Z3775⟩,⟨(R u6 Z1067 6),(R u7 Z1973 7),Z2829,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3932,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1122 7),Z2051,Z2892⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4052,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1375,(R Z2300 u61 61),Z3333⟩,⟨⟨(R Z601 u5 5),Z4145,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u63 (R u32 Z1544 32) 63),(R u44 Z2436 44),Z3613⟩,⟨(R u50 (R u20 Z849 20) 50),Z1803,Z2713,Z3825⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3956,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1163,Z2124,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z405 65),Z4072,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1428,Z2339,Z3386⟩,⟨(R u70 Z661 70),(R (R u32 Z1612 32) u64 64),(R Z2484 u108 108),Z3653⟩,⟨Z916,(R Z1849 u108 108),(R u50 Z2764 50),Z3860⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3974,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u57 Z1234 57),(R u44 Z2177 44),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z490,Z4104,Z490,Z490⟩,Z1486,Z2367,Z3469⟩,⟨(R u7 Z701 7),(R u50 Z1705 50),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3725⟩,⟨Z1013,(R u6 Z1923 6),Z2806,Z3883⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3998,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1322,(R u44 Z2231 44),Z3301⟩,⟨⟨(R u76 Z559 76),Z4124,(R u76 Z559 76),(R u76 Z559 76)⟩,Z1517,(R u63 Z2396 63),Z3555⟩,⟨(R u32 Z755 32),Z1763,(R (R Z2644 u113 113) u123 123),Z3782⟩,⟨(R u6 Z1076 6),(R u7 Z1978 7),Z2844,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3936,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u7 Z1129 7),Z2061,Z2903⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4057,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u32 (R u20 Z1380 20) 32),(R u125 Z2312 125),Z3341⟩,⟨⟨(R Z627 u69 69),Z4156,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u63 Z1552 63),Z2444,Z3617⟩,⟨(R u50 (R u20 Z860 20) 50),(R u44 Z1814 44),(R Z2722 u61 61),Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3960,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u32 Z1178 32),(R u44 Z2132 44),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z440,Z4078,Z440,Z440⟩,Z1436,Z2346,Z3413⟩,⟨(R u70 Z673 70),(R u1 Z1647 1),(R u57 (R u50 Z2490 50) 57),Z3668⟩,⟨Z939,Z1866,Z2768,Z3864⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3984,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1274,(R Z2196 u59 59),(R u125 Z3188 125)⟩,⟨⟨(R Z498 u12 12),Z4109,(R Z498 u12 12),(R Z498 u12 12)⟩,Z1491,Z2372,Z3508⟩,⟨(R u71 Z714 71),Z1721,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3739⟩,⟨(R Z1027 u5 5),(R u70 Z1940 70),(R u63 Z2811 63),Z3895⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4004,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1346 u59 59),(R u44 Z2240 44),(R (R Z3312 u96 96) u127 127)⟩,⟨⟨(R (R u76 Z575 76) u108 108),Z4129,(R (R u76 Z575 76) u108 108),(R (R u76 Z575 76) u108 108)⟩,(R Z1529 u96 96),Z2404,Z3568⟩,⟨(R Z789 u96 96),Z1775,Z2679,Z3787⟩,⟨(R u70 Z1091 70),(R u71 Z2002 71),(R Z2856 u127 127),Z3918⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3942,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1146 71),(R u57 Z2074 57),Z2909⟩,⟨⟨(R u1 Z373 1),Z4061,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u32 Z1388 32),Z2330,Z3373⟩,⟨⟨(R u6 Z641 6),Z4162,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1582 u96 96) u127 127),(R Z2459 u64 64),Z3627⟩,⟨(R (R Z897 u84 84) u114 114),Z1828,Z2753,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3964,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1215 u84 84) u96 96),(R (R (R Z2164 u105 105) u108 108) u122 122),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u76 Z451 76),Z4082,(R u76 Z451 76),(R u76 Z451 76)⟩,(R Z1453 u61 61),Z2355,Z3424⟩,⟨(R u70 Z679 70),Z1661,(R u57 Z2499 57),Z3696⟩,⟨(R Z948 u84 84),(R Z1876 u5 5),Z2781,Z3874⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3988,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1293 u58 58),(R (R (R Z2220 u105 105) u108 108) u123 123),(R Z3210 u122 122)⟩,⟨⟨(R u76 Z506 76),Z4114,(R u76 Z506 76),(R u76 Z506 76)⟩,(R u32 Z1496 32),Z2380,Z3515⟩,⟨(R u71 Z723 71),(R Z1743 u114 114),(R (R Z2616 u52 52) u59 59),Z3756⟩,⟨Z1057,(R u7 Z1965 7),(R u63 Z2820 63),Z3900⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4008,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1354,Z2280,Z3318⟩,⟨⟨(R (R u76 Z579 76) u108 108),Z4135,(R (R u76 Z579 76) u108 108),(R (R u76 Z579 76) u108 108)⟩,Z1534,Z2413,Z3575⟩,⟨(R u1 Z804 1),Z1786,(R (R Z2696 u84 84) u114 114),Z3803⟩,⟨(R u70 Z1102 70),Z2019,Z2863,Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3929,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1116 7),Z2034,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4048,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R Z1372 u89 89) u123 123),Z2294,Z3327⟩,⟨⟨Z592,Z4142,Z592,Z592⟩,(R u32 Z1540 32),(R Z2433 u127 127),Z3591⟩,⟨(R (R Z840 u89 89) u113 113),Z1799,Z2704,Z3817⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3951,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1155 71),Z2117,(R u57 Z2928 57)⟩,⟨⟨(R u1 Z385 1),Z4068,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u76 Z1411 76),Z2335,Z3382⟩,⟨(R u6 Z650 6),(R (R u32 Z1609 32) u64 64),Z2477,Z3644⟩,⟨(R u20 Z905 20),Z1841,(R u50 Z2760 50),Z3854⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3971,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u57 Z1229 57),(R (R Z2169 u108 108) u122 122),(R (R u125 Z3155 125) u127 127)⟩,⟨⟨Z472,Z4088,Z472,Z472⟩,(R u32 Z1483 32),Z2361,Z3445⟩,⟨(R u7 Z695 7),(R u50 Z1696 50),(R u50 Z2548 50),Z3716⟩,⟨(R (R u20 Z975 20) u52 52),(R u6 Z1915 6),(R Z2800 u114 114),Z3880⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3995,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R Z1319 u89 89) u122 122),(R u44 Z2226 44),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z526,Z4120,Z526,Z526⟩,Z1513,(R u63 Z2390 63),Z3524⟩,⟨(R u71 Z732 71),Z1752,Z2639,Z3776⟩,⟨(R u6 Z1069 6),(R u7 Z1974 7),Z2833,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3933,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1124 7),Z2054,Z2896⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4053,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u32 Z1376 32),(R Z2301 u61 61),Z3335⟩,⟨⟨(R Z602 u5 5),Z4153,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u63 Z1547 63),Z2437,Z3614⟩,⟨(R u50 Z854 50),(R u44 Z1804 44),Z2716,Z3826⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3957,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u32 (R u20 Z1168 20) 32),Z2126,Z3096⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4073,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1429,Z2341,Z3388⟩,⟨(R u70 Z664 70),(R (R u32 Z1613 32) u64 64),Z2485,Z3661⟩,⟨Z924,(R Z1850 u108 108),(R u50 Z2765 50),Z3861⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3975,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u57 Z1235 57),(R u44 Z2179 44),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z493,Z4105,Z493,Z493⟩,Z1487,Z2368,Z3470⟩,⟨(R u7 Z704 7),(R u50 Z1707 50),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3733⟩,⟨Z1019,(R u6 Z1924 6),Z2807,Z3884⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3999,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1333,(R u44 Z2234 44),Z3302⟩,⟨⟨(R u76 Z565 76),Z4126,(R u76 Z565 76),(R u76 Z565 76)⟩,Z1525,(R u63 Z2398 63),Z3563⟩,⟨(R Z761 u12 12),Z1768,(R Z2645 u123 123),Z3783⟩,⟨(R u6 Z1077 6),(R u71 Z1993 71),Z2845,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3939,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1130 7),(R u57 Z2067 57),Z2906⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4058,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u32 Z1382 32),(R u125 Z2316 125),Z3352⟩,⟨⟨(R Z628 u69 69),Z4158,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u63 Z1553 63),(R u44 Z2446 44),Z3619⟩,⟨(R u50 Z863 50),(R u44 Z1817 44),(R Z2725 u61 61),Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3961,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u32 (R u20 Z1181 20) 32),Z2135,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R Z442 u12 12),Z4079,(R Z442 u12 12),(R Z442 u12 12)⟩,(R Z1450 u61 61),Z2348,Z3415⟩,⟨(R u70 Z674 70),(R u1 Z1653 1),(R u57 (R u50 Z2493 50) 57),Z3670⟩,⟨Z942,Z1869,(R u50 Z2770 50),Z3866⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3985,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1277,Z2214,(R u125 Z3192 125)⟩,⟨⟨(R u76 Z501 76),Z4110,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u32 Z1492 32),Z2374,Z3509⟩,⟨(R u71 Z717 71),Z1724,Z2594,Z3741⟩,⟨Z1043,(R u70 Z1944 70),(R u63 Z2814 63),Z3896⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4005,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1347 u59 59),(R u44 (R Z2246 u12 12) 44),(R (R Z3313 u96 96) u127 127)⟩,⟨⟨(R (R u76 Z576 76) u108 108),Z4130,(R (R u76 Z576 76) u108 108),(R (R u76 Z576 76) u108 108)⟩,(R Z1530 u96 96),Z2409,Z3570⟩,⟨(R u1 Z795 1),Z1777,Z2681,Z3789⟩,⟨(R u70 Z1095 70),(R u71 Z2003 71),(R Z2858 u127 127),Z3919⟩⟩⟩,⟨⟨⟨⟨Z35,Z3947,Z35,Z35⟩,(R u71 Z1148 71),(R u57 Z2076 57),Z2910⟩,⟨⟨(R u1 Z376 1),Z4063,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u20 Z1390 20),Z2331,Z3375⟩,⟨⟨(R u6 Z642 6),Z4163,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1583 u96 96) u127 127),Z2463,Z3629⟩,⟨Z898,Z1829,(R u50 Z2754 50),Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3967,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u57 Z1220 57),(R (R Z2165 u105 105) u108 108),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z457,Z4084,Z457,Z457⟩,(R Z1454 u61 61),Z2356,Z3425⟩,⟨Z686,(R u65 Z1670 65),(R u57 Z2502 57),Z3707⟩,⟨(R u20 Z952 20),(R Z1900 u69 69),Z2782,Z3875⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3991,(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1294 u58 58),(R (R Z2221 u108 108) u123 123),(R u63 Z3231 63)⟩,⟨⟨(R u76 Z507 76),Z4115,(R u76 Z507 76),(R u76 Z507 76)⟩,(R u32 Z1497 32),Z2381,Z3517⟩,⟨(R u71 Z726 71),(R Z1744 u114 114),(R (R Z2618 u52 52) u59 59),Z3757⟩,⟨(R u6 Z1060 6),(R u7 Z1967 7),(R u63 Z2821 63),Z3901⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4009,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1356,Z2283,Z3319⟩,⟨⟨Z584,Z4136,Z584,Z584⟩,(R u32 Z1535 32),Z2415,Z3577⟩,⟨(R u1 Z806 1),Z1789,(R (R Z2697 u84 84) u114 114),Z3805⟩,⟨(R u70 Z1103 70),Z2023,(R (R Z2880 u52 52) u64 64),Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3930,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1118 7),Z2043,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z315,Z4049,Z315,Z315⟩,(R Z1373 u123 123),(R Z2297 u61 61),Z3328⟩,⟨⟨Z596,Z4143,Z596,Z596⟩,(R u63 (R u32 Z1541 32) 63),(R Z2434 u127 127),Z3593⟩,⟨Z845,Z1800,Z2707,Z3823⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3952,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1156 71),(R u44 Z2119 44),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u65 Z396 65),Z4069,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u76 Z1417 76),Z2336,Z3384⟩,⟨(R u6 Z651 6),(R (R u32 Z1610 32) u64 64),(R Z2482 u108 108),Z3645⟩,⟨(R u20 Z907 20),(R Z1846 u108 108),Z2761,Z3858⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3972,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u57 Z1231 57),Z2170,Z3158⟩,⟨⟨Z474,Z4102,Z474,Z474⟩,(R u32 Z1484 32),Z2362,Z3446⟩,⟨(R u7 Z697 7),(R u50 Z1699 50),(R u50 Z2551 50),Z3719⟩,⟨(R (R u20 Z976 20) u52 52),(R u6 Z1918 6),(R Z2801 u114 114),Z3881⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3996,(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R Z1320 u89 89) u122 122),(R u44 Z2228 44),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u76 Z554 76),Z4121,(R u76 Z554 76),(R u76 Z554 76)⟩,Z1514,(R u63 Z2392 63),Z3525⟩,⟨Z739,Z1754,(R (R Z2641 u113 113) u123 123),Z3778⟩,⟨(R u6 Z1073 6),(R u7 Z1976 7),Z2838,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3934,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1126 7),Z2059,Z2897⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4054,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u20 Z1377 20),(R Z2302 u61 61),Z3337⟩,⟨⟨Z618,Z4154,Z618,Z618⟩,(R u63 Z1549 63),Z2439,Z3615⟩,⟨(R u20 Z856 20),(R u44 Z1810 44),Z2719,Z3827⟩⟩,⟨⟨⟨Z88,Z3958,Z88,Z88⟩,(R u32 (R u20 Z1174 20) 32),(R u44 Z2128 44),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z421,Z4074,Z421,Z421⟩,Z1430,Z2343,Z3390⟩,⟨(R u70 Z667 70),Z1640,(R Z2486 u108 108),Z3663⟩,⟨Z935,(R Z1851 u108 108),(R u50 Z2766 50),Z3862⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3976,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1237,Z2181,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z495 u12 12),Z4107,(R Z495 u12 12),(R Z495 u12 12)⟩,Z1488,Z2369,Z3472⟩,⟨(R u7 Z706 7),(R u50 Z1710 50),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3735⟩,⟨Z1022,(R u6 Z1925 6),(R u63 Z2808 63),Z3885⟩⟩,⟨⟨⟨(R u7 Z293 7),Z4000,(R u7 Z293 7),(R u7 Z293 7)⟩,(R Z1344 u59 59),(R u44 Z2235 44),Z3304⟩,⟨⟨(R u76 Z567 76),Z4127,(R u76 Z567 76),(R u76 Z567 76)⟩,Z1526,(R u63 Z2399 63),Z3564⟩,⟨(R u76 Z772 76),Z1769,(R (R Z2646 u113 113) u123 123),Z3784⟩,⟨Z1079,(R u71 Z1997 71),(R Z2853 u127 127),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3940,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1142 71),(R u57 Z2070 57),Z2907⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4059,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u20 Z1384 20),(R Z2324 u105 105),Z3353⟩,⟨⟨(R u6 Z635 6),Z4159,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1571,(R u44 Z2448 44),Z3620⟩,⟨Z876,(R Z1822 u52 52),(R Z2726 u61 61),Z3832⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3962,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1193,(R Z2142 u58 58),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R Z443 u12 12),Z4080,(R Z443 u12 12),(R Z443 u12 12)⟩,(R Z1451 u61 61),Z2351,Z3417⟩,⟨(R u70 Z676 70),(R u1 Z1655 1),(R u57 (R u50 Z2496 50) 57),Z3689⟩,⟨(R Z945 u84 84),(R Z1874 u5 5),(R u50 Z2771 50),Z3868⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3986,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1291 u58 58),(R (R (R Z2217 u105 105) u108 108) u123 123),(R u125 Z3194 125)⟩,⟨⟨(R u76 Z503 76),Z4111,(R u76 Z503 76),(R u76 Z503 76)⟩,(R u32 Z1493 32),Z2377,Z3510⟩,⟨(R u71 Z720 71),Z1730,Z2607,Z3742⟩,⟨(R Z1053 u69 69),(R u70 Z1949 70),(R u63 Z2815 63),Z3897⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4006,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1348 u59 59),(R u44 (R Z2247 u12 12) 44),(R (R Z3314 u96 96) u127 127)⟩,⟨⟨(R (R u76 Z577 76) u108 108),Z4132,(R (R u76 Z577 76) u108 108),(R (R u76 Z577 76) u108 108)⟩,(R Z1531 u96 96),Z2410,Z3572⟩,⟨(R u1 Z798 1),Z1778,Z2690,Z3792⟩,⟨(R u70 Z1097 70),(R u71 Z2004 71),Z2859,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3948,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1150 71),(R u57 Z2080 57),Z2911⟩,⟨⟨(R u1 Z377 1),Z4065,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u32 (R u20 Z1393 20) 32),Z2332,Z3376⟩,⟨⟨(R u6 Z644 6),Z4165,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1584 u96 96) u127 127),Z2464,Z3632⟩,⟨(R u20 Z900 20),Z1831,Z2755,Z3839⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3968,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u57 Z1223 57),(R (R (R Z2166 u105 105) u108 108) u122 122),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R u76 Z460 76),Z4085,(R u76 Z460 76),(R u76 Z460 76)⟩,(R Z1475 u89 89),Z2358,Z3427⟩,⟨(R u7 Z688 7),(R u65 Z1673 65),(R u57 Z2503 57),Z3708⟩,⟨(R u20 Z953 20),(R Z1901 u69 69),Z2783,Z3876⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3992,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1295 u58 58),(R (R Z2222 u105 105) u123 123),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u76 Z510 76),Z4117,(R u76 Z510 76),(R u76 Z510 76)⟩,Z1499,Z2382,Z3519⟩,⟨(R u71 Z727 71),(R Z1745 u114 114),(R Z2620 u59 59),Z3762⟩,⟨(R u6 Z1063 6),(R u7 Z1968 7),(R u63 Z2823 63),Z3902⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4010,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1365,Z2285,Z3320⟩,⟨⟨Z586,Z4137,Z586,Z586⟩,(R u32 Z1537 32),Z2419,Z3578⟩,⟨(R u1 Z809 1),Z1794,(R (R Z2699 u84 84) u114 114),Z3806⟩,⟨Z1105,Z2025,(R (R Z2881 u52 52) u64 64),Z3924⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
