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
private def s2108301 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 117659019165736) (lf 548883) (lf 548883)) (lf 8707709976289488486564) (lf 121510330785941) (lf 2089087)) (node (node (lf 83417800140907063963435012) (lf 136354877866086) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 136901614297269) (lf 6241820701) (lf 3195163)) (node (lf 2214830107) (lf 1144019320927797406) (lf 1071984270166999238) (lf 3408215)) (node (lf 30239724216359) (lf 8560262142083443769480) (lf 140203907735727) (lf 1966085))) (node (node (node (lf 92369178460297) (lf 136351522422836) (lf 92369178460297) (lf 92369178460297)) (lf 16040452263) (lf 122610110881991) (lf 141304358969585)) (node (lf 30238650327059) (lf 105016045559979) (lf 8523604047) (lf 3178801)) (node (lf 8117414157133615939732) (lf 5167980613) (lf 1117024664621465768) (lf 3391845)) (node (lf 127005875364007) (lf 14027432139) (lf 132507192107185) (lf 16643981319))) (node (node (node (lf 253969) (lf 126456320278586) (lf 253969) (lf 253969)) (lf 1532083) (lf 119311307448473) (lf 3383707)) (node (lf 1253401) (lf 4094074925) (lf 6376104017) (lf 3440955)) (node (lf 14966841503) (lf 56630687883331) (lf 1062978719843958954) (lf 3309935)) (node (lf 8560118005452542083208) (lf 6375989319) (lf 2039929) (lf 14362001425))) (node (node (node (lf 1187977) (lf 16107864148) (lf 1187977) (lf 1187977)) (lf 1499191) (lf 122610245066955) (lf 3326223)) (node (lf 7969822186296669536392) (lf 4228309039) (lf 23891312676) (lf 3375433)) (node (lf 1859751) (lf 1477220814650114056) (lf 61030076833871) (lf 3416479)) (node (lf 3288703019) (lf 5436448841) (lf 1040491) (lf 100065759117336)))) (node (node (node (node (lf 303109) (lf 16107503656) (lf 303109) (lf 303109)) (lf 4228259887) (lf 990910679573217428) (lf 69826438225983)) (node (node (lf 117108525703317) (lf 139653681234026) (lf 117108525703317) (lf 117108525703317)) (lf 101716973658265) (lf 121510733455517) (lf 3227941)) (node (lf 6241361941) (lf 4094042145) (lf 1071983720075411622) (lf 3539287)) (node (lf 10846928735012546469894) (lf 120410416455883) (lf 140203773485263) (lf 10200743943))) (node (node (node (lf 368657) (lf 116560447045686) (lf 368657) (lf 368657)) (lf 3288719401) (lf 999917878962176198) (lf 3187075)) (node (lf 84022336846697872777953286) (lf 103916399583387) (lf 69825364418591) (lf 3391797)) (node (lf 4228112407) (lf 117111747322053) (lf 1925227) (lf 3539301)) (node (lf 22542605918217) (lf 14027432133) (lf 141303419314385) (lf 11274616849))) (node (node (node (lf 1302673) (lf 139650460008506) (lf 1302673) (lf 1302673)) (lf 169328817643540) (lf 977398781112287384) (lf 3293449)) (node (lf 1261021641035644936) (lf 103916399665309) (lf 193520355475536) (lf 3350935)) (node (lf 2214846489) (lf 118211393167559) (lf 7315742765) (lf 3375481)) (node (lf 1342130966160048171) (lf 14027448519) (lf 3080313) (lf 15435874321))) (node (node (node (lf 1543675923) (lf 126458199326806) (lf 1543675923) (lf 1543675923)) (lf 170427993604118) (lf 999920078253867210) (lf 3227925)) (node (lf 10404224882845128286226) (lf 8523341855) (lf 61029808136231) (lf 3162443)) (node (lf 1351717) (lf 128106595147973) (lf 69826438291535) (lf 3506559)) (node (lf 4094009381) (lf 1080978823360118928) (lf 876603) (lf 117657945423896)))) (node (node (node (node (lf 319495) (lf 102266661453876) (lf 319495) (lf 319495)) (lf 7449600047) (lf 1761367) (lf 141304358756543)) (node (lf 116558702772373) (lf 833265998702641304) (lf 14832803997) (lf 3227943)) (node (lf 10537361557) (lf 175926021586976) (lf 136904835915977) (lf 3277151)) (node (lf 12282306727) (lf 128656686547147) (lf 9372026984762366017742) (lf 12482723847))) (node (node (node (lf 9887797121271134814212) (lf 128655075131446) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 132503030833321) (lf 999917328870719638) (lf 3252619)) (node (lf 118208171548823) (lf 855787295844155546) (lf 122610245099679) (lf 3522869)) (node (lf 10805829783) (lf 116561924391109) (lf 131407546245323) (lf 3457383)) (node (lf 1333088032240467976) (lf 15906480325) (lf 8892402629997261095088) (lf 12214255633))) (node (node (node (lf 1695903) (lf 126457259802696) (lf 1695903) (lf 1695903)) (lf 103915996995733) (lf 1794139) (lf 3260685)) (node (lf 101715094462601) (lf 12685058221) (lf 193520355377184) (lf 3522881)) (node (lf 270361) (lf 117661570236615) (lf 132507057873069) (lf 3473785)) (node (lf 15772000427) (lf 14966972619) (lf 141303956185273) (lf 1966097))) (node (node (node (lf 29138736029715) (lf 139652339056726) (lf 29138736029715) (lf 29138736029715)) (lf 105015642742935) (lf 999919527894007962) (lf 3227927)) (node (lf 120407194837147) (lf 105015911309471) (lf 196819494158374) (lf 3342673)) (node (lf 3557138469) (lf 128106595147913) (lf 132507192090855) (lf 12080021509)) (node (lf 11611234469) (lf 14698602707) (lf 17248919741) (lf 16107372568)))) (node (node (node (node (lf 79790579942186610048679940) (lf 119858847760436) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11745452199) (lf 188022327394326) (lf 140754602934462)) (node (lf 47830433718291) (lf 1116994424494424216) (lf 8523604059) (lf 3424553)) (node (lf 12684894365) (lf 1613893) (lf 136905372803241) (lf 3440993)) (node (lf 127005875314855) (lf 7315529805) (lf 9372026984762097385646) (lf 14630469639))) (node (node (node (lf 1417373) (lf 109963645616186) (lf 1417373) (lf 1417373)) (lf 12550840499) (lf 136903762043081) (lf 3449251)) (node (lf 117658348617879) (lf 4094124085) (lf 140202699579551) (lf 3473719)) (node (lf 12819095707) (lf 56630151028807) (lf 131407411765419) (lf 3309933)) (node (lf 128105521160357) (lf 5436465227) (lf 1859795) (lf 13422362641))) (node (node (node (lf 139273) (lf 117661971955796) (lf 139273) (lf 139273)) (lf 846777897163571348) (lf 122610379350171) (lf 3211535)) (node (lf 119309428007061) (lf 4228341815) (lf 1925347) (lf 3178821)) (node (lf 1400997) (lf 44535120453701) (lf 16175177901) (lf 3195259)) (node (lf 129205167055019) (lf 16040845519) (lf 140754200363192) (lf 17046683665))) (node (node (node (lf 29139004497941) (lf 136354072559706) (lf 29139004497941) (lf 29139004497941)) (lf 855785096552431766) (lf 6241869853) (lf 3424537)) (node (lf 119857371906203) (lf 140200551833775) (lf 131407277777063) (lf 3473749)) (node (lf 12148121765) (lf 8560262142083443769540) (lf 140203907735783) (lf 14227767301)) (node (lf 12685025453) (lf 186923151433796) (lf 17181802684) (lf 100066832859176))))) (node (node (node (node (node (lf 1161964988953313284) (lf 119858042454056) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 1433647) (lf 121510599237781) (lf 8523735135)) (node (node (lf 83418980732527781374738436) (lf 139653412798566) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 101717107875993) (lf 12839352759550854397980) (lf 3244315)) (node (lf 2214830101) (lf 4228358193) (lf 1071984270166999206) (lf 3424599)) (node (lf 56628003282983) (lf 8560262142083443753096) (lf 140203773485287) (lf 16643981317))) (node (node (node (lf 109961364504713) (lf 139650057355316) (lf 109961364504713) (lf 109961364504713)) (lf 16040583343) (lf 122610110881943) (lf 17249018097)) (node (lf 47830836371475) (lf 105016045559963) (lf 8523603999) (lf 3260721)) (node (lf 1302559) (lf 5704851525) (lf 1080992019110232232) (lf 3424613)) (node (lf 1035927981531660455) (lf 13758980293) (lf 141303419363561) (lf 17046683655))) (node (node (node (lf 385041) (lf 128655343566906) (lf 385041) (lf 385041)) (lf 1482805) (lf 136903762026649) (lf 3178761)) (node (lf 18143619768341) (lf 4094074909) (lf 6376103969) (lf 3277117)) (node (lf 8191210140627843104918) (lf 56630687948871) (lf 1071985919098699946) (lf 3342703)) (node (lf 8560118009301034123400) (lf 7449731143) (lf 3080313) (lf 14362484822))) (node (node (node (lf 1319057) (lf 136353669906516) (lf 1319057) (lf 1319057)) (lf 34638307581975) (lf 122610245066907) (lf 3522835)) (node (lf 7969822190145161576584) (lf 4228309023) (lf 195720318058532) (lf 3408201)) (node (lf 1466539) (lf 1477224663142154248) (lf 61030076833839) (lf 3359103)) (node (lf 3288703013) (lf 12396576851988690042896) (lf 1040475) (lf 102264782405656)))) (node (node (node (node (lf 565253) (lf 136350717116456) (lf 565253) (lf 565253)) (lf 7449485359) (lf 972894631594852500) (lf 1720444884026638398)) (node (node (lf 117110136316053) (lf 16644964472) (lf 117110136316053) (lf 117110136316053)) (lf 136901614280873) (lf 14832853197) (lf 3309861)) (node (lf 6241624093) (lf 1441185969645944864) (lf 136905372803303) (lf 3391835)) (node (lf 10847144907794660253702) (lf 129207314784459) (lf 140203773485231) (lf 11274616839))) (node (node (node (lf 630801) (lf 117659958689846) (lf 630801) (lf 630801)) (lf 3288703017) (lf 999917878962176150) (lf 3195139)) (node (lf 84023517438318590189256710) (lf 105015911211163) (lf 105785658223678075989245982) (lf 3424565)) (node (lf 6375596055) (lf 13691846853) (lf 7449976939) (lf 3359079)) (node (lf 26940786663433) (lf 14832771277) (lf 141303419314353) (lf 11275477032))) (node (node (node (lf 1433745) (lf 116561655005256) (lf 1433745) (lf 1433745)) (lf 169328347742228) (lf 1117012018962530456) (lf 3178765)) (node (lf 1261025489527685128) (lf 12685107381) (lf 1585318752055590944) (lf 3375425)) (node (lf 270367) (lf 127007486189767) (lf 1639370194860736556) (lf 3408249)) (node (lf 102816082665643) (lf 14966989007) (lf 3080313) (lf 15436226662))) (node (node (node (lf 1812111379) (lf 128657222615126) (lf 1812111379) (lf 1812111379)) (lf 1396149973036613654) (lf 999920078253867162) (lf 3277077)) (node (lf 10404368998033204142098) (lf 69823216672815) (lf 196819964190790) (lf 3342667)) (node (lf 29140078370853) (lf 119311039013063) (lf 69826438291503) (lf 1187845)) (node (lf 7315234853) (lf 1080978823360086160) (lf 745531) (lf 119856968712216)))) (node (node (node (node (lf 581639) (lf 109963242962996) (lf 581639) (lf 581639)) (lf 11879702699) (lf 52232641372183) (lf 140203773386943)) (node (lf 116560313417877) (lf 1116994424628740264) (lf 995415378645057692) (lf 3309863)) (node (lf 12684861595) (lf 175925887369248) (lf 136904835915945) (lf 3318163)) (node (lf 15503532199) (lf 1679437) (lf 9372026984762366017710) (lf 13422362631))) (node (node (node (lf 1286289) (lf 16107618358) (lf 1286289) (lf 1286289)) (lf 797232803100295312) (lf 119311441764553) (lf 3285391)) (node (lf 118209782161559) (lf 846779546229620890) (lf 140202699612367) (lf 3359031)) (node (lf 12819112095) (lf 1630279) (lf 130307900334283) (lf 3506535)) (node (lf 1333091880732508168) (lf 15906611405) (lf 9445818464107209818288) (lf 12215001142))) (node (node (node (lf 1695919) (lf 128656283091016) (lf 1695919) (lf 1695919)) (lf 103916265447573) (lf 12765570287955624935450) (lf 3293453)) (node (lf 119307280507017) (lf 12685058205) (lf 193520221159456) (lf 3547567)) (node (lf 88521290514576) (lf 126457663258823) (lf 15906726093) (lf 3506553)) (node (lf 129205167038635) (lf 16040714443) (lf 141303956054201) (lf 1966225))) (node (node (node (lf 46730922074131) (lf 126458467762266) (lf 46730922074131) (lf 46730922074131)) (lf 855785096552530086) (lf 1810525) (lf 3277079)) (node (lf 120409073885339) (lf 140200551866551) (lf 1612349146650951718) (lf 3375445)) (node (lf 10773132750418941878276) (lf 128107132035269) (lf 140203907735787) (lf 12214255621)) (node (lf 12684992683) (lf 119861130461395) (lf 17248788669) (lf 136349643374616)))) (node (node (node (node (lf 79791760533807327459983364) (lf 126455917625396) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12819226795) (lf 1540282755446259734) (lf 140203706269886)) (node (lf 30238650343447) (lf 1531963) (lf 6376054863) (lf 3457321)) (node (lf 12684861589) (lf 4899512387) (lf 132506789159081) (lf 3490145)) (node (lf 12282355879) (lf 6241755205) (lf 9372022478413690945710) (lf 15435874311))) (node (node (node (lf 1679517) (lf 116560715481146) (lf 1679517) (lf 1679517)) (lf 1482931) (lf 119311441666201) (lf 3482023)) (node (lf 117659959230615) (lf 4094124077) (lf 1004422578034032798) (lf 3506487)) (node (lf 14966579355) (lf 56630687899719) (lf 1071986469458690250) (lf 3342701)) (node (lf 6789194545579406164104) (lf 5436465223) (lf 1859763) (lf 13422960712))) (node (node (node (lf 270353) (lf 119860995244116) (lf 270353) (lf 270353)) (lf 828761849185206420) (lf 121510733439179) (lf 3244303)) (node (lf 6789122479188201341064) (lf 4228341807) (lf 7315431461) (lf 3162439)) (node (lf 1859749) (lf 40136939708425) (lf 1080994218401956012) (lf 3219847)) (node (lf 15772115115) (lf 8781650092566125297862) (lf 140754200232120) (lf 17046839422))) (node (node (node (lf 46731190542357) (lf 139652607492186) (lf 46731190542357) (lf 46731190542357)) (lf 855784546461073558) (lf 51133398294605) (lf 3490073)) (node (lf 119859250954395) (lf 140200551833759) (lf 128108608413863) (lf 3490133)) (node (lf 99517413531813) (lf 7969930299079227113608) (lf 132507192058063) (lf 14630469637)) (node (lf 12684992677) (lf 186923151433748) (lf 17181671612) (lf 102265856147496))))) (node (node (node (node (node (lf 73733) (lf 126455112319016) (lf 73733) (lf 73733)) (lf 3288719403) (lf 121510330671253) (lf 8523735103)) (node (node (lf 83418980840616371454885892) (lf 16108044394) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 136901614297257) (lf 121510733455565) (lf 3277083)) (node (lf 6241394717) (lf 4228358177) (lf 1044962122311188646) (lf 3473751)) (node (lf 56628540153895) (lf 1663051) (lf 131407411994831) (lf 17046683653))) (node (node (node (lf 109962438246537) (lf 102266795671606) (lf 109962438246537) (lf 109962438246537)) (lf 8781505959783715651750) (lf 122609976631447) (lf 141304291852528)) (node (lf 47832446984211) (lf 103916399648939) (lf 52232909938767) (lf 3309873)) (node (lf 2214846487) (lf 5704884293) (lf 1117020816129196200) (lf 3457381)) (node (lf 1384489) (lf 14832738507) (lf 141303419347177) (lf 10200743953))) (node (node (node (lf 647185) (lf 16107651130) (lf 647185) (lf 647185)) (lf 33538661720085) (lf 136903761928345) (lf 3211529)) (node (lf 18143619768329) (lf 11658617006051033448476) (lf 6376005665) (lf 3244351)) (node (lf 1318945) (lf 98530627489893313900199942) (lf 1941613) (lf 3482023)) (node (lf 8560118009301034107016) (lf 7449862223) (lf 3080313) (lf 14630469649))) (node (node (node (lf 1450129) (lf 139652204838996) (lf 1450129) (lf 1450129)) (lf 170428463505446) (lf 122610245001371) (lf 3178773)) (node (lf 7969822190145161560200) (lf 8523341879) (lf 195720318058532) (lf 3424585)) (node (lf 1859755) (lf 1477224663142137864) (lf 69826438324303) (lf 3383707)) (node (lf 4094042157) (lf 132505178579145) (lf 1040443) (lf 109961363914776)))) (node (node (node (node (lf 73735) (lf 139649252048936) (lf 73735) (lf 73735)) (lf 4228243495) (lf 990909030104334484) (lf 141304358887647)) (node (node (lf 117110136348821) (lf 17047617662) (lf 117110136348821) (lf 117110136348821)) (lf 136901614280857) (lf 14832853149) (lf 3162407)) (node (lf 85837127663781805736280084) (lf 175926021685296) (lf 132506789404873) (lf 3277149)) (node (lf 88859811120685952419553286) (lf 129207314800843) (lf 140203773452495) (lf 12080021511))) (node (node (node (lf 630813) (lf 119858981978166) (lf 630813) (lf 630813)) (lf 11215841098488869093392) (lf 972895731106496662) (lf 3219847)) (node (lf 84023517546408279781031942) (lf 855787295844221098) (lf 122610245099727) (lf 3473717)) (node (lf 6375858207) (lf 14228717765) (lf 7449960523) (lf 3408231)) (node (lf 26940786647049) (lf 15906513101) (lf 9445818464107210014928) (lf 12080021521))) (node (node (node (lf 1695889) (lf 117661166649416) (lf 1695889) (lf 1695889)) (lf 1387141674136010772) (lf 1117012018962432152) (lf 3195149)) (node (lf 1261025489527668744) (lf 12685107373) (lf 193520355475488) (lf 3408193)) (node (lf 2214830105) (lf 127008023060679) (lf 16175177963) (lf 3424633)) (node (lf 129204361732267) (lf 16040730831) (lf 3080313) (lf 15704342545))) (node (node (node (lf 1234000593027235859) (lf 16107880534) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 105015777091751) (lf 999920078253801626) (lf 3162391)) (node (lf 10404369013426501156891) (lf 96114251522628260181950494) (lf 196819964190758) (lf 3178833)) (node (lf 3020234789) (lf 128107668906183) (lf 13503516619794991923246) (lf 10200743941)) (node (lf 7315365933) (lf 14430150867) (lf 1702429935492874298) (lf 126454038577176)))) (node (node (node (node (lf 1122313) (lf 116560312827956) (lf 1122313) (lf 1122313)) (lf 12819243183) (lf 188022797295686) (lf 140754603065566)) (node (lf 1237015) (lf 1116994424628740248) (lf 1826911) (lf 3375401)) (node (lf 14832345243) (lf 4765294659) (lf 128108608430249) (lf 3375457)) (node (lf 100617059377319) (lf 5436448837) (lf 8855513644349823500462) (lf 14227767303))) (node (node (node (lf 1417361) (lf 136351656640566) (lf 1417361) (lf 1417361)) (lf 1080961229026328720) (lf 136903762043093) (lf 3350935)) (node (lf 118209782210711) (lf 855786745484361882) (lf 140202699612319) (lf 3408183)) (node (lf 14966595743) (lf 47833655337027) (lf 130307900137643) (lf 3539303)) (node (lf 1333091880732491784) (lf 8707854109071898132676) (lf 9445818464106941382832) (lf 12482723857))) (node (node (node (lf 113261375897744) (lf 16107765832) (lf 113261375897744) (lf 113261375897744)) (lf 103915996881045) (lf 122610379350227) (lf 3326221)) (node (lf 119309428007063) (lf 851282596235411612) (lf 15772475619) (lf 3391811)) (node (lf 88521156264080) (lf 126458200178887) (lf 15906726061) (lf 3539321)) (node (lf 12550791339) (lf 14966972615) (lf 136904835801273) (lf 16643981329))) (node (node (node (lf 46731190509587) (lf 128657491050586) (lf 46731190509587) (lf 46731190509587)) (lf 855785096552530070) (lf 6241869909) (lf 3375385)) (node (lf 120409073901723) (lf 140200551866543) (lf 128108608643271) (lf 3391829)) (node (lf 11611218085) (lf 128107668906181) (lf 132507192090831) (lf 12482723845)) (node (lf 15906218155) (lf 1744981) (lf 15906611389) (lf 139648178307096)))) (node (node (node (node (lf 79791760605864921497911300) (lf 128654940913716) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040452267) (lf 122610110882003) (lf 17249067257)) (node (lf 47830836387863) (lf 4228341787) (lf 8523604055) (lf 3522857)) (node (lf 14832345237) (lf 46734412128323) (lf 136904835670185) (lf 3514795)) (node (lf 15503581351) (lf 7315497029) (lf 132507192107241) (lf 15704342535))) (node (node (node (lf 1679533) (lf 117660227125306) (lf 1679533) (lf 1679533)) (lf 12550856883) (lf 136903762043033) (lf 3514795)) (node (lf 963870386419859607) (lf 4094124061) (lf 1144036915530023070) (lf 3522871)) (node (lf 12819095703) (lf 47834057990211) (lf 1071986469458690218) (lf 3211631)) (node (lf 8560118009301034123428) (lf 6376005711) (lf 1728691) (lf 14227767313))) (node (node (node (lf 401425) (lf 126458065109076) (lf 401425) (lf 401425)) (lf 846776247694688404) (lf 121510733439131) (lf 3260687)) (node (lf 7969714099905612644488) (lf 4228341791) (lf 23891640388) (lf 3211591)) (node (lf 1400999) (lf 44535120437257) (lf 1957999) (lf 3277179)) (node (lf 1053944579064430763) (lf 1712209) (lf 136904768684216) (lf 92369177608216))) (node (node (node (lf 46732801155093) (lf 128658296356966) (lf 46732801155093) (lf 46732801155093)) (lf 101717107974313) (lf 51133398294557) (lf 3522841)) (node (lf 119859250970779) (lf 860289795624386718) (lf 131407143526599) (lf 3539285)) (node (lf 98967590600869) (lf 8560226109437932765320) (lf 132507192058031) (lf 15435874309)) (node (lf 15906218149) (lf 186922681532436) (lf 140753327849660) (lf 109962437656616))))) (node (node (node (node (node (lf 172037) (lf 128654135607336) (lf 172037) (lf 172037)) (lf 3288719399) (lf 990910679573217476) (lf 8523604031)) (node (node (lf 99516339658901) (lf 136355146301546) (lf 99516339658901) (lf 99516339658901)) (lf 136901614297241) (lf 14832853205) (lf 3490077)) (node (lf 4093878293) (lf 4228259873) (lf 1071984270166769830) (lf 3490135)) (node (lf 56628540203047) (lf 12175328519692063703115) (lf 131407411994799) (lf 1187847))) (node (node (node (lf 237585) (lf 109963377180726) (lf 237585) (lf 237585)) (lf 1450033) (lf 122609976533143) (lf 3162371)) (node (lf 47832447049751) (lf 103916399648923) (lf 69825364451415) (lf 3375413)) (node (lf 4228128799) (lf 97926090784102505085681668) (lf 1117024664621220008) (lf 3506533)) (node (lf 26940786663461) (lf 15906480331) (lf 132507057856721) (lf 10201735192))) (node (node (node (lf 9961593105864873607174) (lf 136351925076026) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 169328817643556) (lf 1117012018962530504) (lf 3227913)) (node (lf 1261025489527685140) (lf 103916399665325) (lf 6241787937) (lf 3309887)) (node (lf 2214846489) (lf 98531217785703672605851654) (lf 7315742797) (lf 3252619)) (node (lf 1400875) (lf 14027448523) (lf 3080313) (lf 14630920282))) (node (node (node (lf 1712273) (lf 119861129461846) (lf 1712273) (lf 1712273)) (lf 170428463505430) (lf 120410684874907) (lf 3195157)) (node (lf 1269787) (lf 8523341871) (lf 1892455) (lf 3457353)) (node (lf 1017911383730471076) (lf 119310502125765) (lf 69826438324271) (lf 3441023)) (node (lf 7315267629) (lf 941365585509941392) (lf 876635) (lf 116558433779736)))) (node (node (node (node (lf 188423) (lf 100067638165556) (lf 188423) (lf 188423)) (lf 7449468967) (lf 990910679573102740) (lf 141304358887615)) (node (node (lf 98966516727957) (lf 139654620758136) (lf 98966516727957) (lf 98966516727957)) (lf 136901614182553) (lf 14832804045) (lf 3211559)) (node (lf 10805813403) (lf 175926021685280) (lf 132506789404841) (lf 3342685)) (node (lf 11745435815) (lf 119860593524939) (lf 140203773452463) (lf 12214255623))) (node (node (node (lf 630829) (lf 126456051843126) (lf 630829) (lf 630829)) (lf 132503030849705) (lf 999917878962077846) (lf 3227907)) (node (lf 100615985504407) (lf 855787295844221082) (lf 140202699612375) (lf 3506485)) (node (lf 10805829787) (lf 14228750533) (lf 131407546245347) (lf 3424615)) (node (lf 1333091880732508196) (lf 14832738501) (lf 9445818464107210014896) (lf 12080783412))) (node (node (node (lf 1433759) (lf 119860189937736) (lf 1433759) (lf 1433759)) (lf 101716973740181) (lf 1117012018828214424) (lf 3244301)) (node (lf 101715094462613) (lf 12685107357) (lf 1585318752055590944) (lf 3440961)) (node (lf 270365) (lf 127008023109831) (lf 132507057873101) (lf 3449251)) (node (lf 12550774955) (lf 13893198023) (lf 141303956185305) (lf 15704662122))) (node (node (node (lf 1220629) (lf 136353804124246) (lf 1220629) (lf 1220629)) (lf 105015777091735) (lf 990912328639266970) (lf 3211543)) (node (lf 102815008792731) (lf 105015911309487) (lf 1612349146650951718) (lf 3211601)) (node (lf 3557105701) (lf 119310502125705) (lf 13503584176538449985582) (lf 11274616837)) (node (lf 11879686315) (lf 14698586323) (lf 17248919773) (lf 128653061865496)))) (node (node (node (node (lf 40134926082057) (lf 117659824472116) (lf 40134926082057) (lf 40134926082057)) (lf 16040468655) (lf 188022797295638) (lf 140754603065534)) (node (lf 30238247673875) (lf 1116994424628641944) (lf 6376087639) (lf 3408169)) (node (lf 10805813397) (lf 1450199766641705027) (lf 136905372803273) (lf 3408225)) (node (lf 127005338443943) (lf 6241787981) (lf 9372026984762365821102) (lf 14362001415))) (node (node (node (lf 1679505) (lf 139650191573046) (lf 1679505) (lf 1679505)) (lf 12282405043) (lf 119311441764505) (lf 3416479)) (node (lf 100066162573463) (lf 1548349) (lf 140202699579599) (lf 3424567)) (node (lf 10671579287) (lf 56629748359235) (lf 131407411962059) (lf 3195245)) (node (lf 128105521160359) (lf 1695823) (lf 9445818463007429755056) (lf 12483436602))) (node (node (node (lf 1187857) (lf 139651399532616) (lf 1187857) (lf 1187857)) (lf 846777897163571364) (lf 122610379350219) (lf 3162383)) (node (lf 119307280490633) (lf 1564735) (lf 1892579) (lf 3490115)) (node (lf 1368229) (lf 1646665) (lf 16175177933) (lf 3187075)) (node (lf 15772016811) (lf 16040714439) (lf 140754200363224) (lf 16644186232))) (node (node (node (lf 46732801122323) (lf 16107913306) (lf 46732801122323) (lf 46732801122323)) (lf 828762948696850582) (lf 6241869901) (lf 3408153)) (node (lf 102265185861787) (lf 140200551866527) (lf 131407277777095) (lf 3424597)) (node (lf 12148088997) (lf 128106595131529) (lf 132507192090799) (lf 13422362629)) (node (lf 11879686309) (lf 51132995510293) (lf 17181802716) (lf 98967321215016)))) (node (node (node (node (lf 110512261243017) (lf 16107601972) (lf 110512261243017) (lf 110512261243017)) (lf 12819226791) (lf 119311441748119) (lf 17249067249)) (node (lf 47832447000599) (lf 11584834534455803985946) (lf 6376054815) (lf 3162411)) (node (lf 14832607389) (lf 5704818755) (lf 1117024664621465800) (lf 3375461)) (node (lf 15503646887) (lf 7315628109) (lf 132507192107217) (lf 1966087))) (node (node (node (lf 112161730035856) (lf 119859250413626) (lf 112161730035856) (lf 112161730035856)) (lf 1499315) (lf 136903762026697) (lf 3547567)) (node (lf 117659959279767) (lf 33539064504349) (lf 1144036915261587614) (lf 3391803)) (node (lf 14966579351) (lf 56630151012419) (lf 1071986469458493610) (lf 3285391)) (node (lf 8560081976655523119240) (lf 7449747535) (lf 15168323762) (lf 14228267092))) (node (node (node (lf 663569) (lf 128657088397396) (lf 663569) (lf 663569)) (lf 846777897163456660) (lf 121510733373595) (lf 3293455)) (node (lf 7969822190145161576596) (lf 8523341883) (lf 23891640356) (lf 3227975)) (node (lf 1466535) (lf 1477224663142154308) (lf 69826438324327) (lf 3309947)) (node (lf 1417261) (lf 5436465225) (lf 1153058409375531192) (lf 98966247473176))) (node (node (node (lf 46732801187861) (lf 16108011622) (lf 46732801187861) (lf 46732801187861)) (lf 101717107974297) (lf 6241820749) (lf 3162395)) (node (lf 1286173) (lf 1144019321196232862) (lf 131407143297191) (lf 3359063)) (node (lf 1368103) (lf 8560262138234951729288) (lf 140203907735759) (lf 15704342533)) (node (lf 15906349229) (lf 1531274456545656852) (lf 15839494332) (lf 116559507521576))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x44407b8049007d 0x224e045840a9123 0x13c244ac1930a09 0x11a44bc4310666) (w 0x1d6c32c48998cb2 0x226e00180470c56 0x12cc234489d830e 0x154c01f489f871a)) (q (w 0x1cac27548a18aaa 0x229619984149147 0x170a453c7570dd9 0x22ae32088a98e92) (w 0x22be20a88ad8dfe 0x195a458c61d0c2d 0x187430a48a7914e 0x22d63b286b29167))) (q (q (w 0x172413288b78e92 0x189c3ab864a9173 0x22f600188bb8062 0x193245fc6270005) (w 0x1964316c0310c5a 0x5fc0b481668cb3 0x1cac35484ed048e 0x1d243a586410c6e)) (q (w 0x187430c48c18b8a 0x7fc1d3803e9187 0x2282462c53d0a86 0x122c01f48c7859e) (w 0xc0b888ba9193 0x232e32086f29177 0xc8c45188cd87f2 0x1dc1fd48a38676)))) (q (q (q (w 0x234626a85be919f 0x234e31b86a90491 0x235625a84b300a9 0xfec465c8cb0dfd) (w 0x27c03e88d7882e 0x236e0c2826491b3 0x99a46ec32307f1 0x18ec39248df813e)) (q (w 0x238e3a884dd11c3 0x239617b84b90c35 0x1cc2473c06f07f5 0x23ae35c88e98e8a) (w 0x2272476c26509da 0x1d2a477c0a7014a 0x23ce39088f18ec2 0x15fc47ac61f0c29))) (q (q (w 0x23e626b85be91ef 0x23ee17b82f500a9 0x11aa0e5c1cb0561 0x17da47ec5bd054e) (w 0x75415a48ff874e 0xe9c0fa803e9203 0x241631086149207 0x1412483c22300a9)) (q (w 0x150a484c1930a26 0xf5c02a490b83b6 0xf5c483490d8b1e 0xfb421a842a920f) (w 0x23fe1d288fe921f 0x1caa488c32309c1 0xa0413b49138eca 0x23c43544915846e))))) (q (q (q (q (w 0x16d248bc5c911e3 0x10cc21649198af2 0xd0c20a491b87da 0x1d1c36f44a5894a) (w 0x13aa48ec65b0dbf 0x247e1a18415078a 0x248631d87510b99 0x1c8427049238dce)) (q (w 0x2486490869a924b 0x92a48dc34d1235 0x1dc4493c009000e 0x1a463a386909253) (w 0x2492495c7450ea1 0x24b63a589258c6e 0x2c004892f8b92 0xce619c84ea9263))) (q (q (w 0x1722499c4af0861 0x244c3a448f391e6 0x1d943b1493589d6 0x24e647086ac926f) (w 0x1aba49dc7610de9 0x92c49ec6fb0e3a 0x1c943a286f8927f 0x1bea4a1c3fd1283)) (q (w 0x9f413b49458c7a 0x1aa41254947846e 0x25262e4874b0ec2 0x252e25c858100a9) (w 0x253631b874b0b8d 0x18fc358494f8dea 0x254e48b824692a3 0x1a6a4aac4b10861)))) (q (q (q (w 0x22d4353492b9256 0x190434a81b092af 0x1c1fe49598d66 0x15e430b495b8016) (w 0x12b41c6847092bb 0x1a6e31d869a92bf 0x13b24b0c3fd0ef1 0xaba4b1c75111d2)) (q (w 0x142c3c049658596 0x1a024b3c1850efa 0x1d342e246818eb6 0x1b3a4b4c6cf0c72) (w 0x1d8a4b5c74d0e9e 0x1d5c33f496d9156 0x25be31c874c8cff 0x1b2e35987650d95))) (q (q (w 0x175a4b8c329080d 0x1c7433d49738a2e 0x25de2ac803e92eb 0x1aa24bcc7610e41) (w 0x1d4c2e3497b8ec2 0x1b324bec67b0c7a 0xa042ed497f92f6 0x260e28585d69303)) (q (w 0x1524c2c6390e31 0x252c30c4987843e 0xd34280494b8c2e 0x262e2c686149313) (w 0xbcc157498d896e 0x155c4bb498f847a 0x2c00484e092ef 0x264e31b87211323)))))) (q (q (q (q (q (w 0x1a624cac9431221 0x18fc34e46998e9e 0x190439584f08d3b 0xa042ee48a99152) (w 0x26662638364932f 0x266e37a87610e2d 0x54406689930ced 0x3324c9c007000a)) (q (w 0x1c944c8499d82a2 0x18d4330499f8c76 0x155c01f4635808e 0x2400389488cc3) (w 0x268e19d84ea9343 0x198616982d10cc1 0x6c24d2c9130e3d 0x1d9437f496792ce))) (q (q (w 0x256c4cf86f8934f 0x1c0e3a78702933f 0x259a4d4c7650e3d 0x24124b3c009000a) (w 0x1bfc20a49ab8ae6 0x267c3bc49ad8c82 0x188c3c0499f8886 0x110c4b049af8f06)) (q (w 0x18ec39284e092c3 0xa342ec49b18df2 0x175c37d89609367 0x1dc412586af0c7a) (w 0x2c00480071366 0x26d614685da92c3 0xa3c3b989670edd 0x18dc2ed8697050e)))) (q (q (q (w 0x26d43b8824b0d52 0x240038961133e 0x1e0c4c9876d135e 0x258649d874a8ee7) (w 0x13324b3c17f04c9 0x5fc284499f892e 0x248e4918360935f 0xff2373c7450dcd)) (q (w 0x64413b49b7929e 0x24c649887729373 0x14024ddc50d0a05 0x123446449bd8696) (w 0x11a424680f69193 0x27061f889bf88e2 0x270e438843510c9 0x16d24e2c0170199))) (q (q (w 0xebc19749c78afa 0x272e47f838e9393 0x27362be819d0a05 0x25da4e7c1990385) (w 0x27462fd85f90922 0xcba4e9c3ef08d5 0x1d5c37449d58746 0x275e49c84de8dd3)) (q (w 0xfe24afc3f112bd 0xc8c4ecc4dd1282 0x277603e824893b7 0x10524efc5b70fa5) (w 0x18a445f49e18676 0x278e23487c6917f 0x13724f2c8f309b9 0x1f41fd49e78646))))) (q (q (q (q (w 0x27ae22287a713d3 0x278a4f6c9e70f75 0x1f6a4f1c4950932 0x13ac3e549ef8bc2) (w 0xc24f8c7d30af2 0x17a43db49f38c96 0x19430f891893eb 0x17843e7491980ce)) (q (w 0x27e630f87d293ef 0x137a4fdc55d0c2e 0xae412349fd8a8a 0x1f5c21c835493ff) (w 0x1cac32087490b92 0x15740bf833309de 0x146c2da81bf06fa 0x19c0328061009a))) (q (q (w 0x1ae41344a0189ce 0x1ecc398809f0c76 0x15740bf828509de 0x16d40df81c50676) (w 0x110c28c87c30f4e 0x19c0328061086a 0x280e0a880ca89df 0x32c24a80950861)) (q (w 0x10dc3d3815109a2 0xd641ad87c307da 0x281627583330676 0x281e30b82f313e9) (w 0x99c21b88ef0f85 0x1dac02b8243052a 0x972504c7b30f0e 0xb2c11c85fb0806)))) (q (q (q (w 0xb5c17e8a090f5e 0x1f6a504c04b0092 0x281c504855f13f6 0x1f6c2b0855d02d2) (w 0xae418749fb8abe 0x1edc504c151140f 0x9f417987af1417 0x185c16b82650f66)) (q (w 0xcec3e184370f4e 0x157c3ed89fb09e2 0x1acc18d8a050aba 0x1b3c3a486410e56) (w 0x19ec3a686390e32 0x1f5c2e487530c7a 0x1eec19187bf09de 0x1f3c0b483191402))) (q (q (w 0x12540a884d093f7 0x1f0c21b87a70c2a 0x157c19d83590fb6 0x5fc27684f10aba) (w 0x1cac38c89fb0376 0x1d243a686410c72 0x1f5c03280610b92 0x1eec19187bf09de)) (q (w 0x1f3c0b483191402 0x22ae455872a89df 0x13be39084ef09b9 0x1efa4fdc07d07f9) (w 0x922500c47307f2 0x179c3e34a0580f2 0x1bd45008487141b 0x13bc2a284db0bee))))))) (q (q (q (q (q (q (w 0x187c3ed44ef8f9e 0x52c17183109403 0x13bc2f08a00941f 0x29c13344ef8f9e) (w 0x13bc3e94a0185c6 0x7a40f1831289df 0x1f3c48c89ee9423 0x285604f84189427)) (q (w 0x13bc3e5850f1425 0x196632c804689df 0x285e03c814d018d 0x18aa50cc1510625) (w 0x23c206462b8eb6 0x13be27787d29437 0x10d43dd83230f7d 0x284c3e94a1d8872))) (q (q (w 0x1f6c17987b6943f 0x17da510c5e10bd2 0x8e44fa4a238c3a 0x27d616589f4944b) (w 0x188c2fb4a2784ae 0x289412d84031453 0x28b628589189457 0x1f3c517ca25144d)) (q (w 0x1f2c48c87da9463 0x9a4133818505ca 0x32c33a86410d66 0xa043d9809f02a2) (w 0x5c3e98a310baa 0xc8c3df84430f4e 0x1eac0b787af02d2 0x28c650e87c309de)))) (q (q (q (w 0x15c039807b1179 0x972519c7870ed6 0x2445128a3593ea 0x28c43dd843f088a) (w 0x1ebc0b487cf0066 0x28c627787ab02de 0x19c032854513bd 0x174c2ea84dd13bf)) (q (w 0xff4037825a946f 0x28ac3e94a39944a 0x28ae3e784dd0a8a 0x28ee35987650ce9) (w 0x1f3c51c8a2b0f7d 0x1bd40b48a31146e 0x1eac0b787af0e42 0x6b40664a2b89de))) (q (q (w 0x18f4367867b0626 0x17343a687530c72 0xc9426e4a3182a2 0xadc51845478a8e) (w 0x1f3c5128256946f 0xb64367830e9473 0x8dc3a687b30c72 0x1bc0a8825b0b9a)) (q (w 0xadc1658a370f6e 0x5bc3d781691472 0x13bc3d58a2b0fae 0x172445b82669473) (w 0x1ecc3db82d9147b 0x97c04a80b30596 0x28fe031806101b6 0xc8c51f806f07f9))))) (q (q (q (q (w 0x10ec21b87bb0f7e 0x1bd40b48a390f4e 0x28ac3eb816f0f5e 0x1efa51cc4ef0f56) (w 0x10dc3dd8a3f93ce 0x6142784a418876 0x4241ef84d29487 0x199432d8085008e)) (q (w 0x19b433886290c62 0xc4c0948229015a 0x1a412e82b7061e 0x54406680cb00de) (w 0x1dac02b8261046e 0x21600b87af0f0e 0x972318c5450bfd 0x21414b4671944a))) (q (q (w 0x18f436787190cf6 0x17343a687530c72 0x1f5c1fa84330f76 0x2163d387c30f56) (w 0x291612e8237052d 0x18a4065866d0159 0xc4c32582dd035a 0x5441308031061e)) (q (w 0xa5c039807b0f6e 0x291415b8a370596 0x18e431e86cf0cf6 0x15c2e6874d0ea6) (w 0x1e9c3d787870ed6 0x28e404287bf0a8e 0x5a40b7816d0f86 0x28ac3eb84ef0f56)))) (q (q (q (w 0xcc04887cf0e42 0x28ac3e18a39010a 0x5a427787ab02de 0x11cc4fa85fe80e7) (w 0x1efc2a284db07f2 0x1f0c03984371482 0x1ebc39086f50f9e 0x1ce27787ab02de)) (q (w 0x289451380d91469 0x21620881690896 0x2b60b789f50f5d 0x5bc3d780850f9d) (w 0x28ac03984ef0f56 0x27d616c8266810b 0x8dc3d98a25813e 0x28d60a880c6944f))) (q (q (w 0x18642ff861f0ab5 0xd424a849d0fb6 0x17a41624a37806e 0xc432886330d86) (w 0x1334268810b072e 0x1f3c3b58057146e 0x314518831105ae 0x1c64367816d035a)) (q (w 0x28d4201874d0c72 0x1d4c31e867b00de 0x28ac3eb80850b92 0x13bc3d5816f00e6) (w 0xc6c19a836080e7 0x1bc039899c818b 0x17243a9863d0cf6 0x1f3c3388a2b0fae)))))) (q (q (q (q (q (w 0x1eac0b787af02d2 0x22c338407389de 0x5a43e780730f4e 0x1eac042816f0f5e) (w 0x13b43e5407389de 0x1eac0568072810b 0x13b2039c7cf09de 0x253403940ad8abe)) (q (w 0x18ce28c87d289df 0x19c60328061038a 0x1f6c30c84af1419 0x27c16b82e50f86) (w 0x1e9c0bf826904ca 0xa1414781bf0f66 0x194030816f0f56 0x19ee2ea85d302d2))) (q (q (w 0x1bc4a6c2cb04b9 0x54400b80cd141b 0x19dc0b484390f76 0xa343d3828b0f56) (w 0x1f5c33d87af0472 0x1cc31b86b509de 0x283451a4a2b8f9e 0x8e451587c3013e)) (q (w 0xa043d9867702d2 0x19ec3d7828d0f4e 0x1f3c03986370d6a 0x972506c4ef0fae) (w 0x141415b806f0b76 0x544199830b019a 0x10e450e87bb06c2 0x6a40c287c30f96)))) (q (q (q (w 0x99404f817f034e 0x28343db82d904ce 0xa343d587b30f4e 0x19ec3d7828b0502) (w 0x19dc0b487cf0baa 0x18dc37186cd0d6a 0x1ce27787d700e6 0x1eac0b78a2f0f5d)) (q (w 0x13bc3eb80730ce2 0x13aa039c7cf02d2 0x166c2da430b8abe 0x190438f84de8ce3) (w 0xb2c047467b8ec6 0x1f3c01985e90f6e 0x18fe31f86d08d9b 0x250a366c0c10d99))) (q (q (w 0x932368c9e70646 0x187c2fb4763922e 0x250e30f85f8922f 0x27ba506c39108e1) (w 0x1f3c2a287d31286 0x1cc26f4a2b8d9a 0x18dc39084de945f 0x1f3a518c5c70e96)) (q (w 0x67c2824a3593de 0x28e60cf8508946f 0x18742fd84030121 0x28c43eb4a418066) (w 0x3040398a351482 0x1f2a366ca2b0d9a 0x5242684a2b9346 0x290624e87da8293))))) (q (q (q (q (w 0x17fa522c28b0bb1 0x245c4f74a47856e 0x137c524c5450fa6 0x170c3a586370e42) (w 0x100e22184030fae 0xfec26f84731491 0x1d2c31b86f50e42 0x100c03787bf0b86)) (q (w 0x1f3c03986cd0f4e 0x23cc4884a498fae 0x265619189949497 0x1efc52484450f76) (w 0x1bc36687a70806 0x277a201c0730f9e 0x246451546cd8c46 0x190439585e10fb6))) (q (q (w 0x16d426f855d0e3e 0x1942e985d513be 0x28ae03987cf00ce 0x13ac24a855d0c29) (w 0x188437f872b082a 0x1c1420a4a498676 0x1cc43e3863b092e 0x157448b89f1090e)) (q (w 0x1c7c26f85450b66 0x1f2c19d8a490c82 0x19431085d90a16 0x27bc515807300ce) (w 0x121c3e349f18f9e 0x1f3c30e85e70bee 0xd44f8855b13de 0x1cc4ca87bf006e)))) (q (q (q (w 0xdf24cac7bb0f9e 0x269c3534a2b8666 0x18414289ce949b 0x157427549cf80ca) (w 0x156c48c85b50f96 0xc641be83330bee 0x1be41fd83fd08e6 0x1c94320863b0e56)) (q (w 0xd44ef84df0e3e 0x19c0328061006e 0x265421f87bf00e6 0x18ee51a861d146a) (w 0x18ec4efc5170fa5 0x125c264463b932a 0x1eec52487ca932b 0x19043e985170a16))) (q (q (w 0x27c43df4a4f8e3e 0x1f4c28b87bb1222 0x1f3c4f78073149e 0x1b3636687d293e3) (w 0x10fc527c32f06f9 0x13ac199833b0f76 0x24642da87cb0aba 0x19403080370c42)) (q (w 0x19043958a3500ce 0x27c436684df0e3e 0x15342d946cd80e6 0x19c032857314a3) (w 0xb2c4c082fc94a7 0x92252ac04b0092 0x27c03e8417149a 0x190437f8416949b)))))))) (q (q (q (q (q (q (q (w 0x29663798a57813e 0x105a52dc0330125 0x27c20b4a5d915a 0x24f649e824894bf) (w 0x298e03e8a6187f6 0x1eca532c5c90fad 0x253c1fd4a678502 0x29ae15c87b694d3)) (q (w 0x235a536c9a70e91 0x115424948d780de 0x1f0a22ac0370066 0x1f0a46bc09511ae) (w 0x392537c09514ba 0x1f5c4c080bd051a 0x18402488d714de 0x12405f40bd80c6))) (q (q (w 0xa1c04980e491af 0x18c030803311ae 0x18dc33b80c691af 0x1f41fd86f502a2) (w 0x2f43d788d70f4e 0x12fc53787d70c3a 0x11cc0268049012a 0x133205ec7bf092a)) (q (w 0x18dc38b867782a2 0x1c5e03e83fb0dea 0x1abc46bc16f0495 0x1eac1fd86fb0c7a) (w 0x1e9c06e828f00de 0x1efc03180610e2e 0x190438a84cc94df 0x27c0a884170dfe)))) (q (q (q (w 0x260414687b30f4e 0x12fc30e8a6f0f5e 0x1254239804d0092 0x1382537c0bd0f86) (w 0x29bc2ed4a7182de 0x29bc30e84be94df 0x1d32537c04d0092 0x171c2668985930a)) (q (w 0x1bc5344a7382a2 0x18453987a701ba 0x2f424a847300c6 0x2f63df8a6f0fae) (w 0x137c32585490061 0xc31384ef0c52 0x1f3c3c3876b00ae 0xc541ca814f09b2))) (q (q (w 0xfe426484cd00d2 0x1c6420b841507f6 0x18e437f86f50e42 0x1d2c3a686410c6e) (w 0x1efc3e185c30e92 0xdc1aa8a4e89df 0x189e0338061009a 0xc8c20a88cb07f1)) (q (w 0x277c31346298676 0x1efc3e186290f76 0x13bc3eb84d70f96 0x2f424a84730b7e) (w 0x1c7435d445588aa 0x29644f544ef8e0e 0x1ecc11e8a6a8c73 0x1bfc3578a5f0492))))) (q (q (q (q (w 0x1bcc37d86410c7a 0x289a31ec9eb00fa 0x1ecc3db8a5f09de 0x18f43d782370472) (w 0x1efc3e187a70892 0x141431487ca8c7b 0x1efc026815f06a2 0x192e3dd85bb0f86)) (q (w 0x192a37dc3331359 0x18f62ea863d088a 0x36c3d386390891 0x24c3d787b3017e) (w 0xcc31e823b047e 0x11cc03180610092 0x1f4a31cc7bf0f86 0xdf4149863d8a36))) (q (q (w 0x10541fc83330632 0x190431b86ff0dea 0x19c03087490e96 0x24c05f80db0b8e) (w 0x184019823b047e 0x1f0c24a847300c6 0x1efc3eb84470092 0x115431c80bd0896)) (q (w 0x14ea05ec0bd092a 0x15342cd445589aa 0x91c49c89108b37 0x1d3c397463982de) (w 0x1ada325c7670c83 0x61427646b78e9e 0x277e03e824a8e5f 0xd3428884390701)))) (q (q (q (w 0x170a513c06700c2 0x9042df4985930a 0x247648e804694b3 0x904535c4d90b7d) (w 0x29d62a284dc94df 0x1edc2f08a6f0f9d 0x29e63ed8a778bca 0x18de31b86f511b9)) (q (w 0x17943db823d14d5 0x29ae3ed85e10f9e 0xcc24983f114f1 0x16d253cc0bd006e) (w 0x19c03286230a16 0x16d42f785b094f7 0x14ea53ec06700ca 0x10f44da4a7f89b2))) (q (q (w 0x29e425784929503 0x2f601b8033017a 0x29e652985e70f9d 0x2a0e25787c70c3e) (w 0x99426f89a90d65 0x137a4d4c18502de 0xc642054a8582de 0xa4c0458296950f)) (q (w 0x2a2e0398a309513 0x13b416b855d0c2d 0x1cae359872b04ca 0x17e2543c06f150d) (w 0x242a546c2b70a8a 0xb643db490b89b2 0x2a0c3e94a8f84ce 0x2a460b782469507)))))) (q (q (q (q (q (w 0x13402484870979 0x392541ca83017a 0x8e41574a938116 0x12424384ba952b) (w 0x2f654180bd009a 0x105a541c51b0f55 0x110c5494a97812a 0x2a4e0318061051a)) (q (w 0x12c26b84d90b29 0x2541334a99809a 0x117454c85be9537 0x2a761bd87ba9533) (w 0x16ca38dc71d0e35 0x178c3ed4a9f8aba 0x2a8e0a884d29543 0x1c143a2873109d5))) (q (q (w 0x2a9e19d8aa5882a 0x11a49ac9350b85 0x23bc132465b8cb6 0xadc2fc4aa984ce) (w 0x170c31b874a9557 0xb942778266955b 0xfe2557c09f14be 0xfb4214494f929e)) (q (w 0x61400b81b09563 0x2ad606e87a69567 0x15343e5855f0f9d 0x1942ae85b314f6) (w 0x166c2db4ab780ce 0x194025804d14fa 0x15343e7459b80ce 0x1942ae855f0b66)))) (q (q (q (w 0x187c5504ab980ce 0x29e43ed4aa18f8e 0x29e63e38aa10bc6 0x134550c3550701) (w 0x1c1255dc06700c2 0x15e430a4abd91d2 0x29e43e94abf8c3e 0x2b0611f85be94f3)) (q (w 0x3da561c5830c29 0x1eca562c0490066 0x13643e74ac785ca 0x99c3d94ac98bc2) (w 0xe444e04acb812a 0xccc2188acb05e6 0x1d9439886b309d6 0x170c3a887490e8a))) (q (q (w 0x18543e582d70aba 0x187c5298abf0c32 0x2f4024804d006e 0x1ace3e98a7907e2) (w 0xfc4565c4d91581 0x1f0c3598a3514f2 0x13d427e8a7c959b 0x13f60b1853c89eb)) (q (w 0x11c41c8854d0ae2 0x13d42df8241158a 0xfc405e804d006e 0x13f42df44f594f2) (w 0xd4c0c28a8289fb 0x1f2c199804d09e2 0x170c3a887450e62 0xccc49a4a7d94fa))))) (q (q (q (q (w 0x13d453e855d0f96 0x1b4c35e4a7d8fa6 0x2545638a3c8d7b 0xfc405e8a7d0862) (w 0x1acc3ed8a790f66 0x1b92359c7c3159a 0x2adc3e946e58e9e 0x1ae43a2873109e6)) (q (w 0xa3c3d5818504ce 0x25402487cb016e 0x1f4a279c7b30666 0x176c27984f589ea) (w 0x1f5c215842905ca 0x29e43e183f10d66 0x1f4a279c7b3017a 0x1f5c2798a3d8c46))) (q (q (w 0x19e2279c7db0d66 0x136451a46798e9e 0xfc453584f2946b 0x11c2279c7c314f2) (w 0x145c54c85950a6e 0x175c27b85bb06a6 0xfc402686150852 0x187453c87c3017a)) (q (w 0x12c35987d709e6 0x176c13782fd14b2 0x10ac279861d0c32 0xfc405e804b0092) (w 0x1acc3eb8a790f86 0x13ce2f287da84df 0x10e402684f506a5 0x1f0c35987d704de)))) (q (q (q (w 0x29ae1208ac489eb 0x1ebc14082cb04b1 0x1d1437c83ff00fa 0x287403984e10e4a) (w 0xe4405b80911382 0x124019804d006e 0x16ec21e87a70f7e 0x11cc26c83f10862)) (q (w 0x29e427a826f090e 0x1f0c05e86b30fae 0x12411f80b69383 0x16fc05e84f50862) (w 0x9bc21e83f11382 0x29e43e186b30fae 0x13d630e89ee84df 0x1ace13789f1143d))) (q (q (w 0x175a391c74f0e45 0x8f42df44f589ea 0x1acc27a87ce9383 0x27c628587d28d67) (w 0x187456146b38d66 0x1bde3a786f6943f 0x27c3b286ff0831 0x27ac19987a70de6)) (q (w 0x1841c1837d088a 0x15c43e949eb80ce 0x1ebc4f583510a02 0xcbc11f87b30476) (w 0x1354208804d006e 0x9bc23985bf0f7e 0x121c4f886b309aa 0x17d415949eb94f2))))))) (q (q (q (q (q (q (w 0x1eda53ec1db0a82 0x116c22e8a7d09e6 0x29e426a89eb0b7a 0x1acc05e8a1f0d66) (w 0x1ace11e827a89e7 0x184199833b1539 0x145c55d49eb80ce 0xc8c4668a48943f)) (q (w 0x11cc27a85170f76 0x1efc13784f30f96 0x13d63e78a79090e 0x127428b86290f75) (w 0x1f2c23987db0b36 0x1efc311826f09e6 0x13d2279ca79090e 0x188c2798a530d9a))) (q (q (w 0x54418744f384de 0x166e19789ea89eb 0xdea279c4f30fa5 0xc6419187bb06aa) (w 0x19c030804d129e 0x23363df84e70822 0x1bb24d8c9b107f1 0x15c3b583e3117e)) (q (w 0x132403483570f0e 0xd041a1849d082e 0x170c3a6874f0e32 0xb5c30d4a498fae) (w 0x1ecc510861894fb 0x16cc2ae84ed030a 0x1cc3d584df0a8a 0x187c529851b0f9e)))) (q (q (q (w 0xfec52487db0fa6 0xdf439086f50e62 0xc6419287610e8a 0x170c4a7874b0ea2) (w 0x1efc033806500c2 0x2f43eb88cd088e 0x121c279841108e6 0x22b4137833314f2)) (q (w 0x19ca456c4f30fae 0x11c054865d0e7e 0x83c4778069093e 0x247c2788419082a) (w 0x1cc437f83fb09d6 0x1d843a287650dea 0x1d2c3a88749063e 0x30445685c3129e))) (q (q (w 0x1dac23988cd0896 0x13cc3eb878700ae 0x29e424387bf0822 0x116c27e48ad84de) (w 0x2afc3e944fd8a76 0xb0412340bd817a 0x2040b5c16b119b 0x1d6c32686670062)) (q (w 0xd1c28a86dd0f56 0x1a41dd810306fa 0x105c26484cd0666 0x18402b876b082a) (w 0x3043e5878700ce 0x2f43ed464d8f76 0x1bfc1fd864d093a 0x1d9437a86a90e32))))) (q (q (q (q (w 0xc8c18f87610e9e 0x1d343a48319064a 0x11cc2e1894f0e96 0x121c3df84f30fae) (w 0x2f63e5826f14f2 0x1eec1c1850d0fa5 0x2f418c83230896 0x19c0308473129e)) (q (w 0x9bc24387bf0822 0x13cc3eb8a790f96 0x198440a40bd915a 0x199e33088168c9b) (w 0xb4c20484351041 0x199c4bb83ed0236 0x193648b85fb0c9a 0x199e19d84971549))) (q (q (w 0x1372354c11b12ed 0x213a37ac4eb134a 0x1bd237fc879087e 0x24e412346f58676) (w 0x175c21f832a8e9b 0x179c42948ad9102 0x10fc2f388869273 0x195a37fc6ff1272)) (q (w 0x179c43c46578eae 0x1bfc2eb89a5910e 0x187c18c88ad0dea 0x245c2ab859d0a8a) (w 0x1bfe2ae85790ae6 0x20fa333c6671271 0xb3c33388750bd2 0x199e4d2843f12ee)))) (q (q (q (w 0xb3c456c5e91081 0x103c333887d12ee 0x15cc48b86a90dfe 0x11ba333c55d0af2) (w 0xfbc1c889770226 0x15fc33389170aae 0xe4423646678ae6 0x17a441d46ff91aa)) (q (w 0x245c4bb82cf134b 0x15cc3338a2190be 0x29261a984308ccf 0x10c2510c5731441) (w 0x12e41a98619027a 0x1541f684090866 0x1d345424a7990de 0x17a4435474d82de))) (q (q (w 0xb3c41e85731507 0x16742eb843512ee 0x288448b86a914f2 0x15fc2c0861f0cce) (w 0x1bf41fd46678af2 0x1ac442786d308ea 0x1f408982490dfe 0x15fc2b987e512ee)) (q (w 0x245c2ab82b70b02 0x1f840bf872a8d63 0x1f740118285037e 0x924123807d02d2) (w 0x1c943b287450d5a 0xc8c31c84dd0e3e 0x16842a282b70d62 0x187c48b859d0bb2)))))) (q (q (q (q (q (w 0x288625c86188dff 0x23ec5104a7985f6 0x1d343d54a2180aa 0x19431085b50a32) (w 0x25441244a9980ce 0x1e9c271807d0e52 0x10f450e80730f7e 0x2a642ce85d7086a)) (q (w 0x151452982cb0f5e 0x9bc2fd82b7122e 0x1eca54cc6210822 0xa2c14087ab1566) (w 0x1a5c35682470f5e 0x1c8439287610e8a 0x1cc3d387bb09c6 0x175c21e8439143a))) (q (q (w 0x15e42ce87cb0bb2 0x16fa271c5450c42 0x107411b827702c2 0x295417e85d50846) (w 0x9bc2fd804b0092 0x185c2da82d50822 0xadc54c84e30c2a 0x9bc52989170bf6)) (q (w 0xcc01a806500ce 0x17da137c6210822 0x169c211c3e70756 0xfb421a840889c7) (w 0x200c2f388068b4f 0x1c8631c88508d2f 0x153450ec74d0d2d 0xbf410a85b30a8a)))) (q (q (q (w 0xbe402a4a55856e 0x14642718a551533 0x12dc25c84af0a2e 0x188413786170c2a) (w 0x90c54c829094ab 0x16d42ab83e69533 0xbf410a8a9d8b5e 0x10f421c8a99050a)) (q (w 0x12e452a85d90bae 0x188430a8617096e 0x167c2114a5584de 0x167e0fc82d48847) (w 0x11d403e893d07f1 0xc8c37f88730fda 0x199c3588579056e 0x44c07b46678b82))) (q (q (w 0x186423581390d63 0x10f433384af07e2 0x295448b859d0bae 0x26c2333c62104de) (w 0x2a660b786ff8646 0x199c08f824305a9 0x4f448784929567 0xf402a84b90c32)) (q (w 0x29542bf85811566 0x199c08f862104de 0x15409c8a0c9567 0x12bc1f8848b0c32) (w 0x9bc31086671566 0x29542c0857f0ae6 0x25ce21c89728ccf 0x283641d88dd1071))))) (q (q (q (q (w 0x1c943a286f90572 0x1a5c50e816f09be 0x167430a84af13a2 0x11cc13785d70a32) (w 0x250c2a685450bf6 0x1be631089730cce 0x27641918939109d 0x24e62f5885a8e4b)) (q (w 0x1c9639289d99076 0x1c9250ec4b711ed 0x25cc33385fb08e6 0xbd430b47258c42) (w 0x28865108ab38b02 0x2874310826f0e4a 0x250c51086668e4b 0x25cc13787250a8a))) (q (q (w 0x1be2333ca1d0c42 0x9bc33384351442 0x2952333ca1d0c42 0x15cc4a1861711f6) (w 0x287413786210a9a 0x10844c385068df3 0x260c28586170972 0x9bc3108579157e)) (q (w 0x1be43334725943a 0x15409e8a488ccf 0xfc430c86150b02 0x25cc1378667095e) (w 0x199e3928a1d0c42 0x11ac238848b0721 0x154510c1390df3 0x186430a89ab0b02)))) (q (q (q (w 0x9bc31084af07e2 0x25cc5244a55943a 0x12e409e8a1d0e4a 0x19841484a498c42) (w 0x245c2fd859d0bb2 0x2ade31084730cc3 0x20e2330c6210cc1 0x26c419188530bd2)) (q (w 0x47412e8ac582d2 0x2b1e2fa85570926 0x250c2db82d10465 0x18842ec8291158e) (w 0x7745628166958f 0x250c08f8493007a 0x16e42118ac70b3a 0x198455b81a30b7a))) (q (q (w 0x15425c86151356 0x25cc3928a55143a 0x23b2211c26f0c42 0x217441487ff030a) (w 0xbec47d82d70846 0x10f430a855d121e 0x25cc5248353085e 0x12e4392813d0c42)) (q (w 0x108e50e826f00aa 0x2074330c5e91021 0x108c28c85d90516 0x18844d588fb0cce) (w 0x287413780550972 0x23b6191884e8847 0x1322524c5e709ba 0x2dc216435986b2))))))))) (q (q (q (q (q (q (q (q (w 0x9742ea828d0b7a 0xd64272816904be 0x11cc08e88151096 0xccc4b985fb13a2) (w 0x19342a28977023e 0x1c5439884f11492 0x1ae43b287450e3e 0x170420882650e56)) (q (w 0x13c16b8a550cce 0x16cc2a2849505f2 0x28744b98a9d09c6 0x1604310826f0c2a) (w 0x97e0c28423042a 0x21d21acc54d0d2d 0xd6412f864d8bd6 0x2a7427185b30a9a))) (q (q (w 0x29542118581042a 0x18841378973143a 0x210c12f87fa86b3 0x138c2d9854d06b2) (w 0x108c2c08215153a 0x9bc4b98a1d11f6 0x179c416425f8c42 0x16cc2a6825f1062)) (q (w 0x85417c8a9d09c6 0x287452a84230b02 0x97e310826f12e6 0x274423989db10b9) (w 0x21444bb82d30bf6 0x199c392825f1036 0x2a7427185b30a8a 0x18841378a1d12e6)))) (q (q (q (w 0x146421182150b02 0x108c2c08215153a 0x2874310897304de 0x287413786211296) (w 0x9be28c8a4484bf 0xf9a1acc2d904c9 0x46c0484423875a 0x175a271c25b04ae)) (q (w 0xf416a46678c42 0xeec20a46978076 0xfa38ac49b09a2 0x241a392c491091e) (w 0x135c51b472b85e2 0x44c47f803e8e63 0x274c3a2c46903fe 0x1d961f784870bf6))) (q (q (w 0x23ee01d80390ab5 0x9ca4a5c19f04f5 0x1d5c36d4a1d8332 0xab408988c48db7) (w 0x127420b4a37856a 0x29262f1885a948b 0x186a52ac3f10b7d 0x179c42f4a9d895e)) (q (w 0xab2562c85b156f 0x76c1564ac78472 0xf8c4538046959b 0x2b3e0f882ac914f) (w 0x1f9a568c4450bb9 0x11cc2664ad3813e 0x57c0ae82ac95ab 0x2b66088809295af))))) (q (q (q (q (w 0x177e28e84450bbd 0x99256dc1d90559 0xa56ec209040e 0x254134462b8c56) (w 0x1c4c3294adf82fe 0x83c13246538062 0x13a41324ae18422 0x195e32b804695c7)) (q (w 0x17e2572c1d30559 0x154401f4ae79142 0x178442f4ae98a9e 0x1aae3a786aa95d7) (w 0x10a23a7c01f01c9 0x161429d4aed87e2 0x16da577c38d09aa 0x16d2578c5af079a))) (q (q (w 0x14ea579c3d90796 0xe342a04af5871a 0x2be611e8a1c95ef 0x54a57dc3a30721) (w 0x19411a415380c6 0x5560318154846b 0xfa2119c0650465 0x19c1f343e980ce)) (q (w 0xfae03383ea87cf 0x294a4e7c513139d 0x19c2114a538c3e 0x20600380808847) (w 0xf8a00ec0050039 0x1400c43e380be 0x6e002801a8033 0xc9a484c4d71211)))) (q (q (q (w 0x4c1a343278016 0xd160098344868f 0x6220c6c0110319 0x440c541898022) (w 0x2a600780a88317 0x20a0b9c00902e5 0x1741164083800e 0x2ae00780aa845b)) (q (w 0x25924e6c4d71399 0x8fc4a549658472 0x177e14785de9297 0x227250fc43f143d) (w 0x3c477489d8022 0xe317800291df 0xc2317c6510061 0x1954018464f8c9e))) (q (q (w 0x194632e80468063 0x1b2023c65f008d 0x1a1c086406d8cc6 0x195636b8316821b) (w 0x17b218bc6d5062d 0x1d642f6465d8ebe 0x17b63ae85ec8cbf 0x432331c71d0e0d)) (q (w 0x1c7432a410d8e3a 0x19f6369867c8cab 0x1afa036c6d300d9 0x1d8438546878ec2) (w 0xc5e3b083168d7f 0x1a32336c7570cd9 0x1d5c34f468d8eae 0x1b4e3ad87368d3f)))))) (q (q (q (q (q (w 0x191a32fc75b0cbd 0x1d1c33446478e8e 0x1a263a386888cd3 0x1a8a001c7470005) (w 0x1cfc31746a38e7e 0x194639f86508c5f 0x11a324c7130c91 0x1b2401840478e26)) (q (w 0x76006801c8063 0x6a00cc00d0031 0x16400e401b801a 0x6602c8018803b) (w 0x28a200dc0590035 0x5b426f46c989e6 0x14ec0fa85428dab 0x1c1e19584068daf))) (q (q (w 0x1c2e205811d080d 0x1c4e0b1838f0a85 0x1c763f5809f1059 0x2bec39bc0f708dd) (w 0xfbc2048407011a 0x9603080248e7f 0x8ec2df815b04ad 0x1d5e09f80b88e8f)) (q (w 0x1d662d185a50a75 0x13643adc23b0b7d 0x166402784be8ebb 0x290c41b475f87b2) (w 0x3da3b0c80d1106 0xf2c1f54a298276 0x2bfe574853a95fb 0x2c060ed8ae90a79)))) (q (q (q (w 0x59a581c19d0a11 0x6d2582c21d0442 0x27c20d4b07802e 0x28de0ed8a369613) (w 0x21ea0e6c1cd0a7d 0x219a585c871092e 0x2c2e5858499093a 0x2c362f285e3107d)) (q (w 0xfea587c2b91521 0x125c40b4b1188ea 0xc941fc4b139032 0x15142fb4b1588fe) (w 0x2c662f5887a962f 0x152436a4b1b8bca 0x2c7e14385d8963b 0x13423e3c7c700a9))) (q (q (w 0x175a590c05f00b6 0xa1c2ed4b238a22 0xde2593c443164b 0xf5c1a84b298882) (w 0x2cb608f84929657 0x1bee2e386fb0e91 0x9d236dc6db0db1 0xf842644b2f8166)) (q (w 0x2cce21b84069663 0x16ca36cc6570db1 0x60c44d4b3587ba 0x2ce6059842a966f) (w 0x92a59dc3ed086e 0x25e44bd84e1150e 0x196259ec16f150f 0x175a59fc7c90f36))))) (q (q (q (q (w 0xc439d4b41886a 0x11fc5984b438a96 0x1f449f89e89663 0x2d164ab8b0e927f) (w 0x2d1e240847f0c59 0xcaa5a4c5710a01 0x103421f8b4b8762 0x2d361f784870812)) (q (w 0x23fc5a7ca2908dd 0x1d945a6811b007e 0x17ec2fb81ff07de 0xf4457d4765890e) (w 0x17dc3a2846a969b 0x5bc4a947458bf6 0x15b63a0856c96a3 0x17ec44782b716a1))) (q (q (w 0x203443284870eca 0x2c6c14d85e50fb6 0x2d4e03f82488e83 0x52c1874b55857e) (w 0x14f25acc2b916af 0x9225adc4d903a2 0x25fe03e84f512fe 0xfe2591c4451645)) (q (w 0x1dc534431d863a 0x2d1c18e800316bb 0x195c32d889913e6 0x2d1c19283fe96bf) (w 0x2d8632b889913e6 0x171c3a5893b16bd 0x82c10781ae96bf 0x16402e81b496c7)))) (q (q (q (w 0x10ec1a6842c96cb 0x2c925b4c0b316cf 0xb6441b4b6b887a 0x2dbe15c897e96db) (w 0x171c3a5897b161d 0x1fc03b88bc96e3 0xc9418f81df07f6 0x17dc27084731192)) (q (w 0x1abc2a288e1128a 0x5bc587874d0d5a 0xae43ec87a30f0a 0x2c6c2f2880d0fb6) (w 0x26644e247418e82 0x1f400b832311ba 0x25d44a286ad0dce 0x2d1c4f449998d5e))) (q (q (w 0x27cc18e862a938b 0x2dce2868988863b 0x18aa5bac32306c1 0xc9418f89f300ea) (w 0x22645a38a6907f2 0xadc2fd40758cae 0x2de62f2882296ef 0xc7444c47418e82)) (q (w 0xf0c20a431d8cae 0xfc421e8b3896f7 0x2dfe1ef84d096fb 0x22625c0c069082d) (w 0x1525c1c12d0936 0x61445c4b858f5e 0xafe15f8a04970f 0x9ca502c111011d))))))) (q (q (q (q (q (q (w 0x5bc0d84b898336 0x2e3600680111717 0x13325c7c1a10a11 0x11ba5c8c4d1072e) (w 0x5c1b04b938276 0x2e5e15b8630972b 0x12045ccc07f07f5 0x2e4e5c984689737)) (q (w 0x11a25cec3690655 0xfbc5854b9f8bde 0x121c2044ba187da 0x10dc2044ba387de) (w 0x2e9e03480aa974b 0x2ea61f68433080d 0x2eae0a781090999 0x11c25d6c3350829))) (q (q (w 0x2dc44474baf81ce 0x193a5d8c5e5101a 0x188c4464bb38c8e 0x1d062f287411762) (w 0xcaa5d8c2df09e9 0x2ede2038bb58746 0x2de25dcc1510621 0x8fc5c447418e82)) (q (w 0x11ee23d83f89713 0x10625ddc0310de1 0x2d925dec013001e 0x7fc16a4bbf82de) (w 0x2f0e03b80029783 0x2f162e388f10491 0xf541a94bc780fa 0x15c42814bc9885a)))) (q (q (q (w 0x2f3603882489797 0x2f3e133820d04d1 0x2f461e0812d1131 0x186a5e9c137016d) (w 0x2f425eac4b70b1a 0x2d225ebc0130c5a 0xbcc1564b4989aa 0x2f3c171865697b3)) (q (w 0x7cc15a4bdb84ce 0x234c35a4bdd855e 0x45415948d384ce 0x1f449e83fc97bf) (w 0x2f8623a89e8927b 0xb3416783b1007d 0x1d9424385fb0bee 0xfc1d885f697c7))) (q (q (w 0x2f9616682cf0e4a 0xfa5f3c5e71111 0x226a5f4c2d105a6 0x9aa5f5c3410686) (w 0x1af40d980cb060e 0x1c14384869b0cfa 0x27c19d8017142a 0x2af42784a15830a)) (q (w 0x2fb60458258957b 0x54a5f7c17109bd 0x4e417e4135826a 0x2fce1e8846e97e3) (w 0x2fd6192831f1179 0x14441a84bf780fe 0x2fee2c1861697f3 0x14ea5fec99b0999))))) (q (q (q (q (w 0xa3c2ed4bff8a9a 0x26641254c01887a 0xf7454f499982de 0xd942768545044e) (w 0x1b9c47484dd0366 0x1ad435c89790d36 0xc3a1eec18504ca 0x2a7e0a8896992d2)) (q (w 0x91a601c16f1461 0x15c45b94aab9556 0x301e1fb824a980b 0x14f2604c2e504c9) (w 0x5c44664c0b83b2 0x18b40958898919b 0x303e21d842a981b 0x42c608c10707f5))) (q (q (w 0x41408183fa9827 0xfe2082cc13061e 0xfea609c395072e 0x25862e6896108e6) (w 0x17125acc2dd16b1 0x22d4134496392c6 0x105a60ac5c90e92 0xd0c2754c17814e)) (q (w 0x1b7e36f83469833 0x1b0a60dc8ef082d 0xfbc20646c38c5e 0x106260fc487183b) (w 0xd7a610c5c714da 0x195a1cbc321072e 0x1f44cc45658aca 0x4c609880be9333)))) (q (q (q (w 0x281a062c0190189 0x29b44f04a0785b2 0x2d4e1618b529847 0x62612c2230601) (w 0x76415a4bb39766 0x30a61608248984f 0x30ae161814f12d1 0xc32036c07700d9)) (q (w 0xb0412381e383c6 0x30be17a82ac985b 0x182c13284e90829 0x30ce18f83169863) (w 0x30d626983bd07c5 0xc3261bc4ef0831 0x9ea103c20d040e 0x1f40634c3982fe))) (q (q (w 0xbcc30d4c3b82a2 0x186c2d18618987b 0x1624259861a987f 0xe342ba853a9883) (w 0x311624b84169887 0x1372623c61f0c31 0xd82624c473162e 0x312e45f8019066e)) (q (w 0x1382626c17f0381 0xb5c30c4c4f8636 0xcec1918b9498a3 0x8ac0b681ae972b) (w 0x315624b841498a7 0x5bc4a44c578676 0x316630f86169293 0x302a4aec61f12b9)))))) (q (q (q (q (q (w 0x31a605c4d50b0e 0x5b445e4c5b813e 0x13b262fc4df18bb 0x18b25b1c18316c6) (w 0x2cdc44c81af03ce 0x10641e0841698c3 0x317c5b18c6098c7 0xe1c32a4b6398ba)) (q (w 0x22ea1c3c91f0682 0x132232ac325063e 0x127455748bb893a 0x13542c1850898bf) (w 0x319608a80f898c3 0xe3a633c1f90469 0x110406e4c698746 0x31b64bc84dc98d7))) (q (q (w 0x23a637c31913c9 0x4541584c718882 0x2ddc12442b1823e 0x2714322801c96ef) (w 0x1f40a88c29019a 0x31ce02b876b138b 0x31d62ff82b70625 0xfbc20a84970f8d)) (q (w 0x31de0258049009a 0x23a63cc3150829 0x4f405c4c7b8236 0x31f62de827304ee) (w 0x31fe0a784810999 0x1fc63f899b07f5 0xfbc5f989d29337 0x320604680f897e7)))) (q (q (q (w 0x26be132855d135d 0x17ea641c7b300a9 0x25da642c8a105a6 0x321e2fd85f7059e) (w 0xfa644c23917d9 0x101a645c3b3023e 0x82646c3ed086a 0xfa647c28b051a)) (q (w 0x95c164c2c70592 0x76c2a04c918472 0x13b45708bea9927 0x994094875111d2) (w 0x1d2445a8269014a 0x2b1e1658ac6992b 0x146464bc2850bb1 0x5bc4eb8b0e9933))) (q (q (w 0xcec31e87ba93af 0x22c2044c9b9152 0xfbc2f187c6993b 0x10240258049009a) (w 0x11d423487c6993f 0xdc2cd84149943 0x22441658a048b37 0xd401b85ff13a6)) (q (w 0x13742a285e30f8e 0x25e40258049009a 0x224606085c30e96 0x224418c89eb0829) (w 0x13425f859b193e 0x269c30084110092 0x372448c5c30e92 0x2a5e0318061152e))))) (q (q (q (q (w 0xa0c64d88ef0f65 0x2aec270816f0f56 0xd0c4f587bb0632 0x38c4d683410676) (w 0x22c5c28a5d012a 0x22443d3859b152e 0x18402b804b0ed6 0x13402484e700c6)) (q (w 0x269c3a589790822 0x2f424e85c30e92 0x18437d83809123 0x28e237dc49d00ce) (w 0x252a4f5c4d50aba 0xda44f5860b05ae 0x22941bd85e10f9e 0x19c030809f0f66))) (q (q (w 0x27ae04a87cb093a 0x1efc0458a711709 0x12c024804d07fa 0x22941bd4a9780de) (w 0x1e9c06e8a970632 0x19c031806113d6 0x1f2c28a87ab093a 0x1d2c49d8979012a)) (q (w 0x170c3a489a7126e 0x269c20b88910df6 0x1bee24e85c30e92 0x38a448c49d14b9) (w 0x1f455a48a5817e 0x18c03083fd00de 0x1f1c1f7870693d7 0x12402680370bc6)))) (q (q (q (w 0x5a44a647078096 0x8dc2f289110f6e 0x3743d3809f0f66 0xff44f5806f0f5e) (w 0x25403180610646 0x27ac38387be93d7 0x170c3a589791276 0x224437d87bb017a)) (q (w 0x18413f80e28df7 0x2b7c06e470780c6 0x9240b4806f037e 0x194031806112a6) (w 0x1d2445a874b12f6 0x259c28148918b8a 0x27ae4bc870092cf 0x2a5e12f86cd0f85))) (q (q (w 0x125455ac9a713c1 0x1f0c26e86150e3e 0x17dc12f85450b3a 0xcac20387bf0646) (w 0x260c28b87cb0f76 0x13cc2dc80370fa6 0x15344fb4abb8bae 0x2aec3ed84f30bee)) (q (w 0x16e44f14abb8fa6 0x278c26c839093c7 0x1f6a4f1c04d006e 0x2aee55d8ac90c3a) (w 0x103256fc4d90805 0x326e2dc843f0656 0x93264fc55b1445 0x142c5094ca3856e)))))))) (q (q (q (q (q (q (q (w 0x19c2509c7d309aa 0x12c026862304be 0x284c3e9806700ca 0x14bc31185b68ce3) (w 0x14be3e9806700ca 0x14bc652c54d0b61 0x1f4c03380650ce2 0x19c0328ca48a5f)) (q (w 0x15cc5208aa48ce3 0x1b3419d86710aba 0x1f4c55d852f0f86 0x17da297ca130f96) (w 0x2aec2e784f30b3a 0x19452887d30a5e 0x14bc55d85cf00ce 0x97c4f7452f8fa6))) (q (q (w 0x1b343e187cf0fa6 0x14be3e98abb0a5e 0x1eec21c85170c4d 0x284c3e98abb0a5e) (w 0x14bc56f8c9a8a5f 0x14be55d84f3006e 0xf8a313c6ef07c5 0x284e08189ef9776)) (q (w 0x101a528cc230b85 0x2f42dc840d15be 0x2b7e5d483549577 0x28d651a8a530fa5) (w 0x1f5c51a8073125d 0x28d655d83190a5e 0x245c5ddc54513c9 0x2f437d87db0fa6)))) (q (q (q (w 0x2aec18c852f0fae 0xb2c39f4c23946a 0x17fc48b87af097a 0x1374270854502de) (w 0xc6405e8049009a 0x1eac4798a351576 0xda421487d30a36 0x2aec195852f0fae)) (q (w 0x1f0c2dc8a35006e 0x187c2da473f9846 0xc2c27587db0aba 0xccc455806700ca) (w 0x1841c0834d0f96 0x2aec1958a3500ce 0x1f4c29787d7006e 0x1f3c61187c30e7e))) (q (q (w 0x9ec0db82748617 0xc2e26c830a8e7f 0x137c455c4d900e5 0x28d62e1874b12f2) (w 0xe1a55dc52f0fae 0x27cc00186e908ea 0xe7c03f80770c9e 0x7ac29483f907fa)) (q (w 0x15c3b5807309b6 0x1d2c49d87530f0e 0x1d244d3875111d2 0x1f5c18587bf0b86) (w 0x79c18646e98a5e 0x1f5c37489529847 0x15142ff82b70a5e 0x9ec3d946e9817a))))) (q (q (q (q (w 0x326e2dd82d705b2 0x1f1c13d861108d5 0x17942f587b30fb6 0x13418f80f71552) (w 0x12c02480330ed6 0x16ec2dc878700ae 0x1d244d3891f116a 0x326c2fb875111d2)) (q (w 0x1f0c2e182cb0f6e 0x14bc3eb830b0f7e 0x2aec05e85450bfe 0x14a439d854a994b) (w 0x24bc1cf80730062 0xc340f38ca507f2 0xb2c3db8c9b020a 0x17fc15b86e90f5e))) (q (q (w 0x1dac0b08abb0a8a 0x1d2c49d80bd00ae 0x1f0c2e187550c7e 0x14bc3eb830b0f7e) (w 0x1cee30f8a408dd3 0x17dc2a2854d145d 0x1d2c4bc80bd0e76 0x1f4c29787d70b86)) (q (w 0xdec3748095082e 0xdc197806700c2 0x1f0c2e18749134e 0xd5429787d70616) (w 0x3032374c04d09ce 0x10641cb8109041e 0xfe41fe84eb09e2 0xc8c19d89e103d6)))) (q (q (q (w 0x1ba43dd891113ce 0x1b9c47489a7123e 0x1d443a489791276 0x1dac3e185c30e96) (w 0xc2c3df878700ae 0x1f4a1cbc52f0fae 0x278c3ed86e9922e 0x1f5c51880bd0a8a)) (q (w 0x22ac214473b8a5e 0xe5c2dc84eb0666 0x27e430a48ab892a 0x125405e89e30fb6) (w 0x23a439d88ab0aba 0x14bc3eb85c30ea2 0xe446508a728e77 0x124026803709b2))) (q (q (w 0xc2c3df85b90096 0x2f439d852f0fae 0x18f43d548ab8f4e 0x2ce431ec7b3030a) (w 0x13427383530706 0x13c401b832f00c2 0x19c2e1875111d2 0x16e421483330616)) (q (w 0x22ac29787d7072e 0x1f1c5198b109157 0x1f6c3d584af02da 0x1f3c2ad855f0a36) (w 0xd4026803709b2 0x24ec1cb804b0092 0x137c26e831f064a 0x170c3a589790a8a)))))) (q (q (q (q (q (w 0x14bc3eb830b0f7e 0x94c2d285fa93c7 0xdc26c80930ab6 0xc2c05e80350066) (w 0x278c3d380e301ba 0xe5c213838300c6 0xdec19984eb1156 0xdc197806700c2)) (q (w 0xc2c2e1875111d2 0x2e124f1c52f0fae 0x37403782530492 0x12c024804d01c6) (w 0x28be15b806300c2 0x9ec3db82cb0529 0x54418782d71936 0x1e9c15b852f0b76))) (q (q (w 0x290413b863c9483 0x5fc4f185ff145e 0xdec199842709e2 0x16ec03380610706) (w 0xe5c01b832f017a 0x23a43a5897b1156 0x170c3aa863f0ea2 0x18f629787d70616)) (q (w 0x1f6c23a84af0f8d 0xb2c3db8bb114e6 0x1343d38bc70f5e 0x1cec1cb804b0092) (w 0x1efc2e187550c7e 0xadc29787d70616 0x278e1658a8e8e77 0x147c17289170fb5)))) (q (q (q (w 0x5bc3d582671122 0x2cc3d989e3170a 0x2542ff82b70e76 0x24444f3842d0a8a) (w 0x22d431e87bb06a6 0x170c3a5874912f2 0x16e40258049009a 0x139c18587bf017a)) (q (w 0x22ac1cb852f0fae 0xc2e29787d7146a 0x1f6c18585450dd1 0x1f2a185c0bd1592) (w 0x1f1a185c30b09ae 0x1edc11e85e314aa 0x14be1e28b7a872f 0x18f604e84a9082d))) (q (q (w 0xc04374c15d0569 0x22462a685f68e77 0x13cc2f087cf0c46 0x23043e548ab8fa6) (w 0xab45c28571056e 0x29ac0ed8ac70a7a 0x15343e183f108d6 0x1f3c3db87c7017a)) (q (w 0x17942f18495093a 0xc2c026860b0bc2 0x12c30080490602 0x25b4460c7b305ca) (w 0x22ae3e988ab0fae 0x143c281817f1811 0x76c3db496d8616 0xc2c2a6853d0bca))))) (q (q (q (q (w 0x25b43e5855f0f9e 0x15742e28749116a 0x25b63d987d31156 0x1f5c28c86230b69) (w 0x1f4c455855d12da 0x1f5a455c06700ca 0x1f4c55c86231172 0x22ac3d582e5030a)) (q (w 0x15342ff496d8f66 0x17843db87cf0596 0x2e5c4a949e38bca 0x278c5c2816f1806) (w 0x2f40258049009a 0x1f5c3e988ab0f56 0x28be0ed853c93c7 0x278c51aca7b0fa5))) (q (q (w 0x25b64b687cb0aba 0x278e3e986231571 0x1f4c53d857113ed 0x1cd435e8c0893ef) (w 0x1f4a39ac18509da 0x17143a489371182 0x1cd43e589f70fae 0x1ecc45587ab12da)) (q (w 0x1f0c11e8a549157 0x178c24e87b70f8e 0x134460c60b0bca 0x25b6185804b0092) (w 0x8f411b87410f6d 0x17144fb87d69483 0x22ac4b6876712de 0x1d2449b88c092db)))) (q (q (q (w 0x12c024804d0b86 0xe5a460c8ab0616 0x12c024804d0bca 0x11d426643978616) (w 0xfb43e387bf0932 0x12c024804d07e2 0x27de18589c092df 0x31ca535c3971155)) (q (w 0x18f404c847f16c6 0x11145c287a70e2e 0x25463f859b122a 0x1dac02683f5148a) (w 0x1e1c02b804b0092 0x2663dd849d1156 0x2643df8a1f0fa5 0x5fc3dd87c30f96))) (q (q (w 0x13ac27683430682 0x1c0c320871b1346 0x1bdc33c86990d56 0x182c3b387690e46) (w 0x1f5c53587c3093a 0x2664b687cb1182 0x178c2df83ef0f8d 0xc2c0258049009a)) (q (w 0x1da60be81668b37 0x15342cc89cf033e 0x2b1c23385411216 0x1f1c3e781db056a) (w 0xd402685e30bc2 0x1804185804b0092 0xe5c3e148c1847a 0xc2c46085be872f))))))) (q (q (q (q (q (w 0x1edc45582d7047a 0x212460c09905be 0x25413d817f1296 0x23a41cb849d14ba) (w 0x23043eb85c30ea2 0xb5c16f87b7047a 0x2a2a042c8ab0132 0x1942d886710a8a)) (q (w 0x111a04cc7d700ce 0x143c2868a410b36 0x2142ae86010132 0x1f5c37d84111156) (w 0xe5e322801a8133 0x2dfa04cc0990fa5 0x25bc53b459b8942 0x5bc49748c182a2))) (q (q (w 0xa0c5c287ab12db 0x13403780db04fe 0x18c030804b0092 0x24ec1fe83231156) (w 0x25be19185c30e96 0x1efa183c307035d 0x794116496f92de 0x26453587c2943f)) (q (w 0xe741618b428133 0x300c270824d1483 0x2e1461487ab02de 0x38c383806f0506) (w 0x1243b5804d01ba 0x18c03080570096 0x170c3a5897b12f2 0x10dc4b787ba94d7)))) (q (q (q (w 0x22ac05987d70876 0x1f5c45580b314d6 0x21404c87cb0abe 0xe7c1cc84d29157) (w 0x22ac46087a692df 0x1f5c2e187530e36 0x2306192894e9157 0x1eec22087bf08fe)) (q (w 0x5443d384150676 0x1c6c3a489a71722 0x1eaa535c5c30ea6 0xcec3dd851b18a6) (w 0x195c4f9841509d2 0x15c3b5814f0296 0x314c5a34a778f0e 0x146c37787bf0f56))) (q (q (w 0x13a43dd83e30882 0x1dac3d3841513c2 0x29dc26884cd00ae 0x1d244d386fb14d6) (w 0x1f3c33887510d36 0x15ac3e9855d0abe 0x1d4c38d80850ad2 0x1f5c04c87cb0b86)) (q (w 0x29ee45587c3093a 0xf8c376863d0cad 0x29ec060844d06ae 0x1bec5358a7709a2) (w 0x15c45587c3093a 0x19c42b585690f0e 0x15742af87cf0fa6 0x269c3a8869b010a))))) (q (q (q (w 0x170c3a9871b0e92 0x2663eb80990f96 0x18f604c89e30109 0x26431e8a350f95) (w 0x16fa042c0850aba 0x25641344099846e 0x19c6195840e8c7b 0x28c237dc4030819)) (q (w 0x246c3e148ab82d2 0x26ea48dc095013e 0x18742eb49598af2 0x2143ed843f0a22) (w 0x140c2c18c9e9377 0x2f401a80370a22 0xc2c04287db12b2 0x25664ac87d293c7))) (q (q (w 0xc2c04287db02fe 0xd3420c87c2946b 0x25643ed4a6b8666 0x9624acc30b010a) (w 0x31c187806f056e 0x1d4c3aa89750c7e 0x9cc16b85c702a2 0x5fc4a3827d012a)) (q (w 0xb5c1798a0a928f 0x2e41f889f69417 0x1edc15b82af01f2 0x1240198a09061e) (w 0x1f6c50581510182 0x9f7810a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1787965337157812228),(12,145138219417609),(13,145140366901257),(14,145140367032329),(18,13423149193),(24,15089778950057228369924),(35,14942214005766452543494),(54,15975263202939601338387),(57,128657424261157),(58,56494644202894348879828859339709399044),(64,10182836931263069331474),(65,10182981046451145187346),(66,1187967),(76,124258908299445),(84,10256632915856673923090),(85,10256777031044749778962),(86,1612358492768493606),(94,1810577),(98,99141657481123815221428248),(130,1531399800871174173),(134,129660688624812113319378964),(152,117659959304343),(154,14966595740),(164,1585318751249883161),(169,10805821596),(170,10805805208),(181,169328347815977),(185,1315079681447624741),(196,1324087980348211239),(197,1324114368627277863),(198,10847144912193109426215),(229,7010609527555657932954),(230,8781713157803979694253),(241,1441185969645920293),(259,175925887361063),(278,1369121227842879528),(281,97318457409704),(282,131953275027628),(303,140204444623063),(311,1153058409979224233),(344,995399983804268701),(351,1387141124380139545),(356,918838240383246480),(387,10920756240955117699105),(389,1859729),(395,1878041731241902147),(398,3791251921785862436483225513303275568256565252),(403,11953868503918762827842),(412,1612349146651025481),(418,12027664488512367419458),(419,12027736546106405347394),(428,170428262178854),(451,583984031526542935203597562128912775413827),(459,215509111078921),(494,5192893576766296567813323763294216),(497,1513254010252525640),(499,114912791199944),(500,131955422773452),(501,131955422773448),(513,128657424294033),(529,130306155331784),(554,1071986469458731210),(573,1531273906789916740),(594,1540287703517159503),(625,7822248249102035091608),(631,2810167),(633,16711917713),(634,175926021685273),(638,8781713157805590683867),(663,188023938146383),(675,195720251088973),(690,963155738054457713162245505030),(694,14905469169396917846062),(717,1585336893124976672),(719,851282596235452572),(723,1121517267924459668),(751,1153058407294771353),(758,1801509127295025210),(787,1765455589385273416),(788,3800452668132514504777),(789,1769950938648330244),(790,14499483139698522718212),(791,14794631044877875544068),(792,14765490285),(793,136904835408017),(794,15089787958356128956422),(795,229254349103177),(796,382846104527872041),(797,9187532510326904512532),(798,2029326516585909895176),(799,3547457),(800,3449191),(803,3252489),(804,3318025),(805,3137895),(806,128657491050555),(807,14610163604140780027908),(808,14794640053176776130566),(809,14942204997467551956996),(810,1724175668055445663579429754945540),(811,14351918195407746891782),(812,1582216129875072045039775274549252),(813,14610172612439680614406),(814,1819523525804507194),(815,1769983929903431738),(816,102266661855284),(817,3514711),(819,1148554810352271576),(820,3252501),(822,3186967),(824,8117540287063394943124),(827,193520355475481),(828,3449113),(829,25703579684),(830,3547417),(831,3186971),(832,3219739),(835,3416379),(836,3252517),(838,3186983),(840,3252519),(843,112712626946228),(844,3449129),(845,3481897),(846,3547433),(847,3186987),(849,3285297),(852,1085497815008977040),(853,3449141),(856,103916332368027),(857,855786745819873430),(859,3449143),(862,3547447),(863,3416411),(865,11695578040494670872580),(868,136905372827793),(869,2629943),(870,9187564044874977255511),(872,59379332751380),(873,3219821),(874,195720317870121),(875,1071985919098699949),(876,11990734953972924284934),(877,2679109),(879,14647174204573161676866),(882,3449161),(883,3481929),(884,855786745484337306),(890,4058770141606545268804),(891,3449173),(892,8634076146023964197018),(893,70730277992246470145245329),(895,50583239729188),(897,3449175),(899,7969817698090406297745),(901,972894631594852509),(905,71939757254718455763534003),(906,1585455091161882656),(907,423388948212391961),(909,3514721),(910,8043600154838470156311),(912,69520613784884556629188649),(913,3449189),(914,121510330466448),(917,8818439988574923710608),(919,1612349146650828841),(920,127558852591799),(922,572017632728244265),(923,66499000698575874298200220),(925,628930063954456742795341447322),(927,8597038522895112151190),(928,139650057699387),(930,9445732885817544294544),(931,115461338890421),(934,59377654865961),(935,65289410679062857581273236),(939,122609909039255),(940,9482711950605160300746),(941,15168323765),(942,15772303541),(943,9372026984762097524950),(944,108208232837426736717086790),(945,544968543817728020),(946,9445854482457324634256),(948,68310950437828386891301030),(953,983045),(995,981897980142665818),(1096,140753663516892),(1097,7969952822025031950489),(1098,1044962122311188649),(1099,108207052178267416849866790),(1100,14462598659850004201478),(1101,193138595101778536932424335364),(1102,2089281327771555914135819929124868),(1103,9408897944465281007823),(1104,130307899752592),(1105,4058747617561094561865),(1106,534854781291855223646099546248),(1107,200569863221943473470368251910),(1108,66527366266918),(1109,11073953900),(1110,126456320319590),(1111,66526762426438),(1112,140204444598462),(1113,140204444598494),(1114,3383607),(1115,3088695),(1116,66524614680614),(1117,1585336893997506640),(1118,188186834870841032338734891012),(1119,1751936540138848260),(1120,66526628192333),(1121,140204444467390),(1122,71939757254702510428618896),(1123,1067482316988178576),(1124,121510733119632),(1125,2810197),(1126,20669964333),(1127,1531274456545533971),(1128,129208120131762),(1129,2287666511357753344020),(1130,1148540515224240272),(1131,169328347783188),(1132,28413151353713248679927833),(1133,1396172513494884393),(1134,186923151433801),(1135,1396163717401862169),(1136,3481957),(1137,25300926532),(1138,1148548761293119647),(1139,186926976696405),(1140,3481959),(1141,2941239),(1142,981894675970039877),(1143,2089303614319446410256819423412228),(1144,3088693),(1145,2924665),(1146,140203907727582),(1147,140203907596495),(1148,15503868082),(1149,131957302050973),(1150,8191345281054270775475),(1151,17181548747),(1152,855786745484402842),(1153,1067464723593920656),(1154,1148554810352320734),(1155,1076469725167599760),(1156,136904701427881),(1157,130857655943355),(1158,9408915964909761839248),(1159,1121518367436087446),(1160,195718774595620),(1161,3383655),(1162,1121496924677259414),(1163,140203907711196),(1164,1148550411701772433),(1165,69823325301023478493945879),(1166,12064521930267762491398),(1167,1612476689999913039),(1168,2433145),(1169,544975691784421384),(1170,27984953380),(1171,20669964293),(1172,20671004677),(1173,3088681),(1174,25300598820),(1175,8120729636),(1176,5),(1177,9408825884121859932310),(1178,66527836299334),(1179,3383679),(1180,119860995194939),(1181,3416405),(1182,382843355748802585),(1183,414377898519330841),(1184,2924885),(1185,140203907711164),(1186,3514709),(1187,55315034770457618125479961),(1188,66524010586132),(1189,127006345191574),(1190,842272648067317908),(1191,66526628192324),(1192,3547445),(1193,66524480446500),(1194,8080642293666678038678),(1195,2548021),(1196,127007083249809),(1197,22817710085),(1198,140203907670206),(1199,1058466323385409690),(1200,121504155738132),(1201,66527836299302),(1202,104466155479194),(1203,93700532715274969096372279),(1204,66524614721568),(1205,3088705),(1206,66525017317417),(1207,193521361985568),(1208,8117540287063797637321),(1209,1153058409979502793),(1210,3514649),(1211,132507057225872),(1212,3416421),(1213,3416373),(1214,2302073),(1215,382840057213919257),(1216,1153058408301519029),(1217,1153058409979633880),(1218,2891897),(1219,927846537807249552),(1220,8781695141208057897161),(1221,1153061707843354831),(1222,1153061707843297487),(1223,1148521271623344282),(1224,2916357),(1225,204805),(1226,1585317652476911696),(1227,1121523865061089461),(1228,382846104058011673),(1229,423388948212391965),(1230,153933305774088),(1231,1585317652476911648),(1232,8120606725),(1233,1612349146651091017),(1234,116560715669588),(1235,3383639),(1236,3984960624771434192937),(1237,1148554810352296158),(1238,227055460081734),(1239,93700274433818189739049015),(1240,50583239688228),(1241,1153058409375244441),(1242,1153058408301502617),(1243,66526158290964),(1244,828762948696875158),(1245,1121523315104096401),(1246,8781695141208057831625),(1247,8191340772507713487006),(1248,124258908332215),(1249,9372067505057135509588),(1250,56498437496288963642952000015119286276),(1251,77380144830941916288123055),(1252,14832795845),(1253,140752119775435),(1254,132506722295983),(1255,1121523313090568337),(1256,1153054010053722256),(1257,999920078253891738),(1258,14228742341),(1259,59377587757097),(1260,119860996030548),(1261,59379802611785),(1262,1387155418501259289),(1263,1387155418031357977),(1264,1540287703718486089),(1265,1121523314298503313),(1266,8121057348),(1267,195720318197833),(1268,1531274456545533977),(1269,2924887),(1270,1603391428238344277),(1271,200569863221943472370722406404),(1272,136904835915921),(1273,14315015698961427202052),(1274,170428262178838),(1275,792336940066611758723269828633),(1276,17249067153),(1277,1531270607113986073),(1278,23892697124),(1279,169328750534692),(1280,170430141227039),(1281,153933305790472),(1282,98966449619093),(1283,1441184320042999840),(1284,1441185969578876953),(1285,96723474268936069720743961),(1286,12544740843207143424058),(1287,175925551824927),(1288,175924880646176),(1289,1643068319514160925663707067973636),(1290,3800421132487614603289),(1291,1261037034668236822),(1292,175925887369241),(1293,66498779337643690846027928),(1294,8523251547150365376681),(1295,1369127825113989160),(1296,70730351788228314702274719),(1297,140204444582108),(1298,1396163717200535577),(1299,1121523315238314129),(1300,122608030023835),(1301,8560226109437798056007),(1302,1148554810352263313),(1303,1071986469458690235),(1304,8121057316),(1305,43826697249832696723742741),(1306,127007083077671),(1307,71939757254703061325463696),(1308,1071983720075411639),(1309,2547993),(1310,17249018001),(1311,1603398025308110921),(1312,269902967644358118490337574916),(1313,1612345296145539113),(1314,188025011888150),(1315,15839494205),(1316,119860995547220),(1317,66526158331940),(1318,28412966877251568434323481),(1319,70125519893996631152443528),(1320,544992186069606473),(1321,140203907702929),(1322,124259512541362),(1323,1860038328989442073),(1324,15168323771),(1325,116560313360529),(1326,66526762426390),(1327,1540282755446136857),(1328,414377898989232148),(1329,414377898989232153),(1330,25234964625),(1331,1121498024188715062),(1332,66526628192276),(1333,12618613388445530333206),(1334,3088727),(1335,15772303547),(1336,195717633581097),(1337,66526762467353),(1338,23892697156),(1340,1153061706769293471),(1342,140203706269759),(1343,130857723322570),(1344,1153058408234393753),(1345,128657222451259),(1346,195720317935657),(1347,15385557452105359728676),(1348,9150544428997608276117),(1350,17180762173),(1352,169328817643561),(1353,1121513417351569553),(1354,855787295844245658),(1355,9408961006405942976657),(1356,414377899861647401),(1357,170434436251703),(1358,1148548761561784510),(1359,66524614721561),(1360,574473699433001613256558190728),(1361,193520221159449),(1362,495452590168531014),(1363,495452590168531017),(1364,51509674140279809521464314398301536260),(1365,1387249438556594212),(1366,66526628192329),(1367,572008835561480217),(1368,999917878962200774),(1369,1153061708514156719),(1370,1860043277261791305),(1371,128657088274516),(1374,188573156950054),(1375,140203907670238),(1376,15168323767),(1377,1153061708111864030),(1378,128657491918932),(1379,104466155479210),(1381,15772303543),(1382,1058450378654703794),(1383,7010609527555859259557),(1384,1121523864054464665),(1385,7822104082230603603991),(1386,193528878317600),(1387,104466222637223),(1388,116560313409685),(1389,8670825501939333480623),(1390,170427993694255),(1391,69521352154613593566404804),(1392,170431751839791),(1393,11437481281888174194743),(1394,8670825501939333480621),(1395,1153050709840855184),(1396,1085497818096042128),(1397,128657088569428),(1398,999919528296767686),(1399,1062978720179642575),(1400,9445818463007429746864),(1401,9445818460807802511536),(1402,8781713157805590667471),(1403,8707921672962852905130),(1404,8523251548799699968169),(1405,128656686538949),(1406,131956362322120),(1407,72846562340430664325890192),(1408,72846562340430663319257232),(1409,1071983720075411631),(1410,1076484567702298788),(1411,10920801280799883427865),(1412,12617996332615760011289),(1413,139652608213087),(1414,14631256191),(1415,169328750534697),(1417,981902378591313972),(1418,22817710157),(1419,17181671533),(1420,139652607492155),(1421,17047437371),(1422,195720250761257),(1423,1153058409375260825),(1424,23623090193),(1425,1153058409308299417),(1426,1153058408301519001),(1427,1153058408100192409),(1428,70125556787483129102762137),(1429,131406002454727),(1430,995415378645057725),(1431,7932955736791659724953),(1432,1585318751585804361),(1433,8117535783464170193049),(1434,9445818464107209556049),(1435,17115392637100354808231985657279463428),(1437,999917329071923353),(1438,15385557452105359728681),(1439,4665206772184756009858194104090628),(1440,1153058409375523029),(1441,32947139636540034250833924),(1442,170978017976361),(1443,14499559723433250127876),(1444,1085496718383702214),(1445,15906439365),(1446,128657827389637),(1447,67405731997311789365149852),(1448,66524480446505),(1449,169330495365149),(1450,1387155418434150429),(1451,175926021685279),(1452,175925820301343),(1453,130857723322541),(1454,544986138151395347),(1455,164710790219348615680687830494121207840772),(1456,462798143642073377909074563627525817286660),(1458,162730472669201),(1459,8523364151435908554902),(1460,8523364151435908800665),(1461,1153058408234410137),(1462,1144014369366466619),(1463,382840057146810393),(1464,66524413337641),(1465,8892402627248079429833),(1466,1477227411921223688),(1467,1387249437482852372),(1468,139650056806452),(1470,9187478468235586101401),(1472,1540282755445858323),(1473,118478235595455469220659206),(1474,927840490963058740),(1475,544992183921860649),(1476,104465954169007),(1477,1333094629511577608),(1478,162731278016519),(1479,8781690634857772146863),(1480,193520355352608),(1481,990912328639266975),(1482,99135717629538678218235929),(1484,1531274456545533981),(1485,186922681409565),(1486,128106796474565),(1487,9482693929058885583050),(1488,139652272644191),(1489,120411020501140),(1490,8117535783464169840788),(1491,10256777031044749778965),(1492,990910129817329860),(1493,193520354959381),(1494,1540282755446284355),(1495,999919527894007835),(1497,188180185631259202587132502020),(1498,13624737989),(1499,8117540287063797620936),(1500,175926021586969),(1501,15905792068),(1502,22951944199),(1503,162731278016529),(1504,1067457028019355804),(1505,119989023840511190087286788),(1506,66524480446484),(1507,544982288182976537),(1508,69521462848593783112138902),(1509,8892389116999288766630),(1510,1387141674135920659),(1511,170427993677846),(1512,118478235523397875182731270),(1513,100065961246871),(1514,1148544913002586302),(1515,1927017100693637863179502787624964),(1516,9408686257138436554922),(1517,117579473290159396143366150),(1518,855786745484386458),(1519,8154307660125851435165),(1520,1531273906789720089),(1521,9445854482457324724368),(1522,9445692340774500786320),(1523,139653681234011),(1524,112162871091344),(1525,2089303612203088243566733959413764),(1526,7859159753297432559769),(1527,195720317935661),(1528,860289795624386715),(1529,990912328840634522),(1530,210470662272342588258800156676),(1531,1724175668055703886471264297074692),(1532,9187528014428490023111),(1533,1153061708111863998),(1534,187473041522720),(1535,1085498367852429514),(1536,1153058408234295449),(1537,66527701671977),(1538,8892389116449197318345),(1539,11363613230904304377892),(1540,170432825581606),(1541,1062978720179380399),(1543,8191322758109136625814),(1544,1531274456545599517),(1545,186922681638989),(1546,66524144779286),(1547,1540282755446136863),(1548,1612349146651091023),(1549,56826586140753354088908871572736049156),(1550,990912328840544404),(1551,120410819035284),(1552,66526292525078),(1553,1441211808303513645),(1554,1144045709810909342),(1555,8670825501388973662362),(1557,66524614664221),(1558,1441321209710420013),(1559,9408686257138100986026),(1560,7748727313278246259106808762712119),(1561,1878047778824306755),(1562,106397868765997447428767776),(1563,170979897163798),(1564,855784546460942375),(1565,1261054628464893974),(1566,1148548761762881719),(1567,1148550411768807614),(1568,1148547112294277310),(1569,8892393622247847977167),(1570,188022595969046),(1571,140203907596478),(1572,195730250375236),(1573,529533866631618603777338870830193770020868),(1574,8560118005452407636007),(1575,195717969240100),(1576,140754602934335),(1577,162730741145638),(1578,188022595969094),(1579,1540287703517159497),(1580,140203907727550),(1581,10330568524683647590420),(1582,1541626550355567458638367574507524),(1583,69824827285529),(1584,1148547113099509926),(1585,188022327468054),(1586,121510665896091),(1587,131954080358574),(1588,119860593516741),(1589,64382716206256697879199880),(1590,27985281092),(1591,13221437548),(1592,8006846305223574782101),(1594,1441281637894979616),(1595,12618532329146171449414),(1596,1540282755446251587),(1597,103915929665685),(1598,7896156824236415303832),(1599,193520355418141),(1600,8043739782374401204373),(1601,927841590474686518),(1602,9445800448058358931600),(1603,1153054010523476112),(1604,7859159754946901352601),(1605,1067474620406661264),(1606,1121517267924459716),(1607,1121498024188706953),(1608,7527113856371033145488),(1609,1062978719843958971),(1610,7646723462521528800160265560702980),(1611,1153058409375260841),(1612,1153058409979240617),(1614,8117540287063797440665),(1617,1387212592636002324)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2108301,get4 s2108301 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2108301 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd74327817109c1 0x15c3b584d11722 0xc4c508822c86bb 0x4b417682b913fe) (w 0x1a4435086c506ba 0x27dc106818d0d1a 0x9ec04a80cb142e 0x25d438d863f1416)) (q (w 0x1d4c3aa897912f6 0x139c0a885cd0e96 0x28d43dd826102fe 0x251c5c280850fb6) (w 0x13402580490f56 0x2c3c3db418d847e 0x13411b823d170a 0x17ea1aec04b0092))) (q (q (w 0xc3c15b87d30c3e 0x2541ae827b05ae 0x25ec4ba863f0196 0x17343a587530eaa) (w 0x1f6c0bf80bd02a2 0x1eec0c68017010a 0x1254459418d946a 0xc2c4f8850286bb)) (q (w 0x6360c687d702fe 0x634346c5790fa5 0x1f6a0c6c0850fb6 0x1f0a348c0850d1a) (w 0x32a362c3ed18ee 0x131604f8b09098a 0x1dac04d80971135 0xc6c501878700ae)))) (q (q (q (w 0x25d41b1836107be 0x17243a887530dce 0x1eac3eb8181002e 0xccc3e9850f0a16) (w 0xc2c34885090a06 0x1ecc51a87bb02fe 0x2344039418d831a 0xfb4203823b07bf)) (q (w 0xc8c3d787c30f7e 0xd840b784c50632 0x269c4ba81b106c6 0x1d243a9869b0dce) (w 0x63405e85c90ea2 0x1eba262c333002e 0x6c4362816f0132 0x1d443a4869b134e))) (q (q (w 0x101a04cc30b0b92 0x1efa1efc0bd07be 0x248c19983230132 0x63419984c50f66) (w 0x12ec30a4099802e 0xf7c1f683ef098b 0x2143ed8049009a 0x1a6c0d88a3f07bf)) (q (w 0x57c2e4832b0ea2 0x5c04c850911e6 0x16cc28785450f56 0x19c03280370b6a) (w 0x15e41ab818d0616 0x2143ed8a2d0fae 0x1a4650884de8133 0x2143ed861f0131))))) (q (q (q (q (w 0x1bec20340998fa6 0x2644dd87ba8df7 0x1ecc48d8c149137 0x1f5c04c87bb031a) (w 0x14342d8489b9136 0x137c3e985450af2 0x2143ed806700ca 0x2562479c8f302de)) (q (w 0x2643dd889b033e 0x26447987ba9137 0x246e197838291e7 0x289c28887c30c76) (w 0x18ee0338061006e 0x1eac28a89190fa5 0x1f6c31d87d711e6 0x1f404c87bb010a))) (q (q (w 0x246a31dc89b0f7e 0x18401b89890896 0x277a479c30b00ce 0x5bc2e3874b12f6) (w 0x170447985150f56 0x1efc04c87bb0182 0x1f6c31d85831136 0xd7420a491b810a)) (q (w 0x1f412586a7134e 0x1f0c44d87bf02de 0x14442808333144e 0x2643dd891b0fae) (w 0x1f6c31d85830616 0x13bc535435d810a 0x13be3d9809f04d2 0x14041ae87ab139e)))) (q (q (q (w 0x1f5c51385110f86 0xc2c31d85831236 0x1eec0c680850fb6 0x18742ec435d8132) (w 0x144404287db0502 0x634185850109de 0x1f0c288835d0f5e 0x63604c87bb144e)) (q (w 0xdc4f184ff149d 0x144444d806700c2 0xde0c680990f76 0x1f6c060868d11e5) (w 0x226c04c87bb010a 0x13e44ac418d806e 0x57c0ab84e289df 0xc2c284819f052e))) (q (q (w 0x63427d895889ff 0x13bc27f80990f76 0x1ebc01b818d0a2a 0x2643dd889b06ba) (w 0x1341aa40378182 0x63623a8a688133 0x27b21aec6330bb1 0x2a5c2a286670a2e)) (q (w 0x2143ed8a530d92 0x13fe2a2891689df 0x1f4c04287db13ce 0x13fc3ed46338f7e) (w 0x28cc4ce44ff810a 0x1eac27886d50352 0xe0c1bd851b0666 0x13740398319063e)))))) (q (q (q (q (q (w 0x18cc3dd84ff09be 0x1f3c2a3806700c2 0x25d43a888e914a6 0x13bc3eb85c90ea6) (w 0x2143ed80370f96 0x6a605e87bf0fa6 0x1cc18c8adf06f5 0x18402684df09ba)) (q (w 0x187c2fb854500ce 0x2f404287db14a6 0x18542ae8aa689df 0x1f0c3e384bb092e) (w 0xc6437d83ed07de 0x151427787bb09ba 0x2f4529861f0bee 0x1f6c0258049009a))) (q (q (w 0x1f4c01b87cb010a 0x82411641a98352 0x16fa277c30f0626 0x187453244ff8472) (w 0x23843a880850fb6 0x2fac58446338352 0x1f43df85a70f86 0x1ecc171824900de)) (q (w 0x15c3b5835d050a 0x269c01b87cb0f0e 0x25445e686330e3e 0x5bc3d581a90e52) (w 0x1240268b85048e 0xc4c10489510096 0xc3c16b8619092a 0x54405e85fb056e)))) (q (q (q (w 0x170c3eb87290c7e 0x1f6c0d488e10ea2 0x176201bc633010a 0x1edc2ce82d914ce) (w 0x185c01b82cb0fa6 0xadc0a8830f05ae 0x170c3eb85f70bf6 0x23843a887290c7e)) (q (w 0x1f6c05e86330352 0xcec3e14037810a 0x1efc37d86c507da 0x151426e89e70632) (w 0x1d2c4bc80bd0bee 0x294c2e18749134e 0x1c1a025c0850fb6 0x6143d787b30166))) (q (q (w 0x146c27887ab150a 0xdec1c183330132 0x137426f831900e6 0x12c3dd85f70a8a) (w 0x1d2c3a8897911d2 0x1e9c03380610b86 0x1f6c52980bd006e 0xf7a025c4e7010a)) (q (w 0x1efc03984070b7a 0x13744f384df0632 0x2f42e2874b12f2 0x15e42d9854514a6) (w 0x14343dd806500ce 0x1f2c04287db1232 0x12e3eb87d30096 0x197202bc19104e5))))) (q (q (q (q (w 0xfc449940658ca6 0x1ce045825c80cf 0xb1204cc4410811 0x27e402540bd8d86) (w 0x17fa025c0850fb6 0x56412b41a98596 0x17ec51e804a858b 0xcc11b823d05aa)) (q (w 0xd7602584f3006a 0xd4019824105a9 0x2143ed861d0bf6 0x2fa019c04b09e6) (w 0x12406d80e5087a 0xa341ae806300c2 0xdc3d3804b0066 0x111436887ba806b))) (q (q (w 0x1e9c0258a930f7e 0xcc01a806f006e 0xd7430e89b486bb 0x1f6c02580370f4e) (w 0x9443188033010a 0x12c2798033006a 0xfbc2ce84c48067 0x1342018a5b0bae)) (q (w 0xcc18585bf0092 0x97c52984f30bee 0x12c04287db0fa6 0x2c9405f80dc8067) (w 0x18402480330d9a 0x294c01b87a700c6 0x1f6c3e9825f0f86 0x26d2019c04b010a)))) (q (q (q (w 0x1f4c5298033152e 0x1f6c02580370f4e 0x1f6c025861d010a 0x13044f04033810a) (w 0x8dc271403586be 0x2cc13f8276806f 0xbcc1394049846e 0x1bc12c404b847a)) (q (w 0x1860198986809b 0x26f4031c03300a9 0x9461e78352810b 0x324a185c23d17b1) (w 0x135c581435d89b2 0xf7e0098bd086f7 0x1c4a201c77d167d 0x4459b44c58b76))) (q (q (w 0x13ce0098bea89c7 0x31722d3c0090ca9 0x14c2c946318012 0x44401f45918b22) (w 0x15245f745938066 0xcc25c80548c67 0x18ee110806280ab 0x241a32ac01f0385)) (q (w 0xea4197468d827a 0x31a361c37f0702 0x1f40a888df1476 0x88c2ca46c5813e) (w 0x1b362c586168d93 0x1b4625b85890c29 0x150a366c2f90d99 0x65413946fb838e))))))) (q (q (q (q (q (q (w 0xf1c1d083e88e0f 0x1c4e09e82fc8743 0x1bd23b5c16f0ff5 0x157c39a46f58646) (w 0x1e9e2f288108f0f 0x276a3d5c1930381 0x1d0440847af8a8a 0x1ede04f87de8f67)) (q (w 0x18523ddc5e11039 0x7c22547bf8afe 0x1f1e2f4881c8f87 0x20723e5c91f1551) (w 0x178c40c47cf8bce 0x1f5e1a484288fa7 0x11aa3edc0f30565 0x178c411489b8272))) (q (q (w 0x226e0a0889a91e7 0x3da48cc5e11045 0x163c30d491b826e 0x24ce1e7838e9247) (w 0x251e0198c850bed 0x122c2468be915cd 0x17ac43b49598066 0x17e42a68987908a)) (q (w 0x26264a389590536 0xcc2b984d915fd 0x47c5f483a5130e 0xa6c58d8989130f) (w 0x2626019894712b2 0x21224ddc2d91551 0x251c4ac8b0d130e 0xcc4c485f90596)))) (q (q (q (w 0x1d7425c83f2930f 0x61441249bd8c32 0x244c4de82fb09da 0x160c38f80631082) (w 0x150c26f855d0b16 0x5dc36887fb071e 0x9741f9816902b2 0x151426c823b0eba)) (q (w 0x124408e85f50766 0x2c3442489871142 0xcc4c4894712b2 0x21bc46f87f29313) (w 0xaca4dec5c9106a 0x262411c89cf83b6 0x261c2fa88a1022a 0x11ba4c3c033128e))) (q (q (w 0x192c2764989890a 0xc0c123464b8c16 0x1a744a88265035e 0x138438f8729116a) (w 0x246a0d7c18502de 0x19c2348303822a 0x278e1e983f108e2 0x9dc282868d0a05)) (q (w 0xe2c236468d8066 0xb34151803f1192 0x2da4f6c033059e 0x27c621484310876) (w 0x27de01988a10a79 0xdf41bc84450041 0x27ba4fcc0330a22 0xb224f7c4c91756))))) (q (q (q (q (w 0xb9444642c98066 0x1c9601987249407 0x2352505c16b0c59 0xa0c59748d58066) (w 0xfb421b840a9423 0x1224242803e944f 0x153429f4a2d8066 0x15ec1a585069467)) (q (w 0x7b41234a358a1a 0x193a51ec17109be 0x92c2708107073a 0x4e46324a3f848e) (w 0x231a527c2b3055a 0xcc45048c78066 0x231601988c49143 0x241a01fc033007d))) (q (q (w 0xcc01149078066 0x8601980208047 0x2432481c0331205 0xcc464490d8066) (w 0x25de01989769193 0x1aa24e8c03313a1 0xcc57446a98066 0x1cae019872a94a7)) (q (w 0x2c0251bc033146d 0xcc3b24a5b8066 0x1d1601987448ecb 0x2fa2532c03315cd) (w 0xcc5f24a678066 0x29de0198be294d7 0x324253dc033190d 0xcc6474a8b8066)))) (q (q (q (w 0xce0198c8a951f 0x150410e857500c5 0x2072549c4d90a76 0x73c15649199232) (w 0xfc09c8a97859a 0x15cc40f4ab981f2 0x74429e85e51046 0x11a457d84d91142)) (q (w 0x3ec07b8a2900a2 0x10242c980891022 0x2aee22084070652 0x308a0f1c1e903c5) (w 0xf5428441e983da 0x2b262dc858d0c36 0x2a2612b8a8904b9 0x21b256fc61f14f5))) (q (q (w 0xb343924ae787da 0x187c56f89d115d3 0x21c2573cae715ff 0xfbc4338ae70bc6) (w 0xb3401f4ae787da 0x23412e4b01859e 0x4e407c4b038b7a 0x163c30b4b098566)) (q (w 0x5e4168825c9623 0x17ac41e4b378b7a 0xfb41f7886715ce 0x2ce60fa85f895cf) (w 0x141259fc1d700c5 0x299a595c5031656 0x17ec2fb8b638aae 0x2dfe0bb825696f7)))))) (q (q (q (q (q (w 0x299a5cbc1f303b9 0x2ec62fc85f7091e 0x31f25e8c9d116c6 0x179c41f4bd98322) (w 0xb345724be38bd2 0x2f9621a8ab095cb 0x2fa614382850041 0x26cc4da84450a45)) (q (w 0x3cc1c5803e9367 0xfbc4e989b588d2 0x26d64da846a97d7 0x25da5f7c19904ed) (w 0x6a4606c259010e 0x17d46064c158596 0x185c2bf80628beb 0x159c2b24c0d9566))) (q (q (w 0x308e04f8c3a8acb 0x141a1e4c3c906a1 0x9f43834c298a2a 0x7dc11a4707846e) (w 0x720e0c1c30382 0x1a2432741f78c86 0x15ec2be806298bb 0x161c2c280628af7)) (q (w 0x78c11581b48afb 0x161e11180628457 0x1d2a632c2150b65 0xbc40314c73950e) (w 0x9406e4c7785de 0x65413c4c7d8506 0x102c385808e990b 0x321e35284ee8e17)))) (q (q (q (w 0x31623ebc4330fad 0x3d40314c8b8b02 0x324617d8062991f 0x326e30c8c9385f2) (w 0xdea64fc2f900c5 0x8fc0d0827b084e 0x109e30f8bd08343 0x18a650c4d70a11)) (q (w 0xdf2652c4b9096e 0xd346144ca793aa 0x289e0458a269853 0x2eca176c6c705d9) (w 0x18a363c14f02a2 0x10a4215834f0162 0x2b9c21b8c9c9953 0x1d6e26b875a9957))) (q (q (w 0x186a656c5bb04b5 0x5dc3d54caf8b06 0x15d42bb80628f57 0x10340378bc49963) (w 0x2fcc57d846e9967 0x4a448e4cb587de 0x9a41328ae1068a 0xf0c3a488b5192a)) (q (w 0x6143a888e909da 0x253611c894c923b 0x325616885590bf1 0x60c65bc56309d9) (w 0x32ee09b80be9973 0x1f6a65ec21f0601 0x227413247db8592 0x3306167803e997f))))) (q (q (q (q (w 0xf6a661c2a30bfd 0xcbc19683a906d2 0x26f2662c46907de 0x11b24dec6b50e96) (w 0x2c042ff4cc79986 0x332e66383891993 0x2bac4324ccd8966 0x9741448090999f)) (q (w 0x330c2374cd184ae 0x335631285f699a7 0x17844474cd7999a 0x330c5f94cd9910e) (w 0x222c601881e99b7 0x12744374cdd9012 0xd742c883da99bf 0x22142af864a8b23))) (q (q (w 0x59c0bf888d10fe 0x6a42ff817d0542 0x164424a8cd30b72 0xd741b485110a3a) (w 0x2754196803d0752 0x333412082d7065e 0xcec42a459199ae 0x157c552464b90fe)) (q (w 0x220c2f0887c999b 0x223424e886c99af 0x338e24e886899c3 0x16425bfc28b16fd) (w 0x25b4406459199b6 0x25b44024ce5911e 0x15fc662496d9102 0x33944114cc58966)))) (q (q (q (w 0x178427a87ee99cb 0x221a673c7550c7e 0x339c2e18ce98bc2 0x4d407181a919ca) (w 0x59c0d1827104da 0x90416b82b70542 0x5f20d1c0530bfe 0x331466581a30352)) (q (w 0x143428d8cd30b72 0xf41ae837506ee 0xcbc4ea832d0076 0xcb20d1c5910632) (w 0x336c2c881a30a2e 0x16460b788068347 0xbfc662c4b308d9 0x2754197803b01ee))) (q (q (w 0xbfe0d1805300a2 0x1fc2665c9e110d5 0x336e430881f13f6 0x211440f8b6f0fe1) (w 0x206c50487ec99d7 0x45c0494ced9082 0x16fa08bc0e101c6 0x33c62848cef82be)) (q (w 0x59a679c3750811 0x3dc5f94cf582ee 0x68c17f832b0076 0x44407b4cf780a2) (w 0xfbc5f9840919f3 0xbfc67b837500a2 0x4e423641a38346 0x18442fb42ff8282)))))))) (q (q (q (q (q (q (q (w 0x12fa67bc0f708da 0x11b467b846f07e2 0x275417f803b01ee 0x14f267bc1a3065e) (w 0x221267dc2230436 0x16e46694cfd8bc2 0x189415185fc99a7 0x1fca67fc3f108de)) (q (w 0x17144378835155e 0x2fc070888d125a 0x5f40dc851b19fe 0x24c669816702d2) (w 0x18424a82410352 0x18c17782f503aa 0x334c3b4492d8282 0x754496851d0352))) (q (q (w 0x331c0a0806300c2 0xec01e837506ee 0xc6419789d5065a 0x24b667b82410346) (w 0x2abe17a82f700c5 0x2492663c1d502cd 0x33cc195492582d2 0x32d407b8cf90076)) (q (w 0x334e027892d07de 0x334c67bc4d919f5 0x50409c89d299a7 0x1086210835099ff) (w 0x24b467f8cd300c5 0x330c65a4cd38346 0x18c67b8cd3125a 0x68e0d1892d19fe)))) (q (q (q (w 0xcc2496c3690659 0x2222198c3730752 0x210a1b9c8490bd2 0xdcc2f28cc38bc2) (w 0x214c665887c86e7 0x334e4d385e11997 0xd4267bc28904b1 0x1dac4084d0186d2)) (q (w 0x96e11b825a9a07 0x1f8a682c05305f9 0x1db2683c83d14be 0x1794447476d9326) (w 0x10a421e8bd29327 0x88c53f4d098862 0x2ed467c8cf29a17 0x33ce1f7846908d6))) (q (q (w 0x14fc2dc82ab08dd 0x14442cc4d0d8a76 0xb2412e4d0f8a2e 0x45409c80f69a23) (w 0x34564e481a29a27 0x345268bc0dd0521 0x11c20d1c1a3090e 0x88c6324d159236)) (q (w 0x346624389c898cb 0x74403184d915ed 0x96e13f825a95ef 0x20ea68dc27f04ad) (w 0x47c12e4d1d929e 0x9fc048411d823a 0x219268fc25d04ae 0x1c5c3fa4d218bca))))) (q (q (q (q (w 0x2122691c8651046 0x4f40314d258e82 0xaae15584709a4f 0x14f42a0838d0b31) (w 0x3442694ccfb03a6 0x12bc5764d118472 0x32c41c6853e95db 0x12744354d2b80c6)) (q (w 0x34be28d832a9a5b 0x1502667c94f199d 0x253c4454d3183a6 0x8541004d3390c2) (w 0x157c4424d358436 0x14457d4d3790fe 0x34ee2348cf31a73 0x11a269ecd19122d))) (q (q (w 0x34fe5da832b075e 0x3826a0cd0309c1 0x18a070c0e50262 0x4c625684b11712) (w 0x27525c4c5e5108d 0x33e26a1c4691a76 0x66c0314d458276 0x9fc3ab4d4784e6)) (q (w 0x35262de827b04e6 0x210269ecd3d06e5 0x352e41c883d13c2 0x164a6a6ccf904b9) (w 0x11526a7c46b16b6 0x35465da85250ae2 0x354e2348d4508dd 0x355609b815d04f5)))) (q (q (q (w 0x355e0788b5b007d 0x356626c81d10a81 0x356e26c8b3f0a79 0x20926aec9d514fd) (w 0x2d6c16a4d5f85ca 0xca45d18a670236 0x22442ff85a31aba 0x34f46a883751a32)) (q (w 0x22444ea87589aa3 0xa7a3acc5b907de 0x34fa6aec74b0d0e 0x146c01d83a3169e) (w 0x34643ac8d511a5e 0xf4c57d4b4f9a7a 0x32d46a284089a5f 0x34bc2344d3b9a76))) (q (q (w 0x65c2844d3d8c36 0xa0c05c41978b1e 0x18c0ca827304f6 0x15045c98b3e832b) (w 0x135457789c913aa 0x14f40ae85089aa3 0x135421484b10afa 0x13964bc84e48afb)) (q (w 0x318429e821900c5 0x2bbc5fd84b50c1a 0x28a26b0ccaf09aa 0xcac69f89890076) (w 0x262628a8d51176a 0x353c6b1c04f0b31 0x11a41c6840919e6 0x359e0ba81669acb)))))) (q (q (q (q (q (w 0x21126b4c5e51081 0x8742a04d6b8bca 0xf642364d6d8a76 0x221a6b7c0f7167e) (w 0x163c1bd4d718bd2 0x11bc35885fe9ae7 0x34646a184b315f6 0x34645a78cd49a87)) (q (w 0x17a43f74d439a86 0x35de52687f29aeb 0xcbc4ea803b0e6d 0x15f46b084be8e6f) (w 0x149c679837506d2 0x68c5778d511312 0x15f66a18d19169e 0x205a39bcd190e6d))) (q (q (w 0x18346ad47b78f6e 0x33e43128bf31313 0x1cdc5d185f719e6 0x2d3c2be851f06ea) (w 0x20922becd431a32 0x297c3fa47379a0e 0x2942794bf3906e 0x13ac4fa81871a0f)) (q (w 0x1a9c47488b509da 0x21bc41a82490d5a 0x1e0c3ea88471102 0x2aec0718283178a) (w 0x4bc09b8a050aba 0x2bb42358d4f0a42 0x2d3c0d184b51ac2 0xddc5338b9d0246)))) (q (q (q (w 0x2bec1c585ff056e 0xdd45d1806f00a2 0x15f45c989d5176a 0x2d3c2fb86251a32) (w 0xdec031457d9a32 0x20cc52f8d749a87 0x25406e873f0e6e 0x1d244d3886d082e)) (q (w 0x211a39bc5210b86 0x351c4524d4f9ae2 0x353c39b809104a6 0x18340a986971a86) (w 0x16f45a781a30966 0x17fc2fb892d07e2 0x1254196837706ea 0xcbc01d80f708da))) (q (q (w 0x15f41f789d51a32 0x35bc2a0473786e6 0x16e468c87370a76 0xfbc197803b13aa) (w 0x24bc6a747378afa 0x165427c816702d2 0x68c18c84b50c36 0x13c01e81dd00a2)) (q (w 0x16f42dc8b4f06e6 0x15f41f7832f0e6e 0x26dc084894e83bb 0x351e16c88288213) (w 0x5ca6a8c2d91065 0x354414f4c5d98ba 0x35e62e1874b0d0e 0x1adc3604d7b908a))))) (q (q (q (q (w 0x20d416c829f11be 0x35ec423886f0fe6 0x39c6aa81bb0512 0x11b4290869718ce) (w 0x2d3c0d184b51ac2 0xadc49683f10b7a 0xcbc19683770bfe 0x5640ae81c71a32)) (q (w 0xfbc4ea81dd0a82 0x1cdc027857d0b72 0x2d3c68c85f70c4a 0x15f603e89b683bb) (w 0x212a360c5bd1609 0x1cde42e885913c2 0x16f45a7c19b04f5 0x209c4f0882e9af7))) (q (q (w 0xa4e14980da9afb 0x74423680f1007d 0x34bc2364d7f8a72 0x35ec0314d818c36) (w 0x247c0c380469af7 0x2bea6c1cbbd09da 0x3616235846f0966 0x361e11b827d04ad)) (q (w 0x11b26c4c49d1079 0x2242044d8b827e 0x35546c5827a9b1b 0x362e09b846c9aab) (w 0x223a6c7c1370861 0x4fc6c54d9199be 0x25561f889549b17 0x20e25b6cb6d1091)))) (q (q (q (w 0xcec01a4d9385be 0x1d443738871129e 0x21942e18749134e 0x36560c28358806b) (w 0x16f42378b9301ed 0x95c14680909b2f 0x5bc4d84d9984ba 0x367616c882e9b37)) (q (w 0x18743b289c90bed 0x14467c4d9f83ba 0x354c65a8afb1b43 0x192c4364da387de) (w 0x343c0288d6e9b4b 0x343e6b6853b0a82 0x35b61f78d530811 0xdca6b7cd8b0171))) (q (q (w 0x32b2687c5b91a1e 0x343c2df8d5302b6 0x17dc2e88d9f065a 0xb4c53383a31b2e) (w 0x35b468c81dd0bfe 0x173c2ff8a670746 0x32b60ee8d190bee 0x4c6098875f16b5)) (q (w 0x1fec42081af1049 0x4c440f87410ebf 0x144408d8d65007e 0xfbc5d18d3b0a3a) (w 0x32b434b832f0656 0x17fc2e785d10c46 0x7746cf8d190bee 0x18a098c1a30632))))))) (q (q (q (q (q (q (w 0x331c03141dd896a 0x360466281dc9747 0x20a20eec2a903aa 0x21743ff885f0f0e) (w 0x21ac3c3882a995b 0x36023c3c8691002 0x4c2663c0f5096a 0x34ee4e48d0f8352)) (q (w 0x135c0bb81931745 0x2b3c6884d658472 0xebc2028a2d0592 0x68c11c8d3b1a1e) (w 0x76c15a4acf8262 0x34ee6be882a9a1f 0x105c43585e110e1 0x186a6b6c495134e))) (q (q (w 0xad40b3846309f2 0x35f62de85b903ba 0x35f456b8ac91745 0x2b262de85b9198e) (w 0x20ca6bec2e5105d 0x35845644a039406 0x24b44ea81310346 0x2b3c196851502fa)) (q (w 0x33541f7832f007a 0x2b261f7832d0a1a 0x170c3a5893b19b5 0x218c49e87f299b7) (w 0x1d3c40f8cdb127b 0x24f26b0c521036e 0x6e43a7881f125e 0x54c6b0816702d2)))) (q (q (q (w 0x16e40d181dd198e 0x24c196837513aa 0xadc1f7832f0076 0x2b2409885210bfe) (w 0x335418c8acf0b7a 0x4c41f789d506ba 0x24bc056859083bb 0x16f42dc8ba302fe)) (q (w 0x27ec0b787dc815b 0x9ec06e8cad125e 0xad40ae8d6d012a 0x25b405683db08c6) (w 0x1d2c49d87490b7a 0xfc42e1875111d2 0x2b667287bb07de 0x2b22c8cce919c9))) (q (q (w 0xfbc2c8809302a6 0x1a41a088bc815b 0x2ef420a841703d6 0x24bc26e8109136e) (w 0x339c6568d7d0f0e 0x2c8406e8d550eda 0xad424a813502ba 0x2b407a8d8b08da)) (q (w 0x1d4c4bc89a70e36 0x16442e1874b0e92 0x146c2d1817d19ca 0xadc0ee89170eb2) (w 0x24c56485f70bfe 0xf41c9837506ee 0xcc44ea892d0076 0x68c18c832f065a))))) (q (q (q (q (w 0xfbc2de8131159e 0x144419640ad87e2 0x20dc50a87f4826b 0x220c406885710e2) (w 0xcc651180ac83bb 0x203441181af106d 0x201c0d788308b23 0x335c2c885e1103a)) (q (w 0x39405c874f84ea 0x1d3a3acc09302a6 0x17dc2e887591b16 0x16f40d183190662) (w 0xec4ea813507e2 0xcb428e837706ea 0xfbc1978acf015a 0x4c41f789d506ba))) (q (q (w 0x4d626b8a58815b 0xcbe1ea83d90a11 0xcc605681350261 0x26d43a7c2cd0bfd) (w 0xad23acc0ad0262 0x24b603187bb81ea 0x20c249ec24103b6 0x3cc01f496d85ca)) (q (w 0xe8e234846b0746 0x218c41a8d7710dd 0x32ec40f80dd19b6 0x54c1948093032a) (w 0xab415b82cd007e 0x1254259806303aa 0xddc1b48aed1a7a 0xc64290851f06ea)))) (q (q (q (w 0x9041988acf0346 0x2b46c280f301ea 0x68c69e43698262 0x322c0314375815a) (w 0x3d40d183750966 0xda409880ad1b0a 0xdd654b83a286d3 0x64413981b902cd)) (q (w 0xe8e1b48cd486ef 0x90405681a306e9 0x29c440343758262 0x1d2c4bc85e1103a) (w 0xc646728ce90b8a 0x21c2511c369159e 0x215c441849513c2 0x29c62e28749134e))) (q (q (w 0x223a54bc18f0449 0x334c3a44a7194e2 0x12b45388cd90b86 0x168c2d58a9700c6) (w 0xcb42ff8a6b0552 0x11bc5c98a230a36 0x68c1ba8495169a 0xcc41b480ad0262)) (q (w 0xcc63ac80ad8746 0x15021b4c2411a1d 0x90456643758552 0xd7423283688747) (w 0x4c40d183311447 0x68c51140ad815a 0x1fba098c7590262 0x68e418886b149a)))))) (q (q (q (q (q (w 0x2232198c6211565 0x188c3acc8850bc2 0x4c405685f70c3a 0xf2c1ec85b2815b) (w 0x29c617288348263 0x149a164c2c90559 0x30ec3f74197832e 0x1ffa564c81d10be)) (q (w 0x3532566c81502de 0x26643f74acf8d62 0x214c403881d10be 0x20cc52687f09727) (w 0x35ba526c86110da 0x34640564ba3850e 0x32b60e988c8815b 0x72a663c1af1069))) (q (q (w 0x5c1ee41cb859a 0x21846cd881e87bb 0x7c41644cd99012 0x20a2164cd110472) (w 0x2f7266dc7ff030a 0xa4a22ec5bd08ba 0xb7c5b64293804a 0x34b62f08d2c9a1f)) (q (w 0x331e4408cc71015 0x113269ec11d1a3d 0x3536203840d0116 0x2b6a6aac2510861) (w 0x16f415a4adb99f6 0x103463884069ac3 0x10326b6c3ef145a 0x8946474d77945a)))) (q (q (q (w 0x334a112c241056a 0x12cc3df4cd39a5a 0x361651689d29b03 0x35da538ca71111d) (w 0x10aa6bbc3ef011a 0x224a6cbc43106da 0x20ea449c44107de 0x23c44ff4d9f8bca)) (q (w 0x21042af884291e3 0x30742208a049b4f 0x1fc161824c9b53 0x17fc0378ca2849b) (w 0x92a651c487183a 0x300c0b58a3f1786 0x25e4270831f12f6 0x28fe0b785c50e96))) (q (q (w 0x152c39c824d0ca5 0x328c51f885e9787 0x1714056874b12f6 0x201c601816f0a8a) (w 0x1f343ce877f103a 0x128c03a4ca38bc2 0x6d450c801a9b57 0x5b40f381ed0c8e)) (q (w 0xb9c6d5865b0daa 0x1b520b6c4a30942 0x36b603a81e783d2 0x2f445d485a50159) (w 0x60c6d64daf890e 0x217c0b6860309da 0x1284251886b1b5e 0x23844a2863f093a))))) (q (q (q (q (w 0x1d4c3aa869b11d2 0x14941ab85c30ea2 0x1dfc3ce87cd1946 0x36b62f0880710fa) (w 0x259407981591a3d 0xb2c16b896d158e 0x2d5c44c4d1f8472 0x333a5abc62d017a)) (q (w 0x2d5a667c32508fe 0x15a42b58ccf03ce 0x31fc4218d1f0c16 0x24dc38d863f0bca) (w 0x1d243a9875512f2 0x90c42f85c30e96 0x21f43bf879d0f9a 0x29d40564ccf900e))) (q (q (w 0x6a44214d1f8632 0x121c5e885a50bca 0x328c2f08dad199e 0x333e076806c9947) (w 0x26d26d6c38b0769 0x4427849b59192 0x74c01f4daf8026 0x36ce1cf84dc9b63)) (q (w 0x18fc3a5897903cd 0x15ac27641e78eaa 0x12846d54db58306 0x1d2c4bc89911276) (w 0x1d444748db51b5e 0x36de1f184d29b57 0x1a6c49d816d03d1 0x36bc4c887550c7e)))) (q (q (q (w 0x25e436a875111d2 0x5b61ab8dab0e96 0x174269847318e9 0x15340b6805f00b6) (w 0x1d5431f87530e36 0x134c1ca84dc82db 0x1d2c4bc815112de 0x26d236ac7530e36)) (q (w 0x20ec414823d15ca 0x25be16b82df05ca 0xacc17781391a55 0x26d40e982cd15ca) (w 0x2e1c41d8829047a 0xfc42a684950bca 0x21641f8849512de 0x5b62e2816d093a))) (q (q (w 0x310c56d8c8f0565 0x74c16684d90482 0x1fea4b7c54d136a 0x20041f8896f0bca) (w 0x5b624a816d093a 0x338c1f8896f1ad1 0x328c292849502da 0xab40798db082db)) (q (w 0x15a45ab496f855e 0x1d5431f860b03ce 0x2b6e3a489370bca 0x31d646481df00e9) (w 0x3302647ca670bfd 0x8f44b7c96f15ca 0x33066478811101e 0xed2695c3e50769))))))))) (q (q (q (q (q (q (q (q (w 0x15341c583e50916 0x117e22f82b29b57 0x31d46dcc3bb0991 0xb9466084eb08e6) (w 0x2b6c16b860505d2 0x1c6c2f28a3f18fe 0x2c544bc89910ea6 0x36d46d7874b1276)) (q (w 0x28fe2e1875111d2 0x133426481df1425 0x284e23988c907f6 0x1d4c38d8b21147d) (w 0x28ca51fc54d0b86 0x23242d181d308be 0x299c6478239130e 0x2904270445f8a9a))) (q (q (w 0x25e44bd824702d6 0x2b3460185c50e96 0x1de441d845f102a 0x14a42f28a3f0f7a) (w 0x28fe2a680ad1b56 0x924520c473148d 0x137c2d3807716ba 0x194c39c854b09ba)) (q (w 0x15342948c7f147a 0x25e43d4878b0ede 0x1d4c38d874b12f6 0x1fec22f87f70b86) (w 0x1d2c49d85e5162a 0x36ac51f87ff0b86 0x328c292854d015a 0x7b45e1416d82da)))) (q (q (q (w 0x206c0b78c0312a6 0x179458a884108be 0x170c3a5893b12f6 0x21742a680ad1b56) (w 0x5b43e4877d100a 0x5b665185290a4a 0x7b602d805d0621 0xf9419484850769)) (q (w 0x1fea22fc54f0716 0x31ea242c8111806 0x323c2038c1d0882 0x121c2a680ad0bfe) (w 0x328c0b6845f07de 0x28b45f5416d8a4a 0xf8c0a584ce88bf 0xf8c0a444cf9132))) (q (q (w 0x15a460c41499132 0x18b437881488a9f 0x90451b41498062 0xaac29f476f89b2) (w 0xbbc031838d0aea 0x3d461242ab85e2 0x9045ad82ab0566 0x26d416681d30746)) (q (w 0x36441f88b890fef 0x168c5ad4a37892a 0x299c64785f91192 0x5ac1fb89ee947f) (w 0x1aec4bd871b0496 0x99419285690d6a 0x29c466381850e6a 0x22043ea8783106a))))) (q (q (q (q (w 0x1e0e405816f10c6 0xbc42dc8c4300c5 0x8f44b782ab05de 0x208451b83570f06) (w 0x14940568dab147e 0x32b468642ab82da 0x18c1c685751466 0x8f44b7814105de)) (q (w 0x28fc41082ab0f06 0x28dc0568dab06ae 0x5b45c4852502da 0xfc16688468557) (w 0x17fc60e811b0bca 0x14946d582ab090e 0x133a155c0ad02da 0x132431683bb0dde))) (q (q (w 0x33a23c1cc7f0aeb 0x33a2155c16d0556 0x5b60b682ab0a9a 0xaae2dc845b1a61) (w 0x1f6e11c87db007d 0x1f6e3ed838b0a81 0xd92405c38b06b9 0x74410048818032)) (q (w 0x15dc6ad417582ea 0x27be26c8c4300c6 0x95a51bc17b19a1 0xb1e163817b0472) (w 0xd8a19bc337062d 0x17c02c87c10676 0x15e11f8056947f 0x26d4166823102e9)))) (q (q (q (w 0x16c2694a478a9a 0x7ac5a14a7180be 0x4245f5c39f15b7 0xc8c52588dd13ce) (w 0x20e441d87b51833 0x14a44c88a470bca 0x1d2c49d897907e2 0x2812621c4950b86)) (q (w 0x30741c58437191e 0x121c4e98469080e 0x12542a683f11886 0x15341558a469887) (w 0x127442642ab9192 0x31d60848ada948f 0x180c4d18c1910b1 0x146c4c88a47147e))) (q (q (w 0x1d2c49d89790a52 0x170c3a888e90dce 0x15340568c4319c6 0xb3467c4a478a36) (w 0xe2c2d185931aae 0x11a42ff85f7183a 0x2b41f7848713a6 0x12545238c198a9a)) (q (w 0x310e15c830c948f 0x5d2523ca4702d9 0x5d6118854d059a 0x246a651c8c91712) (w 0x17f408984310fee 0x17f61f8846b0a9a 0x17f42d18d5713dd 0x11ac234838b04a2)))))) (q (q (q (q (q (w 0x5b428d83f11946 0x337c52384950a9a 0x179450645fd948e 0x24ec23982ab0fef) (w 0x1dba155c5c30e96 0x17dc2ff85a313da 0x2cc463a491b8a9a 0x20ec19189e71496)) (q (w 0x2c842f2891b1072 0x1d4c4bc871b1322 0xaac29485c30e96 0x14f2155c51b1832) (w 0x16e42fb81db0b46 0x17f4155816c9237 0x34c42dd82b28557 0x1fdc523c2cd03a6))) (q (q (w 0x11642e1874b1276 0x11cc464848708ae 0xa942ff47f78a9a 0x2b6a152c5bb0a7a) (w 0x23744f389110902 0x25bc0a089ee95b7 0x242a152c54d054a 0xa962ae82a50716)) (q (w 0xa9430582d71445 0x170c3a489370a9a 0x2fac4f342a58fee 0x1d2c084894f12f2) (w 0x20ec2e183231496 0x17943ba87b51072 0xa96294851b054a 0xfc1668cb30f4d)))) (q (q (q (w 0x16a408d8dad191e 0x17fc2fb8c1d056e 0x153405682a507de 0x291a152c51b0fee) (w 0x1fde464845708b2 0x17f40b682a50555 0x232448d89b4854b 0xa945c4854d02ea)) (q (w 0x1fdc664417582da 0x16a42fb42ab8a9a 0x2b43fb82ab1b5a 0x16a46d642ab8a9a) (w 0x15340568c8f128e 0x5d41558b888b53 0xc7c0844175854a 0xaae2f08852854b))) (q (q (w 0xaac2f088dd10bd 0x170c2fec74b1276 0x2d0a3fbc473090e 0x7ac2fe848108fe) (w 0x1f3442f8a4b13ce 0x17843a589791322 0x17f628d82ab0b86 0x170c21b8cd30e91)) (q (w 0x101c60e81a9011e 0x1d140798bb50b4a 0x17f41f789d308d2 0x5b428d81750fee) (w 0x1fde1f784068bfb 0x18dc39c84810ca5 0xdca48dcb310a96 0x246a2fec1750bfa))))) (q (q (q (q (w 0x217c52589e703d6 0x25e42f089910f9a 0xaac3a9871b0e96 0x2072155c5c3092a) (w 0x17fc15b85e11966 0x29ec2d280ad0352 0x146c15583ef090e 0x5d40b685fd06e6)) (q (w 0x7320b6c17519d2 0x30720baca530aee 0x25dc3548113196a 0x27440e6c8910bee) (w 0x250454242ab890e 0x1aa607b846c8bfb 0x27ba48dc2410565 0xacc09c80f314a6))) (q (q (w 0x25060ed82410746 0x215c0b7851b1019 0x24ec4bd88dd048e 0x27be41185c50e96) (w 0x1e143ec8c110179 0x13ac1e087829447 0x4b426747838ac2 0x18b45ab86570dde)) (q (w 0xb5c16444cf93e6 0x53c086830f00de 0x203465c8783099e 0x1e143ec83570a36) (w 0x23a40ef829b0f46 0x18fc3a9871b0ea2 0x43612185c30eaa 0x39c0868a370a49)))) (q (q (q (w 0x151c1218a230472 0x170c3a5893b12f2 0xa6c43281df111e 0x3442086c16d1106) (w 0x43415981f111ce 0x170c3a5893b0472 0x4360b68865111e 0x5bc18f824d1179)) (q (w 0x215c28d880d19ca 0x208c5ae863703e3 0x25e44bd8547021a 0x21940ef85c30e96) (w 0x121c24588c9091a 0x1e8c3c287d908e6 0x4360b68889111e 0x9360d485a514f5))) (q (q (w 0x1f6431b88cf03e1 0x25ec49d87a30f0a 0x25e42a388230c66 0x223c44485c50e96) (w 0x33940b78c0683e3 0xcda164c823101a 0x1dc23488bf070a 0xc8c01a89b707e2)) (q (w 0x27cc164851b10ae 0x21942a381f10902 0x25ec3d187850fb2 0x17143a589790c66) (w 0xd64118889111e 0x274419bc5a50bfd 0x2504086824d006a 0x34f2267c16d1106))))))) (q (q (q (q (q (q (w 0x1ce42a584df02d2 0x18de11b89790ca6 0xb6c453c2dd114d 0xaf4269830f077a) (w 0x11cc31b8c7f029e 0x5a4037825a8c6f 0x1b5449783ff0fea 0x365441b8637064a)) (q (w 0x1f641ab851b101a 0x24ec23987a30f0a 0x1c6c3a488b50e96 0x170c3aa863f0ea6) (w 0x2ab442b463790ca 0x212444186371283 0x223c43281df08e6 0x208c15c89ee8c6f))) (q (q (w 0x36da4f7c8651092 0x18b432b86ef0296 0x229c1874a2393e6 0x288c0a782bd09a6) (w 0x146c4068cb90f06 0x1e8c3c287d906ae 0x1d4c38d875111d2 0x25042e187550c7e)) (q (w 0x25e44f786370a8e 0x21940ef85c30e96 0x223c23984871192 0x18de0b688491106) (w 0x18dc19bc3370bf5 0xb2c01a44cf899e 0x155c16688c91016 0x2a5c03140359602)))) (q (q (q (w 0x14941c485a30b56 0x1d1415482a301ea 0xfbc4e98d6d08d2 0x2c042ab80ad0596) (w 0x133c16782cd1192 0x133c0b68883006a 0x122c53389ee806b 0x155e4478473090e)) (q (w 0x155c2d4c5a906e5 0x1e0e267816d006a 0x14a44f7847f15b5 0x1e143ec886506e6) (w 0x146c42b893b12f2 0x347c60e85c50e96 0x20343a5806f12f2 0x208c5a885c5178a))) (q (q (w 0x155c15b888f0f06 0xd60b684cf006a 0x133e0ad81590fb5 0x1e0e41b891d0ec1) (w 0x1e0a3edc4411939 0x23a43d187850fb2 0x25e4270831f0ea2 0x20340b788830e96)) (q (w 0x4342ac8a468f07 0x934464845708b2 0x25ba086c0350596 0xb240f8424d9b56) (w 0x223c2e2874b12f6 0x2f0c16b81e683e3 0x8f40f88529049a 0x5bc6018783073a))))) (q (q (q (q (w 0x1f64086882319ca 0x347c4bd83570f0a 0x1714432874b12f2 0x5b44478525101a) (w 0x5b42ab863683cf 0x5b40f38d250b52 0xefc36c832683cf 0x6ac27084ed18f2)) (q (w 0x31c0948209035a 0x28645c884d1019a 0x11043fa8151153e 0x101c03782b710e2) (w 0x121c20683371752 0x347c0f383f507de 0x269c4ba871b0c7e 0x1d4c3aa897911d2))) (q (q (w 0x17143a587510e92 0x125444187a30fb2 0xd42928357101a 0xdca0d5c16d111e) (w 0x1ce42a58529021a 0x1e143ec8c7f0ca6 0x1c6c5988a4b03d6 0x25e44f384950ea6)) (q (w 0x219401a85c30e96 0x6ac28d8857111e 0x1f4625410d82da 0x43441189b700ee) (w 0x7ac4f9864f0c8e 0x1c6c4f38c7f1662 0x1d443a989790dce 0xc8c52585c30e96)))) (q (q (q (w 0x1e8c3c287d910ca 0xd424a8883111e 0x6ac28d8857034a 0x121c0e6410d82da) (w 0x6ec0c78062835b 0x94c25684b10046 0xd412a8d4d0116 0x16ac1f781ab0a36)) (q (w 0x6b42d280ad183a 0x8e0868487066e 0x2b40118cb31045 0xcdc15b81ad0b4a) (w 0x223c08683ef090e 0x3cc668402382da 0x4360ed8166806b 0xfa0b6c6d708bd))) (q (q (w 0x25644a341ab82f6 0x136429a8166835b 0x9740db811108da 0xec64782d304ae) (w 0x18942468a64836f 0xb346b541bb8046 0x6ee01188c90376 0x170a0e6c8a10bfd)) (q (w 0x18942fd41e791e2 0x35aa0f8c1bb0046 0x8c31285f7118e 0x2620ddc1f10376) (w 0x6ec67e409987de 0x110420341bb8046 0x122c58085f883e3 0x93650284088413)))))) (q (q (q (q (q (w 0x94e26f85a709b9 0x123412ac8c70bf5 0x354c60e42c99142 0xb2c53383b1074e) (w 0x121c1f785fb0bee 0xe7603b85a685a7 0x8e0dd80231119 0x22fa0ddc4db07f9)) (q (w 0x22404c4387870e 0x155e18f87ca89b7 0x35da2d4c4af0c29 0x342c03145ab8072) (w 0x18dc22b89168c6f 0x360430a8617096a 0x18de01185730c3e 0x8a27ec4d909f9))) (q (q (w 0x15cc30a46d98c3e 0x1f2e67c8c1c8f07 0x18da453c2f50edd 0x365c6aa46378a9a) (w 0x25060a88c5a91e3 0x11c24acc7ef1062 0x12bc09e813911e2 0x27be17c861691e3)) (q (w 0x30fc2c088f100c5 0xfc425785a91b02 0x217c46e88529433 0x245a506ca0d0bd2) (w 0x28322cec6150b3a 0x24ec31b859d08e6 0x1b6415585c30e96 0x16040314a0d8046)))) (q (q (q (w 0x291e2f48d4a946f 0xcde48b8b63066d 0x1254523ca471995 0x269c31b8a19141a) (w 0x8c36c85c30e92 0x30fc2c08d26941b 0xfc42d48d971b02 0x247c65c8b5e94a7)) (q (w 0x1fec40881050246 0x210c41e80631076 0x1dd43c888410f6a 0x1d44474874b1276) (w 0x1d5431f8749134e 0x2c3c4034a978b86 0x2a5c56dc5e9103a 0x185461f858105ae))) (q (q (w 0xaac2e1874b12f6 0x232464a81df0a36 0x283452986370b3a 0x294e01186d911ee) (w 0xc9418f88cf1179 0x347441d881118fe 0x1d2c49d87750f22 0x170c3a9871b1642)) (q (w 0x23240ef8c9515b6 0x1d2c4bd82ab08e6 0xfdc5114a978b86 0x247c2a48cb911ae) (w 0x20446a08c7f0a8e 0x20f441d84850ff6 0x1dd43c888411086 0x23a43a5897b12f2))))) (q (q (q (q (w 0x2c843a489a70ea2 0x2b6c2e187530e36 0x25ec1558a97066e 0x125425785c30e96) (w 0x28341ab851b14a6 0xcde01186d90c6e 0x1852242c95910d5 0x30fc17b8d81146e)) (q (w 0x18de01186d9066e 0xbdc4accd8100c5 0x2acc0314a0d85ea 0x18dc25a84b3066e) (w 0x196219bc0230db2 0x28fc3dc4637814e 0x17a441e46d98f92 0xbec17c8958947f))) (q (q (w 0x1e0e30f878292b3 0x2242529c0231a9e 0x2a5e10d8a3308ae 0x294c46a86131ae2) (w 0xcdc011861f108e 0x2b6e3c18d7094a7 0x294c56d8c8b11a9 0xcde19b8023108e)) (q (w 0x18620b6c38d02d9 0x322a506c61f141a 0x283446a8a5385ea 0x274a19bc023066e) (w 0x4e467c47cb8f96 0x20a2506c9d3183a 0x290a56dccdb04ca 0x23ae19d8d9511d6)))) (q (q (q (w 0x186a5c4ccf30f95 0x8ec67a4bc38272 0x11ac09b8d9697d7 0x4f40714c0787e2) (w 0x327c45240e38266 0x8dc39f40e381c6 0x18a452c063015e 0xfc4478890713c6)) (q (w 0x1b5a608c6190446 0xd245764c19871a 0x278e1eb89e295db 0x312e29880f108d9) (w 0x165257ac58915e9 0x2e263ac051009e 0x22846ab4c7984fe 0x2e2423480f10716))) (q (q (w 0x32761f7848708d6 0x2c5451e8b530c5d 0x1ed441d88110bda 0x25ec49d89790eea) (w 0x327e26c8a548bdb 0x13f2651c2b9103d 0x32b630a84fd8bde 0xbe4656889f00c5)) (q (w 0x32b6011861b05f6 0x356c660c54504a5 0x2d4c15c8bc500ee 0x20a43c787b1101e) (w 0x1c4c16b805304ce 0x365c54e88f1012a 0x203c2ab892e998f 0x206c3c68815102e)))))))) (q (q (q (q (q (q (w 0x5a42abc1ed13fe 0x23242f785f31a6a 0x1a841164ccb85ae 0xae414f81c90d3e) (w 0x99a0e4c1e31886 0x2c5448f81050c6e 0x1e3440a8817101e 0x155c0f181c91036)) (q (w 0x39c0e4c92903da 0x24a41018ccb08d6 0x1b54041463785ae 0x19a4317869f9182) (w 0xa7c07586830d0a 0x2f141008103038e 0x310c15c8227061e 0x7b40ef874b0d0e))) (q (q (w 0x5a440f87550c7e 0x22d43a888e90aae 0x1d5431f8749134e 0x1a863a5897b1252) (w 0xbf4665c4fd1135 0x24ec30a861b0c6e 0x22d43a888e90d0e 0x1d5431f8749134e)) (q (w 0x114430085290bda 0x169a31bc74b12f6 0x2d4c4a7878f0f62 0x1a844ff8d4705b2) (w 0x1a8266fc74b12f6 0x1a8666f880f05b2 0x310c0e48205053d 0x331c31b41c98572)))) (q (q (q (w 0x14a430084510bda 0x8c64e83370a3e 0x22d43a5897b12f2 0x13f40d642058e92) (w 0x18c0c78bea89fb 0x2284299853501e2 0x227c234838b191e 0x32b410284fd08d6)) (q (w 0x137a0c7c023034a 0x63c2e1420582e6 0x232422d86d6831f 0x2bd459f44fd8b72) (w 0x1bec14f45358a7a 0x1bc09080e708ce 0xae41878bc5028a 0x1a2410246378b72))) (q (q (w 0x28c458a81e30c9e 0x25e40f68637102a 0x1d5431f86871276 0x1d2c4bd892901fe) (w 0x11442f682058b86 0x1d2c0d285290c02 0x151445085f10b86 0xb5c2dc82fb0a6a)) (q (w 0xe6c6d9463789fa 0x19a4317869f0d13 0x1ac07586830d0a 0x7b43a58979178a) (w 0x170c3aa863f03c6 0x1d444748557103e 0x18fc3a489a7116a 0x1d2c4bd89290eaa))))) (q (q (q (q (w 0x61c03a406b8b86 0xfc07f806a80eb 0x71c0f98123053e 0x14f429a82b70d2e) (w 0x17b434382d70bfe 0x180429485c30e96 0x17c410240ff88a2 0x17b407f85451142)) (q (w 0x16e4294860108a2 0x170c3a582d707e2 0x3fe0d2863709fa 0x816647838b0a75) (w 0x8144508177036d 0x185430d84fd01fe 0xcdc0c785b90b7a 0x1f8207fc023193a))) (q (q (w 0x63e414880f13d2 0x22d40c78d5104cd 0x1d2c3a4893b0bda 0x18c05a80b10b8a) (w 0x18042288d97012a 0x162419b851f0a52 0x8c24384730b16 0x345439f418f81fe)) (q (w 0xa7a29ac5bb0a6e 0x8040e38539175e 0xae44ff822702d2 0x14d456045579886) (w 0x14d6011860f091a 0x18fc3438557103d 0x170c3a5897b0eaa 0x203c46786a08aaf)))) (q (q (q (w 0x155c6a382d905ba 0x1d2c49d85ed0a6a 0x1804228818f0b86 0x8c07f8529066e) (w 0x23242aa848708e6 0x40c035418f8be6 0x25ec49d830f0392 0x1d44474874b0d0e)) (q (w 0x18fc3a489a7116a 0x35445e285c30eaa 0x13b448f80748a6b 0x1e3440a8817101e) (w 0x48c29a881b0f5a 0x77c294845115ee 0x269c3a888e91276 0x1d2c4bd89290e92))) (q (q (w 0x1d2c64d85ed0b86 0x304453285c3056e 0x14a43008451031e 0x16242ae8337034a) (w 0x121c01180ff0b16 0x1d64648555091a 0x1d20c7c91f11dd 0x36a43fb40758eba)) (q (w 0x24ec6a881c88a6b 0x22d43a888e90d0e 0x1d5431f8749134e 0x7262e2874b12f6) (w 0xb641338341031d 0x203c40b84ed09d6 0x23a40e4881b0f5a 0x1d244d388b50ea2)))))) (q (q (q (q (q (w 0x17143a5897b1252 0x14d42f68529031f 0x301c11f85c50e96 0x2b42ff8c8f0d62) (w 0x14dc1c585310b7e 0x1d4235846901ce 0x694294860108a2 0x3fc2ae83370a3e)) (q (w 0x15546ac40758046 0x17b20e4c8c908b6 0x35fc1bb45378c02 0x17fc307869700c6) (w 0xdde2c585890bee 0x44c0ca860f0bf5 0x2284298846d01e2 0xc3a1bbc58906ee))) (q (q (w 0x63c14e806b0202 0xadc2e187550c7e 0x48c2ae852908a2 0x17fc62588a080d7) (w 0x14dc1bb806300d6 0xcdc0d2852908a2 0x170c3a585bd0b72 0x1d41f783f10392)) (q (w 0x8c07f85890b16 0x9f44528bd880d7 0x360c32e410187e2 0x18c41e88250246) (w 0x157430088410f6a 0x39c0e38d78831f 0xadc1c5846d0a82 0x6dc4508cd1191e)))) (q (q (q (w 0x183c080818f02ee 0x269c0e4806b035a 0x170c3a8874911d2 0x16e42de83ef07e2) (w 0xcdc294845100ea 0x8c07f858b0b12 0x186a011c3370a42 0xbe430d406b85f6)) (q (w 0x3fe0288d0480eb 0x1f8a080c8fb0bfd 0x63e412883d1282 0x22120dbc4850bd2) (w 0x1216422829d8bd2 0x1fc2011c3370046 0x14de430881f1876 0x1fba2abc4870f95))) (q (q (w 0x365440445ed82a2 0x30ec3f1460f9066 0x201a31bc83b1022 0x15545ad46838bd2) (w 0x1d4031469f9192 0xcdc445406b80d6 0x1dc46940238046 0x1fc1ce46a1814a)) (q (w 0x1bee2f488468daf 0x6446b38b971671 0x11a418184708e7f 0x22964f186c88607) (w 0x1862469c8f700c5 0x1d12452c615114a 0x1ffa494c3ef090e 0x23ae425882911d6))))) (q (q (q (q (w 0x278e42f855f10c9 0x2bd6429855f10ad 0x2ce621482510605 0x18a25adc2b90c71) (w 0x2ce42154b97893a 0x18e440b4b3987e2 0x110c0704baf9002 0x220a070c08b051a)) (q (w 0x16240314bd99ad2 0x301e1f8875c97d7 0x3046432832310ad 0x161a625c5e51119) (w 0x229430a88f10da2 0x161e59c85cf0c32 0x186430a80ff0d91 0x218453187f091e3))) (q (q (w 0x219453187f49937 0x32760288d6294c7 0x32b643089db10a9 0x2152663cd6b1119) (w 0x334626e88610646 0x161e1f885870045 0x185436682fb17d5 0x2d8c2fd4beb8c32)) (q (w 0x32544648b7a96c7 0x8c6638cdf8c46 0x3396522886a99c7 0x323a354c2ff0d51) (w 0x17944414ce99b5a 0x20ec5cb883899e7 0x2e5e6928741107a 0x208c42b8a991019)))) (q (q (q (w 0x12746d38aa49533 0x20f441c88910676 0x34945cb874108e6 0x8c291862319c6) (w 0x33d628b8cc6972f 0x1f8a67ec023172e 0x20ec3fd88391332 0x338c682c7410f66)) (q (w 0x33f467a802316fa 0x2d6c4284b7d8046 0x2174402881b0a2e 0x8c5be884110fe) (w 0x14646634b5b99c6 0x2d6e0118b5b16fb 0x1f92592c4451649 0x20e44098d9316de))) (q (q (w 0x2e5e5cb8bd89a17 0x2e5c28b8cfd10fd 0x2df60118b7d0046 0x215c40689990fe9) (w 0x10f46824b979046 0x8c5be8ce31672 0x33aa5ecc02319ea 0x2ce421e88611406)) (w 0x2df45ec851d0a32 0x2ce65ad8ce30046 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1787965337157812228),(12,145138219417609),(13,145140366901257),(14,145140367032329),(16,11275534473),(17,9150634525731852083386),(18,13423149193),(24,15089778950057228369924),(25,130306960498860),(26,4442372646602786243501544275476635),(27,7822248250201748045976),(31,13691617436),(35,14942214005766452543494),(36,968374537346662553),(37,1148520721666203814),(38,846777897163571221),(42,1148540514956066990),(43,104465954169001),(48,113262516822174),(49,13825851550),(50,2555846080552074081696962081587204),(51,1148538315932745878),(53,1148548761763037367),(54,15975263202939601338387),(57,7859159751647963676825),(58,1148548761762848943),(64,10182836931263069331474),(65,10182981046451145187346),(66,71939646596776409353797790),(76,8117553797862075342996),(84,10256632915856673923090),(85,10256777031044749778962),(86,129758010237125),(94,188185324230183448801647394820),(98,99141657481123815221428248),(112,75263528436841002149552264),(113,5172549303713279510615029317836936),(127,113812272791734),(128,1080992568194859165),(130,1531399800871174173),(132,66526158290973),(134,8670987630975558926500),(139,65289816507438526035574920),(142,995395035397914781),(152,9445818463006825767088),(154,15503868091),(164,3925059114072866546082625860062765640690221060),(169,10805821596),(170,10805805208),(181,169328347815977),(182,589330491430671611160809824443),(185,1315079681447624741),(186,8892389100502855819420),(196,1324087980348211239),(197,1324114368627277863),(198,66526561083412),(199,84632703417257186367586324),(202,64685132263725575643144350),(203,5172628539734807906794770336891055),(208,71939609667253416863654063),(209,4746613740603038102058592031440949),(212,129757137559733),(213,918833841128644764),(214,140753260732597),(215,463908148705927209),(219,84633441413123125353316372),(221,1531283802394238996),(224,72544109294885952004866184),(228,129207449116883),(229,855786745283059866),(230,129207381754012),(238,628943061087708304366296563838),(241,175926021562405),(243,66524413337636),(244,175929175818285),(246,21475344401),(248,8117526774615044030617),(251,213310087954441),(258,71939794188743398815129781),(259,175925887361063),(260,1153051261811777723),(274,589325654989379256912983703718),(277,11807249306751695396872),(278,1369121227842879528),(281,97318457409704),(282,131953275027628),(294,66498890031626628566835352),(296,126457461932231),(297,881445952104505549421138804742),(298,1153051812507123899),(301,824258248618221716),(303,140204444623063),(311,1153058409979224233),(329,5030532812734094794273749453684884),(334,16108044347),(338,66526158282781),(341,140753663385813),(344,995399983804268701),(351,1387141124380139545),(354,846777897163571371),(355,842274297536159913),(356,1153051812507115707),(361,140752186941621),(374,122106156644342787438133278),(383,990912328102305951),(385,8191340772507713486999),(387,10920756240955117699105),(389,1148521271623344298),(395,1878041731241902147),(398,3791251921785862436483225513303275568256565252),(403,11953868503918762827842),(407,1040455773703495846),(408,1148554810351902895),(411,1117025214377279707),(412,1612349146651025481),(418,12027664488512367419458),(419,12027736546106405347394),(428,170428262178854),(430,129758144315579),(436,129205368479898),(441,17047568570),(442,71335294344902343942168731),(443,190835487571285056911526413695719323296314889638133929),(445,130857387475119),(451,321051448387314723402536195965491982751750237139812356),(459,215509111078921),(462,210470662604424519480112185350),(464,16107839691),(465,129205368488123),(484,117661771563207),(494,5192893576766296567813323763294233),(495,14462675234789779685392),(497,1513254010252525640),(499,114912791199944),(500,131955422773452),(501,131955422773448),(513,569483248557709473859642834972),(528,1004422027741298887),(529,130306155331784),(531,140203907522741),(554,1071986469458731210),(558,8154447284909244899501),(559,8670969634171584471212),(573,1531273906789916740),(578,16108044474),(594,1540287703517159503),(610,8781708644858772160691),(615,71335294313368899676373157),(621,8117553797862075375769),(625,2089281327771039405301756061679620),(626,229255422705700),(631,11807285334449135616032),(633,255041944849009795357267329028),(634,175926021685273),(638,1071985918763294931),(639,124258908332213),(663,188023938146383),(666,66499000712086124095766683),(667,10331257661748231208982),(675,195720251088973),(679,1612358492499927119),(683,8191340774156578275486),(690,117572721930475793989894150),(694,14905469169396917846062),(698,3925059116399015538713784497876054966666313732),(701,132507192058014),(702,544982288719847449),(707,5172608730578448435384084707475642),(712,76773504971112083230613572),(713,112161730027669),(717,1585336893124976672),(718,9445881516151059235036),(719,851282596235452572),(723,210470662604424519479910858758),(724,1153061708313092311),(725,986405429537317021),(751,1153058407294771353),(758,128653061865505),(762,72846525383869030970310809),(766,187473980727337),(775,11438062289677324181563),(787,1765455589385273416),(788,3800452668132514504777),(789,1769950938648330244),(790,14499483139698522718212),(791,14794631044877875544068),(792,188186834760201105790816354310),(793,195720250826797),(794,15089787958356128956422),(795,84632629630279792017752086),(796,382846104527872041),(797,131405465313438),(798,2029326516585909895176),(799,3547457),(800,3449191),(803,3252489),(804,3318025),(805,1080990367828598855),(806,128657491050555),(807,14610163604140780027908),(808,14794640053176776130566),(809,14942204997467551956996),(810,70125113957525223174881433),(811,14351918195407746891782),(812,1582216129875072045039775274549252),(813,14610172612439680614406),(814,1819523525804507194),(815,1769983929903431738),(816,102266661855284),(817,3514711),(819,1148554810352271576),(820,3252501),(822,3186967),(824,8117540287063394943124),(827,193520355475481),(828,3449113),(829,25703579684),(830,3547417),(831,3186971),(832,3219739),(833,128654135222312),(835,3416379),(836,23891517517),(838,574474002033287802400930152614),(840,1603457396452466720),(843,112712626946228),(844,3449129),(845,3481897),(846,3547433),(847,130857656099035),(848,26297272802366881110859795),(849,3285297),(852,67103500542403733286764700),(853,3449141),(856,103916332368027),(857,855786745819873430),(859,3449143),(862,3547447),(863,3416411),(864,1076484569916891300),(865,8560262144282467025032),(866,3210116308882340356121),(867,22971214066318568870453252),(868,8855513644349823500479),(869,2629943),(870,1153061708111470767),(872,1153061708111732943),(873,3219821),(874,207264116482073),(875,25692219556204164505796614),(876,1477307135977652241),(877,2679109),(879,14647174204573161676866),(882,3449161),(883,3481929),(884,855786745484337306),(890,4058770141606545367113),(891,3449173),(892,8634076146023964197018),(893,136351925076075),(895,50583239729188),(897,3449175),(899,855784546662473897),(901,7969952822025031942296),(905,860289795624386711),(906,1585455091161882656),(907,423388948212391961),(909,3514721),(910,8043600154838470156311),(912,69520613784884556629188649),(913,3449189),(914,14832804012),(917,1076469725167837367),(919,1612349146650828841),(920,127558852591799),(922,572017632728244265),(923,103371644043211582743494740),(925,628930063954456742795341447322),(927,5192876282784385007777717465489577),(928,139650057699387),(930,1153043565163274450),(931,115461338890421),(934,59377654865961),(935,129757137559725),(939,122609909039255),(940,17047617770),(941,15503868085),(942,15772303541),(943,69520097636384093220847669),(944,108208232837426736717086790),(945,544968543817728020),(946,1153058408503091386),(948,68310950437828386891301030),(949,837761893560393765),(950,1245189),(951,130857655845051),(953,983045),(961,140203907703006),(963,70730646913600100204798038),(979,102266662019124),(981,8560329682882372378760),(983,130298302603337),(985,1144016572014460980),(987,7896017195047189905431),(989,8080529691030267969695),(991,1153061708514443471),(993,74961407666921880757280905),(995,128654940528692),(997,67103500542409780936261790),(999,128654940790836),(1001,119858848063540),(1003,8191322759759008489673),(1005,8117526774615043907737),(1019,990912329042010308),(1029,1062978719374221499),(1088,99141657449598617896943640),(1096,140753663516892),(1097,8080633281519486935193),(1098,1044962122311188649),(1099,108207052178267416849866790),(1100,14462598659850004201478),(1101,990912328639176863),(1102,2089281327771555914135819929124868),(1103,9408897944465281007823),(1104,15906726044),(1105,4058747617561094561865),(1106,5192928280499046461524916219601082),(1107,1148548762635296943),(1108,66527366266918),(1109,11073953900),(1110,126456320319590),(1111,66526762426438),(1112,140204444598462),(1113,140204444598494),(1114,3383607),(1115,3088695),(1116,66524614680614),(1117,1585336893997506640),(1118,188186834870841032338734891012),(1119,1751936540138848260),(1120,66526628192333),(1121,140204444467390),(1122,8781708649255677542556),(1123,130307900022971),(1124,14832853164),(1125,2810197),(1126,20669964333),(1127,1531274456545533971),(1128,129208120131762),(1129,1148550411030216862),(1130,140202699612334),(1131,169328347783188),(1132,28413151353713248679927833),(1133,1396172513494884393),(1134,186923151433801),(1135,1396163717401862169),(1136,3481957),(1137,25300926532),(1138,1148548761293119647),(1139,186926976696405),(1140,3481959),(1141,524947029663353472214327001147),(1142,981894675970039877),(1143,2089303614319446410256819423412228),(1144,633902377990606257510365479094),(1145,139650057068596),(1146,140203907727582),(1147,140203907596495),(1148,15503868082),(1149,131957302050973),(1150,8191345281054270775475),(1151,17181548747),(1152,855786745484402842),(1153,130305752391836),(1154,1148554810352320734),(1155,131404995747998),(1156,136904701427881),(1157,130857655943355),(1158,1148549312122773662),(1159,1121518367436087446),(1160,195718774595620),(1161,3383655),(1162,1121496924677259414),(1163,140203907711196),(1164,139653681676340),(1165,103366643761306),(1166,62641958567838163158256431786146971652),(1167,1612476689999913039),(1168,2433145),(1169,1148544913472209071),(1170,27985748036),(1171,20669964293),(1172,140752388317397),(1173,3088681),(1174,66196289538246061134823594),(1175,8120729636),(1176,5),(1177,119860459299015),(1178,66527836299334),(1179,3383679),(1180,119860995194939),(1181,3416405),(1182,8670956116224333275310),(1183,414377898519330841),(1184,1261055728110739476),(1185,140203907711164),(1186,3514709),(1187,140753260740789),(1188,66524010586132),(1189,127006345191574),(1190,102816485245076),(1191,66526628192324),(1192,3547445),(1193,66524480446500),(1194,986406529182982294),(1195,2548021),(1196,9445881516150119456951),(1197,22817710085),(1198,140203907670206),(1199,1058466323385409690),(1200,121504155738132),(1201,66527836299302),(1202,104466155479194),(1203,93700532715274969096372279),(1204,66524614721568),(1205,3088705),(1206,1053942376886517823),(1207,8670956115124821647538),(1208,8117540287063797637321),(1209,1153058409979502793),(1210,3514649),(1211,16175177884),(1212,3416421),(1213,3416373),(1214,2302073),(1215,382840057213919257),(1216,1153058408301519029),(1217,1153058409979633880),(1218,2891897),(1219,17181794485),(1220,77682892812696235988861086),(1221,1153061707843354831),(1222,1153061707843297487),(1223,1148521271623344282),(1224,2916357),(1225,139654620708923),(1226,1585317652476911696),(1227,1121523865061089461),(1228,382846104058011673),(1229,423388948212391965),(1230,153933305774088),(1231,1585317652476911648),(1232,8120606725),(1233,1612349146651091017),(1234,116560715669588),(1235,3383639),(1236,3984960624771434192937),(1237,1148554810352296158),(1238,227055460081734),(1239,93700274433818189739049015),(1240,50583239688228),(1241,77380440014875341092094105),(1242,8670969634171383144620),(1243,66526158290964),(1244,828762948696875158),(1245,51509674140279809521450803599419424772),(1246,15348808079693894058046),(1247,8191340772507713487006),(1248,124258908332215),(1249,9372067505057135509588),(1250,56498437496288963642952000015119286276),(1251,77380144830941916288123055),(1252,14832795845),(1253,140752119775435),(1254,132506722295983),(1255,1058449279075893402),(1256,140753663336636),(1257,999920078253891738),(1258,14228742341),(1259,59377587757097),(1260,119860996030548),(1261,59379802611785),(1262,1387155418501259289),(1263,1387155418031357977),(1264,1540287703718486089),(1265,9371999948312939389012),(1266,8121057348),(1267,195720318197833),(1268,1531274456545533977),(1269,2924887),(1270,8670969634170108092603),(1271,1153061708312797359),(1272,67103316034430050258829470),(1273,14315015698961427202052),(1274,170428262178838),(1275,1071985919098437788),(1276,75264155603631956639121576),(1277,1531270607113986073),(1278,23892697124),(1279,169328750534692),(1280,170430141227039),(1281,139654084345919),(1282,98966449619093),(1283,1441184320042999840),(1284,1441185969578876953),(1285,973113960970563035043134046212),(1286,67103500542409780936302778),(1287,175925551824927),(1288,7932955736241568293017),(1289,479174069297456984038149078075613345087492),(1290,3800421132487614603289),(1291,1261037034668236822),(1292,77380661380309477790277847),(1293,66498779337643690846027928),(1294,8523251547150365376681),(1295,1369127825113989160),(1296,70730351788228314702274719),(1297,479132860328849020822133563606677397225476),(1298,1396163717200535577),(1299,968391031027835033),(1300,122608030023835),(1301,8560226109437798056007),(1302,121510733455532),(1303,1071986469458690235),(1304,8121057316),(1305,1085498367852232874),(1306,1085494517682479270),(1307,1148550412171329694),(1308,1071983720075411639),(1309,2547993),(1310,195733739708461),(1311,117660227297366),(1312,15838453821),(1313,1612345296145539113),(1314,188025011888150),(1315,103371791689222865970217054),(1316,119860995547220),(1317,66526158331940),(1318,594275904210571140566650159157),(1319,8154442768665032409258),(1320,544992186069606473),(1321,140203907309743),(1322,124259512541362),(1323,1860038328989442073),(1324,15168323771),(1325,8892402629447102455964),(1326,66526762426390),(1327,1540282755446136857),(1328,414377898989232148),(1329,76774611649632624211099701),(1330,140753260478620),(1331,13691756725),(1332,66526628192276),(1333,1153038615817199803),(1334,3088727),(1335,15772303547),(1336,23623073809),(1337,66526762467353),(1338,23892697156),(1339,1153058408503091397),(1340,1153061706769293471),(1341,140753663393979),(1342,140203706269759),(1343,130857723322570),(1344,1153058408234393753),(1345,128657222451259),(1346,195720317935657),(1347,15385557452105359728676),(1348,614082641722238621718240624804),(1349,918837140670292132),(1350,17180762173),(1351,136901614280841),(1352,169328817643561),(1353,1085497268340605086),(1354,855787295844245658),(1355,633898146676455129764551188655),(1356,76774169053898736774381653),(1357,170434436251703),(1358,1148548761561784510),(1359,66524614721561),(1360,574473699433001613256558190728),(1361,193520221159449),(1362,495452590168531014),(1363,495452590168531017),(1364,51509674140279809521464314398301536260),(1365,1387249438556594212),(1366,66526628192329),(1367,140201558532283),(1368,999917878962200774),(1369,1153061708514156719),(1370,1860043277261791305),(1371,128657088274516),(1372,8043699253277631938715),(1373,4462657538736125023919662362206260),(1374,188573156950054),(1375,140203907670238),(1376,15168323767),(1377,1153061708111864030),(1378,128657491918932),(1379,104466155479210),(1380,84633441404112625550049302),(1381,15772303543),(1382,954862088324022309),(1383,6863004044820049281179),(1384,1121523864054464665),(1385,7822104082230603603991),(1386,193528878317600),(1387,104466222637223),(1388,116560313409685),(1389,93699573259368511960678462),(1390,170427993694255),(1391,140203907580091),(1392,170431751839791),(1393,11437481281888174194743),(1394,1058450378587521197),(1395,14295916630),(1396,121510330605755),(1397,128657088569428),(1398,9408825884671951364297),(1399,1062978720179642575),(1400,9445818463007429746864),(1401,9445818460807802511536),(1402,9371999941715869622344),(1403,8707921669111542030494),(1404,8523251548799699968169),(1405,128656686538949),(1406,131956362322120),(1407,140203907522747),(1408,13691756731),(1409,7859263338287885222045),(1410,1076484567702298788),(1411,10920801280799883427865),(1412,65893504672012993299824796),(1413,139652608213087),(1414,14631256191),(1415,169328750534697),(1416,1153061707843092655),(1417,981902378591313972),(1418,22817710157),(1419,17181671533),(1420,139652607492155),(1421,17047437371),(1422,195720250761257),(1423,1153058409375260825),(1424,23623090193),(1425,1153058409308299417),(1426,1153058407294886041),(1427,1153058408100192409),(1428,70125556787483129102762137),(1429,8560329705974331408550),(1430,995415378645057725),(1431,7932955736791659724953),(1432,1585318751585804361),(1433,8117535783464170193049),(1434,9445818464107209556049),(1435,116010624852116),(1436,76775386764217276029370554),(1437,999917329071923353),(1438,15385557452105359728681),(1439,129206442090654),(1440,1153058409375523029),(1441,32947139636540034250833924),(1442,170978017976361),(1443,14499559723433250127876),(1444,1085496718383702214),(1445,15906439365),(1446,128657827389637),(1447,855784546461147286),(1448,66524480446505),(1449,169330495365149),(1450,1387155418434150429),(1451,3568225412492302648415204982711438981571067908),(1452,175925820301343),(1454,544986138151395347),(1455,164710790219348615680687830494121207840772),(1456,462798143642073377909074563627525817286660),(1457,1153054011664597173),(1458,162730472669201),(1459,8523364151435908554902),(1460,8523364151435908800665),(1461,1153058408234410137),(1462,1144016572148334655),(1463,382840057146810393),(1464,66524413337641),(1465,8892402627248079429833),(1466,1477227411921223688),(1467,1387249437482852372),(1468,139650056806452),(1469,140753663393973),(1471,1121499673456427177),(1472,1540282755445858323),(1473,118478235595455469220659206),(1474,927840490963058740),(1475,544992183921860649),(1476,70428120337833205308014750),(1477,1333094629511577608),(1478,162731278016519),(1479,8781690634857772146863),(1480,193520355352608),(1481,70729982767761952366329962),(1482,99135717629538678218235929),(1483,76774169053898738519490645),(1484,1531274456545533981),(1485,186922681409565),(1486,128106796474565),(1487,9482693929058885583050),(1488,139652272644191),(1489,616560638564835967172504641687),(1490,8117535783464169840788),(1491,10256777031044749778965),(1492,990910129817329860),(1493,193520354959381),(1494,1540282755446284355),(1495,64684172933901218388451388),(1496,140753327792309),(1497,188180185631259202587132502020),(1498,13624737989),(1499,8117540287063797620936),(1500,175926021586969),(1501,15905792068),(1502,22951944199),(1503,162731278016529),(1504,1067457028019355804),(1505,1148548761762652315),(1506,66524480446484),(1507,544982288182976537),(1508,69521462848593783112138902),(1509,8892389116999288766630),(1510,1387141674135920659),(1511,170427993677846),(1512,140753663336629),(1513,100065961246871),(1514,1148544913002586302),(1515,1927017100693637863179502787624964),(1517,117579473290159396143366150),(1518,855786745484386458),(1519,8154307660125851435165),(1520,1531273906789720089),(1521,14631256171),(1522,1121518367436087494),(1523,139653681234011),(1524,136901614297225),(1525,1153061708111790263),(1526,7859159753297432559769),(1527,8523224525002509721750),(1528,860289795624386715),(1529,103372529342778942411227223),(1530,210470662272342588258800156676),(1531,1724175668055703886471264297074692),(1532,9187528014428490023111),(1533,1153061708111863998),(1534,187473041522720),(1535,1085498367852429514),(1536,1153058408234295449),(1537,66527701671977),(1538,8892389116449197318345),(1539,129207314866357),(1540,170432825581606),(1541,1062978720179380399),(1542,9445881516148173267102),(1543,8191322758109136625814),(1544,1144030867007455301),(1545,186922681638989),(1546,72845898041448137514959001),(1547,1540282755446136863),(1548,8781708649257691111597),(1549,56826586140753354088908871572736049156),(1550,990912328840544404),(1551,120410819035284),(1552,66526292525078),(1553,10330568541177865740313),(1554,1144045709810909342),(1555,8670825501388973662362),(1556,8781690628810659405990),(1557,66524614664221),(1558,1441321209710420013),(1559,9408686257138100986026),(1560,7748727313278246259106808762712119),(1561,1878047778824306755),(1562,106397868765997447428767776),(1563,170979897163798),(1564,855784546460942375),(1565,1261054628464893974),(1566,1148548761762881719),(1567,1148550411768807614),(1568,1148547112294277310),(1569,1441185969578876976),(1570,188022595969046),(1571,140203907596478),(1572,195730250375236),(1573,17047617595),(1574,8560118005452407636007),(1575,195717969240100),(1576,140754602934335),(1577,162730741145638),(1578,188022595969094),(1579,1540287703517159497),(1580,140203907727550),(1581,10330568524683647590420),(1582,188182603630526434778317717508),(1583,69824827285529),(1584,1148547113099509926),(1585,188022327468054),(1586,9445818463005819003055),(1587,131954080358574),(1588,119860593516741),(1589,64382716206256697879199880),(1590,27985281092),(1591,13221437548),(1592,8006846305223574782101),(1593,13909817926208595599396),(1594,1080995317913796767),(1595,113262516986039),(1596,7896039730096213573783),(1597,103915929665685),(1598,534850550088384564190698979476),(1599,193520355418141),(1600,8043739782374401204373),(1601,927841590474686518),(1602,7010591510958125162646),(1603,14906410396426378215456),(1604,7859159754946901352601),(1605,140203907334319),(1606,1121517267924459716),(1607,129757137698997),(1608,1148531167496429742),(1609,140201558532279),(1610,140753663074477),(1611,1153058409375260841),(1612,1153058409979240617),(1613,8855392002070645538869),(1614,1144046262788341919),(1615,129207314866354),(1616,130857387475110),(1617,131953475428411),(1618,140202699579566),(1619,70125519893996081396629640),(1620,69823657410009292986499225),(1621,8117535783462223683670),(1622,1080980472224120924),(1623,1148547113099706558),(1624,132507192090782),(1625,66498779337643686885818421),(1626,8634067138824910708890),(1627,1612347497383321638),(1628,1612347497383321641),(1629,117659959255191),(1630,1144019320927740062),(1631,51509674117993261889263134031764127748),(1632,881484939962188121212023078918),(1633,128655343738938),(1634,9408830389920309264538),(1635,17047617722),(1636,129757137699003),(1637,77682265618885333271175327),(1638,4685954936513512529990),(1639,71950185134221700277074390439453442067),(1640,1603413422967947372),(1641,15238064573655094460543),(1642,1144050660902011100),(1643,139653682085990),(1644,8855392017468908863556),(1645,7822239234750920949799),(1646,1117024661064188012),(1647,136905372688565),(1648,139654084608095),(1650,12618626906386405867542),(1651,13909898957461213659196),(1652,71335294317890093301924021),(1653,8855274923877523431486),(1654,96722551909212737309032510),(1655,15168323751),(1656,1071983720075509958),(1657,139653412601915),(1659,6936791021115222990996),(1660,102265185853589),(1661,1062978719843868847),(1663,990912328840503455),(1664,1049456374747553989),(1665,837768498012176421),(1667,2089303612203420357024252308881412),(1668,75263823593768775060996251),(1669,60453153980258383022432328),(1671,1144016572147818555),(1673,121508854186139),(1675,4381458567216062779299190237462664),(1676,14832853189),(1677,6936800029964349243545),(1680,139652204494907),(1681,76774611775747709710614620),(1682,1144016572014461054),(1684,42207857228854686786719678552132247725),(1685,72846488485888830205403332),(1686,128657222787167),(1687,131407344656581),(1689,1117024663211049028),(1691,1080992568865448047),(1692,128656485163167),(1693,103371644043204984465768502),(1695,999919527893991621),(1697,1071983718733234334),(1698,122608030015637),(1699,954863182198333499),(1700,67405510600343111440179366),(1701,103371644043204984734203962),(1702,614084758301793266685036757173),(1703,136355146842232),(1704,131953609662523),(1705,8117553796212875280533),(1706,69521425950599286816833686),(1708,129758144315565),(1709,1071986469458526366),(1710,13909124287743207489562),(1711,837769594772381754),(1712,950363987530563738),(1714,8523323606393536454814),(1716,126456320483430),(1718,66196547842207636906147996),(1719,8117553798411898257559),(1720,136355146301499),(1721,140203236311215),(1722,128653061480472),(1725,7785453845094555959446),(1726,1035927978377003071),(1728,1153061708514418895),(1730,999919528095088794),(1731,846777347407683748),(1732,963872583362273338),(1733,990912328102043799),(1734,8117540287063797244057),(1735,8191322758108935348379),(1738,1396172513293557801),(1740,75263454537274166670033052),(1741,414377899526103081),(1742,1035927976698961979),(1743,116560715833428),(1744,113811936993429),(1745,70730278001253668527489173),(1746,1080990368769048647),(1751,24025817095),(1752,1058458075168858268),(1756,1585318752055582791)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2108301 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x232453381fd0bf1 0x23ec3544b5b8916 0x1aa630e86190bee 0x26cc4788281006d) (w 0x1b241e986a916b6 0x337c0d688b30c32 0x26ce0118b390c3a 0x299c4d98d8711e1)) (q (w 0xf4c354848b16b6 0x22cc66f81ad0d92 0x2ce4011861d0c32 0x176c06d84489367) (w 0x36c2ea8d1681b7 0xbf438981330126 0x942ce848d1926 0x88c28b825f11ee))) (q (q (w 0x2ce4459861d0c32 0x21822cec9b30046 0x2c9416b8b7d99d6 0x18642ce89b30a46) (w 0x2f6659c80230c3a 0x211440f8ca31935 0x207c5a2860e9937 0x183e404884510fe)) (q (w 0x16764d9859d17b2 0x22cc2fb853108d9 0x228457b4b458c3a 0x2bde464848d0446) (w 0x11c42dc85bd0e7d 0x2bdc36483d31a26 0x146445982231192 0x8c30e861905f6)))) (q (q (q (w 0x7fc1bb855a8e7f 0x17ec2dc85bd0d2e 0x22cc39f87450bee 0x146428e85870c3a) (w 0x228c43043778046 0x11cc43f886d10aa 0x23c417e8139168a 0x147428c858706ee)) (q (w 0x1864111855d0b3a 0x8c59c88b30c3a 0x22846d143779366 0x274c2038111015a) (w 0x1d9424385cf0812 0x8e011837707de 0x2b641d88eb10b1 0x20ec3f1849d0e2d))) (q (q (w 0x1d0469287b3107a 0x161e473825886ef 0x2422cec28f0bb9 0x3554238473f8222) (w 0x10e40318139027a 0x5a4488474587e2 0x1ece0b48c4c8ecb 0x20143f6899910a1)) (q (w 0x3fc30d48a39036 0x23ae14785d891cf 0x106418c80151455 0x25d433183f90196) (w 0x289435a86bb1276 0x1d1200ac151013e 0x185430c8d810b02 0x1b442c587449367))))) (q (q (q (q (w 0x1d1630a88a50c32 0x35d2452cad310b1 0x1ede45287b716de 0x20a44078b6f0fc1) (w 0x28ae2f48ac893a7 0x1edc13386bb12ea 0x1b1441247b793a6 0x20ec41e88110fc6)) (q (w 0x2b442e47b78f6e 0x214c31c8806815b 0x1f1c15c85e913a7 0xc8c41c4ac9815a) (w 0x204441287fb035e 0x11140568ac91082 0x186416b87b7051e 0x8c30e85d70bb2))) (q (q (w 0x324c66f878304be 0x2b630e86191b02 0x1f9c50486cb11bd 0x1b2e4148859102a) (w 0xb5c5be828f0c1d 0x187405685d90c32 0x272435447b78046 0xf341be88b307a6)) (q (w 0x2b43a286c90892 0x17645f48b1f0bae 0x1edc17d89070046 0x2fac30e86191166) (w 0x23c2354c61d0f6e 0x2b435481ad0502 0x2b6011861d0bb2 0x21243f18c5f1049)))) (q (q (q (w 0x2b41b946a9907a 0x16dc57883e68e8b 0x25dc2fc81f90f6f 0x237e245848d1192) (w 0x1aa45bc85e514c5 0x237c4b982b708e6 0x22442a685f919be 0x11142eb46a98c46)) (q (w 0x188c44888df0d52 0x326458f83768d53 0x11cc46f89730d52 0x188c66f87451122) (w 0x156a1bbc0ad0046 0x44c16a4745874e 0x20a246fc7450bfe 0x23c642c87e7144a))) (q (q (w 0x331a4b9c28f15a1 0x94a056c0ad06ee 0xdde58a8a3d1686 0x311a4e4c5e910bd) (w 0x35c24acc61f12b2 0x1f341bb4a63815a 0x24ec4bc8bbd0bd2 0x25ec4938749134e)) (q (w 0x1dc54185c70e96 0x1d2c4bd824916a6 0x1f1c53182b90b8e 0x16046484a639392) (w 0x187c47b8615188e 0x158c0c384ec9507 0x247c4f986571593 0x2804568cb15147a)))))) (q (q (q (q (q (w 0x2124541882516a6 0x23a445a89a70bc2 0x1d244bc893b12f6 0x20442e3874b0ea2) (w 0x20ec3c8883d1086 0x1dd43da8841108e 0xdda531c0ad14c6 0x1dc2f287a30fb2)) (q (w 0x25ec493824916aa 0x171c3a589791276 0x34845bc85290572 0x2b453187831326) (w 0xb9c2b5860a95a7 0x28f40518b5e95e3 0x1dd4294837786ee 0xd0c57887910f6a))) (q (q (w 0x1c6c522841518fe 0x24ec4bd8937134e 0x1d2c3a4875312f2 0x204442485c7093a) (w 0x2104423883b107a 0x2b4531878315a6 0x27cc375838694c7 0x2c5451e839d0062)) (q (w 0x27fc1248b5500ee 0x298c056888a870f 0x16c02e8312873b 0xb740a589688dd7) (w 0xce0ff803294c7 0x1082212c4250ead 0x16e4360442187aa 0x1fde24387f68d83)))) (q (q (q (w 0x296a569c29b1a1d 0x10446554a5b89b2 0x1f5e1f687d695ef 0x2dfa51cc4d71471) (w 0x162c4534b1f8476 0x5d601c8174914f 0x2652244c48909b5 0x31f406f44db88ea)) (q (w 0x26561118c9081bf 0x30524cdc4811335 0x135c6784b398472 0x6862c781a0968b) (w 0x14d2002c0050d8d 0x1f6c55d4535890e 0x3ee55c80fa8d8f 0x2d5a0a4cb210291))) (q (q (w 0x29465f4ab983da 0x24ca55dc267014e 0x86c2a18cfb074e 0x12e4030850900c6) (w 0x13545fd898d0c2a 0x6822d4c5830b52 0x16c00241a185f2 0xe76121839c800b)) (q (w 0x94a5aac3ad07d1 0x351c3654b57919e 0x17dc38d8ad48d97 0x1d3458785450d5e) (w 0x5443658c990ffe 0x188c15c82430fce 0x145c22286668d97 0x188c28c88ea95ab))))) (q (q (q (q (w 0x17a4519885e91d7 0x28dc22b88c903e6 0x275c2a285f71286 0x125436588eb0ffe) (w 0x348425a84b30c46 0x2cd61138b348d97 0x16ba0d1c5e90345 0x15342b988c90462)) (q (w 0xae464c81a31122 0x2c3c3ee41a38c42 0x1a0a3eec2b913ba 0x17dc448854513ae) (w 0x2d7c58a8a1296bf 0x1c6c20a8b210686 0x1a9c35789a7128a 0xd5c0d18a138fba))) (q (q (w 0x68e31085170ee6 0x1fa464582d712fd 0x2ad43534b7f80c6 0x14643b987dd1426) (w 0x2dfc0d184490cce 0x12cc24a86210572 0x28dc2d941a3896a 0xf9c4bb894303f2)) (q (w 0x2d7c245848d1192 0xf9e25984b50c42 0x1f7642682b9175d 0x68c56a88eb07cd) (w 0xdca0d1c39d0d96 0x326428c83e78d52 0x68c12187410c46 0x145c59283e68347)))) (q (q (q (w 0x20e4191875e87cf 0x1b143f18ad511d6 0x322c16b82f9104a 0x1aa625984b500c6) (w 0x1c5c23988911985 0x1b2e41d88490c46 0x31223afc473162d 0xc8c3148a1392f2)) (q (w 0xf9c6a588390e02 0x188c35486cb0fc6 0x12540d1883d1076 0x147464b41a3873a) (w 0xf9c22485da87cf 0xae452646a9850a 0x326c3af89d68d97 0x1b2c35482431012))) (q (q (w 0xe740d184950c3a 0x25e466085f68d53 0x2784314870108e6 0x1a844cd85df10aa) (w 0x20cc3e88d510c1e 0x187415c82430f3e 0x18a450987008d43 0x1b2e42a832313c2)) (q (w 0x21b4350861d164a 0x68c43084950d52 0x1a860d18c4b073a 0x1aa658789571b29) (w 0x29c32fc65f1131 0x68c35088448ebf 0x18842c086168347 0x255e4f487f48d43))))))) (q (q (q (q (q (q (w 0x23ac56a87211009 0xbe441786c50fda 0x21fc42e86a105ae 0x12cc03188410572) (w 0x21046798869096a 0x16ba0d1c39d0346 0xdca211c5b50846 0x14742eb45af8a9a)) (q (w 0x1c8654b8c8a8b6b 0x160430f85e9110e 0xe744c9888b11aa 0x32120d1c1a3108e) (w 0x13cc20a439d8506 0x22d44d38a010fdb 0x284e17c86a093af 0x1a842c08a970f8d))) (q (q (w 0x12d43108cdf170a 0x2de23e3c0ad0966 0xa723e3c7c719be 0x1f1c30e881f035a) (w 0xa760d187c71896 0x21123d3c7a71045 0x68c14e881119be 0x23245b18916853b)) (q (w 0x95a3e3c61f192a 0x28ec62d491782f2 0x222a512c151144a 0xa740d188210f8e) (w 0x68e14e88471326 0x17e214ec6d7048d 0x122c2468b0112ee 0x68c36bc62314f6)))) (q (q (q (w 0x14742ce48218b82 0x8242fb459d888a 0x32b42ef87f08413 0x177c3d2499393d2) (w 0x233c2d386d90f52 0xfdc5bb49e993d2 0x2ef426f89e908e6 0x2e6c30e8a8509ba)) (q (w 0x1bdc35586e50e06 0x19f461146e58e46 0x177c37e88330fe2 0x264e656899307ce) (w 0x52c24f83e30995 0x32e450588990dde 0x1e0466c8325123e 0x2e6c40487d10f3e))) (q (q (w 0x244c4d3894512a2 0x2a1438f87270e52 0x1bbe4ed89931012 0x2934362849518a1) (w 0xf9c2ef88330fe2 0x1bd42ae88b287cf 0x18743658855092a 0xf9c3a688088d8b)) (q (w 0x11cc2fd82b70d8a 0x187443f88850dde 0xf9e43086e50e32 0x1bdc33c86ab1389) (w 0x20841f3886c8cf3 0x187410482c90a8a 0x208440f85c10346 0x1b161728aba87cf))))) (q (q (q (q (w 0x1fc2365c82110c1 0x215433c851d12e6 0x1f443c0870313c2 0xe2c6b74679834a) (w 0x25bc13a84451192 0x8f414285dd15ca 0x177628e82d71406 0x13d45c882c10291)) (q (w 0x15a42ce87f102a2 0x68c1ab85dd0c16 0x2bc43cf87810b82 0xf9c670887f111a) (w 0x7ac5d9459d9042 0x137448889fb06c2 0x1c144bc893b0dce 0x10541918b310e02))) (q (q (w 0x22142ce864b10aa 0x1b3c38c87670bc2 0x1e0444681a50cf2 0x33844cd887f0fa2) (w 0xd8641083e70d96 0x6c13b817f1715 0x20cc3228287047a 0x2543628a0b0fe2)) (q (w 0x29142a7831f00fa 0x19042708b1511ae 0x1a6435586b70e06 0x1f443c087230dee) (w 0x154c405427782de 0xb5c501823d12de 0x18b41cb8b8a8b3b 0x105458a89df09d2)))) (q (q (q (w 0x269c4a2869d12a2 0x1c7c39387290582 0xe5e0b78a850e9a 0x2d0c1cc839f1175) (w 0x1674305839703d2 0x1c643b385e1110a 0x223443f82770d9e 0x33844cd87d10f02)) (q (w 0x27844f5891084ef 0xd84404816f04ee 0x17040d1887f19c2 0x9de36583e71042) (w 0x13421b0cbbf0f51 0x178443543978296 0x208413b886c873f 0x5360a684cc84ef))) (q (q (w 0x9de4108277103d 0xf9e4148cdb1811 0x12d42cec2f70c31 0x19e61a084ea8bbb) (w 0x133a0fbc1f70195 0x3cc4508d991a52 0x8e41658ac70566 0x68c13b84cf83b6)) (q (w 0x6b234cc4d90b82 0x9dc34c81ad8c3a 0x182a34cc27719be 0x19ec24e869d9a6e) (w 0x5a40ac8ac705ae 0x6a42a288fb1b32 0x68c16586990472 0x366233dc2770b82)))))) (q (q (q (q (q (w 0x1aae24688c902f2 0xb2c355867b1119 0x17040d182770472 0x23ec5ad8d988cf7) (w 0xb2c30e85f90bf6 0x9dc33d86c58472 0x337c34c85c10346 0x1364267467b84ee)) (q (w 0x9dc2e081a319be 0xe7e33d8871073e 0x18846c085dd00c5 0x6b436243318662) (w 0x68c13b839f0662 0x90464f41ad8b82 0xb241044277835a 0xb2621c85b48413))) (q (q (w 0x70a198c0b31371 0x944234439f842e 0x5f2267c3f10852 0x2f4c23845b583fa) (w 0x1a662f0896c8cf7 0x30ec3f0469d8d3a 0xed458046c5901e 0x9dc3ac43b58bfe)) (q (w 0x34dc275887e84ef 0x223434e87670c82 0x1a765cb88648c83 0x33a213bc277198d) (w 0x137c27085450632 0xdfc1d483e88d97 0x94433d46e58702 0x19ee1f884290856)))) (q (q (q (w 0x1bbe0bf8169037d 0x11c237ac6231931 0x209a37bc3f11a12 0x214457a87fd0e6a) (w 0x16b410b82328e0b 0x1b5c13b47238b6e 0x115c0ba80628e4f 0x9dc31188911192)) (q (w 0x1c9c05684b1095a 0x1c9c1b94175835a 0x1f3432c417582ea 0x1bda13bc77f0f3a) (w 0xbcc364890707a6 0x22cc10486190bba 0x12bc05684af0c3a 0x175a056c1ad02ea))) (q (q (w 0x2b43108a191366 0x2b60d68175095e 0x178442f89d31039 0x82655388a2835b) (w 0x115e0ea8d6108d5 0x8cc0f781f90559 0x1b2654c886483df 0xab407981591b31)) (q (w 0x1bde1658239152a 0x147628e828f0ca9 0x195628183d70a09 0x1c9e1e983cf0a01) (w 0x1402394c3511211 0x29623a6c5050c76 0x2b222ec8c908ba 0xa1457c47298e52))))) (q (q (q (q (w 0x23f42aa85fe8ecf 0x11b2405c5bf136a 0x154c1c585ff06ea 0xdd640585bd12de) (w 0xadc6708a4d103d 0x85c6b282ad0a3a 0x140c2cb804f03aa 0xdd452c85bd0326)) (q (w 0x2b43b387290a26 0x85e05684d708ba 0x21845c985e1172d 0x350c0ae87ba8a3b) (w 0x2b1c2da47298a12 0x7543608467076a 0xcb4394859708ae 0xfac52c85bd06a2))) (q (q (w 0xfae0568375042e 0x140c0ce815d1259 0xb34563817c833b 0x165c0ea86c1055a) (w 0x144452c85bd033a 0x85c056837507d6 0x173c06e851c842f 0x135c22e821686eb)) (q (w 0x16143b74217815a 0xb2c0d6888c87d7 0xfac32a8ad7056e 0x115e05682171212) (w 0x252c13983d31745 0x1a72233c19f1472 0x17dc2e780dd035a 0x54c04983db075a)))) (q (q (q (w 0xadc58082cf0712 0x2424012850915ae 0x90423380bf08ae 0x85c02880ad07d6) (w 0xb34154876887b7 0x16d41ba85fa8b6b 0x11b40798ad902a6 0x941ed84f907a6)) (q (w 0x119c05f84571212 0x14405683eb0482 0x203205fc6f7042e 0x219442b88230c72) (w 0x64c56b82b7035a 0x39428e41ad8caa 0x16d42fd85cf0ba2 0x6b428984fb004a))) (q (q (w 0x14447d815315b2 0xf3c1da846d0dee 0x90419680bf0792 0x1174056821707d6) (w 0x2142c28758817f 0x14c02880bf0a22 0x2b426b8217015a 0x3961f88134817f)) (q (w 0x50a05fc0ad017e 0x2fa05dc0bb02aa 0x3cc45040bf8dae 0x7240ed85ff0566) (w 0x23e43ac824113da 0x2fe05680bf0482 0x1d3403089070a05 0x5560e782b28287)))))))) (q (q (q (q (q (q (q (w 0x90424588c91602 0x1b5c05f41ad88da 0x74c2a8853c817f 0xdd64ab8864842f) (w 0x16f4231819f0e75 0xcbc677805300a2 0xdea0cfc0bf015a 0x50c111851106a2)) (q (w 0xf2603181d5056a 0x1ca21edc41510d9 0xda42cb819d17f2 0x118c1e4804f0282) (w 0x67c12088f914aa 0x140205fc0bf015a 0x2fa0cfc3d507b2 0x56415940bf8dae))) (q (q (w 0x2b426b80be8793 0x2fc2c688b2817f 0x248a1f5c063015a 0x2b41f5845785ea) (w 0x163c0ce43eb817e 0x135c1208063155e 0xfac25980ad033b 0xd446b9445d817e)) (q (w 0x1174288846780c6 0x2b41f584af0966 0x18742ee43eb817e 0x20ca1f5c0bf07d6) (w 0xd443a6445d84ca 0x29dc63d840c89f3 0xfbc24382d30bf6 0x110c53b87f689f7)))) (q (q (q (w 0x184c51044fb89f6 0x2854404451d85fa 0xb1a2a8c7f11066 0x148c2ec428b8516) (w 0x18ec1cf42c78522 0x28b4126439f80c6 0x1b92126c3ef1b0a 0x187427d452386aa)) (q (w 0x2ee07a80ba89f7 0xc3a2c2c58d11cd 0x12d427c4597829e 0xfbc53744f98966) (w 0x173e25a84668b6b 0x135c39346398966 0x4d61f781348d83 0x1172360c6c108d1))) (q (q (w 0x187c155445d9aa2 0x14401e83908daf 0x283430d46f791be 0x2afc37b85568e53) (w 0xfbc2348bb508d6 0x11a45da8d4d0def 0x13ec31c813507de 0x65c3a64639890e)) (q (w 0x135446a84fb06a2 0x65e25984b50c72 0x8645fd85a50a79 0x13541a88c6100c2) (w 0x23540cb84f90b06 0x18e426a84b3096a 0x32bc2438a0c80c3 0xfbc03081979a7e))))) (q (q (q (q (w 0x1ca2030c639026a 0x363c5c444f9895e 0x2ed409a84f909ee 0x12bc1f7846908d6) (w 0x1b0209ac48700c2 0xfbc4728063090e 0x67227cc4af08ae 0x1634243846b01ea)) (q (w 0x4d425783ef09f2 0x8ec37b413580c2 0x12bc09a84d714aa 0x18a09ac48700c2) (w 0x12bc22b816d11ca 0x65a0b6c58309aa 0x184257816d07de 0xfbc52c4061826a))) (q (q (w 0x5b62598aae826b 0xab20cbca6b0bf5 0x207c12482b702ca 0x16ec2e1874b12f6) (w 0x3074037888b1a9a 0x13ec0b684af07de 0x5c43174165826a 0x113406080830cd6)) (q (w 0x1bc5c081030812 0x26844a98313178a 0x18fc40f886d0db2 0x1d243aa86e7134e) (w 0x8942e182270ea2 0x2b1c535860d1116 0x12cc24a83ef07ea 0x5841958393095e)))) (q (q (q (w 0x5940ea82ad056e 0x5b409a85bb11aa 0x20e24384fb00c2 0x207c081c2b91965) (w 0x4d66a6888b108a 0x4d20b2c1ff0e89 0x20c25784fb07de 0x1ac40808a2882db)) (q (w 0x7fe47d8bc0833b 0x5b40cec19d1969 0x20e2438083096a 0x18c0ea8aaf0559) (w 0x1b5c041416d8482 0x8966d284ea8107 0x23a443f861b0aba 0x10dc17a85c30ea2))) (q (q (w 0xbd40ea8ac7011e 0x307c3fb87cb0222 0x2bec027846b00c2 0x14c1f7808308d2) (w 0x240c2ff408f8dae 0xe2403141118552 0x3372154c2ad1602 0x58406c80d70382)) (q (w 0x307c3fb851f140a 0x17fc5a585451a9a 0x44415482a30b7e 0x18407980f50482) (w 0x23c1f7846b08d2 0x4d20b0c08309f6 0x20c2348161176a 0x155a09ac4fb07de)))))) (q (q (q (q (q (w 0x2f4c1e98c3d176a 0x10c421b813700c6 0x9442358135099e 0x1841f7808308d2) (w 0x23e24386d7011e 0x2b1c6978a05183d 0x3cc0888c3d05e6 0xfbc243846908d6)) (q (w 0x24a430f888a8223 0x20e047808309f6 0x215443f8a5110d9 0x1860308495095e) (w 0x222a047c27f04e9 0x18636b84fb00c2 0x4d61f78d3f0aad 0x58624385550e9d))) (q (q (w 0x946041806108be 0xadc5da8cb3103d 0x4d407888a10bfe 0xfbc243846b08d2) (w 0x20f209ac0610106 0x281460e42a99346 0x4d2189c3ef08d6 0xe34485413584a2)) (q (w 0x4d21c4c58904a3 0x1e0c04183ef0eba 0x20e209ac08300c2 0x4d444542a98552) (w 0x20c030878309f6 0xe9c29a846e80c3 0x5b2041c3ef0652 0x18404181359602)))) (q (q (q (w 0x1f82041c4b50966 0x754563445f933a 0x203a041c2f50106 0x133e40b87df1282) (w 0xb3416783291ad9 0x1840d485ff1602 0x31c460e40838106 0x18a27cc3ef080e)) (q (w 0x20e25a84b30106 0x183601d832909f1 0xdf6290802106f9 0x307427c811b0201) (w 0x12d40ce810180c2 0xe5426446398106 0x25d40db439b8736 0x1bc0dbc5cd0ea6))) (q (q (w 0x8dc5a7466b8fb6 0x12bc3ab8c1d0cd6 0xb4c30887db0106 0x6741f780610c72) (w 0x972041c083096a 0x20c031419d9156 0x20e24384b50966 0x72c3a28c7b0bfd)) (q (w 0x307c29a844108de 0xbd403083ef0fee 0x13ec6a742d391aa 0xb4e243808305a6) (w 0x1bec25a84b30269 0xca427d8083110e 0xb4e169813580c2 0x20d462d8a570ce9))))) (q (q (q (q (w 0x2b1c10c827b02a2 0xbd4257886f092a 0x1fcc11c84fb11aa 0x12bc03088930eae) (w 0x1bec27d8c1d00de 0xb4c04184fb110e 0x23ec07b4083890e 0x4d40414219991e)) (q (w 0x4d604f80c88107 0x31c41980950d65 0x5443a9897518b6 0xb4e43687f10b8e) (w 0x18345808bbb0bfd 0x11ac07984f90632 0x121c04183ef00c2 0xbdc07a8bdc89f3))) (q (q (w 0x18361a08aba8a6b 0x13e4308c4fb1115 0x21b409a87f089f3 0x1a2c324801d08be) (w 0x6944ba8a3102e6 0x17340ef8a890ea6 0x15143a281fd00de 0x2ea460f811108d2)) (q (w 0xd5c24382cb0352 0x224c1f782390486 0x13ec04184f900c2 0x4d60ea8c2e8223) (w 0xc642438bbb0351 0x44630884f90222 0x5ce1f781f10625 0x1be20eacc751785)))) (q (q (q (w 0x121c08041f1879e 0x14401c80f68203 0x11ac2348afb11be 0x44404183ef090e) (w 0x8dc0db41018202 0x2ea444984d70b7e 0x121c60f806f00c2 0x11ac2ab81d507de)) (q (w 0x44404183ef090e 0x34e410c41b78202 0xfbc243846b08d2 0x20c08881010652) (w 0x4446a78061036e 0x40c267408389f6 0x170c3a98975031e 0x21bc51287f28203))) (q (q (w 0x2b2c0808847106a 0x2284647410180de 0x354c1c581010b56 0x1fdc60f84410b6a) (w 0x18427d83ef090e 0x182080c4af0106 0xfbc3ae810102e6 0xa540de41018106)) (q (w 0x40624381008207 0x122445089890bed 0x18404184b50966 0x2eec6ad4111890e) (w 0x6de63689bc831f 0x20d46ad82d90a8a 0x63e18c818f108e 0x63c0eac58b00c5))))))) (q (q (q (q (q (q (w 0xfbc2da81111596 0x20c08084b50966 0x350a088c4fb095e 0x227c67f8143173a) (w 0x121c65784d50b06 0x184194808307de 0xfc0b080f6831f 0x2b2c53e81b681ef)) (q (w 0x17fc2a285310866 0xe42448113049a 0xc6404184fb01ee 0x11ac08080610652) (w 0xfbc088848708d2 0x1bc5e2888a81ef 0x121c23580990d8e 0x6f4307409987de))) (q (q (w 0x16fc0af8099052a 0x17fc15b81f903f6 0xfc45084d91596 0x3dc07a80f10046) (w 0x20c1f7848708d6 0x404088818f0652 0x1d2a030c4fb00c2 0xfbc3ae4099924a)) (q (w 0x1eb2030c0610106 0x8fc13d408386c2 0x3de17c819b01e3 0x4062bc850d0a0d) (w 0x6fa088c50d066d 0xbdc30d415f803e 0x63e0f8847082c3 0x1820cdc01f18d5)))) (q (q (q (w 0x13943a540618dae 0x12cc25785ce836f 0xed423289008433 0x16ec0b685f1065a) (w 0x185c57e8061096a 0x2402126c4b305ea 0x72a189c5bd08c6 0x29620e5c8c908b2)) (q (w 0xbd40e58313049a 0x1d4447482248397 0x163c44585c310fe 0x72e25781cb0aba) (w 0x7fe2fd81ff0bed 0x170c3a489a7148d 0x12540e582190346 0x23e20e5c061095e))) (q (q (w 0xbd412082258626 0x235c1fb892e849b 0x17a4422431382de 0x9361268484865b) (w 0x20241ce8a011065 0x27cc18987f10cae 0x18cc2ba8149012a 0x2e6c58a8417123e)) (q (w 0x221440f887f07b6 0x21843cf878110da 0x24ec4bc820305ea 0x1d44474874b12f6) (w 0x2c843a489a7116a 0x5262e187530e36 0x272441d4361890a 0xed660984c8873b))))) (q (q (q (q (w 0xd5c030849506c1 0x222c257824d0396 0xbd411c82248397 0x9360e5832d044b) (w 0x21ac20a833306f5 0x170c3a489a7049a 0x9362c784af092a 0x9340e582251a9d)) (q (w 0x269c3258414844b 0x5b2126c5c30e92 0xcb425a84b30596 0x29c683416d8396) (w 0x112c01086e486c3 0x9d4383827f0a42 0xd84418823705f2 0xccc04a816d10fa))) (q (q (w 0x21844ad8415082e 0x72c10184b3049a 0x1d244d3874b1276 0x170c3a9871b1642) (w 0x18424a8225095e 0x5b644584af10da 0x12120e5c3eb0739 0x5b60b6806107d6)) (q (w 0x20ec40a8b710ffd 0x340c525422590c6 0x1f7440b43619072 0x211c457883c86f7) (w 0x86408889cc88b3 0x294c0b6411182da 0x108c10a8c8a8433 0xcdc2c084b30c3e)))) (q (q (q (w 0xe5a22fc16d0222 0x18b4378889907c6 0x31fc2a386330062 0x256c4bc82030cc2) (w 0x10541a18bbd1276 0x1c6c59088ad134e 0xd5c3a587490ea6 0x8643e3839d08be)) (q (w 0x18424a816d0222 0x105c05289d6873b 0x1dfc3e6887d1062 0x171c3a4839d134e) (w 0x80c24a861f13de 0x8640d1816d0b02 0xe7608884af00c2 0x27fc132822f0ddd))) (q (q (w 0x25ec45a8683003e 0x1d2c3a48b870fd2 0xae42e382d9178e 0x1f1c4f788171056) (w 0x20f443485810c3e 0x68c1ce806110b2 0x44419b845f0432 0x4460b684af00c2)) (q (w 0x141c211836b138d 0x142c10f82151306 0x44405686a10c42 0x12cc030816d0b02) (w 0x2e3c0bf845c8223 0x21141ed833318c2 0x12543a488b5134e 0x1354257858b114e)))))) (q (q (q (q (q (w 0x5b644585c30222 0x8662c5861f0e41 0x1fb20b6c11102da 0x269c13380a5014e) (w 0x351c2e68749116a 0x8be3de87791052 0x105420b83430ebd 0x1e44420883d104a)) (q (w 0x1d244d383da866f 0x44445381a30b86 0xe760308495095e 0x20cc6a883430c19) (w 0x22d43c0886d10fe 0x1d4c38d8b21066e 0x68c2e18749134e 0x80c0888529114e))) (q (q (w 0x18040308495095e 0x3da19bc39d08a2 0x1d244d38417012a 0x12bc0d1886d0b86) (w 0xcdc0308495114e 0x44410c816d0222 0x2164117883a81ef 0x50c5fc8c6082db)) (q (w 0x12d425984af043e 0x50e03080ad09aa 0x2b40a1861d17f5 0x18c08880f700c2) (w 0x218207bc4b3096a 0x3dc55f811180c2 0x1d4c2e1888a8287 0x142419984150cc6)))) (q (q (q (w 0x248c10f858f09ae 0xc7210cc0f7157e 0x9940c5822b168e 0x196c34986470036) (w 0x4140f680471132 0x24ec00780a5013e 0x22d43a8869b0e96 0x170c3aa863f0e92)) (q (w 0xd5c61089311066 0x135c28484670666 0xb5c2738203009e 0x10442c7821f05f2) (w 0x11fc18e422b80a6 0x171c3a5893b005e 0xc340f0829e805f 0xbc4f941e18576))) (q (q (w 0x1a14075884503c2 0x4140f686510cae 0x269c31f895b177a 0x1d243aa893b0d0e) (w 0x126c24f85c70e96 0x126c24f822a805f 0x50c55f82191116 0x306a075c0f71246)) (q (w 0x329a0a1c3410686 0x19e44dd41e18742 0x1d443a488e9116a 0x160447a42198b9a) (w 0x44607b81110457 0x104412683570291 0x18cc5cd86588293 0x21f440d849f0936))))) (q (q (q (q (w 0x9365cd8ad0845f 0x186a15dc833103e 0xc7617a82f981ee 0x1f2443e8547045d) (w 0x127c3e882ba845f 0x269c5de822f12f6 0x25e449d895b0e92 0x170c3a888e90e96)) (q (w 0x1484372864a8577 0x2e40ca80d501a2 0xaec11e804b04f6 0x8bc2758333110a) (w 0x18ec10e8ac70292 0x256c5de831d0aba 0x25e449d88e9134e 0x170c3a587510e92))) (q (q (w 0x184101804f00a6 0xbd4453841101d6 0xb2c09a40b98222 0x2e444541358472) (w 0x9cc63c827a8173 0x2e42424149846e 0x26ec000802e832b 0x1052000c49b05b2)) (q (w 0x20cc1ac80010286 0x1d43e8887f108a 0x256c5de81950b16 0x1d2449d88b5134e) (w 0x3dc22885c30e96 0x18405c81a30406 0x8ac08880eb0822 0x127c60b40b981ee)))) (q (q (q (w 0x3084274826881d7 0x115c115887e8223 0x8ac436414381ee 0x20220cac0f70172) (w 0x34c06a872f073e 0x27c405b88330a3e 0x13ac19980670852 0x3dc1f88457009e)) (q (w 0xbd454e855d00a6 0x171c3a888e9032a 0x50e0a180f70456 0x25d443680b30a6d) (w 0x9ec04a85c70ea6 0x50c61e823d0c76 0x14c03081350456 0xbd407b80b9009e))) (q (q (w 0x33420a1c485026b 0xd342e1874b12f2 0x142429e854510da 0x248c26a821f0436) (w 0x50c2c580b900c2 0x2e7a05cc0f70456 0x1f0c1bc42038a66 0x7864ea83a103c2)) (q (w 0x5a40bd88c90d95 0x70c0df829502f7 0xd4c21d836b06de 0x99c04a80670856) (w 0x1d243ff8979116a 0x20a42e58b870e96 0xfc4030802310ba 0x6fc0bd8cea8387))))))))) (q (q (q (q (q (q (q (q (w 0xd4c1b7836b0876 0x99c04a80670856 0x1d244048979116a 0x20cc2e18b870e96) (w 0x87c10a81c310fe 0x6541f88a9d05ae 0x162c03a80b90046 0x14c07b822b0286)) (q (w 0x8ac4454075826a 0x22ca03ac07501ee 0x18403a80ad0b1e 0x1634031407581ee) (w 0x2e407a86f88173 0x3dc30d858d00ea 0x191406288be826b 0x5c43738b4713e6))) (q (q (w 0x1d44699810900ee 0x170c1918bc512a6 0x21b44458855103e 0x21843e8879f0f02) (w 0x2ec29380c1034a 0xadc16783930a0a 0xad4157839102ba 0x18c07a81ad12ca)) (q (w 0x16e455f806100ea 0x163409a83510b7a 0x207a062c0f70c36 0x50e445880916a2) (w 0x57c0a1417b8a2a 0xadc16780bb02f6 0xabc11a815902ba 0x3d429a8965056a)))) (q (q (q (w 0x186c55f80750172 0x31409a85bd01ee 0x2ee19189b68173 0x18c26b81930ca9) (w 0x4d6037894c818b 0xc8c52589b702d2 0x5ee44588550287 0x1b9c263800506c9)) (q (w 0x9143a8847f12d2 0x34cc4db816f02e2 0x207c1918a4b0b8e 0x2afc430888b10aa) (w 0x18405c82d701ee 0x140bd8860800b 0x1607b8abf00c2 0x31603a85150189))) (q (q (w 0x137a042c4d70109 0x8a4186417b83c6 0x28c20cacab9017a 0x6542a481ad83c6) (w 0xc4c0c08a22832b 0x22d44bd863304ca 0x151c3a9871b0e92 0x6542e2874b12f2)) (q (w 0x24ec31f8547020a 0xedc3a5875512f2 0x20cc4048aaf0b8a 0x1e7c3c0888b110a) (w 0xd5c14d80c50fa2 0xb5c17b800510c2 0x18407b8abf0172 0x1fc403e82d2800b))))) (q (q (q (q (w 0x2bc430888b103e 0x259415a815d1296 0x8f42c6806301ea 0x1d40028c3d05e6) (w 0x1607b8abf00c2 0x4c0078c210f2d 0x3162f488248173 0x318a0cac49b0829)) (q (w 0x6fe32b88bf014a 0x4c00784190f2d 0x8dc057808e8387 0x78e03d83fa811f) (w 0x3dc55f80050909 0x61c1708264800b 0x6561a181948437 0x269462388f7155d))) (q (q (w 0x8a607b806110c2 0x8ae30f85dd11a5 0x13cc278422f90fe 0x23ba11ac0a512b6) (w 0x14b411a84e91866 0x22d43a888e90222 0x3ac3a5893b12b6 0x171c3a489a7032a)) (q (w 0x4462ae88f50fa2 0xd211acb9b199d 0x8e4165896502ee 0x99c16b8235103e) (w 0x2264477889d0d02 0xa6c22887d11012 0x7b455d40359276 0x1cbc01a8c4705ae)))) (q (q (q (w 0x18408884ed0cf2 0x18fc45a875111d2 0x1d2c49d895b0eaa 0x1d244d3819501d6) (w 0x1d444748ac90b8e 0x1d244d381c30b8e 0x1411782290b8e 0x320a01ac0f700ea)) (q (w 0x20cc30f85dd11ee 0xd603a80f7006a 0x17a43da824d1021 0x70c075832d0f8e) (w 0x25ec47489a712b6 0x1d443a489791276 0x8a445685c70e96 0xd60028035018a))) (q (q (w 0xd4436822b147d 0x19201ac07501ee 0x114414d8b15147a 0x25e43e6877f0c02) (w 0x1d2c49d8b9b12f6 0x217c3e3881d0b8e 0x61c1bb406580c2 0x194421835913ea)) (q (w 0x22d44d38b9b032a 0x1d244bc893b12f6 0x1f1c2e3881d0e96 0x21ac418888510fa) (w 0x217c3bf879d0f9a 0xd60028061006a 0x68c032c22b1115 0x1d407b8061006a)))))) (q (q (q (q (q (w 0x5740a44035800a 0x165403540c5958e 0x21f411788ac8223 0x32420a4c07501ee) (w 0x8a662381a391ee 0x1d40888c91188d 0x14841c0411181ee 0x14dc14180d101aa)) (q (w 0x5fc025827b012a 0x1844d184ed10aa 0x23a44ba823d05e6 0x3142e387510ea6) (w 0xbcc2ae83d7079a 0x23dc0288149187a 0xd407b80050222 0x361c63381bc818b))) (q (q (w 0x34613e81770322 0x44447b80c50909 0x16002803501ee 0x3dc002822910d9) (w 0x222a002c03500ea 0x1401a80f712b2 0x6fc0528bce800b 0xd632789f30006)) (q (w 0x1d40b0825100c5 0x2abc49e40c581ee 0x1403a80c50b12 0x78418d884a818b) (w 0xb8432f4111862e 0x420a414985b2 0x99410c818709d2 0x24ec4ad88b50292)))) (q (q (q (w 0x1d244d381950e96 0x13f410240018b86 0x93c04388d11142 0x145406e80e3044a) (w 0x140c1a8836d06e2 0x23c41ac817f0a12 0x20ec2e38749116a 0x1c4c26a80611052)) (q (w 0x11c2071c2fd0266 0x23ba0b0c2ff09fa 0x5b4279849b0222 0x99c56d8187014a) (w 0x1d2c3a488b506b2 0x8c1aa885d0b9a 0x1ef441d882901c6 0xb5c3c180610ef2))) (q (q (w 0x2fc40b083850246 0xbe403a80c505fa 0x2022071c0f7000a 0x105428a802f0302) (w 0x294284833306a2 0x21141ac826702fe 0x135407b878308a2 0x171c3a489a7116a)) (q (w 0x171c3a488b512ce 0xb5c3c1883309aa 0x38c07b82f9018a 0x443f402f800a) (w 0x14a40f688450003 0x18fc05c812305ae 0x1d417e85c30eaa 0x31400280f70f06))))) (q (q (q (q (w 0x1e0c41984510c02 0x38c01780f7000a 0xd0c10c402f85f2 0x20ec414885d09d6) (w 0x15743bc87bd0f2a 0x170c3a888e90b06 0x52455440e380c2 0x1ed442081950cf2)) (q (w 0x3ac45a875111d2 0x4462e18749134e 0x18fc16c81ed0001 0x1d244d380eb0eaa) (w 0x1d2c49d895b0222 0x180422888330b86 0x38c05c855d0a52 0x1e0c0178583018a))) (q (q (w 0x32ba000c00501ee 0x3dc035402f9922 0x38e22d8c8e80d7 0x1d4017878310fd) (w 0x1d4031411181ee 0x1b0c13e80208293 0x362a0b0c2a90c6e 0x1d720b6c3030392)) (q (w 0x5a44ff881301c6 0x14c44ea816706f2 0x5b41d0838b0a72 0x2bc26c844b02c2) (w 0x5fc13d8273012a 0x1e0c03089a309da 0xd540a4823f0aba 0x31403580230222)))) (q (q (q (w 0x25d43a888e912f6 0xbc2e1874b0ea6 0x1407b80750002 0x2052000c0011926) (w 0x21b2017c83b03ce 0x400280f70f06 0x205450487e68003 0x2be15c829e80d7)) (q (w 0x106404a80df16f9 0x111c2e18749134e 0x33e408783330696 0x5646628a39159e) (w 0x2bbc2a188a10bde 0xb5c028878309aa 0x186c07f8615047e 0x162407b80c5071a))) (q (q (w 0x38e03080050002 0x9c400f844701bd 0x6f40e2806f028a 0xa0c124830f044e) (w 0x1ac15c8c4302d2 0xb5c40a8225005e 0x1d5431f874b12f6 0x3312017c83b0b86)) (q (w 0x150c4648159159e 0xe342c480511832 0x43e0ac825c81bf 0x11c429f85f319f2) (w 0x37c2dc8203113e 0x3fc30a823f00a2 0x37e2c4838d0c36 0x172415c80e71ab9))))))) (q (q (q (q (q (q (w 0x20f440b81c7198a 0x2bbc07185430bde 0x186c30a82d709aa 0x406f8589071a) (w 0x38e07b8005018a 0x1f4440f8ca3070d 0x1e0c294845110fe 0x25e43a980f701be)) (q (w 0x269c3a888e912f6 0x1d2c49d895b0e92 0x3dc3c188450b86 0x8c017886d0172) (w 0x3fc3c1806101c6 0x406f85890c36 0x607b8005018a 0x24ec4bd829d07f1))) (q (q (w 0x3163c1888a805f 0x600280f70002 0x17143a989750a6d 0x2c404a806112ca) (w 0xfc423881f112aa 0x4623806301ea 0x1655780f700ea 0xb34071caaf0745)) (q (w 0x1212088c3f1136a 0x1607b8c47000a 0x4f409c818f00cd 0x18c002816187e2) (w 0x1607b800100ea 0x16a20b3c8dd10a9 0x18c65785831996 0x1d4000800507e2)))) (q (q (q (w 0x6061a9816d81ee 0x33b20c7c9351081 0x63e0c789351b3a 0x63a0dec0b1181d) (w 0x301c2e287550c7e 0x18c1998181037a 0x157403a811107e2 0x1407b8001153a)) (q (w 0x351c035418182da 0x1ac4fa86c480d7 0x22d44ba863f0c6e 0x17143a487530eaa) (w 0x255404a80b1180e 0x1d408880630302 0x1407b80610002 0xccc49a887e80d7))) (q (q (w 0x18c03580b500ce 0x5b454e855d0f06 0x3dc03a8001000a 0x1434f889a80d7) (w 0x41f8806300d6 0x301c0c7418180ea 0x1d5431f81810aba 0x6f419982fb0b8a)) (q (w 0x5b409e806706a6 0x18c002811100d6 0x3dc00083f100ea 0x140728584800b) (w 0x3282035c00101ee 0x1634033806b04e2 0x140008bd5069e 0x3540e0880880d7))))) (q (q (q (q (w 0x10a4397817f01a6 0xf5c43f84ed00ce 0xfc403a8a9d0aba 0x170c3a888e90a3e) (w 0x407b88f700d6 0x11cc0b340d3800a 0x23dc1f883cf08d2 0x2a6c03340d581ee)) (q (w 0x218406982d701aa 0x1d2c3a4893b116a 0x23dc03088330b86 0x34e07b80050002) (w 0x4069843b15d9 0x113c33d40d3800a 0xd244f840d580c2 0xfc407b80d301aa))) (q (q (w 0x1ac00280510002 0x17cc0e7830a81a7 0x18641e984691192 0x41f882f3187a) (w 0x35607b80d3000a 0x1d4c4ba8a2b0c6d 0x113c1be85c301a2 0x19c21480950166)) (q (w 0x26fc1e783c713aa 0x1ac06980d50046 0x23dc02883f100ea 0x184002800101ee) (w 0x2114057881e8047 0x71c2e1874b0d0e 0x17bc16b80df0a7e 0x227c620838901ce)))) (q (q (q (w 0x16241c686d112be 0x3dc47b83f10046 0x192000c0050002 0x1bec000807501ee) (w 0x3dc0628001110e 0x30dc47840018002 0x216441d8829114a 0x17a400a886a800b)) (q (w 0x59417f40159aea 0x11cc011c5f70bf6 0x2afc4228833002a 0xd44591800506d6) (w 0xbec27b85d71316 0x22cc2c1890d02c2 0x3dc30e8619015a 0x18400083eb0666))) (q (q (w 0x18744c58148800b 0x18400080ad01ee 0xfac03a851c802b 0x2b445985831316) (w 0x186400a82fb00c2 0x19607b80010c3a 0xc8c45f88cf1025 0x70c08289f3063e)) (q (w 0x256c58a83f90106 0x24ec34d86630d9e 0x1ad435c86bb0d6e 0x14140bf883306b2) (w 0x36c14880dd0baa 0x232424681df0126 0x4cc09e82d703fe 0xfac42280250b72)))))) (q (q (q (q (q (w 0x19400289090396 0x186400a82fb157e 0x3dc45985830c3a 0x19e0308001015a) (w 0x1ae46482d10d55 0x34641f489f900cd 0x8c239848b00d6 0x2afc03285bd1212)) (q (w 0x160c30e898b0c32 0x405680f71166 0x58400a800500c2 0x22cc30c8583002a) (w 0x405680f70c3a 0x4746cc400180c2 0x562c089ee800b 0x32ca011c2f30c31))) (q (q (w 0x41b94061856e 0x49c092826680cb 0x1ae075887080cf 0x131429e83a70a85) (w 0x105203ac1630b76 0x18ac023849b067a 0x24e0c5868f0d26 0x2a2c04681fd007d)) (q (w 0x124a057c23904b2 0x425f40c58766 0xff443240d18976 0x35609f80d081a7) (w 0x36e30e85e31119 0x2ec206ec5130bb1 0xc541a240df8066 0x3ae23c814c81cb)))) (q (q (q (w 0x1c2a07bc0b3022d 0xd4c5f2411187da 0x2de05b8051027e 0x10d41f68bc9121d) (w 0x49658c8848822f 0x9040aa4127961a 0x17842f18874827b 0x2de05b81168293)) (q (w 0x45e08c812f02a5 0x219a08cc2e51059 0x1794412412f8e3a 0x2b4c6af414d906e) (w 0x4e4612415396da 0xf220aac2b3055a 0x17e44bb811d022a 0x8e43118a7b0596))) (q (q (w 0x5962f2883e82c3 0x2924432416790f6 0x6062f1883682db 0x63e3e280010fb1) (w 0x97408e84050925 0x2c42bd41bd875e 0x215a0dfcb6716e6 0x23ec06241c18bc6)) (q (w 0x11d424c8716838f 0x1f9468580bf109e 0x72e42b881307ea 0x78626a8571042d) (w 0x24fa0f3c2d704c9 0x17ac3f141f188ea 0xb2c58f41fd8fd6 0x8165848ac68407))))) (q (q (q (q (w 0x95c12c8159011a 0x81210bc2390596 0x564102c2390596 0x95c64483eb010e) (w 0x8e4165828d04b2 0x160ac80048433 0x8e452781f50e4a 0x89616585f90bf6)) (q (w 0x405fc487017d 0x89616585fb044a 0x293c00281cf0e49 0x187411c82cb017e) (w 0x12543204005844a 0x148c372890f0666 0x16fc195805309ae 0x2f4c1f787f70602))) (q (q (w 0xa042e885d301ea 0x2b1c15982050042 0x15540fa828b015e 0x8e4165803d0072) (w 0x894311861d0432 0x164a01cc0050352 0x2be20384090762 0x2a846408b4b081d)) (q (w 0x16e41f683ef0a06 0x32f40298b55015e 0x17442e981550602 0xacc09c8281151e) (w 0xfbc3a340af8472 0x4e405782591902 0x8e41658ac70566 0x140d486230c3a)))) (q (q (q (w 0xb12057c2250072 0x89411c82cb0ba6 0x154c0468670817f 0x154438241cf9142) (w 0x2cac4468cd70f0e 0x16e410b85d1132e 0x32343fb84070406 0x8640e7855b0762)) (q (w 0x8940d486230c3a 0x85c2e88382839f 0xeb43fb82030042 0x8611282190762) (w 0x73c01081db0ab5 0x188c05780bf02ba 0xe400281a9044a 0x150c029838e8043))) (q (q (w 0x4e401d88fb0602 0xacc0aa820502b6 0x8e41658159158e 0x1cfc4e788fa8073) (w 0xe412e8d99015f 0x86411c82cb0502 0x140d486230c3a 0xe6112802107d6)) (q (w 0x24205fc5e310e5 0x8401c8259015e 0x8e416580050352 0x1611286230432) (w 0x2cda010c0530601 0x186201cc7250802 0x24607f861707b2 0x213a057cb0f1005)))))))) (q (q (q (q (q (q (w 0x7d641c81cf8bd6 0x1e3a101c4a71999 0x816007801104d2 0x2cba10bc6970655) (w 0x57c081421984fe 0x21344cc88588207 0x219a0afc7e91002 0x17942f588710002)) (q (w 0x8a626a8bca844b 0x21c41ba88cb17e5 0x66428782288457 0x143c0c98228845f) (w 0x10341f6844c846b 0xd34227424f881e 0x1d32128c4310856 0x5fc0f3419f833e))) (q (q (w 0x9ce0ed891a83cf 0x20dc4068d951091 0x178c441428b9106 0x204c4f08816852b) (w 0x15342f08874853b 0x1fac4bf82b70bf2 0xa7e08c887711d6 0x206414f8c9910ed)) (q (w 0xa7e1f580050bc6 0x151416489db10ad 0x1fd44ee82b70bf2 0x2f8437e895108e6) (w 0x21ec4118c010fea 0xfac0028b0b053e 0xaa62f387ee853f 0xaee43b85e71109)))) (q (q (q (w 0xbdc03188f70b12 0xa7c30a86190446 0x2182111c49507d6 0x125c432885904be) (w 0xfac111885b0932 0x186458880548447 0x1faa02ac98d155e 0x348c2f188190e2e)) (q (w 0x142398055053f 0x37414788610446 0xfcc47c40dd87d6 0x3761f580dd0482) (w 0xa3e4bc893b16ad 0x11cc3f88717103d 0xb164308223000a 0x269c43689e110fd))) (q (q (w 0x215419183f90de6 0x37416285df1802 0x376430822308e6 0xb163f08717101d) (w 0x1f40a88bfd07fd 0x72c40f83230fe2 0x97c600829e8397 0x114a14fc25f02da)) (q (w 0x19fc32b80e90772 0xd5c038801d0c86 0x285c5008bcf0996 0x1c6422489410196) (w 0x175c35f867d0d7a 0x54438087090e06 0x1e543f388a514be 0x20a447588590f7a))))) (q (q (q (q (w 0x69414d881510b6 0x37414f85190dea 0xfac23980050446 0x3a647580dc803b) (w 0x17e42d683e51601 0xaa4168c54d0ae6 0x178c11585d70892 0xfac23988d90fd6)) (q (w 0x112416887ce8457 0x206462f88230cce 0xfac002822b0fbe 0x205c38b87e88457) (w 0xb1423980050456 0xa7c28c86f501d2 0x11cc002822301ba 0x36a00ec01d07d6))) (q (q (w 0x21dc00e80db8c46 0x761f5801d0c46 0xacc15681390601 0x3a60e0884e81bb) (w 0x1f4a0e0c8f31031 0x204a111c3eb000a 0x187416485f70f5e 0x88e1118823003a)) (q (w 0x21ea115c5eb1071 0x123c53d429f88ea 0x309a154cb010c46 0xf3c2a142c585de) (w 0x150c1d3838e8593 0xf4c2a042d18a7a 0xaca169c5b90a7a 0x146c08142f98472)))) (q (q (q (w 0x8602880208207 0x172444780ad053d 0x23843a883f51362 0x135c346429f89c2) (w 0xbfe0cc850f143a 0x1414281872b06e5 0x8bc0cc850f09ae 0x2d461088708603)) (q (w 0x141428183330af6 0x8fc13d8095111e 0xc0417f828509ae 0x2d60cc850f047e) (w 0x17e217fc3d901a1 0x208a180c5f7165a 0x205c589849d0002 0x1b3453c80628607))) (q (q (w 0x3142fc43138da2 0x178c40640c58bf6 0x1fea18dc803062f 0x1784403431d8bd6) (w 0x7413782d4865b 0xf424783ab0e46 0x192137c623023e 0xc0400081751692)) (q (w 0x16dc3db843f06d6 0x9bc01f8b0103f2 0x17dc2fc811f0bae 0x2a443fc40658c46) (w 0x129c4394175901e 0x1934421426f90d2 0x1534002833797c6 0xd0603285591192)))))) (q (q (w 0xcda1a1c1490d91 0x17f41ba43458a9a 0x11140a48823101a 0x1c9446484730a8a) (w 0x153431185d70ab2 0x1c9446484730686 0x1942a683410ab2 0xac40b182ae8687)) (q (w 0x23da158c337022a 0x504158434b95e6 0x186417b83368563 0x18c46486230562) (w 0xcc4bb84230b02 0xd2c03285590a9a 0x158c6230686 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2089179),(1,1787965337157812228),(2,16711639221),(10,1153061708514123951),(12,145138219417609),(13,145140366901257),(14,1121517817478733993),(16,139651869827254),(17,1153061707239088311),(18,13423149193),(23,1032469801194075023383621402630),(24,15089778950057228369924),(25,15906611389),(26,3813849393540614601612849593055706289086185476),(27,7822248250201748045976),(28,121510330785973),(31,13691617436),(35,14942214005766452543494),(36,968374537346662553),(37,1148520721666203814),(38,846777897163571221),(42,1153061707843297467),(43,104465954169001),(48,66498779337643691449720885),(49,13825851550),(50,136905372827880),(51,170427993563167),(53,12618716978378885750815),(54,15975263202939601338387),(57,7859159751647963676825),(58,1071985918561861811),(64,10182836931263069331474),(65,162739801882641),(66,8781695141206379839646),(71,855784546662342809),(72,1153061706232447158),(73,465523227369473613787282745677305660620804),(76,25301393476),(84,10256632915856673923090),(85,10256777031044749778962),(86,136904634491092),(87,11364176226488867577909),(90,9372031483960523825278),(91,75264118741675603815481496),(92,14362288135),(93,66526158331924),(94,188185324230183448801647394820),(95,126458467967078),(98,1153041365602893980),(104,122609909481630),(105,12544930000984536023060),(106,122609909481623),(109,17249017947),(110,76773726363573865208463530),(111,1153043014937452725),(112,75263528436841002149552264),(113,1148547111421706427),(114,12027664488512367419461),(116,139652608098376),(117,1585318751988064281),(120,104465886920854),(123,534855084556336815276242968712),(125,981896880899457179),(127,113812272791734),(128,9408924972109151125670),(129,5030634329559787679654067295273124),(130,1531399800871174173),(132,66526158290973),(134,8670987630975558926500),(135,846776247694745748),(136,7969961830873554124952),(139,12684894363),(140,981884782848458815),(142,995395035397914781),(146,139652607983742),(147,17047437498),(151,8043744286523381202967),(152,9445818463006825767088),(154,102816485244949),(158,103366643785882),(161,842272644241465417),(164,15705260159),(166,139650460467254),(169,139650460467263),(170,76775607935975732257636522),(175,64685353669682208348749877),(176,136905372426421),(178,119859250716762),(179,139652607983706),(181,169328347815977),(182,139652608196692),(185,67103500542409781271888052),(186,11364014103504586506294),(189,1603457396452605997),(192,139650191286326),(196,1324087980348211239),(197,1324114368627277863),(198,66526561083412),(199,8456454161),(202,188023401275471),(203,1153042465181704379),(205,64382716246792943017574548),(206,6936791021113813442668),(207,8560329705974935371934),(208,9408879931715770310831),(209,9408924967160677589166),(212,129757137559733),(213,918833841128644764),(214,1441218408460304429),(215,463908148705927209),(219,207265190150180),(221,1531283802394238996),(222,66801195201436892100182180),(223,72846304045475188969119897),(224,139652607934516),(225,22952984583),(227,8855504637149964878036),(228,129207449116883),(229,5152348606010017092298238012915797),(230,129207381754012),(231,119860189790267),(234,1148549312391266462),(238,628943061087708304366296563838),(240,1085496718316232877),(241,1531274456545337369),(243,170437121466423),(244,175929175818285),(246,21475344401),(247,7010605019008362463400),(248,409874298891960345),(250,119860190724168),(251,117276135003581472846323734),(254,119859250921496),(255,9445813958307485270196),(257,4685954936513311203398),(258,20805238791),(259,175925887361063),(260,38219361806446256315535601871939608649),(267,900828240054534324),(268,7932955736241769693337),(269,170431214968879),(273,5050852369606126981680833659314228),(274,14362001467),(276,1085496718383702182),(277,109963645771848),(278,1369121227842879528),(279,1085496718316200105),(281,97318457409704),(282,132506923622569),(294,2194800036589781467383316407802322656035854891725994639364),(295,74961518342876125981769876),(296,614088083142954120394057121942),(297,881445952104505549421138804742),(298,1153051812507123899),(301,824258248618221716),(303,140204444623063),(311,8486484176281428344927),(313,129205234262170),(315,579387977797812130688010534940),(325,93701123002053386583736446),(327,1032474637155720488923407974406),(329,5030532812734094794273749453684884),(330,139653412601947),(334,103371053684333230559051828),(335,9371981886633684795428),(338,66526158282781),(340,1121528812662137019),(341,140753663385813),(344,75264524646610817137377448),(349,16108044506),(351,1387141124380139545),(354,8670811988391068295322),(355,5192913425218427327879046082396312),(356,8781708649256885739690),(360,8781708649257623994538),(361,1062978718837366954),(374,122106156644342787438133278),(380,846779546430947482),(383,131406606549150),(384,1153051261610393804),(385,117659824545844),(387,10920756240955117699105),(389,1148521271623344298),(393,1153061708111732919),(395,139649251762216),(397,139652607836200),(398,102265856417832),(403,11953868503918762827842),(406,128654135779368),(407,1040455773703495846),(408,7932928714643804070041),(411,15705260218),(412,1612349146651025481),(416,1121528813937467573),(417,9372067518258389688488),(418,132507057733818),(419,12027736546106405347394),(428,170428262178854),(430,129758144315579),(432,60453153980267178712801338),(436,129205368479898),(441,17047568570),(445,64684910857752442342907963),(459,193520355377183),(461,193520355352645),(464,16107839691),(465,129205368488123),(474,12988039103448051523661),(494,5192893576766296567813323763294233),(495,14462675234789779685392),(497,1513254010252525640),(499,93699573259368513571446868),(501,136903896236219),(513,569483248557709473859642834972),(528,122610110759111),(530,122609707712663),(531,140203907522741),(554,1071986469458731210),(556,9150548933141085077562),(573,1531273906789916740),(594,1540287703517159503),(621,1585317102452645968),(625,2089281327771039405301756061679620),(631,11807285334449135616032),(633,255041944849009795357267329028),(634,175926021685273),(639,124258908332213),(663,188023938146383),(675,195720251088973),(679,1612358492499927119),(690,117572721930475793989894150),(694,14905469169396917846062),(701,132507192058014),(702,544982288719847449),(707,102765631471777043826049109),(712,76773504971112083230613572),(715,175926021685277),(717,1585336893124976672),(718,1153061707239088287),(719,851282596235452572),(723,210470662604424519479910858758),(724,1153061708111864023),(727,139654151905466),(730,129207314849979),(758,128653061865505),(762,72846525383869030970310809),(787,1765455589385273416),(788,3800452668132514504777),(790,14499483139698522718212),(791,14794631044877875544068),(792,188186834760201105790816354310),(793,195720250826797),(794,15089787958356128956422),(795,84632629630279792017752086),(798,2029326516585909895176),(799,3547457),(803,3252489),(805,1080990367828598855),(807,14610163604140780027908),(808,14794640053176776130566),(809,14942204997467551956996),(811,14351918195407746891782),(814,1819523525804507194),(817,3514711),(820,3252501),(822,3186967),(827,193520355475481),(828,1612349146651091011),(830,3547417),(831,3186971),(836,23891517517),(840,1603457396452466720),(843,112712626946228),(844,128655075303487),(845,3481897),(846,76774611865835098239860862),(849,3285297),(852,463903200903602217),(863,3416411),(872,1153061708111732943),(873,3219821),(874,207264116482073),(877,2679109),(879,14647174204573161676866),(883,3481929),(884,855786745484337306),(885,21475328017),(895,50583239729188),(906,1585455091161882656),(909,3514721),(914,14832804012),(915,1044962122311262411),(919,1612349146650828841),(920,127558852591799),(922,572017632728244265),(923,103371644043211582743494740),(927,116558635663509),(928,139650057699387),(940,17047617770),(941,15503868085),(942,15772303541),(944,108208232837426736717086790),(945,544968543817728020),(946,195724143403081),(949,837761893560393765),(950,1245189),(951,130857655845051),(953,983045),(979,139650460450868),(981,8560329682882372378760),(985,8560118005450527793189),(991,1153061708514443471),(999,128654940790836),(1003,999917329072120009),(1088,99141657449598617896943640),(1096,140753663516892),(1098,1044962122311188649),(1099,108207052178267416849866790),(1100,14462598659850004201478),(1104,15906726044),(1105,69520614136210963471056981),(1106,7896161310237211942935),(1108,66527366266918),(1109,11073953900),(1111,66526762426438),(1112,140204444598462),(1113,140204444598494),(1114,3383607),(1115,3088695),(1116,66524614680614),(1117,1585336893997506640),(1118,188186834870841032338734891012),(1119,1751936540138848260),(1120,66526628192333),(1121,140204444467390),(1122,8781708649255677542556),(1123,130307900022971),(1124,14832853164),(1126,20669964333),(1127,1531274456545533971),(1128,129208120131762),(1133,1396172513494884393),(1134,186923151433801),(1136,3481957),(1137,25300926532),(1140,3481959),(1142,981894675970039877),(1145,139650057068596),(1147,140203907596495),(1151,17181548747),(1154,1148554810352320734),(1157,130857655943355),(1159,1121518367436087446),(1162,1121496924677259414),(1163,846777897163571373),(1164,139653681676340),(1166,62641958567838163158256431786146971652),(1168,2433145),(1171,20669964293),(1173,3088681),(1175,8120729636),(1176,5),(1177,119860459299015),(1178,66527836299334),(1179,3383679),(1180,119860995194939),(1181,3416405),(1184,1261055728110739476),(1185,140203907711164),(1186,3514709),(1187,140753260740789),(1188,66524010586132),(1189,127006345191574),(1190,102816485245076),(1191,66526628192324),(1193,66524480446500),(1197,22817710085),(1198,140203907670206),(1200,121504155738132),(1201,66527836299302),(1202,104466155479194),(1205,3088705),(1206,1053942376886517823),(1208,8117540287063797637321),(1210,3514649),(1211,16175177884),(1212,3416421),(1213,3416373),(1214,2302073),(1215,382840057213919257),(1216,1153058408301519029),(1218,2891897),(1219,17181794485),(1221,1153061707843354831),(1223,1148521271623344282),(1224,2916357),(1226,1148549310444986551),(1228,382846104058011673),(1231,1585317652476911648),(1232,8120606725),(1233,1612349146651091017),(1235,3383639),(1236,3984960624771434192937),(1237,1148554810352296158),(1238,227055460081734),(1239,93700274433818189739049015),(1243,66526158290964),(1248,124258908332215),(1249,9372067505057135509588),(1250,56498437496288963642952000015119286276),(1253,140752119775435),(1256,140753663336636),(1260,119860996030548),(1261,59379802611785),(1263,1387155418031357977),(1264,1540287703718486089),(1265,9371999948312939389012),(1266,8121057348),(1267,195720318197833),(1273,14315015698961427202052),(1274,170428262178838),(1275,1071985919098437788),(1278,23892697124),(1279,169328750534692),(1280,170430141227039),(1282,98966449619093),(1283,1441184320042999840),(1284,1441185969578876953),(1287,175925551824927),(1288,7932955736241568293017),(1289,1148554810351870127),(1290,3800421132487614603289),(1291,1261037034668236822),(1293,66498779337643690846027928),(1295,1369127825113989160),(1298,391845606865444884),(1299,968391031027835033),(1302,121510733455532),(1303,1071986469458690235),(1304,8121057316),(1305,1085498367852232874),(1306,1085494517682479270),(1308,130857387475127),(1310,195733739708461),(1312,15838453821),(1313,1612345296145539113),(1316,119860995547220),(1317,66526158331940),(1324,15168323771),(1325,1085498367852109980),(1326,66526762426390),(1327,1540282755446136857),(1328,414377898989232148),(1329,66524480495647),(1330,140753260478620),(1331,13691756725),(1332,66526628192276),(1334,3088727),(1335,15772303547),(1336,23623073809),(1337,66526762467353),(1338,23892697156),(1341,140753663393979),(1343,130857723322570),(1344,1153058408234393753),(1345,140203907596471),(1346,195720317935657),(1347,15385557452105359728676),(1350,17180762173),(1353,1085497268340605086),(1359,66524614721561),(1361,193520221159449),(1362,495452590168531014),(1363,495452590168531017),(1365,1387249438556594212),(1366,66526628192329),(1367,140201558532283),(1368,999917878962200774),(1369,1153061708514156719),(1370,1860043277261791305),(1371,128657088274516),(1374,188573156950054),(1375,140203907670238),(1376,15168323767),(1377,1153061708111864030),(1378,128657491918932),(1379,104466155479210),(1380,1612347497383387183),(1381,15772303543),(1382,954862088324022309),(1386,1148554810352017561),(1390,170427993694255),(1391,140203907580091),(1392,170431751839791),(1393,11437481281888174194743),(1395,14295916630),(1396,121510330605755),(1397,128657088569428),(1400,1720444883556876335),(1403,990910129817165977),(1405,128656686538949),(1407,140203907522747),(1408,13691756731),(1409,7859263338287885222045),(1410,1076484567702298788),(1411,10920801280799883427865),(1413,139652608213087),(1414,14631256191),(1418,22817710157),(1421,17047437371),(1422,195720250761257),(1424,23623090193),(1427,1153058408100192409),(1428,70125556787483129102762137),(1433,8117535783464170193049),(1434,9445818464107208777777),(1436,8892321538262712098969),(1437,999917329071923353),(1438,15385557452105359728681),(1439,129206442090654),(1440,1153058409375523029),(1441,32947139636540034250833924),(1442,130857387573446),(1443,14499559723433250127876),(1445,15906439365),(1446,128657827389637),(1449,169330495365149),(1452,175925820301343),(1454,544986138151395347),(1456,462798143642073377909074563627525817286660),(1458,162730472669201),(1460,8523364151435908800665),(1461,1153058408234410137),(1463,382840057146810393),(1466,1477227411921223688),(1469,140753663393973),(1472,1540282755445858323),(1473,118478235595455469220659206),(1475,544992183921860649),(1477,1333094629511577608),(1478,162731278016519),(1480,193520355352608),(1482,99135717629538678218235929),(1484,1531274456545533981),(1485,186922681409565),(1486,128106796474565),(1488,139652272644191),(1490,8117535783464169840788),(1491,10256777031044749778965),(1492,990910129817329860),(1493,193520354959381),(1494,1540282755446284355),(1498,13624737989),(1499,8117540287063797620936),(1500,175926021586969),(1501,15905792068),(1502,22951944199),(1503,162731278016529),(1506,66524480446484),(1510,1387141674135920659),(1512,140753663336629),(1515,1927017100693637863179502787624964),(1517,117579473290159396143366150),(1519,8154307660125851435165),(1522,1121518367436087494),(1523,139653681234011),(1526,7859159753297432559769),(1527,8523224525002509721750),(1529,103372529342778942411227223),(1530,210470662272342588258800156676),(1531,1724175668055703886471264297074692),(1533,1153061708111863998),(1535,1085498367852429514),(1537,66527701671977),(1538,8892389116449197318345),(1540,170432825581606),(1541,1062978720179380399),(1542,9445881516148173267102),(1544,1144030867007455301),(1551,120410819035284),(1554,1144045709810909342),(1556,8781690628810659405990),(1557,66524614664221),(1558,1441321209710420013),(1560,7748727313278246259106808762712119),(1562,106397868765997447428767776),(1564,855784546460942375),(1567,1148550411768807614),(1570,188022595969046),(1571,140203907596478),(1575,195717969240100),(1577,162730741145638),(1578,188022595969094),(1579,1540287703517159497),(1580,140203907727550),(1582,188182603630526434778317717508),(1584,1148547113099509926),(1586,9445818463005819003055),(1588,119860593516741),(1591,13221437548),(1593,13909817926208595599396),(1594,1080995317913796767),(1595,113262516986039),(1599,193520355418141),(1603,14906410396426378215456),(1607,129757137698997),(1609,140201558532279),(1610,140753663074477),(1612,1153058409979240617),(1614,1144046262788341919),(1618,140202699579566),(1620,69823657410009292986499225),(1623,1148547113099706558),(1624,132507192090782),(1627,1612347497383321638),(1628,1612347497383321641),(1629,117659959255191),(1636,129757137699003),(1641,15238064573655094460543),(1642,1144050660902011100),(1645,7822239234750920949799),(1650,12618626906386405867542),(1651,13909898957461213659196),(1659,6936791021115222990996),(1664,1049456374747553989),(1665,837768498012176421),(1677,6936800029964349243545),(1682,1144016572014461054),(1685,72846488485888830205403332),(1686,128657222787167),(1693,103371644043204984465768502),(1698,122608030015637),(1700,67405510600343111440179366),(1701,103371644043204984734203962),(1702,614084758301793266685036757173),(1708,129758144315565),(1716,126456320483430),(1725,7785453845094555959446),(1726,1035927978377003071),(1732,963872583362273338),(1734,8117540287063797244057),(1738,1396172513293557801),(1741,414377899526103081),(1743,116560715833428),(1744,113811936993429),(1751,24025817095),(1752,1058458075168858268),(1756,1585318752055582791)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2108301 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcc148898f066d 0x15344bb81151192 0x160448240338ab2 0xca1a5c06301a2) (w 0x1941a182b115aa 0xce1a086230bb2 0xac630b81410c29 0x1534019801d066d)) (q (w 0x1942ac87251192 0x5245f3887a8067 0x15342ac88c90683 0x3264048434380ca) (w 0x8540688233003a 0x97c30b86150562 0x1c9401985a10686 0xce03285590c46))) (q (q (w 0x153410ac001066d 0x188c0198a7b00ca 0x188c0198a7b0b5e 0x5bc0f8403380ca) (w 0x7c610a837280cb 0x27420afc15f102d 0xcda10ac6230552 0x2441a582b10ae6)) (q (w 0x188c15580ac8123 0xcda056c0330a16 0xaa631484731122 0xdea155c5eb10e5) (w 0x24e40e782ab0552 0x20e41548840839f 0x188c0e7883b107a 0xcc28585170a32)))) (q (q (q (w 0x366c40241cf815a 0xc8c28585191036 0x6bc40043438066 0x34ec1a189e1053a) (w 0xc8c1fc86f3134e 0xcc28b850b0a32 0x188c0e78a7b08e6 0x92c03b8bf4839f)) (q (w 0x5ae0b7816b16a6 0x13b42958b9b1685 0x23a44a28a8518a6 0x1ab435788e10d36) (w 0x6140d7832502d6 0x1ff43dc882710a2 0x73c3c987771026 0xcc28b850b0a32))) (q (q (w 0x61419d8abc82d7 0x1ffc42e88290e6e 0x14640b588591096 0x5ae019850b0a2e) (w 0x6be399866313c1 0x73e40c80af107d 0x290c14ec31d1005 0x5ac10a81af0676)) (q (w 0x6be0198519015a 0xc7641285eb1059 0x5ac10a80ad035e 0x6bc1558840835f) (w 0x854019850b015a 0x1aa443441af82d6 0x20f440b882b1002 0xcc2858519035e))))) (q (q (q (q (w 0x8540fa816b042a 0x2b4019851702d6 0x15144bd8aaa82d7 0xb9460489a90d6a) (w 0x214442b816f030a 0x6be40987fd104e 0x5bc5c5835b09c1 0x1ad44bc81851486)) (q (w 0xaae35c88e90d36 0x2b401985190636 0x2a34542431b84be 0x6bc18d87f902ea) (w 0x142c28b816b04be 0x25e431180330a32 0x2b40e086b512f6 0x7020bac16b04be))) (q (q (w 0x178c40141c1815a 0xcc28c82e511b6 0x30442c8431b815a 0x145c18d828b042a) (w 0x1464285816b04be 0x1bfc1f3428b8066 0x188c53d821508e6 0xcc28c87f902de)) (q (w 0x6bc1458837029a 0xcc28c850b0a2e 0x97c0ba81c10c46 0x2b405f414d82d6) (w 0x53444180330a16 0xcc285816b04be 0x21c41548882817f 0xaac5e88816829b)))) (q (q (q (w 0x2004434883d1b2a 0x2e720b5c84d1056 0x33c204840b091e 0x2fc24a890f1562) (w 0xcc3118a810bb6 0x27427140cf8886 0x85c4e8409d8196 0x6be2a6853c82eb)) (q (w 0x20640c282ab1811 0x200c416887310f6 0xaac60485908383 0x14641918317030a) (w 0x7040c088f30066 0xcc28c850b015a 0x142c05681c1052a 0x228a0c0c0330a32))) (q (q (w 0x2c2c55a428b8552 0xc8c0b784e10e3e 0x219c40188731032 0x30440b7829e852b) (w 0xa542f18823101a 0xcc28b850b0a32 0x1a7214ac3f5015a 0xa545b5829f8bc6)) (q (w 0x14641fa86230302 0x1faa154c0330a2e 0xaa440188191332 0x2dac05680330a32) (w 0x6063118181052a 0x1bcc4d385e51a95 0x53414ac47511ba 0x142c3118a811616)))))) (q (q (q (q (q (w 0x1405680330a2e 0x25e43b2414d8302 0x2e5414086e3006e 0x203444187f503ba) (w 0xa520eec3f510e2 0x142c28c81dd1616 0x1405680330a2e 0x2c320eec14d0302)) (q (w 0xa560c08005015a 0x220c3fa83dd106d 0x14643118295101a 0x53419180330a16) (w 0xa560c0800502a6 0x55c48a841f0b7d 0x260411b803702b6 0x5340ee82950502))) (q (q (w 0x59c1fa81810c46 0x3a40568181000a 0xde0198517015a 0xcc28b80ad03e9) (w 0x584032881281d3 0x14643fe87e501d2 0xcc28b80ad109e 0x9d409f8c0c80cb)) (q (w 0x8c143823d05e6 0x58424b80bf027f 0x2134056884f0c46 0x536019851704be) (w 0x15fc1a58995011d 0x8cc18083ab0b66 0x146411b80150bea 0xa3412f80ad0066)))) (q (q (q (w 0x23e3118c9516f6 0x213c032814d0455 0xdc05680330a2e 0x188c047809080cb) (w 0xdc12f83f5015a 0x12544d58336811f 0xc020a6c0ad017e 0x188c0abc5f90d2e)) (q (w 0x2b40478345015a 0xbdc1a5408f87ea 0x2fc24a8c3f11ee 0x188c0478161027e) (w 0x23e01b825f0066 0x125430b855d0411 0x176c148802305e6 0x188c0b0844902be))) (q (q (w 0xcc28b850b0a32 0x19401b825f07ea 0xa2c0af413f811e 0x146424a84491302) (w 0x2b401985170a16 0x23c032825f07ea 0x19601b8623027e 0x5403281a3187d)) (q (w 0x24401b80330c46 0x188c01b825f027e 0x89441e4015815a 0x2dc05681fd142a) (w 0x7d4019850b0a2e 0xa740198517015a 0xc7401980ad0a32 0x5405689d9015a))))) (q (q (q (q (w 0x1960a68882806f 0x217405b80bf04de 0xcc28b850b006e 0xa7a01bc015015a) (w 0x5c31e88a504be 0x20a43f38acd19b6 0x212c42d87ff10ba 0x142c28c8037042a)) (q (w 0x5405680330a2e 0x5405689d8806f 0x2f42047c037000a 0x2f4404740918c46) (w 0x2fa01bc0370c46 0x146401280e104de 0x217401b80ad0a2e 0x23e00a80330a16))) (q (q (w 0x2de01b83ed019d 0x2dc070808f00c9 0x145c01b8519004a 0xcc285885d042a) (w 0x198c62b4065802a 0x23e19d8a430e66 0x219440a82ab07cd 0x23c42c825f1502)) (q (w 0x212c42d87ff1052 0xcc28b85190c46 0x19401b8015015a 0x38424b80be811f) (w 0x145c0128037016e 0x73c04780330a32 0x854056872d12f6 0x9401b80b701c2)))) (q (q (q (w 0x23c01985190a2e 0x49425381c0819f 0x33c4d1855d1166 0x194056862302d6) (w 0x2fc24a850b042a 0x9401b80b701c2 0x23c01985190a2e 0x145c047821503ea)) (q (w 0x278201bc0ad0066 0x2a92032c33b157a 0xbec2ae8c47092a 0x26aa047c33b0562) (w 0x2c6c19b89e1092a 0x219c05786a7134e 0x2442f588731032 0x2b4019850b0a32))) (q (q (w 0x54056893901d2 0x545e8883a8123 0x2cd41b140af8c46 0x1a54370854d160e) (w 0x2a9c4d688430aba 0x5c19d84a70406 0x313c5e6809c816f 0x1c244bc897b0cfa)) (q (w 0x54462b80650e02 0xd2c15b83b7092e 0x2dc092808f13a2 0x5c05788111a06) (w 0x20ec41e8b270fc6 0x1dd43fd883f1082 0x188c07480910f6a 0x2b4019850b0a32))))))) (q (q (q (q (q (q (w 0x278a00bc037002a 0x8cc1098a130a7e 0xf447f83ab0b66 0x15744bc89fd0602) (w 0x5bc19d8aa50e02 0x217442c849718ae 0x2054425885b0ffe 0x5c0b08a7b042a)) (q (w 0x145c28585190c46 0xdc00a80ad0066 0x2b410a816c802f 0x19600b825f002a) (w 0x276421a81750221 0x5405680330a2e 0x188c01b801716d6 0x29244e1403380ca))) (q (q (w 0x97c0198981086a 0x2b431180170822 0x28e200ac037002a 0x54442401787aa) (w 0x206423a82228067 0x1961f88336806f 0x23e0ff81c702ad 0x18742d4805500c9)) (q (w 0x1962c481d480ab 0x12e425b84251af5 0x6e414840919186 0x185c2eb85db160a) (w 0x107425c80630c3a 0x230c04885bd0b72 0x24425b88c28123 0x27625b87be8123)))) (q (q (q (w 0x20fc41c847513b5 0x1fac5b78818815b 0x15144ec80ad0bd6 0x24430e82d702ae) (w 0x2b12056c3ed07e2 0xb1a057c3ed07e2 0x15600a80550c3a 0x179c15b897f0fd5)) (q (w 0xdc00e80330bf6 0x1b4405782d700aa 0x24430e80ad155e 0x23a019c3ed07e2) (w 0x5401982f30626 0xfc41f680910c3a 0x11d424c81ca8067 0xfc44468a4910ee))) (q (q (w 0xce00a803307da 0x10f41f6828701ed 0xdc1988024806f 0x9601985bd050e) (w 0x3e2019c0150575 0xc2c15a8037859e 0xf6463a8595043a 0x8f417980230c2e)) (q (w 0x400a875880ab 0xb9441140338066 0x2462bd8506811f 0x1444056c34d0e61) (w 0x17ec2488a64815f 0x231c39285f6816f 0x96a05fc0b7059a 0xb4c1c740cf8116))))) (q (q (q (q (w 0x1c942aa8d5903a2 0x415d40e1891e 0xbac570860a81d3 0x23e047880e81ef) (w 0x862088c58308a9 0x8f41624125846e 0x3860e480e0827f 0x1520a6c23f0661)) (q (w 0x5444640558002 0x56e6d788bc82af 0xffa0afc0770495 0x178c4244161820e) (w 0x3c60cc80f082cf 0x1d2c4bc8a7519a9 0x121c2e083190b86 0x5b62438cd482d7))) (q (q (w 0x228408d8625016d 0x17040b58c1f02da 0x5ae586860106e6 0x21120b6c6891181) (w 0x2b2c0194175802a 0x37c4a3418187de 0x128c1cb40df816e 0xfe44678bf68347)) (q (w 0x4dc07c41b987f6 0x71e2dc88948383 0x10a405884d7033d 0x242058c1c7085a) (w 0x9fc5f6409185e2 0x13c410784ea833f 0x72663b82ac838f 0x14f42a083d3071d)))) (q (q (q (w 0x73e1998a388397 0x121c2ff41d58aba 0x72e26c81ca83bb 0x9220fac2550bed) (w 0x1b6c19341fd87ee 0x2e6c5fa4203868e 0x84e2b0872e8413 0x24ec4678209129d)) (q (w 0x1332104c5c30e96 0x13546024215986a 0x1ee428687d08433 0x22c3de81bb13ce) (w 0x24ec4ba80cd0f4a 0x17243a5875312f2 0x1640d2808300b6 0x1baa0ddc06f16ca))) (q (q (w 0xadc111c5c512d6 0x8ec115c25d044b 0x20c5b281690376 0x17143a8869b034a) (w 0x6ee2f281568107 0x20c3ea850b0fa1 0x1f544908bbe8107 0x6cc0bf822884ab)) (q (w 0x1642e287510d36 0x543ea808300ba 0x24ac5b240838fa2 0xadc37542298b8a) (w 0xb942f3818e84b7 0x95c13f87b103da 0x18fc06687a504b6 0x170c3a9875512ea)))))) (q (q (q (q (q (w 0x20c13b805900b6 0xac02180270082 0x8ac0378029008a 0x8ac01987d48457) (w 0x20c019422b8106 0x97e3d6825504b7 0x5a4114422b8456 0x8a612d87d50456)) (q (w 0x8a4041823903e1 0x6143d8408384be 0x8a600a87d0830b 0x3343d2422b84aa) (w 0x97412b806f04fe 0x88c3a982b712ea 0x1f5402c805b0b8a 0x2d940b482370452))) (q (q (w 0x24843ea42238f5a 0x88c0c242558452 0x16411582550366 0xac041840300ba) (w 0x10c0148045004e 0x261426840278082 0x32a014c05b00be 0x89412c402b92fa)) (q (w 0x1d4c4ba80cd00de 0x9f402c805b0b9a 0x1e9411b80270f52 0x10e24e818e8083) (w 0x136c0214045892e 0x67c09287bd0f82 0x1bac18882b705ae 0x1d5438d863f09a2)))) (q (q (q (w 0x17402d805f0ea6 0x10602085c7046e 0x17fc21883671695 0x1ef41f6840d0812) (w 0x32c066809500fa 0xabc5088a050f4a 0xae416b87b5047a 0x1bac1888473056e)) (q (w 0x1c6c31f87c114e2 0x1d5424a804512ea 0x16c2e380290ea6 0x9c3d4805d00b2) (w 0x7b2013c0410f5a 0x1ec417285cb12d6 0x12546234027804e 0xc4416b8b210053))) (q (q (w 0x1d4c3aa871b0c7e 0x1f643e8805d00b6 0x182a013c5c7004e 0x8a43ea404195c6) (w 0x32946544027804e 0x1440e480dc8087 0x29b45de4045809e 0x4c45440518b92)) (q (w 0x1e4202cc7a10022 0x543cf405b8bca 0x17e2e187a080bb 0x53202cc05d00b1) (w 0x54401540838506 0x9a2015c00d001e 0x2e43d040cb801e 0x53620880cd80ba))))) (q (q (q (q (w 0x61600084750f31 0x14541a6843b0161 0x63e01587888163 0x67e2e488b70409) (w 0x61402e8aad0f41 0x2b43cd41858f2a 0x14343cf40ad80b2 0x1e6c0c28793015a)) (q (w 0x67c0a6879700b2 0x2dd2056c05d0f42 0x32a009c00d0026 0x32e0088749116a) (w 0xd3c3cf857b1471 0x1e6c17782f100c6 0x4d4064414d80b2 0x3c0a681250f12))) (q (q (w 0x6c40b4875312ea 0x3400887510d36 0x1e8c02d80cb0f1e 0x2e343c6400f815a) (w 0x17143a8869b001e 0x1e8405c805d0f42 0x17402f400f80ba 0x2c4009879280bf)) (q (w 0x1d2437389a70386 0x1e5402c879b0ea2 0x63c02f800f0f16 0x1e82007c05d0f42) (w 0x2e2009c05d0056 0x63c02e87a10166 0x16a015c05d0f42 0x1e241418bef047a)))) (q (q (q (w 0x1643cd802b0026 0x1e340b480ce8027 0x1d4434d8b8d0362 0x1e84008800d0b8a) (w 0x4c3c5800f00ba 0x3602e87a1031e 0x10dc59d81a10085 0x63c02c879b001e)) (q (w 0x343d1805d0f42 0x144573400d819a 0x3c006805d0f42 0x3602e87a1033e) (w 0x522007c5eb1091 0x135c0df4011930e 0xae18c892e8027 0x10e2a183d105a1))) (q (q (w 0x1461658bdf0189 0x8ca02cc13901f9 0x72a02dc5b318ca 0x27ca02ec35d074a) (w 0x9c316405f804e 0x2e6013864e815b 0x194a018c0270061 0x9c31740c9804e)) (q (w 0x3401380468197 0x340138650808f 0x340138634819b 0x9c0068656819f) (w 0x34013889881fb 0x52600688be826b 0x2e0a001c00d0005 0x2d820a6c00d004e)))))))) (q (q (q (q (q (q (q (w 0x2d1a0c2c027001a 0x9c5eb418f804e 0x68601384f2833f 0x2f6a0d8c02707bd) (w 0x169a0d9c027001a 0x18c20dfc00d004e 0x2f20e1c00d004e 0x9c2b240bd804e)) (q (w 0x9c48e41c9801a 0x9c4e241ed801a 0x9c0068252840b 0x34013824c8447) (w 0x8a60138b42844b 0xba0adc02702b5 0xd2017c027001a 0x317201ac00d004e))) (q (q (w 0x9c049422b804e 0x9c5fa4093801a 0x9c1474233801a 0x340dc424d801a) (w 0x9c10441b9804e 0x3f402f400d801a 0x5260a4805e804f 0x165a104c5e302ad)) (q (w 0x278442742538586 0x223c4b1888284ab 0x1df42af877e84b7 0xca45d4425f8f0a) (w 0x9be0f280bc84d3 0x224090427d8622 0x11c352822c8243 0x6ce0d981f68503)))) (q (q (q (w 0x7de2f78d8d1141 0x1faa143c3ed1749 0x13c068428b892e 0x5443b404f80a6) (w 0x34663985c480a7 0x171206ec15901b9 0x72a0dbc169036e 0x123c392848703a2)) (q (w 0x2c0407d813c851b 0x3ee2478725090e 0x4f603b807f0291 0x2f92147c1130381) (w 0x163c5a08ca509ee 0xa56179876e8523 0x2702010c02105a1 0x33c378429d89aa))) (q (q (w 0xaa6192847a853f 0x6b2155c06904cd 0x11c35241ad83d2 0xb8c033830e8563) (w 0x1d5431f8749116a 0x1440ac811c80cf 0x1461658239018a 0x2acc0318ca50b39)) (q (w 0x1ba413d409d813a 0x14fc15085f8818b 0x15fc2a688f707a2 0x47617b82f500c6) (w 0x23da150cae915bd 0x8dc46841318262 0xb1602382ec8577 0x105420c809f0515))))) (q (q (q (q (w 0x2b9c2e38749134e 0x28b40b9428b87de 0x4320b9c4951616 0x424040410d8482) (w 0x4b452e410987fa 0x21e2163c0a704ce 0xa2175c0530b86 0x4ec062402985e6)) (q (w 0x8f42bf82ff01aa 0x31641798c4705e6 0x17a443a40c585e6 0xc3411381310a9a) (w 0xae42e387550c7e 0x14c43c861f107e 0x253a176cc9305ae 0x16b402d851b11da))) (q (q (w 0x29cc3f5827f0bea 0x8dc42d8b7b08e6 0xbb440c8427192a 0x2a0c64986130796) (w 0x16e02988790c3e 0x16c30b857303e1 0x40c12a405b8c3e 0x81c11388030126)) (q (w 0x5a45c0817f034e 0x27fc1248359061a 0x25ec45a89a70c7e 0x298c3a587490eaa) (w 0xb643bd88670b8e 0x21e415c8243105a 0x1a8c339409380a6 0x1a4055c0ab045a)))) (q (q (q (w 0xc3450481a7040e 0xb641ac89f5185a 0x2d6443d805b105a 0x18fc4ff82490bca) (w 0x1d243aa897b116a 0x40e41f82b90e96 0x171212ac0b110e5 0x14c43c84110206)) (q (w 0x179402d887a8207 0x16e41f81030126 0x126c61682810619 0xb64033821b170e) (w 0x2a0c55f882d10e6 0x21e402d8495024e 0x22d44bd82b900a6 0x1d2c3aa863f0e92))) (q (q (w 0x2a0c4164093907e 0x17143aa863f140e 0x2aa081c05310f2 0x81c0d380690186) (w 0xd644fa8c2d061a 0x22d431f89ff0492 0x1d54049806712f6 0xb64175874b0e92)) (q (w 0xa6c0818a83105a 0x16a033c8770572 0x21dc14d8067092a 0x9ea02dc29b024e) (w 0x88409f82ad051e 0x702033c23d043a 0x1a615682b5059e 0x682055c2e30269)))))) (q (q (q (q (q (w 0x22c09740c3814a 0x206402d883e8207 0x4fe61c8118825f 0x105a0d3c2cb03e1) (w 0x26da094c129025a 0x26c063412d8632 0x2afc43b409b828e 0x324c3098016828f)) (q (w 0x257443b4017828e 0x169443b4017802e 0x10c29e898b0e4e 0x1dbc48581db155e) (w 0x2b9a0a3c58309b2 0x22c46887eb144a 0x3fc02d80751032 0x5c416858300de))) (q (q (w 0x2cfa07fc147107e 0x10c0a0815d065e 0x2064081841a8283 0x200c3a48949134e) (w 0xd4443385150b86 0x14242818ca50666 0x10c0ae81d7065e 0x160c07f8caf092a)) (q (w 0x13640298879002e 0x15c431240ff80de 0x14c0b2876f017e 0x754305410390f6) (w 0x2b045738ba1082a 0x182c19989ae828f 0x7065738ba1082a 0x20b40e08a5902c9)))) (q (q (q (w 0x24dc45a89a7028e 0x21ec26c85c70e92 0x40c16b805310f2 0x58c16480748207) (w 0x160c26c88d1168a 0x31840bf88b880eb 0x5c416805310f2 0xdb420741478206)) (q (w 0xe940ae850301fe 0x24cc168835118d2 0x40c2c184d9079e 0xa2c099812082c7) (w 0x38445085f105fa 0x5c416805310f2 0x242c02c81110666 0x51c0b1854303ae))) (q (q (w 0x1d41f682d71586 0x50426c81030b06 0x5e081858309b2 0xdb407f85ef081d) (w 0x58c1a88d010222 0x3184281832f194a 0x2fec021815d03ae 0x40c2c18017195e)) (q (w 0x327425e401789b2 0x37c097405987b2 0x187c43b4075817e 0x49a03ac07501ff) (w 0xda081c07503b6 0x1dbc1d18369193a 0x904034813e806f 0x157441f860b09da))))) (q (q (q (q (w 0x21dc2a6853d0bca 0x1d443a488e9126e 0x21ec00b887309b2 0x1a6175810300ea) (w 0x101c21b8a9f0fd5 0x17fc1e98c69056e 0x46414685410a7a 0x136402988790a9a)) (q (w 0x179401b883e8223 0x40c43d80170222 0x1d40348ba11616 0x1d40348ba11596) (w 0x1a65378126806f 0xbc43128cb1035d 0x2b9c5d08c308207 0x269c081882d00d2))) (q (q (w 0xbac3a48937116a 0x21cc26c8053017e 0x21ec01b82d7002e 0x2c0a00bc12703b6) (w 0x2c0a01bca3102d2 0x21da034c8a10be2 0x1d400b4103884e 0x27441508092802f)) (q (w 0x2b9c213861f1032 0x124407d407585d6 0x1d603a88768127 0x21d403a85e110f5) (w 0x76c1694017802e 0x12ac066871080eb 0x44624a8ab081f7 0x11cc392800d10b5)))) (q (q (q (w 0x187c08e86168243 0x31fc111411d8ae6 0x18603085fe825f 0x85400d83090369) (w 0x4a4187401b91ba 0x19a408441338296 0x3ea084c0b90466 0x83c13540fb877a)) (q (w 0x4fe33680fd174e 0xaac04081070b2d 0x28ba040c13f0cca 0x2b4313410789b2) (w 0x151447182ea827f 0x6a408181268283 0x50620683190282 0x49c1a082cb0399))) (q (q (w 0x5c0a0808d0206 0x74c45081ca8283 0x124408181270682 0x40e0a08725091e) (w 0x21e40818a6910b5 0x3fc2fd414180a6 0x7c407f8986828f 0x50423981470596)) (q (w 0x1d2c17540ff80de 0x6a423983fb1276 0xd0400886250a9a 0x1bc07f887b024e) (w 0x3fe029810310b6 0xe545dc826f061d 0x1ec53984d30c0e 0x1dec13f87eb02a2))))))) (q (q (q (q (q (q (w 0x1c6c5348b1b0486 0xfe43aa863f0ea6 0x9642e3874b1276 0x11cc07f82cb0472) (w 0x44312854d0352 0x216c093834110f6 0x50602988790206 0x2e1c4398c0b01b9)) (q (w 0x49c02988791006 0x46441683410a9a 0x79409f40dd90f6 0x134c18783110942) (w 0x1ec53988dd162a 0x37467b87eb02a2 0x1c6c31f81410232 0x1d4c3aa8a691276))) (q (q (w 0x6a42e384730e96 0xb2c4a686250a9a 0x49c1a080110472 0x40c42d877b10f6) (w 0x4607f805310f2 0x261c5bd805103e1 0x21dc00881030c3e 0x25740f381008023)) (q (w 0x20b4500822510e6 0x25e43bd8333018a 0x23a43a5897b1276 0x1d244d388b50ea2) (w 0x216c08e887505d6 0x187c04e886715fe 0x206402d883f10ee 0x89443940518022)))) (q (q (q (w 0x12540148abf105a 0x1dec20c84150256 0x1d2c4bd893b12f2 0x1d244d3875111d2) (w 0x216c08e887505d6 0x187c04e886715fe 0x206402d883f10ee 0x4f41fe40298022)) (q (w 0x213c19183350c66 0x219c58a802900a2 0x47442d809d10ea 0x1dec43b8aff0c3e) (w 0x24ec4bc805b107e 0x4440c82eb0e96 0x292c0f582288053 0x1465cd8b1513ce))) (q (q (w 0xba4173859b008d 0x152c129814f0e72 0x10dc08840c58452 0xd7c3f588670666) (w 0xf8455188bb0992 0x13740b880c50d12 0x18fc3a9871b09c2 0x1784028885b0eaa)) (q (w 0x24ec3a886e710f6 0x2064175874b12f2 0x14c3bd88790022 0x8c410040dd8052) (w 0x5a4080c80301ff 0x74c2f98a311806 0x37418c80610e4a 0x5c05f86250a9a))))) (q (q (q (q (w 0x21ec2f0805110b6 0xbac3a589791276 0x206402d883f0ef6 0xd0402988790022) (w 0x77c06241038052 0xc8403087250206 0x18942a680dd0632 0x14442d8017017e)) (q (w 0x21e402d883f0ef6 0x1d2c49d897900a6 0x1d5431f87530e36 0xd04008881905d6) (w 0x316014887b0bc2 0x94c12486071755 0x153c43340dd8586 0x8bc04180fd10e6))) (q (q (w 0x1d44474811905ce 0xa41a0887b05d6 0x40e0a887eb0296 0x71456e82831059) (w 0x40c1868227045a 0x5a40a887eb003e 0x1d2c4bd824709de 0x1d5431f8749116a)) (q (w 0x146c008881905d6 0x95458541039006 0x22d449b80f70436 0xa443d82eb0e92) (w 0x21cc5858af08223 0x444416822f0106 0x21ec1758749126e 0x219a088c0290682)))) (q (q (q (w 0x182c297856904aa 0x1d244d389370942 0x49e014887b05d6 0x49c09f81a301f9) (w 0x1dec02f884f0222 0x18fc014887b01ba 0x25ec3a9871b0eaa 0x4440c82eb0e96)) (q (w 0x8142418214824f 0x1c54433412b82a2 0x46418280fd0106 0x1fac088812705d2) (w 0x1c3c40181030256 0xc460186a50de2 0x1dec114805f0192 0x25d43a489a71276))) (q (q (w 0xa443d80dd0bc2 0x1d4c38d87550c7e 0x2064175874b12f6 0x213c02988790022) (w 0x5bc0804103818a 0x20fc0e9854d02d2 0xd04008881900b6 0x29cc3f541018052)) (q (w 0x21e421984411616 0x404068802900a6 0x5c2ff84730e4a 0xe4c58a8b0110b6) (w 0x16c41f854d0206 0x213c01483411276 0x1d2c4bd88cd018a 0x21e4008881905d6)))))) (q (q (q (q (q (w 0x1dec090401780a6 0xbac3a5897b119a 0x14c43c80111032 0x20fc2aa88c70bf6) (w 0xd04008881900b6 0x31602980290c4a 0x346006847319a9 0x31406880bf10b5)) (q (w 0x1dec46680170c4a 0xa41a0805b107e 0x2064175874b12f6 0x4602988790022) (w 0xb3400bc1d301fd 0x16e0ab888e80a7 0x152062c175108d 0x4202ac0150c3a))) (q (q (w 0x66402580d18412 0x342025c28507d6 0x7d402a40ff87d6 0x9453740558c3a) (w 0x15407f4025800a 0xca00ec01d0096 0x1640214025804a 0xc2c1388349085e)) (q (w 0x76c08683a318ee 0x231c0be8a6f0b72 0x1542cc40438aaa 0x41c63b805d00ce) (w 0x29bc00a807503b6 0x5400e83eb0086 0x9421c80af000a 0xfcc56540058066)))) (q (q (q (w 0x8a002c3eb000a 0x1401940158c3a 0x761f68a6e800b 0xa442c680d51295) (w 0x1874458801500aa 0x5606882f3000a 0x54002823d0125 0x3092002c0050302)) (q (w 0x16d4068401580ca 0x8c30e80be8047 0xecc1d2853e8047 0x17406d85f6804b) (w 0x8c1f581db0022 0x187400a80208087 0x9cc08a80ef03ea 0x10c46388a10746))) (q (q (w 0xfac00284d903b6 0x5d2002c0330046 0x401480050bd6 0x42f58028802b) (w 0x5d400a81ba8043 0x40144005800a 0x6f404c85c4802b 0x289c16584870632)) (q (w 0x8e02d823915ee 0x9043fa8093050d 0x10e2e2805a8067 0x17fc39280530681) (w 0x20340b482b703ba 0x2524125824912ee 0x25ec019806f0112 0x8c41180430e96))))) (q (q (q (q (w 0x8e44687f500b6 0xce2b780cf0e85 0x251c53383a514fd 0x153430f85730bf2) (w 0x4c44e58a328097 0x47c16a81f903e6 0x153408e85730002 0x250c30f88910096)) (q (w 0x7a4114404b8a9a 0x156002852480a7 0x149a02cc0050a41 0x14226405d800a) (w 0x266002888a80cf 0x1892057c005110d 0x1414c40d1800a 0x36e002829681ab))) (q (q (w 0xa4a077c0051a99 0x1422c40ff800a 0x40e00282508203 0x96a086c005049d) (w 0x17940624005800a 0x4662f080ae8223 0x4208ec46d0021 0x179c014411f88d2)) (q (w 0x90404940018002 0x24e24782688053 0x8aa090c9a10ee5 0x2c11940098012) (w 0x49e18a82028017 0x30a003c0070279 0xbc53040c3814e 0x4ae4988224805f)))) (q (q (q (w 0x42098c3ef0021 0xe2c008413d87e2 0x51e25680108283 0x420abc4b10021) (w 0x121c008415d8916 0x59622d801082c7 0x420b8c4610021 0x3cc00840f581ea)) (q (w 0x5d6246801081e7 0x420bec46b0021 0x11441c7401188de 0x3e622880f88303) (w 0x4920d1c4510925 0x520d7c049043e 0x1d407141b58f9e 0x38e2b0833880eb))) (q (q (w 0x207a0ddc207196d 0x10c20dac1b50096 0x405741bd8692 0x53c0a580268003) (w 0x16a0e0c30f004f 0x11044b841cb8bc2 0x75e08c805a83ab 0x2d3457d8da102f9)) (q (w 0x47c6a2801083bb 0x78e24081e283cb 0x51e0ab814700c5 0x2b1c4b2873f021d) (w 0x56417c410f8596 0x5e40ae803e83cf 0x72a07cc11501f2 0x2cca000c0af0002))))))))) (q (q (q (q (q (q (q (q (w 0x179c05741cb87da 0x7a609b827a815f 0x58a0f5c141023d 0x50401f41f98bc6) (w 0x4e408e42018a76 0x80e0798a5a8273 0x32e24180cb0e19 0x14a055c2e10155)) (q (w 0x2f1402d40538efe 0x83e2f381308413 0x28ca10ec97701a1 0x6a4088421f9962) (w 0x16c000854d03f2 0x136427f4221884e 0x386070875c844b 0x36a110c2210131))) (q (q (w 0x5de12e825902ee 0x17ea113c5e30261 0x178c02d422b81a2 0x2d2c046810c8463) (w 0x872119c5ff039a 0x31bc1f6840d011a 0x8842fd85ff0a8a 0x88463780ee843b)) (q (w 0xdc10e85ff0a8a 0x3444bb85450442 0x3a201bc5ff0bf6 0xde01b821d884e) (w 0x8820cec2370339 0x91e2ff854518de 0x91c07788ab00d1 0x151406f822115ee)))) (q (q (q (w 0xdc11980370bfe 0x125c24c8870806f 0x3be0bc825c80d3 0xdc0bcc02903e1) (w 0x1c942aa828c8467 0x3a01bc233006e 0x77420342338bc6 0x13220eec13103ca)) (q (w 0x25dc2ff424780d2 0x92e046822b8456 0x93e3fa806914e5 0x5f20bcc1790495) (w 0x5da125c011169a 0x17fc2a2819d0476 0x3ba128c1790442 0x5e412887250476))) (q (q (w 0x884015840e81df 0x1cc0b4808b0882 0x3bc01b81798476 0xe4015840a84a3) (w 0x1cc0b482510057 0x3bc04584410476 0x5da01cc0370442 0x87401c40738b7a)) (q (w 0x8ec0db825c8073 0x884039840d0632 0x73404685ff0a8a 0x1514046819d0072) (w 0xe411085ff039a 0x5e401cc03901c2 0x9740b4802b006e 0xe404584410476))))) (q (q (q (q (w 0x1022015c221006e 0xaa01bc13103ba 0x4ec5494039834e 0x4c40a0811f0022) (w 0x3441198553091e 0x299c165803901be 0x8442240398056 0xe421382cb0043)) (q (w 0x2b4055402b8056 0x17fc15b8bc48073 0x22e502824a80e7 0x2360988bb7023d) (w 0x2fc0ea81f71991 0x386107888881bf 0x44c2068bb50021 0x2f1448c40ef8236))) (q (q (w 0xadc05f802b0227 0x65c206806f0bf6 0x2fc08c81f901a2 0x7fa08dc0d1111a) (w 0x178c07741778056 0x5dc05b85f71142 0x7e408d80d1111a 0x22403340b7911a)) (q (w 0x3cc125840d080e 0x5de0c985068237 0xadc015806f0225 0x5da0bcc11b0456) (w 0x32ec07f8cd30a1e 0x15e141805681ff 0x15c0f780550b61 0x13c17f80ff1472)))) (q (q (q (w 0xa8c15380f50842 0x92c1d4811f022e 0x10242068067176a 0x25dc1158b0102f2) (w 0x171c3a480b70236 0x522027c5e30056 0x12545d68bab1702 0x1bc2068bb5023e)) (q (w 0xadc58083930492 0x269c4bd811b0456 0x1e143a9871b0e92 0x25e442b863310e2) (w 0xac41185c70e96 0x22242f3804f1112 0x32c2027c1d7009e 0x4402ac20301ea))) (q (q (w 0x3d62f180578282 0x220c07fc571020d 0x3d442b887118ae 0x15c2e38749134e) (w 0x17fc58080570462 0x13e05b804f0a9a 0x13c0b18be703f2 0x315c0f0888281eb)) (q (w 0x21c42e38749134e 0x3d40fc805b10ae 0x2dc02781630e4a 0x3143b18810809f) (w 0x168c0e287411a06 0x35c06c84d9118a 0x1034203806f00ce 0x167c0f981fb0656)))))) (q (q (q (q (q (w 0xadc34b80ef05aa 0xac448854d0bfe 0x7c40b1804f016e 0x3c2f18067809e) (w 0x432027c04f00ce 0x47c21b8a05176a 0x32a033c08d02fa 0x44a046c4cd1722)) (q (w 0x224037822b056e 0x37404685ed050e 0x25ec38d863f119a 0x170c3a587530eaa) (w 0xfd448c85e10efe 0x13c0b18067092a 0x50466440b78056 0x764068821f0a9a))) (q (q (w 0x462062c163017e 0x55c0a380c5016e 0x13c015816300ce 0x2eac0858bc4816f) (w 0x25e438d8633011a 0x29cc0a8874b0ea6 0x16c3c280230b8e 0x31405b88891046)) (q (w 0x19c24a8157028e 0x13c01583f502c6 0x2702062c5e3016f 0x11dc36a40cb89ae) (w 0x366106800481af 0x222205bc5e7016d 0x13c06280b7003a 0x17fc10b8060803b)))) (q (q (q (w 0x7c40b587a70a9a 0x444015801d02c6 0x2ed40f24061803a 0x2de0b182870396) (w 0x232030c5e300c1 0x1fd424a815100f2 0xfd40b180b700ce 0x23342f587851046)) (q (w 0x1d4c5e2897b0e36 0x212415c80430e96 0x74030882300b6 0x89c00ec02b009e) (w 0x14f42b88882809f 0x269c0ed854d13c2 0x21c42e3874901c2 0x13c02d888d10ae))) (q (q (w 0x741f68ba10b72 0x13c113800e809f 0x5ca00ec01d0262 0x8ac1668b010652) (w 0xac24a817d01e6 0x15c580404f82c6 0x2fc068854d0bfe 0xac48c405782c6)) (q (w 0x11c2b6406180ae 0x182c02083c300cf 0x25b420a8a0101ee 0x24dc2f0886b1062) (w 0x171c3a489a7116a 0x8ac07982ae80f3 0x75450d40b782c6 0x2dc58082cf0652))))) (q (q (q (q (w 0x8aa05bc1630056 0x7542048b010112 0xb0404640898882 0x339c06e85ed018b) (w 0x8f405b82d70bc2 0x18fc030876d00f2 0x1d4c3aa897b0e36 0xfd402785c70e96)) (q (w 0x740b1808900ae 0x2ea4045840880c3 0x224030843300f3 0x74015816300ae) (w 0x1f5c0c040618bc6 0x22e0e980931466 0x15a030c0610231 0x1e2030c0610bc6))) (q (q (w 0x10cc01581630112 0x233450b808c80f3 0x13d2070c151013e 0x2dc16b8c2b018a) (w 0x5440708837047a 0x58c02780890fea 0x1e14015882307ea 0x1372027c87100b6)) (q (w 0xeec09f839b0732 0x11cc4cf8247029e 0x2fcc22080df119a 0x21c462a878506ae) (w 0x4fc268408980d2 0x1c6c0a880d701d6 0x5c40640b78ea6 0x2cf439285f302d2)))) (q (q (q (w 0x1fd422080df150e 0x220c25288cd016e 0x2fc2a68089053a 0x13c03485e71112) (w 0x208c00e835710e2 0x25ec4bc888d0f0a 0x25d43a489a70e96 0x1d5431f87530e36)) (q (w 0x5e01580610086 0x2eea027c05700f1 0x2c045d485ff0632 0x16c00b801d0126) (w 0x114658405780c2 0x90444481d30116 0x1c9453984950bce 0x2c04027805708e6))) (q (q (w 0x223400b80930046 0x5e00e806100b6 0x81c0d04023844e 0x1444181231702) (w 0x15742b88cb10412 0x15342ff8107056e 0x18fc62a85e71112 0x171c3a48755134e)) (q (w 0x16c3c2888d10e2 0x2e8401480231046 0xac00b813107da 0x8e2f28d88802f) (w 0x1dac037819b0fc5 0x254c124814502a2 0x233415b8095011a 0x20f42ff841701ba))))))) (q (q (q (q (q (q (w 0x249c0b585e50a9a 0x58c0f880230f4e 0x25ec00b801d07ea 0x1c6c3a489a70e96) (w 0x171c3aa863f0ea6 0x2042011c5e30056 0x5ac2f2854d00e6 0x58c01b840900de)) (q (w 0x8c219802b002e 0x5c08885e3003a 0x126c1584023844e 0xafc04684ef05b6) (w 0x11043fa81511412 0x1e141fa81630812 0x21c42f58b590572 0x1d4c38d8d25034a))) (q (q (w 0x1bc46687550c7e 0x10c3a5897b0492 0xac41188490572 0x10242f581628053) (w 0x92403780290866 0xae4021874b12f6 0xa601588231092 0x212401485eb0261)) (q (w 0x5e00e80170046 0x3a200ec21b0185 0x29bc011c01715fe 0x64c02e85008053) (w 0xccc3258c610b06 0x1d244d3801518aa 0x2bfc2dc8ae70b8a 0x2640148023002e)))) (q (q (q (w 0x137201bc01715fe 0x31542298477024e 0x9cc1db80e7092e 0xb3c5578545070a) (w 0x27dc3b781071216 0x541fa84e70b06 0x74622404583b6 0x264400a887f1066)) (q (w 0x22d44d3804515fe 0x1d2c4bc86bf0e92 0xdc1ab8ae70b8e 0xa401180170b72) (w 0x1d244d3801518aa 0x5c0148ae70b8e 0x35402c8b28803b 0x9ec13a83a10322))) (q (q (w 0x4dc1aa832906ba 0x1942c48b01118e 0xbcc14a830b06d2 0x740ed8aff0056) (w 0x25e435f89a7008a 0x2b9c2e3874b0e92 0xfb42de85b9002e 0x8c01b83570052)) (q (w 0x7600b8aff0132 0x12c010402383e2 0x8c00e80170043 0x1c404b80c6802f) (w 0x8e092810e803b 0xa61638ae100cd 0x2972015c8a10401 0x2a201bc4a9014e))))) (q (q (q (q (w 0x11633680fd05c2 0x2b1c08781591a35 0x8e11c8022809f 0x15e00b82d712da) (w 0x2284015803d191d 0xeec1de88ae807b 0xc4450f830e80b3 0x18623e8b9880bb)) (q (w 0x362032c63300bd 0x1a609482c50422 0x1d6a038c01715d5 0x299c5324073827a) (w 0x1e64a3817502ba 0x226013818f09a5 0x2992045c1210ee1 0x7d40ba815d1602))) (q (q (w 0x3442f185e5108a 0x1372046c88d0eb2 0x2b411486dd01ca 0x5b402880dd147a) (w 0x25ec49d89790942 0x300c0c44093926a 0x25e06482290d26 0x5ea053c15d03d5)) (q (w 0xc8c0b040b78a92 0x9c1f1830f017f 0x2dc0c7805f0112 0x1c6c31f86ed0a8e) (w 0x1d4c3aa89791276 0x192044c5c70e96 0x25431b40658a8e 0x2da41b040c38206)))) (q (q (q (w 0x30e06580c30106 0x25442980130205 0x25b4418826700a2 0x30c04585e1103a) (w 0x24ec45a89750bca 0x1d2c3a4875312f2 0x5c03980710b8e 0x34b409e8495011a)) (q (w 0x72404481348187 0x128c25080898ace 0x152c4ed40c58c12 0x1fbc2f686d5042a) (w 0x11c39c87530e36 0x128425180cf0de2 0x171c3aa863f035a 0x3040408a6881a3))) (q (q (w 0x18fc0d6818f01a2 0x1d243aa8135116a 0x20c443e85c70ad6 0x128c250849d018a) (w 0x2fc13b40818c12 0x17b436a830f042a 0x24ec06786f10fde 0x6b43a9871b0e96)) (q (w 0x2fe2e187550c7e 0x124059817f112d 0x2fc0d6818e8093 0x1d54474863f0092) (w 0x15ac2e181350ea2 0x1824040808910fa 0x128c250849504be 0x1a9402e40818486)))))) (q (q (q (q (q (w 0x2ce0238089804e 0x6b439a821b162a 0x17843bf883110fa 0x1d5449d88b50c7e) (w 0x1a642e1874b0e92 0xc3c03d80bc817f 0x17b40b680c7035a 0x1242f280950fde)) (q (w 0x23a44ba863f0862 0x1d4c3aa833312f2 0x170c49a874b0ea2 0x90c2f0877f10fa) (w 0x2bac04080bf0c0e 0x5c24a8d2d027a 0x20625084a30186 0x1dfc40e809310f9))) (q (q (w 0x1d2c24e86030bc2 0x1d5431f87530e36 0x30c0408aeb0b8e 0x13a040c5e3002e) (w 0xa2027c23d0596 0x20c420a860b0786 0x269c2f0886b12da 0x170c3a48937116a)) (q (w 0x30a4403402989ce 0x8a40bf88531806 0x2c544668c0900a2 0x182c039855d103a) (w 0x17843bf896d1062 0x24dc45a871b18fe 0x1d4c4bc893b12f6 0x170c014874b0e92)))) (q (q (q (w 0x28d413682568053 0x279c26f885302d2 0xbbc178805300c6 0x23402782cb05ae) (w 0x31fc3aa863f12f2 0x7c411e87530e36 0x2042f08b15002e 0x3c2029c74b1276)) (q (w 0x300c40381990122 0x233442982290a1a 0xccc029881d00a2 0x339420a8095162a) (w 0x256c2f0886b03e2 0x25ec49d8979011a 0x31fc3a489a70e96 0x14e04087530e36))) (q (q (w 0x4f42f080cb1085 0x1c401485e500a6 0x222014c5c30102 0x3dc2b48b870192) (w 0x21f458a860b035a 0x31fc3bf896d1062 0x22d438d863f0bc2 0x1d4c3aa893b126e)) (q (w 0x2bac2e1874b0e92 0x9dc05e813280a7 0x18140ca877f035a 0x9e2038c24310fa) (w 0xb5c0bf810f04fe 0x23a4038860b09da 0x17943aa863f0ea2 0x2c5404a8c7f047a))))) (q (q (q (q (w 0x269c672886b1276 0x7c42f0887d15e2 0x24dc3a9871b15d6 0xa4029874b0e92) (w 0x4ba038c0170102 0x233411482770146 0x65458a8071103a 0x24ec4bc886b19ca)) (q (w 0x31fc4d3874b12f6 0x2bc43bf87530e36 0x5c57585e110fa 0x1d2449b80810052) (w 0x6b405e830e80e3 0x51c02485ed0113 0x90c02b802305de 0x1d5431f875111d2))) (q (q (w 0x1d4c38d8c7f0bca 0x5b4038813d0efe 0x14c0f885e110fa 0x5c040802915d6) (w 0x1fba02bc74b12f2 0x2a1419682050106 0x207402888cd0452 0x1dfc038816d00ae)) (q (w 0x24ec4bc80530bc2 0x31fc4ba874b12f6 0xa457587530e36 0x178c2e180170102) (w 0x54413e8a9e8053 0x54404f81b280a7 0x1d4c4ba8749116a 0x7c14487aa80af)))) (q (q (q (w 0x14340d280570fea 0x36c026405790ae 0x422026c0c11282 0x25e413380b7014a) (w 0x1d2445a874b1276 0xe4038c7550c7e 0xe63a58979163a 0x41410a82e1053d)) (q (w 0x13401c8481029e 0xb2c0a18057101a 0x1e1404682430472 0x1d4c38d89751112) (w 0x24ec58a87550c7e 0x20dc00b88650e96 0x130c0dc40398052 0x3f40558add0622))) (q (q (w 0x2e6c466805f015a 0x1ac24d80390606 0x22d44bd878510e2 0x1d5431f8749134e) (w 0x1d2c49d8b1503e2 0xa441b801710ca 0x15f42608880809b 0x1d2c49d832311ba)) (q (w 0x1fd202bc7510dce 0x15c42b82050026 0x1d2c4bd893b0f0a 0x6a009c75312ea) (w 0x24bc4a9801b87ee 0x4c4a4816f00fa 0xc405c86f10c8e 0x1cc48c8b9b119a)))))))) (q (q (q (q (q (q (w 0x1e14046804d027a 0x1c6c3a8869b12f6 0x1d2c49d8b150ea6 0x4e00b802910ca) (w 0x215c2bd850d0109 0x13c0a182f105de 0x191c00d404d90ca 0x1f449789530de2)) (q (w 0x25240b780310172 0x1c6c3a8869b1736 0x1d2c49d8b150ea6 0x6c02688228037) (w 0x4c05a880d163a 0x21943c2808d03e2 0x25e40148889002e 0x152434840138e96))) (q (q (w 0x8c16b80888063 0x321a027c2430536 0x3ea040c0bd0192 0x120403d84d30136) (w 0x2160a8871b12ea 0x18fc3a589790061 0x6c43b040318eaa 0x20405681a5170e)) (q (w 0x1e1441b8ac9010a 0x18fc3a888e90ea6 0x1d2c4bc85470eaa 0x21644181510062) (w 0x31c60880950379 0x120403d806307fe 0x8c02782f105de 0x24ec3c28151010a)))) (q (q (q (w 0x1d5431f875312ea 0x25e44328547092a 0x90c09e84110e96 0x5740d540238536) (w 0x33dc59c8257010e 0x18e11c82cb0512 0x21c40dd814d153d 0x8c01880bd015a)) (q (w 0x24ec3c2815103c6 0x1d5431f875111d2 0x25e443288830a8e 0x852011c2430e96) (w 0x4d401386f1031e 0x269c24f8195019e 0x1ee3a9871b0e92 0x2e1c0f682a5033d))) (q (q (w 0x4f402488370ec2 0x2c7465c807b10e2 0x8c3fa8063101a 0x12543a888e90f0a) (w 0x1d2c4bc88830a8e 0x5c43281430bd2 0x1b40014023811a 0x158c0e386790826)) (q (w 0x1d5424f807b01da 0x151c05c875111d2 0x2e6c032867f0c66 0xe3a589791276) (w 0x3f42b083c11269 0x20dc564822d141e 0x1fd400188710106 0x19144068057040a))))) (q (q (q (q (w 0x324056801b0d4a 0x24645cd863300ca 0x151c0f885e90046 0x22243c280131106) (w 0x25e400b802910ca 0x23a43a5897b1276 0x18fc3a989750ea2 0x84c41b40038eaa)) (q (w 0xc40278081027e 0x1d44474878509a2 0x1c6c63f87550c7e 0x21942a382430ea6) (w 0x4e14d874b12f2 0x4f402481af028d 0x1c413183068047 0x203419e87150386))) (q (q (w 0x1ac52f80630072 0x13441b8bf3014a 0x1cc4388a5d115e 0x1d4434d8785011a) (w 0x1c6c63f8749134e 0x2c540f882430ea6 0x1d2c49d88890006 0xc600b802910ca)) (q (w 0x1e1452f806900a5 0x1c6c63f87550c7e 0x1d2c49d8b150ea6 0x1d244d38883032a) (w 0x2f409980fc8073 0x203458e8cb900be 0x65401c87f500c6 0x1d4447489790f0a)))) (q (q (q (w 0x1d5431f8749134e 0x90c3a9871b18fe 0x220c3a5893b162a 0x1cbc2b080268073) (w 0x203441b8b1d1972 0x5443fa80630046 0x220c01c88710026 0x17a458a81430062)) (q (w 0x22243c2808d03e2 0x25e400b802910ca 0x1d44474874b1276 0x81c13240138006) (w 0x24bc09a8045048a 0xd4005833d01a6 0x269c45a893b10ca 0x17c3aa863f0e92))) (q (q (w 0x1d2c4bd88cd015a 0x297c43880a50f0a 0x203405a883700d6 0x29743a489a70036) (w 0x25ec43888cd115e 0x1d4c38d8c7f0f0a 0x21943a5893b162a 0x208c00b8003011a)) (q (w 0x15f2005c0290026 0x54400e89df037e 0x1d4c4ba874b12f6 0x91426384ee803b) (w 0x237452580bb06ca 0x6405888571822 0x2d441b801d0fea 0x1d44373801b101a)))))) (q (w 0x32435287550c7e 0x25ec46680ad0c8a 0x1d2c49d8b150f0a 0x31fc046800b10ca) (w 0x21943a9871b0006 0xa40098823002e 0x17 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1917048),(1,13909989074533335425114),(2,1144040757645918246),(3,3136288802389744779285),(4,2804139310576415580188),(5,13909989074540717613146),(6,4464526443736230887428),(7,139650460008539),(8,990907380299677786),(9,13909989074537362169946),(10,2089050),(11,213),(13,113945722993579745765302276),(16,17114685626),(17,108206793779719254123012186),(18,1071985918763180202),(19,2878034374362090708996),(20,139653681242233),(21,8781708649254536577114),(23,1878051627853119541),(25,4649079464412796272670),(27,572023678968455199),(30,71939757254719553597046874),(31,13691617436),(32,945879886450987580949627650103),(33,25235013758),(35,222656339492894),(37,17114734827),(39,435597156961521833711085163128343991910404),(40,881516071130447493340382797828),(42,1085496715363180634),(44,66526292615247),(45,17046683768),(46,11807285335548781461536),(47,1747438439814627332),(48,1531273906789720093),(50,117278939066331404077072388),(51,4095654622004349616158),(58,9408902456310708535483),(60,140753260421210),(64,6490559257585848957441069889585156),(65,118209782292633),(69,1474565),(70,2081008),(71,1144014372990345268),(75,20106723559848048080239681061846745092),(76,1966200),(78,1153061708514386107),(83,1058467972317290586),(84,10256632915856673923090),(86,1769956437951479812),(87,15704457307),(89,6490564214786541231118873778176004),(92,1783467236833591300),(93,66526158331924),(94,22971841336692315527544836),(100,1823999633479925764),(102,220457316237342),(113,1612347497383583817),(123,14094708658023879335983),(124,995395034525450395),(126,213860246470686),(127,1085497268340842683),(128,963872581147476026),(131,130857723322555),(136,12483289208),(142,999920077112557658),(149,3992318009458870560380667316717013192893964318),(150,108310016204820),(154,215509513912350),(156,8191345271708555927642),(158,14430134362),(159,24483625881584896529629188),(160,129206375243866),(163,122609976328282),(169,139650460467263),(170,76775607935975732257636522),(173,886396200772389714499414933508),(174,14832738394),(175,1387155418031357971),(178,121510196502618),(179,139650459721786),(182,195721190613069),(184,122609708130394),(186,14832345178),(190,999920077649428570),(194,6896229738623997239903726631813124),(197,1324114368627277863),(198,66526561083412),(202,188023401275471),(209,995412079572910171),(212,129757137559733),(214,175929981124653),(216,1765463285496799278),(218,17114234932),(223,3136257270044453732370),(224,792305202000310216573531291652),(231,130857387352135),(235,17047568504),(241,186922681212953),(243,846779546430906522),(244,7010587004609114661019),(248,1917114),(254,11363613230904304435253),(258,6896781920933711382196289064345604),(266,12988021087948956565536),(268,1085496718316462281),(269,170431214968879),(273,13134568215973757943826),(274,129206710657205),(276,4021867631413578399748),(278,1369121227842879528),(279,1085496718316200105),(280,17046634587),(282,132506923622569),(294,15385070996816761626652),(295,76774685436608920995725403),(297,175926021627933),(313,129205234262170),(340,186923084324941),(349,1058472920119435445),(380,846779546430947482),(430,129758144315579),(474,12988039103448051523661),(621,1585317102452645968),(663,188023938146383),(675,195720251088973),(707,102765631471777043826049109),(793,195720250826797),(799,3547457),(814,1819523525804507194),(822,3186967),(827,193520355475481),(873,3219821),(874,207264116482073),(879,14647174204573161676866),(909,3514721),(928,139650057699387),(942,15772303541),(985,8560118005450527793189),(1111,66526762426438),(1114,3383607),(1116,66524614680614),(1126,20669964333),(1128,129208120131762),(1133,1396172513494884393),(1140,3481959),(1163,846777897163571373),(1176,5),(1178,66527836299334),(1179,3383679),(1181,3416405),(1190,102816485245076),(1191,66526628192324),(1193,66524480446500),(1197,22817710085),(1200,121504155738132),(1201,66527836299302),(1210,3514649),(1212,3416421),(1213,3416373),(1235,3383639),(1264,1540287703718486089),(1266,8121057348),(1267,195720318197833),(1287,175925551824927),(1304,8121057316),(1310,195733739708461),(1312,15838453821),(1326,66526762426390),(1332,66526628192276),(1343,130857723322570),(1366,66526628192329),(1371,128657088274516),(1379,104466155479210),(1380,1612347497383387183),(1392,170431751839791),(1400,1720444883556876335),(1408,13691756731),(1418,22817710157),(1449,169330495365149),(1454,544986138151395347),(1475,544992183921860649),(1485,186922681409565),(1491,10256777031044749778965),(1535,1085498367852429514),(1537,66527701671977),(1544,1144030867007455301),(1558,1441321209710420013),(1599,193520355418141),(1607,129757137698997),(1624,132507192090782),(1682,1144016572014461054),(1685,72846488485888830205403332),(1700,67405510600343111440179366),(1716,126456320483430),(1726,1035927978377003071),(1732,963872583362273338),(1738,1396172513293557801),(1743,116560715833428),(1752,1058458075168858268),(1756,1585318752055582791)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2108301 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x146c14187b302bd 0x20dc054801f12c6 0x4ac3fa8563101a 0x52c0a880270036) (w 0x65442b813f09a2 0x24ec4388a5d13c2 0x269c3a888e912f6 0x19b42a386330e92)) (q (w 0x1d4c38d8c7f00ca 0x21943a589790f0a 0x1f405d82048033 0x25d43a5897b1276) (w 0x4b41bf401d8ea6 0x146c21d801f000e 0x24d442b8333067e 0x283c09a856101c6))) (q (q (w 0x1d444748ac9045a 0x7e40687550c7e 0x1fd400f8083106d 0x6400d880d003a) (w 0x18cc06480ad0d4a 0x208c00588830a8e 0x2340018c7f0026 0xa443288890f0a)) (q (w 0x1c6c3a58979002e 0xa444485e70ea6 0x19a001c1d70b86 0x22bc2978ae10082) (w 0x2e24e80370c16 0xaa009c47f0769 0x504647817503a2 0x15c426a8bff0a7a)))) (q (q (q (w 0x6604680030a9a 0xbe40ba815d1b61 0x153402a82cb0352 0x128425180b28037) (w 0x15a40138080803f 0x6b400f860b18fe 0x1c6c31f818702da 0x1d5445c8979126e)) (q (w 0x2e1c3a587490ea6 0x20943ba88410b96 0x646cf82430bca 0xc00d8153002e) (w 0x153407f4027811a 0x20e2014c003011a 0x2c028883d0432 0x14a42f288251022))) (q (q (w 0xa46cf81530116 0x24ec4bc808d0006 0x269c45a89370e96 0x5c01385c70e92) (w 0xc658082728057 0x1d5431f801f0726 0x182c2ae8106803f 0x6b410d801f006b)) (q (w 0x22c414885d11b6 0x18fc3a488b5126e 0x5c01385c70eaa 0x2342a680550056) (w 0x2e9c4b0401f8006 0xde24a84a302fa 0x7401b80f70315 0x19bc3478c03027a))))) (q (q (q (q (w 0x30b4056822910d2 0x2c13282671736 0x22c417881b162a 0x24dc3a5897b1276) (w 0x18fc3a489a7116a 0x29a200ec5c70eaa 0x1740a884c3174e 0x33402386730d4a)) (q (w 0xd401bc4a10946 0x2c46d82670436 0x269c45a89370a52 0x171c3aa863f0e92) (w 0xd6001808d0a9a 0x13741268a4103f9 0x6b45cd80398452 0x7401a880f162a))) (q (q (w 0x25e40458529003e 0x18fc3a5897b1276 0xac01385c70eaa 0xc046854d00aa) (w 0x7e04b8962803b 0x20a45cd8a3d0026 0x35f417382e5011e 0x14a400e86050c0e)) (q (w 0x24ec4bc808b0006 0x1d4c38d874b12f6 0xac00b80270b8e 0x15a405081848027) (w 0x182c26e822307ee 0x86c01b8229001a 0x236c0d68b151736 0x2044420800b04ce)))) (q (q (q (w 0x25e404585e5104a 0x22d449b874b1276 0x1d5431f8749134e 0x4c0a98d9f0b8e) (w 0x14a400b80270056 0xa4692400b8006 0xc04682350032 0x19740b680c8801b)) (q (w 0x6c4118b9b147a 0x25e43c285290536 0x172c3a5897b1276 0x661148a308027) (w 0xaf418740098012 0x2c54004401b829e 0x7f411489e48013 0x2415c816d005e))) (q (q (w 0x21240d68d950036 0x34441801302a6 0x24ec4bd88b50c7e 0x1d2c3a4875512f2) (w 0x1e1443288370b96 0x14a404680170016 0x5041ae400b8006 0x153402a8031001b)) (q (w 0xaec0b28c8e8027 0x8bc29d87410282 0x762a6857109aa 0xc00980171b3d) (w 0x16e401e4027811a 0xa6647803b014e 0xaec29d817102ca 0xae2a6857109aa)))))) (q (q (q (q (q (w 0x4f46c481cf0201 0x15c400e823f11a2 0x4c6b480358026 0xde04680030016) (w 0x362401dc13d0eb9 0x15a405e81c0807b 0xf4578860b18fe 0x90c3ba81ad02da)) (q (w 0x1d2449b874b12f2 0x1d5431f87530e36 0x24c40b6805e8083 0x3f42e3874b12f2) (w 0x57401f81df008b 0x1794020404782ea 0x23400180130b8e 0xe201bc037004e))) (q (q (w 0x1dd40d6825302da 0x1d2c4bd89791022 0x17942e187550c7e 0x15342948027006e) (w 0x9e04680030026 0x50465881e90239 0x8dc2a68c8f0052 0x11cc6dc8046806f)) (q (w 0x170c3a9871b18fe 0x323c0a08a7e8073 0x466a480108083 0x15dc65881470276) (w 0x323c01b81410082 0x258c275817f0072 0xb5c2a6803d0c0a 0x1d4447482e905ce)))) (q (q (q (w 0x4c01588410b86 0x4c16f883b05be 0x5b4466801e8057 0x24ec4bd8b9b0c0a) (w 0xd43a5884112f2 0x20ec01588110b8e 0x9c16f82e70eea 0x4c1308529002e)) (q (w 0x7e04680030016 0x2b401186d50fe9 0x15bc24f873d10e2 0x1d444748785008a) (w 0x245a011c3c50b86 0xc440a887f504fe 0x17cc01f80230416 0xa4239817502ba))) (q (q (w 0x18fc44185290aba 0x8dc03c85c30eaa 0x4e46584023892a 0x323c01b80290282) (w 0xec43840278a9a 0x60c004402b893e 0xf04013802b008e 0x8c00284eb02fe)) (q (w 0x1e142a68529092a 0x1d44474874b1276 0x4c424801b0486 0x1d5431f8883035a) (w 0x34ac60840098b86 0x50411484dd0632 0x15342948c8f0726 0x9fc2c340238f0a))))) (q (q (q (q (w 0x11cc2f986770fea 0x6c0d680090046 0x24ec4bc80131092 0x18fc3a9871b0e96) (w 0x1e443285c30eaa 0x5fc0024009846e 0x153401480270aba 0x8e1e280328037)) (q (w 0x53c2a589e70429 0x11c36986ed005a 0x13ac1e081b101fa 0x57401f81df0046) (w 0x125400d847302ea 0x1d2c4bc88830a52 0x1d4c38d875111d2 0x212416d82dd0b86))) (q (q (w 0x153402040238026 0x4ec0bf8010804f 0x15dc6588005028e 0x6c0a080270aba) (w 0x13aa002c54d191e 0xe402384c9077e 0x8c63f800508e6 0x2416b82dd05b6)) (q (w 0x4c424801d1106 0x1d44474808d0016 0xc2e187530e36 0x1600f801710ca) (w 0x1dc1118b150451 0x23345a982b90492 0x24ec4bd80051046 0x21242e1874b12f2)))) (q (q (q (w 0x5c00f878510ca 0x23400180130a52 0x23402a8030800b 0xc2a6800d0006) (w 0x1402d8111011a 0x68a004c5e3000b 0xacc0aa8115004a 0x29a4037894d02b2)) (q (w 0x8e4239800910ca 0x153400b82cb0352 0x59c002808d0006 0x2e0028231000a) (w 0x6fc16083250031 0x1fc03b802f129e 0x10c0c684750e96 0x178c3c288651046))) (q (q (w 0x46118800d8a52 0x5c00885eb0015 0x13a005c0050006 0x93c3fa815103c6) (w 0x8dc165825904fe 0x1bc23a87850016 0x2c543aa863f031a 0x21942e3874b1276)) (q (w 0x3c00b8009000a 0x1411880050012 0xc00b800c8013 0x141188009000a) (w 0x3e417b8ac68007 0x28c42a281a902b2 0x1bc4a6816903ce 0x179c165885f031a))))))) (q (q (q (q (w 0xc00a801703e2 0x260258860800b 0x2e00280170006 0x2c00184750029) (w 0x151403a8224801b 0x1bc4a6816909be 0x1d2c4bc893b07f6 0x1400682cb0b86)) (q (w 0xa005c00b0006 0x1600580050042 0x12c04c40018002 0x600280030002) (w 0x1b7a002c61f0139 0xb0426d80b900b2 0x1d4c45789530e36 0x1fc192831f037e))) (q (q (w 0x253c5ae85c7092e 0x1dfc4358aad14d2 0x5c55b85e708ea 0x400181b5002a) (w 0x5c55b400b89ce 0x2212006c003002a 0x2c0f885e7000a 0x56a002c003002a)) (q (w 0xfe446682a9063e 0x179c23a887d16ba 0x23a4006895b00c2 0x1d2c3a8893b12f6) (w 0xc0da80150b8e 0x1a002c0050002 0x25ec154831f119a 0x24ec23a83f9031a)))) (q (w 0x540da85c70e96 0xc00b80050012 0x12c05740018002 0x26400180150002) (w 0x2 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h32 h44 h48 h50 h52 h56 h58 h59 h61 h64 h81 h114 h122 h123 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2108301 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4038,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1105,Z2150,Z3211⟩,⟨⟨Z442,Z4155,Z442,Z442⟩,Z1405,(R u48 Z2342 48),Z3443⟩,⟨(R u6 Z635 6),(R Z1585 u96 96),(R Z2641 u123 123),Z3718⟩,⟨Z903,Z1850,Z2841,(R Z3931 u56 56)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4060,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u71 Z1155 71),Z2201,Z3295⟩,⟨Z486,Z1456,(R u48 Z2390 48),Z3545⟩,⟨Z682,(R u50 Z1705 50),(R Z2695 u114 114),Z3776⟩,⟨Z942,(R u70 Z1935 70),Z2889,Z3973⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4084,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u121 (R u81 Z1260 81) 121),Z2264,Z3341⟩,⟨Z527,(R u32 Z1492 32),(R u48 Z2437 48),Z3593⟩,⟨(R u71 Z732 71),Z1760,(R Z2751 u125 125),Z3824⟩,⟨Z1001,(R u7 Z1976 7),Z3052,Z3995⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4119 u56 56),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1322,Z2313,Z3390⟩,⟨Z577,(R u32 Z1539 32),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3652⟩,⟨(R u81 (R u65 Z834 65) 81),(R (R Z1823 u44 44) u52 52),Z2818,Z3875⟩,⟨(R u6 Z1060 6),(R u48 Z2022 48),(R u61 (R u57 Z3116 57) 61),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4044 u56 56),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1118 7),(R Z2166 u122 122),Z3231⟩,⟨⟨Z460,Z4161,Z460,Z460⟩,Z1415,Z2362,Z3491⟩,⟨(R u6 Z651 6),(R u32 Z1601 32),(R Z2646 u123 123),Z3724⟩,⟨(R Z919 u17 17),Z1880,Z2846,Z3943⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4066,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u32 Z1168 32),(R Z2217 u123 123),Z3318⟩,⟨Z495,Z1462,Z2401,Z3564⟩,⟨(R u7 Z703 7),Z1730,Z2700,Z3783⟩,⟨Z954,(R u70 Z1944 70),Z2902,Z3981⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4089,(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R (R Z1292 u25 25) u28 28) u58 58),(R Z2271 u112 112),Z3357⟩,⟨(R (R Z551 u28 28) u44 44),Z1513,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3613⟩,⟨(R u48 Z746 48),Z1777,(R u50 Z2760 50),Z3858⟩,⟨(R (R Z1027 u5 5) u17 17),(R u71 Z1991 71),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4003⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4126,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R (R Z1346 u25 25) u28 28) u59 59),(R Z2323 u125 125),Z3415⟩,⟨(R Z601 u5 5),(R u32 Z1544 32),Z2613,Z3661⟩,⟨Z845,Z1828,Z2823,Z3885⟩,⟨(R u6 Z1074 6),(R Z2061 u112 112),(R u61 (R u57 Z3123 57) 61),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4049,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1130 7),Z2170,Z3247⟩,⟨(R (R Z469 u66 66) u73 73),(R Z1422 u96 96),(R u126 Z2374 126),Z3501⟩,⟨(R u70 Z664 70),(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2681,Z3754⟩,⟨(R u81 Z926 81),(R (R Z1901 u69 69) u97 97),Z2853,Z3951⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4072,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1202,(R Z2222 u123 123),Z3322⟩,⟨Z507,(R Z1478 u125 125),Z2421,Z3570⟩,⟨(R u71 Z717 71),(R (R Z1745 u66 66) u114 114),Z2729,Z3789⟩,⟨(R (R Z975 u28 28) u52 52),(R u70 Z1950 70),Z2908,Z3985⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4107,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1301,Z2276,Z3376⟩,⟨Z561,(R u126 Z1525 126),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3619⟩,⟨(R u48 (R u32 Z758 32) 48),(R (R Z1794 u67 67) u97 97),Z2783,Z3862⟩,⟨(R u81 Z1037 81),(R u71 Z1999 71),Z3096,(R Z4007 u56 56)⟩⟩,⟨⟨⟨Z424,Z4131,Z424,Z424⟩,Z1365,(R Z2328 u125 125),Z3425⟩,⟨Z610,Z1572,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3696⟩,⟨(R u50 Z863 50),Z1835,Z2833,Z3907⟩,⟨(R u70 Z1089 70),(R u121 Z2102 121),(R u126 Z3199 126),(R Z4028 u56 56)⟩⟩⟩,⟨⟨⟨⟨Z162,Z4054,Z162,Z162⟩,(R u71 Z1148 71),(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R Z3260 u123 123) u125 125)⟩,⟨Z478,(R Z1427 u96 96),(R u48 Z2385 48),Z3510⟩,⟨(R u70 Z673 70),Z1693,Z2691,Z3760⟩,⟨Z933,(R u6 Z1921 6),Z2857,Z3961⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4078,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u121 Z1249 121),Z2257,Z3333⟩,⟨(R (R Z522 u67 67) u73 73),(R u32 Z1482 32),Z2427,Z3577⟩,⟨(R u71 Z726 71),Z1752,Z2742,Z3816⟩,⟨Z992,(R u7 Z1962 7),(R u121 Z2942 121),Z3991⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4113,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1318 u122 122),Z2306,Z3384⟩,⟨Z569,(R u32 Z1535 32),(R u121 (R u81 Z2532 81) 121),Z3632⟩,⟨(R u81 (R u65 Z824 65) 81),Z1800,(R u126 Z2794 126),Z3867⟩,⟨Z1045,(R u71 Z2004 71),(R (R Z3100 u122 122) u123 123),Z4013⟩⟩,⟨⟨⟨Z433,Z4137,Z433,Z433⟩,(R Z1373 u123 123),(R u48 Z2333 48),Z3434⟩,⟨(R (R Z628 u69 69) u73 73),Z1578,Z2627,Z3712⟩,⟨(R u81 Z876 81),Z1846,Z2837,Z3917⟩,⟨(R u70 Z1097 70),(R (R (R Z2138 u41 41) u44 44) u58 58),(R u126 (R (R Z3206 u122 122) u125 125) 126),Z4033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z4039,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,Z1110,Z2156,(R u61 Z3225 61)⟩,⟨⟨Z443,Z4157,Z443,Z443⟩,Z1409,(R Z2354 u62 62),Z3445⟩,⟨(R u6 Z644 6),(R u32 Z1589 32),(R Z2642 u123 123),Z3719⟩,⟨Z905,Z1851,Z2843,Z3933⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4062,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u71 Z1156 71),Z2203,(R u126 Z3301 126)⟩,⟨Z487,Z1457,(R u48 Z2392 48),Z3548⟩,⟨Z686,(R u50 Z1707 50),(R Z2696 u114 114),Z3778⟩,⟨(R Z949 u67 67),(R u70 Z1938 70),Z2890,Z3977⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4085,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1269,Z2265,Z3351⟩,⟨Z528,(R u32 Z1493 32),(R u48 Z2439 48),Z3602⟩,⟨Z735,Z1763,(R Z2752 u125 125),Z3825⟩,⟨Z1002,(R u7 Z1977 7),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3996⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4120,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1339,Z2315,Z3410⟩,⟨Z578,(R u32 Z1540 32),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3653⟩,⟨(R u81 (R u65 Z835 65) 81),(R (R Z1824 u44 44) u52 52),Z2819,Z3880⟩,⟨(R u6 Z1069 6),(R Z2034 u56 56),(R u61 (R u57 Z3117 57) 61),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4045,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1120 7),(R Z2167 u122 122),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z463,(R Z4162 u56 56),Z463,Z463⟩,Z1416,(R u126 Z2363 126),Z3495⟩,⟨(R u6 Z653 6),(R u32 (R Z1608 u28 28) 32),Z2678,Z3735⟩,⟨(R Z921 u17 17),Z1886,Z2847,Z3945⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4067,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u32 Z1174 32),(R Z2219 u123 123),Z3319⟩,⟨Z496,Z1468,Z2408,Z3566⟩,⟨(R u7 Z704 7),(R (R (R Z1742 u66 66) u97 97) u114 114),(R u61 Z2702 61),Z3784⟩,⟨Z957,(R u70 Z1946 70),Z2903,Z3982⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4102,(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R (R Z1293 u25 25) u28 28) u58 58),(R Z2272 u112 112),Z3372⟩,⟨(R (R Z552 u28 28) u44 44),(R u126 Z1514 126),(R u48 (R Z2457 u44 44) 48),Z3614⟩,⟨(R u48 (R u32 Z749 32) 48),Z1778,(R (R Z2777 u56 56) u62 62),Z3859⟩,⟨Z1032,(R u71 Z1993 71),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4004⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4127,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R Z1347 u28 28) u59 59),(R Z2325 u125 125),Z3417⟩,⟨(R Z602 u5 5),Z1552,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3670⟩,⟨Z856,Z1830,Z2824,Z3900⟩,⟨(R u6 Z1076 6),(R Z2062 u112 112),(R u61 (R u57 Z3124 57) 61),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4051,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1139 71),Z2188,Z3257⟩,⟨(R (R Z472 u66 66) u73 73),(R Z1423 u96 96),(R Z2377 u112 112),Z3505⟩,⟨(R u70 Z667 70),(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2682,Z3756⟩,⟨(R u81 Z928 81),Z1905,Z2854,Z3955⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4073 u56 56),(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1210 u96 96),Z2251,Z3324⟩,⟨Z510,(R Z1479 u125 125),Z2422,Z3572⟩,⟨(R u71 Z720 71),Z1746,Z2732,Z3791⟩,⟨(R (R Z976 u28 28) u52 52),(R u70 Z1951 70),Z2909,Z3986⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4108,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1307,(R Z2298 u41 41),Z3378⟩,⟨Z562,(R u126 Z1526 126),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3620⟩,⟨(R (R Z789 u96 96) u112 112),(R (R Z1795 u67 67) u97 97),(R u126 Z2787 126),Z3863⟩,⟨Z1039,(R u71 Z2000 71),Z3097,(R Z4008 u56 56)⟩⟩,⟨⟨⟨Z425,Z4134,Z425,Z425⟩,(R Z1370 u123 123),Z2329,Z3427⟩,⟨Z616,Z1573,(R (R Z2619 u52 52) u59 59),Z3707⟩,⟨(R Z866 u17 17),Z1837,Z2834,Z3909⟩,⟨(R u70 Z1091 70),(R (R Z2112 u73 73) u97 97),(R u126 Z3200 126),Z4029⟩⟩⟩,⟨⟨⟨⟨Z163,Z4057,Z163,Z163⟩,(R u71 Z1150 71),(R (R Z2195 u44 44) u59 59),(R (R Z3263 u123 123) u125 125)⟩,⟨Z480,Z1428,(R u48 Z2387 48),Z3512⟩,⟨(R u70 Z676 70),(R u50 Z1696 50),Z2692,Z3762⟩,⟨(R u81 Z935 81),(R u6 Z1923 6),Z2858,Z3967⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4079,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u121 (R u81 Z1251 81) 121),Z2258,Z3335⟩,⟨(R (R Z524 u67 67) u73 73),(R u32 Z1483 32),(R Z2430 u112 112),Z3578⟩,⟨(R u71 Z727 71),Z1754,(R Z2747 u125 125),Z3817⟩,⟨Z998,(R u7 Z1965 7),(R u121 Z2943 121),Z3992⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4114,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1319 u122 122),Z2307,Z3385⟩,⟨Z574,(R u32 Z1536 32),(R u50 Z2560 50),Z3642⟩,⟨(R u81 (R u65 Z828 65) 81),Z1803,(R Z2802 u114 114),Z3868⟩,⟨(R u81 Z1048 81),Z2005,(R (R Z3101 u122 122) u123 123),Z4014⟩⟩,⟨⟨⟨Z434,Z4139,Z434,Z434⟩,(R Z1374 u123 123),Z2334,Z3437⟩,⟨(R (R Z631 u69 69) u73 73),Z1579,Z2630,Z3713⟩,⟨Z882,Z1847,Z2838,Z3921⟩,⟨(R u70 Z1100 70),(R (R (R Z2140 u41 41) u44 44) u58 58),(R u126 (R (R Z3207 u122 122) u125 125) 126),Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4042,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1113 7),Z2161,(R u61 Z3226 61)⟩,⟨⟨Z446,(R Z4158 u56 56),Z446,Z446⟩,Z1410,Z2360,Z3446⟩,⟨(R u6 Z648 6),(R u32 Z1590 32),(R Z2644 u123 123),Z3721⟩,⟨Z907,Z1852,Z2844,Z3937⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4063,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1158,Z2209,(R (R Z3315 u96 96) u112 112)⟩,⟨Z490,Z1459,Z2393,Z3550⟩,⟨(R u7 Z691 7),(R u50 Z1710 50),(R Z2697 u114 114),Z3780⟩,⟨Z951,(R u70 Z1940 70),Z2896,Z3979⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4086 u56 56),(R u7 Z287 7),(R u7 Z287 7)⟩,Z1286,Z2269,Z3352⟩,⟨Z532,(R Z1506 u62 62),(R u48 Z2444 48),Z3609⟩,⟨Z739,Z1768,Z2753,Z3830⟩,⟨Z1003,(R u7 Z1978 7),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3997⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4122,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R (R Z1344 u25 25) u28 28) u59 59),Z2317,Z3412⟩,⟨Z579,(R u32 Z1541 32),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3654⟩,⟨(R u81 (R u65 Z837 65) 81),(R (R Z1825 u44 44) u52 52),Z2820,Z3881⟩,⟨(R u6 Z1071 6),Z2049,(R u61 (R u57 Z3118 57) 61),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4047,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1127 7),(R Z2168 u122 122),Z3245⟩,⟨⟨Z466,(R Z4164 u56 56),Z466,Z466⟩,Z1417,(R u126 Z2365 126),Z3498⟩,⟨Z656,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2679,Z3746⟩,⟨Z923,Z1892,Z2849,Z3947⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4068,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1186 u56 56),(R Z2220 u123 123),Z3320⟩,⟨Z500,(R Z1476 u125 125),Z2419,Z3568⟩,⟨(R u7 Z706 7),(R (R (R Z1743 u66 66) u97 97) u114 114),(R u61 Z2714 61),Z3786⟩,⟨Z963,(R u70 Z1947 70),Z2906,Z3983⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4103,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R Z1295 u28 28) u58 58),(R Z2274 u112 112),Z3373⟩,⟨(R (R Z553 u28 28) u44 44),(R u126 Z1516 126),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3615⟩,⟨(R u48 Z752 48),Z1780,(R u126 Z2781 126),Z3860⟩,⟨Z1034,(R u71 Z1994 71),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4005⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),(R Z4128 u56 56),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1353,(R Z2326 u125 125),Z3422⟩,⟨(R Z604 u5 5),Z1560,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3689⟩,⟨(R u50 Z858 50),Z1833,(R Z2829 u56 56),Z3903⟩,⟨(R u6 Z1077 6),(R u121 Z2093 121),(R (R u61 Z3129 61) u62 62),Z4026⟩⟩⟩,⟨⟨⟨⟨Z141,Z4052,Z141,Z141⟩,(R u71 Z1144 71),(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R Z3258 u123 123) u125 125)⟩,⟨Z474,(R Z1424 u96 96),Z2382,Z3508⟩,⟨(R u70 Z668 70),(R u1 Z1644 1),Z2683,Z3758⟩,⟨Z929,(R u6 Z1918 6),Z2855,Z3957⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4074,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1213 u96 96),Z2252,Z3328⟩,⟨Z519,(R Z1480 u125 125),Z2424,Z3574⟩,⟨(R u71 Z721 71),Z1748,Z2736,Z3792⟩,⟨(R (R Z977 u28 28) u52 52),Z1952,Z2910,Z3987⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),(R Z4109 u56 56),(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,Z1312,Z2303,Z3380⟩,⟨Z563,(R Z1528 u96 96),(R u121 Z2525 121),Z3623⟩,⟨(R (R Z791 u96 96) u112 112),(R (R Z1798 u67 67) u97 97),(R u126 Z2788 126),Z3864⟩,⟨(R u81 Z1041 81),(R u71 Z2002 71),Z3098,Z4009⟩⟩,⟨⟨⟨Z428,Z4135,Z428,Z428⟩,(R Z1371 u123 123),(R u48 Z2330 48),Z3432⟩,⟨Z622,Z1575,Z2623,Z3708⟩,⟨(R u81 Z872 81),Z1839,Z2835,Z3911⟩,⟨(R u70 Z1093 70),Z2117,(R u126 Z3204 126),Z4031⟩⟩⟩,⟨⟨⟨⟨Z164,Z4058,Z164,Z164⟩,(R u71 Z1152 71),Z2197,(R u126 Z3291 126)⟩,⟨Z481,(R u61 Z1444 61),(R u48 Z2388 48),Z3515⟩,⟨(R u70 Z677 70),Z1698,Z2693,Z3763⟩,⟨(R u81 Z937 81),(R u6 Z1924 6),Z2886,Z3969⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4080,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u121 Z1255 121),Z2259,Z3337⟩,⟨(R Z525 u67 67),(R u32 Z1484 32),(R Z2432 u112 112),Z3579⟩,⟨(R u71 Z729 71),Z1757,(R Z2748 u125 125),Z3820⟩,⟨Z999,(R u7 Z1967 7),(R u121 Z2944 121),Z3993⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4117,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1320 u122 122),Z2309,Z3386⟩,⟨Z575,(R u32 Z1537 32),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3644⟩,⟨(R u81 (R u65 Z830 65) 81),Z1812,Z2806,Z3870⟩,⟨(R Z1054 u69 69),Z2011,(R (R Z3102 u122 122) u123 123),Z4015⟩⟩,⟨⟨⟨Z437,Z4153,Z437,Z437⟩,Z1403,Z2336,Z3439⟩,⟨(R (R Z632 u69 69) u73 73),(R Z1581 u96 96),Z2632,Z3715⟩,⟨(R (R Z897 u66 66) u114 114),Z1848,Z2839,Z3927⟩,⟨(R u70 Z1102 70),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u126 (R Z3208 u125 125) 126),Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4043,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1116 7),(R Z2164 u122 122),(R u61 Z3227 61)⟩,⟨⟨Z459,Z4159,Z459,Z459⟩,Z1411,(R u126 Z2361 126),Z3456⟩,⟨(R u6 Z650 6),(R u32 Z1595 32),(R Z2645 u123 123),Z3722⟩,⟨Z916,(R Z1876 u5 5),Z2845,Z3940⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4065,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1163,Z2214,Z3317⟩,⟨Z493,Z1460,Z2394,Z3563⟩,⟨(R u7 Z694 7),Z1715,(R Z2699 u114 114),Z3782⟩,⟨Z952,(R u70 Z1941 70),Z2897,Z3980⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4087,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R (R (R Z1291 u25 25) u28 28) u58 58),(R Z2270 u112 112),Z3353⟩,⟨(R (R Z550 u28 28) u44 44),Z1512,(R u48 Z2450 48),Z3611⟩,⟨(R u32 Z745 32),Z1769,(R u50 Z2759 50),Z3854⟩,⟨Z1004,(R u71 Z1988 71),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3998⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4123,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R (R Z1345 u25 25) u28 28) u59 59),Z2320,Z3413⟩,⟨Z580,(R u32 Z1543 32),Z2594,Z3656⟩,⟨(R u81 Z840 81),Z1827,Z2821,Z3883⟩,⟨(R u6 Z1073 6),(R Z2059 u112 112),(R u61 (R u57 Z3122 57) 61),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4048,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1129 7),(R Z2169 u122 122),Z3246⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z4166,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,Z1421,(R u126 Z2372 126),Z3500⟩,⟨(R u70 Z661 70),(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2680,Z3749⟩,⟨(R u81 Z925 81),(R (R Z1900 u69 69) u97 97),Z2850,Z3949⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4071,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1196,(R Z2221 u123 123),Z3321⟩,⟨Z506,(R Z1477 u125 125),Z2420,Z3569⟩,⟨(R u71 Z714 71),(R (R (R Z1744 u66 66) u97 97) u114 114),Z2727,Z3787⟩,⟨(R (R Z973 u28 28) u52 52),(R u70 Z1949 70),Z2907,Z3984⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4104,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1298,(R Z2275 u112 112),Z3375⟩,⟨Z556,(R u126 Z1517 126),(R (R u48 Z2459 48) u64 64),Z3616⟩,⟨(R u48 (R u32 Z755 32) 48),Z1789,Z2782,Z3861⟩,⟨(R u81 Z1035 81),(R u71 Z1997 71),Z3095,Z4006⟩⟩,⟨⟨⟨Z421,Z4129,Z421,Z421⟩,Z1354,(R Z2327 u125 125),Z3424⟩,⟨Z609,Z1571,(R (R Z2617 u49 49) u52 52),Z3690⟩,⟨(R u50 Z860 50),Z1834,(R Z2830 u56 56),Z3905⟩,⟨(R u70 Z1086 70),(R u121 Z2096 121),(R u126 Z3198 126),Z4027⟩⟩⟩,⟨⟨⟨⟨Z161,Z4053,Z161,Z161⟩,(R u71 Z1146 71),(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R Z3259 u123 123) u125 125)⟩,⟨Z477,(R Z1426 u96 96),(R u48 Z2383 48),Z3509⟩,⟨(R u70 Z670 70),(R (R Z1661 u41 41) u49 49),Z2690,Z3759⟩,⟨Z931,(R u6 Z1920 6),Z2856,Z3959⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4076,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u121 Z1246 121),Z2253,Z3331⟩,⟨(R (R Z521 u67 67) u73 73),Z1481,Z2425,Z3575⟩,⟨(R u71 Z723 71),Z1749,Z2738,Z3811⟩,⟨Z986,Z1958,Z2911,Z3988⟩⟩,⟨⟨⟨Z315,Z4112,Z315,Z315⟩,(R Z1317 u122 122),Z2304,Z3382⟩,⟨Z568,Z1534,(R u121 (R u81 Z2529 81) 121),Z3629⟩,⟨(R u81 (R u65 Z821 65) 81),Z1799,(R u126 Z2793 126),Z3866⟩,⟨(R u81 Z1043 81),(R u71 Z2003 71),(R (R Z3099 u122 122) u123 123),Z4010⟩⟩,⟨⟨⟨Z431,(R Z4136 u56 56),Z431,Z431⟩,(R Z1372 u123 123),(R u48 Z2331 48),Z3433⟩,⟨(R (R Z627 u69 69) u73 73),Z1576,Z2626,Z3710⟩,⟨(R u81 Z873 81),Z1841,Z2836,Z3915⟩,⟨(R u70 Z1095 70),Z2135,(R u126 (R (R Z3205 u122 122) u125 125) 126),Z4032⟩⟩⟩,⟨⟨⟨⟨Z187,(R Z4059 u56 56),Z187,Z187⟩,(R u71 Z1153 71),Z2200,(R u126 Z3292 126)⟩,⟨Z484,(R Z1449 u25 25),(R u48 Z2389 48),Z3517⟩,⟨(R u70 Z679 70),(R u50 Z1701 50),(R Z2694 u114 114),Z3775⟩,⟨(R u81 Z939 81),(R u6 Z1925 6),Z2888,(R Z3971 u56 56)⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z4081,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,(R u121 (R u81 Z1257 81) 121),Z2263,Z3339⟩,⟨(R (R Z526 u67 67) u73 73),Z1487,(R Z2433 u112 112),Z3591⟩,⟨(R u71 Z730 71),Z1758,(R Z2750 u125 125),Z3823⟩,⟨Z1000,(R u7 Z1968 7),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z3994⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4118,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1321 u122 122),Z2311,Z3388⟩,⟨Z576,(R u32 Z1538 32),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3645⟩,⟨(R u81 (R u65 Z832 65) 81),(R (R Z1820 u44 44) u52 52),Z2817,Z3871⟩,⟨Z1057,(R u48 Z2016 48),(R Z3103 u123 123),Z4016⟩⟩,⟨⟨⟨Z440,(R Z4154 u56 56),Z440,Z440⟩,Z1404,(R u48 Z2340 48),Z3441⟩,⟨Z633,(R Z1584 u96 96),Z2639,Z3716⟩,⟨Z898,Z1849,Z2840,Z3929⟩,⟨(R u70 Z1103 70),(R (R Z2143 u44 44) u58 58),(R u126 (R (R Z3209 u122 122) u125 125) 126),Z4037⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
