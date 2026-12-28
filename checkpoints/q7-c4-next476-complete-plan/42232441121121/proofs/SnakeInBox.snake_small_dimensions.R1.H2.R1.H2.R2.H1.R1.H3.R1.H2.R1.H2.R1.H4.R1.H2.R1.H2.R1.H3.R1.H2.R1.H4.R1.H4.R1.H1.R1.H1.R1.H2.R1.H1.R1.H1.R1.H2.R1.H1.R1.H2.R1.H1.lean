import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2441063 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3473779) (lf 548883) (lf 548883)) (lf 3288703013) (lf 44535120437257) (lf 62129856929871)) (node (node (lf 47832447000599) (lf 128654940913716) (lf 47832447000599) (lf 47832447000599)) (lf 11363464596172608782372) (lf 7449731143) (lf 140754468831420)) (node (node (lf 10537361557) (lf 139653412798566) (lf 10537361557) (lf 10537361557)) (lf 34638576115739) (lf 52233044189259) (lf 3195163)) (node (lf 98967590600869) (lf 140200551833759) (lf 196819964190758) (lf 3424585))) (node (node (node (lf 630829) (lf 3441021) (lf 630829) (lf 630829)) (lf 15906349229) (lf 8560262142083443769480) (lf 1974385)) (node (node (lf 18143619768329) (lf 139650191573046) (lf 18143619768329) (lf 18143619768329)) (lf 11437233557518980268054) (lf 131955422773452) (lf 141304359002361)) (node (lf 4228112411) (lf 4094124061) (lf 1810525) (lf 3227943)) (node (lf 127005875298467) (lf 4765294659) (lf 132506789159081) (lf 3490133))) (node (node (node (lf 3422724115) (lf 116558433779736) (lf 3422724115) (lf 3422724115)) (lf 12819243183) (lf 981897982156300482) (lf 1153054011597586608)) (node (node (lf 7969822190145161576584) (lf 131954818023496) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3825655849) (lf 186923151433748) (lf 3350935)) (node (lf 2214846493) (lf 139100906021037) (lf 139103053717661) (lf 3375413)) (node (lf 101716168335497) (lf 5704851525) (lf 129758144315562) (lf 3342687))) (node (node (node (lf 46732801187861) (lf 119858042454056) (lf 46732801187861) (lf 46732801187861)) (lf 131953275027628) (lf 15906480331) (lf 140754200363224)) (node (node (lf 120409073901723) (lf 136353804124246) (lf 120409073901723) (lf 120409073901723)) (lf 101717107974297) (lf 14430036119) (lf 3162383)) (node (lf 11476967587) (lf 8523341871) (lf 140202699612367) (lf 3309887)) (node (lf 10994736881380318609451) (lf 12027664488512367419458) (lf 8389501005) (lf 3457387)))) (node (node (node (node (lf 1597587) (lf 3375481) (lf 1597587) (lf 1597587)) (lf 7315234853) (lf 128106595147973) (lf 62129856897071)) (node (node (lf 100615582834835) (lf 139650057355316) (lf 100615582834835) (lf 100615582834835)) (lf 103916265447589) (lf 14966989007) (lf 2089087)) (node (node (lf 12684894365) (lf 139653681234026) (lf 12684894365) (lf 12684894365)) (lf 105016045559979) (lf 1558297154291458074) (lf 3490079)) (node (lf 56628003282983) (lf 1144019321196232862) (lf 15571148966) (lf 3244363))) (node (node (node (lf 1679533) (lf 3359103) (lf 1679533) (lf 1679533)) (lf 3288719399) (lf 58829979639883) (lf 1657386792662171696)) (node (node (lf 10330428900450345598984) (lf 1523770) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 101717107859607) (lf 1794261) (lf 141304291885304)) (node (lf 6375858207) (lf 68723570860077) (lf 68725718605901) (lf 3424553)) (node (lf 1035927981531660455) (lf 13356277955) (lf 1080992019110232232) (lf 3473751))) (node (node (node (lf 10134659219) (lf 126454038577176) (lf 10134659219) (lf 10134659219)) (lf 1450033) (lf 5167996997) (lf 3031090)) (node (node (lf 50031738724379) (lf 1736788) (lf 50031738724379) (lf 50031738724379)) (lf 66524279136297) (lf 14832803989) (lf 3514795)) (node (lf 10805821596) (lf 851282596235411612) (lf 1135028616360984732) (lf 3506485)) (node (lf 128104447385737) (lf 112163609419970) (lf 68727060930667) (lf 3424613))) (node (node (node (lf 99516339626131) (lf 131952670539816) (lf 99516339626131) (lf 99516339626131)) (lf 3557187603) (lf 14832738501) (lf 1153058409375531192)) (node (node (lf 981886983818403986) (lf 126458467762266) (lf 981886983818403986) (lf 981886983818403986)) (lf 136901614297241) (lf 136903762043081) (lf 3293455)) (node (lf 2751766563) (lf 69823216705591) (lf 1144036915530088654) (lf 3440961)) (node (lf 129205167038635) (lf 118211393167559) (lf 132507057873101) (lf 3162479)))) (node (node (node (node (lf 145140366901257) (lf 3473785) (lf 145140366901257) (lf 145140366901257)) (lf 11611234469) (lf 128107132035269) (lf 61030076833839)) (node (node (lf 100615985488019) (lf 117659958689846) (lf 100615985488019) (lf 100615985488019)) (lf 103366442524820) (lf 999913480378728646) (lf 210015244501054)) (node (node (lf 14832607389) (lf 138555109113976) (lf 14832607389) (lf 14832607389)) (lf 104466222637226) (lf 14832853195) (lf 3277089)) (node (lf 10846928735012546469922) (lf 4228259873) (lf 136905372803303) (lf 3211601))) (node (node (node (lf 148439304618014) (lf 3473791) (lf 148439304618014) (lf 148439304618014)) (lf 4228243499) (lf 12175328519692063703115) (lf 1657386792527724592)) (node (node (lf 119307280507017) (lf 136351925076026) (lf 119307280507017) (lf 119307280507017)) (lf 101167352037526) (lf 1761475) (lf 3162371)) (node (lf 14966595743) (lf 8389107765) (lf 12839352759550854397980) (lf 3195179)) (node (lf 10920724719606218145828) (lf 1630403) (lf 1630363545496281162) (lf 3391835))) (node (node (node (lf 1237139) (lf 138548666662936) (lf 1237139) (lf 1237139)) (lf 3288703017) (lf 6241787981) (lf 25233924152)) (node (node (lf 10404224882845128286226) (lf 136353669906516) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8120639541) (lf 188022797295638) (lf 3211529)) (node (lf 2617548835) (lf 1135011022027194524) (lf 52232909938719) (lf 3424567)) (node (lf 8560118009301034123400) (lf 1630279) (lf 7315742765) (lf 3359079))) (node (node (node (lf 117110136348821) (lf 100067638165556) (lf 117110136348821) (lf 117110136348821)) (lf 3959840803) (lf 1695823) (lf 208915598770236)) (node (node (lf 6241361947) (lf 1966192) (lf 6241361947) (lf 6241361947)) (lf 136901614182553) (lf 119311307448473) (lf 3277077)) (node (lf 3557105701) (lf 69823216672799) (lf 7315431461) (lf 3490115)) (node (lf 129205167022243) (lf 127008023044291) (lf 139104396091597) (lf 3375473)))) (node (node (node (node (lf 13423018121) (lf 3219847) (lf 13423018121) (lf 13423018121)) (lf 12685025453) (lf 119311039013001) (lf 69826438291503)) (node (node (lf 963857191877664914) (lf 128655075131446) (lf 963857191877664914) (lf 963857191877664914)) (lf 1499191) (lf 1513271052884099148) (lf 17181958366)) (node (lf 2214846487) (lf 104466155389082) (lf 14967070875) (lf 3309861)) (node (lf 127005338443943) (lf 1441185969645944864) (lf 136904835915945) (lf 3375445))) (node (node (node (lf 13825851550) (lf 98966247473176) (lf 13825851550) (lf 13825851550)) (lf 7449600047) (lf 129207314784459) (lf 141303419347121)) (node (node (lf 119309428007061) (lf 117661166649416) (lf 119309428007061) (lf 119309428007061)) (lf 3825655861) (lf 981902380739608722) (lf 3227907)) (node (lf 12819095703) (lf 68723570810909) (lf 139103053766869) (lf 3522863)) (node (lf 97318121824421) (lf 5167947843) (lf 130307900137643) (lf 3277149))) (node (node (node (lf 46730922074131) (lf 102265856147496) (lf 46730922074131) (lf 46730922074131)) (lf 11216124826914795126824) (lf 7315628109) (lf 141303956185305)) (node (node (lf 102814874558611) (lf 1753174) (lf 102814874558611) (lf 102814874558611)) (lf 8120639529) (lf 14564384919) (lf 3244301)) (node (lf 3422871587) (lf 8523341883) (lf 69825364418591) (lf 3359035)) (node (lf 58827831894059) (lf 56630151028807) (lf 7584194637) (lf 3506535))) (node (node (node (lf 1237015) (lf 117659824472116) (lf 1237015) (lf 1237015)) (lf 31339638579237) (lf 5302214727) (lf 141304224653501)) (node (node (lf 4093878293) (lf 128658296356966) (lf 4093878293) (lf 4093878293)) (lf 1116994424494424216) (lf 977398781112287384) (lf 3424537)) (node (lf 99517413499043) (lf 140200551866551) (lf 195720318058532) (lf 3162439)) (node (lf 1417261) (lf 1035945575865442498) (lf 1080994218401956012) (lf 3482023))))) (node (node (node (node (node (lf 548899) (lf 3506547) (lf 548899) (lf 548899)) (lf 4094042157) (lf 1477224663142154308) (lf 62129856929839)) (node (node (lf 47832446984211) (lf 131953475846196) (lf 47832446984211) (lf 47832446984211)) (lf 11363464596172608782356) (lf 7449862223) (lf 140754468700348)) (node (node (lf 12684861595) (lf 131957099724906) (lf 12684861595) (lf 12684861595)) (lf 11584834534455804051498) (lf 52233044189211) (lf 3244315)) (node (lf 1368103) (lf 860289795624386718) (lf 196819494158374) (lf 3457353))) (node (node (node (lf 147339658756124) (lf 3473789) (lf 147339658756124) (lf 147339658756124)) (lf 8707709976289488486564) (lf 8560262142083443753096) (lf 62129856946257)) (node (node (lf 18143619751945) (lf 109963645616186) (lf 18143619751945) (lf 18143619751945)) (lf 11437260579666835849238) (lf 131955422773448) (lf 141304359002353)) (node (lf 6375596059) (lf 8389107771) (lf 51133398294605) (lf 3309863)) (node (lf 127005875364007) (lf 5033730115) (lf 136904835670185) (lf 3359063))) (node (node (node (lf 1812127763) (lf 117657945423896) (lf 1812127763) (lf 1812127763)) (lf 11745452199) (lf 1053955576194228418) (lf 1085497268139327664)) (node (node (lf 7969822190145161560200) (lf 138551887888456) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3825655833) (lf 186922681532436) (lf 3416479)) (node (lf 2214846489) (lf 139100906021021) (lf 1135028616763703500) (lf 3391797)) (node (lf 128105521160359) (lf 5704884293) (lf 15772237994) (lf 3514795))) (node (node (node (lf 10182836931263069331474) (lf 1376296) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 3691421747) (lf 14027432133) (lf 140754200363192)) (node (node (lf 120409073868947) (lf 138552827412566) (lf 120409073868947) (lf 120409073868947)) (lf 136901614297269) (lf 122609976533143) (lf 3211535)) (node (lf 11476983971) (lf 8523341855) (lf 140202699612319) (lf 3350935)) (node (lf 129204361732267) (lf 12027736546106405347394) (lf 8389500973) (lf 3178861)))) (node (node (node (node (lf 1597603) (lf 3408249) (lf 1597603) (lf 1597603)) (lf 7315365933) (lf 119311039013063) (lf 69826572574799)) (node (node (lf 100615985504407) (lf 102266795671606) (lf 100615985504407) (lf 100615985504407)) (lf 103916265447573) (lf 13893198023) (lf 69826438225983)) (node (node (lf 14832378013) (lf 136355548954736) (lf 14832378013) (lf 14832378013)) (lf 105016045559963) (lf 1558296054712582170) (lf 3522847)) (node (lf 56628540153895) (lf 1144019320927797406) (lf 127558852591782) (lf 3293515))) (node (node (node (lf 13691617436) (lf 3383707) (lf 13691617436) (lf 13691617436)) (lf 4228259887) (lf 58829979607107) (lf 13577312605488510795824)) (node (node (lf 10330428900450345582600) (lf 126456320278586) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 105015642742935) (lf 1745091) (lf 141304291885296)) (node (lf 86441664369572614550798358) (lf 68723570860061) (lf 68725718605853) (lf 3457321)) (node (lf 1384489) (lf 13624713411) (lf 1117020816129196200) (lf 3490135))) (node (node (node (lf 10403094675) (lf 128653061865496) (lf 10403094675) (lf 10403094675)) (lf 3288719401) (lf 6241755211) (lf 2039929)) (node (node (lf 50029859659795) (lf 126458065109076) (lf 50029859659795) (lf 50029859659795)) (lf 66524279136281) (lf 990910679573102740) (lf 3547567)) (node (lf 10805821592) (lf 1135011022429913260) (lf 1826911) (lf 3522869)) (node (lf 101716705222793) (lf 116561655931074) (lf 62129722712109) (lf 3457381))) (node (node (node (lf 117110136283283) (lf 136350717116456) (lf 117110136283283) (lf 117110136283283)) (lf 3959873587) (lf 15906480325) (lf 2072701)) (node (node (lf 1286173) (lf 138553095848026) (lf 1286173) (lf 1286173)) (lf 101716973658265) (lf 119311441666201) (lf 3326223)) (node (lf 3557072931) (lf 69823216705583) (lf 1004422578034032798) (lf 3522881)) (node (lf 102816082649251) (lf 127007486189767) (lf 132507057873069) (lf 3285391)))) (node (node (node (node (lf 145140367032329) (lf 3506553) (lf 145140367032329) (lf 145140367032329)) (lf 12684992683) (lf 128107668906181) (lf 69826438324303)) (node (node (lf 118209782145171) (lf 119858981978166) (lf 118209782145171) (lf 118209782145171)) (lf 101167217803412) (lf 1712209) (lf 1720444884026638398)) (node (node (lf 8117414157133615939732) (lf 139654620758136) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 104466222637210) (lf 14832853147) (lf 3522851)) (node (lf 100616656707747) (lf 4094042145) (lf 132506789404873) (lf 3244369))) (node (node (node (lf 1433759) (lf 3506559) (lf 1433759) (lf 1433759)) (lf 7449468971) (lf 120410416455883) (lf 141303419347177)) (node (node (lf 119309428007063) (lf 138550948364346) (lf 119309428007063) (lf 119309428007063)) (lf 855785096552431766) (lf 1761427) (lf 3187075)) (node (lf 10671579287) (lf 8389107757) (lf 12839492372788972978204) (lf 3244331)) (node (lf 10920724715757726105608) (lf 1663171) (lf 1630363545496281130) (lf 3440987))) (node (node (node (lf 1269907) (lf 139648178307096) (lf 1269907) (lf 1269907)) (lf 62125695672361) (lf 7315529805) (lf 25233924152)) (node (node (lf 10404368998033204142098) (lf 138552693194836) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279119913) (lf 188022327394326) (lf 3227913)) (node (lf 2885984291) (lf 1564735) (lf 69825364451407) (lf 3473719)) (node (lf 8560118009301034107016) (lf 47833655337027) (lf 68726792478797) (lf 3408231))) (node (node (node (lf 954848893111279762) (lf 102266661453876) (lf 954848893111279762) (lf 954848893111279762)) (lf 3959840787) (lf 5436465223) (lf 208915598639164)) (node (node (lf 2214830101) (lf 2031736) (lf 2214830101) (lf 2214830101)) (lf 833265998702641304) (lf 136903762026649) (lf 3277079)) (node (lf 3557138469) (lf 96114251522628260181950494) (lf 23891640388) (lf 3178821)) (node (lf 837765199746654370) (lf 127008023109831) (lf 139104396091565) (lf 3408241)))) (node (node (node (node (lf 13423149193) (lf 3375485) (lf 13423149193) (lf 13423149193)) (lf 15906250925) (lf 7969930299079227113608) (lf 110620845065368920025317422)) (node (node (lf 963870386017198226) (lf 131953610063926) (lf 963870386017198226) (lf 963870386017198226)) (lf 30239992635415) (lf 114912858317001) (lf 17181958334)) (node (lf 4228128799) (lf 1548349) (lf 122610245001371) (lf 3326245)) (node (lf 127005875314855) (lf 1441185969377509408) (lf 128108608430249) (lf 3391829))) (node (node (node (lf 1204243) (lf 100065759117336) (lf 1204243) (lf 1204243)) (lf 91277957943850287122169894) (lf 129206509461699) (lf 141303419314385)) (node (node (lf 6789122479188201341064) (lf 1638472) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339772813353) (lf 1744981) (lf 3260675)) (node (lf 14966579351) (lf 103916399665325) (lf 139103053766861) (lf 3244337)) (node (lf 92919941079177) (lf 5704818755) (lf 15839617226) (lf 3342685))) (node (node (node (lf 46732801122323) (lf 109962437656616) (lf 46732801122323) (lf 46732801122323)) (lf 132503030849705) (lf 14027432139) (lf 141303956185273)) (node (node (lf 120409073885339) (lf 126458199326806) (lf 120409073885339) (lf 120409073885339)) (lf 8120639513) (lf 122610110881991) (lf 3260685)) (node (lf 3422904355) (lf 4228309039) (lf 12913148743045081579550) (lf 3391803)) (node (lf 58827831861283) (lf 56630687899719) (lf 7584194605) (lf 3359083))) (node (node (node (lf 47830433718291) (lf 119858847760436) (lf 47830433718291) (lf 47830433718291)) (lf 33538661834789) (lf 6375989323) (lf 141304224522429)) (node (node (lf 6241361941) (lf 131956831289446) (lf 6241361941) (lf 6241361941)) (lf 1531963) (lf 1117012018962530456) (lf 3490073)) (node (lf 99517413531813) (lf 140200551866543) (lf 1892455) (lf 3227975)) (node (lf 3288703019) (lf 1646665) (lf 1135039063399170220) (lf 3359091))))) (node (node (node (node (node (lf 141841429446674) (lf 3539315) (lf 141841429446674) (lf 141841429446674)) (lf 7315267629) (lf 1477220814650114056) (lf 69826572574823)) (node (node (lf 47832447049751) (lf 136351522422836) (lf 47832447049751) (lf 47832447049751)) (lf 11363446580124630417428) (lf 14027448523) (lf 1153060608667254972)) (node (node (lf 14832345243) (lf 136355146301546) (lf 14832345243) (lf 14832345243)) (lf 11584834534455804051482) (lf 52232909840411) (lf 3277083)) (node (lf 56627600613411) (lf 1144019321196298414) (lf 128108608413863) (lf 3162443))) (node (node (node (lf 1417373) (lf 3506557) (lf 1417373) (lf 1417373)) (lf 1433647) (lf 1663051) (lf 62129856946225)) (node (node (lf 10330428900450345598996) (lf 116560715481146) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 105015777091751) (lf 131955422757064) (lf 141304358969585)) (node (lf 4228112407) (lf 33539064504349) (lf 68725718605909) (lf 3375401)) (node (lf 819750800968704162) (lf 5033746499) (lf 1117024664621465800) (lf 3408215))) (node (node (node (lf 3422740499) (lf 119856968712216) (lf 3422740499) (lf 3422740499)) (lf 12819226795) (lf 1679437) (lf 1153054011597390000)) (node (node (lf 1269787) (lf 139651399532616) (lf 1269787) (lf 1269787)) (lf 8120639543) (lf 1531274456545656852) (lf 3449251)) (node (lf 2214830105) (lf 139100905971885) (lf 995415378645057692) (lf 3424565)) (node (lf 128104447402121) (lf 11953868503918762827842) (lf 1941613) (lf 3375461))) (node (node (node (lf 10182981059645553156114) (lf 126455112319016) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 3959857203) (lf 14832771277) (lf 140754200232120)) (node (node (lf 837756402579759250) (lf 139652339056726) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107875993) (lf 999917878962077846) (lf 3244303)) (node (lf 93469629776035) (lf 34638576148527) (lf 140202699579599) (lf 3375425)) (node (lf 102815948431523) (lf 12027736550504854519879) (lf 110016824881924623630434348) (lf 3309933)))) (node (node (node (node (lf 13020446866) (lf 3424633) (lf 13020446866) (lf 13020446866)) (lf 90673421238059478307651620) (lf 128107668906183) (lf 69826572574767)) (node (node (lf 118208171548823) (lf 109963377180726) (lf 118208171548823) (lf 118208171548823)) (lf 101716973625493) (lf 14966972619) (lf 210015244632158)) (node (node (lf 12684861589) (lf 138554572243056) (lf 12684861589) (lf 12684861589)) (lf 103916399583387) (lf 1558297154224209946) (lf 3178785)) (node (lf 56628540137507) (lf 4228358193) (lf 127558852591782) (lf 3342667))) (node (node (node (lf 385055) (lf 3408255) (lf 385055) (lf 385055)) (lf 7449485359) (lf 12175256455500821782594) (lf 13577312605488510795824)) (node (node (lf 84122774184073) (lf 128655343566906) (lf 84122774184073) (lf 84122774184073)) (lf 104465954168998) (lf 1745043) (lf 141304291852528)) (node (lf 10805829783) (lf 4094074925) (lf 68725718556749) (lf 3522857)) (node (lf 26940786663461) (lf 1614019) (lf 1117024664621220008) (lf 3539287))) (node (node (node (lf 1220755) (lf 131951596797976) (lf 1220755) (lf 1220755)) (lf 62125695688745) (lf 7315497035) (lf 3080313)) (node (node (lf 50031738740763) (lf 128657088397396) (lf 50031738740763) (lf 50031738740763)) (lf 3825639465) (lf 1761367) (lf 3383707)) (node (lf 10805805208) (lf 1135011022429913244) (lf 52232909938767) (lf 3359031)) (node (lf 6789194545579406164104) (lf 116561924366530) (lf 8389501035) (lf 3506533))) (node (node (node (lf 99516339658901) (lf 138549740404776) (lf 99516339658901) (lf 99516339658901)) (lf 3691405347) (lf 15906611405) (lf 68726792364093)) (node (node (lf 2214830107) (lf 1884262) (lf 2214830107) (lf 2214830107)) (lf 136901614280873) (lf 136903762043033) (lf 3178773)) (node (lf 29140078370853) (lf 69823216705567) (lf 1144036915530088606) (lf 3547567)) (node (lf 129204361715875) (lf 127008023060679) (lf 139104127639757) (lf 3309935)))) (node (node (node (node (lf 110512261243017) (lf 3539321) (lf 110512261243017) (lf 110512261243017)) (lf 15906218155) (lf 119310502109321) (lf 69826438324271)) (node (node (lf 118209782210711) (lf 1490998) (lf 118209782210711) (lf 118209782210711)) (lf 103366241058964) (lf 62127843418185) (lf 1720444884026638398)) (node (node (lf 1302559) (lf 139654889193596) (lf 1302559) (lf 1302559)) (lf 855787295844155546) (lf 121510733373595) (lf 3178789)) (node (lf 127004935774371) (lf 1441185969646010416) (lf 132506789404841) (lf 3293521))) (node (node (node (lf 1695903) (lf 3539327) (lf 1695903) (lf 1695903)) (lf 4228243495) (lf 129206509478091) (lf 132507057856721)) (node (node (lf 101715094446217) (lf 139650460008506) (lf 101715094446217) (lf 101715094446217)) (lf 104465886920854) (lf 1794243) (lf 3195139)) (node (lf 12819095707) (lf 8389107741) (lf 105181121517887267174711324) (lf 3309867)) (node (lf 10920724719606218145800) (lf 1613893) (lf 1630362445917274154) (lf 3490139))) (node (node (node (lf 1220629) (lf 98967321215016) (lf 1220629) (lf 1220629)) (lf 7583703085) (lf 6241755205) (lf 25233924152)) (node (node (lf 102815008792731) (lf 139652204838996) (lf 102815008792731) (lf 102815008792731)) (lf 66524279119897) (lf 1540282755446259734) (lf 3178765)) (node (lf 3422855203) (lf 4228341815) (lf 69825364451359) (lf 3506487)) (node (lf 1400875) (lf 56629748359235) (lf 68726792478765) (lf 3424615))) (node (node (node (lf 954862087250813074) (lf 109963242962996) (lf 954862087250813074) (lf 954862087250813074)) (lf 92484965266054652776169490) (lf 6376005711) (lf 1711436585126035516)) (node (node (lf 4093911069) (lf 2064508) (lf 4093911069) (lf 4093911069)) (lf 1116994424628740264) (lf 136903761928345) (lf 3375385)) (node (lf 10773132750418941878306) (lf 105015911309487) (lf 23891640356) (lf 3227973)) (node (lf 1053937981860438178) (lf 963883583378350274) (lf 1135039063399416012) (lf 3441009)))) (node (node (node (node (lf 368669) (lf 3391869) (lf 368669) (lf 368669)) (lf 12684992677) (lf 8560226109437932765320) (lf 110621361578709332567638062)) (node (node (lf 963870386419851410) (lf 136351656640566) (lf 963870386419851410) (lf 963870386419851410)) (lf 11437260579666835947558) (lf 132505178579145) (lf 140754602934462)) (node (lf 6375612447) (lf 4094124085) (lf 14698504347) (lf 3162407)) (node (lf 100617059360931) (lf 1441184869865881632) (lf 136905372803273) (lf 3424597))) (node (node (node (lf 1543675923) (lf 102264782405656) (lf 1543675923) (lf 1543675923)) (lf 11879702699) (lf 129207314800843) (lf 141303419314353)) (node (node (lf 7969714099905612644488) (lf 126457259802696) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339772813337) (lf 51132995510293) (lf 3293443)) (node (lf 14966841503) (lf 103916399665309) (lf 139103053766813) (lf 3309873)) (node (lf 101716705222823) (lf 46734412161093) (lf 15839617194) (lf 3162463))) (node (node (node (lf 46731190542357) (lf 116559507521576) (lf 46731190542357) (lf 46731190542357)) (lf 132503030833321) (lf 13758980293) (lf 141303956054201)) (node (node (lf 102815008776339) (lf 128657222615126) (lf 102815008776339) (lf 102815008776339)) (lf 66524279021593) (lf 14967038151) (lf 3293453)) (node (lf 10699336765825203077155) (lf 4228309023) (lf 12913288357382577569822) (lf 3440955)) (node (lf 10994520702001000833058) (lf 56630687883331) (lf 68727060930637) (lf 3391851))) (node (node (node (lf 30238650343447) (lf 1474612) (lf 30238650343447) (lf 30238650343447)) (lf 33538661834773) (lf 7449731147) (lf 139104127525053)) (node (node (lf 6241624093) (lf 136354877866086) (lf 6241624093) (lf 6241624093)) (lf 33539064487963) (lf 1117012018962432152) (lf 3522841)) (node (lf 94569275629730) (lf 140200551866527) (lf 61029808136231) (lf 3342663)) (node (lf 3020251173) (lf 44535120453701) (lf 62129856929895) (lf 3391859))))) (node (node (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (lf 4094009381) (lf 1477224663142137864) (lf 62129856897103)) (node (node (lf 10256632915856673923090) (lf 138550545711156) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 11363464596172608667668) (lf 14027448519) (lf 139104060407996)) (node (node (lf 10805813397) (lf 138554169589866) (lf 10805813397) (lf 10805813397)) (lf 11584834534455803985946) (lf 1558297154291458122) (lf 3408159)) (node (lf 30239724216359) (lf 1144019321196298398) (lf 15571148998) (lf 3195211))) (node (node (node (lf 1679517) (lf 3539325) (lf 1679517) (lf 1679517)) (lf 3288719403) (lf 58829979623499) (lf 1657386792662171728)) (node (node (lf 10330428896601853558792) (lf 117660227125306) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 105015777091735) (lf 1761493) (lf 141304224751857)) (node (lf 6375596055) (lf 68723570860085) (lf 51133398294557) (lf 3408169)) (node (lf 1035923583082487970) (lf 1450199766641705027) (lf 1117024664621465768) (lf 3424599))) (node (node (node (lf 3422773267) (lf 1245208) (lf 3422773267) (lf 3422773267)) (lf 12819226791) (lf 5436448843) (lf 1153054011328954544)) (node (node (lf 50029859676187) (lf 117661971955796) (lf 50029859676187) (lf 50029859676187)) (lf 31339772715033) (lf 14564368533) (lf 3482023)) (node (lf 1297054836638056472) (lf 139100905971869) (lf 1135028616763703452) (lf 3473717)) (node (lf 128105521160357) (lf 117111747322053) (lf 7584194667) (lf 3391845))) (node (node (node (lf 99516071190675) (lf 128654135607336) (lf 99516071190675) (lf 99516071190675)) (lf 3557187619) (lf 15906513101) (lf 136904768684216)) (node (node (lf 981871590655615122) (lf 1785946) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614297257) (lf 136903762043093) (lf 3260687)) (node (lf 1351717) (lf 34638576148511) (lf 140202699579551) (lf 3408193)) (node (lf 129204227498147) (lf 127007083520195) (lf 139104396091627) (lf 3342701)))) (node (node (node (node (lf 40134926082057) (lf 3449251) (lf 40134926082057) (lf 40134926082057)) (lf 11879686315) (lf 128106595147913) (lf 69826438324327)) (node (node (lf 118209782161559) (lf 116560447045686) (lf 118209782161559) (lf 118209782161559)) (lf 103366442524836) (lf 14966972615) (lf 210015244632126)) (node (node (lf 14832345237) (lf 139654083887216) (lf 14832345237) (lf 14832345237)) (lf 105015911211163) (lf 122610379350219) (lf 3211553)) (node (lf 56628540203047) (lf 4228358177) (lf 15503769766) (lf 3178833))) (node (node (node (lf 647199) (lf 3441023) (lf 647199) (lf 647199)) (lf 3154468903) (lf 12175328513094859710530) (lf 1657386792661942320)) (node (node (lf 119307280507029) (lf 131953878499386) (lf 119307280507029) (lf 119307280507029)) (lf 104465954168982) (lf 1794263) (lf 141304157634800)) (node (lf 12819112095) (lf 4094074909) (lf 68725718556701) (lf 3162411)) (node (lf 22542605918217) (lf 13624729795) (lf 1925227) (lf 3359067))) (node (node (node (lf 10403111059) (lf 136349643374616) (lf 10403111059) (lf 10403111059)) (lf 7583703087) (lf 5436448837) (lf 25233924152)) (node (node (lf 50031738707987) (lf 131955623329876) (lf 50031738707987) (lf 50031738707987)) (lf 3825639449) (lf 188022797295686) (lf 3178761)) (node (lf 1335331) (lf 1135011022429847708) (lf 69825364451415) (lf 3408183)) (node (lf 8560118005452542083208) (lf 116561924391109) (lf 7315742797) (lf 3539301))) (node (node (node (lf 117110136316053) (lf 139649252048936) (lf 117110136316053) (lf 117110136316053)) (lf 3691405331) (lf 8707854109071898132676) (lf 208915598770268)) (node (node (lf 1946378261) (lf 1917034) (lf 1946378261) (lf 1946378261)) (lf 136901614280857) (lf 136903762026697) (lf 3227925)) (node (lf 3020234789) (lf 69823216672815) (lf 1144036915261587614) (lf 3457347)) (node (lf 129205167055019) (lf 127007486173379) (lf 139104127639725) (lf 3342703)))) (node (node (node (node (lf 11275534473) (lf 3187075) (lf 11275534473) (lf 11275534473)) (lf 11879686309) (lf 128106595131529) (lf 69826438291535)) (node (node (lf 819742003801809042) (lf 126456051843126) (lf 819742003801809042) (lf 819742003801809042)) (lf 846777897163456660) (lf 1513254010252525640) (lf 141304358756543)) (node (lf 2214846491) (lf 103366643761306) (lf 14967070923) (lf 3227941)) (node (lf 100617059377319) (lf 1441185969646010400) (lf 136904835915977) (lf 3342673))) (node (node (node (lf 1695919) (lf 92369177608216) (lf 1695919) (lf 1695919)) (lf 7449468967) (lf 129206375243971) (lf 141303419347153)) (node (node (lf 119307280490633) (lf 116561655005256) (lf 119307280490633) (lf 119307280490633)) (lf 1515577) (lf 1794195) (lf 3219847)) (node (lf 14966579355) (lf 68723570810925) (lf 12839492372788570325020) (lf 3457325)) (node (lf 10920724719606218129416) (lf 4899512387) (lf 1630363545428901930) (lf 3178845))) (node (node (node (lf 29138736029715) (lf 100066832859176) (lf 29138736029715) (lf 29138736029715)) (lf 7583703081) (lf 7315497029) (lf 25233924152)) (node (node (lf 120407194837147) (lf 119861129461846) (lf 120407194837147) (lf 120407194837147)) (lf 3825541145) (lf 14564384967) (lf 3195149)) (node (lf 2886000675) (lf 4228341791) (lf 69825364418639) (lf 3522871)) (node (lf 58827831877675) (lf 47834058006599) (lf 8389533805) (lf 3457383))) (node (node (node (lf 954862087519248530) (lf 116560312827956) (lf 954862087519248530) (lf 954862087519248530)) (lf 1482805) (lf 7449747535) (lf 1711436585126035516)) (node (node (lf 6241394717) (lf 2080894) (lf 6241394717) (lf 6241394717)) (lf 1116994424628641944) (lf 1117012018962530504) (lf 3408153)) (node (lf 99517145063587) (lf 105015911309471) (lf 23891312676) (lf 3342661)) (node (lf 1053944579064430763) (lf 1035945575462789314) (lf 1135039063399415980) (lf 3457393)))) (node (node (node (node (lf 630813) (lf 3416479) (lf 630813) (lf 630813)) (lf 15906218149) (lf 8560262138234951729288) (lf 110621361574202983892762670)) (node (node (lf 1253401) (lf 138550679928886) (lf 1253401) (lf 1253401)) (lf 11437260579666835947542) (lf 114912791199944) (lf 17114579134)) (node (lf 2080595991) (lf 4094124077) (lf 999920078253801626) (lf 3211559)) (node (lf 127005338427555) (lf 1597507) (lf 136905372803241) (lf 3473749))) (node (node (node (lf 1812111379) (lf 109961363914776) (lf 1812111379) (lf 1812111379)) (lf 11879702695) (lf 129207314768067) (lf 1153054011597586640)) (node (node (lf 7969822186296669536392) (lf 128656283091016) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279136309) (lf 186923151433796) (lf 3326211)) (node (lf 8191210140627843104918) (lf 139100906021045) (lf 139103053717709) (lf 3195187)) (node (lf 97318121824393) (lf 5167980613) (lf 129758144315562) (lf 3318163))) (node (node (node (lf 46732801155093) (lf 117659019165736) (lf 46732801155093) (lf 46732801155093)) (lf 97318457409704) (lf 14832738507) (lf 136904835801273)) (node (node (lf 120407194820755) (lf 131955757547606) (lf 120407194820755) (lf 120407194820755)) (lf 101717107974313) (lf 14967038103) (lf 3326221)) (node (lf 11208532131) (lf 8523341879) (lf 140202699612375) (lf 3522875)) (node (lf 10994736874783114616866) (lf 56630687948871) (lf 68727060930605) (lf 3441003))) (node (node (node (lf 47830836387863) (lf 126455917625396) (lf 47830836387863) (lf 47830836387863)) (lf 29140480991253) (lf 6375989319) (lf 140754468831452)) (node (node (lf 10805813403) (lf 138553901154406) (lf 10805813403) (lf 10805813403)) (lf 34638576115755) (lf 1794139) (lf 3162395)) (node (lf 98967590576290) (lf 140200551833775) (lf 196819964190790) (lf 3408201)) (node (lf 7315234859) (lf 40136939708425) (lf 69826572574827) (lf 3424627))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x245e16282d110e1 0x215a48cc2b7051e 0xb1432a491b85b2 0x12c4259800c8cab) (w 0x1fec4158808923b 0x208248fc6490c9e 0x248e33789218d8a 0x1b8a492c6e30061)) (q (w 0x1401886b51032 0x24a60c6818f124f 0x19c2495c3c11175 0x24be2eb892d8662) (w 0xaa498c3690d1d 0x1e3a499c5ef0bda 0x24de3c28935902e 0x24e636688090c99))) (q (q (w 0x24d4370493b8f46 0x24f60b38574926b 0x202449fc82b0e99 0x1ac440b86d49283) (w 0x251600289438046 0x10fc2e0494780c2 0x1ac635880049293 0x1b5a4a5c5fd0b01)) (q (w 0x1b8c35bc0230d6e 0x25360b381648daf 0x170c11084610055 0xd0c499494f8b7a) (w 0x254e29d802a92a3 0x250e00281731285 0x13024aac6cd0f31 0xa0a4abc6c30f36)))) (q (q (q (w 0xe24acc6c30e86 0x23224adc5630ac2 0x25543d1495d9256 0x257e0c5829c92ab) (w 0x1f2a4b0c081053d 0x25962b989638d8e 0x259e1be85670d3d 0x1f5a4b4c0550981)) (q (w 0x25b63a9896b8ff2 0x25be423805f10f9 0x25c604280831251 0x1f1c4b9c81f1015) (w 0x25de351869892eb 0x25e61be837b0071 0x23b24bdc4610cfd 0x7ac18c497d8bfa))) (q (q (w 0x26060c1816492ff 0x1f6a4c1c6a50d31 0x261640d87db9056 0x261e2e6892d0b62) (w 0x162a4c4c1670529 0x16ca4c5c1950b32 0x7c42e1498d8b8e 0x264611381dc931f)) (q (w 0x15da4bdc45f12f5 0x20ac3e849938782 0x9941938280932b 0xfb42cb858a932f) (w 0x266e17182b09333 0x194c4b9c9730e85 0x267e1ef84ce933b 0x201c3bd49a18a9a))))) (q (q (q (q (w 0x268e1f6858a8ef7 0x1e9c4d2c80f105d 0x133c241857e934f 0x1b343ac49a987be) (w 0x1c8640387208eb3 0x26ae406880f0fe9 0x26b62bf89951011 0x20244d7c82b1051)) (q (w 0x26ce32b868f1363 0x258c3a349b58c0a 0x26e61768666936f 0x1d224ddc81f0f35) (w 0x1fe43cf49bd8f86 0x270626189bf8f96 0xac24e1c6c90f41 0xc7418149c585be))) (q (q (w 0x27264d88650938f 0x1e6c361880b0ca1 0x1d2e365874a9397 0x1d024e6c6c30fa5) (w 0x13a433049cf927e 0x274e273866493a3 0x202c4eac81f1039 0x276632b867313af)) (q (w 0x19243a0882b0ff5 0x1cae363872a93b7 0xaba4eec3230ce5 0x25ac2c049df85c6) (w 0x1fc431449e19022 0xc4a4f1c8290d9a 0x20a434849e5867e 0x182c34649e78d9a)))) (q (q (q (w 0x133c240868c93d3 0x26c64d8869093d7 0x279c3a049ed8ca2 0x27be2eb857493cf) (w 0x1b8c380c8190e01 0x1a3a069c03101a6 0x26e2371c6910906 0x203432749f18b46)) (q (w 0x203c3b449f38d8a 0x205c37f49f5901a 0x27de362880c8dff 0x1d963a6882b0ec9) (w 0x1a3a4fcc59d0cc1 0x1f0c37d49fb934a 0x1c924fec8130df7 0x17cc01549ff927e))) (q (q (w 0x280e40f87c69403 0x1d0a502c9c90d19 0x204c3284743903e 0x11dc34646c98d92) (w 0x28263a18766940f 0x1982505c2e30cc9 0x91c01c4a0d8b22 0x27160cd89c4941f)) (q (w 0x1a3c508c9391051 0x28561f685869427 0xc4a50bc5650d31 0x66c2c44a1986f2) (w 0x287630285809437 0x1e7250fc6050afd 0x24843a24a219242 0x28062f88a009447)))))) (q (q (q (q (q (w 0xe22512c9c11325 0x1f12513c13d048e 0x203c3944a29935e 0x28ae30b868c8e53) (w 0x199a396c6cb0e59 0x175c3374a2d85c6 0xc436086ea945f 0x1ef2375c7c10d83)) (q (w 0x17c401547bd902e 0x281e23a8a069463 0x28ce19185d70ce1 0x28c251ac3db0afd) (w 0x1f12518c347068a 0x95c0db4a37932a 0x28ee41587a29473 0x1e9a51ec955099d))) (q (q (w 0x269c26747a7901e 0x29061af8690947f 0x24ba521c82b0f89 0x26bc40d4a459042) (w 0x1b1c3e58576948f 0xbbc33146c78f3e 0x292e17786649493 0x1a3a526c1830b11)) (q (w 0x26ec4054a4f86be 0x294e0c1829c94a3 0x1e0a52ac1a10561 0x27dc32647838ff2) (w 0x2966508869094af 0x1b0c52dc80b0c99 0x297e261879b14bb 0x1932530c1930561)))) (q (q (q (w 0xb443284a6392ea 0x299e2c9858894cb 0x1922534c3eb0b0d 0x206c535c6cd0ff6) (w 0x191a537c67514db 0x14f44a94a71890a 0x11a623483cc92a7 0x22ec539c4e911b1)) (q (w 0x29de1f9858694eb 0x74253cc19f0b11 0x15045004a7b8336 0xa4a53ec6830d02) (w 0xd2a154c15f0552 0xf321a5c34d004a 0x1e121a6c3ab08ba 0x26dc2ba4785902e))) (q (q (w 0x10ac213894494ff 0x141c06480cf1503 0x2a0e0eb81db0a12 0x186c37487bf0fd9) (w 0x26fc25f461b8062 0x2072542c3c10ae6 0x248c3e44a5d94ba 0xa0a544c573150f)) (q (w 0xcc43394a8b80be 0x2a3e2e6866e951b 0x1ac2548c3db099d 0x207449646b18d66) (w 0x1ace329880b0d86 0x15ca549c9c10ae5 0x17c2604a958782 0x2036491880c952f))))) (q (q (q (q (w 0x8a54cc2d50ca1 0x17142ba46d58daa 0xc741404a9b82ce 0x1f4254ec2d104ca) (w 0x17c26149399272 0x2a863078a4e953f 0x10b2551c5cd1259 0x2a962db85b3089a)) (q (w 0x134a553c263053d 0xf442694aa98102 0x81c10083949557 0x1b5e36b8030955b) (w 0x1c7c35ac8190d69 0xffc053471f800a 0x2ac62e38572955f 0x1d42559c82f0d1d))) (q (q (w 0xd7c55ac29d13f6 0x2ae6350867e956f 0x192255dc31b051d 0x17343384abd84d6) (w 0x16443538662957f 0x2b0e1e185729583 0x62c2c14ac58b9e 0x2041aa829e958f)) (q (w 0x2b2e1df85729593 0xa3a566c60f0b01 0x24843e44acf85c6 0x18a233ac6751243) (w 0x248455f4ad1835a 0x2b56307857e95a7 0x1daa56bc7c50ae9 0xf044e046cb8d96)))) (q (q (q (w 0xb6c329476b952a 0x2b6e351867e95b3 0x15d256ec6a30d01 0x202c3e3c6c30f8e) (w 0x6842c54adf8ca2 0x2b8e0d0858e95c3 0x198a572ca630ae9 0x298c4c94ae785da)) (q (w 0x2ba617382b094c7 0x392575c54b0d31 0x17fc3464aed896e 0x2bc651d874095df) (w 0xa02579c5210cfd 0xf0425f4af58636 0x2be612b862895ef 0x1342578caf10505))) (q (q (w 0x20457dc6cd0f46 0x1b243d54afd8f32 0x20426846c989a2 0x20444b18a9495ff) (w 0x1302581c5c71603 0x28ec4044b059396 0x2c2612b81b4960f 0xa1a585c1710aed)) (q (w 0x28f42604b0d82e2 0x2c3e18d8672947b 0x2c462678955097d 0x1ff2589c3db0782) (w 0x1d5258ac7a5103e 0xc1258bc7ab0f86 0x6342c04b19863a 0x1b344148a409637))))))) (q (q (q (q (q (q (w 0x2c7602f8b048d9b 0x5c414089b71325 0x2c8640787d4963f 0x203c3a84b23905e) (w 0x290414e882f0ea3 0x27343fe4b2586be 0x62c3248581139b 0x2ca60c58580964f)) (q (w 0x2bda595c4e90ccd 0x1a323cdc6c30f36 0x1b163ea86c5105e 0x1a32596c6050d19) (w 0x13b45254b2f9422 0x290e521874c9663 0xbda599c1710ae9 0x1a0217ac2f500de))) (q (q (w 0xa0259ac31b0b8a 0x17f42bf4b3784c6 0x2cee0b882809673 0x208259ec2e90181) (w 0x20343274b3f93e6 0x2d0e523868c9683 0x30a5a2ca470ce5 0x20ac3f84b4780de)) (q (w 0xa02414c8291693 0x20325a5c8270e96 0x19ba5a6c64f0bae 0x19ca361c6c3103a) (w 0x26142d94b4f864e 0x2d4e2e4866e96a3 0x1f5e3fc87d70afd 0x19325aac4cf0f52)))) (q (q (q (w 0x1b9401849ad935a 0xa7c4b8829c8dcb 0x2d6618d868096af 0x1e6e326879b1015) (w 0x12e6003800b0971 0x2bfc1af8b17053d 0x1a3258bc0810586 0x2d6e30283db147e)) (q (w 0x1a3a5aec5c70ae9 0x26f41414b5f86b2 0x294425f49bd8f42 0x1fe43fb4a518c9a) (w 0x2d861a982ac8fef 0x1a425b1c1950b11 0x1ffa5b2ca1f1646 0x2696324868d134a))) (q (q (w 0x100a5b3c96b0f51 0x175c54a4b698782 0x2db62eb862696d7 0x26ce1af82c51365) (w 0x1e023abc76d0ead 0xbcc3334781901e 0x1f5e3eb883096df 0x28fa37cc80f0df1)) (q (w 0x20cc3464b7187a2 0x1f225b9c7ab0f86 0x248c3ce47c9901e 0xf045bac4bf1247) (w 0x1e76407879c96ef 0x18c25bbc5d716ed 0x1a8434c4b7984ae 0x2df62ed857496f7))))) (q (q (q (q (w 0x1bca363c6c7097d 0xc404386e70fd6 0x1bce40b87e8810f 0x1fa63248b15099d) (w 0x2dfe2bf8a370ae5 0x20025c0c9b70501 0x205c370496592ca 0x19244e6857e8dc3)) (q (w 0x2c5457f49cd87b6 0xecc2214b15957a 0x2e0459944438a3e 0x159c34e4b8182e2) (w 0x2e1601c83811707 0x2e0e01c89791705 0x18d424f84650cfd 0x25964b28648970f))) (q (q (w 0x216c42e8b898782 0x2e2c1668b809717 0x994131888a9703 0x17142538b81171b) (w 0xc6c1c182410c8a 0x2e461bf8038971f 0x16742cf8b87171e 0x1a6c34c85650ace)) (q (w 0x2e441794b8f8d4a 0x17c424f4b9384ee 0x9045cac6410c8e 0x13a45c982e70706) (w 0x2e3c331866109da 0x1a6434d85650ace 0xf043634b8f8d4a 0x27e25cbc1711727)))) (q (q (q (w 0x2bdc45149f989d2 0x1fe43cf831d114a 0x2e040b885750f96 0x1f2e1bf8b8d1716) (w 0x15942b38a7d0072 0x19842cf86990d36 0x2b742e286830a42 0x2e0635289f9171e)) (q (w 0x2e662b385650071 0x25da3e5c7cb0d35 0x1a0c29087cb1732 0x27e45c78add0b8a) (w 0x1f2e5c084e70d4a 0x1a625c0c25b0c8d 0x25da5cdc0390ace 0x2e045cd4b9d8aca))) (q (q (w 0x2b742cf846d093e 0x27e45c787cb0d06 0x1a6a3e5cb9d0d4a 0x1f2c5c18b8186f6) (w 0x200a3e5cb9d0d4a 0x12fc3d086490f86 0x136c507858c8f43 0x164434d856709b7)) (q (w 0x2e743528977141a 0x20ac3fd8abc971f 0xf043e288a3111a 0xa540b386c70aea) (w 0x19f42f88545021e 0x159c4c147fb8b8a 0x192255ecb9d0072 0x1d3c3fec81f0ffa)))))) (q (q (q (q (q (w 0x62c1a9829d1737 0x129c5c54b9f8582 0x19141358b9f0b8a 0x2af41208b95170e) (w 0x2e2e35289f9173a 0x29f429087fb1149 0x21cc50083470d06 0x2e545c386451716)) (q (w 0x25e455e824106fe 0x27e45ce87cb095e 0x1fec4474b8b8d4a 0xd1c3418a7d0a42) (w 0x19145c588711402 0x9041bf8b95170e 0x1f2c2578979157a 0x1fee35289f9173a))) (q (q (w 0x29f42908a851195 0x22f450083470d06 0x1f2c5c787fb10fe 0x2e545c386450b8a) (w 0x9043528b9d13f2 0x9045ca859f157a 0x2e7435289f9157a 0x2b9a3e5c6a50d36)) (q (w 0xd5414e47fb8b3e 0x2e1e1608abd84d6 0x22b25c5c467093d 0x4340394b8f8646) (w 0x19825cac293051e 0x4f41c44b9d8d4a 0x9c0148348973f 0x2e8e23984ce9743)))) (q (q (q (w 0x2e962a0853f0055 0x2e9e1fa84870c85 0x29c431800f1175 0x1f564fd87d49753) (w 0x1a424fdc7d70d1d 0x2eb61b88bab8ab2 0xe161c380330709 0xe1e01380250bf1)) (q (w 0xab25d7c1a10569 0x205c3bc4bb18336 0x17d401485f68ef3 0xc44081894e8beb) (w 0x27543f945f78632 0x233a5d9c6290ce2 0x2d243e84bb58bae 0x2d262eb8bb28fa3))) (q (q (w 0x2ede12481830399 0xc425dcc55f0d3d 0x24d40184bbb83e2 0x2ef6307868c926b) (w 0x207640f881d0ce1 0x2bfa5dfca470ce1 0x13d40604bc1934e 0x58c1884bc3802a)) (q (w 0x2f1e00a80ba978b 0x1da5e4c16102fd 0x19a25e5c04b0202 0x23325e6c5a309ea) (w 0x7bc1884bcf8b8e 0x1dd6403877497a3 0x1e9235ac6b50009 0x17243384bd393aa))))) (q (q (q (q (w 0x2f5e2a784ce97ab 0x1b7601187bf0db9 0x2f6611c82370539 0x7d25edc3390ce5) (w 0x10d42dd4bdd842a 0x1b86370803097bf 0xaa5f0c1e90621 0xc4a5f1c5e90bd6)) (q (w 0x4141894be5826e 0x2fa640e880a97cf 0x1d123eec81f0fb9 0x2fae1408745901e) (w 0x30a2c5c3d10b15 0x2fa43284bed802a 0x1f863fc87e097d3 0x12425f7c2bd12c1))) (q (q (w 0x10f42dd4bf1887a 0x2fd61fe862697e7 0x1a3a5fbc4890c8d 0xfcc2c74bf99052) (w 0x2ff6014835097f7 0x9825ffc1110a92 0x5d42ba4c01841e 0x7d2602c26d1807)) (q (w 0x1632603c17702f6 0xa8c0c18c099556 0x20ac3a687a31817 0x1d3604086511012) (w 0x2f223d1c1fb1321 0xbc45e149918422 0x2f261788bcc9787 0x1d3258ec2d51639)))) (q (q (q (w 0x1ae4002474d8596 0x1aee35d80048d73 0x1235ec6bd0009 0x1b6c01140058d7e) (w 0x1b6636c80228d7f 0xc2011c6df0045 0x1ba401846db8dce 0x1b7e383812a8063)) (q (w 0x4aa373c7090255 0x1c4c0ae412b8e16 0x83639b820c82bb 0x9d211dc7390475) (w 0x1dc41d342758e7e 0xe9e3b783a68dd3 0x1922383c8010c91 0x200c32447098ffe))) (q (q (w 0x192640286488e17 0xe9a106c7f90419 0x1f0c3d543a78ff2 0x1cde3e187b48e27) (w 0x1ba2373c7c30dcd 0x1db437e46e98f86 0x1ce63b6875e8dfb 0x572095c76d0255)) (q (w 0x1db411d415d8eda 0x1cfe41587ae8477 0x1ec23adc81f0eb5 0x203c384475f903e) (w 0x1c7640b871c8e13 0x1cc2397c8170e5d 0x20643c347319032 0x9d640c82748edb)))))))) (q (q (q (q (q (q (q (w 0x1bba369c8070da5 0x201c38b46ef900e 0x1ae640386b88e2f 0x1afa35dc7eb0d75) (w 0x1fac36d46bf8fd6 0x1dbe3df878a8db7 0x1af23b8c7bf0f29 0x1efc01846bd8f7e)) (q (w 0x1c6e3b1871a8063 0x8a002c7630009 0x8f460040238ec6 0x1e1e1318c048ec7) (w 0xe523c5c16f0ae9 0x62c14e87658eca 0x1e5613583550582 0x1eae2dd82150b85))) (q (q (w 0x1ebe1aa82c10729 0x1ec613282cd1675 0x13bc3dac5970ccd 0xa4410e817c8f7f) (w 0x1fae03587c38526 0x17ea3fcc171132d 0x19c23ffc5bb0f56 0xc9c2eb87f91446)) (q (w 0x1fae00387ea8ff3 0x20ea400c20f0b79 0x20da401c2d70582 0x200e40188570586) (w 0x106a402c97d11dd 0x4ec04c4807878e 0x205e31985ba901f 0x15a62b680350ad1)))) (q (q (q (w 0x1a422b6c0330add 0x1734481481986d2 0x2904445481f8bae 0x25f62e685729057) (w 0x24224cbc5fd0b61 0x2f362b98a238b9a 0x20ac600c3590d21 0x301624783f89057)) (q (w 0x7ca606c5930b0d 0xdc24685c30f56 0x30465f185ba981f 0x304e0f88be30b79) (w 0x226260ac19f0b1d 0xb2441b4c178b9a 0xb7441d42cb8596 0x17da165c2cb10ae))) (q (q (w 0xc8c1ca45f783e2 0x108260dc3551833 0xa7260ec489091e 0x153c46c4c1f84d6) (w 0x1ec2610c8f711ce 0xafc42b47b1863a 0xb4c4384c2390aa 0x2152611cc230592)) (q (w 0x2492612c2d905a2 0x279c3d84c278e02 0x1ae43c449e786b2 0x30ae1e184be9853) (w 0x1ec2579c5c515e5 0x30b613286490e96 0x2064617c7fd1059 0x30c64168c009033))))) (q (q (q (q (w 0x198a619c5d10f15 0x1ae43814c3585d2 0x309e61380d0986f 0x1e5261cc2650ff9) (w 0x20245324c3b84ae 0x13d43324c3d94d6 0x16444764c3f85d2 0x310e2cb86609883)) (q (w 0x2512622c3551141 0xba43324c47819e 0x198a625c4f31893 0x25cc5324c4d8b22) (w 0xdac36b4c4f8f62 0x183c4d24c5186da 0x95c1668394934b 0x3156365883498a7))) (q (q (w 0x1b5262bc1110a89 0x95c3174c598f0a 0x31760c58acc98b7 0xaba0b6c16d0501) (w 0x95c1ca4c5f811e 0x6240c2892698c3 0x31962fe8af898c7 0x1982633c59d121d)) (q (w 0xdb43484c6989ce 0x31b6612864e98d7 0x1f9e2f280230fcd 0x27b61ac82d913d9) (w 0x31be476860511e1 0x30aa638cc2d10c5 0x1ff44054c2b8a46 0x31d6132891e98e7)))) (q (q (q (w 0x1a0263bcc7110f9 0x8cc0694c799266 0x31ee2e785b281a7 0x6d263ec00f080d) (w 0x1841414c7f801e 0xc9613283251903 0x310a641c1e70b79 0x13a46214c8589ea)) (q (w 0x321e1e085789887 0x6c2644c05b1609 0xe2645c22d046e 0x24ec2684c8d87e6) (w 0x31262768c489277 0x6ca56bca6b15ad 0x1b4e36981850022 0x23ba647c16303e5))) (q (q (w 0x23ba648c8f10bfe 0x20144784c938c1e 0x325e25488c8992b 0x101264cc5931429) (w 0x1740554c9b8782 0x22042ff8882993b 0x155c51f8a2a993f 0x328e24084ce9943)) (q (w 0x1c1a4f5c55713d5 0x16c2604ca592d6 0x10e02184d0994f 0x19c2654c03d09a1) (w 0x32ae2eb85751242 0x1ee2656c75b0609 0x14c62988caf8d7e 0x1a4262ccc59085d)))))) (q (q (q (q (q (w 0x178435b4cb1948e 0x127a65ac9251967 0x178c3384cb788b6 0x1e2a65dc3291973) (w 0x7fc1814cbd8bc6 0x16f20ffc3290ce2 0x116435b432983aa 0x16c09180d2997f)) (q (w 0x99414183050606 0x193c4a08c1e81a7 0x62c47e49418316 0x330e0ce82ac9983) (w 0x1c42662c4250b75 0x10fc00647118db6 0x1424225850c998f 0x12a42538c208897))) (q (q (w 0x314e18e8c529993 0x13b459e4ccb86b2 0x13d43da4b3d811e 0x33362cb8a148f6b) (w 0x522667c1831439 0x334605f80c1020e 0x185c1ec87d71455 0x334e4ea874e8faf)) (q (w 0x51a66ac7450505 0x1e2c35b47118e22 0x33660c2858099af 0x28742eb8ad10ae9) (w 0x336e2c8866695a3 0x251266ec31d18c1 0x141c06780c90a46 0x8c3cb4cdf8a1a)))) (q (q (q (w 0x17fc3474ce1892e 0x33961e08ab099c7 0xdac673c60d0d1d 0x33ae3fb862699d3) (w 0x2bba676c9630e0d 0x125a677cab11452 0x181447c4cf18f1e 0x2d72679c68d15de)) (q (w 0x1e9c5484b5d82e2 0xebc24583f499eb 0x156e375855a99ef 0x1bae3a3896316b9) (w 0xd223a3c00f1935 0xb3c5454c9b8442 0x1ce639c88269517 0x33e640d873f0a0d))) (q (q (w 0xa0a3fcc2cd0ff1 0x25ce02f8a9912e6 0x28aa67dc5530d19 0x9a41414cfd8aa6) (w 0xf4c2694cff80ae 0xa7c11a82a087a7 0x11fc09489249a03 0x341609980969a07)) (q (w 0x8ac50e87d10c51 0x341e30285d7046a 0x340c07e82030d6d 0x1a3c33786711a0e) (w 0x1f144b189af1046 0x18a424a83fd0ae6 0x342630285d70c4e 0x341c685c6b71a05))))) (q (q (q (q (w 0x1a3c10383bf01fa 0x15d42b9866f0ce2 0x1fc43e489d5135e 0x18142eb87f50fe6) (w 0x2fd42b947f19a12 0x20bc41887c90fee 0x18142eb87f10d1a 0x1c6449681748fe3)) (q (w 0x54422a80fd0dba 0x2b443378671040e 0x1fdc2ba8573143a 0x20c43e48b2113aa) (w 0x18142eb882f105a 0x11fc227849695a3 0x19bc228849697eb 0x2fd42b989631046))) (q (q (w 0x175c31386e10f1e 0x1fc43478d070252 0x1814568868d08fe 0x2fd617182ac8fe3) (w 0x115407e82071a15 0x15cc33786711a13 0x1fcc3e489d50aea 0x1a342eb87f10fea)) (q (w 0x1814568868f1a0e 0x19c41c686288fe3 0x1f4c59089d50fea 0x2b4434787f10afe) (w 0x1ff23f8c5d70c0a 0xcdc65c4ad184ce 0x2d860c18b60866f 0x1c224a1c16b1285)))) (q (q (q (w 0xde41884cb984ce 0x1241bb80989a0f 0x342e171899b055a 0x3382686c7c90ae9) (w 0x19bc19a833308a2 0xd743704d0f8ce2 0xe72680c29f1a02 0x1e42688c335028a)) (q (w 0x2d7266bc49719ae 0x280c3f94ced99da 0x17fc2b98d1395f2 0x345e0b88d0c9a2b) (w 0xc4c18b824517b9 0x8bc0ab81dc9a33 0x189c4d5864e9a37 0xc4c10983189a3b))) (q (q (w 0x25664ac874e9a3f 0xaa690c3a907f1 0x249a691c345068e 0xfe2692c3dd07be) (w 0xa8a1fcc3b1090e 0x1d5c0da80a90722 0x1ea43d6872b0dfa 0x2041ed800f1552)) (q (w 0x2d9c2c141b58316 0xa42693c4d316cf 0x34ae1778d2980de 0x19da696c1730ae9) (w 0x522697c5e30666 0x255454b4d318262 0xeec4a2495595fe 0x5ac0308d338786))))))) (q (q (q (q (q (q (w 0x199a69acca702e6 0x165c1fa4d378b46 0x34ee2f385ba9a73 0x30c05f812d0291) (w 0x34fe2a78a409a7b 0x95c68687690729 0x2bc457f4d4182e2 0x95c3d74af180be)) (q (w 0x350e12b81b08f5f 0x13b46a2c2f10cc9 0x2fc04681489a8f 0x5c456f408d8186) (w 0xd7c14e4d4985a6 0x35360f785bc9a97 0x353e1b78bd90d1d 0x35460b9832d0501))) (q (q (w 0x19c26a9ca5d0ce1 0x2f643144d558646 0x3e42604d57849e 0x3cc2604d5981fa) (w 0x356e6ac839701ee 0x11462278451097d 0x3d61cd80f50729 0x1a7a4b9c2d512e5)) (q (w 0x2c9a6aec3530a96 0x27843274d5f8bfa 0x35860c582c913c3 0x19ca342c31b0d09) (w 0xe8c2164d6394ba 0x1fa26b3c47d1acb 0x3141894d6987b6 0x35b62848d6b86a6)))) (q (q (q (w 0xa7a583cb0709a5 0x3421b8c37100fa 0x11543374d6f807e 0x4402f83c49ae3) (w 0x1b82008c7730d9e 0x6942c74d738c26 0x35de2ff898c9aeb 0x2bf654b854f15f9)) (q (w 0x26f602f89bd152d 0x1d146bcc8211519 0x1ad46814d7b8506 0x1a44371855a9afb) (w 0x36061dd86b89aff 0x2726c1c5990ccd 0xf5c267412d825a 0x27d41cb43d78aae))) (q (q (w 0xcbc64049f58ca2 0xd74042829e9903 0xe5214fc2630572 0x32c45464d858662) (w 0x3612658c5250a9e 0xa0414e8d87835a 0x20d43a287510d96 0xd7c13182b9105e)) (q (w 0xdec18c4d898662 0x90c2de4d8b83de 0x363e23f857e9b1b 0x5760ae832d03c1) (w 0x13020b6c32d02d9 0x1a9c50641e18a4a 0x364e29286729b23 0x302a6cac33f0529))))) (q (q (q (q (w 0x1262605c7510f4e 0x101c24cc40508e6 0x366613787fc9b2f 0xa026cdc2290729) (w 0x366a6cec15902a2 0x9a43fe4d9b846a 0x36864ea87669b3f 0x69a6d1c3950ce2)) (q (w 0xde434f4da5848e 0x36a612082609b4f 0x36ae08d811d0d21 0x1a426d6c5610d3d) (w 0xd8c36b4daf8a9e 0x36ce2f085309b63 0x13426dac3790d35 0xedc2bb4db78a9e))) (q (q (w 0x36ee307868e9b73 0x69a6dec1711325 0x155c5154d8d9b1a 0x37062aa86909b7f) (w 0x1d1a6e1c52b0ce5 0x5bc0d8474787b6 0x15442684dc584a2 0x3341ab812a9b8f)) (q (w 0x371e03f8dc68257 0xa1a6e4c0790569 0x36f2196c32d02e6 0x286a4e0c3c11382) (w 0x20844964dbd8b2a 0x373609980989b97 0x373e2f183330ce1 0x1266007849918f9)))) (q (q (q (w 0xaba63ec6a30d35 0x17c4e04dd1812a 0x374e04080a49383 0x37560b582670509) (w 0x5bc6ebc1691289 0x134408e80a49bb3 0x322c2c04ddb80fe 0x81435b4c8b8312)) (q (w 0x377663189250362 0x375e2ba878b1bad 0x37646eb8c8b1bb9 0xf7421886e89bbb) (w 0x8d46be4ddf9352 0xf0c1dd89429bc3 0x15641b186929287 0xa54176817c9bc7))) (q (q (w 0x4140734de58522 0x37a610881f29bcf 0x27ce41782c513e5 0x9826f5c10301c9) (w 0x11742204ded8432 0x37c6639864c9bdf 0x20426f9c54f0d19 0x11ac1e44ceb99d6)) (q (w 0x34d669a84c09beb 0xc5608881050629 0x2e526fbc2550dad 0x22026fcc293009a) (w 0x13403a4dfb8bfa 0x108c1fc841e80eb 0xac409c809887f3 0xae414e4dfd855a)))))) (q (q (q (q (q (w 0x98c3f44dff84c6 0x203e028880e9c03 0x380e035807101cd 0x381632789751561) (w 0x16241f381a10019 0x2492703c5930b0e 0x1a3c3718dab045a 0x2b2e2f08aca9c13)) (q (w 0x15da705c1990b11 0xd1c3414e0d8f92 0xd0c5004e0f9266 0x309a708c6830cfe) (w 0x1434283812101e2 0x34413887fc81e3 0x1b6c37287050d72 0x48401f80ef0472))) (q (q (w 0x141c284869108fa 0x4440154c278ebe 0x12d40064e1388da 0x5a70bc4b71c2b) (w 0x133a70cc2ed05de 0x16644dc4e1b9476 0x339e1158ce69c3b 0xaa3f7c6c10fdd)) (q (w 0xcf40154e1f8442 0x388e1478e218676 0xa4c147810d1c3d 0x38960f885c09c3f) (w 0xaba713c00900e5 0xe526d2c2b11b4a 0x171c2d84e298d96 0x38b619f83109c57)))) (q (q (q (w 0x167c717c2e70cc5 0x5c453f87b09c63 0x38ce191888a94ff 0x38d601887230321) (w 0x108a71bc3af0b75 0x190a690c4211a42 0x12404e4e398b8a 0x27a271dc0c30182)) (q (w 0xf442c34e3d935e 0x39066178dae9c7f 0x390e3fe874f12c1 0x2dd2722ca3b1521) (w 0x175c5444b758b92 0x391e294866e9513 0x18a724c3270505 0x17342ba4e4b8dde))) (q (q (w 0x393e07183169c9b 0x1934728c9750aed 0xad40e182ae9ca7 0x1a1c18d83949cab) (w 0xe5272bc5c50c4a 0x1245ca4e59840a 0x171c5724e5b8526 0x397e12b839c9cbb)) (q (w 0x2582730c1f30b85 0x120c3134e6386be 0xccc1ca4e6588ea 0x12cc03982949ccf) (w 0x3c16b8a389cd3 0xd8430c868e9473 0x28ec4d789ea9cd7 0x328e2418ca293d7))))) (q (q (q (q (w 0x39b603f855909a1 0x1572737c05f050d 0x1a3a3e0c6c10f82 0x18c2738c60d06de) (w 0x345c4104e73892e 0x58c18c4e75925a 0x9543144e778716 0x93c6fb45df8bbe)) (q (w 0x39e617486669bef 0xcd473dc52f0ce5 0x1b0e36187a49cfb 0x39fe348812509a1) (w 0xe5a740c5010b61 0x179c33f4e8381ee 0x7440af817e9d0b 0x2fe457c417f83a6))) (q (q (w 0x1602743c5ff17f3 0xd7c0c58e898faa 0x3a362ed86d49d17 0x5f2747c2d90c9d) (w 0x59c1474e9182be 0x2afc2ba8e938636 0x6040b24e958b9a 0x3a661b186909d2f)) (q (w 0x1ada101c20304b1 0x13cc66d4e9b8666 0x3a7e59186929d3b 0xf225f7c26317dd) (w 0x15ca1e4c4cb0956 0x1602750c80b1406 0x3a8e30c868f046a 0x187a38fc71f0321)))) (q (q (q (w 0x5442ba461f8fde 0x3a9613182a08fdf 0x3a9e003815f1729 0xe5c1ce822b04b1) (w 0x3aa60c982ac8457 0xa52755c9bb097d 0xc6c6a94ead80de 0x3ac60f885bc9d5f)) (q (w 0x5f2759c33f0d0d 0xd7c6ff4eb582c2 0x3ae619386709d6f 0x1bc75dc2eb0525) (w 0x3afe19187ae9d7b 0x3b0602f82bd0505 0x2e5472d80071b49 0x23c17082b09d87))) (q (q (w 0x3b1e1bc82ac9d8b 0x3b2600782d7036d 0x307a59bc2b9166d 0x13c6e64ecb86d2) (w 0x29a653480389b9b 0x37a2682c04f1a09 0x90c6474de982c2 0x5b6166816c991f)) (q (w 0x6d2578c2bd15e1 0xb346a041b58582 0x150c01385469a83 0x151e080802a8a87) (w 0x2bc2766c5d11a59 0xb0c7314af184c6 0x39a62538e689cc7 0x74268ac5c71a29))))))))) (q (q (q (q (q (q (q (q (w 0x25644b04ecf802a 0x3b461bf869a92b3 0x33763d88a0919b9 0xf7c1ee875716ad) (w 0x69a769c7e90c92 0x3b56173831902c6 0x5ac2fe815d0501 0x25c435c87350b02)) (q (w 0x134437280310106 0x1e941aa835b06ba 0xf7c1ee874b12d6 0x192438387fd1da6) (w 0x57615c82631c02 0x2ce276bc1970559 0x116c2504ca5994a 0x14944734ed9890a))) (q (q (w 0x15fc4764edb9192 0x220c6fd887e9dbb 0x3b7e02780e49bf7 0x1522770c5d7115d) (w 0x4e41c14549804a 0xae416688569dc7 0x3b9e536866e9dcb 0x3ba6439826b10e1)) (q (w 0xf04775c3db16fd 0x3bbe21f83f49ddb 0x3a2a778cc0110e5 0x27546aa4ef38c1e) (w 0x3bde5238c009deb 0x56c0ef4ef99aaa 0x77e74d892482b7 0x1a525a1cb43151d)))) (q (q (q (w 0x162274dc7fd105a 0x291c6aa4efb8346 0x7542d94efd96be 0x3c0602380d09dff) (w 0x97a366c6cd1035 0x1b343374f03841e 0x3c163fb86288d9b 0x2fb2783c485196d)) (q (w 0x72c00b4bed85e2 0x3c263ce84be8397 0x35ba785c26b18e5 0x35be28585070246) (w 0x355a35ec6bd0e31 0x1b6437087170f0e 0xefc2014d578daa 0x9541ca4f0d892a))) (q (q (w 0x6340ba4f0f8666 0x2754519418d8316 0x2e461c08b909e23 0x3b3a789c26b1be1) (w 0x183c4404ecf8b42 0x3c5e06d83169e2b 0x3b7a78cc32310e5 0x2404c4edf8266)) (q (w 0xcc01b83f51e37 0x3c7e04982b49e3b 0x16224d1c59b1345 0x10ec0fa4f218b32) (w 0xebc220443b8016 0x383c33f4f238916 0x3c966918c789c1f 0x7ca793c53b0a7a))))) (q (q (q (q (w 0xb145ab4f29848a 0x3a7c50e4f2b86aa 0x2c8c2c04e9f8c0a 0xe341404f2d8d26) (w 0x1cb43a5829d0362 0x15dc3e287cf127e 0xe3615d818b02e2 0x1a7a396c13d17c9)) (q (w 0x10e428f4be586f6 0xd04185802b12a6 0x24cc2de4f2f8686 0x36866d08d549e63) (w 0x874799c111069d 0x25e25980969e6b 0x3cde44a818b11d9 0xe279cc35f121d))) (q (q (w 0x87c14a4f3b8ac6 0x3cfe69186811e7b 0x34a261ec2651879 0x179c2df4f418212) (w 0x3d161f5858c9e87 0x5cc2ba820b0501 0xc4409a8de69e8f 0xa4c6114de7862e)) (q (w 0x7941884c23856e 0x39c01581350682 0x39661058e589e93 0x3d2e34786e30c35) (w 0x163a7a6c2d910bd 0x3d4634f8f4f891e 0x2d4655f85cd16a1 0xa527a9c4a711b1)))) (q (q (q (w 0x384217ac28f05ea 0xd045d24f558d46 0x3d563518f5514fa 0x30547abc1a10715) (w 0x11842fd4f598b1e 0x263c2de89510442 0x3d7621386d69eb7 0x3d7e1a183410055)) (q (w 0x236a7b0c0710529 0x123c346858f0c1e 0x4d40734f638a96 0xd1414a4f65862e) (w 0x7b401c4f6782f2 0x1a0c518867e83db 0x3dae0bb828e9ed3 0x2b327b6c5c711b9))) (q (q (w 0x1a7a362c60f0d8a 0x84c0fb4f6f86fe 0x348a7b8c165051e 0x3dce340867f0a7e) (w 0x3dd6277859d1739 0x3dde53e8a311ee5 0x3de66fe81930019 0x3dee16d82c51075)) (q (w 0x199a7bec2df1c3d 0x3dfe2d184ef05ce 0x5a5f0c34117c1 0xa027c0c2e905ce) (w 0x16a27c1c3951412 0x29265248a4b09ea 0x323a7c2c4b70019 0x32fa7c3c5c30f56)))))) (q (q (q (q (q (w 0x2a341028e0901ee 0x20bc6c28397125a 0x32fe19887691042 0x18f631e86330445) (w 0xac26c2c5250a15 0x1b45004f898336 0x193233ec67d0522 0x18546b94b07960e)) (q (w 0x68c1bf82ac9ae7 0x3e3624383f49f17 0x3c32b89fd014d 0x940be49fd85ba) (w 0x3e465ca80731f1f 0x9827c9c2df1dad 0x3e560e881cf042e 0x2eca782c5c91e09))) (q (q (w 0xb7c5d84f9784ae 0x3bfe77f83109f33 0x24727cdc43f0b75 0x1c5c36c4f9d975e) (w 0x18fc10d825e9f3f 0x51464e4fa18c8e 0xfc61f8858e993b 0x3e8e1ba83770071)) (q (w 0xfc40064fa587e6 0x166c7a24f1f9e3e 0x3ea60cb82b29f4f 0xc127d5c1970569) (w 0x138c60a47398e72 0x138e0d182b51e3e 0xc64396821303e9 0x171c6894f1f826e)))) (q (q (q (w 0xbe27d7cb5d1f5b 0x1a8c7bb4fb18112 0x3ed61a6841c9f67 0x311a7dbc2d918c1) (w 0x1d841b940c98192 0x1d861398a6a86e7 0xb44623cb3f125d 0xa0e4ce82829f73)) (q (w 0x242421085c718cd 0xd341e685bb08c6 0x17cc340499d8b8a 0x18442c04c67868a) (w 0x24927ddc1890c23 0x6ca1b2c36506ce 0x25920d9c171059a 0x91c1c543678b8e))) (q (q (w 0x4e409983189f7b 0x3c5e7108f169f7f 0x3f062de85e917c6 0x304601584391821) (w 0xaa7e1c46d0b75 0xb147024fc58686 0x21c444188811f8f 0x118c20484909f93)) (q (w 0x3f2e25483cd0796 0x1a1a7e4cfc91109 0x3f2a7e6c51f0616 0x12a40058561069a) (w 0x237c55888dc9f9f 0x245467789069fa3 0xbac0394fd3921a 0x23ca7eac28f052a))))) (q (q (q (q (w 0x3f5e4b188110c9a 0x3f661a6800b1f95 0x3f5c5e687f111d9 0x3f4c01a8f5911e2) (w 0x3f4e356867e9eb3 0x10247ec854b1eb2 0xed41a683cb1c4a 0x15ca7accfcf0016)) (q (w 0x220a7ebc6911452 0x3f6e434890b1a92 0x23da7acc4a91eb1 0x152c40f83531fae) (w 0x26746a088889faf 0x3f761e5890f10de 0x23ec481860f1e59 0x3f8668a88f89fbf))) (q (q (w 0x3f747ef8e9f10ca 0xc6c18481650306 0x23d475986870302 0x168c248854b1fae) (w 0x104c20b84090b2e 0xf2c01484631c4a 0xd4c1da83cd069a 0x3d667ac8fcf0016)) (q (w 0x3f3e47d83db1181 0x243c47d86c51205 0xe36131838c9faf 0x3daa7eec2ed051d) (w 0x12a47ac4f6b85da 0x97c35486449eb3 0x394a7f1c6871fbf 0x244c4378fe582e2)))) (q (q (q (w 0x23f47f288649fcf 0x3f2e2b08fca9fd3 0x23f27f3cfe71111 0x26c432689050d8a) (w 0x60c7ef8eb31fce 0x152c1a9830902ca 0x3f7a7f1c0371fc6 0x3f647f181811d66)) (q (w 0x38942c985a11f96 0xd341e5802908c6 0xdc00583b5079a 0x193447e4fcb9eb2) (w 0x3f2c2ce83ca9fb3 0x2f327accf590016 0x24543268fcb92ea 0x28a44be4fe39226))) (q (q (w 0x241447e89111b76 0x24144be89109453 0x3fb60b888669fd7 0x3fbe2bb897d1102) (w 0x147a7acc4a91eb1 0x3941c48ff18ac2 0x1c1e6834d004e 0x3d6401b80350016)) (q (w 0x233436288ca9eb3 0x3cde79b88629fe7 0x2fc060810700ed 0x3fde55889069feb) (w 0x24327fcc81f0ae5 0x280c7fbcff91fee 0x3d662548f589ff3 0x36ea7fdc1671ca5))))))) (q (q (q (q (q (q (w 0x31dc4594ffd935e 0x400608080e49fff 0x22d445587f1115d 0xe22801cfff18ee) (w 0x147a802c035006e 0xf2a803c13d026a 0x9ac44a50098016 0x22a4806c9652017)) (q (w 0x171c806500f903e 0x403c459890d120e 0x2e4434b86450cfe 0x39428f80390482) (w 0x193c489500d800e 0x258c4d788110d22 0x3a3c489500f8f8a 0x26bc408869110de))) (q (q (w 0x152c2bb87c512c6 0x404e5148912a023 0xc8c5a450159ca6 0x242448782570bfa) (w 0x21bc48a8901116a 0x4034257856ea02f 0x1c072851f0b76 0xf341a69007004e)) (q (w 0x4024208800b076a 0x9142de50099eb2 0x406630288eca01b 0x21ba80dcc6f0d1d) (w 0x26544a5501d9d1e 0x22845e6818b0f8a 0x24544808909121e 0x3f8447d501f90de)))) (q (q (q (w 0x1fc46dd89029fc3 0x3f867f08864a043 0x15dc3e289af2042 0x408e5918c5ca043) (w 0x1f144838ffd11fd 0x407c7fec5772042 0x59c80a85a30b3a 0xdec1ba8165182a)) (q (w 0x3841878039141e 0x38941a98fcd0a3e 0x405672989129f9b 0x242c4358d151209) (w 0x1a4441789f70c9a 0x166c0b28167202a 0x7ac2a585930b2e 0x24547e5901ca02b))) (q (q (w 0xd4c4a690109f97 0x243c7e388a0929b 0x3fec0e64fc79212 0x20bc4fb864f056e) (w 0x25342d08fc70d22 0x38942a583532026 0x3f1e7e38912929b 0x2c5a7fdcf7b0c9d)) (q (w 0x238444e884f04c6 0x3f247e38e511ff6 0x1684257809d017e 0x5940b38181038e) (w 0x1c4a68eb300ee 0x7ac507854b1c4a 0xe41ba824106f6 0x171c486494d827a))))) (q (q (q (q (w 0x3fda58bc81f120e 0x1a44728c82f0f92 0x3a5a7e3c54b203e 0x168c2ce8fc71d66) (w 0xdec1ba9015129a 0x4f401c8a0f03d6 0x104c20b84091f9a 0xf2c01380291c4a)) (q (w 0xd4c1da83cd069a 0x25368048f590016 0x5927acc37d0071 0x12a44a64fc783d6) (w 0x3f263e48e4c929b 0xea620483a90795 0x10260138029069d 0xf3e2088463079d))) (q (q (w 0x22cc44387b110d9 0x2f365e689148823 0x19c27e6c9211aa9 0x4004061481f903e) (w 0x202a7fbc04f0132 0x3fe6479864d1ff2 0x4002804c8231aa9 0x253470b50018096)) (q (w 0x27dc3278fea929b 0x403c5e68691105e 0xb4415c889c979b 0x403e0c5894a9fd7) (w 0x326bac5991ae9 0xbac148501181c6 0x407e1988d40a02b 0x4086483860f11fd)))) (q (q (q (w 0x216443985cd1a91 0x31dc45688b31162 0x409e0278098a04b 0x32814c0930019) (w 0x3c5443f502b80d6 0x1a5630786949e2b 0x36ea816c0370705 0x99458c502f985e)) (q (w 0x32b6656880a9633 0x40c64538aff1079 0x23bc44a900f10c5 0x2222819c8f111da) (w 0x12942484c9f993e 0x23fc62e886ca06b 0x36ea81bc907113e 0x388414a50399646))) (q (q (w 0x234c5288910a077 0x40fe25a8468a07b 0x2342820c26b12c9 0x270c408864d097e) (w 0x2532821c7cd12c6 0x19cc47a494da07e 0x4116326880b13aa 0x21b24a6c4a91299)) (q (w 0x227c47f89111282 0x31dc45449419166 0x41261708292a08f 0xa4a4e5c9cb097d) (w 0x44414a504b85be 0x31dc45a504d821e 0x41460f485bca09f 0x31725f8c56117e1)))))) (q (q (q (q (q (w 0x2ac44854a37946e 0x414e8218a51120a 0x414c4678ab11199 0x19bc47a5043a086) (w 0x415625483cca0a7 0x415e47d860f1205 0x415c30285ff11f1 0x19cc5478b8ea0af)) (q (w 0x402432688b0a0b3 0x17344be89631022 0x3f94443500991de 0xb241aa89409fcb) (w 0x22cc488886d113e 0x416e29c84689283 0x3f9282ec171110d 0x203c488886d05c2))) (q (q (w 0x330c0ce82b52012 0x3f9480489409fcb 0x164c2d0895b1c2e 0x1a7c23483cb15b6) (w 0x25341da84a9095e 0x40261ac88ac9fcb 0x404e45883592025 0x15ca82fc3591165)) (q (w 0x25f44564c17982e 0x1fac09680bea0c3 0xda4830412d8186 0xda444f5061982e) (w 0x3fac43850639166 0x25f447f4feb858a 0x402634690090c1e 0x305c4be82c910cd)))) (q (q (q (w 0x280c4d790088593 0x2f34327880b1012 0xad2804d013056e 0x280c83050138346) (w 0x2f3432790631016 0x3f2e7e58912979b 0x245451190411141 0x1f241644a23916a)) (q (w 0x2f344158941105e 0x28dc4be42c99446 0x21ac488889d11fa 0xb2651182c9120a) (w 0x407413583551959 0x244e45a89131142 0x394511c0331fbd 0x17345494a378a3e))) (q (q (w 0x15452f89051222 0xab40c182a91fe6 0x348129009055e 0x67401c42a98a96) (w 0x3f8a5e6c2ad001a 0x28dc2a582c90552 0x23b2154c029004e 0x20444b588ef159a)) (q (w 0x23dc164c8f30c9a 0x227251bc2b50306 0x59c729886b1982 0x244c0d482c902ca) (w 0xcc00681f7146e 0x6a606280e51dbe 0xad415682e1101d 0x21ac0c5889c9227))))) (q (q (q (q (w 0x20bc4fb8fd90c9a 0xb240c189131056 0x6a428f854b11ee 0xaa4343831b1742) (w 0x9c01485930b42 0xf341e583cf069a 0x12a425784b708d2 0x6a64a683b51fca)) (q (w 0x230a154cb8d1dd1 0xb2647188ff1522 0x3251bd0010529 0x33060158cad9906) (w 0x32774cc251409 0x3ec615a82ad1f62 0x37c15a81630019 0x37c6604fd98266))) (q (q (w 0x79c2e040d781ae 0x33060f685bc81bf 0x16ea7f1c0490019 0x6a47f2c4a9069a) (w 0x3fce1af888a8353 0x12a4742834d102d 0x40260bd828ea003 0xab415a82e5204d)) (q (w 0xd64454501d832e 0x407680e8038a04f 0x3fe2750cea10c99 0x3f967f281a9076a) (w 0x222a820c2f70f85 0x20247fd5031a062 0xe460a800ca0c3 0x419613587fca0c7)))) (q (q (q (w 0x39548189067912a 0x3f442688079017a 0x202c4048a031476 0x227272ac5a70c9a) (w 0x171c7c9896504d6 0x22c4482895b1216 0xa2c5e68e3a9fa3 0x169c7e88e5500e6)) (q (w 0x15840a48ba120c6 0x12bc0d4894d076a 0x105c20986870752 0x39428f854b0796) (w 0x416c25b83cd004e 0x1ab47f284a9069a 0x3f9482d867f0352 0xa2e254834d0b76))) (q (q (w 0x25345e6c5630d3d 0xa2c0d48fd31c77 0x29420d4cfe520b6 0x5d2145ca5f01f6) (w 0x252c4764e559f3e 0x2a4445b4f9f91de 0xad27e8c8cb118e 0x2a4444b4fe5833a)) (q (w 0x2a7c4235031911a 0x23c2834c8c910fa 0x3272fc8631cbe 0x2122835c0391fca) (w 0xa3a836c8db15fe 0x4ec28f506f85be 0x41ce0f68164a0e3 0x3f667ec90710569)))))))) (q (q (q (q (q (q (q (w 0x147a838cb5f1151 0x22aa83ac13b0266 0x311445a507786b2 0x13e027800c988b) (w 0x41e64568c711101 0x41ee4578c711105 0x23b283ec5c90c51 0x1a3483fc8ef0c1e)) (q (w 0x315662a8b5ea103 0x2e3c2e489dd115d 0xe25c7c6730cde 0xcc443950838116) (w 0x2a3443950858646 0x2e1a843c6730646 0x291c5af4b878316 0x3bdc4ee508993ba))) (q (q (w 0x21745c3888e9def 0xa3c1778072a117 0x9c204908d852a 0x424612b8b48a11f) (w 0x23d443188050646 0x5f40b085c111e2 0x22a401484b7211e 0x218c3fc887ca11f)) (q (w 0x22a484788f111ea 0xf2c1a6859d0b46 0x21fa3fcc1a9079a 0x1fe2847c8650f62) (w 0x11a433f47f98952 0x424e0d486a10952 0x1fe42cb84a90795 0x42323fcc1a92126)))) (q (q (q (w 0x30ec4505093896e 0x22d4480890f10de 0x226c6298856a12b 0x405c8138ffc98a7) (w 0x59c0be81610b82 0xa401384092126 0xf343fc83b5069a 0xf2c2cb85a30b3a)) (q (w 0x168c2cb90030352 0x1fe40d483cb0b3a 0x400e0d182ac9ffb 0x41c2745c6051d15) (w 0xdc2b65017a0fe 0x3ff62548ffc8adb 0x216443985ff1f5d 0x41e663b907920f6))) (q (q (w 0xed446a899d1525 0x2c847cf499d8796 0x3f5c4ce8cf3105e 0xa4c2a580551f0e) (w 0x3b7c0c18e910a3e 0x22524cec9df17ea 0x23c445488631876 0x168c84a85bb1fc2)) (q (w 0x168c2cb899d0b2e 0xed41e583a9082e 0x196c32c87f9129a 0xd1418d867f0d4e) (w 0x1a1c1a38d2308ba 0x12a47fe905b0352 0x6a45d090548353 0x6a67fe905b0d0e))))) (q (q (q (q (w 0xe222ece250019 0x1a7c2b0851912fe 0xb6450247f99c2e 0x26767e3803892ff) (w 0x7ac34f8ff11e75 0xd7c44e4edf861a 0x3bcc4474a299452 0x3e7e465885d119a)) (q (w 0x217c46e8ef31121 0x3a8c36b4fc791b6 0x23e42f18bad1fc3 0x40dc4be8573182e) (w 0x280c4b589af13d6 0x202c40888090516 0x28a47cf8fc70c9a 0xc441448fcb055a))) (q (q (w 0x28a60be8e9102c2 0x305e0068e251ff1 0xd3425b8fcb876a 0x23ca7fcc1a91d66) (w 0x38ec3fc4ffd9ca6 0x3f7a3fcc94d0352 0x8fc3224e3b806e 0x1aa471d8039133a)) (q (w 0xa45148eb31446 0xf34222800d1c4a 0x288e75983b5096e 0x21b447f860f12fd) (w 0x2b4c4be497f9222 0x1fe42578a229453 0x25341a68ff90b42 0x1fe60d483cf0796)))) (q (q (q (w 0xed43fc8593182d 0x6a41a684b71d66 0x275440f47f98796 0xc440b0908c9447) (w 0x2434632890695a7 0x1fcc40f886d11fe 0x15cc4b18a031046 0x3894569831b162e)) (q (w 0x16742d18597001a 0xf341e580270ff2 0xd3425b8eb3076a 0xa3a3fcc1a9129a) (w 0x1fe2569c2950172 0xc623fcc4a908d2 0x40c44484c1783e2 0x23747b188e49c77))) (q (q (w 0x152c4d78a3b09a2 0x2f561988bd49ec7 0xc647fcc5190d3d 0x3d444ce4edf9dbe) (w 0x2f365e68edf178a 0x226a7a8c35f112d 0x2f340064f399e72 0xd3425b81a9129a)) (q (w 0xa41e5859b0302 0x2f363fc84a9079a 0x6a281bc26319d9 0x3f2e1a684b71f96) (w 0x415625483cb0b26 0x164c82a8bcd1fa5 0x28a25e6c4a90796 0x244444289050662)))))) (q (q (q (q (q (w 0x3f2e2548fcaa0ab 0x28a282dd05d10d9 0x29ac477887d04f6 0x3ff482d8fef0f8a) (w 0x1fe41e585a1076a 0x6a422e8fcb0952 0x3f2e254834d096e 0x12a41a6894d1dbd)) (q (w 0x6a47e5800d0d0e 0x3b7e7e58fd3096e 0x60c7298acd1fd9 0x5c441b4fed933a) (w 0x2f47cf8e53153e 0x58c7b18079056a 0x3fb424885190632 0x202c4dd88091fd2))) (q (q (w 0x12bc326881112d6 0x5247f3887d0952 0x12a447984b700ee 0xf41ee89449ec7) (w 0x297c26784d10412 0x3f1c72985730516 0x3f644d88f9f1ea2 0x147c18c854b02c6)) (q (w 0x280c51d8f6301c2 0x23cc326880b1012 0x6047f3800d029e 0x3b7c56d90010b42) (w 0x104c20b8bcd1f96 0xea40138029088a 0xf341e583cf069a 0x6a43fc894d076a)))) (q (q (q (w 0x26c625b84af0952 0x26725e6c5970795 0xc4c5e285190922 0x22840da8852933b) (w 0x240443788c511ca 0xd447fc8312836b 0x6a43fc894d1572 0x12a41e68029004e)) (q (w 0x3844ce4ab99362 0x253400683510626 0xd341e784b70352 0x168c0c080270752) (w 0xf3401487f90796 0x22821d4c4a91362 0xf3e4378889071a 0x16043e989bb20d1))) (q (q (w 0xf3c82b88ed1e6e 0x264157899d91da 0x3b7e03b81490186 0x41d41578ff51339) (w 0xea433f865b1dbe 0x12bc4a683b51572 0x9c1a68bcd096e 0x168c2ce84170826)) (q (w 0xf343fc89b10796 0x12dc1a6845d0952 0x5920d4c1a90952 0x17fc4f1434d83ca) (w 0x38418c43a995de 0x226222ec0390827 0x415c34647f986be 0x26762e688ee929b))))) (q (q (q (q (w 0x1a945c049b18ce2 0x3b7e52088989573 0x3d8e01c81a51e9d 0x237248dc2c51235) (w 0x3ce27e3c8f91522 0x3b7e3488edf15de 0x21727e3cfc7117d 0x28da7e5c87702e2)) (q (w 0x27044254a379bd6 0x22fc4338881119a 0x20843e485729fb3 0x6a625a81a89fcf) (w 0x202c4ea908711e9 0x3fb65a988ee9fd3 0x216c45e8b871119 0x41e48274ff99146))) (q (q (w 0x23347d788769ffb 0x2674337500190ba 0x41765468880a09f 0x41d642e818b111d) (w 0x225259fc2d1167d 0x357e43188ef1abe 0x222a83cc5131a3d 0x22b445a88ab1542)) (q (w 0x424e1ac8c44a0ff 0x6a284ac2130d01 0xd420d4c4a9207e 0x32fc483503f843a) (w 0x36ec65f88fea12f 0x3c563478f15212e 0x7d284bc6b90e65 0x42661898317048a)))) (q (q (q (w 0x20244fb89af1e29 0x152278acc2518da 0x183c5aa45498052 0x426e2ea894496ab) (w 0x1a6284ec31b1dfd 0x25ac4a5509f8ac2 0x428e82b868ea143 0x1a3479c86051ea1)) (q (w 0x16e418b4f518d22 0x7c400650a58a3e 0x21c462e8854a14f 0x1b5a854c88110fe) (w 0x47405450ab828a 0xc9c1328302823b 0x42be0b18d8ca15b 0xc0a08ec1270239))) (q (q (w 0x42c62e2875d0652 0x27544fb83271d72 0x42bc2de43279016 0x1fd45908ad4a167) (w 0x3285ace6508fe 0xc8c7cb40898112 0x42de3f088309f2f 0x229283fcb5f20fd)) (q (w 0xb6c41b50b996be 0x3c1441850bb85b2 0x21fa782cb5f04ae 0x12f414350bd9546) (w 0x41747f7833102e2 0x3fbe4408867119a 0x409455f85cd2139 0x183c3ee8f1506a6))))))) (q (q (q (q (q (q (w 0x27543a18fef217a 0x3094636880b1406 0x10b42db4fef8952 0x1cc43b683a11a36) (w 0x173e68185770b9e 0xd847668d4908fe 0x2b3456a905b05f6 0x21b44bf9021110e)) (q (w 0x3fbc47f890720be 0x204450187dd12d6 0x13fc78a8c6d1016 0x35240b885ce92ff) (w 0x3b3411a847f06b2 0x1846ea81908b9f 0xd7c56286d50e46 0x173c42e86e10062))) (q (q (w 0x8d4094847f1d9a 0x16dc2e88d1a8b9f 0x9d4000842d0b62 0x1cc43b687fd04eb) (w 0x317466c8359158a 0x173c42a88771a06 0x1d0c5018c2509fe 0x2b5423f880b0fba)) (q (w 0x36ec11a860f1dd2 0x25ac5668809135e 0x173e2548c6d1022 0x23b262ec32f050d) (w 0x367c63145cf8b9e 0x2814347847f0252 0x160440489af1016 0x193c408896b0afe)))) (q (q (q (w 0x280c2bb83bb05a6 0x5c4169864f1016 0x36ac197839698c7 0x1f8c3f286e10dba) (w 0x37723f2ce590bca 0x179400e8f4704d2 0x179616986e10fc6 0x185c2f283630fc9)) (q (w 0x20244d7874318c6 0x1cac64588150d96 0x352422b881112d6 0x202c50185770776) (w 0xb4e0b882d30c9e 0x220443384a9119a 0x25fc33585cf11f2 0x1cc413a45cf8c42))) (q (q (w 0x77463d42758eda 0x2d7c3fe82750042 0x6243078d030e62 0x11fc3ee81850316) (w 0x25ac4d78ad51b76 0x281440588111012 0x9dc27f864f13c2 0x275474a41858c1e)) (q (w 0xb640c242759406 0x3a8c6848dba830b 0x25f45478abf15aa 0x27544b589af1c9a) (w 0x202c40888091406 0x6440ac87fc8bcb 0xd8409480310e46 0x2b546dd8aa108fe))))) (q (q (q (q (w 0x2044404896b135e 0x183c32789e11016 0x173c0c288628fc7 0x173e23d8d64830b) (w 0x15ca0c2c18511d9 0x19ca3f2c3c30bc2 0x1adc4bfc52f1ab2 0x23ba631c559124a)) (q (w 0x39f46d84185830a 0x35661088eb49a13 0x399a6d8c3391cf5 0x10e4237425184a2) (w 0x11fc631855a9ccf 0x26ec34581290afe 0x20444b58ea313aa 0x280c3f28809135e))) (q (q (w 0x35c42b94e7b9016 0x35c64ea8a030bc2 0x275419a8e830ce5 0x3a0e40a86cb1016) (w 0xaa4a4c9490019 0x11642b94ee983d2 0x15646ad86d69e2b 0x5f42a382949e8f)) (q (w 0xc445dd831303d2 0x151e1a9905f1c42 0x3fbe0c486190b01 0x1b8c63184af11b1) (w 0x27544dd84ff1cf6 0x25ac7f78809135e 0x280c65e8d711022 0x193447a88c91016)))) (q (q (q (w 0x2362631c8ed10c6 0x1b2c4dd84af1e8e 0x25ac7f7880b102a 0x2f844a94f479022) (w 0xd644548eb3204b 0x1b8c7a3505d86a6 0x3d1e82e8809135e 0xf0c2b9845914a1)) (q (w 0xb4c43e8f4720bf 0x202c501866b0b5e 0x21f27a3c5e70c42 0xb4c72c905da0ba) (w 0x2054365866b0b5e 0x3d1c4058a030f16 0x193c46485e70c42 0x318c476886305b2))) (q (q (w 0x35c46844c63830a 0xb4c4434f4793aa 0x1a447a385478a8e 0x20244d785af1456) (w 0x20444b58fef1016 0xc4406d8ee8a13b 0x42f67108ee98626 0x1a4484e8cbd0a8d)) (q (w 0x280c40489af0b5e 0x8f42df45479016 0x10e424e8fdf0c8a 0x18842a380290bd2) (w 0x16ac46486a91d1e 0x151e4318c63030a 0x3f127efcd230d0d 0x11ba774cee917c2)))))) (q (q (q (q (q (w 0x41727e2c439093a 0x19ac2d7862105a6 0x11ba169c6910bce 0x179c21c849d0a76) (w 0x20244d782d2a0bb 0xd4c77442d39d1e 0x202445289af0d22 0x41741698e8f13da)) (q (w 0x27b6239857e85a7 0x218c2f381a905a5 0x318c0c285ab0a8e 0x22a20c2c4a911da) (w 0x151e4ea82d393ba 0x318e4398d4910b1 0x48c183815b0609 0x1b7435b8735124a))) (q (q (w 0x4176501875b197a 0x427665e89211b9d 0x23ca85fc1830559 0xf7c2bf4185830a) (w 0xd8468450c18c2e 0x7a40bd82229a13 0x2a32111c33b04ba 0x3c5c0154b3f967e)) (q (w 0x3c5c21c85c09e2f 0x12dc85385bca187 0x2a5446950a7896a 0xc6c85250c59186) (w 0x171433786710a42 0x202c50189d5218a 0x2f8c25480db0c9a 0x6142d090a70b8a)))) (q (q (q (w 0x12dc65650a58a96 0x71c1484cad896a 0x1b720e3c10f209a 0x178c0ba87190516) (w 0xf040a78a951326 0x22ec464800d1ae2 0x2fcc66050a79406 0xcdc73d8326a18f)) (q (w 0x23b446490a704ca 0x12dc40589d509fe 0x6142d081ab1152 0x23d432690a51f36) (w 0x2a5446443278952 0x19344058a031176 0x19c419188a89cf7 0x16842548e7aa14b))) (q (q (w 0xc9e19385c5030a 0x193447685e511dd 0x7f42ba45e5864e 0x6441b48d1b0ba2) (w 0x1db43908aa502ae 0xf5409486e50e62 0x36ec11a847f1a06 0x25ac4d78acd15aa)) (q (w 0x20444048a030fba 0x408432681fd9016 0x179447f89071186 0x6142d081ab09fe) (w 0x17ac1114327864e 0xc9e19388f28447 0x11fe0c285a11175 0x3a8c34885e31e8d))))) (q (q (q (q (w 0x280c4b589af152a 0x193440588111012 0xc9c23f88c90fae 0x2da2193c8f511da) (w 0x23ca23bc48108ee 0x12ac0064327864e 0xc9e254832688ff 0x17965088c930d19)) (q (w 0x17023ebc0f70455 0x254c2888817212a 0x28d446c4f478bce 0x22a4132887ca043) (w 0x3f7c0158343212b 0x205c2de84390426 0x3d1c33f86870ffa 0xc9c326880b0bce))) (q (q (w 0x17dc006432791e6 0x429e13f8a5e9e8f 0x1934477860f03f9 0x16840d584ff1176) (w 0xc9c2f28185064e 0x1ca0c2c8f311da 0x26fc59941fd800e 0x1796576851e864f)) (q (w 0xc4a4dfc26514d5 0x26dc59b4aed848a 0x8f432249b78aee 0x6160c288f6966f) (w 0x18f60f281790c79 0x432634186330d0d 0x1ff413982710d61 0x58486150cb8776)))) (q (q (q (w 0x1d8435850c382fa 0x1ac44be8dde8ec3 0x14bc36a87852196 0x9c41398a030fca) (w 0x1d8436a4ddf8ffa 0x191465b85bea197 0x41c0848290a19b 0x43463f888f0a19f)) (q (w 0x434e0c288ed11ea 0x3de286ac1f102c9 0x14ca7bcc4b5096e 0x435e01187bb8f76) (w 0x1b640aa871702e9 0x19c473e87fd0666 0x4c08e50d993aa 0x1adc3de86d10aba))) (q (q (w 0x434c47b411d8daa 0x1b463f18bbc8abb 0x28123decf271c1d 0x213448182db0fc6) (w 0x38b23f1d05711f6 0x26bc851907f06a6 0x41bc10a8ffb1012 0x254c691817b0d02)) (q (w 0x3c9e3de90570a76 0x592869c06d1265 0x404006851f0b72 0xa3c14a81c300d2) (w 0x12d40138fdf068e 0x20244d7907e8387 0x5ec326906f1c46 0xd1e29d89531a46)))))))))) (q (q (q (q (q (q (w 0x193440489af202d 0xbac1a38683067e 0xcfc80b43478f7a 0x20244d78f270d06) (w 0x1ef482b83470c9a 0x15740c285a70d5a 0x16e62578f78868f 0x41c21a3c34711e5)) (q (w 0x3c9e3278809135e 0x254c29e821d18f1 0x3de60c2855d0d5a 0x31e2793c2b71e4d) (w 0x6142ae86ad0a7a 0x220c61e88aea0ff 0x287286ed01921b7 0x22aa49cc1831272))) (q (q (w 0x436c86e893916be 0x193c168887e9273 0x20bc59089f7143a 0x540e681831272) (w 0x43748384939a1b6 0xadc3278809135e 0x41fc1a082191272 0x16942d389531ef2)) (q (w 0x24e61a3855d030a 0x222a7bcc9330d0d 0x2b92527cb5f149e 0x1ab4341507f82ce) (w 0x437649c855d030a 0x1ab433f895121b5 0x24e41a3855d030a 0x1b8c06950dba1ba)))) (q (q (q (w 0x1d6c4d78b5f0d22 0x202c40480610e86 0xb44132864f0506 0x21fc46590771156) (w 0x3c9e3028f26a1bf 0x1ab449c867f0ab9 0x3c9c5db4939830a 0x1fdc4b58629143a)) (q (w 0x193430280151022 0x6142d285a720fe 0x17144a884a921be 0x437418d90db1272) (w 0x24e61a3855d09fe 0x1a0a5dbc6810ab9 0x1ab45db89330a7a 0x19fa5dbc1850aba))) (q (q (w 0x2d7a793cf5f0a76 0x22c486dc265185e 0x3c9a86ec605110a 0x2edc35690dd12a2) (w 0x61449c88fd1216 0x73249cc3470aba 0x171c4774bb78326 0x26bc36888ee9e4f)) (q (w 0x21f453282d11012 0x169c1a389390356 0x24e647988ed030a 0xd4c61c8ee91151) (w 0x1a02774c87d2036 0x393a86ec53b1ebe 0x14ec77450df83d2 0x193440489af1016))))) (q (q (q (q (w 0x3f4c1a3855d030a 0x1b42774c1850aba 0x23327e9c84b05a2 0x8bc6be46d18da2) (w 0x36ec65387ef0776 0x171c558898d177a 0x287c50e8b1d1096 0x26ec3ee896b135e)) (q (w 0x202c40888091406 0x23c443e88c90c9a 0x2c74465422fa0ae 0x14e4117887f1092) (w 0x24e41a3855d0a42 0x2602117c1851dd2 0x2874006898183aa 0x25ac25a84b7131a))) (q (q (w 0x59c40588110fba 0x22042e38ae50c9a 0x37848514d7d9106 0x1b4454f83bb19e6) (w 0x3f4c16a8d9d19fe 0x25ac4d78a1f143a 0x204440489bb0e86 0x1a1453287e31016)) (q (w 0x415c6be84a90d5a 0xe8c1348c288d0b 0x1f7471587fd1aca 0x202c227847502d6) (w 0x381468e8adf140a 0x23e416a85c70c9e 0x1a1447d887f1092 0x13fc7749057045e)))) (q (q (q (w 0x15740c285a70356 0x3382117c939068e 0x1eec653468588e6 0x1b461e189430046) (w 0x287c0b9844f0d09 0x25ac2ba85730c4e 0x202c4088a030fee 0x1eee32686858c0a)) (q (w 0x21f43dd818511e1 0x8bc2e2893301d6 0x16941fd855d068e 0xd745ab455d830a) (w 0x6441f08269058a 0x1c743bc86b10dc2 0x11cc24b83a10f1e 0x287c50e816b0452))) (q (q (w 0x15d42b986290c4e 0x1fdc4b5893f003e 0x204440486851406 0x6ac3f1864d1016) (w 0x157482b8d7d0b8a 0x24e42d383fb045e 0x7e0c285a5068e 0x2b7c2b981730da1)) (q (w 0x193c40589bb1406 0x7e00f88ec830b 0x8be2ba89430ae5 0x14f41a3c9510d05) (w 0x7c47943e19266 0x1576614842c803f 0x23da2d2c05b1285 0x8a4314401f803e)))))) (q (q (q (q (w 0x25ac3fb86090b02 0x1a16033800c8453 0xa52368c5491821 0x43c08885bd1d6a) (w 0x1c762d085490da2 0x1a7a3bcc4fb0835 0x1f8e17b87bb9722 0x71a49cd09f0071)) (q (w 0x1c742d586d10222 0x1b4684f8f58838f 0x71c38ec6a30f79 0x437c4a441c7803e) (w 0xac64181e90676 0x71c0d485ab1f8a 0x252621c85ba838f 0x88c0e34b578056))) (q (q (w 0x12dc66341c796ae 0x9478b85bb03e2 0x22a20e3c1c7004e 0x3042111c8ed1bbe) (w 0x18ec3bc4c29995a 0x1a7c34d8bb9180a 0x88c47a4779803e 0x25ac405904511b2)) (q (w 0x204c4048a3b1022 0x422c4524bb98c9a 0x151c4054cc79196 0x33ce4a0864f0a8f) (w 0x2254111826b03fd 0x1d6c4098cf31152 0x202451d881112d6 0x193c40589d511b2)))) (q (q (q (w 0x202449f8cc71282 0x308c34f864f06a6 0x431c2b184af2092 0x1c7427f806d1c2e) (w 0x7c2de8eb5038e 0x1de20ffcc29004a 0x5c2d580251e52 0x158c3f18b948ef3)) (q (w 0x7fc3bc8007218e 0x947cd81a91d6a 0x16f45f981c71852 0x5dc75d41ff803e) (w 0x130a3bcc06d1c2e 0x39645dc47e39256 0xc6c82284bd0ae6 0x280c3f18055052a))) (q (w 0x202c40a86cb1376 0xadc1a988c90c9a 0x431c2b18b950d3e 0x12bc70b800702ee) (w 0x30a40ff85a10ef2 0x7c38e84ff038e 0x38f 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,224854557343762),(8,960664442732669702551944470537),(15,1144050660432199899),(17,224855228514332),(24,222656339492894),(33,1540282755445907475),(39,106663500800151),(58,116560313385109),(67,23576045938027306682605586),(68,873798943896707223),(70,65289927187889774153334920),(75,968373986047230103),(100,27505866598602031528951835),(105,28685404098480700806685072708070102317776863928348),(107,71335294313378246397517979),(111,1062978718233108643),(120,7017946483096804039786753329315858),(122,1441185969377509405),(142,3122275845893623452752409115719153539292037145),(149,130869688371029469389119510),(150,35893496849265984064577872120484364424),(173,10994736877532027912235),(174,4169428083102863253557),(182,1387137825644060713),(191,70124486750212318741995656),(194,307045703733719741328246874140),(198,88255385108873683681992741),(212,129758010237125),(217,1333094629511577608),(218,628943061087708304366296563838),(225,42041602309901984430662126175348097181),(227,41210956514425603644410726046349303929),(229,101716705083529),(239,37781809897339770271678492),(240,1531292598890307604),(246,1058459173606678686),(254,954852741670437013),(257,11216124833512066236456),(262,128452353101016640017219620),(273,4784077495562732754184540396050535026711502892),(276,1914091971288031279),(277,792373507637275007030577659936),(279,13134568215973757943826),(285,130870278536229392593797158),(296,11806479191216153272361),(314,1878102211830980715),(321,4464382312605236477972),(325,66526158290973),(335,1396163716932083743),(340,102266796671027),(356,103372455772009519513567326),(357,819747501359702073),(361,208919692550236),(378,74961259975859206752632996),(394,995399983804268701),(402,11363577187812761837597),(403,187473980727337),(404,15839617067),(406,1387139475112828948),(411,208915598319661),(419,9445872506752915439803),(421,138551150198964),(422,842268249215500451),(434,1765453939111059511),(435,62129588174898),(440,93696436745360302324047897),(441,122106156644342787438133278),(450,139650796044470),(451,131957302050973),(454,463908148705927209),(467,1914070528260866115),(468,4685981960860928294960),(484,8117540287063394943124),(487,76773504971112083230613572),(489,1540278906216013846),(491,1540300897388191817),(496,9445872506752915431611),(504,127008023011494),(508,70126184012817579273388168),(516,138552223965370),(520,11364329358777843515516),(521,986392784549527711),(541,7637866384454172639403),(545,70730351792736862132076698),(549,1558297154224234522),(552,186922681638989),(558,8080601750274177351850),(564,121510263562434),(571,1477241706377764937),(575,14295515282),(588,831994842449396930543895257113),(604,119861130461347),(621,574474001922724448592958316702),(625,8523400182980968636591),(664,3431499767861028945948),(673,138553297944788),(675,207270425108572),(676,138553297895597),(685,3505286745255513014302),(686,27203708975719462916603922),(692,139652943790294),(694,139652943757487),(709,127558852329543),(722,3136257270044453732373),(732,986389485746200728),(743,12175278980096028401733),(751,1657393389933281325),(754,67103500542403732950991004),(762,138554573168874),(763,129205368479907),(776,1612347497383321638),(781,33854018603831621241389086),(783,38085258972482823352860702),(798,636374026570346760601007923363),(804,3538994),(810,25233924151),(826,1607853793696514108),(830,76473450488743443375235225),(834,873797844385079445),(842,14093884488297558556734),(856,213859441066002),(857,563016481123008565),(858,216058464321554),(859,216059135492124),(860,218257487577106),(861,220456510832658),(862,161082882932754),(863,220457182003228),(864,224855362748446),(865,188574633656412),(866,572015983461122086),(867,50583239688228),(868,544987237797265430),(869,3547457),(870,4686036004055584309303),(872,9445881504053612470446),(873,8052849504285466541877236003528728),(874,213310356422684),(875,2878034374362090684444),(876,217708402933788),(877,220457316237342),(878,222656205258780),(879,125731753507048062728749078),(880,213860246470686),(881,210015244378174),(882,217708537167902),(883,129660762420795607546544150),(884,1932084926770348099),(885,1391674414445535273),(887,3252501),(889,3187055),(892,3449113),(893,3514649),(894,3547417),(895,3186971),(896,3219739),(899,3473458),(900,3448882),(901,3506226),(904,2877899259225504448536),(905,3514711),(907,3252517),(909,3350821),(910,9408979020804519583925),(911,19949268479188917723349010),(912,3252519),(916,3449129),(917,3481897),(918,122608164495519),(919,3186987),(920,3219755),(923,3514715),(924,14056698240332883968026),(927,3383643),(929,3416373),(930,3449141),(931,99135717629538678218235929),(933,3547445),(934,70126220478393933774643225),(936,3449143),(939,3547447),(940,3383611),(941,3416379),(943,3416411),(944,1860200505545285666),(945,16107577515),(946,1400653572999675952),(949,59379332751380),(950,3219787),(951,3318091),(952,3318097),(954,3252549),(957,3252551),(960,3449161),(961,3481929),(962,3187019),(963,107605171330660042675683368),(965,195720317870121),(970,3800299527601094262825),(973,66526628192329),(974,3449173),(976,50583239688242),(977,1342104578082299938),(979,3449175),(981,15772237997),(983,11806425146921314607145),(984,169328750534697),(986,1121523314298650777),(989,140202632396983),(990,1153060608600137909),(991,1121523315104096440),(992,4649007398022665322526),(993,828761848514101396),(995,27985281060),(996,3449189),(997,1148557009912471767),(1000,3023207),(1002,197370860912702),(1003,6491123774565774360724352868352029),(1005,3383659),(1006,3416427),(1008,3481963),(1009,186930399191060),(1010,195721459048525),(1011,37480832969676653955743772),(1012,51682885550130),(1013,959367887847751827),(1015,195720317820963),(1016,69827377897575),(1019,3481969),(1020,1053942376886517823),(1021,1153058409979224233),(1022,3416114),(1023,1135039063264952522),(1024,129758144110765),(1025,100066833662009),(1026,128658296414319),(1027,65289853509026811628535944),(1030,207266331328604),(1031,122609909039255),(1035,1157557611157856458),(1036,572008833682432050),(1038,229256563884092),(1039,1711499815500619836),(1044,3137905),(1045,1720477324451766366),(1161,8228211731660604350630),(1163,100067638714425),(1164,846776796510625849),(1165,100066833408057),(1166,1761442),(1167,8120631346),(1168,3121509),(1169,187475122028636),(1170,215509513912350),(1171,2877989338365145890834),(1172,31132717844420014532444178),(1173,13422469189),(1174,208915598770229),(1175,208915598811189),(1176,1720444884026351671),(1177,139104127639708),(1178,185272944148510),(1179,2761035),(1180,1153061707037655198),(1181,66526762426390),(1182,23892107372),(1183,3383607),(1184,76171477256712379035877500),(1185,3136257270044453732370),(1186,2804202360970796040210),(1187,210472778704296257388619669522),(1188,129758144454861),(1189,1612350796187099174),(1190,14094393464882962882654),(1191,129205301231772),(1192,1139541013624758459),(1193,139103053766828),(1194,28413151353713248679927833),(1195,229254349103124),(1196,1764723158218520291320311362822164),(1197,140202699612334),(1198,14228717637),(1199,93695551328666912121307177),(1200,93694961032856553415655449),(1201,3481957),(1202,7248314418),(1203,140202162479263),(1204,186926976696405),(1205,3481959),(1206,2941239),(1207,98966247743509),(1208,31133049939862585220587543),(1209,4464494904794943995929),(1210,3088741),(1211,140204713058526),(1212,140201558532283),(1213,140754468577483),(1214,195721459228740),(1215,1711554783766814749),(1216,90170892574759),(1217,140204444623070),(1218,3121515),(1219,563010433742094389),(1220,103366240927781),(1221,1121523314097201315),(1222,1630365194897940522),(1223,129206173786275),(1224,12080996517),(1225,195718774595620),(1226,3383655),(1227,13355951675504417628234),(1228,1121523315238314150),(1229,1121496924677259414),(1230,15704498285),(1231,1540287703718486095),(1232,1540287703517159503),(1233,1040449724912836774),(1234,572015983461122098),(1235,3137879),(1236,1612476689999913039),(1237,3088753),(1238,66527836299334),(1239,3383679),(1240,208922913775676),(1241,69827109437495),(1242,4686017992406457630776),(1243,306277763701448740),(1244,1121523865061073065),(1245,3416405),(1246,27808430067875769167003673),(1247,27716444213),(1248,382846104058011673),(1249,3514709),(1250,1040432131384615062),(1251,11584834533905645584426),(1252,25703686200),(1253,544986138151518264),(1254,495452589698654258),(1255,2548021),(1256,1153058409375523017),(1257,1153058408234655928),(1258,3416445),(1259,3121529),(1260,563016480049299512),(1261,2531378),(1262,208915598639163),(1263,1121500773102297238),(1264,544996034964029478),(1265,1724940787072729136),(1266,1139515171880214682),(1267,572008833682415657),(1268,1720444884227965007),(1269,227057674674255),(1270,1612349146651041871),(1271,195721459277860),(1272,1121515067961417897),(1273,25703686199),(1274,544969643799281696),(1275,3449209),(1276,1153058409979502793),(1277,572017632728367166),(1278,4464440851152175808532),(1279,2548009),(1280,139104396091548),(1281,3416421),(1282,572023680512278584),(1283,210015244394575),(1284,2629941),(1285,1153058408301519029),(1286,1153058409979633880),(1287,113262516822174),(1288,3137657),(1289,69827109437502),(1290,127558852731081),(1291,140754602877135),(1292,1148521271623344282),(1293,127558852468905),(1294,1612358493171146790),(1295,1612358493171146822),(1296,3121493),(1297,1878133001713328188),(1298,382846105064603668),(1299,1144036913717919911),(1300,68726657941564),(1301,1720444883556876367),(1302,1121523865061089461),(1303,208915598811228),(1304,1139543212782231733),(1305,208915598811195),(1306,1612349146651091017),(1307,6863004037123065208978),(1308,10920981438528873594905),(1309,3383639),(1310,3468402264857574424596),(1311,210562785665094),(1312,210015244501047),(1313,2924855),(1314,230905831366709),(1315,3137917),(1316,77380440014875341092094105),(1317,1153058408301502617),(1318,15571148839),(1319,1720477324451766382),(1320,66526628192324),(1321,11437733460926311882802),(1322,1040432681274597526),(1323,3448953),(1324,69827109306430),(1325,3407993),(1326,3121273),(1327,66526158290964),(1328,828762948092846230),(1329,66526158331940),(1330,25233924149),(1331,132506654941350),(1332,1044962120633270430),(1333,3383346),(1334,3121202),(1335,563009333223718962),(1336,9445818460806728736944),(1337,136903761928278),(1338,136903760986184),(1339,127558852731087),(1340,127558852403363),(1341,70126220762173494508462216),(1342,1153060609002741948),(1343,59377587757097),(1344,32342123319906909152313362),(1345,104576031423286146071224363),(1346,59379802611785),(1347,196271215050844),(1348,68727060791364),(1349,11363577188362316300313),(1350,208915598639157),(1351,208915598762076),(1352,1540287703718486089),(1353,59379332710420),(1354,195720318197833),(1355,1531274456545533977),(1356,206716306628633),(1357,23892697253),(1358,1387175209643450404),(1359,1531270607113986073),(1360,1720444883825385527),(1361,208915598762037),(1362,896368328881499156793367478314),(1363,11437260579666835972118),(1364,1540278906014588953),(1365,188029843726358),(1366,1441185969377484837),(1367,693268487515769358554996326420),(1368,195720653922372),(1369,230905965559870),(1370,38387453335714659312222246),(1371,4685968421471253839910),(1372,1148554810351902895),(1373,101167217803325),(1374,1396148323836420134),(1375,208915598762044),(1376,1139547611097522360),(1377,195720318197837),(1378,195720251088973),(1379,1612345296145539113),(1380,93694961019345754533543961),(1381,195721458982985),(1382,1612358492768493606),(1383,1121499673590669476),(1384,27984830499),(1385,977384485380456601),(1386,1612358492768493638),(1387,7248166948),(1388,25233924121),(1389,1148557009375559900),(1390,1148557009375559868),(1391,66527701696548),(1392,1044962120432017571),(1393,127006882062499),(1394,8121057316),(1395,1153058409375244457),(1396,1121496923871953046),(1397,17181958239),(1398,846779546028302490),(1399,1720444884228071518),(1400,28412966877251568434323481),(1401,140754467790941),(1402,11364045560524539576356),(1403,186923151433801),(1404,1657386792662171689),(1405,227055460081686),(1406,314464578630037007611051024409),(1407,1540282755446136857),(1408,207265190289481),(1409,1697919189106991177),(1410,544986138151419924),(1411,66526292525078),(1412,10920981429183024775176),(1413,195717633581097),(1414,11363464596172608708628),(1415,208919893876828),(1416,3468402264857574424644),(1417,3800452668132514504777),(1418,423386197688508441),(1419,138554573144173),(1420,1414164371814653978),(1421,1612349146650828835),(1422,544986138151395353),(1423,25692367161692399082029097),(1424,3449191),(1425,3137895),(1426,4685896363877215911974),(1427,495452587550982185),(1428,1612349146650828841),(1429,1121523864994128056),(1430,1720444884228038750),(1431,69827109437534),(1432,1153058408234393753),(1433,195720317935657),(1434,140754467790909),(1435,9445818463005818871979),(1436,1612350796187099206),(1437,11363464596172608782377),(1438,9187446923243293974664),(1439,68727597662261),(1440,563016481123303480),(1441,4686036005155968368732),(1442,210564866080828),(1443,65289853400927223680278664),(1444,563012083210747952),(1445,14056689230934203318308),(1446,563016481458847800),(1447,1711436584052023349),(1448,563010433741979690),(1449,1711436585461702748),(1450,4685954936513512529990),(1451,1062978719373951132),(1452,140754468831293),(1453,4685981958111276752969),(1454,1603343596931948585),(1455,210015244632123),(1456,101167351193639),(1457,127558852354211),(1458,4685981958111276613694),(1459,188573156950054),(1460,1477227412391010374),(1461,1603350194404630601),(1462,1657393389933281360),(1463,75264192533138454508535960),(1464,210569832153175),(1465,188574767890526),(1466,4612194984015327567940),(1467,563012082002993225),(1468,1657386792527724585),(1469,140204713124062),(1470,195720653414436),(1471,495455339551440964),(1472,140754602647727),(1473,9445881501855595847854),(1474,9445881501855595815086),(1475,1396172513293557801),(1476,59379332751410),(1477,130306155331784),(1478,102266795630643),(1479,14020606488585171869788),(1480,140201558532279),(1481,50583239729188),(1482,7822248249101095469202),(1483,414377899861647401),(1484,140202699579566),(1485,2547762),(1486,1148554810352271576),(1487,1144036913717919918),(1488,112712626946228),(1489,1540282755446349903),(1490,139103053717676),(1491,596758434119163686108693807280),(1492,84632186827289051451801620),(1493,1720444882482872351),(1494,1720444882482815007),(1495,1040435979809480854),(1496,1040435979876753577),(1497,4612194985665668546608),(1498,1080980467190964308),(1499,55617340003330373889319048),(1501,1058450378654703779),(1502,1720444883825385566),(1503,210564866211900),(1504,1724930340168327193),(1505,9187383865151929393302),(1506,855787295844130979),(1507,60755311598650549368701076),(1508,1153058407294771353),(1509,116560313409685),(1510,9187528014428355731650),(1511,1053958868621434964),(1512,1058450378654703791),(1513,3121495),(1514,1711436585461702709),(1515,1540300897656692806),(1516,11437481256048577101871),(1517,1711436584051974173),(1518,1067481766225600674),(1519,129758144356557),(1520,1139539911093215405),(1521,132507057873052),(1522,140202632241327),(1523,995399983871516829),(1524,563016481123041336),(1525,15532428756830967447588),(1526,75263602169766953224446100),(1527,11437373172956055117849),(1528,9408897943914786971846),(1529,129758144454863),(1530,1121500773102297254),(1531,9445818460807802511536),(1532,4685981961960506769449),(1533,127008023109798),(1534,1135019818724262044),(1535,1135028616360861876),(1536,210015244501051),(1537,107605171330658392938446882),(1538,1035950524204638402),(1539,8633891473697612832933),(1540,12618617908535617052694),(1541,1042415639298615449267208642582),(1542,132506654941382),(1543,1058468521871622306),(1544,1085496717510803612),(1545,1085496715363246236),(1546,127006881996963),(1547,1058450378587398298),(1548,11806479191216354689072),(1549,11806479189566885912624),(1550,8560293671679284551816),(1551,11437260581316170539046),(1552,139652608213087),(1554,98967321780281),(1555,8458710629300250970653815149707285),(1557,186923084324941),(1558,3959857193),(1559,3137586),(1560,228706942173243),(1561,195720250761257),(1562,1153058409375260825),(1563,155585324793874),(1564,27984879669),(1565,4169428064409286533161),(1566,8120655925),(1567,1153058407294886041),(1568,136905372803174),(1569,1153058409308414153),(1570,1144016572148334655),(1571,563016481458552885),(1572,1153058408234410137),(1573,1153058408100192409),(1574,1153058409979633848),(1575,66524413337641),(1576,38386272807148185243189276),(1577,792354167407191735342417231925),(1578,176480139984955),(1579,995415378645057725),(1580,32039412254177979615510556),(1581,1657386792661942313),(1582,11363446580123690835988),(1583,968378385838825625),(1584,11806425148020893351977),(1585,6862999535719977680954),(1586,13577312604388932247593),(1587,1153060609002479789),(1588,1153058409375523029),(1589,1720444882952609823),(1590,206720266993785),(1591,131956831412335),(1592,11274772533),(1593,3088434),(1594,66524413362229),(1595,12080971835),(1596,1153060608599883932),(1597,1630363545428926506),(1598,140204713058494),(1599,89463204128345290686382105),(1600,11363577186163293044765),(1601,129758144077987),(1602,1153058409308299417),(1603,1603340846676647972),(1604,4464526443736432287763),(1605,108209781791902498289950756),(1606,1040449724778659998),(1607,102266125508775),(1608,131957099847791),(1609,128651384184935),(1610,131957100691567),(1611,1794132),(1612,132506655056073),(1613,1067457028019355804),(1614,10330559518033947336712),(1615,9372026982009962094644),(1616,572013783364001862),(1617,188023938146383),(1618,508965588677738546),(1619,1531274456545533971),(1620,1540282755445858323),(1621,68727060529188),(1622,129758144454829),(1623,191869879681052),(1624,38388006868658304236109877),(1625,1769983380348567580),(1626,37782953604471293047193628),(1627,114912791191752),(1628,28253265955),(1629,208915598368813),(1630,195721458720809),(1631,15495837047792337354805),(1632,1062978718501462174),(1633,855785096552505507),(1634,15839617099),(1636,17047396447),(1637,11806488226453155913769),(1638,136904701567177),(1639,1612380484343308391),(1640,7969822189045649948808),(1641,3121463),(1642,15532428756830967447572),(1643,881445951957044213214049804316),(1644,1612349146650714147),(1645,1121528813870317752),(1646,4169243416274607185961),(1647,7017946483097062294205434597572642),(1648,2988723862498156314652),(1649,1720444884228071486),(1650,1603343596932210761),(1651,1720444884227596335),(1652,1720444884227678255),(1653,1697919189308506192),(1654,508965585322131497),(1655,572019282264440900),(1656,1747441190875791432),(1658,1896072074280755273),(1659,117661368910023),(1660,1715923141249425482),(1661,1720444884026613839),(1662,1720444883556851791),(1663,11363464596172608577555),(1664,117579473290159948114051094),(1665,1765463285496799278),(1666,100065961246871),(1667,1148521271623344298),(1668,940872817863730640681400000556),(1669,616558823995375301376735379605),(1670,28253716516),(1671,14020088505351744897096),(1672,11806479187917081387033),(1673,1607847196761096233),(1674,572019282264227881),(1675,231454445838377),(1676,8744810636617775857818),(1677,1342104577746755623),(1678,4464621033075992297528),(1679,104466155413658),(1680,574473699433001613256558190728),(1681,139101912670389),(1682,31133049908326391303356434),(1683,463918595072901142),(1684,959370087072440473),(1685,1121513417821560985),(1686,195720317935661),(1687,208915598639149),(1688,14966595740),(1689,3136257265096450080786),(1690,12544200348022088310821),(1691,1121515067961442473),(1692,75264229494198190269325506),(1693,139104396075210),(1694,7969822187946138304648),(1695,1720444882751512631),(1696,4169450583507002105897),(1697,10920981429183024775204),(1698,1153058408301404313),(1699,1153058408234295449),(1700,66527701671977),(1701,11437553313642615029798),(1702,129758144192687),(1703,115463853326510728799469615),(1704,1387139475112869933),(1705,68727597793340),(1706,208915598770235),(1707,33618507613225018087701479953782101196122192330780),(1708,11476992165),(1709,12545227168736659046429),(1710,17113538623),(1711,8633895973994812465202),(1712,544996034964021289),(1713,68727597662268),(1714,12175256455500821782597),(1715,12175351037690066329669),(1716,463922444504735794),(1717,103366642884635),(1718,104579020214661951943041087),(1719,856739739850376759401481732117),(1720,27985420365),(1721,1751970081485447198),(1722,75264229494189392565485730),(1723,1630372891680661546),(1724,230905831194677),(1725,37782326334113491792052244),(1727,115457101651563058035015710),(1728,1787975785941057554),(1729,1121523315305283753),(1730,12765709898993914953754),(1731,792319406362154828956076138533),(1732,14130777986337360748585),(1733,1148547110146531482),(1734,8707921675158453280930),(1735,1612349146651156559),(1736,1139547611097522392),(1737,1711436583985127484),(1738,1139513522209980564),(1739,101561870416186148748034056),(1740,27984846867),(1741,1441184869865873447),(1743,27984830483),(1744,176480005750843),(1745,4612172441276031369264),(1746,8486331036854419472534),(1747,140202632241335),(1748,131954214576300),(1749,210015244001311),(1750,140202431078590),(1751,1720444882751512638),(1752,1711436583582212125),(1753,37782953672049479398031388),(1754,140754602647735),(1755,1540300897656692758),(1756,195717969240100),(1757,1720444883825385534),(1758,132506654793897),(1759,1720444883556819023),(1760,1720444882751307807),(1761,1711436583984922653),(1762,1333096279047479334),(1763,1540281106178498585),(1764,104465886920727),(1765,230905831325749),(1766,117658147291287),(1767,25502392365),(1768,968378385838825631),(1769,84628017358724685541613588),(1770,1387139475112747028),(1771,107598382784731776127565842),(1772,2804202359321729925138),(1773,103373488145576027773673492),(1774,3992318001811002084079546990054010034137038866),(1777,1720444884026581023),(1778,9187325324954648723604),(1779,8154442768665032343698),(1780,102266259726501),(1781,851282594758877330),(1782,131954080358574),(1783,981897982089142466),(1784,991282),(1785,1720444884026613847),(1786,130305551278274),(1787,4169315483214023999516),(1788,954864288220348568),(1789,8855491124149307170868),(1790,7896035226495579521170),(1791,1396149973036736550),(1792,423386198426705973),(1793,8043739782374401204373),(1794,544997684500004920),(1795,1085494517279678610),(1796,14463967798669093511201),(1797,127558852403369),(1798,28253388836),(1799,1153060608600146101),(1800,1153060609002799291),(1801,130306960498860),(1802,14698168466),(1803,1794210),(1804,136901614280841),(1805,227055460081734),(1806,1121523315305259177),(1807,1067465274222354596),(1808,112162871140533),(1809,918837140670292132),(1810,1062978718233223331),(1811,954870333856481429),(1812,1950092727538876464),(1813,1630365194897940554),(1814,1139515171880214698),(1815,1153058409375260841),(1816,1153058409979240617),(1817,837769594638147638),(1818,23576045938032805247467550),(1819,129758144291011),(1820,1085495067505197165),(1821,103371644043204984465768502),(1822,1860056472676450383),(1823,15571148871),(1824,572007186294095922),(1825,3210012722792375926809),(1826,1860043277261791305),(1827,1711436585126027341),(1828,93091900062088041737895956),(1829,14646948997100780822546),(1830,195721459228708),(1831,986391685037899923),(1832,1725017211856044100),(1833,8120729636),(1834,22971509232241996432949276),(1835,792358097817810361451045961784),(1836,1441211808303480877),(1837,7822248249101095469207),(1838,66528037658660),(1839,11806997163447685677088),(1840,8670879544034477834402),(1841,11437553330685045260313),(1842,1657386792527847503),(1843,71335294317890093301997764),(1844,7932946727941862293656),(1845,210015244574767),(1846,1540300897387798553),(1847,93090424327065744601022489),(1848,1720444884227645487),(1849,911225422852338103480599773232),(1850,68726724927529),(1851,628930063954438724548272832666),(1852,1121523865061089433),(1853,116561655308396),(1854,208915598581789),(1855,14094852773211955453983),(1856,109411845445267746416468059),(1857,1697925783156621341),(1858,1153060609002922204),(1859,4685981960860928032809),(1860,572017632728301606),(1861,572019281995685929),(1862,1747458785142210588),(1863,25233924137),(1864,94569275646117),(1865,101167216959525),(1866,14021128878653820608619),(1867,6641602579141110317219),(1868,210015244501023),(1869,572017632124321842),(1870,9187564043225441697945),(1871,4685981958111276548134),(1872,8121057348),(1873,1720571878760570927),(1874,11437233557519181594646),(1875,7822248249101296885912),(1876,855785096552456355),(1877,229254349103172),(1878,959370086870974617),(1879,103912238424172),(1880,129758144192675),(1881,1139540462862295221),(1882,94569476980901),(1883,1396185707164639270),(1884,1711436585125765173),(1886,959366237774971033),(1887,11806479219253901189161),(1888,93090424327065194845323289),(1889,569516497928940579173858312344),(1890,968374537346662553),(1891,1148520721666203814),(1892,10920801280799883427865),(1893,11437553315291949621286),(1894,195720250826797),(1895,72845197051658138817970329),(1896,140754602614959),(1897,31133308234809814844629042),(1898,5050889501158213557734320394002586),(1899,855785096552505513),(1900,16107839691),(1901,119860995530845),(1902,196828017311814),(1903,115461787800179096280883294),(1904,1080966173539803194),(1905,860289795624386711),(1906,100066832883765),(1907,68726725247026),(1909,4058770141606545268804),(1910,4058770141606545367113),(1911,71032472540147332377280711),(1912,14094150240809358442548),(1913,572015983460802601),(1914,229256563884091),(1915,572025878461775931),(1916,572025879401316411),(1917,127558852468911),(1918,572025879535648827),(1919,109414797284651491606233195),(1920,10404224894390134603803),(1921,97318457401512),(1922,38388006967750141898350633),(1923,14027415752),(1924,231453372358724),(1925,25300525111),(1926,1477242805352472646),(1927,11806479219254102523949),(1928,229256563925051),(1929,8120655927),(1930,195719311499332),(1931,8080592741425252499626),(1932,837768495126519860),(1933,963877533245440151),(1934,7896107292886314451095),(1935,70730388551099426396192927),(1936,136904701190310),(1937,119860459299015),(1938,9445872505651323117724),(1939,15704399981),(1940,860289794953273506),(1941,6287846589754574833312758975881266),(1942,4685968447312394436646),(1943,76473229060259465408258235),(1944,139103992889500),(1945,1135028614817333420),(1946,1135028614817333413),(1947,126456052383783),(1948,1144046258962169919),(1949,1148540515224502446),(1950,1067456477927940244),(1951,9445872488607349317780),(1952,7859141737248313286809),(1953,1139543212648120490),(1954,1044962121036144806),(1955,1058452577812177042),(1956,626463553862685261213461602450),(1957,945824577541351404649922805790),(1958,963862687354896441),(1959,127008559980710),(1960,115461787800176897257627742),(1961,1744982),(1962,1148557009375371451),(1963,76775312801574203954585758),(1964,1148531167496462510),(1965,8855495605209416417443),(1966,264946674347497482404600463388),(1967,139101912670395),(1968,959370086870974621),(1969,69823694150352510267965598),(1970,65893504672012992762839186),(1971,1139510223138218132),(1972,1153060609002799285),(1973,1121499673456353443),(1974,1053959968133062742),(1975,140202632208559),(1976,579412160225387115235736060067),(1977,1153060608667197621),(1978,1148554810352115913),(1979,1153060609002741941),(1980,1139539913106489500),(1981,100065759666233),(1982,8744675525879773077668),(1983,1121513418693992617),(1984,136901614297225),(1985,18740564065546316900859940),(1986,14698430626),(1987,129206173778087),(1988,1040432681274646678),(1989,1148544910922014895),(1990,963885232645791938),(1991,92370051023005),(1992,524942193923181557990164701330),(1993,855784546662473897),(1994,72544109294885952004866184),(1995,4612194985665668538409),(1996,1040435979809628329),(1997,129758144454851),(1998,1040449724174753942),(1999,70730646904592900950057044),(2000,9445818460806795608232),(2001,113262516986039),(2002,8523364145387923792055),(2003,1040445326866325670),(2004,7010591510958125162646),(2005,855784546259771542),(2006,1607847196761088041),(2007,508967238213476393),(2008,614076899398386931573699428514),(2009,1148557009375371445),(2010,70125519893996081396629640),(2011,11806461204855593074729),(2012,68727597834293),(2013,1612347497383321641),(2014,1144019320927740062),(2015,102815747006615),(2016,8892389109849510027434),(2017,129207449002186),(2019,103371791689222865969561694),(2020,231455587131428),(2021,954862088324022309),(2022,196271215050811),(2023,8855473093253559672903),(2024,103371644043211582743494740),(2026,64080005230591513344573586),(2027,76775645036653097337471014),(2028,70729982767761952366329962),(2029,9150666023437828227180),(2030,1121499673456353444),(2031,1139540462862434485),(2032,7748766872050261587590893558546460),(2033,106663500767381),(2034,855784546259722390),(2035,25569361988),(2036,1697995610467500124),(2037,1116992775226597433),(2038,1711496509650772060),(2039,1612358492499599401),(2040,9408830389920309264538),(2041,837769594772381754),(2042,534854176828936405283429826696),(2043,4381530368947414688892457042763912),(2044,93700237423229859704143944),(2045,206720401080441),(2046,9372026982010365313192),(2047,1135009372759720060),(2048,70729982677683359057821780),(2049,1040435979876753583),(2050,139651869827258),(2051,990912328102305951),(2052,846777897163530409),(2053,12214296627),(2054,129758144225455),(2055,13208377722364716572713),(2056,986394983572717723),(2057,1040435979809579158),(2058,846776247090618516),(2059,1720503715952541823),(2060,126452360945775),(2061,1720507014486941758),(2062,64685132263725575039074459),(2063,4612194984563069853737),(2064,1612406321725628489),(2065,14130777976444977340457),(2066,9335110968720198451387),(2067,12483289151),(2068,968380584794800279),(2069,959373385405841557),(2070,932350138709885086),(2071,572015983460859954),(2072,103371643980144688172294198),(2073,13208949749344904855720),(2074,72543740463603764132643014),(2075,508965585456373801),(2076,1616862092395864126),(2077,918837140468826260),(2078,9298276022413756694596),(2079,1135011022027137180),(2080,74960116246193741512245396),(2081,9150666053127594803268),(2082,138546586026044),(2083,12483723432),(2084,824258248618221716),(2085,824258248953856148),(2086,121508182917277),(2087,208922913775708),(2088,129758144192685),(2089,208924121595996),(2090,9298276034512142925892),(2091,1080992568865448047),(2092,1711496513744511068),(2093,1135006073419169829),(2094,4649875532691293360446029178575132190579171356),(2095,195721190613069),(2096,226511610380409),(2097,8523323612441722732690),(2098,27984879671),(2099,27985887291),(2100,1531340433619353668),(2101,62266837902638546922160274),(2102,103371644043178590817992759),(2103,846777347407683748),(2104,210019204194414),(2105,8670897547437199876254),(2106,7822239234750920949799),(2107,1035930177400258623),(2108,995415926924337325),(2109,1080966177231274096),(2110,13577366650333441122352),(2111,11073953900),(2112,1720503715952058462),(2113,927842140230459543),(2114,102266662002749),(2115,1711470125062791260),(2116,572025879535517755),(2118,75263454537274165730443410),(2119,11364230276286700634171),(2120,563012083210747945),(2121,1144016572147818555),(2122,12483723315),(2123,164381417816082),(2124,8633923006041897058458),(2125,309517956997875109001481650194),(2126,8388976681),(2127,140754602909903),(2128,1914091971220922406),(2130,208919692550252),(2131,4464494909192990515237),(2132,886435798775101760640390258740),(2133,23576857594774247088308249),(2134,11585118262331840045098),(2135,8707921675158654615719),(2136,126945881520177155104268338),(2137,1062978720112115879),(2138,38387564223372725196677199),(2139,3137899),(2140,14094267337698205089876),(2141,92369178271801),(2142,8670956115124821647541),(2143,104465954168871),(2144,1612358492499927119),(2145,584378731015118026148848926885),(2146,13135216804148953448556),(2147,1062978719373877406),(2148,1139543212514050236),(2149,124824395077579680092799004),(2150,633898146602668144122588954794),(2151,101167217778845),(2152,131949919182951),(2153,9335119983613484146837),(2154,1058448727910678691),(2155,4575211414528438140956),(2156,1032479775680749674102100656165),(2157,69826370822197),(2158,9445872506202220093627)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2441063,get4 s2441063 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2441063 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36c85e8d8b0da1 0x1b462f48be303ff 0x1a6a3bcc55f0d31 0x3e1421f85c31e52) (w 0x308e85289409773 0x202c4ea869b1722 0x3ad42e1843d0c9a 0xa5c1708c229853)) (q (w 0x1a6c84f8b909847 0x1b46148c22998f 0x308e326880b13aa 0x13ec20d8c050d31) (w 0x19c418d8c23002e 0x2c1e68cc71282 0x17142d586d11772 0x17a42f58be30c6a))) (q (q (w 0x1de4326880b13aa 0x7c38e81c70c66 0x7260e482968da3 0x143c2e181ed1e51) (w 0x1a6c34c909f0ac6 0x385214bc5eb0c66 0x72405f4bb980d2 0x146c2e141c985d6)) (q (w 0x1e40e4814b0226 0x3ca42a5856309a2 0x1de446c869b0d32 0x283c83941c99772) (w 0x2fc434d86990ac6 0x724005817707ee 0xa5c86286710636 0x1b442d084f703fe)))) (q (q (q (w 0x17ac5f186350b8a 0x202c4ea8a030bd2 0x1de432688091476 0x7c38e81c70c66) (w 0x9c60841c78952 0x431c1be8c168393 0x7c5ab80db1c2e 0x14442dd41ff995a)) (q (w 0x22a41918302852f 0xd4c1c089410552 0x158c2de869f03aa 0x1d6c25b800d218e) (w 0x7fc636880b1f36 0x2b6a27bc01f038e 0x7c65684f712a6 0x21dc72488a489ef))) (q (q (w 0xaa402a87e311a6 0xe0460881131fd6 0x431c64180d7025e 0xa5c73384b51c2e) (w 0x1a8c1a5863b0352 0x202c3a189bb03fe 0x13dc2d0801f0c9a 0x2a4447f40d7838e)) (q (w 0x178c11188c8852f 0x421c45483230ce2 0x152c2af88d9052e 0x28ec45d80d70d3e) (w 0x202440989d512d6 0x1a8c326880b1022 0x16840e3801f09fe 0x72206bc1ff09ee))))) (q (q (q (q (w 0x1914866849f03c6 0x15842b1803904b6 0x35c27b85a10d32 0x127c32240d7803e) (w 0x7264a9853b04ba 0xe206bc4a901ad 0x24b443941ff9da2 0x355440589d50447)) (q (w 0x28ec164880b13aa 0x250212dc64d1012 0x16846318d5503fe 0x1a642a5856304b6) (w 0x193440589d5213e 0x1de42f385c5038e 0x71e06b801f0c66 0x1a620ffc37b1e8d))) (q (q (w 0x18cc0e38b8112b6 0x88a06bc01f01ae 0x26746aa41c79aaa 0x275447a82239152) (w 0x96e06b864d1016 0x88a14bc01f0d46 0x22da164c80b13aa 0xd2e46588c7146a)) (q (w 0x13de00f82970d31 0x7264a985f30391 0x22ac4538a911145 0x171454a8fd08a37) (w 0x28ec4058a0315b6 0x2a7231ac64d1012 0x21d452886d19a6a 0x1d0c4dd8635116e)))) (q (q (q (w 0x202451d851b1016 0x28c486446358c9a 0x3b34657471d95b6 0x3ac22a88770a6a) (w 0x17145008573152a 0x202c501866b15b6 0x26fc43a45358c9a 0x23fc29a863491ff)) (q (w 0x19344048a3b0a36 0x15847e381c90e3a 0x16ac25784f70a96 0x202451d80d709fe) (w 0xa5c12d84a90c9a 0xdfc43841c9803e 0x215401c8b8718fa 0x146c6128c748a37))) (q (q (w 0x319c28dc8a9211e 0x24fc405874312a6 0x146a29ac64d1012 0x202c3a185350e3a) (w 0x158c3268809127e 0x7242d084f70ac2 0x72600f829704b6 0x234c46183c12079)) (q (w 0x98c3fe425b951e 0x202c4ea8aa3113e 0x3fac477887d0c9e 0x7246d386a301ae) (w 0xa6c5354297803e 0x6342c1429b8b06 0x232c36c83db0e2e 0x2b2c1e080fd040e)))))) (q (q (q (q (q (w 0x25f455f8e4d112a 0x96c45d88d911ea 0x27544b584af11de 0x193440588111406) (w 0x35c14b82770952 0x7c0e48da70d46 0x13de496887c84b7 0x106c015848b08dd)) (q (w 0x2e431e897900da 0x1a7c00682f7016a 0x12dc25a8e95052a 0x2a3c18d81670a42) (w 0x6a431d8abf1c9a 0x168400f8da70c66 0x1a8c47a89d51406 0x1934477801f1016))) (q (q (w 0x72406b825b052e 0x16cc6b385b48173 0xc4436a81d50f0a 0x115418d80fd040e) (w 0x25f455f85cd1c9a 0x1f7447788f5151e 0x6a64058a0313aa 0x1a8c05c86970c9a)) (q (w 0x72406b801f09fe 0x7245c080388173 0x7c05c869881af 0x158c2b080d68393) (w 0x2e600f80b90392 0x81c07e90d90a61 0x39344be80d788aa 0x27545018abf0b9a)))) (q (q (q (w 0x22b478588988393 0x1714194425b8c9a 0x27543ad8d550606 0x2e447942978646) (w 0x146e5f18bf28173 0x9147a1850f1d09 0x18d61bd8c7c8a6b 0x2b1a093c1270f81)) (q (w 0x18ee1ed8b8712da 0x18f6013846d0bc9 0x1a7a38ec0b90d5d 0x10e47e147c1826a) (w 0x256e832889a91ff 0x19bc33983231dc1 0x4bc09c80c09547 0x253c109834e96af))) (q (q (w 0x2ee61358f2a9703 0x1c7638e8699003d 0x2ee2602c43d0ffd 0x1eaa608c3df07ba) (w 0x5ec8374c23887a 0x1eaa614c9530cf6 0x1ff2631c9530a22 0x31d64058c6da12a)) (q (w 0x115478a4c838c9a 0xaa47f5891e995b 0x33ce4a48fde998f 0x24cc00681770385) (w 0x12dc6318c8319e6 0x2e42d3871d096a 0x32241dd871e8387 0x8a4755816b13c2))))) (q (q (q (q (w 0x3974168880b1022 0x21cc2fe8a650b8e 0x22ac45788a5115a 0x33ce16d88388e3f) (w 0x22b44398d351cb9 0x1a7a456c8af114a 0x38ac4414d358702 0x40b26b3c8811bf6)) (q (w 0xe1c3434d7d806a 0x34d40298deb01ca 0x220436888cc81cb 0x36764df88828da3) (w 0x54460187610e29 0x16041dd8e5d0b8e 0x367461e887f10ee 0x280c404871f0da2))) (q (q (w 0x25ac40587431376 0x37ea0a8c64d1022 0x22b414c8151137e 0x202c4dd8809198e) (w 0x3f520a8d0430c9a 0x7e40a8817b068a 0x6ac29089530a7a 0x109461e8d6682a3)) (q (w 0x1f7407288a90a3e 0x396663864d1016 0xb7c0bb81931ee1 0x2602368cf6f001a) (w 0x17f44a5898d02ee 0x1ff413588971c2e 0x1b44454825b12b6 0x202c3ee84b501ca)))) (q (q (q (w 0x544326881112d6 0x1c7400f84a9096e 0x7e05c85a70386 0x2e646e89611095) (w 0x2d22072c9bf10a9 0x1ce20a8c24f0c12 0x9ac1918d5506aa 0x144447f87fe8387)) (q (w 0x7e00f88f284b7 0x37a2d2c0610b49 0x37e4a985110bde 0x7a288c0fb21ad) (w 0x183c46246d19306 0x1444261471d917e 0x1c7e85f8d268a23 0x14464dd8511097d))) (q (q (w 0x99439cc31d163d 0x183c77588d89097 0xf0447b88ef0b9a 0x60c1a98bf4915b) (w 0x1f4c4168acd1b76 0x3bf445448ff84ea 0x260647785cd0c1e 0x300e51a82750fa5)) (q (w 0x23d4368898111ed 0x18ec44a46d191da 0x417231dc86311b2 0x39f44fd8a910c32) (w 0x280c4ea87131596 0xd6419187d30fb2 0x1f1a4c0c3db1942 0x431c3d281670b8a))))))) (q (q (q (q (q (q (w 0x2bc04584d30526 0x160c0c1899b00f2 0x232400683db1302 0xb8c2d7886311b2) (w 0x13e425b84b5015f 0x22ec31d88bb1416 0x12bc45486d10b3e 0x22a463b801f0b3a)) (q (w 0x37f23e3c01f0b3e 0x3304857899b0116 0x12d45f985bd001a 0x31dc45d863b096e) (w 0x12bc2ce859f1152 0x1b443e3865b0c66 0x57c00646d1803e 0x1540b38a248f8f))) (q (q (w 0x26061e08291051e 0x21e41668265163d 0x13cc09649fb90be 0x1b42096c06f05de) (w 0x260c47b88f50952 0x42c2368c8ed003e 0x4342512c9650e12 0x1541494c3d8da2)) (q (w 0x9c2f24cc182ce 0xe045c8843d180a 0x30f447b869f04b6 0x1d3c5c3425b8da2) (w 0x30f6434889b12b6 0x2084663d00b0e11 0x30f42eb8d279aaa 0x22a4368825b187b)))) (q (q (q (w 0x22ec7e68b6a84b7 0x22a446488f10bae 0x1b4400f825b0b46 0x218c4028f9684b7) (w 0x1b4412d8b1711e2 0x23bc60188ba9acf 0x96c478880511b2 0x359c2d182ed0da2)) (q (w 0x96e47a88a9003e 0x2fd409c900d0711 0x2ca2601d0b31336 0x1c7a594caf90fa2) (w 0x144238fc9df00f2 0x3bac3e985db0bb2 0x2312288c3c1146a 0x23da6b3c8d50782))) (q (q (w 0x1f0a6cec8f10fe2 0x12bc12d4ddf9fc6 0x415c2fe890884b7 0x96e254825a9bc3) (w 0x23026f5c46d0bf5 0x42543844e498782 0x175c6aa8eab9042 0x3aee4788eb59152)) (q (w 0x96e12d86d111ea 0x23b2368c7651bfd 0x28c4341425b84b6 0x319c4a98f688ecb) (w 0x1b46fe4a318d4e 0x19e470f829102be 0x300c00685ed1266 0x300e3de84b7096a))))) (q (q (q (q (w 0x2252592c2c11649 0x3a2e47b88631d16 0x1ef432d88f11806 0x7c12d8a31095e) (w 0x96c51888f09807 0x171c7434ee1803e 0x3ba62e38af89d0f 0x20c43fb88ef10c6)) (q (w 0x378445488f716be 0x7c12d8ee11462 0x87c1474c039806 0x179680385e49dd7) (w 0x3df2733ce671fbd 0x399c2e285ed127a 0x4e41c480370946 0x16040c1899b17ea))) (q (q (w 0x2d7c41787c91642 0x1ef46148a310c0a 0x7c2d188f71152 0x168c25a83cb04b6) (w 0x128e7708c03003e 0xd2c614cce51175 0x2d7c41787c91642 0x378447788f71152)) (q (w 0x28c42578ee10946 0x7c60185a304b6 0x128e663882e8697 0x23dc454860516be) (w 0xd2e1a588ec9807 0xd2c7708c0311d9 0x23145cb886e8697 0x29fc43a4b979112)))) (q (q (q (w 0xd2c8234cc790b6 0xd2c2cf88f08697 0x144446c4de1803e 0x18144648e679176) (w 0x19ac27f88f71dc3 0x168c6f088ed04b6 0xd2e257801f0696 0x1a02049c0931b49)) (q (w 0x14ec4a98d23043e 0x96c5bd801e9bc3 0x2be442a401f8696 0xd2e2e3888084b7) (w 0x21e442f8faf11b9 0x95c0b88f829e17 0x21dc54288749e2b 0x3d0e1e087a09e57))) (q (q (w 0x22ea00fc4a9003d 0x225231dc8a90c76 0x23dc43188ef1de6 0x3dc64b482909de7) (w 0x13b47bec2f10ccd 0x12c08080729f37 0x37f43e38b949f87 0x20b27e2c4b7096a)) (q (w 0xa4a7e3cc011872 0x5dc7e6cb81021a 0x2894006900b015e 0x22a41ac8323096e) (w 0x13d445d89810782 0x12d447688f51192 0x23dc27a88bb115a 0x2be47a88c911da)))))) (q (q (q (q (q (w 0x9ac3fe874f1cc5 0x22b47e28894915b 0x289646c88a9108e 0x7c51280af0ccd) (w 0x156465a40af91ee 0x24b473e8dcf0c32 0x20848388dbf1802 0x425461c8709105a)) (q (w 0x232446c80af10fa 0x23b447b88f51152 0x289666a8cbe815f 0x2ba65ac2cf00be) (w 0x22b442340af895e 0x22b617182ef112a 0x425466ac709197d 0x23641ac88ad10fa))) (q (q (w 0xadc47a88a911ee 0x199a057c4af015e 0x367447648ad89ea 0x2e6c5c34d9d91ea) (w 0x260c0574e6384d6 0x2e5275dcebb015f 0x22ec0b384f5096e 0x20843e48b6b13de)) (q (w 0x22a447885d71aaa 0x7c33380af1192 0x30f44544fd39d76 0x3f4c17682e3015e) (w 0x264a057c8ed1d76 0x2bc47a4ebb82ce 0x21244e088bc815f 0x2b227e9c87f10ca)))) (q (q (q (w 0x32d2564c26b0586 0x198a65ac32304ca 0x2b244234fd585c6 0x40b66be869e9fd7) (w 0x20e281ec2f10cc5 0x32d2821c2b90586 0xbc43344cb586b2 0x2fb627a8bec8cd3)) (q (w 0xaf602f82bd12b1 0x2ba4acc45521ad 0x26fc3a0505d96f6 0x280412e8640a0cb) (w 0x107212ec53d12a6 0x29c424584850396 0xf3428f844309f2 0x12d408186630cc2))) (q (q (w 0x19fc3418a010be2 0x97463b41cb8d4e 0x22a451886a70396 0x72e25780af003e) (w 0x1a0412ec2190c81 0xf3629e89531402 0xbc401b84851f41 0x40c331851f0886)) (q (w 0x19fc3418a010be2 0x7c0e583cd0d4e 0x3a120e5c0af0d4e 0x7c0e586a7079a) (w 0x13b433341cb815e 0x1d447f58894879b 0x3f122f8cb5f105e 0x2e6c5644a7185c6))))) (q (q (q (q (w 0x214c4508feb84d6 0x225a839c8e5116a 0x256c416506da0da 0x22b617788ac92b7) (w 0x21f282ed05d11ed 0x23c4454860521b6 0x422e82e81cb11da 0x23b446c86050be1)) (q (w 0x23c453888a90be3 0x22b4845905d0396 0x23b2456c01f2116 0x13fc33588f11dc2) (w 0x72c057905d115a 0x181c49240af895e 0x18246cd85808397 0x29c61108e12915b))) (q (q (w 0x203a1d5c3ab1bdd 0x11246b244df89be 0x10ee01b843a901f 0x424a2e7c4490b9d) (w 0x13347a94d6585f6 0x384e0148f3e9bdf 0x3d6a770c0331e3d 0x4cc7fb4f1f83e2)) (q (w 0x32861ef8ca09e7f 0x3a271ec5571c79 0xae436840e99e92 0x3b7e3448ede8da3) (w 0x34a78ac2cd1e29 0x118479140d38906 0xe412285c3201a 0x1a642b38a0f0b1e)))) (q (q (q (w 0x1de63bc869b142e 0x138a770c13d1dc1 0x1c04944e386fe 0x3d262578fc48127) (w 0x3a215ec2630579 0x17fc78240e9800e 0x3c5618e8f149e0b 0x34b27adc0af11e5)) (q (w 0x1842604d2d8bb6 0x120c23a862c9f8b 0x1d04545884688eb 0x1902316c26514d6) (w 0x9042e288630b3e 0x1d0401c892d0f62 0x1a6c1328a6b1036 0x3fde2b085630d4a))) (q (q (w 0x1c244178c0111ed 0x22a42a582651fee 0x403623384a09fef 0x29ac478881b125d) (w 0x8ba7fbcff704ca 0x3fdc4544ca7994e 0x167427a8b9c9fef 0x1a9c2cf903ca0bb)) (q (w 0x18b618e862ca07b 0x99454587b1106d 0x29fc072508b863a 0x39613b867f0b8a) (w 0x424e4718d691185 0x17143e28a95198d 0x39613b867f01ca 0x280456e82190c89)))))))) (q (q (q (q (q (q (q (w 0x14ec29e8953093e 0x158484986a501ca 0x152c7fb82651192 0x22e418e89fa81cb) (w 0x424c81e80e4893f 0x9942a5862d20ba 0x3967ad8ff71192 0x38c48398c2f1055)) (q (w 0x9dc47a8c770d4e 0x3f1c48a462d84ca 0x39463b862d207a 0x3d6c7fb854b04ee) (w 0x280c579857281cb 0x39607288a88c5b 0x1ec24fdc5a31c5d 0x13e43324a099412))) (q (q (w 0x2332663c2e713f6 0x2bc444a4e2f8bfa 0x20ea7e3c847063a 0x4194845483b859e) (w 0x23643508fc7198e 0x3fdc464854b11ea 0x395c2b94cc79eb6 0x1eb42908a030d96)) (q (w 0xf045488b130f4a 0x22ec73383550572 0x1a6a72bcbc9112a 0x99442b8f1506a6) (w 0x1a844788e5702ba 0x18b43d2415d91ea 0x23041e08a911626 0x1ff43d284d08c5b)))) (q (q (q (w 0xdfc0cb82b300f2 0x30fc61a85a90072 0x57417488f50d42 0x331c46c84ff04ca) (w 0x3fdc2a585610ac6 0x5767ad80e51192 0x23dc478860521b5 0x4ec0988bc2832f)) (q (w 0x542d18c1d0ade 0x5740cb42b389ea 0x273c5c340e581ca 0x394454415d8f62) (w 0x65e352869a81cb 0x2a5a4e7ca9710a5 0x39447649239246 0x191c5c5864081cb))) (q (q (w 0x23dc5ad88ba9717 0x2a4460088c49787 0x1c2c3fe8713105a 0x19a62cf8668998f) (w 0x23ca29ac53518f9 0xb947d440e581ca 0x38ac562842c98fb 0x227c1358ed29caf)) (q (w 0x19042e28d2711c6 0x1a6c1a983830482 0x1a942ce8663056e 0xdfc0cb463b8c76) (w 0x1fec31d80391a4f 0x158c2b0854b10fa 0x215231dc6a5015e 0x3b4c41c82c1207a))))) (q (q (q (q (w 0xd4c1548871162a 0x21e401c81971a4e 0x15842b1863b1462 0x300231dc0af0a96) (w 0x152c47b84a38946 0x35540dc8e389a4f 0x1e940af89d5034e 0x199c27a84d11cb6)) (q (w 0x1c7a0dcc0790b3a 0x23640dc88bb07b6 0x23d44ef8bf505c6 0x277c09d80390912) (w 0x2e7c2a5887d1a4e 0xaa438441b98ada 0x3bc463b882f1c62 0x6e451886a71112))) (q (q (w 0x6e6057854b0c76 0x18ee44a8b15108d 0x236443e89f109ea 0xf6c45d471f987a) (w 0x1c7c46c900b0fd2 0x3b5c01c471f91ea 0x30f64fd82e70d2e 0x26ec4ea8b0f1ee1)) (q (w 0xdfc6618e16961f 0x158443e82e30072 0x6e438f80af0ac6 0x252a38fc0af0a96) (w 0x168c331497192e2 0x14446af88bb05da 0x23c43de826b100a 0x19ac27f887d112a)))) (q (q (q (w 0x29247a44cc391b2 0x20142884d2785c6 0x349c4fd88bb0c5a 0x19ac27f887d0f7a) (w 0x18b62a586a11986 0xe4693837f1f25 0x330c31686a110f2 0x15842b1871f0d42)) (q (w 0x3d42316c1b9015e 0x331a38fc90f12b6 0x22542f8826b0566 0x18b42a5871f11ee) (w 0x39405788c90372 0x3cdc1358b248567 0xacc47b889510c6 0x232431680af0a96))) (q (q (w 0x300c46f42b381ca 0x23240dc862d0566 0xd6474f42b381ca 0x21f45fa818311ee) (w 0x15b45cf88f10a96 0xacc0dc862d015e 0x2be45480e51192 0x23b2072c0550f85)) (q (w 0x1e7426040af815e 0x2be05788f28373 0x254c159c76515b5 0x20622b6c6a318ce) (w 0x176424b45f184d6 0x3d6434e462d8c5e 0x427c79d86a51572 0x2bc34ecab90d4a)))))) (q (q (q (q (q (w 0x98c44a471f8c96 0x1ef61318ee68ecb 0x2afa40cc92b097d 0xcc44778bbd148e) (w 0x13d42ce86669257 0x291e2d2828092b7 0x98c1af82b919a9 0xc64070901c964b)) (q (w 0x2ccc347886306a6 0x206c0ea87c9135e 0x173455f8b511042 0x256c40c4b9f8c1e) (w 0x1e7454b884705d2 0x17da40cca8d1042 0x17da601c69106a6 0x12d425b800d1f46))) (q (q (w 0x2c9444a8b9f11de 0x192c05788ed0662 0x21f447a871f11ee 0xabc76a82b4973f) (w 0x12d44c7800c9987 0x2fb42dc4cc7887a 0x147c5e580db0292 0x218c2a582e70a42)) (q (w 0x109445d87c91666 0x2afc4c38eed1042 0x24ac477860f0b9a 0x225440c84b7198e) (w 0x2bc4768331164a 0x2e7c46480350c96 0x23d446c871f11ee 0x2804340471f90fa)))) (q (q (q (w 0x384429d853d1ebe 0x2bc38f88198d4e 0x98c384471f8c96 0x261e2a48dea9257) (w 0x30f2592c26314d9 0x22dc6d38dad0ac6 0x3b1c0c1858307b6 0x24ac447837905ce)) (q (w 0x20845908d1710ba 0x2e7e2eb88c7125e 0x2fb621e898f1c2d 0x7bc0ff843f0b85) (w 0x232c5cf88ce83ff 0x3df25cfc64b015e 0x130261ec4f50b46 0x169413489430a5e))) (q (q (w 0x15cc4f7879d0e12 0x175c6e585d70f92 0x2e7e38f8b9f11e2 0x331e0708c171c2d) (w 0x7fe0ff80e31b15 0x23d2663c37d198d 0x21f438f8d9d173e 0x335686e867e973f)) (q (w 0x134268bc24f0c51 0xf7c6968c81023a 0x1d0437a87a50786 0x1ff44b28ca50f8a) (w 0xadc131808114d6 0x2f243318895108e 0x23640d585a313f6 0xf74223855c823b))))) (q (q (q (q (w 0x2ce44cb862b07be 0x9a44ca87db0fe6 0x33b43e28a0304ce 0x474431825716ba) (w 0x201447785111cce 0x19ac47688d911e2 0x13fc46486a10d12 0x33541f085c50e3e)) (q (w 0x2e7c32580af0d42 0x344c599411d90fa 0x9a41978f8287c3 0x1b84358802306c6) (w 0xe841e287730eee 0x322c50f90c119b2 0x1f243948b210aee 0x176c2ec8257059a))) (q (q (w 0x23c21d0c60507c2 0xb3c05344478e3e 0x1e427a884700be 0xb9c57480130cce) (w 0x60c35888950d9e 0x2874134826307ba 0x2c843848cb9143e 0x4e2d181ab0df2)) (q (w 0xb9c33384f50b71 0x20bc80d835f112a 0x399c28885a30026 0x4e33584ff0c0a) (w 0x1ac436a801118b9 0x15dc0db82690776 0x1ca43a287091972 0x460b882cd0f92)))) (q (q (q (w 0x36fc24b83611269 0x20bc3178de32036 0x17642ed80110fea 0x4c431825707c2) (w 0x13fc47b86050a22 0x1c7c08e8b9f0cd6 0x236447684471192 0xb9c2dc401190fa)) (q (w 0x41d41318d4a8027 0x29e42e82cd111e 0x7d208ec3dd0afd 0x1f4457c43e19a3e) (w 0x423482890c2888f 0x3dac18b80db1266 0x36740f88007067e 0x192c05780111c2e))) (q (q (w 0x7fc66380388a23 0x192c057851117da 0xddc04889de8a23 0x16e60f88fc08abb) (w 0x2bc00885111c2e 0x3a2c47845118c96 0x3a1c431462b91da 0x2172367c8f111de)) (q (w 0x233c46a88cd1d0e 0x1c7e82b8edc8deb 0x24044878b391211 0x134c3d4896b0e3e) (w 0x1e4233849107a2 0x3acc2308fa30a32 0x3c5c71683171336 0x5e40b0815f12a6))))))) (q (q (q (q (q (q (w 0xcfc28882e3051e 0x385c008864b015e 0x2bc19f8f6b0c56 0x367470b80110c96) (w 0x854727908c8c57 0x1a0c1c389531bc2 0x1c7e19f86a10d02 0x2c6c3b9c26f0d71)) (q (w 0x1f4c1dd87090db2 0x14bc514882104aa 0x23d43388bb30392 0x23c447785fd112a) (w 0x7260d5827711da 0x9b41dd90970f45 0x2a245a88bb304de 0x23bc44a88f51dce))) (q (q (w 0x11140e488f1100a 0xbec27f831b1c42 0x44315871f162e 0x726288864b015e) (w 0x7243bbc3791d51 0xbb44648e171ed6 0x18ac008864b015e 0x1ea485088ee8393)) (q (w 0x152c47888ed09a2 0x3b1c0c185111b4e 0xde44ef807905c6 0x4432580af0c56) (w 0x225459488628fa3 0x1c7c58b88ed100a 0x192c05780110c56 0x23c43e881c90a22)))) (q (q (q (w 0x23bc2e688f48393 0x22ec4ad80128c57 0x23dc477860f1dda 0xbb471886a50c56) (w 0x4428881c91462 0x173c4cf401391da 0xe7c006471f885a 0x1b6425b8f6b0d72)) (q (w 0x39f46e7852d0636 0x9b44ea866f0ce2 0x1a3c817882d04de 0x23d41af860f0b9a) (w 0x4c47b88ef112a 0x440e48a310a22 0x1a943fd401391da 0x183c00988c88c1f))) (q (q (w 0x23d2009c0110392 0xb8c47b88ef11fe 0x724518851111da 0x3bcc47640118022) (w 0x4c28880110fa3 0x72432580af0d3a 0x9bc1368d808023 0x4446c4013897e)) (q (w 0x7261a98f2c8023 0x2982008c4af0021 0x8841a84511811e 0x1a7610e818086a3) (w 0x23fe44c85c71135 0x220a4cfc2b9154d 0x267c43e434b8696 0x1a1c2378f5e933f))))) (q (q (q (q (w 0x22541af899e9453 0x226c7d78856933f 0x2152530c8711132 0x2192553c2b90582) (w 0x2b52594c8fb1dd2 0xdd476b4b51a072 0x171433c8efe973f 0x317680088ce9767)) (q (w 0x2d42594cb2911f1 0x23c25a8c8ef06be 0x30a647788c91852 0x23d44778bd510f9) (w 0xb9c69b4cc791e2 0x344e67288ee99ab 0x2a2a68fc5a31f35 0x2324423887d063a))) (q (q (w 0x20bc3a28a8b9152 0x357e17783cc9a4f 0x108420f84630941 0x118e3538e308843) (w 0x3e6a576caed062d 0x2e1c4314d818b3e 0x34da6c5c8a9112a 0x942fd4dbf89d2)) (q (w 0xae46bd4dcb804e 0x36ac1cb4d7b84c6 0x21243f8884c9bc3 0x37ae1318ec09093) (w 0x198271cc2bd10a5 0x7ac70a4e4f8b52 0x38e44444e15896e 0xc6271cc8e51142)))) (q (q (q (w 0x8641884e159c2a 0x214210cc25f041e 0x230c443886d1382 0xbcc3314e6791a6) (w 0x2efe5df86909d83 0x36c0718d592119 0x147a071c3130622 0x38841858a7108c2)) (q (w 0x3b566f681d29da7 0x241a76bc263185d 0x2454486886d1d0e 0x212642488509dbb) (w 0x22f2776c2e7173d 0xf6c700471d8e3a 0x20ee821883a9c03 0x208457c8b5310cd))) (q (q (w 0x41e44a94ef18fea 0x3c5624585869dff 0x3cb61fa898b0019 0x2ec2793cf2711e1) (w 0x17bc3434f3b85ce 0x12d45b1800c9eb7 0x442cc8f7d896e 0x21f467688629f27)) (q (w 0x104a7d4cfd911e2 0x104e2c7906302c6 0x12dc25a83f5001a 0x58c22e4fc18022) (w 0x3422ec589033e 0x12dc7e08597096a 0x324447b4fc18022 0x3fde2ff88cc9f8f)))))) (q (q (q (q (q (w 0x3d1a800c3f520c5 0xe27a3c4b7096a 0x98c43e500b9a9a 0x29841af8ab5203b) (w 0x40be2c3801094c3 0x214a81cc5ff14c1 0x2314444886f1382 0x23c4401903911aa)) (q (w 0x19fc32c80bd1fb2 0x52403b849108ce 0x2f147af83430866 0x262c00d858f0306) (w 0x34571809d205e 0xd425b80111e8e 0xc3474b502f9f82 0xcfc071430d8682))) (q (q (w 0x34008898b205e 0x3504433502f896e 0x327c47890390ff2 0x26da3fcc5c514c2) (w 0x228443783c102e2 0x1fe446a88c51112 0xc6c33c8663056e 0x60c0ca8bc50342)) (q (w 0x1d9443e47f98b12 0x196c06182ad1f52 0x6c18686830cb2 0x2f2c3fc85990b0a) (w 0xc3601a83870292 0xcfc3b2cf6b01c5 0x122c514851f061a 0x341e5902f1f1a)))) (q (q (q (w 0x447e08f47096e 0xd7c728868e861b 0x225445d8c5d0782 0x298664388be8ff3) (w 0x327c1318a6d1259 0x262c57188950ff2 0x23dc47a8b170022 0x1a2c1e086f498bb)) (q (w 0x3f9c76f87f91176 0x206c0ca81a1135e 0xc6c81f89b1069a 0x36c01581e50622) (w 0x3e34245846f0a3e 0xf2c25b800d18ba 0x23d42fa8b17096a 0x447e08f4711ee))) (q (q (w 0x23c47e38626869b 0x11bc41184930fee 0xc6c71089b10866 0x2c5c008898b01c6) (w 0x1d92071c8f50bea 0x3e34245846f1c42 0xc342fa834d01c6 0x3d1c25a800d0796)) (q (w 0x261a071cfc1096e 0x2332186cbf3204a 0x23c445d8b771aee 0x1f84289831903aa) (w 0x23dc47a866f1046 0x14841868eff162e 0x1b42071cfc101c6 0x165c534430d84ae))))) (q (q (q (q (w 0xd400880e3069b 0x38e2578fc1006e 0x227c4369037110d 0x256c5ca43cb921a) (w 0x164422e8e168a27 0x2aa442346d18022 0xbbc46c88950ecb 0x23243f180550526)) (q (w 0x26c4410879d0f4e 0x8645d3835111ea 0x36c18d83d10b22 0x6840b18bc50632) (w 0x343e385f7032a 0x1624534858707de 0x16443688035006e 0x38c40c84b70022))) (q (q (w 0x36c49940e3895e 0x37c0f88687062e 0x42dc34740df9e5e 0x23bc2ff85c70b62) (w 0xc3443746d191e2 0x1b4448788891142 0x3d7c29d851f084a 0x58c18b831b067e)) (q (w 0x3e8c1a98183032a 0x440718e1701be 0x442c48a0f01c2 0x40e471c430d81c6) (w 0x2f47ec88f11006 0x14ec28f897b0cb2 0xd0c19f8f5f00ee 0x58c18b86f50636)))) (q (q (q (w 0x38409c812f0306 0x6c1fa90630b1e 0x37c18685990b2e 0x385c0058fa3095e) (w 0x38c1a98011096e 0x37e507858880ef 0x7c4186cf1f062d 0x1b4600880df01c2)) (q (w 0x23bc6718c6110dd 0x206c41389af0d96 0x3b7418d867111e2 0x6540b18317162e) (w 0x198c15b86d10b12 0x4406f80e10d56 0x38c70b807706a6 0x4004070830c8da3))) (q (q (w 0x2c00381f1095e 0x4436885971c2e 0x22ec3e48d12861b 0xc6c4d8882111e2) (w 0x163c0708163062e 0x12bc1fa86f520c6 0x1c1a9830d11ea 0x16640718e170016)) (q (w 0x1dc00886d10b2e 0x7960f2831680ef 0x23da186c48b15c5 0x16242cc898f0d9e) (w 0x441c581a1061a 0xdc01a80e306a6 0x263a03bce1700ee 0x171c43446cf887a))))))))) (q (q (q (q (q (q (q (q (w 0x1bd66ff887c8da3 0x19c444a88210ea2 0x1bd444a47e391ea 0xc5c18d87e28deb) (w 0x36c7d181830b8a 0x304c36785890b7a 0x38c1a985b903e2 0x1dc40c80110b22)) (q (w 0x9c5fe45b99c2e 0x1fe65ff84430fc7 0xc5c0b185910b11 0x37c07085b90ff2) (w 0x1dc40c80110b22 0x161a3fcce1701c6 0x5dc28948198b22 0x110a289c00705da))) (q (q (w 0x5848468027209a 0x190a4d8c007062e 0x3b4c24e8aa984be 0x144c4d88e210676) (w 0x12bc3fc881907ea 0x2c07180df01c2 0x1dc2c88e1714f2 0x1622070c5b90022)) (q (w 0x29e407080351eae 0x1dc2c880e31c2e 0x33b442d40778022 0x38e7268a6081c3) (w 0x144e0f485eb0b79 0x233a2dcc9cf11a9 0x270446047f99fee 0x2066467884d10d2)))) (q (q (q (w 0x220a4d8cb9711a9 0x2fbc42948199032 0x273e47288891142 0x385c28c81a11ced) (w 0x447a78037006a 0x8fc2c44a6180ee 0xf861f08318847f 0x165c53cc3f51829)) (q (w 0xe40f5831901be 0x117469c8412972f 0x12bc28c8b97027a 0x298425b8e170016) (w 0x161a03bc0770022 0x290444a4413891e 0x2e5e1af889e94c3 0x1a325f7cd59062d))) (q (q (w 0xcc1f04b45968a 0x2bc6578884697fb 0x161a62ec5c71a81 0x37c34f4c6187de) (w 0x1282676c00d18c2 0x33b40084d1388ca 0x13e45b74ced80ee 0x2f2c0a480bc96df)) (q (w 0x2ffc18b4d3981b6 0x197405d4bff8a3e 0x36c5e58d390292 0x3c5434c8b6f17fe) (w 0x29a400d816316f6 0xfcc04e8589032a 0xe400880770b0e 0xc2c8464b6f99da))))) (q (q (q (q (w 0x2ddc45d4bcb81b6 0x232425f8e4917ff 0x23d433b88210f3a 0xc5c290831b162e) (w 0x3c545b78bcb0a3e 0x58c0af8b7b0d9e 0x1dc534869f0b12 0x19de67680390022)) (q (w 0x22ec6728921198d 0x217480f88769243 0x399c40c8fd91242 0x3047e1829116df) (w 0x6c06d830b0292 0x2dba185c353162e 0x2dbe58b801b1fea 0x23d4290867501c5))) (q (q (w 0x121c245831b08de 0x5e42c783171e2e 0x2e540b3815f02c2 0x522071c0110d9e) (w 0x38c4644179a19e 0xc2c5b781790182 0x17d41a984af013a 0x1a7c32c865b162e)) (q (w 0x2f3434c86cf16f6 0x6c70b800b0072 0x12dc33b85990b2e 0x27603b801117ca) (w 0x1ed2071c97908b9 0x38c70b430b85de 0x1dc04e85610022 0x2c53c803881c7)))) (q (q (q (w 0x38c2cb8e1708bb 0x4404e855f0ac2 0x196c34d409d80ee 0xde40d08ec70b12) (w 0x1dc008809d1c2e 0x1a9455c8938813b 0x2ff204ec077013a 0xdf434f40e386fa)) (q (w 0x1dc04e85630beb 0x19d67c887c2813b 0x198233bc3f50b0d 0x22aa367c4ef0b46) (w 0x362c4764939a11e 0x2f2e2798d4494f3 0x27c25e6c5d711e1 0x20743a74bfd89de))) (q (q (w 0x22a44238ac90646 0x36b240ec8d9112a 0xb3441b4cc79afa 0x34e66e682b499db) (w 0x21b44598cdd110d 0x2d765ae886299bb 0x23d26a0c37f2025 0x1a94626481d903a)) (q (w 0x35de1d78586989b 0x337644f8aa719b9 0x2212375c6eb0f61 0x17344884d8b82e2) (w 0xc6c8224dad920a 0x171c675864c9c73 0x2af655e889499d7 0x1d0c4ea90590821)))))) (q (q (q (q (q (w 0x221c6a4886c8823 0x326e1c38c9a910f 0x23e446e8a35117d 0x392617082ae9a93) (w 0x1932728c2d311e9 0x348c79e45478a8e 0x261440f4e679fbe 0xdfc7d549858b62)) (q (w 0x3b4e0b3903a9cef 0x1bd276ec37f1fc9 0x3bfe4048edf927e 0x3d1278bc1f51a0d) (w 0x13044644f1f8336 0x202c5018c289e5f 0x3d1e4798f3d8c9a 0x23b445d8a9111b1))) (q (q (w 0x3d1e2548f469e9f 0x19fa28cc5191c29 0x21f264dc6831936 0x37625aec8ef16ba) (w 0x162c2674e158776 0x23645ae859b0332 0x202451d880b1406 0x152c2af864d1e8e)) (q (w 0x125a0ccc8f311e2 0x26a472b8ceb126e 0xeec56288ed100a 0x20444b587dd1562) (w 0x202c50188091476 0x23bc46488d90c9a 0x12a427f893791e2 0x157c0cc8f4707f6)))) (q (q (q (w 0xdec28c419991e6 0x9ac6a088948a33 0x1e440588a90ffa 0x19344048a3b09a2) (w 0x350655e88a899d7 0x236428c854b19d5 0x25c2675c8f30abe 0x25c6455888b1352)) (q (w 0x225c3c6871f132d 0x9cc1358271000a 0x1c7e3ee89710ffa 0x169c27d8017083d) (w 0xdfc1578e7705c2 0xed41dd85190e3e 0x13fc56285c71562 0x3cf4408896b1406))) (q (q (w 0x1e426783d11016 0x152c0cc88c909a2 0x157c32688091476 0x23bc4788ceb0952) (w 0x666479855f11b2 0x3e2a20fc5991c15 0x171c5c4451985c6 0x21d238fc2a90b4f)) (q (w 0x3b44154871f01c2 0x38620f89210d42 0xf443ab8a530b19 0xd5455387e90c92) (w 0x21c437588568e3f 0x217c18e8c5c9243 0x24841aa871f10f2 0x280c5ae471f8552))))) (q (q (q (q (w 0x107c77d871e92e3 0x152c07085971152 0x9ac2d388ba81c3 0x169e28c88a9112a) (w 0x18ee454863b11b1 0x14642a585a70616 0x157c04e8c9701c2 0x23bc0cc84a90022)) (q (w 0x127c43c40e191e2 0x127e52e82228333 0x202451d84cf11b1 0x19341bd81a88a33) (w 0x23cc070863509fe 0x169e4df88a88353 0x3840d4856d18e9 0x15b476889170ca2))) (q (q (w 0x6a405780e10d46 0x15b6675855f0952 0x9c473e852d2135 0x22a447a82d31aaa) (w 0xf744ea87fd008a 0x28ec47684d111de 0x193440588090a32 0x2bc2a5856d1192)) (q (w 0x33ac2af84a90352 0x191a0d4c55f11b2 0x28342c68b8b0816 0x1a942c882470482) (w 0x3840d48011032e 0x307a070c5610952 0x1a8c29a41a9858a 0x146628c864c8a6b)))) (q (q (q (w 0x12dc25a819d0019 0x15b61bf855f1226 0x214692826d123d 0x133c26882c50106) (w 0x20e45588a71116 0x3840ff8519015d 0x18d6254854b0abe 0x1c7e4768c111129)) (q (w 0x202451d8083127e 0x3840ff80af0c9a 0x12a42a5855f044a 0x20e31a855f11b2) (w 0x18d607081ff1151 0x32a472f8119010d 0x2a2c141897318fa 0x42541ef82d1063a))) (q (q (w 0x1d0c11288ed10fa 0xa6440a86cb1016 0x202451d84d100f2 0xdfc25481ff0c9a) (w 0x157c057851911b2 0x15b4254854b03fe 0x33ac31a80e10106 0x20e0708535192e)) (q (w 0x202449f8bb91129 0x14641ef83dd0c9a 0x89646c88a911da 0x171473b8d8d0569) (w 0x3b741bf88f51aaa 0x275451d84d100f2 0x894454880b1012 0x7fc67580af0106))))))) (q (q (q (q (q (q (w 0x12a42a5855f01c2 0x3840ff80af0c9a 0x2364254855f19d6 0x165c77740838abe) (w 0x91406f858f0b86 0x158c2b0855f048e 0x1d9a112c4a90022 0x1a8447a4245852e)) (q (w 0x38404182250d36 0xd541228ebe8507 0x107c44a886304d6 0x22a447884a90022) (w 0x7fc0418225032e 0x3e2a0ffc28301c2 0x1a6c0d185890cb6 0x7fc2548011044a))) (q (q (w 0x158c01c80e10106 0xc7c35b40838ac2 0x1adc18f839481c3 0x3b647da41a39bee) (w 0x3cf41fd893683ff 0x20c34f4225899a 0x2c1c4d48126848b 0x23b4454871f099e)) (q (w 0x28ec49f881112d6 0x912093c64d1012 0x419c454428386f6 0x19344058f6f0a33) (w 0xa0e47980830506 0x14d645483551129 0x385c2c4859708b9 0x12a40088033006e)))) (q (q (q (w 0x20c141869f048e 0x25c44054247895e 0x25dc7a342838c9a 0x98c48f445d8106) (w 0x91c2cd8a688abf 0xdf422e82830ac3 0x356c86b4283848a 0x2054365880b1376)) (q (w 0x15b60ee85b48ac7 0x18c410085631609 0x2b4c05a841b0926 0x3654147805505ee) (w 0x2b140b383b51232 0x13fc2e38e5d1562 0x1fdc4058a030cd6 0xfac19f864d1022))) (q (q (w 0xd4c4648f5911de 0x11742b084a9048e 0x23cc141824506fa 0x369c041897711e2) (w 0x166c7be40b58106 0x19442d388088507 0x202a22ec87d122e 0x3b5228cc6510a32)) (q (w 0x223414780150b36 0x59c4058a03152a 0xb1447f8e5d0c9a 0x146415b8f7b1236) (w 0x2324477845d048e 0x12a405a808312ee 0x3c4c44d445d91e6 0x25dc22e890b115e))))) (q (q (q (q (w 0x73222ec0b50106 0xb7c72d80ad1bda 0x27140cd904b20de 0x14660cd8fa6815b) (w 0x247c1dd82731bb1 0x39747028ac510c6 0x23bc6148d5b0a32 0x1b2c40589bb1406)) (q (w 0x385a2b0c651102a 0x25dc25480ad02ee 0x22a42b088c88ac7 0x20c4bb869f06a6) (w 0x2d6254845d016a 0xe22b0c08b1c91 0x91c05a85a79a6a 0x2b205ac45d0106))) (q (q (w 0x21dc42e8e5d02ce 0x19345818874815b 0x146661280390a32 0x216c219849b08dd) (w 0x348c33d8679076a 0x280c1478ab119ca 0x427c72e880b02ce 0x14642b180390c9a)) (q (w 0xadc2548977015a 0x22042b18866815b 0xb6434f8381015a 0x91c04180b505a2) (w 0x25dc47888f308ba 0x63c2c040ad8106 0x13fc3108224816b 0x37da056c0ad0952)))) (q (q (q (w 0x896314862708a2 0x10ce12a85cb0c51 0x7d2056c0ad11b1 0x91c2d3445d8422) (w 0x25dc47845198106 0x2b647980ad0106 0x24b406b8d991c29 0x2afc7268ac50ae6)) (q (w 0x225473e85cd151e 0x13fc4ea8a0311ea 0x23bc64b864d1016 0x20c6d340d7815a) (w 0x2b447a40d781ae 0x21f2056c0d7093e 0x23ca06bc8a9153a 0xafc2af40ad815a))) (q (q (w 0x2fb41238038857f 0x158e04185f5015a 0x9ac162818f0539 0x49e4548535024e) (w 0x25622e5cc63200d 0x1ebc26084c3063e 0x166c05e886300aa 0x163c1fa840d081e)) (q (w 0x35045648183108e 0x202449f88a911e2 0x202c4dd88150d96 0xa522fac2c50ca2) (w 0x318c3e3868721a6 0x13fc2fa4635896e 0x356c04189770cd6 0x2054365880b1376)))))) (q (q (q (q (q (w 0x18d22fac2c50ca2 0x307c439883d1a46 0x16243a681831bfe 0x1944404893f0bea) (w 0x12d41a98895058a 0x172c21c812f1dc6 0x91412385630706 0x23b22e5c0ad192e)) (q (w 0x1934404893f024e 0x13fc3448563024f 0x22522e5c5cb112a 0x14642e54127824e) (w 0x28dc7f8451991b2 0x12dc4a98de90b97 0x10f401a8c230b86 0x15c486b8a508beb))) (q (q (w 0xb4419281850bb2 0x23c406b887d02e6 0x17d44bb866b09fe 0x202c3a18083048e) (w 0x12a446488a90c9a 0x35e05685630a32 0x163c0c2c1630349 0x165431983f50b7a)) (q (w 0x3bfc32845198b26 0x6a444a45f5922e 0x2f1a0d4c809127e 0x246c0ca86338d0a) (w 0x6a43288ffb056e 0xfd40c185f51152 0x1abc28c85870b12 0xd4c25a8ee3025e)))) (q (q (q (w 0x20c34f80390d32 0x35c2b180ad048e 0x49e09388d88353 0x49a05ac6090169) (w 0x158c34484ff0352 0x49e04182470b4e 0x6a60938563198d 0x308c40b8c8f0b11)) (q (w 0x172a28cc43d0b86 0x146c6f484b7209a 0x146e21e80350b86 0xadc6128ecf1bf9) (w 0x275485288f48b97 0xfdc2e586511016 0x171431c863717e2 0x12dc7c38bf30a36))) (q (q (w 0x12d40d486af0a32 0x35c093843d0d32 0x158c05682470106 0x1d0c52384be815b) (w 0x2b447940d79376 0x1b4443340ad895e 0x6a63ad8b18824f 0x211a1fbc71309a5)) (q (w 0x22a446c88951fd6 0x2b40418b7a8a33 0x158e4ae87a08a37 0x147c2f280ff1e7d) (w 0x22ec672890c81ff 0x258c41088ef20b2 0x2324260879f0f3a 0x60414880550a42))))) (q (q (q (q (w 0x15240fb8f3302ca 0x196c00d82b101fe 0xc342c48f210cb2 0x12dc01c800d0342) (w 0x146c0088083096a 0x91c12283830d4a 0xd3425480ad013a 0x2b42548011048e)) (q (w 0x916041869881ff 0x3fe12284af01fd 0x196c5ab8b9516dd 0x163c2c387c70cb2) (w 0x12dc79683f50036 0x1a7c1a98139096a 0x146c25480110106 0x2b435280ff006a))) (q (q (w 0xd361d783f4848b 0x307a28fd04d2119 0x3b9a2e5caa70e9e 0x234c452888f04d6) (w 0x222c6ff88728bcb 0xf2e1e589068beb 0x21c231acaa7183d 0x1d9c2fa863518a6)) (q (w 0x1282208c4110e9e 0x15421182950812 0x1e7425f84c1076a 0x23d432e8b8f1042) (w 0x10441858017172a 0x104658b85e50b2e 0x24841118cd30c69 0x9c204908d0796)))) (q (q (q (w 0x148447788a90886 0x60c3e388f10822 0x4d425a84b70b12 0x1a7c14183530702) (w 0xd428d809d0106 0x9142cb86a501fe 0x3fe05684a90022 0x2b9a122c7c916b9)) (q (w 0x3fc34c42838b32 0x40b207fc4af0106 0x20721e5c4a9013a 0x3040b185bd0b8a) (w 0x196432d8d750036 0x4bc2c785870b32 0xf2c771838307ea 0x27434f84b5048e))) (q (q (w 0x20c00880ff0d32 0xf2e28d84a9015a 0x10f45f9863d1809 0x104634f85a70702) (w 0x15244c38c8f0b79 0x225414b85ca8887 0xaa44788cdd1152 0x94110908d013a)) (q (w 0x58c0af85bd0bf6 0x3e1421c84b7032a 0x16240c18443200e 0x12d41a983cb0b2e) (w 0x146c4c184110706 0x20c00880ff0d3e 0x12a4056809d048e 0x288c4054083895e)))))))) (q (q (q (q (q (q (w 0x343c5bc40ad8c9e 0x1b84301907c81ff 0x125c31342219bee 0x1fdc2498b78848f) (w 0x45c0768710852f 0xe0e2288496822f 0xf2e2f588010c81 0x23da208c2c3109d)) (q (w 0x1c6c3cb44438106 0x146e2ff8e2a8943 0x26f22a4c751197d 0x169e16783310a4a) (w 0x1b2c1408d871a95 0x32fc41387450ea2 0x172e198835f151a 0x388c038821f0055))) (q (q (w 0x5c436345e58522 0x8f412083108bd7 0x3d0406145f584be 0x30e03882ef09e6) (w 0x18d625584ad0019 0x275455f827b0ff9 0xa1231bca031c9a 0x15e16a826900ae)) (q (w 0x18e60bb8193039d 0x242c47e894b1209 0x1b4623685448c7b 0x15ae2b580830add) (w 0xe541cb824b2155 0x15be66084c28497 0x3e242cc80b11f29 0x286a38dcd830336)))) (q (q (q (w 0xf1c265471f8b32 0x34ac037867b1a46 0x1d9e2cc86628e9b 0x28923d7ca711ee5) (w 0xcbc36a47c78662 0x2b4414382690d62 0x6a40bc7430ffa 0x3b6c47a48ff881e)) (q (w 0x23b459688f6921b 0x6b472a491791e2 0x15d431487ef0402 0xf541ec8926835b) (w 0x5c42eb8d0c87b3 0x24860cd89a29233 0x3a3249bc08f1fe9 0x1a9c63449598bb2))) (q (q (w 0x402401549718b3e 0x261e6648a4092e7 0x60c1518751105e 0x20447b835f0b12) (w 0x268e44a884711b2 0xb4c191852d0495 0x2eb4610809d1152 0x20bc1288a410dc6)) (q (w 0x232460587691042 0x236404088f706be 0xadc4d189bd908e 0x28b444a8b9d05de) (w 0x23d433389b910c6 0x2c5445a49a39b22 0xf0446149bf90a6 0x31146b28ff29447))))) (q (q (q (q (w 0x3e3401b8fa0944b 0x38cc44f4a3787ea 0x164427c89a2948f 0x22a4135870894a7) (w 0x8cc08b4ad3912a 0xc141cb90710dc6 0x1d743b4882f0606 0xc8c160826b15a6)) (q (w 0x218c44a88f51152 0xbbc56088f7144a 0x26f2529ca53013e 0x218c44a88f51006) (w 0x26f62c88a530616 0x26f45188c210c75 0x36ba4deca530616 0xd7c57f87a7105e))) (q (q (w 0x236447b889511ce 0x28c64de809d1842 0x2804826810517dd 0x1a9c708833f0d02) (w 0x2574784882e94a7 0x23241858ad39482 0x28c447b8847112a 0x2746108a53121a)) (q (w 0x331428349bd937a 0x17142e6875f11de 0x1b3652086cd105a 0x35342c481850b79) (w 0x19bc54785c511de 0x257425f4a3185a6 0x3264596c8c91607 0x243451888210f3a)))) (q (q (q (w 0x156a5abc59111ea 0x120c3a8837117b2 0x28c477b90891042 0x2dbe44a826b0586) (w 0x101c6cb84731269 0x22ec4ae800f080a 0xdc40c181871332 0xb0c3a887811a82)) (q (w 0x2254454826b108e 0x1b8c091824a86e3 0x20bc18282511056 0x14b41b8875d0ed2) (w 0x22a4135832316de 0xd7c5ab84ff013a 0x225446488f50586 0x188447b8863108e))) (q (q (w 0x16444de8d5f099a 0x1e0c71f84048497 0x25740078b2d0f3e 0x1334431884714ea) (w 0x364427485911abe 0x365a128c9bd0496 0xacc48643718f2e 0xace29080830d4a)) (q (w 0xacc12586a71ed1 0x28dc2c344078a42 0x101c27784e70956 0x131c149475d8b22) (w 0x1d76203875d0cba 0x1d7410e8e910b11 0x2e9c2c3475d8b22 0x16247488217043e)))))) (q (q (q (q (q (w 0x139c27785910956 0x131c14a4781880e 0x1d76203875d0f02 0x1d742c884a71345) (w 0x152c4c14407880e 0x1e0651d8aff0ebb 0x1eb43ab8a4d0545 0x24d604082c306be)) (q (w 0x22a44d1ccc90139 0x36dc4738ac915fe 0x23ba4dec08111ee 0x173413583030652) (w 0x207445485c50cda 0x1d6c4178a411346 0x23d44de874f0ea2 0x23dc6db88e706be))) (q (q (w 0x225442388d90102 0x23dc42388d9126a 0xbb45608591112a 0x2432194c4070c1e) (w 0x26e419484f31efa 0x101c1768ac10b22 0x139c257890c8653 0xbb44dc8ac10652)) (q (w 0x19d2194c591080e 0x1622024c7c30092 0x243470b84078342 0xca41718ac10b22) (w 0x28de2c88a1a903b 0x68423f4b578652 0x2d5c3f585910b12 0xca619482e3103a)))) (q (q (q (w 0x19de6bb8f150ced 0x22544238ac91151 0x239a5abc8d9103b 0x308444a88f50d9a) (w 0x2b8423f46cd91ee 0x11fe3f584cf07a2 0x14246d7831b1ad5 0x27543af882f0ce6)) (q (w 0x22a423f87a50f4e 0x23d446c88e71dee 0x12a461086cd11ee 0x16445608c4d0652) (w 0x11fe51b8cdb09ce 0x268c4de8cd305a5 0x23dc44a8c21126a 0x1b3647a88d9108e))) (q (q (w 0x1b345208c0b105d 0x23641af80810586 0x11fc44a88f7108e 0x31341948e9d09ce) (w 0x11fe2c88cdb1582 0x23dc4238bc11481 0x381c2ae8a688d9b 0x2a3c2e288ef1a9a)) (q (w 0x15762c883290cde 0x15403c89c50f85 0x1e743d38f2f09a2 0x22a4203855d1042) (w 0x23d444a88f71dee 0x313419484f90d9a 0x2b0423f859119b6 0x1134684455d899a))))) (q (q (w 0x1a44283866f1a5e 0x1cfc4f5882111ce 0x1e643ce809d135e 0x257477b84bf1152) (w 0x157418588f71192 0x1b361948c4d08fe 0x1e6451d8e3f099d 0x1b344698a23097e)) (w 0x1644194855d0616 0x2aecac108fe 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,224854557343762),(8,136904634491092),(9,14648246068981929533491),(15,1049465171914481850),(17,224855228514332),(24,222656339492894),(33,1540282755445907475),(36,64079857656638373778096279),(39,106663500800151),(43,11363739314099469885459),(58,116560313385109),(59,1144051209248342203),(65,2089179),(67,23576045938027306682605586),(68,873798943896707223),(70,65289927187889774153334920),(73,8486470648993630453907),(75,968373986047230103),(78,136903896236219),(83,767586904140746863177292742709),(86,8855491066420986871864),(87,8486488679886760657016),(90,1612350795918270511),(92,6288126397753543026389018359554098),(97,9187437914944326279304),(100,27505866598602031528951835),(105,3501636242490319922691048324254520553920438300),(107,1032469801194075025035036606485),(111,1044962120968954014),(112,1769956439092584476),(113,9408893422719886155930),(114,828761848514101269),(116,9335034398176925941915),(120,7017946483096804039786753329315858),(122,1441185969377509405),(127,940945655644488539371551129641),(139,351306061917151256),(142,1612349146651091011),(147,1080992564704550952),(149,130869688371029469389119510),(150,616558824954601489610138919048),(168,563012082740985903),(173,10994736877532027912235),(174,463903200903602217),(182,1387137825644060713),(188,101167217778846),(191,70124486750212318741995656),(194,819750801170038951),(198,88255385108873683681992741),(203,140204444623038),(204,64684910857752442342907963),(209,65304815943805186527097967172892475420),(212,1878035133433815066),(214,7464808181607999081008351624355868),(217,1333094629511577608),(218,628943061087708304366296563838),(220,231453372358676),(225,563009331009085466),(227,1711470125062791276),(228,7047228253789777281062),(229,14462756321575989264414),(239,37781809897339770271678492),(240,1531292598890307604),(242,846779545894019226),(246,1058459173606678686),(254,954852741670437013),(255,72544109421002686637588616),(257,11216124833512066236456),(262,128452353101016640017219620),(268,855786745417285800),(272,7890768497472515143843672756568092),(273,208922914275453),(274,7464768567526741948844504399462428),(276,1914091971288031279),(277,792373507637275007030577659936),(279,13134568215973757943826),(285,130870278536229392593797158),(287,127558852419759),(290,1896144098064400497),(291,911225422852347127172663181384),(293,5152356036371848761443419485020328),(296,5152348606313392389466151888158812),(301,111227816989079286699622452),(302,9445818463007429599405),(314,1878102211830980715),(321,1153058409308135593),(325,66526158290973),(331,1914144748181749801),(333,15238622950180235173911),(335,1396163716932083743),(340,102266796671027),(345,9408961006404466286685),(350,26297272802366881110859801),(351,8120623157),(356,207273646833789),(357,819747501359702073),(361,208919692550236),(378,74961259975859206752632996),(389,1121523314298626201),(390,1040445327000658083),(394,995399983804268701),(402,11363577187812761837597),(403,187473980727337),(404,1121528813870030941),(406,1387139475112828948),(411,208915598319661),(419,9445872506752915439803),(421,1080992565509857332),(422,963883583579685063),(424,1135037410910306460),(434,1765453939111059511),(435,62129588174898),(440,123322535169249473892745224),(441,122106156644342787438133278),(449,12545299226331972223048),(450,139650796044470),(451,131957302050973),(454,463908148705927209),(464,69953199424006443502169517456754024484),(467,1914070528260866115),(468,4685981960860928294960),(469,119860593516741),(484,8117540287063394943124),(485,1153054011530477741),(486,1121523864993988761),(487,76773504971112083230613572),(489,1540278906216013846),(491,1540300897388191817),(492,31132533399492327435911186),(496,8633932013241286017178),(504,127008023011494),(507,235851083202582),(508,70126184012817579273388168),(515,127558852468899),(516,138552223965370),(520,1116976278525124663),(521,127558852796623),(527,136904701239465),(528,72544109439018734414512264),(537,1657386792662163501),(541,932356736383549611),(545,1794174),(547,1616854396015837225),(549,1558297154224234522),(552,186922681638989),(558,1053937981793280162),(561,1139547611097129129),(564,121510263562434),(570,13577312604388126744624),(571,1477241706377764937),(575,9187564043225441697973),(588,831994842449396930543895257113),(591,128655343722617),(592,2760997),(593,100064081723451),(604,119861130461347),(621,574474001922724448592958316702),(623,14966522007),(625,9408879931715770310831),(635,208919289897068),(648,7932928714643200041113),(649,132506923262125),(652,117660227911832),(653,1630372891680661578),(655,75263786686757732990877842),(664,3431499767861028945948),(666,12483739711),(673,138553297944788),(675,102262970982492),(676,11474446839723655102517),(685,3505286745255513014302),(686,75264524642086875269152855),(687,66524212027445),(688,855784546662342809),(689,954873078340034610),(692,139652943790294),(693,122609909481630),(694,7342970121430263846237767754678306),(695,12544614731965438394405),(709,127558852329543),(722,382843905034723349),(723,4612095892726279979033),(732,102768066568079616644972597),(741,314474552304802688367904309289),(743,1486240109874995269),(751,1657393389933281325),(754,71636714043979869497786549),(757,414377899526103081),(760,69825297080375),(762,846779546162528424),(763,129205368479907),(775,1148554810351853737),(776,1612347497383321638),(781,33854018603831621241389086),(783,38085258972482823352860702),(789,16913350765),(790,911225422852347127722418962480),(793,4077244706686494667585091468992662),(794,1745058),(795,229256563875893),(796,70124486763725866201800840),(797,963872587053727838),(798,108208011521562439939194918),(804,3538994),(810,25233924151),(820,9445854494552153727129),(826,64079857656638373778096274),(827,1044962121505923272),(830,76473450488743443375235225),(834,873797844385079445),(842,14093884488297558556734),(846,103915929796773),(856,213859441066002),(857,563016481123008565),(858,216058464321554),(859,216059135492124),(860,218257487577106),(861,220456510832658),(862,161082882932754),(863,220457182003228),(864,224855362748446),(865,188574633656412),(866,572015983461122086),(867,50583239688228),(868,544987237797265430),(869,3547457),(871,1153058408100339881),(872,1067474622353146012),(873,8052849504285466541877236003528728),(874,213310356422684),(875,2878034374362090684444),(876,217708402933788),(877,220457316237342),(878,222656205258780),(879,125731753507048062728749078),(880,213860246470686),(881,210015244378174),(882,217708537167902),(883,129660762420795607546544150),(884,1932084926770348099),(885,508965585724809257),(887,3252501),(889,3187055),(890,1396215952123084838),(892,3449113),(893,3514649),(894,3547417),(895,3186971),(896,3219739),(899,3473458),(900,3448882),(901,3506226),(904,2877899259225504448536),(905,3514711),(907,3252517),(909,616566683636520779652487520409),(910,9371999958214516793416),(911,136904701305001),(912,3252519),(916,3449129),(917,3481897),(918,122608164495519),(919,3186987),(920,3219755),(923,3514715),(924,25692367157188799454658601),(927,3383643),(929,3416373),(930,3449141),(931,99135717629538678218235929),(933,3547445),(934,636377653938227529931797471385),(936,3449143),(939,3547447),(940,3383611),(941,3416379),(942,140204444622943),(943,3416411),(944,1860200505545285666),(945,16107577515),(946,1540314641283465271),(947,1153058409308160169),(949,59379332751380),(950,3219787),(951,3318091),(952,3318097),(953,1787965339641208866),(954,3252549),(955,9408681751889541669027),(956,1153061708111864023),(957,3252551),(960,124830999836216858365059097),(961,3481929),(962,3187019),(963,107605171330660042675683368),(965,195720317870121),(970,3800299527601094262825),(973,66526628192329),(974,3449173),(976,50583239688242),(977,1342104578082299938),(979,3449175),(981,15772237997),(983,9445872497955345768629),(984,169328750534697),(986,1121523314298650777),(989,140202632396983),(990,563009333223678005),(991,1121523315104096440),(992,140202632011931),(993,828761848514101396),(995,38388006738036870464552980),(996,3449189),(997,1148557009912471767),(1000,1144042963649085608),(1002,197370860912702),(1003,6491123774565774360724352868352029),(1005,3383659),(1006,3416427),(1008,3481963),(1009,138552223965364),(1010,195721459048525),(1011,37480832969676653955743772),(1012,51682885550130),(1013,959367887847751827),(1015,195720317820963),(1016,69827377897575),(1019,3481969),(1020,8855491114250145751124),(1021,1153058409979224233),(1022,3416114),(1023,1135039063264952522),(1024,129758144110765),(1025,100066833662009),(1026,128658296414319),(1027,65289853509026811628535944),(1030,207266331328604),(1031,1486237360290619461),(1035,1032464964789802275668993802260),(1036,72543371497183896128389232),(1038,1396218151281295447),(1039,1711499815500619836),(1044,3137905),(1045,1720477324451766366),(1053,819754098428944437),(1060,9298240003514221715480),(1061,3136275287742773370921),(1091,9297969753449839927404),(1110,108210667280679872017924143),(1151,128106460676233),(1158,138553096568925),(1161,8228211731660604350630),(1163,1720514711740268638),(1164,1896084170183450665),(1165,100066833408057),(1166,1761442),(1167,8120631346),(1168,1040449724912951465),(1169,4612172457770383482905),(1170,215509513912350),(1171,2877989338365145890834),(1172,31132717844420014532444178),(1173,28253282357),(1174,208915598770229),(1175,208915598811189),(1176,1720444884026351671),(1177,139104127639708),(1179,4381532852685511190742982399770760),(1180,11364230279586041364582),(1181,66526762426390),(1182,23892107372),(1183,3383607),(1184,76171477256712379035877500),(1185,3136257270044453732370),(1186,2804202360970796040210),(1187,210472778704296257388619669522),(1188,129758144454861),(1189,1612350796187099174),(1190,14094393464882962882654),(1191,129205301231772),(1192,1139541013624758459),(1193,139103053766828),(1194,28413151353713248679927833),(1195,229254349103124),(1196,213312839983132),(1197,1121528811856789657),(1198,14228717637),(1199,93695551328666912121307177),(1200,93694961032856553415655449),(1201,3481957),(1202,7248314418),(1203,140202162479263),(1204,186926976696405),(1205,3481959),(1206,2941239),(1207,98966247743509),(1208,9335174030109829669033),(1209,7527118359970660556956),(1210,3088741),(1211,140204713058526),(1212,140201558532283),(1213,140754468577483),(1214,195721459228740),(1215,1711554783766814749),(1216,846777897162809417),(1217,140204444623070),(1218,594281945629611461525507751996),(1219,1720514709927485495),(1220,103366240927781),(1221,1121523314097201315),(1222,1630365194897940522),(1223,129206173786275),(1224,12080996517),(1225,195718774595620),(1226,3383655),(1227,13355951675504417628234),(1228,1121523315238314150),(1229,1121496924677259414),(1230,15704498285),(1231,1396215952123617302),(1232,1540287703517159503),(1234,572015983461122098),(1235,3137879),(1236,1612476689999913039),(1237,3088753),(1238,66527836299334),(1239,3383679),(1240,76774611865835098239647836),(1241,69827109437495),(1242,4686017992406457630776),(1243,306277763701448740),(1244,1121523865061073065),(1245,3416405),(1247,76773652418940791448854583),(1248,382846104058011673),(1249,3514709),(1250,1040432131384615062),(1251,11584834533905645584426),(1252,25703686200),(1253,544986138151518264),(1254,495452589698654258),(1255,767599599042507517036168462398),(1256,1153058409375523017),(1257,1153058408234655928),(1258,3416445),(1259,3121529),(1260,563016480049299512),(1261,2531378),(1262,208915598639163),(1263,1121500773102297238),(1264,544996034964029478),(1265,1724940787072729136),(1266,1139515171880214682),(1267,572008833682415657),(1268,1720444884227965007),(1269,227057674674255),(1270,1612349146651041871),(1271,195721459277860),(1272,1121515067961417897),(1273,25703686199),(1274,544969643799281696),(1275,3449209),(1276,1153058409979502793),(1277,1153058407294886057),(1278,4464440851152175808532),(1279,2548009),(1280,139104396091548),(1281,3416421),(1282,572023680512278584),(1283,210015244394575),(1284,176475576115241),(1285,1153058408301519029),(1286,1153058409979633880),(1287,113262516822174),(1288,3137657),(1289,69827109437502),(1290,127558852731081),(1291,140754602877135),(1292,1148521271623344282),(1293,127558852468905),(1294,1612358493171146790),(1295,1612358493171146822),(1296,3121493),(1298,139650460467263),(1299,1144036913717919911),(1300,76473265944734366996922555),(1301,1720444883556876367),(1302,1121523865061089461),(1303,208915598811228),(1304,114856513193071553585061980),(1305,208915598811195),(1306,1612349146651091017),(1308,10920981438528873594905),(1309,3383639),(1310,3468402264857574424596),(1311,210562785665094),(1312,210015244501047),(1313,2924855),(1314,230905831366709),(1315,1135009372893061174),(1316,77380440014875341092094105),(1317,1153058408301502617),(1318,15571148839),(1319,1720477324451766382),(1320,66526628192324),(1321,9335174030107950358696),(1322,1040432681274597526),(1323,3448953),(1324,69827109306430),(1325,3407993),(1326,3121273),(1327,66526158290964),(1328,210018935758942),(1329,66526158331940),(1330,25233924149),(1331,132506654941350),(1332,1044962120633270430),(1333,3383346),(1334,3121202),(1335,563009333223718962),(1336,15906611389),(1337,136903761928278),(1338,136903760986184),(1339,127558852731087),(1340,1396242340805787816),(1341,70126220762173494508462216),(1342,1153060609002741948),(1343,59377587757097),(1344,32342123319906909152313362),(1345,104576031423286146071224363),(1346,59379802611785),(1347,196271215050844),(1348,68727060791364),(1349,11364149214792748564530),(1350,208915598639157),(1351,208915598762076),(1352,1540287703718486089),(1353,59379332710420),(1354,195720318197833),(1355,1531274456545533977),(1356,206716306628633),(1357,23892697253),(1358,1387175209643450404),(1359,1531270607113986073),(1360,1720444883825385527),(1361,1711499812279394396),(1362,896368328881499156793367478314),(1363,98967321255991),(1364,72846488539933673122005160),(1365,188029843726358),(1366,1441185969377484837),(1367,693268487515769358554996326420),(1368,195720653922372),(1369,230905965559870),(1370,38387453335714659312222246),(1371,4685968421471253839910),(1372,1148554810351902895),(1373,101167217803325),(1374,1396215944002863142),(1375,208915598762044),(1376,1139547611097522360),(1377,195720318197837),(1378,195720251088973),(1379,1612345296145539113),(1380,1396163717200535577),(1381,195721458982985),(1382,1612358492768493606),(1383,1121499673590669476),(1384,27984830499),(1385,64080447709213665977344055),(1386,1612358492768493638),(1387,7248166948),(1388,25233924121),(1389,1148557009375559900),(1390,1148557009375559868),(1391,66527701696548),(1393,127006882062499),(1394,8121057316),(1395,1153058409375244457),(1396,1121496923871953046),(1397,17181958239),(1398,103366643802266),(1399,1720444884228071518),(1400,45942649525101666886934581),(1401,140754467790941),(1402,11364045560524539576356),(1403,186923151433801),(1404,1657386792662171689),(1405,227055460081686),(1406,314464578630037007611051024409),(1407,1540282755446136857),(1408,207265190289481),(1409,1531340434961039445),(1410,544986138151419924),(1411,66526292525078),(1412,10920981429183024775176),(1413,195717633581097),(1414,11363464596172608708628),(1415,15385413319319393894485),(1416,3468402264857574424644),(1417,3800452668132514504777),(1418,423386197688508441),(1419,138554573144173),(1420,1414164371814653978),(1421,1612349146650828835),(1422,544986138151395353),(1423,25692367161692399082029097),(1424,3449191),(1425,3137895),(1426,25568927797),(1427,495452587550982185),(1428,111230030895670032574824550),(1429,1121523864994128056),(1430,186931205439580),(1431,69827109437534),(1432,1153058408234393753),(1433,195720317935657),(1434,140754467790909),(1435,9445818463005818871979),(1436,1612350796187099206),(1437,11363464596172608782377),(1438,9187446923243293974664),(1439,68727597662261),(1440,563016481123303480),(1441,4686036005155968368732),(1442,4686036005155095937084),(1443,65289853400927223680278664),(1444,563012083210747952),(1445,14056689230934203318308),(1446,563016481458847800),(1447,1711436584052023349),(1448,1053912138705846327),(1449,1711436585461702748),(1450,4685954936513512529990),(1451,1396233544712765592),(1452,140754468831293),(1453,4685981958111276752969),(1454,1603410122285318257),(1455,210015244632123),(1456,101167351193639),(1457,127558852354211),(1458,4685981958111276613694),(1459,188573156950054),(1460,1477227412391010374),(1461,1603350194404630601),(1462,1657393389933281360),(1464,210569832153175),(1465,188574767890526),(1466,4612194984015327567940),(1467,563012082002993225),(1468,1657386792527724585),(1469,140204713124062),(1470,195720653414436),(1471,495455339551440964),(1472,1135036311398727836),(1473,9445881501855595847854),(1474,9445881501855595815086),(1475,1396172513293557801),(1476,59379332751410),(1477,9445818460806661603504),(1478,102266795630643),(1479,14020606488585171869788),(1480,140201558532279),(1481,50583239729188),(1483,1135007170179334207),(1484,140202699579566),(1485,2547762),(1486,1148554810352271576),(1487,842274297670394025),(1488,112712626946228),(1489,1540282755446349903),(1490,139103053717676),(1492,84632186827289051451801620),(1493,1720444882482872351),(1495,1040435979809480854),(1496,1040435979876753577),(1497,896346271261645517826315632747),(1498,1080980467190964308),(1499,55617340003330373889319048),(1501,1058450378654703779),(1502,1720444883825385566),(1503,4686036004055584063548),(1504,1724930340168327193),(1505,9371846771499246272599),(1506,855787295844130979),(1508,1153058407294771353),(1509,1153058408100077721),(1510,16107151469),(1511,1053958868621434964),(1512,1058450378654703791),(1513,3121495),(1514,1711436585461702709),(1515,1540300897656692806),(1517,1711436584051974173),(1518,1067481766225600674),(1519,129758144356557),(1520,1139539911093215405),(1521,132507057873052),(1522,140202632241327),(1523,995399983871516829),(1524,563016481123041336),(1525,15532428756830967447588),(1530,1121500773102297254),(1531,9445818460807802511536),(1532,4685981961960506769449),(1533,127008023109798),(1534,1121513418693976233),(1535,900788652534890581),(1536,210015244501051),(1537,14094370921041806483550),(1538,9298240006267497734348),(1539,8633891473697612832933),(1540,12618617908535617052694),(1541,1042415639298615449267208642582),(1542,132506654941382),(1543,1058468521871622306),(1545,1085496715363246236),(1546,127006881996963),(1547,1058450378587398298),(1548,11806479191216354689072),(1549,11806479189566885912624),(1550,8560293671679284551816),(1551,11437260581316170539046),(1552,139652608213087),(1555,8458710629300250970653815149707285),(1556,1603413424444440776),(1557,186923084324941),(1558,3959857193),(1559,3137586),(1560,228706942173243),(1561,195720250761257),(1562,1153058409375260825),(1563,155585324793874),(1564,27984879669),(1565,4169428064409286533161),(1566,136902687924377),(1567,1153058407294886041),(1568,136905372803174),(1569,1153058409308414153),(1571,563016481458552885),(1572,1153058408234410137),(1573,1153058408100192409),(1574,1148554810352263352),(1575,66524413337641),(1576,38386272807148185243189276),(1578,176480139984955),(1579,995415378645057725),(1580,32039412254177979615510556),(1581,1657386792661942313),(1583,968378385838825625),(1584,127558852665539),(1586,13577312604388932247593),(1587,1153060609002479789),(1588,1153058409375523029),(1589,1720444882952609823),(1590,27985920180),(1591,131956831412335),(1592,11274772533),(1593,3088434),(1595,12080971835),(1596,1153060608599883932),(1597,1630363545428926506),(1599,89463204128345290686382105),(1600,11363577186163293044765),(1601,12483723385),(1602,1153058409308299417),(1603,1603340846676647972),(1604,4464526443736432287763),(1605,108209781791902498289950756),(1606,1040449724778659998),(1607,102266125508775),(1608,131957099847791),(1609,128651384184935),(1610,131957100691567),(1612,132506655056073),(1613,77380587588830132409155764),(1614,10330559518033947336712),(1615,9372026982009962094644),(1616,69825901289551),(1617,188023938146383),(1618,508965588677738546),(1619,107606942218111462039527452),(1620,1540282755445858323),(1621,68727060529188),(1622,23891517517),(1623,191869879681052),(1624,38388006868658304236109877),(1625,1769983380348567580),(1626,4686035991408851460121),(1627,114912791191752),(1628,28253265955),(1629,208915598368813),(1630,195721458720809),(1631,15495837047792337354805),(1633,616563659809352239834249511062),(1636,17047396447),(1637,11806488226453155913769),(1638,136904701567177),(1639,1612380484343308391),(1640,7969822189045649948808),(1642,1121515067961434281),(1643,881445951957044213214049804316),(1644,1612349146650714147),(1645,1121528813870317752),(1647,7017946483097062294205434597572642),(1648,2988723862498156314652),(1649,1720444884228071486),(1651,1720444884227596335),(1652,1720444884227678255),(1654,756688304107593752),(1655,572019282264440900),(1656,1747441190875791432),(1657,810731503931039796),(1658,1896072074280755273),(1659,117661368910023),(1660,1715923141249425482),(1661,1720444884026613839),(1662,1720444883556851791),(1663,11363464596172608577555),(1664,117579473290159948114051094),(1665,1765463285496799278),(1666,100065961246871),(1667,1148521271623344298),(1668,940872817863730640681400000556),(1669,616558823995375301376735379605),(1672,11806479187917081387033),(1673,131956228104398),(1674,572019282264227881),(1675,1657386792662171695),(1676,8744810636617775857818),(1677,1342104577746755623),(1678,4464621033075992297528),(1679,1121514518205505689),(1680,574473699433001613256558190728),(1681,139101912670389),(1682,31133049908326391303356434),(1683,14131160825849181306930),(1684,959370087072440473),(1685,1121513417821560985),(1686,195720653479981),(1688,14966595740),(1689,3136257265096450080786),(1691,1121515067961442473),(1692,7896062248093343768728),(1693,139104396075210),(1694,7969822187946138304648),(1695,1720444882751512631),(1696,1396218151280508966),(1697,10920981429183024775204),(1698,1153058408301404313),(1699,1153058408234295449),(1700,108207494967681382668419178),(1701,11437553313642615029798),(1702,129758144192687),(1703,115463853326510728799469615),(1704,1387139475112869933),(1705,68727597793340),(1706,208915598770235),(1707,33618507613225018087701479953782101196122192330780),(1708,11476992165),(1709,12545227168736659046429),(1710,17113538623),(1711,1121523864993964185),(1712,544996034964021289),(1713,68727597662268),(1715,1144030867007455301),(1716,463922444504735794),(1718,104579020214661951943041087),(1719,856739739850376759401481732117),(1720,27985420365),(1721,1751970081485447198),(1722,75264229494189392565485730),(1724,230905831194677),(1725,4612100382582146244628),(1726,113812272791734),(1727,115457101651563058035015710),(1728,1121528812796190873),(1729,1121523315305283753),(1730,12765709898993914953754),(1732,14130777986337360748585),(1733,1116991671687782437),(1734,8707921675158453280930),(1735,1612349146651156559),(1737,1711436583985127484),(1738,1139513522209980564),(1740,27984846867),(1741,1441184869865873447),(1742,139654890127590),(1743,27984830483),(1744,176480005750843),(1745,4612172441276031369264),(1746,8486331036854419472534),(1747,140202632241335),(1748,131954214576300),(1749,210015244001311),(1750,1135043461243666541),(1751,1720444882751512638),(1752,1711436583582212125),(1753,37782953672049479398031388),(1754,140754602647735),(1755,1540300897656692758),(1756,195717969240100),(1757,1720444883825385534),(1758,132506654793897),(1759,1121514518205628585),(1760,1720444882751307807),(1761,1711436583984922653),(1762,1333096279047479334),(1763,1540281106178498585),(1764,104465886920727),(1765,138554573168797),(1766,117658147291287),(1767,25502392365),(1768,968378385838825631),(1769,84628017358724685541613588),(1770,1387139475112747028),(1771,107598382784731776127565842),(1772,2804202359321729925138),(1773,103373488145576027773673492),(1774,3992318001811002084079546990054010034137038866),(1775,7158165462447820128407),(1776,115464222261395501860978719),(1777,1720444884026581023),(1778,9187325324954648723604),(1779,8154442768665032343698),(1780,102266259726501),(1781,11363577188362450542617),(1782,131954080358574),(1783,1761493),(1784,991282),(1785,1720444884026613847),(1786,130305551278274),(1787,4169315483214023999516),(1788,954864288220348568),(1789,8855491124149307170868),(1791,1396149973036736550),(1792,3800452665382795665461),(1793,8043739782374401204373),(1794,544997684500004920),(1796,14463967798669093511201),(1797,127558852403369),(1798,28253388836),(1799,1153060608600146101),(1800,1153060609002799291),(1801,1153060604975882388),(1803,1794210),(1804,136901614280841),(1805,227055460081734),(1806,1121523315305259177),(1807,1067465274222354596),(1808,112162871140533),(1810,1062978718233223331),(1811,954870333856481429),(1812,1950092727538876464),(1813,1630365194897940554),(1814,1139515171880214698),(1815,8634031051746929598548),(1816,1153058409979240617),(1818,23576045938032805247467550),(1819,129758144291011),(1820,138551149666396),(1821,103371644043204984465768502),(1822,1860056472676393039),(1823,15571148871),(1824,572007186294095922),(1825,3210012722792375926809),(1826,1860043277261791305),(1827,1711436585126027341),(1829,14646948997100780822546),(1830,195721459228708),(1831,77380440014875343441166504),(1832,208924122234972),(1833,8120729636),(1834,22971509232241996432949276),(1836,1441211808303480877),(1838,66528037658660),(1839,11806997163447685677088),(1840,8670879544034477834402),(1841,56628808704041),(1842,1657386792527847503),(1843,9335043405377388781716),(1844,7932946727941862293656),(1845,210015244574767),(1846,1540300897387798553),(1847,93090424327065744601022489),(1848,1720444884227645487),(1849,911225422852338103480599773232),(1850,68726724927529),(1852,1121523865061089433),(1853,116561655308396),(1854,208915598581789),(1855,14094852773211955453983),(1856,109411845445267746416468059),(1857,1697925783156621341),(1858,1153060609002922204),(1859,572019282264178729),(1860,572017632728301606),(1861,1144014372185448551),(1863,25233924137),(1864,94569275646117),(1865,101167216959525),(1866,14021128878653820608619),(1867,6641602579141110317219),(1868,210015244501023),(1869,572017632124321842),(1871,4685981958111276548134),(1872,8121057348),(1873,1720571878760570927),(1874,11437233557519181594646),(1875,7822248249101296885912),(1876,855785096552456355),(1877,25570001076),(1878,959370086870974617),(1879,103912238424172),(1880,129758144192675),(1881,1139540462862295221),(1882,102266662002801),(1883,1396185707164639270),(1884,1711436585125765173),(1885,195724143403081),(1886,959366237774971033),(1888,77380439978820155726954648),(1889,569516497928940579173858312344),(1890,968374537346662553),(1891,1148520721666203814),(1892,10920801280799883427865),(1893,11437553315291949621286),(1894,195720250826797),(1896,140754602614959),(1897,918837140468695077),(1899,25703145525),(1901,119860995530845),(1902,1148518522038804630),(1903,1860086713742245926),(1904,1053964920901877919),(1905,860289795624386711),(1906,100066832883765),(1907,68726725247026),(1908,1657386792662163497),(1909,1067456478129332397),(1910,1121499123834806441),(1912,1039940361358835907571605143644),(1913,1144042960427745383),(1914,229256563884091),(1916,572025879401316411),(1917,127558852468911),(1918,572025879535648827),(1920,10404224894390134603803),(1921,97318457401512),(1922,4686036006805235523625),(1923,14027415752),(1925,70730056464659653896028246),(1926,1477242805352472646),(1927,11806479219254102523949),(1928,229256563925051),(1929,8120655927),(1930,127558852665547),(1931,631420149132809441467375648930),(1932,837768495126519860),(1933,963877533245440151),(1934,7896107292886314451095),(1935,8560329695528098390185),(1936,136904701190310),(1937,119860459299015),(1938,9445872505651323117724),(1939,16108044397),(1940,860289794953273506),(1941,7822320306141618995252),(1943,186931204554772),(1944,139103992889500),(1946,1135028614817333413),(1947,126456052383783),(1948,1144046258962169919),(1949,1121523313560445097),(1953,50583239729202),(1954,1044962121036144806),(1956,8080628768573138313368),(1957,945824577541351404649922805790),(1958,963862687354896441),(1959,1540357530760839262),(1960,115461787800176897257627742),(1961,1744982),(1962,1148557009375371451),(1965,1139539913106489517),(1966,264946674347497482404600463388),(1967,139101912670395),(1968,959370086870974621),(1969,69823694150352510267965598),(1970,65893504672012992762839186),(1971,1139510223138218132),(1972,1153060609002799285),(1973,1121499673456353443),(1974,1053959968133062742),(1975,140202632208559),(1976,12544632748019657965653),(1977,1153060608667197621),(1978,1148554810352115913),(1979,1153060609002741941),(1980,1139539913106489500),(1981,100065759666233),(1982,127558852763817),(1983,1121513418693992617),(1984,136901614297225),(1985,18740564065546316900859940),(1987,129206173778087),(1988,1040432681274646678),(1990,963885232645791938),(1991,92370051023005),(1993,136903896236201),(1994,72544109294885952004866184),(1995,4612194985665668538409),(1996,1040435979809628329),(1997,1121523864993865881),(1998,1040449724174753942),(1999,70730646904592900950057044),(2000,9445818460806795608232),(2001,113262516986039),(2002,8523364145387923792055),(2003,1040445326866325670),(2006,1607847196761088041),(2007,508967238213476393),(2008,614076899398386931573699428514),(2009,1148557009375371445),(2011,11806461204855593074729),(2012,68727597834293),(2013,1612347497383321641),(2014,1144019320927740062),(2015,102815747006615),(2017,116558635663509),(2018,1531274456545533981),(2019,139654084771951),(2020,231455587131428),(2021,954862088324022309),(2022,76170997456718877999669412),(2023,8855473093253559672903),(2024,103371644043211582743494740),(2025,69520614136210963471056981),(2026,1153058409375260853),(2027,76775645036653097337471014),(2029,9150666023437828227180),(2030,1121499673456353444),(2031,1139540462862434485),(2032,7748766872050261587590893558546460),(2033,106663500767381),(2035,25569361988),(2036,1697995610467500124),(2038,1711496509650772060),(2039,1612358492499599401),(2042,534854176828936405283429826696),(2044,93700237423229859704143944),(2045,206720401080441),(2046,9372026982010365313192),(2047,1135009372759720060),(2048,69823362217059869948887186),(2049,1040435979876753583),(2050,139651869827258),(2052,846777897163530409),(2053,1062978718501658782),(2054,131957301846222),(2055,13208377722364716572713),(2056,986394983572717723),(2058,846776247090618516),(2059,1720503715952541823),(2060,126452360945775),(2061,1720507014486941758),(2062,12080046131),(2064,1612406321725628489),(2065,14130777976444977340457),(2067,12483289151),(2068,968380584794800279),(2069,959373385405841557),(2072,103371643980144688172294198),(2073,13208949749344904855720),(2074,72543740463603764132643014),(2075,508965585456373801),(2077,918837140468826260),(2078,1139547611097014425),(2080,74960116246193741512245396),(2083,12483723432),(2084,824258248618221716),(2085,824258248953856148),(2086,121508182917277),(2087,208922913775708),(2089,208924121595996),(2090,9298276034512142925892),(2091,1080992568865448047),(2093,1135006073419169829),(2094,1148554810352017561),(2095,195721190613069),(2096,226511610380409),(2100,1531340433619353668),(2101,62266837902638546922160274),(2102,103371644043195086847918174),(2103,846777347407683748),(2107,1035930177400258623),(2109,1080966177231274096),(2110,13577366650333441122352),(2111,11073953900),(2112,1720503715952058462),(2113,927842140230459543),(2114,102266662002749),(2115,1711470125062791260),(2118,75263454537274165730443410),(2120,563012083210747945),(2122,12483723315),(2124,8633923006041897058458),(2126,8388976681),(2130,208919692550252),(2131,4464494909192990515237),(2132,886435798775101760640390258740),(2134,11585118262331840045098),(2138,38387564223372725196677199),(2140,14094267337698205089876),(2141,92369178271801),(2143,104465954168871),(2144,1612358492499927119),(2149,124824395077579680092799004),(2154,1058448727910678691)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2441063 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x336c2c884d70b0d 0x15762ae88d90d9b 0x313404e86cd1841 0x2cb249ac55d08fe) (w 0x26f661089a389d2 0x20724d1c79d1345 0x12fc4ae830b1e92 0x1d444de89a311b2)) (q (w 0x232416988210f3a 0xc8407042d391ea 0x268e0ec830281c3 0x11fc2ae893505a5) (w 0xca466d8c4d1582 0x206c4d7882a85a7 0x15763a8881c88ff 0x28c440d89af130d))) (q (q (w 0x92c1948591112a 0xbb4171866b0d12 0x25744be424b85a6 0x1de4634893591de) (w 0x1f243c088d914e6 0x1a945ce88211036 0x23dc44a88471462 0xb8c19485910496)) (q (w 0x92e16982ef05da 0x14243c0c47b085d 0x261e000803f1b0a 0x1ff24dec0410ff9) (w 0x1bc44de806304fa 0x82c07c84570d7e 0x26ec6c9866f097e 0x25d472640f993aa)))) (q (q (q (w 0x26fc47249758ca6 0x368460d49bd9142 0x317c0978178937f 0x2320bcc2ef167a) (w 0x139c17780c300de 0xca41718250811b 0x309c346425185a6 0x17426043298776)) (q (w 0x28c61c386d09447 0x73251bced71481 0x1aaa4c8c9910ec6 0xb4a560c6670b3e) (w 0x2b043324ae185da 0x940f48f309583 0xae413187c6967b 0x153c5ad47c786be))) (q (q (w 0x36dc2a78b7296b7 0x1fc0d486de96df 0x3340a183570aa2 0xd5e2f689488353) (w 0x32fa36fc1450455 0x86c130494985a2 0x14b42e9866e8437 0x2be4300822096e7)) (q (w 0x2afc54780fd0b8e 0x2e561a286808443 0x23c0e288ff09c9 0x357c27681791d8a) (w 0x23fe60e8420838b 0xcc09a81f51c59 0x1c42f68d1901ce 0x402414885e500d6))))) (q (q (q (q (w 0x1ae19f82ed1ed6 0x1c45d3cf651c59 0xa3c14887eb1ab2 0x6e441747eb867e) (w 0xc5c1bb80e68373 0x16ea5d6c33f1c5a 0x2ee60fa8933086e 0x5840068d591dda)) (q (w 0x19c5d682110056 0x1b41478d29013a 0x2eb619f82ef0522 0x2e9a5e3c6a111ed) (w 0xe2c1894ba7867e 0x35625ecc0e715da 0xcc5dc4bed9b06 0xac3508bad17b2))) (q (q (w 0x2e9c0b0800d0422 0xa3c694809d00da 0xcfc177829100ce 0x1a042368682975b) (w 0x2e9c108802b175a 0xa4404e806d00ce 0xcfc1778d29051e 0x43c0b08de480cf)) (q (w 0x8545d2802b0a3e 0x1a04341846d1bce 0x43c6f24bad867e 0x12c7094bb9804a) (w 0x2ee463c802b1a32 0x1a04341846d000e 0x14e403b4bd9867e 0x2f645d6808317df)))) (q (q (q (w 0x37925d6c33f0d06 0x5841088bb900e6 0x132414a451f8a3e 0x379c28f8ba50422) (w 0x1a84033833f17de 0x12a45d3451f975a 0x147c7598025042a 0x380c6fa84ca97b3)) (q (w 0x129c25485891a42 0x3ef401b900d0956 0x386432d865d0716 0x2fbe18b813505c6) (w 0x2fbc14884a91c05 0xcfc7168317026a 0x147c75986a70d42 0x90c0e84bef975a))) (q (q (w 0x5846ac85ed03ea 0x13bc14785e50032 0x19c19f865d0cb2 0x1d8e5d686a70ec6) (w 0x2f746f280711265 0x2fc619f824302c6 0x24cc2f680710791 0x28b42c487d08793)) (q (w 0x12a403587eb0cb6 0x2eb475986a10792 0x1fac32d84228793 0x119c254806b002e) (w 0x1ae5d6806708d6 0x17e403881f11bc9 0x2fc41e4806b0056 0x1a9c19f8bef0ec6)))))) (q (q (q (q (q (w 0x2f6428f8eb3175a 0x170c01b844080d7 0x4d401383870716 0x38b418b8ba70016) (w 0xcfc10f8d5902fa 0x20bc3d38f4e8793 0x6d46108f5108d7 0x3425883ad07f2)) (q (w 0x2bb40f881a50b12 0x42347e18387062e 0x196c32e83c9052a 0xcfc17682e31c32) (w 0x3acc35386a100ce 0x2eb4035809d0a3e 0x22545e089168793 0xfe646c8c21108e))) (q (q (w 0xfe23b1cbed0962 0x196425883b10b0e 0x23c21fcc09d0ec6 0x23b461088f71d3e) (w 0x12c468581830336 0x35641a9800d07f2 0xe1c18b831303e2 0xa3c14880731f86)) (q (w 0x3acc035809d0792 0x1a84033833f0a3e 0x6c2033cbad0d4e 0x1da035c25705ae) (w 0x1ce5d686a10952 0x399a1e4c2e30521 0x379401480250a8a 0x1cc0338007067e)))) (q (q (q (w 0xfe61e0883e80e7 0x1ce033804d00e5 0x1ca28fc0370715 0x3d9a033c067095a) (w 0x1a6a039cba50992 0x38bc46744ad9afa 0x1d8e2a78b548993 0x1a423e8c59918e1)) (q (w 0xe23f5c68d0472 0x2d561bf83811e3e 0x28fe2a78a3f1b5d 0x2e9e6d789a71b6d) (w 0x6925d6c2e118bd 0x27044634bc18b2a 0x210e421885f1172 0x2e3413b8d271055))) (q (q (w 0x30325c6c6891842 0x149446a4bd987d6 0x190c22d85ba97db 0x129c27e4bef8bd2) (w 0x17fc48544fd8996 0x2fce10f85fa97e3 0x30462308f230b0d 0x5f260dc0371cc1)) (q (w 0xdac3474c1d843e 0x7c418b436b8c32 0x4e40d38bf49847 0x30961718da50066) (w 0x22d2510ca2103c1 0x2404450886f170e 0x21d45488878984f 0x27462d189d0988b))))) (q (q (q (q (w 0x26543478b610b01 0x23b43cc8605135e 0xb9c4788767165a 0x30844e885211c62) (w 0x3c844764b61813a 0x1a3c6ff86050306 0x314e1af89af127e 0x158e44a82630ac5)) (q (w 0x19c290887d16c2 0x2742a18c2113a2 0x23242a5869911ee 0x317626c82ae96c3) (w 0x285c631c9790d35 0x31a456988f698d3 0x23245b0852113a2 0x236457e884695a7))) (q (q (w 0x27447b88e710fa 0x23644aa884695fb 0x11a420e495590fa 0x123c2448c610382) (w 0xdec01c8fa70d32 0x13e457e869b06fa 0x1d9c33082f115a6 0x150c03385210b32)) (q (w 0x329a0e0c8c9013a 0x35a234ca031376 0x255206bc5c516b2 0x2742a180670a42) (w 0x3d0a569c8c916c2 0x274443e88bb04c6 0x150c033852115a6 0x22ea569c8c9013a)))) (q (q (q (w 0x2bf647688d91626 0x26ec23480d70981 0x2f246a38afc81af 0x2d8429081c115a6) (w 0x2c4c47641c19192 0xb9c234c8bb0ece 0x148444a88d913f6 0x2b4e0e088c916c2)) (q (w 0x26bc62e8379122d 0x2c0c3b386650f32 0x2d84290889505ce 0x2b4c46489d10382) (w 0x118c2b1887c8383 0x11a22b1c8c913a2 0x23644aa82f11792 0x118c2b188c9112a))) (q (q (w 0x19c2908b610382 0x39020e0c09d0a86 0x236447b826306be 0x1a84231c8e7112a) (w 0x11a604e85430382 0x23622b1c6051be5 0x2b4e61088ed1786 0x23c238dc2f10e35)) (q (w 0x2742a181c10d4e 0x3bb461e871b15a6 0x70435086a708d2 0xe2a234c09d0a86) (w 0xe2e18b8311026a 0x150c033846910f9 0x1c7c48b4469813a 0x211c54b8799135e))))))) (q (q (q (q (q (q (w 0x21f44648c2108c6 0x1a9c033852108d2 0x2742a181c10d42 0x264c13f84c488c7) (w 0x11a63e4879d0e12 0xd4c1af8c5f1129 0x1814234882f0d1e 0x22ec6c1895d11da)) (q (w 0x23c41788d1f09da 0x64c4c8446991ee 0x12c4259800d1bce 0x314c44a82e7013a) (w 0xfec00c84c10f32 0x23dc478867b00ce 0x118c234884700be 0x150c0e086a70d42))) (q (q (w 0x13164648521013a 0x1a3c3028ccd11d9 0x29d466a889506be 0x23dc47884cd1176) (w 0x1a9c3508463098a 0x6e404e85430382 0x2324234884700be 0x70435086a70a42)) (q (w 0x21f4231809d0a86 0x6e604e854300ce 0x287c13483d50d71 0x149c47b8e550db2) (w 0x3bac5ca41c182aa 0x22541358f4287ab 0x2cb2234c8a908c7 0x15dc2ed85d90382)))) (q (q (q (w 0x12ec4ae88bb0ae6 0x2c843ce87c90356 0x22b40c841c18e12 0x56472a826304f2) (w 0x21f403388a8898b 0x6b22a1c26904e6 0x13120d6cd2d0bb6 0x1c842bb8e5504f6)) (q (w 0x149c0d686d91a66 0x1e8a0d6c1590a46 0x171c1d4898d1506 0x1ae43998789085e) (w 0x1424283804708f2 0x564416875f0fba 0x181450f87090d1a 0xeec1e18b21143a))) (q (q (w 0xea61718f48808f 0x3d7c353853f1c21 0x1c6e1988e6e898b 0x3f0a390c9c11191) (w 0x122c2e14917894e 0x159450b865d09ca 0xe2c09a8d050072 0x247232ec311062e)) (q (w 0x1976171865d03e2 0xa446ac8917062d 0x110232ec65d051e 0x245e2de85c308c2) (w 0x7bc53ac4b1095e 0x307a32ec65d006e 0x257a541c26b1736 0x290e1318b331486))))) (q (q (q (q (w 0x2b4e35a83b90d6d 0x189a28fc0350a3d 0x19ba303c60713da 0x3f469949ed99f2) (w 0x37542b88057050e 0x176c52f805f05aa 0x2a64405874300be 0x3b1451381c480af)) (q (w 0x205a0e2c2e918be 0x15dc19684570776 0x5c450187431666 0x1b4c69942d5859a) (w 0xcbc69946d38db2 0xa146ea828704d2 0xf40324817865a 0x1aaa01ec0a90156))) (q (q (w 0x2a633386650b3a 0xe2055c3f70e15 0x191a1fbc48f0276 0x16647cd4a279f1a) (w 0x2a66350869a94bf 0x1512034c0690019 0xb841484afd8106 0x315c340406d80da)) (q (w 0xd404b4b038cfe 0x25e47f842109ca 0x108650b8ed11709 0x1b4634186d10d01) (w 0x21025acc54f1801 0x1fac04343f987f2 0xc42aa85ce96c3 0x11ec0ee87350ede)))) (q (q (q (w 0x16bc0d58b5c88f7 0x171c57c87f50f92 0x21c42a78b148edf 0x20e443d887310f2) (w 0x119431f48739112 0x974015463f8d4e 0x19fc34081110c7e 0x2cec42b425d8d4e)) (q (w 0xda434a463f90e2 0x1a5625c8bb886d3 0x2cee38589c31659 0x1f141e0893f1ff1) (w 0x2e167cf85750d8e 0x2e1445a826b1141 0x13a459d904d02ce 0x2e1629082510d2a))) (q (q (w 0x1fec5c287cb0d29 0x28042e282e300ce 0x2e944a985e714e2 0x1984331825d0be6) (w 0x289c2c346958d4e 0x289c1d88586944f 0x289e33084ed190a 0x2e1645d8b891191)) (q (w 0x1a9c3318a2705e5 0x29fc4544a278d2a 0x162253fc87d10c6 0x29fa5cac313054a) (w 0x2440064a7f8b8a 0x2e5434a8a7e8123 0x4143538663144e 0x289e12e8a711402)))))) (q (q (q (q (q (w 0x218c45d8721108d 0xc9c2dc472190fa 0x2112193c88910de 0x3494736811f0a12) (w 0x9a446c84cf09a2 0x1cfc5358fef04ce 0x2ccc3e289951476 0xc9c47688631842)) (q (w 0x30d439084e910fa 0x2e944a985210b8a 0x1a5435386610be6 0x13d4179432784ba) (w 0x16e635386610cc6 0x3a6c3d083c10e39 0x3e7c44a826306be 0x13b461089b11e56))) (q (q (w 0x171419385b91d82 0x17cc5d289530a42 0x289c34a86a70cc2 0x25da2dcc25d0bce) (w 0x16e45c5871d97ee 0xe0434d48458d4e 0x15ac4c149b185e6 0x211482e89b1144f)) (q (w 0x198c2dc87cb0e3a 0x1a622dcc6950d4e 0x2a2a422c69b027a 0x289a3a5c6490e96) (w 0x1f2c38e89b1908a 0x2e344de471d8d4e 0x2cea439cc2110e6 0xaa438e887309d2)))) (q (q (q (w 0x16e481e81b905ce 0x1a9c33186610d2a 0x17cc5d289530a42 0xaa459d45b984ba) (w 0x1c7629081b905ce 0x97c179823f064d 0x198c2dc825d0be6 0x1a9c33084ed0d2a)) (q (w 0x9742f98ba50e3a 0x1a9c34a866313f2 0x8f418a9046847f 0x2804128825f0482) (w 0x9742f98ba50b72 0xaa2193c3270e3b 0x13d442d45f58bea 0x1e841e08b33106e))) (q (q (w 0x270c3838963152e 0x3f2c2ba47a18e16 0x1e8638389630f42 0x20de3fe87d32152) (w 0x198441b87a11111 0xc9c34a85210bea 0x29c42e286a70e3a 0x179c2f98ba50b72)) (q (w 0x40f4439432784ba 0xc9c0dc8e310d2a 0x2e944a986a7047e 0x12b211fc25d0be6) (w 0x15ac12f81b91c62 0x1a6c34c88450482 0x2e942dc823f0f96 0x8fe12e85f30d4e))))) (q (q (q (q (w 0x26c2193c2a90e95 0x38c43e585b9895a 0x17ce353823f1c22 0x2e42c4836920d9) (w 0x1d5c3898183139e 0x19243858a83105e 0x308444a88a90e12 0x3da415484a912e2)) (q (w 0x179c33182b7207a 0x384471885f3144a 0xc9c12e86a7047e 0x3844718903d1ed2) (w 0x21521b4c6a7047e 0x29fa2f9c85904ca 0x97411f8f691c22 0x21e211fc6a706d2))) (q (q (w 0x3cdc541425d9086 0x94444a88a9144a 0x215c4f388a086d3 0x131453e45f590e2) (w 0x167c82384c58d4e 0x8fc2ce84f9047e 0x167c17986a70cca 0x12a40084649847e)) (q (w 0x1c2e11f85910d2b 0x229442e8c2d10ed 0x228c616885a8e3b 0x30b442f474b90ea) (w 0x1ce23d0c8a710f2 0x21fc44b8865154e 0x35a40cc47398552 0x1c743a582a90e72)))) (q (q (q (w 0x228c6b488aa8333 0x167c1548199114e 0x66611f85910b3a 0x167c43f85eb10c9) (w 0x17ae11f83c10b22 0x2a44622838d10bd 0x1e6451d8e3b0bd6 0x16442cf83c1097e)) (q (w 0x3844290823f0b3a 0x1b4a2f5c6a70332 0xa1406b805b0e4e 0xf0c0b8816d1902) (w 0x98c15d838d13b6 0x21d442d888d117a 0x27c2c8859f0bd6 0x148411f859d0c92))) (q (q (w 0x35e35381991c22 0x3f440c583db16cd 0x22dc42e88cb111e 0x16742cf80d7118e) (w 0x1c1a06bc23f0b22 0x21520b6c96b0552 0x5b41ed8ac71c02 0x8fc2cf80d7098a)) (q (w 0x215c616888a82db 0x8fc2cf816d10e2 0x24e20b6c0d7098a 0x16442cf816d13b6) (w 0x35c26282a9047e 0x217c0ae88da82db 0x5b445388791122 0x131411f85910b3e)))))))) (q (q (q (q (q (q (q (w 0x2e6c7fc415d81ae 0x35c26282a902ba 0x8fc2ce85910b3e 0x1d0c57a868081af) (w 0x352c521874f0b8a 0x5c415d818b06be 0x223445e88c504c6 0x15da0aec87510b6)) (q (w 0x2b1c0b881b307fe 0x1cac3a78a030316 0x218c0b6c75312d6 0x2cca0ccc23f0b3e) (w 0x66442b863f166a 0x35c3e5815d1dca 0x8fc2cf85910b3a 0x1d3c3a18a030d4e))) (q (q (w 0x13144c9888e8367 0x6cc42b82a902e2 0x35c3e5815d0332 0x8fc2cf85910b3a) (w 0x21f43a78a030d4e 0x13146b383ce8333 0x1f2c2ce8a37184e 0x8fc2cf859101ae)) (q (w 0x14845c980a68367 0x5c43538e11098a 0x29e11f859f10ae 0x228405385f51115) (w 0x16442ce815d0366 0x21f4353823f0b3e 0x29e06b87cb0332 0x22aa06bcc41047d)))) (q (q (q (w 0x29c06b415d93ce 0x217c5488864814f 0x1b1446e419990b6 0x352c1e741b391b6) (w 0x98c553818b02da 0x8fc2cf83c110c6 0x35e06b889510fa 0x10144c981af0be5)) (q (w 0xf6c1e08d690b06 0x25ac3c187a51406 0x3f4c0b6ca910f52 0x21fc0ae8864835f) (w 0x167c3d0854f02da 0x2d820aec23f0b22 0xf5c6db8043023e 0x1cfc2848a3b135e))) (q (q (w 0x10e1e084bf0f32 0x3f4a08fcb0b10f1 0x47c5898043013e 0x1e7c51d89630332) (w 0x14841e084bf0f32 0x1a9c0ae8e111842 0xa64385859d0b3e 0x10e11f859101ae)) (q (w 0x15dc3e28c211c89 0x23a443d83c102e2 0x23da08fc8d710c2 0x16442cf811f0086) (w 0x2bda021c70b047e 0x1f3470889c30a42 0x5c46168577107a 0x312443e83c11382))))) (q (q (q (q (w 0x218c35380d70086 0x23ba021c23f0b3e 0x2c4c3b185211c1e 0x35e47688d907b6) (w 0x2cc43858c2111ee 0x8fc2c886a70086 0x3b0c5018eba823f 0x6d43a382e30efe)) (q (w 0x2394437890110a6 0x308406b415d8976 0x16442cf86a702ba 0x10c385823f0b3a) (w 0x200c1b440d7823e 0x12ec08f823f0b3e 0x266a0aec04300ce 0x24c33a815f09b2))) (q (q (w 0x5741718a0b1d86 0x167c353811f01ae 0x12ec021823f0b22 0x167445d870b11ce) (w 0x167445d4043847e 0x119432240d7847e 0x3b4433e825f1606 0xbbc385823f0b3e)) (q (w 0x47e3538c671ed2 0x11a20aec3551505 0x10c25d82b3023e 0x1d74053411f81ae) (w 0x22ac166884a814f 0x5b20ccc87f10ca 0x1e840cc86990a96 0x1a045d08b0282db)))) (q (q (q (w 0x1a9c08f816c8333 0x1f2c11f85910b3e 0x29a08fc0d70086 0x1a9c08f8a531b6a) (w 0x29e021823f0b3e 0x13e43328db505e5 0x16742cf86a714a6 0x10c3e584bb047e)) (q (w 0x6bc12e411f814e 0x167c2a584f91416 0x12ec11f859d0b22 0x47c05380d70f96) (w 0x10c4bb80430d4e 0x10c3e5811f0b72 0x1a9c7bb40438d4e 0xf6c5b38a90814f))) (q (q (w 0x167c0538c7681af 0x22a402188c9047e 0x29c26288c8814f 0x123c57140438086) (w 0x4f42b584ad181e 0x3d72053c69b0d32 0x1a84634411f8852 0x6be5e389d082db)) (q (w 0x66664d8a310331 0x6d65c883f315c5 0x159c2b284df20d5 0x8fe25984b10d3e) (w 0x7b648e81ed14e9 0x2254198805f1af5 0x23d443e88c9108e 0x129c25786a1121a)))))) (q (q (q (q (q (w 0x23d211fc23f0d36 0x2434410887d151a 0x12fc02f83f8850b 0x1e7443e88c90982) (w 0x1a8414286a1121a 0xace2538326850b 0xa141598a1712f1 0x108425384af047e)) (q (w 0x8fe25784a7050a 0xa1616782d710a9 0xace1428ced1071 0x327429389570ded) (w 0xd564248852864f 0x220c78c909110a9 0xe364e0886286d3 0x23d4546805f1441))) (q (q (w 0x21f442388c911ce 0x129c2578043121a 0x3b6c5108a8c879f 0x59c4c8816487f3) (w 0x22542bb82e70326 0x1e643cf8c5312c6 0x6448e895d0986 0x23dc423805f11e2)) (q (w 0x129c1e7823f1192 0x211c46488bb071a 0x360a11fc87d094e 0xe3648e898b09ae) (w 0xf3e49789191041 0xc6c60a81f10715 0x23bc3e88f831152 0x1a8447b8d1506be)))) (q (q (q (w 0x5c413183cf11ea 0x13844ae8257112a 0x3fd433288f1011e 0x12cc48e8cdb079a) (w 0xb3411f84ed094e 0x147c53a438b90fa 0x23bc5dd81f1079b 0x22a40b688f71a2a)) (q (w 0x23c448e831b063a 0x1a843bc43ff8086 0x5c41ff89b6880b 0x21f444a84a712ba) (w 0x6c431838b05d2 0x172c47b43ff847e 0xf3c4788a0d0d4a 0x98c1ff890d11ea))) (q (q (w 0xb341c582e9112a 0x12bc43e88ed10c6 0x6c11f84ed094e 0x98c16685ca8717) (w 0x12cc174893687ff 0x23b2232c4ed094e 0xe2e11f838b14be 0x2a3441087c916d5)) (q (w 0x22ec43e890d11ea 0x11a625384af1192 0x23dc259c605156d 0x98c15c8e4f0d42) (w 0x18842bd887d1e6e 0xe2c11f84ed0532 0xd7c55944c588d2 0x239c47b81c10c0a))))) (q (q (q (q (w 0x13146a286a11192 0x13b425384af08d2 0x22520e0c38b047e 0xe2e48e82f10a22) (w 0xe2c00d84651129 0x23c20e0c23f0382 0x144400d438b8086 0x8fc48e82e908ca)) (q (w 0x5c47068d7888cb 0x224c44f85250782 0x215c253888f095e 0x2234438889b1b02) (w 0x704232823f0716 0xae41988b1e88d3 0x21f447a886304c6 0x11a425388c91176))) (q (q (w 0x23c21c5c1c10716 0x8fc0e0838b1b02 0x8fe17887668383 0x1dc25783a90a31) (w 0x3f7a1c5c4a90106 0x3e4a1d4c027070e 0x10c1c58ffd0952 0xe2e04184a900ee)) (q (w 0x3ff2234cce311dd 0x20c03b830b187a 0x131602184a90022 0x22841358d6706cd) (w 0xd9e484890f116a 0x135e44a826b1151 0x28944788c2f08d1 0x20c03b836709ae)))) (q (q (q (w 0x10c254838b098a 0x22c802900086cf 0x340d082b1055a 0x20c03b84b5096e) (w 0xd9c25782e90022 0xd9e254838b098a 0xd1432f865907a9 0x16643558ae6868b)) (q (w 0x20c0088ae10717 0x20ec5a543d586ce 0x88a234c92d0662 0x20c03b88f51d56) (w 0x360a03bc36707aa 0x1da1eac4f305e2 0x324c47b40778952 0x13bc05444b591da))) (q (q (w 0x37e09e80de8153 0xba40478a551239 0x32fc1988bea896f 0x135e3508660898b) (w 0x3d8c2b5848d131d 0x1a64053884506f6 0x5c456b44d98d36 0x150463c451984c6)) (q (w 0x2e9433f45b98d06 0x172e2dc834112a2 0x37fa2f5ca9b02c9 0x13cc33345498a92) (w 0x17d603790488be7 0x23600d808d0259 0x6c04981791fe9 0x278a049c08f05d2))))))) (q (q (q (q (q (q (w 0x29a2096cce9049a 0x43c05d424d9c16 0x2a44040883e821f 0x18fe836903109a2) (w 0x245204dc0510135 0x2142684649972e 0x15ac7b740858aa2 0x2942330c0370066)) (q (w 0x7b21dec523077a 0x159e27285670aca 0x19d61f484eb09c9 0x26233ec5c91f2d) (w 0x1c0734099800e 0x2600480e6800f 0x3201dc03b0019 0x12c006405180a2))) (q (q (w 0x136026800c8097 0x32029c0530019 0x36400640dd81ba 0x3665708250801b) (w 0x2a2a073c2cf0e35 0x4dc3e04251a12a 0x18fe266863e859f 0xc9a353c6891ea1)) (q (w 0x16bc4c2432780ba 0x11a613b84688da7 0x24a2a4c2b90a91 0xc940694093896e) (w 0xc960d0863481a7 0x1ad437283651345 0x2b4a1b2c26b0d72 0x12de2ba857302d6)))) (q (q (q (w 0x3e64dd80f903c1 0x183437bc3610d1d 0x1c6e1b18baa8e17 0x1a3a38ecd711fc1) (w 0x2dcc36a8d091ae6 0x115c33747399cfa 0x202c4ea852d1396 0xbc21747478ca2)) (q (w 0x1424283898701a2 0xfb45168096805f 0x13a44f880170b2e 0x176c0b78c868e97) (w 0x120c11686e08ebb 0x1dfe0cd82b48ec7 0x383a3d0c2e71581 0x24a2dcc5b90f5e))) (q (q (w 0x155c4f4409389da 0x1f0609c80988f5f 0xb8c0d082ad1336 0x266c09c8f1a8f97) (w 0x5223e8c2e3055a 0x2fc0618b470116 0xf54279806f0036 0xe6a045c2e30f7e)) (q (w 0x23205fc35d0286 0x1de405341498616 0x20de02f83f8814f 0x364a41cc2e90f69) (w 0x9ec338483b8662 0x280c4ea87fd13de 0x20fe2aa8e98907b 0x210e32689d71b61))))) (q (q (q (q (w 0x363a424c15502e9 0x2230bca2b0c2e 0x1a027c04f0266 0x34f2027c04f0266) (w 0x30e03784f30186 0x1ff2099c5591cfd 0x149407c484b84da 0x215e17182d281f3)) (q (w 0x163242cc5250f35 0x163a42dc5950336 0x138c5cc48618556 0x1a642448c6289c7) (w 0x13cc50644898d4a 0x98c4ed8dea90e3 0x21d62958bda90e7 0x1a9455c8a171705))) (q (q (w 0x21fe1708d2890f7 0x15fa444c3631bc1 0x37ca445c583046e 0x223657c88299052) (w 0x3e8c01c8fbf175d 0x18d471281f1061a 0x740ad48939a9a 0x1cc41828307028e)) (q (w 0xa1408b8f050e1a 0xe541cc86e1124a 0xd6412b871b0c16 0x1b2c674908506d2) (w 0x206c41389af0eb2 0x41ec638887910aa 0x3ffc2eb8d551152 0x57208bd07b1152)))) (q (q (q (w 0x188c2b9415d8316 0xf041ed8a350806 0x1347c78e268317 0x163a142c7c31bf2) (w 0x21a21b4cd7d141e 0x18240e54897985a 0x229e080804e8397 0x24740f883cd0bed)) (q (w 0x22d64b6895e879b 0x31dc45ec09d1151 0x182c2a98a04918b 0x23a6254809c91af) (w 0x287248cc59b1435 0x33ea2b1c5631646 0x24de41f86e11ae6 0x3f1a49cc59b14f5))) (q (q (w 0x165c40249538106 0xbbc061495791e2 0x24940a1803c8187 0x5bc35f86b70de2) (w 0x1b2c7268d1112db 0x208441387c90df2 0x2a2454783bf0782 0xefe00782d704ae)) (q (w 0x1f2437c896d1c99 0x25b600782d71042 0x2fd237cc6f90079 0xe6c44a8353064a) (w 0x166443182d7017e 0x1be43b443258286 0x1bc44928143064a 0x2afc19986bf0d6e)))))) (q (q (q (q (q (w 0x1494295852912da 0xb5c00783bf1db6 0x218c12b88e704ee 0x257454443258b32) (w 0xc9442380c3121a 0x180430188f51176 0x32544ab85990036 0xefe1e7887c864b)) (q (w 0xc9447a86f990c6 0x23bc64a859911e2 0x255e0408db6864b 0x662192c9530649) (w 0x1a841b384f91416 0x2e642d48ae30c6a 0xe42478a9906f2 0x2dec35088451da2))) (q (q (w 0x17f437588648333 0xc747c14897912e 0x240c433817104ae 0x37ec1598265112e) (w 0x3a4404c899a84cb 0x13bc1a28ec302fa 0x165c13282e31416 0x2e641a988450332)) (q (w 0x22a45bd86a11da2 0x6661928a9906f2 0x237a132c4df15d1 0x201446088fb01ae) (w 0x27ec2cc82650306 0x2dec5cc854b0332 0x66619286a11da2 0x1bac54980e510f9)))) (q (q (q (w 0x23bc464895d0b8e 0x20142cc8ae310c6 0x30fc47882e91896 0xe4454848f0332) (w 0x2a645bd8ed106f2 0x3f1c19286a1108a 0x66603384ac81cb 0x23bc44a903710f9)) (q (w 0x3942cc826590c6 0x2dec2b580e50332 0x3f1c19286a1108a 0x13741b4419991e2) (w 0x1a8463480e5108a 0x3f1c54c8b7b0332 0x15da0cccc95064a 0xace50189bb0ade))) (q (q (w 0x2c22192c3d117ad 0x269c736434593fe 0x34428543698e36 0x12b636d811f0e0a) (w 0x136a26ecbd511dd 0x2a6426dc845142e 0x3f1c26b86a116f6 0x414a26bcc950332)) (q (w 0x2c5c596879d1042 0x20c253890d199a 0x135e64a84d71f8e 0x17ca2b7c48f16f5) (w 0x123c2c646eb85d2 0x4f43318039054a 0x2dec54c86a106fe 0x23063e58634912f))))) (q (q (q (q (w 0x218c1e7895390fa 0x1c7c26b88f111ea 0x32547e388970dd6 0x25745ba496d8332) (w 0x23d447789719192 0x3f1c04188f1121a 0x32540cc889712da 0x104c2b548979f8e)) (q (w 0x104e5bd8a99027a 0x25b62688d5d1815 0x225442382c30102 0x1b524c2c8210f4e) (w 0xcd419989878a52 0x371c3708abf151e 0x9bc0328dd29317 0x1bbc3708d010286))) (q (q (w 0x20416186d90daa 0x3c3455f83350666 0x1e0c37e87571c7e 0x18044c587a90f5a) (w 0x23bc44a88470c06 0x325445d898509ba 0x225c4788fc70332 0x12ec7e3808311ce)) (q (w 0x26144868fec80cb 0x325420988f500ca 0x20c44b84d70332 0x1372032c8f11f8e) (w 0x24344b84985964a 0x261443e82ef0be6 0x104c03288ef112a 0x20c44b819909ae)))) (q (q (q (w 0x23d44788c951f8e 0x325426b8fc70826 0x2ddc46340658332 0x135c03288d8912f) (w 0x22e444b88e280cb 0x2dec06f8a98912f 0x23d42098fc681bf 0x104e0cc8c9509ae)) (q (w 0x94245ccb551f31 0x3b6c84388210e8a 0x6844ef8ee10c6a 0x162477d8a6907ee) (w 0x104c34f88390b0e 0x25c664a80650332 0x1a5c41182970921 0x1efc331822303fe))) (q (q (w 0xfac7a28b17054a 0xde41bf83810072 0x66441c801712e2 0x23c43358065192a) (w 0x110c64888f70826 0x157441041ff9922 0x15ac5f24297971e 0x30221bfc0370066)) (q (w 0x208425c87a7034a 0x22544238b530102 0x3b6c14b837f11de 0x23c426b8c950332) (w 0x7fc7e380830826 0x15763d3896c8887 0x3c3c4b0826f0959 0x23fc1e884d4895b))))))))) (q (q (q (q (q (q (q (q (w 0x12b41a9869f0a96 0x1cfc36580bf1a22 0x206c41387510f4e 0x18045a980811042) (w 0x225447388470c06 0xa5c17d808311de 0x95c20980650332 0x77c338429791e2)) (q (w 0x77e3b48821017e 0x2b4a08ac11514d1 0x9bc136892502de 0x1c2408a85730aea) (w 0x22a40ef837f0f92 0xa5c4df85290a56 0x239c42386030c02 0x95c26b88ef112a))) (q (q (w 0x200c7e3808311e2 0x2c5c277801703fe 0x66464a80650886 0xefa08ac4130cd6) (w 0x19464a81150616 0x456431841311e2 0x3b6c5a9855d1041 0x2044c2887d17fa)) (q (w 0x211c47788950586 0x3cea0efc083187a 0x3f1c0ef81ff96aa 0x19464a88f10332) (w 0x135c46c81150826 0x20840b38fc880cb 0x1fc03d8926822b 0x1fe7d1831080f7)))) (q (q (q (w 0x308a0ccc8290c5d 0x77e31a81f1129e 0xa1209ac135000d 0x18d2142c2e30f96) (w 0x255446442979d62 0x104e3558fd4877f 0x2a2422483bb085d 0x182c09089250eda)) (q (w 0x26bc34686910fd6 0x14242eb866f1036 0x178454387e48243 0x18641b087d48887) (w 0x2b2445e44ad9fde 0x20bc5b7875111d6 0x227c471868f0102 0x20b226ac8510c92))) (q (q (w 0x2744548a4f1e22 0x53226ac8f709aa 0x145c2fd813f004a 0x16f453484390a3a) (w 0x26c0b1819f1f0e 0x13546488e170b12 0x310c20988f1070a 0x4404e85970616)) (q (w 0x2a8a04dc6ab11ee 0xcf44a7419f88fe 0x69457681ef08ff 0x161c2c483e700a6) (w 0x2d0c47744d58972 0x23d40cf84d51922 0x26c610890d11ee 0x165c6ce409b9b3a))))) (q (q (q (q (w 0x104a04dc09b033f 0x367204dc09b033e 0x26e355809b1886 0x67e8019083055d) (w 0x29aa1a3c3470cfd 0x26ac318441384e2 0xc8c4ec44d58c9a 0x145e2778d3689af)) (q (w 0x267228ec52b13b1 0xd6485681d50b7a 0x275449685c50eb6 0x17ee4868b4e8abb) (w 0x20c2aec55d11ed 0x275433585fa8fab 0x129c51345fb8faa 0x42b40ea85bf091a))) (q (q (w 0x260c34d8353027a 0x17ec2e28bcd0d4a 0x275475c899d0eb6 0x3641c5413d8aba) (w 0x59c18d8fdc8717 0x1f1440d85750ce2 0x9e613c86508abb 0x19bc19a85e10db9)) (q (w 0x14a436e46738ce6 0x237a339c6730a56 0x1eac60d47d597ae 0x24741d883f50916) (w 0xf2c11e825e8f57 0x2fa211ec5bd0c82 0x6c06147e5933a 0x3af40bb86349053)))) (q (q (q (w 0x36006802a917b 0x3472471ca570ed1 0xd7c5d345fd8bfa 0x23fe0148c8e91d7) (w 0x37e2c3856f01bd 0xbb44868b0f1191 0x1d5c752887d0c6a 0x20c26987a50f5a)) (q (w 0x161c1e8818301be 0x247446c88470102 0xb0c2cc8589032a 0x23d438f8895108e) (w 0x2c422b7c59901be 0x3b7c3cc496192ba 0x13480a895d097e 0x3c5463085c30612))) (q (q (w 0x1a7c1a9837d0072 0x161c1e889610a96 0x23242c481950306 0x1ed4041890d112e) (w 0x65448e83d501be 0x23c420f871f0b12 0x15bc2cc82f1189a 0x161c3da87aa809b)) (q (w 0xbc42cc8589032a 0x1ffa026c04d0ade 0xd362c38c05069a 0x37406a84370055) (w 0x2c2206ac1f103d2 0xf5647888631e6e 0x107e1be872d0d3d 0x164c32382410d35)))))) (q (q (q (q (q (w 0x1cb613687728adf 0x1dce4a781f11701 0x2e62288c2e50a21 0x14846b147ab9da2) (w 0x1cfc57781208f6b 0x27b4337881b135e 0x932090c5250bae 0x123448b424d8b36)) (q (w 0x398c44e47ff8b86 0x26244bc8b110d6 0xe064cd8bf50702 0x1f0615887c10559) (w 0x135a44bc89711f9 0x393448248b19236 0x1cdc4128d08929f 0x10bc4f685070bc6))) (q (q (w 0x153c29283dd0886 0x2c4419487a48e6f 0x1e3439b8a3d099e 0x2ef43f5883f0d82) (w 0x32842a785250d22 0x21943f888688653 0x20416382a28e6f 0x20963d38afe8fe3)) (q (w 0x23dc6108c2f0d4d 0x20447588e68d4f 0x21a614d84d290cb 0x202451d881112d6) (w 0x2c6c692857e91d7 0x373c73e86d492c3 0x17542e986d492db 0xabc0c181c88ba7)))) (q (q (q (w 0x2fc448241c98562 0x11e44cb45d580ca 0x20b459087dd0afe 0x181485a868d105e) (w 0x15fe27884ca88f3 0x7660ec81db00f5 0x18d24b8c6e119e1 0x101c31a498596c6)) (q (w 0x26463b689249317 0x267a4c9c56b0d31 0x211c46c88950102 0x218c0078344933f) (w 0x23c445d8abd108e 0x34e450c43459006 0xdc55449a386f2 0x26ae60e8294934f))) (q (q (w 0x2232039c0730c69 0x21144c949b18c0a 0x171c6a448458d42 0x10c3a68a489327) (w 0x403a3a6cbfd09de 0x264421748b5916a 0x40ac6128f1a9323 0x26f63b186d4936f)) (q (w 0x21a2163c2c712bd 0x15aa434c9951476 0x17ca2b5c0370066 0x7c474b495f85e2) (w 0x224c31a85ef0342 0x182c49249bf80ce 0x175c12b8da29383 0x4b6306812c939f))))) (q (q (q (q (w 0x274634083870da1 0x275e61f85a91869 0x13bc27388c10b51 0x139e5058fd51896) (w 0x15be2c9856f1f41 0x73e0e7821703a1 0x1cf20e8c0090095 0x127421142178dba)) (q (w 0x381447844238b42 0x3d7c07481e493b7 0x3a629f8ba50a72 0x79645d902111d9) (w 0x17aa29cc2c51135 0xf6c2c185bd0306 0x29e4178881c8bd7 0x51c2978b7693c7))) (q (q (w 0x1c341cc84e71192 0xb5c37086cb112a 0x273c09688270582 0x31dc12b85d71466) (w 0x165c47888631176 0x155c2ac85910b32 0x308447b801f06b2 0x152c454832315d6)) (q (w 0x1a64610401f91b2 0x279e2a588e9025b 0x23c443184472065 0x7e4f3801e888f) (w 0x3e1a096c54b0259 0x68440e49e98872 0x1d441a68e17190a 0x16244f48d551042)))) (q (q (q (w 0x19ac77e8c6f003e 0x30845e688d91152 0x23da1a6c9e70d12 0x23bc2a5834d0d32) (w 0x70c28286d2869b 0x2f3477e41c38646 0x16bc03289e71152 0xd3657588f7069a)) (q (w 0x1de09685af00ed 0x3f5443e899d1ce9 0x1dc43185af003e 0x198c43882f2825b) (w 0x36244628dbb11da 0x218c1a6801f04ee 0x20c47b835f00ee 0x36ea282c12d112a))) (q (q (w 0x21f412588ed2046 0x20c47b835f0a0a 0x225403b8863069a 0x260c6104077825a) (w 0x1de2a5834d00ee 0x1d3c096c5c51de9 0x60c6478ecb0b7a 0xf2e17d85890796)) (q (w 0x9243a7812d0c81 0xf2c4768795170e 0xc8c47b801f0582 0x1dc4778983112a) (w 0x267a096c34d0a96 0xf2c3a780111796 0x1fec43e82b9027a 0x7c44a812d10c6))))))) (q (q (q (q (q (q (w 0x23bc4c188f71842 0x1de1a6854b00ee 0x1dc7ea8e3118ed 0x22a200fc34d003e) (w 0x260c610801f11d2 0x4200fc54b069a 0x19ac35584a91b7a 0x31da03bc083003e)) (q (w 0x1aac03b869510ae 0x23a4454801f0cd6 0x92c34a40778106 0x7c33586ab18ee) (w 0x4b647488a90106 0x4f43a78a4d1d6d 0x167c34a824b10fa 0x22a403b8895025a))) (q (q (w 0x20c35588f711d2 0x251a03bc01f0cd6 0x1404537412d80b6 0x98c715807711ce) (w 0xcc426e88230fc2 0x194478887d0b92 0x225402688ef0d4a 0x7c03b8c210e3e)) (q (w 0x2c5c55d86d28573 0x23bc35280650cd6 0x7c03b8c21009a 0x221a6c2b905da) (w 0xc44080804b06fa 0xc6c6038de52132 0x70c45486d306fe 0xd340bb817b162e)))) (q (q (q (w 0x1a9403288e70cd6 0x1c7c44a804d11de 0xae400f80771842 0x140408a8a8e8097) (w 0x13447788e70096 0x232208ac0771842 0x74c05b801917fa 0xa3c1498ded12d2)) (q (w 0x22a43ce837f022a 0x173454781c31042 0x13447786a500ca 0x7c610871f112a) (w 0x166415c89b905da 0x1dc473804b0a02 0x16042ef818c8097 0x7e46d3834e816f))) (q (q (w 0x1c5c4f788490cd6 0x54441086e50f92 0xc6c0868a6b0ce2 0x6ac567904b0aba) (w 0x39ca08ac5d704ee 0x1e1c1db83b90402 0x1cb43c7857313de 0x1f2438487f70e2e)) (q (w 0x208441186e50dc2 0x6362eb867102a2 0x23c408a88951576 0x152c46c85510a9a) (w 0x239c00f8c210d4a 0x12c47681ab00ee 0x1b844c3411585da 0x265441180b50cde))))) (q (q (q (q (w 0x1f144b18333066a 0x23c42eb89ef031a 0x1a9446c85510a9a 0x1dc473801f1842) (w 0x59c02588ed0356 0x229c4ef418d822a 0xf2445483791432 0x23c20e1c31b0646)) (q (w 0x63444a81c31956 0x3084352811502ce 0x160a08ac077003e 0x1c2471a82691a4a) (w 0x236459085511256 0x1fdc4f78e6502d6 0x208441181510f92 0x21f42eb892f0662))) (q (q (w 0x3084352811511e2 0x6ac03b88e7003e 0x13a025c04b11da 0x3a0433741158206) (w 0x2be43f989d50fba 0x239c03288ef0b92 0x1a94478804b10c6 0x63600f80771842)) (q (w 0xd6c0e9c7f1108d 0x22543708d2b030e 0xc6c19981c30daa 0xf3c43e82571692) (w 0x7c61086a511e2 0x14a476d804b10c6 0x23642a685510a56 0x74a100c07711ce)))) (q (q (q (w 0x22543708d2b046e 0xc6c19981c30daa 0x154402588631842 0x74e03b88e70a9a) (w 0x16a415cc4170995 0x1bc2f980c309e6 0xb5c44a88470116 0x74c4e782b70582)) (q (w 0x14ac100869f06a6 0x148476d88d90a52 0xf3c43e87510a96 0x7c61086a511e2) (w 0x12c431807711ce 0x6c06188468117 0x335c4e783fb05ae 0x21f43e4875103a6))) (q (q (w 0x2de412b8475079e 0x1fdc57c869f06a6 0x175c045866f1046 0x218c00f86a511e2) (w 0x1dc610854b0096 0xccc0b7820c83a7 0x1e4437086b70466 0x23245bb84970f1e)) (q (w 0x95c23a8af903a6 0x19bc41187f716f2 0x175c02588630116 0x7c61086a511e2) (w 0x5be03b88e70aa2 0x2de43e4844f0ae5 0x22c33788230fee 0x308435288f10bae)))))) (q (q (q (q (q (w 0x12c431801f00ee 0x806398892483a7 0xc1c182823302b6 0x3b444a8da71152) (w 0xcd407a83990582 0x15440e9816f003a 0x1b2c40d87590b5e 0xd4c12b8475104e)) (q (w 0x208c3fb8af90d3e 0x175c473808b0cde 0x218c00f86a511e2 0x30840c6854b0096) (w 0x22ea00ec8d900ee 0x28bc478408b98fe 0x1dc00f8c210d4a 0x22a076c01d1042))) (q (q (w 0x211c1a987f113fe 0x200c34f86e1030e 0x70c36a8895011a 0x21f433883fb0666) (w 0x15341e785d701fe 0x2364294852b0aa2 0x1fd441080ed1db6 0x218c4788257003a)) (q (w 0x308447386a50096 0x762a5801f00ee 0x28340cb84db1305 0x17da00fc6a50b22) (w 0x3f34567404b86f2 0x22e0af81a680ef 0x170c2de846117e5 0x13c60b40ed9ab2)))) (q (q (q (w 0xde476389df034e 0x2b3c1498077021a 0x612076c08301da 0xfac1f389170486) (w 0x43604185890b0e 0x245a0adc4f51cf1 0x1f446ef416f8a3e 0x1b844ac8b88830b)) (q (w 0x18340c38ab4831b 0x65e2a985f0830f 0x50c03e812b1069 0x65c0c68555107e) (w 0xb0c193826b030e 0x36f4355412b801e 0x63600882e70ece 0x65e469890d15ed))) (q (q (w 0x24920e9c19321a9 0x1422106c83f0fd6 0x1e7429384c101de 0x8ce416875f105e) (w 0x45a1a6c0dd0625 0x26e04e818d0136 0x2be412b878f0c59 0x3fbc34685550dc2)) (q (w 0x1f4c3f9882d0c2e 0x6363558c42822f 0x76c1bfc1d71289 0xdfa1ccc42b084e) (w 0x16cc138842b084e 0xdfe3ed8a6b0b62 0x2252083c1070299 0x2d6c46c43b9877e))))) (q (q (q (q (w 0x2ffa1dfc8ed1176 0x175c7f343cb8a4a 0x12ec43e895d125e 0x22a400e8ef887d7) (w 0x175c473809d095e 0x23dc06c88f10796 0xbbc27c44278976 0x1a94626801f141a)) (q (w 0x20c47383cb11e2 0x2c4a213c4bb084e 0xdc2230c8d9003a 0x17842f187830046) (w 0xb5c542879f064e 0x2cc44238b2d001e 0x2574352860f10c6 0x22ec23088f10976))) (q (q (w 0x395425686e0864f 0x33f441f8e7d12da 0x178c0aa89af1042 0x1b1c7a187990f3a) (w 0x12ec4ae8b2d150a 0xc9c47b88bb0886 0x23b44738edb0796 0x9dc25d84270022)) (q (w 0x328c0438db6864f 0xd8c1af83610f4a 0x32c407c8b4500b6 0x12ec4738edb07f2) (w 0x17ec61843718662 0xdc404e88a90797 0x21f425d88d9003a 0xc9c0e04427864e)))) (q (q (q (w 0x70604f88f7084e 0x22a453c85fb0e9d 0x13b4334809310f6 0x2c7a00fc6a5003e) (w 0xb3445d889504c6 0x30d411f887d10c6 0x22ec23088ed0b22 0x20c76d86a50662)) (q (w 0xfac47881c1003e 0x7e25d832710fa 0x12ec041883711cd 0x12ec1fc88e68127) (w 0xb364ae84c28383 0x70404e8cb51151 0x211c4b7809311ee 0x12ec193887d003e))) (q (q (w 0x22a41e5887c803f 0x20c04e88f701b2 0xdc2049c4bb003a 0x1a2406c887d106e) (w 0x239c25d801d11b2 0x183c1dc41c18126 0x3034205856f03fe 0x23dc3528a0d190a)) (q (w 0x7400f859d0382 0x24e25d80931db6 0x20b20e0c8651129 0x7041718329161e) (w 0x239c423883710fa 0x236425d80111db6 0x21f20e0c09311da 0x2254177886307fe)))))))) (q (q (q (q (q (q (w 0x7040ad895b187a 0x4476d801f0b3a 0x3420e0c4bb0126 0x1741d1826d186e) (w 0x1424150835d00b2 0x1fc479784bf0a0e 0x3cdc4dd875f0eae 0x183c3d287ad10c6)) (q (w 0x25540408aff162a 0x12ec00888e7112a 0x169a150c84711b2 0xb8c6da887d212a) (w 0x198c42382b70542 0x7400f859d20ba 0x24c0088edb11ce 0x70447b86a50976))) (q (q (w 0x30f46668f368127 0x9dc3e3854912de 0x2e7447b889506be 0x7c2ce809309d2) (w 0xd7c5cd82c68383 0x357c42388f7112a 0x2cac176886311da 0x2e740e0887d01b2)) (q (w 0x7c2ce809309d2 0x304c48e42a18976 0x357c779865d067a 0x2e7425d80d911da) (w 0x70443e82ed09d2 0x7c2ce80931656 0x2254150826b1152 0x1d140b880e681b3)))) (q (q (q (w 0x211c473883b1042 0x2cac171887d05d2 0x19ac06c87a110c6 0x24c274859d173a) (w 0x24e04984af003e 0x2bfc0e3830b108d 0x20bc41687a713aa 0x7404d882b112a)) (q (w 0x23c42eb801f11b2 0x20c47b84bb013a 0x20c0c680930cd6 0x26e049801f0cd6) (w 0x43206cca15003d 0x1ef443e40e7809a 0x2094778410d9c3a 0x434132830b108e))) (q (q (w 0x7c44a80e700ca 0x236404988f10bae 0x26c76d80d9003a 0x7fc37c40e78976) (w 0x23c400f80e7145a 0x48447b40e78126 0x23c406c801d01ce 0x36604d88e70126)) (q (w 0x211c00e86c315fd 0x1f0c0ff838a81cf 0x20843ce8f2f00aa 0x19ac17187cb0cde) (w 0x29cc27a80e7112a 0x3b6c00f80d909d2 0x23c42eb84bb0136 0x248c43e40e78126))))) (q (q (q (q (w 0x36427a884701ce 0x7c25d809b1db6 0x26e04988f10bae 0x181c28480c70dc9) (w 0x1f2439f86b9045e 0x9a41dd87d30fe6 0x208440d815104ce 0xcc47738a89107a)) (q (w 0x23c42eb801d125e 0x335443140c78126 0x13a443e87c91666 0x7c43e80c7148a) (w 0x31e04988f10bae 0x2684268815500f5 0x5443e487a713de 0x70c41083bb0e12))) (q (q (w 0x211c3378a89003a 0x28b40ad8b2b14e6 0x175c00f80c705c6 0x24c47884bb1db6) (w 0x9543c3407b91ce 0x1c5424b8b790c62 0x1fdc35887930c0e 0x9bc39687c91642)) (q (w 0x208c1dd83c304da 0x19bc5448ee71042 0x23c42eb801f07f6 0x1ec44a80d98126) (w 0x444768d9d1db6 0x24c25d866b0136 0x31c28c889480f7 0x218c47885d710fa)))) (q (q (q (w 0x23b476d80930b46 0x1ec2cb801111ce 0x36204dc4bb003e 0x165c00888ed1db6) (w 0x31e25d801f00f6 0x1dcc7638243034d 0x2b3c03b833d08fe 0x20143e489ef02ce)) (q (w 0x95c3378b491042 0x31c44a82e30386 0x446ce8edb0136 0x1ec2d1859710c6) (w 0x7c25d866b0bae 0x111a00fc09311e2 0x23c447780650b92 0xfc07780d080ef))) (q (q (w 0x1ee3528db4807f 0x24e34f81b51239 0x13a41f686a5012d 0xc5a04bc5971886) (w 0x26e5dd81f1026a 0x217a063cfc31845 0x34206cc879079e 0x27ac10685090e02)) (q (w 0x39e2a789af0e7e 0x4362de8f030c89 0x39b428383dd1321 0x1cfc70d8fef2182) (w 0x4862a789951476 0x223a0a8cea70f81 0x33f4370418d86be 0x7ec36a41b5907e)))))) (q (q (q (q (w 0x1e84416882a8383 0x9dc17d8c77027a 0x2b9209ec8f70cd6 0x24720e1ce59155a) (w 0xb7463f41c78a22 0xe5408d839c83f7 0x72e31281cb0237 0x7fe0c7835b0539)) (q (w 0x12342df83090d01 0xdec01c85e712ee 0x167c4af422f86fa 0xb54696812c84cb) (w 0x4b61e183bb1406 0xa862c1888b1c69 0xb1e3fe827306fd 0x1622193c03106e5))) (q (q (w 0x28ec3b243298556 0xd767a986511012 0x20244f587470dad 0xa2c03143718ca2) (w 0x2e8c68e43738986 0x20443fb8ca31cca 0xc421bdc8091476 0xd0c027437f822a)) (q (w 0x125a1c5c3110632 0x2db405b844f0942 0x1fbc136829c816f 0xee630b871c853b) (w 0x321e5c8eb0ca5 0x35401c84350876 0x27d2006c1ef03d2 0x45418c40d5828e)))) (q (q (q (w 0x32020f4c07f022b 0xeec36a86b904d2 0x130419684c308aa 0xfe60808d9487d7) (w 0x496092812909a1 0xffe37282730d71 0x15d454a8aad19c1 0x50c03e80a48817)) (q (w 0x7c45fd807e80fb 0x38a052c91d0342 0x1e449d40e3826e 0x109e1588f531992) (w 0x3d8221dc103000d 0x3a2221c9330cf2 0x3ac448e40e98a82 0x115613486b8889f))) (q (w 0x8be351822f0d35 0x1d82230c06f2029 0x11d615984130776 0x1b6469986ef06e5) (w 0x8ff 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,224854557343762),(3,981874339568910491),(4,981891931754954907),(6,8670884048183659610267),(8,136904634491092),(9,14648246068981929533491),(14,136903559979103),(15,16711131221),(17,224855228514332),(23,258938084672289295428763177134649706772803397490016277),(24,222656339492894),(29,13020446739),(30,5679758057313661730065217503830024),(31,1270046982769172501),(33,16980582641),(35,8539208914063286591853024137355333),(36,64079857656638373778096279),(37,1148547110146597027),(38,1148554809949610153),(39,119857237680279),(40,13020446871),(41,13020446875),(43,36574175498446683272290329),(50,136905305702511),(51,139104932552885),(52,873797844385112213),(53,10920981420936486223897),(54,846777347407585433),(57,139103053717685),(58,116560313385109),(59,75264487762134815567315069),(61,1148554810351902903),(62,10330428913095131996180),(63,927844889882189994),(65,2089179),(66,1540281106178695199),(67,23576045938027306682605586),(68,873798943896707223),(69,1035923583082487973),(70,75263491484806059574755481),(72,873798943896756375),(73,1148544913472413879),(75,631424684191179097351509966984),(76,963859941059395735),(77,8670951602728899731612),(78,136903896236219),(82,8671010164367529828535),(83,1153061708111863994),(84,9372081033454043078840),(85,47833453838358),(86,8855491066420986871864),(87,8486488679886760657016),(90,1612350795918270511),(91,4103824421650545060724716228140141953214218277),(92,6288126397753543026389018359554098),(95,11806168438993037025305),(97,1121513417351569544),(99,71032214168626262086713493),(100,27505866598602031528951835),(105,427445830382119131187872109894350653554741),(106,713090034922088892780396118040),(107,463922444504735782),(108,7896017203847981047894),(110,873801142920011931),(111,1148557009912398055),(112,216059135631419),(113,9408893442512773202079),(114,9187559541276423938159),(115,8376949630886769922082980747247634),(116,1139532216055324835),(118,347129889992138731143639720993938862358696),(120,7017946483096804039786753329315858),(122,1441185969377509405),(124,1878069770197835800),(127,940945655644488539371551129641),(131,10805772437),(134,77380144848958513820844200),(135,66799940656189649328455816),(138,8043636203982964474007),(139,1030004500249668766440694022185),(141,1441184869865881631),(142,1612349146651091011),(143,32342123319908009335046172),(144,68623971410890367263769360730253762585),(146,188022327336991),(147,1080992564704550952),(149,21103786570701531638215754400724754457),(150,126034686041829654856540194),(153,1720563082667417631),(154,981889733067243675),(158,76775976996923905248026677),(164,75264155626139508274430105),(168,64685353597632862594818200),(173,1121523864054456473),(174,463903200970727465),(182,1148557009912258747),(183,76775460497134980297048234),(188,9187446923244703260808),(191,70124486750212318741995656),(194,41376562260077937493347080601215369367),(195,314470924420539200057605742633),(197,886472674627851054566368518217),(198,954863185084186687),(203,12544920997089587986505),(204,38387564232371127284531248),(207,8523323608043005337753),(209,65304815943805186527097967172892475420),(212,3357699267021869670425),(214,275402997568442908734746769877891544590519104212099090),(215,9335174015815238623358),(217,70730646913569858668642342),(218,14353287334229588009006),(220,1121517817478733993),(224,1747438440150294556),(225,1441218405373247533),(226,76775976992453846698991769),(227,118209782292633),(228,55617339886213690209132638),(229,970641709034771426002183094328),(231,8560118007651766681736),(232,8043510086148887371925),(233,8670811988390464225443),(236,264945465421637342525537853463),(239,1058463022971060378),(240,1531292598890307604),(242,1612415124798767214),(244,65894058083342404176658583),(246,129207046357150),(253,89464975092337560468635673),(254,954852741670437013),(255,11437445227251558137903),(256,164382223220766),(257,11216124833512066236456),(262,14463967798671241338958),(267,167680623869980),(268,855786745417285800),(269,131957301584046),(272,7890798281476144283454302411104286),(273,208922914275453),(274,7464768567526741948844504399462428),(276,1914091971288031279),(277,792373507637275007030577659936),(279,1148557009375551675),(281,1724930340437008413),(285,130870278536229392593797158),(286,9445818463007631278248),(287,1153058409308037273),(290,1896144098064400497),(291,911225422852347127172663181384),(293,1121528813870030973),(294,127007083274398),(296,1387225245946380440),(301,111227816989079286699622452),(302,64685353669688806492799062),(306,1121528812661973145),(314,1878102211830980715),(316,1693419983901974565),(321,1153058409308135593),(322,616563962926363449020755804312),(325,66526158290973),(331,129758144405691),(333,15238622950180235173911),(334,107605835413450544845873187),(335,1396163716932083743),(336,886396200846194710691126198302),(340,102266796671027),(345,1878102211830652996),(348,70428046532839212619825289),(350,26297272802366881110859801),(351,8120623157),(355,1032566818413652503533994860572),(356,207273646833789),(357,819747501359702073),(358,1531340434960982036),(359,17114063003),(361,1121528813870055605),(362,1878047777414782996),(378,74961259975859206752632996),(389,1121523314298626201),(390,1040445327000658083),(394,995399983804268701),(402,1540340482491244631),(403,38084041293694983679098910),(404,1044962119962255511),(406,1387139475112828948),(411,208915598319661),(418,72542928694254735662211110),(419,1153060608600146107),(421,1080992565509857332),(422,7158192487895150117023),(424,1135037410910306460),(426,9372081028507381202968),(427,139103993290957),(430,7858997589068780863543),(434,52174369245524134358627785199549923346),(435,139104932937947),(436,69824827088921),(437,1720444883556589615),(440,21104030033893782720988294599976140828),(441,841882647060106905537382383634),(445,113945723119710774787432504),(447,8043636202882311872663),(448,631424683563845672661119426712),(449,12545299226331972223048),(450,139650796044470),(451,131957302050973),(453,9335034390481955274903),(454,1121523315238174889),(460,32342123319915156093501458),(464,69953199424006443502169517456754024484),(467,1914070528260866115),(468,9335133493865227919517),(469,119860593516741),(476,8458710699116307488826641302667292),(478,544985588395778121),(479,8486466154186337558619),(484,1121499673590669460),(485,4464575984432784539703),(486,1144043512398307510),(487,68727060471849),(489,1540278906216013846),(490,89469366124565920641122312),(491,1540300897388191817),(492,31132533399492327435911186),(496,8633932013241286017178),(501,8053077356890256857830023623884820),(504,127008023011494),(507,122608902586519),(508,9334894773944160854171),(511,23576488718443417216237598),(514,9408979025202566193367),(515,127558852468899),(516,138552223965370),(517,59157136450922666026787890048545521692),(520,1116976278525124663),(521,27716444195),(527,140200350539935),(528,140754602877111),(529,72845750548569687986610312),(531,9371905357332434174073),(537,1657386792662163501),(541,981888633555632283),(545,77682819030223540106731684),(547,72544183289032227681058924),(549,1558297154224234522),(551,129758144422075),(552,186922681638989),(554,1787965339506991138),(558,1053937981793280162),(560,959370086871015577),(561,819705715421159483),(562,1121514518138511540),(564,55011733165673365759213604),(565,1725005115483029598),(570,126045755457431397817032763),(571,1477241706377764937),(572,4685981960860928368719),(573,2576101250941131395784070798860322),(575,56494644202893744638279983109465374738),(580,1148554810352083131),(588,831994842449396930543895257113),(591,128655343722617),(593,100064081723451),(598,69825900961833),(601,38387564200826686291722278),(602,139653682085999),(603,118790096345335697382801426),(604,119861130461347),(610,38388006738036870464552996),(612,8855491114249071943764),(618,544997684567212080),(619,563016480049291320),(620,77380661353286779440382120),(623,14966522007),(625,1148544913539522743),(627,77380440014865995377582248),(635,208919289897068),(638,74961518342876125981769876),(649,132506923262125),(651,1121513418694000809),(653,1630372891680661578),(654,4612231004014105788445),(655,139651869827254),(664,3431499767861028945948),(666,12483739711),(668,1080963974248136761),(673,139104931438611),(675,102262970982492),(685,3505286745255513014302),(686,15201238612561030520940),(687,66524212027445),(688,855784546662342809),(689,4685981958111075426342),(691,9408897942265989218454),(692,139652943790294),(693,14967029935),(694,7342970121430263846237767754678306),(703,8117526769666905809044),(709,127558852329543),(722,382843905034723349),(732,1153060608600088757),(741,1153060608600088763),(743,1486240109874995269),(745,1747465382212231196),(746,1080992561953177711),(754,71636714043979869497786549),(757,886472671197013395021574627401),(762,959367338091905177),(763,129205368479907),(766,36574175493950781434495032),(771,13578415989046484197455),(775,1148554810351853737),(776,1612347497383321638),(779,1720571878760570959),(781,33854018603831621241389086),(783,38085258972482823352860702),(789,16913350765),(793,4077244706686494667585091468992662),(794,1745058),(795,229256563875893),(796,70124486763725866201800840),(797,963872587053727838),(798,108208011521562439939194918),(799,103371643980144692064665687),(804,1144052856032034879),(810,25233924151),(816,140202095337647),(825,1824166764683681836),(826,8191322756459869184150),(827,1044962121505923272),(830,4612194985665601429545),(834,873797844385079445),(846,103915929796773),(851,76775645018632108604047410),(856,213859441066002),(857,563016481123008565),(858,216058464321554),(859,216059135492124),(860,218257487577106),(861,220456510832658),(862,161082882932754),(863,220457182003228),(864,224855362748446),(866,572015983461122086),(868,544987237797265430),(869,3547457),(870,1121528813870309560),(871,1153058408100339881),(872,9445872496306011209884),(874,213310356422684),(875,2878034374362090684444),(876,217708402933788),(877,220457316237342),(878,222656205258780),(879,6491123774564556857594492190171161),(880,213860246470686),(881,210015244378174),(882,217708537167902),(883,129660762420795607546544150),(884,1932084926770348099),(885,1121523864859762841),(887,3252501),(889,3187055),(890,1396215952123084838),(891,210015244632111),(893,3514649),(894,3547417),(895,3186971),(899,3473458),(900,3448882),(901,210015244656687),(904,2877899259225504448536),(905,3514711),(907,3252517),(909,210015244443679),(910,69293758047160790948467864244087668764),(911,136904701305001),(912,954873084246294680),(916,3449129),(917,3481897),(918,218257487749171),(919,3186987),(920,3219755),(923,8855473075662380572712),(924,7748821341412801931671571618168862),(929,3416373),(930,3449141),(933,75264487748615771623170200),(934,76473745605119028430807193),(936,3449143),(941,3416379),(942,13134590733973237112873),(943,3416411),(944,1860200505545285666),(945,1751961284318208030),(947,1153058409308160169),(949,59379332751380),(950,3219787),(951,810710062716510249),(952,3318097),(954,3252549),(955,9408681751889541669027),(956,1153061708111864023),(957,3252551),(959,1040435979809530006),(960,12175328522440708546626),(961,3481929),(962,3187019),(963,107605171330660042675683368),(965,195720317870121),(973,66526628192329),(974,3449173),(977,1342104578082299938),(979,3449175),(981,1153061707306426551),(983,1720444884227907663),(984,169328750534697),(986,121504424468540),(989,140202632396983),(991,1121523315104096440),(992,7896035226495579611288),(993,828761848514101396),(996,3449189),(1000,75263528355776758612803736),(1002,103372012978046321784741958),(1003,6491123774565774360724352868352029),(1005,3383659),(1006,3416427),(1008,3481963),(1009,138552223965364),(1010,1053911040402096184),(1011,37480832969676653955743772),(1012,51682885550130),(1013,210015244501039),(1019,3481969),(1020,8855491114250145751124),(1022,3416114),(1023,1058468522609885354),(1024,129758144110765),(1026,128658296414319),(1027,65289853509026811628535944),(1030,207266331328604),(1031,1486237360290619461),(1035,93090424367598141247356948),(1036,72543371497183896128389232),(1038,1396218151281295447),(1039,1711499815500619836),(1044,9187437925391297478809),(1045,1720477324451766366),(1052,1121523314298642585),(1055,210015244476447),(1057,563016479579480093),(1058,1148557009912250574),(1061,27984846883),(1067,1121528813870047413),(1068,563016479982395465),(1069,1085494517078352041),(1072,1040440378393026711),(1076,1860043276791889975),(1081,382838957366747161),(1082,1711436583984865309),(1085,1148554810352132283),(1087,959370087005331609),(1091,9297969753449839927404),(1092,14094753694017871347743),(1093,196819494158383),(1094,38387564232380473401860137),(1097,8707921675711229157559),(1099,9150620990741029388408),(1110,108210667280679872017924143),(1112,6715371516295272693819),(1114,279806791444479166608707043369),(1116,77077581330124838243049641),(1118,117110136447129),(1120,75264155630660150466355352),(1131,4686017992405652463672),(1137,2629753),(1141,1697913690206552119),(1151,112712425496743),(1158,138553096568925),(1161,8228211731660604350630),(1163,1058465773025509546),(1164,127007083389097),(1165,100066833408057),(1166,1761442),(1167,8120631346),(1168,1040449724912951465),(1170,215509513912350),(1171,2877989338365145890834),(1172,31132717844420014532444178),(1174,208915598770229),(1176,1720444884026351671),(1177,139104127639708),(1178,1603410124433064061),(1179,14353287334229856444462),(1180,69822882502625414641688712),(1182,23892107372),(1183,3383607),(1184,76171477256712379035877500),(1185,3136257270044453732370),(1188,15495837047796296826933),(1189,1612350796187099174),(1190,14094393464882962882654),(1191,13135198801840038674468),(1192,1139541013624758459),(1193,75264155630660150466117684),(1195,12618144953603627343897),(1196,213312839983132),(1198,14228717637),(1200,886398317388792801721483247634),(1202,7248314418),(1203,140202162479263),(1204,186926976696405),(1205,3481959),(1207,98966247743509),(1208,2988723862498156331038),(1209,7527118359970660556956),(1210,563016481055899684),(1211,140204713058526),(1212,140201558532283),(1213,140754468577483),(1214,195721459228740),(1215,1711554783766814749),(1216,846777897162809417),(1217,140204444623070),(1218,127558852714665),(1220,103366240927781),(1221,127558852714679),(1222,1630365194897940522),(1223,129206173786275),(1224,32039412254177979615526942),(1225,886435798775245886819891265645),(1226,3383655),(1227,13355951675504417628234),(1228,1121523315238314150),(1229,1121496924677259414),(1230,15704498285),(1231,11437945196087818256511),(1232,1540287703517159503),(1233,77076917053675704140742808),(1234,572015983461122098),(1235,72846488539933675336597672),(1236,1612476689999913039),(1237,8744603467185351049364),(1238,66527836299334),(1239,3383679),(1240,38387564223370525368049705),(1241,69827109437495),(1242,4686017992406457630776),(1243,338959457099096598894094861594618643013781),(1245,3416405),(1246,33551196717980477080977436),(1247,626472924181683593033033375912),(1248,14462819373070820950046),(1249,3514709),(1250,1040432131384615062),(1251,11584834533905645584426),(1252,25703686200),(1253,544986138151518264),(1254,495452589698654258),(1256,77380587588830132275151036),(1257,1153058408234655928),(1258,3416445),(1259,77380440014875341226311833),(1260,563016480049299512),(1261,1080930438203605048),(1262,208915598639163),(1264,544996034964029478),(1265,93700938534612649689661527),(1266,1139515171880214682),(1269,227057674674255),(1273,25703686199),(1275,3449209),(1277,1153058407294886057),(1278,4464440851152175808532),(1280,139104396091548),(1281,3416421),(1282,572023680512278584),(1283,210015244394575),(1284,176475576115241),(1287,113262516822174),(1288,3137657),(1289,69827109437502),(1292,1148521271623344282),(1294,1612358493171146790),(1295,1612358493171146822),(1297,1531274456545337369),(1298,139650460467263),(1300,76473265944734366996922555),(1305,208915598811195),(1307,69825297047605),(1308,10920981438528873594905),(1309,3383639),(1311,572007186294161470),(1312,210015244501047),(1315,1135009372893061174),(1316,77380440014875341092094105),(1317,1153058408301502617),(1320,66526628192324),(1324,69827109306430),(1325,3407993),(1326,3121273),(1327,1121523315238051993),(1328,210018935758942),(1329,66526158331940),(1330,25233924149),(1331,132506654941350),(1332,1044962120633270430),(1333,3383346),(1334,3121202),(1338,129207046357162),(1339,127558852731087),(1340,1396242340805787816),(1344,32342123319906909152313362),(1346,59379802611785),(1352,1540287703718486089),(1353,59379332710420),(1354,195720318197833),(1356,140204713124030),(1358,1387175209643450404),(1359,1531270607113986073),(1360,1720444883825385527),(1361,1711499812279394396),(1362,896368328881499156793367478314),(1364,72846488539933673122005160),(1365,188029843726358),(1366,1441185969377484837),(1367,693268487515769358554996326420),(1368,195720653922372),(1372,1148554810351902895),(1377,195720318197837),(1378,195720251088973),(1381,195721458982985),(1382,1612358492768493606),(1383,1121499673590669476),(1384,27984830499),(1386,1612358492768493638),(1388,25233924121),(1389,1148557009375559900),(1390,1148557009375559868),(1391,66527701696548),(1393,127006882062499),(1394,8121057316),(1396,1121496923871953046),(1397,17181958239),(1398,103366643802266),(1399,1720444884228071518),(1400,45942649525101666886934581),(1401,140754467790941),(1404,1657386792662171689),(1405,227055460081686),(1406,1148539415243096220),(1407,1540282755446136857),(1408,207265190289481),(1409,9445872506202018709708),(1410,544986138151419924),(1411,66526292525078),(1412,10920981429183024775176),(1414,11363464596172608708628),(1415,15385413319319393894485),(1419,138554573144173),(1420,1414164371814653978),(1421,1612349146650828835),(1422,544986138151395353),(1424,3449191),(1427,495452587550982185),(1428,111230030895670032574824550),(1430,186931205439580),(1431,69827109437534),(1435,9445818463005818871979),(1436,1612350796187099206),(1438,139103993028781),(1439,68727597662261),(1440,563016481123303480),(1443,65289853400927223680278664),(1446,563016481458847800),(1448,1053912138705846327),(1451,1396233544712765592),(1452,1720444882751512635),(1453,4685981958111075426377),(1454,1603410122285318257),(1455,210015244632123),(1458,4685981958111276613694),(1460,1477227412391010374),(1462,1657393389933281360),(1463,572017631923200022),(1464,210569832153175),(1468,1657386792527724585),(1469,140204713124062),(1470,195720653414436),(1471,495455339551440964),(1474,116561655201842),(1476,59379332751410),(1480,140201558532279),(1484,140202699579566),(1486,1148554810352271576),(1487,842274297670394025),(1491,572007186294095894),(1492,84632186827289051451801620),(1494,968378385771700377),(1495,1040435979809480854),(1496,1040435979876753577),(1497,896346271261645517826315632747),(1498,1080980467190964308),(1499,55617340003330373889319048),(1501,1058450378654703779),(1502,1720444883825385566),(1503,4686036004055584063548),(1504,72846377854951337586122914),(1506,855787295844130979),(1509,1153058408100077721),(1510,16107151469),(1511,1053958868621434964),(1512,1058450378654703791),(1513,3121495),(1515,1540300897656692806),(1516,132506654990537),(1518,1067481766225600674),(1519,129758144356557),(1520,1139539911093215405),(1521,132507057873052),(1522,140202632241327),(1523,995399983871516829),(1524,563016481123041336),(1526,9371900821843076685915),(1527,1085496718383489200),(1530,1121500773102297254),(1532,4685981961960506769449),(1533,127008023109798),(1534,1121513418693976233),(1536,210015244501051),(1537,14094370921041806483550),(1542,132506654941382),(1544,1067480670539563211),(1545,1085496715363246236),(1548,11806479191216354689072),(1552,139652608213087),(1553,1058449279075770522),(1556,1603413424444440776),(1557,186923084324941),(1558,3959857193),(1561,195720250761257),(1564,27984879669),(1565,4169428064409286533161),(1566,136902687924377),(1571,563016481458552885),(1573,1153058408100192409),(1574,1148554810352263352),(1575,66524413337641),(1576,38386272807148185243189276),(1577,124830778114937333242847285),(1578,176480139984955),(1580,32039412254177979615510556),(1581,1657386792661942313),(1585,140754602803387),(1586,13577312604388932247593),(1587,1153060609002479789),(1588,140754602877115),(1589,1720444882952609823),(1590,27985920180),(1591,131956831412335),(1593,3088434),(1595,12080971835),(1597,1630363545428926506),(1601,12483723385),(1604,4464526443736432287763),(1605,108209781791902498289950756),(1606,1040449724778659998),(1612,132506655056073),(1615,9372026982009962094644),(1616,69825901289551),(1618,508965588677738546),(1620,1540282755445858323),(1622,23891517517),(1623,191869879681052),(1625,1769983380348567580),(1627,114912791191752),(1628,28253265955),(1629,208915598368813),(1630,195721458720809),(1631,15495837047792337354805),(1633,616563659809352239834249511062),(1636,17047396447),(1637,11806488226453155913769),(1638,136904701567177),(1639,1612380484343308391),(1640,7969822189045649948808),(1642,1121515067961434281),(1643,881445951957044213214049804316),(1644,1612349146650714147),(1647,7017946483097062294205434597572642),(1648,2988723862498156314652),(1649,1720444884228071486),(1651,1720444884227596335),(1655,572019282264440900),(1657,810731503931039796),(1658,1896072074280755273),(1659,117661368910023),(1662,1720444883556851791),(1663,11363464596172608577555),(1665,1765463285496799278),(1667,1148521271623344298),(1668,940872817863730640681400000556),(1673,131956228104398),(1674,572019282264227881),(1675,1657386792662171695),(1676,8744810636617775857818),(1677,1342104577746755623),(1681,139101912670389),(1682,31133049908326391303356434),(1686,195720653479981),(1688,14966595740),(1689,3136257265096450080786),(1693,139104396075210),(1695,1720444882751512631),(1696,1396218151280508966),(1697,10920981429183024775204),(1699,1153058408234295449),(1702,129758144192687),(1703,115463853326510728799469615),(1704,1387139475112869933),(1705,68727597793340),(1706,208915598770235),(1707,33618507613225018087701479953782101196122192330780),(1708,11476992165),(1709,12545227168736659046429),(1712,544996034964021289),(1713,68727597662268),(1718,104579020214661951943041087),(1719,856739739850376759401481732117),(1720,27985420365),(1721,1751970081485447198),(1722,75264229494189392565485730),(1726,113812272791734),(1727,115457101651563058035015710),(1733,1116991671687782437),(1734,8707921675158453280930),(1738,1139513522209980564),(1740,27984846867),(1741,1441184869865873447),(1742,139654890127590),(1743,27984830483),(1746,8486331036854419472534),(1747,140202632241335),(1748,131954214576300),(1749,210015244001311),(1750,1135043461243666541),(1751,1720444882751512638),(1753,37782953672049479398031388),(1754,140754602647735),(1756,195717969240100),(1757,1720444883825385534),(1758,132506654793897),(1759,1121514518205628585),(1760,1720444882751307807),(1761,1711436583984922653),(1762,1333096279047479334),(1763,1540281106178498585),(1764,104465886920727),(1765,138554573168797),(1766,117658147291287),(1767,25502392365),(1768,968378385838825631),(1771,107598382784731776127565842),(1772,2804202359321729925138),(1773,103373488145576027773673492),(1774,3992318001811002084079546990054010034137038866),(1777,1720444884026581023),(1780,102266259726501),(1782,131954080358574),(1783,1761493),(1784,991282),(1785,1720444884026613847),(1786,130305551278274),(1787,4169315483214023999516),(1788,954864288220348568),(1796,14463967798669093511201),(1799,1153060608600146101),(1803,1794210),(1807,1067465274222354596),(1808,112162871140533),(1812,1950092727538876464),(1814,1139515171880214698),(1818,23576045938032805247467550),(1819,129758144291011),(1820,138551149666396),(1822,1860056472676393039),(1825,3210012722792375926809),(1827,1711436585126027341),(1829,14646948997100780822546),(1830,195721459228708),(1832,208924122234972),(1833,8120729636),(1834,22971509232241996432949276),(1836,1441211808303480877),(1838,66528037658660),(1839,11806997163447685677088),(1842,1657386792527847503),(1843,9335043405377388781716),(1844,7932946727941862293656),(1845,210015244574767),(1848,1720444884227645487),(1853,116561655308396),(1857,1697925783156621341),(1858,1153060609002922204),(1859,572019282264178729),(1860,572017632728301606),(1861,1144014372185448551),(1863,25233924137),(1864,94569275646117),(1865,101167216959525),(1866,14021128878653820608619),(1872,8121057348),(1873,1720571878760570927),(1875,7822248249101296885912),(1876,855785096552456355),(1878,959370086870974617),(1879,103912238424172),(1880,129758144192675),(1881,1139540462862295221),(1882,102266662002801),(1889,569516497928940579173858312344),(1890,968374537346662553),(1891,1148520721666203814),(1892,10920801280799883427865),(1894,195720250826797),(1896,140754602614959),(1897,918837140468695077),(1902,1148518522038804630),(1905,860289795624386711),(1908,1657386792662163497),(1910,1121499123834806441),(1913,1144042960427745383),(1917,127558852468911),(1920,10404224894390134603803),(1923,14027415752),(1925,70730056464659653896028246),(1928,229256563925051),(1929,8120655927),(1931,631420149132809441467375648930),(1933,963877533245440151),(1934,7896107292886314451095),(1937,119860459299015),(1938,9445872505651323117724),(1939,16108044397),(1940,860289794953273506),(1944,139103992889500),(1946,1135028614817333413),(1947,126456052383783),(1948,1144046258962169919),(1957,945824577541351404649922805790),(1958,963862687354896441),(1959,1540357530760839262),(1961,1744982),(1962,1148557009375371451),(1965,1139539913106489517),(1967,139101912670395),(1968,959370086870974621),(1972,1153060609002799285),(1974,1053959968133062742),(1976,12544632748019657965653),(1977,1153060608667197621),(1978,1148554810352115913),(1980,1139539913106489500),(1981,100065759666233),(1982,127558852763817),(1983,1121513418693992617),(1984,136901614297225),(1985,18740564065546316900859940),(1988,1040432681274646678),(1994,72544109294885952004866184),(1996,1040435979809628329),(1997,1121523864993865881),(1998,1040449724174753942),(1999,70730646904592900950057044),(2000,9445818460806795608232),(2001,113262516986039),(2002,8523364145387923792055),(2006,1607847196761088041),(2007,508967238213476393),(2008,614076899398386931573699428514),(2009,1148557009375371445),(2011,11806461204855593074729),(2012,68727597834293),(2013,1612347497383321641),(2015,102815747006615),(2017,116558635663509),(2018,1531274456545533981),(2019,139654084771951),(2021,954862088324022309),(2023,8855473093253559672903),(2027,76775645036653097337471014),(2029,9150666023437828227180),(2031,1139540462862434485),(2033,106663500767381),(2036,1697995610467500124),(2045,206720401080441),(2050,139651869827258),(2053,1062978718501658782),(2056,986394983572717723),(2058,846776247090618516),(2059,1720503715952541823),(2060,126452360945775),(2061,1720507014486941758),(2062,12080046131),(2067,12483289151),(2068,968380584794800279),(2069,959373385405841557),(2074,72543740463603764132643014),(2077,918837140468826260),(2080,74960116246193741512245396),(2083,12483723432),(2084,824258248618221716),(2085,824258248953856148),(2086,121508182917277),(2087,208922913775708),(2090,9298276034512142925892),(2091,1080992568865448047),(2093,1135006073419169829),(2095,195721190613069),(2096,226511610380409),(2100,1531340433619353668),(2103,846777347407683748),(2107,1035930177400258623),(2110,13577366650333441122352),(2111,11073953900),(2112,1720503715952058462),(2122,12483723315),(2126,8388976681),(2130,208919692550252),(2131,4464494909192990515237),(2140,14094267337698205089876),(2141,92369178271801),(2143,104465954168871),(2144,1612358492499927119),(2149,124824395077579680092799004),(2154,1058448727910678691)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2441063 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b450c804f055d 0x19d2250c2e106f2 0x2eb45c8808f0aca 0x13760d0891c89b7) (w 0x13b6691806d12e5 0x24745d78fa515c5 0x42fc56644f5811e 0x2a92280c1ab05f2)) (q (w 0x55e0c881570006 0x36920c8cd9f1a49 0x341a282c2b11d4e 0x180c68b45119ab2) (w 0x15061688d508a33 0x18d2122c245105d 0xb9c2ba8167176e 0x20bc3e48019048a))) (q (q (w 0x1fdc03286290492 0x1c7c78542459062 0x19447b8c21129a 0x13fc03288f71be6) (w 0x132c09a81d08a93 0x7541bb83b5062e 0x13cc2d98bb319de 0x10c1c3806511ee)) (q (w 0x9142538c210cf2 0x152441687dd11de 0x10c27f8067094e 0x10941da846e83a3) (w 0x308424985b119de 0x1fdc25388ef0c4e 0x23dc41688310fba 0x1a1c7af804300ca)))) (q (q (q (w 0x9142538548848b 0x13fc021806703a2 0x26fa0e8c04311e2 0x2c840f242458e3e) (w 0x31bc346846f905e 0x13fc12284a71842 0x124e5bd88f70086 0x218a2a4c6a11b69)) (q (w 0x23c443e88ef1f5e 0x10c2b7c0650acb 0x1fdc36581ac8b47 0x11c2a187c91642) (w 0x26944178831106a 0x23c45de86c519de 0x1c2c1ec40478086 0x2dfc2a18267135e))) (q (q (w 0x257445d8b850f8a 0x30842aa8dbf1852 0x23bc46485c7008e 0x23dc478887d11da) (w 0x19c17381ab11ce 0x2322023c04300ca 0x8321ecc8f5003e 0x19c232420d99fa)) (q (w 0xd4c235901a88cb 0x23c22a1c2e7055e 0x239c66a8465077e 0x152404e88f70086) (w 0x5fa1dfc3d90e3e 0x3e541558be104c2 0xb9c27c85430162 0x23dc03380431dda))))) (q (q (q (q (w 0x11c1a383bf0cb2 0x1c7c2a4809d1842 0x28a2058c3d90372 0x5fc24d8435082a) (w 0x1a1c1a08f5f1bda 0x23b450e88f08937 0xd4c80d882f1642 0xb9c57482af0306)) (q (w 0x1c7c2a488f70086 0x2e9c46c454387b2 0x10dc04845a791ee 0x106424d8a290072) (w 0x5fc7af8951082a 0x3aa45f0831304c2 0xb9c47385a706a6 0x196403380431dda))) (q (q (w 0x15240238347077e 0x1e40dc871f013a 0x2c461e85431b9a 0x37b40bf409187b2) (w 0x86c0bf40b18682 0x2c47bc8687004a 0x2446df8f9b0032 0x11c1a383bf0cb2)) (q (w 0x19c0dc871f0a92 0xb9c77683d90086 0x19c2b24047813a 0x2c603385a28123) (w 0xaac1f487ff09c9 0x7c486a8bbb1f46 0x25440c0891d0962 0x11c04e844f0bde)))) (q (q (q (w 0x15bc23284e900ce 0x5fe0338043008e 0x21dc46381710741 0x62411d421b90ba) (w 0x1db400280cb124a 0x2be4226842f0f1a 0x2c84431825719b2 0x16f44a88316800b)) (q (w 0x1a1c2e2888c8313 0x14283852111b2 0x3140c481d50612 0x181423883530b5e) (w 0x1e144ac400590c6 0x149c46c842f111a 0x14284850d0896 0x23b4302821b10c6))) (q (q (w 0x23c4238875f0fee 0x20bc4168831106a 0xddc1ba901b0072 0xfec2d7806706a6) (w 0xe7c02180470b52 0x5fc61084b900a2 0x27447386a111ee 0xab40f781a68313)) (q (w 0x8ee023809d0716 0xddc0c489d71e35 0x12e40288043008e 0x344a0c4c09d02fe) (w 0x3c6c20d8347006a 0xba432f8f810cb6 0xec41d681890476 0x10c02385a900a2)))))) (q (q (q (q (q (w 0xd604e817f0972 0x69c49981ef0629 0x23c20c4c2b51b1a 0x23645eb83dd000a) (w 0x1d7c3fb88ed0a12 0x20b441888350f4e 0x23dc610901b105e 0xddc1ba83790072)) (q (w 0xd1c290818906a6 0x12e401a8da50cb6 0x11c04e817f11ce 0x25442dd40058086) (w 0x373478d81390626 0x67c2f69034806b 0xd42c782ab0b76 0xd602883b10766))) (q (q (w 0x141c02985210225 0x129424884250766 0xaa089c0270686 0x1d7c089893317be) (w 0x1d40a58daf105a 0x283c59e8cd104ba 0xabc2c2835306ee 0x30842b480350562)) (q (w 0x1a8432d865911ee 0x12e4033804311ce 0x11c2cb801b013a 0x36bc5b8858e80eb) (w 0xde415288f71842 0x44e04e88e706a6 0x3d7c4a8897b0b75 0x6265f386d08297)))) (q (q (q (w 0x1994089819f8296 0x19c02384f904ba 0x1d41a38597013a 0xd1a089c17f000a) (w 0x42c087419f833e 0x15a401a814b0da2 0x44c174819f06f2 0x12e400d8075068e)) (q (w 0x10c02380050b2e 0x2362002c09d02fe 0x23dc2c383d1147e 0x14473835306f2) (w 0xaba03ac09d02fe 0xba43904035806a 0x11c3448569006a 0x27425c80670086))) (q (q (w 0x4fc1a1814c806b 0xf9c06e80510626 0x20e477d858714d2 0x37c47b8569006a) (w 0x2740bf84b900ea 0x11ac3494035800a 0xd4c1bc88f71842 0x158c4764075813a)) (q (w 0xad417481831032 0x23645b78079055e 0x2a6447b8c6f11ce 0x10c0238067013a) (w 0x28fc80c8fce81bb 0xde403a88f711b2 0x27447380dd06a6 0x4b483440758086))))) (q (q (q (q (w 0x86c4318cd910fa 0x2c844768c6f11e2 0x1a44417882d0f3a 0xd4c1bc88f71842) (w 0x19c1fd809d0086 0xb5408b40dd808e 0x218c4768c6f12de 0x23c41fd887d1192)) (q (w 0x56c06e8a9911ee 0x239c002803500ea 0x5fc0338043008e 0x10c033856f013a) (w 0x96a002c3d9008e 0x20c44ea87f7125a 0x26a01acdf3105a 0x224c6e5863506a2))) (q (q (w 0x192c06c80350baa 0x188433588e7000a 0x1714449899c806b 0x129c01a4047800a) (w 0x230201ac047000a 0x215c3558c4b13a6 0x11e335800505c6 0x1c7c47b803511e1)) (q (w 0xcc443e4035808e 0xd42c8898a808f 0xa5c0024035800a 0x26e71085e480eb) (w 0x1417180750bd2 0x74601863480eb 0x26bc253800511ee 0x142e284f71036)))) (q (q (q (w 0x1d6002829700ea 0x7447b84b50d19 0x13dc17180a881b3 0x2c844ea84b503ca) (w 0x19ac06c882f105a 0x1403a84a7133a 0xd43358d9d006a 0x158c3fb8b28806b)) (q (w 0x25347eb81b31062 0x23d402188f700ca 0x143421285c280eb 0x25443af8c23018a) (w 0x1d460185bd105a 0x58c0c98cc9094e 0x23dc00281830342 0x1d601a88f511ce))) (q (q (w 0x602062cc031299 0x15bc86a869d1eb6 0x23d407480670086 0x36603a8005006a) (w 0x14032899303a1 0x2c8424988f50086 0x31462588f1105e 0xb9c61085690f82)) (q (w 0x23dc06c84a71efe 0x23d4074804311ce 0x1d603a8005006a 0x914032871f0ac9) (w 0x23d4033804300ea 0x1201ac005006a 0xd431a40758c6a 0x2fd42b24035800a))))))) (q (q (q (q (q (q (w 0x1ec03283790342 0x4545e2407b806a 0x4ec6d340c582c6 0x364253809881b3) (w 0x140628ec705d2 0x1a04cc03506f2 0x2f146618103059e 0x1ec04c82b51dba)) (q (w 0x1431a803506f2 0x1ec025807480f7 0x1ddc31a4075806a 0xd403a82e7000a) (w 0x940818f16806b 0x14254803480eb 0x308c19e81de800b 0x1a842e540358c6a))) (q (q (w 0x745df88f680f7 0x260c6e5409991ea 0xd4c1a880990ffe 0x7c400580350952) (w 0x25442e2831b094e 0x7c42de86351846 0x1ec6e540358c6a 0x245c3ff851f1306)) (q (w 0x12ac09a85bd000a 0x18d401a830f0952 0xd42fb8634806b 0xd1c350816e806b) (w 0x24cc5dd8c23020a 0x2c0f88eb112a2 0x1ee01a809d000a 0x170a04ccd750b0d)))) (q (q (q (w 0xd404e89170766 0x23641af8a3e81b3 0x26644a809907a2 0x225404c901d0d4d) (w 0x247404cc8f711ce 0x19c021809d000a 0xd406c81ef0d42 0xdc04c40d980f6)) (q (w 0xd404e800501b2 0x247435080670086 0x1404c40d980f6 0x250c42a4099813a) (w 0x11242ba8dd71f96 0x29ac4b287c50746 0x3763d98507203a 0x3f2c42a878b1a65))) (q (q (w 0x15cc2ba826304da 0x37606e87c90e12 0x3ac2e288e70076 0x2bb404c8b7b0a96) (w 0x24740dc8105013a 0x148403d89511266 0x10c03380d9068e 0x37e0028895006a)) (q (w 0x141c06584491321 0x25943d982290a12 0x37413787090e0e 0x225447680df073e) (w 0x3ac2e288e70b5e 0x11c45bd854b11e2 0x247404c84d912f2 0x41404e818915da))))) (q (q (q (q (w 0x25444998521000a 0x6e4021806700f6 0x26601a80d9068e 0x2742a58b7b1841) (w 0x19c43e40cb806a 0x225451b88f681b3 0x32e06c80cb000a 0x1a842dd897b1605)) (q (w 0x26401a809d0196 0x232203dc07b123a 0x1ec47a801f006a 0x353460885c2806b) (w 0x6f42c6407b83de 0x3e846268647091e 0x1a9455c8c630912 0x267a04cc5911306))) (q (q (w 0x1bd461e81831332 0x20bc3e487511852 0x194033835f0d1e 0x1444a80350086) (w 0x23dc464801f11ea 0x32c01a8b5c8197 0x10c03388f10f92 0x20bc464801f11ea)) (q (w 0xd4032835f0d1e 0x10c002889511ee 0x32e464801f11ea 0x7c47a80350161) (w 0x2bc446c40b19192 0x8fc341831b10fa 0x1a642a580b10372 0x19c065816d0d42)))) (q (q (q (w 0x2254464801f11ea 0x16644c240cb800a 0x2bfc46c40dd8196 0x1e9c253801d01bf) (w 0x23c444a907d0fea 0x218c12b8149108e 0x37406588ef11e2 0xd403288f5000a)) (q (w 0x2fe204cc0670132 0x23c443185c906be 0x23dc125806511de 0x37401a88950132) (w 0x26603388f5000a 0x19404c80dd0ac9 0x11a2085c03501d3 0x5c4002889504c6))) (q (q (w 0x26443e80dd10c6 0x43e085804311ea 0x2e7447b835f0989 0x5c415d810f09e6) (w 0x225443e886304c6 0x26406e80cb000a 0x42c02188f50b22 0x23d402180e88133)) (q (w 0x26601a8099133a 0x32e00f80d911e9 0x98c3fe882d1541 0x1444a88f70196) (w 0x21f443988468197 0x1a846a386830636 0x19c00288950196 0x23b400f88f50372)))))) (q (q (q (q (q (w 0x232401a88ef0132 0x1403b40d9894e 0x1de06c8099006a 0x36403b809111e9) (w 0x3e7a03bc03500ca 0x1443d88f701b2 0x10c47a801f0132 0x1de253803500ee)) (q (w 0x22543448c21146d 0xd41b38077000a 0x19c01a80430696 0x36604c88ec8123) (w 0xd40328005088d 0x2c9c09340dd8132 0x2c5c033834b04c6 0x364002889501ba))) (q (q (w 0x1b3a06ec03500ca 0x24445f88f70d42 0x1dc2e388dd139a 0x98c06e806501b2) (w 0x19c1a58005112a 0x2464788035162e 0x2c6c074c20103b9 0xf7c2d98433053e)) (q (w 0x1fd43a787d30452 0x1ff43838ca50fbe 0x23bc43e82630e12 0x1444a82fb00ce) (w 0x364478809100ca 0x181c05b410b806a 0x1fdc2ba857304c6 0x1f245908cf50e12)))) (q (q (q (w 0x2de27b88211046 0x157451d88bd0c7d 0x23d400e80b717fa 0x1403b88950216) (w 0x23c404880650132 0x236406c803501ba 0x14779409180ee 0x375a05bc0d9006a)) (q (w 0x218c13783b70a56 0x1ff44be8acb209e 0x3764ce8a0313aa 0x3743e98f370b05) (w 0x2dc04188e711de 0x264002889507b6 0x10c47a803501b2 0x3dd445d40b78122))) (q (q (w 0x36400280b71de6 0x11a05bc091006a 0xd7c45d8bbf17fa 0xd44ce8005112a) (w 0x1dc02188f5003a 0x2f4c31f40478122 0x23dc7ba860f09ee 0x267404c8005008e)) (q (w 0x10c47a801d006a 0x24405b826500ee 0x13dc434881a808f 0x23d400288950c1e) (w 0x2d4447b40dd8086 0x2dc02383db01ba 0x267406c8005112a 0xd4048804311ea))))) (q (q (q (q (w 0x2c4023c07711b2 0x2c602388c88123 0x346c39a8771092d 0x263431384331296) (w 0x1ff43ef87f50fa6 0x111480e8b890e12 0x1a8423889d11ebe 0x225417d80cb108a)) (q (w 0x23c40338077000a 0x10c0328047013a 0xd4058801f11ea 0x2dc01a88ee816f) (w 0x98c35086a6816f 0x2dc2e2834b0cfe 0x10c03381b901b2 0x244058801f11ea))) (q (q (w 0xd444a8047013a 0x1604c800500ee 0x1d3a01ac16108b9 0x29e4023c87d1872) (w 0x23bc29a88b480cf 0x129c46440778532 0x26647a8091803e 0x14823409d8086)) (q (w 0x23d45368a328163 0x2de00290951152 0x1a84021857b13ad 0x3663d8887c8197) (w 0x1445488631492 0x37635080430af6 0x25742b98af3097d 0x3745e58c3d1192)))) (q (q (q (w 0x1a8450189bb0e86 0x30f45758f4e81bb 0x42c0658a788217 0x1a8406e874f0f4a) (w 0x32e423857b000a 0x22a46258a4b00cd 0x7c46484f3000a 0x37651988f080cf)) (q (w 0x30c333801b0b3a 0x275461c887d05de 0x232427980051152 0xae2085c847003e) (w 0x17d400d83c91e6a 0x13cc00280c300de 0x2dc47840c38dd6 0x129c00e813d0d4a))) (q (q (w 0x1d3c53c80c310fa 0x1445480670216 0x7c46484f30af6 0x3ad2033c84711ea) (w 0x99447888bd000a 0x211c47a801f1192 0xc2c061808c816f 0x2dc03388ed0162)) (q (w 0x211c47a801f1192 0x332c3028c5480cf 0x20a4185874c811b 0x2de03388470162) (w 0x349462c81410dcd 0x176c03c80c919be 0x3364860827308a6 0x26c45b281c9023a)))))))) (q (q (q (q (q (q (q (w 0x2c84384875f0332 0x20b441988d91842 0x3a1c25681c5105e 0x3a2c1ac860516be) (w 0x95c52486a111ee 0x218c476884705de 0x22a4033804311e2 0x232400888e7000a)) (q (w 0x149c86540c3816e 0x12fc21581d703b6 0x270c22285b10b66 0x1f342e38d230fb6) (w 0x23bc4ae89d10f8a 0x1a8405380651852 0x14454808311ce 0xc2c05b88c911e2))) (q (q (w 0x19c02188470186 0x1b646548e4a8217 0x1e9c3ae8c2b0986 0x20bc11987c90f3a) (w 0x2602087cdaf0a9e 0x43c47383571a46 0x23244ae8e8711de 0x236445d835904ee)) (q (w 0xbbc05b886311e2 0x10c42380c30616 0x22a408588f700ce 0x20fc38840b7800a) (w 0x20bc07a839b0dc6 0x12bc47387090ed2 0x225413582c1030e 0x23dc1ac80b702f2)))) (q (q (q (w 0x30c185801b0216 0x95c42380051152 0x19c02188f110c6 0x71444a401b8162) (w 0x20bc384826b212a 0x1a8447b8c6f16be 0x144548a5f1a8e 0x6c0338043108e)) (q (w 0x31bc237901a816f 0x23b406588f706b2 0x30f402180051152 0x2dc03388470036) (w 0x1e47c484a28187 0xd644738c21174e 0x32e47b80051152 0x32a085c1830de9))) (q (q (w 0x1a842cc82f11efa 0x30c05b88d9047e 0x6e03388470036 0x20bc6d78f7d11cd) (w 0x27c38f881d0ea2 0x22a41ac85990036 0x19e46c88f7000a 0x27c002871f0c75)) (q (w 0x2de47a801d0036 0x33c45d83d306c9 0xc0c18286cf03b6 0x15343ad87131192) (w 0x1d5418e81a9057a 0x21f431d80810e9e 0x225429a881d212a 0x2dc350871f0506))))) (q (q (q (q (w 0x20c473804d11de 0x27c00288a900ce 0x2362026c8d90036 0xb0c13585351c86) (w 0x14454801b112a 0x1e4667899a80cf 0x22ec7bf8251174e 0x236400d809f16b6)) (q (w 0x1d1403388f111da 0xd6480d882f1642 0x13400288a911ee 0x2bc7bf81e4816f) (w 0x19c32580b711ce 0x406c4178b2118de 0x1445488f706b2 0x3c443d240af809a))) (q (q (w 0x23247bf88bb1522 0x14454801f003a 0x10ac0ec40b791b2 0x1c4c4c6899709a6) (w 0x11c43e987d90fba 0x23bc42281e50b8a 0x23c42dc8f7301ca 0x20c47380051152)) (q (w 0x23b445d83db0d42 0x2bac3f440c391b2 0x13e41ed80c3212a 0x27ec33186651176) (w 0x2bc05b88f50d42 0x14478806705ce 0x134476801b013e 0x33d441740af91b2)))) (q (q (q (w 0x1a9445d88f71802 0x13447686630a2e 0x14454859f11b2 0x23d400f88c9003a) (w 0x278a057c0af0086 0x22a417382ed008e 0x2bc02688d9000a 0x23da026c091008f)) (q (w 0x21f4173889518a6 0x9443a0804311e2 0x11c02688f5094e 0x6c04f82ed000a) (w 0x1a240d782cc8123 0x25bc3a489c30122 0x23d425388c904a2 0x27c00282ed009a))) (q (q (w 0x118a026c0470036 0x171433f85210842 0x232435080051152 0x1a240d788bb094e) (w 0x16cc1cc89968123 0x383c3ed88ef00ca 0x16402e85210f8a 0x1dac542857312de)) (q (w 0x22ec4ae88ed0122 0x6bc47888c90ece 0x27c02184a70d42 0x22a404188e70d12) (w 0x2640234091800a 0x134023801b0122 0x287413981ac8123 0x1c243fb86cb165a)))))) (q (q (q (q (q (w 0x20d43e4879d1642 0x239c5af882f1062 0x22a4476801118de 0x23d402188f1000a) (w 0x36fc1c688c9003e 0x24447b804d094e 0x23d2008c0470356 0x4ac4734047879e)) (q (w 0x23bc032867c809b 0x24647880051152 0x2664cd83810309 0xd4c3e7831b1c51) (w 0x1de434d8c2913a2 0x199427480430106 0x232400f88f50d42 0x6c16b84e90b52))) (q (q (w 0x95c35086650cc6 0x7c47a804311e2 0x2be00888631192 0x21f428281510091) (w 0x13e42cb8067185a 0x1a843318665015e 0x27c464801f11ea 0x22a400888630036)) (q (w 0x139c0334049800a 0x2be00880430d42 0x2de3e189b71b49 0x30e27780d71175) (w 0x199435280ed0121 0x60c05b819d0186 0x740ae88950132 0x30b443e80af11ea)))) (q (q (q (w 0x4443182d7013e 0x12400288a90036 0x362048c8d911da 0x2ea40b380550526) (w 0x1d0c39586fd1472 0x134c3d287a90f5a 0x218c16b80051152 0x6c3df88bb0022)) (q (w 0xac444a409991b2 0x163a057c0790102 0x2364057809907a2 0x24462688f10036) (w 0x1ec44a940998092 0x207443180051152 0x1c9c3928743127e 0x3c04c81831612))) (q (q (w 0x31343df88f11176 0x27c00288d90122 0x6c008886305ae 0x12602484a70092) (w 0x3a9c6ac8bfb122d 0x12bc48e84b11bf2 0x129c4ae8d1511de 0x12447b801110c6)) (q (w 0x23c400d809f0e96 0x12bc026409185a6 0x22a41ac88bb1192 0x23c2026c863000a) (w 0x5c47c182570d9a 0x24484a887d063a 0x6c008886305ae 0x22a402488f706b2))))) (q (q (q (q (w 0x50c3704091800a 0xe6c07a895908e6 0x1b2c50f8af90c5e 0x20c441a8b210fee) (w 0x31bc12b8b5f105e 0x23b4256809d11e2 0x4443182d70122 0x12447b83590036)) (q (w 0x3f8a048c0051152 0x60c4cd87d10f82 0xf2456781670362 0x20741ca887d0636) (w 0x1d143a886cb0f62 0x27c41788350e52 0x23641ac801b05ae 0x12447b82570122))) (q (q (w 0x4443180051152 0x21f425482848133 0x1d143a887b1103a 0x188480d801b013e) (w 0x1a44610801110c6 0x22a41ac88d90132 0x24402488f7000a 0x16247538e16813b)) (q (w 0x125445d85970f7e 0x68c43e895916f2 0x1da43fa8ccb01ea 0x24943708c21013a) (w 0x1b8c348871b2036 0x188412b80990e16 0x4443182d7013e 0x1445483590036)))) (q (q (q (w 0x12447b809111b2 0x20bc67a88ba8133 0x23244768c010152 0x31dc00f801d0496) (w 0x264478804311ea 0x12447b809111b2 0x12600880051152 0x18ea048c0110161)) (q (w 0x1400e809105c6 0x23d4024801b013e 0x7c46484a70086 0x12ca00ec04311ea) (w 0xd12021c8ed1e6e 0x9ac021809f199a 0x23c444a80051152 0x6c43182d7003a))) (q (q (w 0x266402640998022 0x10c25380990306 0x74478801b05ae 0x2254135801110c6) (w 0x14454804905c6 0x23bc7d68c288087 0x7c47a86a1014e 0x23c443180051192)) (q (w 0x1241718097003a 0x4400b804311ee 0x23d2026c01b013e 0x13400f8065080a) (w 0x10c47b801d1192 0x1484260401f894e 0x28c2dc86831192 0x23d41ea839b0d42))))))) (q (q (q (q (q (q (w 0xc8c4dd872b0ed2 0x1d3c3a987510636 0x23b453c80771876 0xb5c02188f7003e) (w 0x7447882570036 0x9ac29a801110c6 0x22a402482e3112a 0x138c049401f800a)) (q (w 0x27c00f82f30087 0x13602480110036 0x13447b8a091995 0x7447880051152) (w 0x4400f887d10c6 0x23dc3508420809b 0x22a443e88ed011a 0x744788863000a))) (q (q (w 0x6c04f801f05e6 0x11c02680490022 0x44431801d11e2 0xb8c033801f10fa) (w 0x239a002c0490122 0x1447940118106 0x19445328cf28037 0xbd200ecfe90036)) (q (w 0x34ca00fc00508c2 0x11e25f84c100ba 0x362de800d0b75 0xc62024c0b512c1) (w 0x3efc026c3110876 0x7d4012804e80cb 0x38c6d3406787c2 0x20c01280778012)))) (q (q (q (w 0x1da046c379175e 0x2340fa83110206 0x20c5d783e100a6 0x4dc6d3407786f2) (w 0x69c0b1804d0632 0xde415a808300ee 0x1de10c8642809b 0x22046c64f0035)) (q (w 0xf84167805300ea 0x20c15a804d0326 0x19c1bf404d86f2 0x137c6d3406787c2) (w 0x1d61bc8ea905ca 0x4152048c7e511e9 0x2bec4044093800a 0xed4049864f1ea6))) (q (q (w 0x137c25c80b30996 0x40ec6d3854b1732 0x13c08280270202 0xadc032816100f2) (w 0x13403380c51d8e 0x242027c08306f2 0x13c189831b056e 0x13403380c51d8e)) (q (w 0x362a032c08306f2 0x1f245cc894f1226 0x21ac33888211b4e 0x31403289111b5a) (w 0x134041806700ea 0xde402783130636 0x15ac6d3404d800a 0x7a40f5891d009a))))) (q (q (q (q (w 0x13401b83790106 0x14c0818008809f 0x3b7412183110632 0x134019804f056a) (w 0x1aba004c3790106 0x267427b404d800a 0x3dec208889c809f 0xf6c1e54053800a)) (q (w 0x19e445861c80cb 0x383c691845f0b75 0x1d62f386a30d02 0x4441a482131e61) (w 0x1a8c7428075045e 0x2f4203ac5e715ba 0xe2048cb990d2e 0x243203dc07b14ee))) (q (q (w 0x3b4c2ba40938c6a 0x19bc27b890d00e2 0x19344058a0313aa 0x171403a808311ea) (w 0x25e00d8be30bd2 0x429204cc07511e9 0x25c47988f514ba 0x25e00280750b8a)) (q (w 0x202c4dd84a7032d 0x27604188c30c9a 0x2774452879b1145 0x275404184a7121a) (w 0x23cc04e864d1016 0x163c1d7848b07ea 0x25c2dd807514ce 0x2434728409d800a)))) (q (q (q (w 0x193440589d50c6a 0x20c04e81630036 0x27604b85bd00ea 0x286418d80931ac5) (w 0x165467b858f034a 0x16ec03a80830cee 0x274758800d1a9a 0x18cc27d400d812e)) (q (w 0x6fc0de86350846 0x116c03b83f70262 0xd3434f8bef0fc6 0xf9c4bc83ab1e46) (w 0x299c2c98c0d14d2 0x16ec03a808317b2 0x25c04e8d4d1d62 0x3447a4077800a))) (q (q (w 0x3600d807700ea 0x1ec6d38bc10b1d 0x344b38b99191a 0x20c04e8eb11a9a) (w 0x39a400e400d812e 0x13ac48680270812 0x35f42b384a70882 0x2e6434f80831dc6)) (q (w 0x15471c829480ef 0xadc464801b160a 0x243433a82b1003a 0x20c34f8b91094e) (w 0xa9c761801c80f7 0x129c486807b011e 0x16ec6f4816300ee 0x24740058eb10b7a)))))) (q (q (q (q (q (w 0x25c03a80830b56 0x145cc869f001a 0x79c24289a680f7 0x25c48e85bd0b76) (w 0x190a049c69f1722 0x16ec12f8077196e 0x29d448e8d5903ce 0x1d40498d7d0962)) (q (w 0x1ec5cc869f012e 0x269a03bc097089e 0x16ac2df8643041e 0x25c1f4848b090e) (w 0x16ea03dc005001a 0x116c5544093812e 0x20c0498f230052 0x72049c077012e))) (q (q (w 0x1448682f71bf2 0x22c458288a4803b 0x2740028896813b 0x30405e82b700aa) (w 0x29d44868d59003a 0x16ac206840f094e 0x4e409789410126 0x1ec4bc80391722)) (q (w 0x20c5cc869f00ee 0x76002800d00ea 0x24444598c4f10d9 0xcc0f64077800a) (w 0x7600e8033806e 0x27544ee8b0f1149 0x23d416f8a5b121a 0xde0418c83094e)))) (q (q (q (w 0x1cf41ca81ff04b1 0x19cc191826b058a 0x178c4548535112a 0x1b2c4768099214a) (w 0x202440a89d5127e 0x20c473864d1016 0x7400d80370356 0x763108075001a)) (q (w 0x7600e8097089d 0x7c01bcd590b79 0x144414a401f90fe 0x151c758902b2082) (w 0x146b1831b003e 0xb430e401f91ea 0x1ee35c8ddd19b2 0x19e1ee80670239))) (q (q (w 0x9cc01d8eb11151 0x1b643f6806700f6 0xb6465e8df10ce6 0x23d4295852910c6) (w 0x28ec00f88d91342 0x280c4ea872b12d6 0x193440588111012 0x239c47686890b5e)) (q (w 0x7e00288f30106 0x344033842f0a15 0x1bfc3c286f30076 0x1b544d48dc71d62) (w 0x25ac51d88a90bc2 0x2d0419a83330ebe 0x202c408880909ae 0x211c32682db1ac6))))) (q (q (q (q (w 0x1ee47a85af11b2 0xb7c15881930c69 0x2bfc268889500f2 0xa841138d248127) (w 0x104c1398307072a 0x1a7c45483530646 0xa8a04cc2991b4e 0xf74692892906b6)) (q (w 0x20413788eb04da 0x152c2818099112a 0x1b2c4d48dc70126 0x1d6c4b5893f1476) (w 0x202c4088809102a 0x211c32682db1be2 0x1a2403d88d911ea 0x188400f801b0356))) (q (q (w 0x25c00e800d11da 0x22f404188e700ea 0x7404b8621003e 0x21f200fc075001a) (w 0x7c03a88f5167e 0x1ae4379806680f7 0x3ac436c86d50076 0x14a4636833715a2)) (q (w 0x275434485af0a56 0x21f447a808311ce 0x28ec03d88d91342 0x202c408880912d6) (w 0x23b404b86210c9a 0x239c03a800d003a 0x14479801f0106 0x48c780401f8956)))) (q (q (q (w 0x1e1421785070a16 0x28ec36a89a90dfe 0xeec1e1875f12d6 0x202419183350666) (w 0x29446f8880b1022 0x2364476864d1ac6 0x243447388f51192 0x7400f88f30106)) (q (w 0x142d78075001a 0x7600285ac801b 0x213a00fc00511f9 0x14442403b800a) (w 0x1d600288d080cf 0x244203dc00511c1 0x143544093800a 0x266002890a812f))) (q (q (w 0x241204ec0051139 0x1435640a3800a 0x2be002886a8153 0xbda058c00505f1) (w 0x147d840b3800a 0x2f600282f4816f 0x18f2060c0051fb5 0x1427e40c3800a)) (q (w 0x160028500818b 0x24e40e78da91761 0xb4443e40cb8336 0x542cd80ca819f) (w 0x35e00688f68197 0x18e206cc5390131 0x166c45c40e385be 0x3b617084ec81cb))))))))) (q (q (q (q (q (q (q (q (w 0x1f205fc2c3017d 0x20c250407d8586 0x24e44380928107 0x1dba07ac4ff032d) (w 0x265414d41018bfe 0xbe292802e8207 0x239a087c4a911cd 0x385c4734113895e)) (q (w 0x45e21c88e6822b 0x239a091c43f11cd 0x14ec4734127887a 0x36e06d88e68257) (w 0x239a096c51511cd 0x143c473412f8a7a 0x4d680888e68263 0x12e209bc4ff0881))) (q (q (w 0x13fc003413b89fe 0x4f627f8544800f 0x20320a0c0291ccd 0x20220a4c64d0a4a) (w 0x18420a5c80b058e 0x1eac4bb414d9b36 0x9457e41518d46 0xc347948fdf0c6a)) (q (w 0x16ec246869f086a 0x23fc48940258b7a 0x945c887bb026e 0x29c02680430766) (w 0x16f42dd800d0022 0x1f0402882b0804b 0x26740a888f4826f 0x41347ef4151801a)))) (q (q (q (w 0x37a40f384350056 0x2e442de891d0b76 0x56e5cc869f1b4e 0x576290867b1ee1) (w 0x58e2e2815b1e4d 0x135a0b6c04d0841 0x58c0b6416f8a4a 0x34ca0b1c15110fa)) (q (w 0xcc793416d80b2 0x47a0a8c15102c6 0x2c14283814d00ba 0x23242a585210636) (w 0x25dc56d8add0ba2 0x23b447a88ef1f66 0x1d7c00885c51b8e 0x28ec408896b1016))) (q (q (w 0x193440a86cb1012 0xb6c423411f908e 0x47e4ce811f029b 0xac405d81bb0115) (w 0x134402a80792092 0x20244dd8a3b0982 0x322045c2e11016 0x1d7c3fe850904e2)) (q (w 0x3b44045864c8177 0x34c435185210a96 0x2b6c56e89770222 0x23d47d988c90b8a) (w 0x22e46c899d023e 0x1d7c05d842b0a0d 0x32626e8ec48177 0x16dc55283a515a9))))) (q (q (q (q (w 0x3562088c9250eda 0x3f0c148829505be 0x47e19f8e2d13ca 0xd618b8aed0069) (w 0x36d20b1c12b0055 0x3d7c18841798d46 0x4bc0b1417f83aa 0x6166848dba82c7)) (q (w 0x5fe222817f18f5 0x1d82074c23101d1 0x20bc0c241878826 0x49c2dd41859042) (w 0x339c0b5847a824f 0x15d476685b30a36 0x1f843148aef1262 0x25943f9882d0f8a))) (q (q (w 0x98c3fe8a6b0e0e 0x65e08b802a8313 0x16ea0ccc5bb0a26 0x18344e04197832e) (w 0x18640c78e88833b 0x48c2dd418f86de 0x48c60981348247 0x45c2e0413581b6)) (q (w 0x16cc309842c833f 0xc0428441a38b6a 0x69e4ed88ee834b 0xe5c22281451bed) (w 0x6a618d8f5f072a 0x15d20d6c1a10f81 0x1f244fb870904f2 0x6c1628894835f)))) (q (q (q (w 0x4e412083888363 0x64c75482b1039a 0x6e650080a88367 0x22f40ddc1930f81) (w 0x15fa0dec4a70c6a 0xb6443741bf878e 0x72616c8862838b 0x6c415b81bd0036)) (q (w 0x6e60dc8682839b 0x37d20d9c1770365 0x2f72062c0c5075a 0x341c1bc8bc50486) (w 0xcc0ad41cf9346 0x56e03781be8067 0x22a40dfcf131129 0x75e83f8f6083a3))) (q (q (w 0x2a450085c50036 0x23620ecc6870d06 0x3f1c5af41db9b5e 0x20455741e99152) (w 0x225442381a706ba 0x195c40986fb1176 0x20606280551ea6 0x23b459c83fd0bf9)) (q (w 0x7ae47788bb11e2 0x734040907f1d59 0x1a1c2e28fb30036 0x7ac0d3408183b2) (w 0x7416f8136834f 0x18d4005898b0342 0x20444b585c5034e 0x6c0e68fb30cae)))))) (q (q (q (q (q (w 0x7ac02181a683d7 0x21fc32b881112d6 0x3ecc34385c50102 0x20600d81cd03b2) (w 0x162445d85eb11d9 0x22f40b0815f003a 0x25ac31a8f530886 0x195c40588111406)) (q (w 0x179c2dc801b039a 0x1c406280810d0e 0x1cc0408f790d0e 0x12d44d988948103) (w 0x3e8c5d740c591ee 0x69e0dc8eb282c3 0x35b20dcd02703b5 0x23620f5c1db0a9e))) (q (q (w 0x24fc5ab41ed9be6 0x76a0f7c6511012 0x1cc0ec41f59392 0x7fe1ae889483b3) (w 0x18d40ff81950b15 0x9bc02442018b36 0x23c43fe807d100a 0x1bec46c884711da)) (q (w 0x265432b880b1026 0x734100805520c2 0x20400d88951f66 0x119c403404983b2) (w 0x131c0ff85f907a2 0x2040e680bd043e 0x5c00d81d91f66 0x19840fb40178092)))) (q (q (q (w 0x4dc1468165042a 0x2e31a800b0342 0x23c2024c2df0379 0x23bc476886318ca) (w 0x73432b88110fee 0x5c0e7800b1f66 0x1242e2801b03b2 0x1cc2538687002e)) (q (w 0x3c9c572801a8017 0x3ecc005829502ce 0x5042fc400b83b2 0x1cc037815b0d0e) (w 0x2040ec8fb30016 0x5e18685c28017 0x1a1c7bc85c503ad 0x2e039800b0036))) (q (q (w 0x6c0e684a703dd 0x23da039c00b067e 0x194440489af0372 0xcfc00d81cd021e) (w 0x8b42ad407d8016 0x1a4434786e31b56 0x1b2c1ca839711ee 0x2064048815135e)) (q (w 0x1f20a0d02711ed 0x124431407d894e 0x23c440a86cb1f6e 0xc6c03e8fb300e6) (w 0x16d20b2c01b0016 0xbfc37286b90856 0x29ac0aa837b04e6 0x23646e385191cba))))) (q (q (q (q (w 0x211c47888a911de 0x20443fb880b0fba 0x3c9c32b88091476 0x195c0b28011067e) (w 0x734005807d1f66 0x25643c541b98036 0x51445686e10daa 0x211c47888631cbe)) (q (w 0x12409288ed1342 0x6e42f680251ea6 0x280c4b58a3b0d96 0x2044404881502ca) (w 0x6c0e686571016 0x348c222833f0636 0x1cc03e8fb30022 0x742039c4a70016))) (q (q (w 0x516005801b067e 0x72c48f82730d69 0x9447681e515ca 0x397420988ef0bda) (w 0x22a445d88f11b72 0x25ac4058a031012 0x195c40a86cb1022 0x3ecc0a285f502ce)) (q (w 0x1cc0ad8def00fa 0xc6c19f8d230a7e 0x2e0e6801b0016 0x32a039c0e91319) (w 0x1a2c530407d85ca 0x5160ed80cb83da 0x3c600083a501e1 0x3c435a80450ff9)))) (q (q (q (w 0x4cc5eb84d1124a 0x28ec4f587eb0d22 0x202c404875f135e 0x53c0678f530ca2) (w 0x6c078c10f0c6a 0x23dc66482fb0016 0xd4c0c98dc882cb 0x28ec348882b09a2)) (q (w 0x194463b8809135e 0x18d40678f5301e2 0x594005801b1992 0xb943bb40f191ee) (w 0x2d746f88263112a 0x6a44d1416590fa 0x371c44a83270326 0xdec28c884704c6))) (q (q (w 0x3c9c5ae81651be2 0x4434488f111de 0x202c50182fb10fa 0x202451d88110fee) (w 0x33c32888150d96 0x3d4c0788f550c6a 0x59600d84a70016 0x25e4245810b0b1d)) (q (w 0x12c2fb898f06a6 0x2d40c8410b8016 0x53c44a88ed053e 0x24fc408896b1016) (w 0x21f447886511012 0x202449f810b1eaa 0x3c47a980cf0ca2 0x53e005863502ca))))))) (q (q (q (q (q (q (w 0x134c44a810311d9 0x24fc51d810b029e 0x2c06786511012 0x3c431a81651ea6) (w 0x59431a80f10096 0x6c0058c830036 0x12e13384548017 0x23c44318f371a85)) (q (w 0x7f47e18d1881e3 0x399409480728207 0x1ce5778ce30bfe 0x42e1f984e102c1) (w 0x1ca094cbad023d 0x5ac3ee87f7135e 0x202c408880902e6 0x53e168864f15be))) (q (q (w 0x1b220b0cbcf10ee 0x65a08cc5510232 0x256454a41659266 0x66c00e416b9ab6) (w 0x125c6fb86308323 0x18ba0cbc9590327 0x8946fb85db19c2 0x1b844ac82248353)) (q (w 0x6e61e08e3d0516 0x2ab2052c33f0149 0x2941e641cb856e 0x1fe44d9888e814b) (w 0x65e3c78196839b 0x40a0e7c37b12e1 0xcfc6ca828f05d6 0x250c39d86de8207)))) (q (q (q (w 0x205c196804b04f6 0x213454f805f0776 0x1f44dd87430d96 0x226c405881504d2) (w 0xb4415f8651123e 0x233c06088830356 0x18402d84b68183 0x67437286e107d6)) (q (w 0x18343058ad10e36 0x34b440489af1376 0x19344058a030e86 0x16e3fc8c9f05a2) (w 0x1ca0b0c1611199 0x75e72e8df102aa 0x75c44082d1039d 0x378c127825508a2))) (q (q (w 0x1fdc4d786290c4e 0x204440489bb0fba 0x16c0b0864d1016 0x30606083fb00b7) (w 0x237446f814f10f1 0x30647b80c1029f 0x12c03c83e30155 0xd4c372877f0ef6)) (q (w 0xfec671870b0f5e 0x1ccc3d140ab8af6 0x1fdc025898d0c52 0x20c43848cb90fba) (w 0xeec055882f105a 0xec1b4805f1526 0x2640c4809d00fa 0x404057807b00ea))))) (q (q (q (q (w 0x23dc04c85d500ce 0xee17d80c10146 0x15642d980e91b75 0x1f7c417826702e6) (w 0x6bc48f8ae5140a 0x23ec4418ca105a2 0x53c02d90571206 0xeec025405b91ee)) (q (w 0x27650187fd0ae6 0x38d40ab8cb90fbd 0x1c8c04e87d30186 0x249401886e50eda) (w 0x11e46f98de30e16 0x2642ea8189003e 0x1e4c12340ab8146 0x1f2404e87f7158a))) (q (q (w 0x2ac417882d1062 0x7c033810108f2 0x26403a85d500f6 0xec02d80a311ee) (w 0x237a00fc2fb07f6 0x2b44039403b9eda 0x15e02b8b1c80b7 0x5d2033c3bb124d)) (q (w 0x1ce26a8b7904aa 0x1c2c372804b18e5 0x20244d78de313d6 0x1944408896b023a) (w 0x115c22c84be80eb 0x1adc4ac8ac280f7 0x3f7a04cc9250dc2 0xa649981650052)))) (q (q (q (w 0x1e3c4ac8ac30325 0x280c6ad809d8dc2 0x20443fb880b1376 0x1a2c32688150d96) (w 0xe6a051c5570c1a 0x2c12055c1250232 0xc841ce80f301ee 0x6a42ec8224815f)) (q (w 0xe6c10183968183 0x3a61f6858e8187 0x20fc67e870b1c69 0x4062288ce081ef) (w 0x1b54080807b16f1 0x2842be8b0680f7 0x8240a381b700d6 0x8418f8193073a))) (q (q (w 0x1b84386878f00f6 0x26ec12b80af0156 0x204439587f71016 0x28ec4d088150d96) (w 0x8630486511012 0x3d2a035c31d01a5 0x26bc49f883f1a9e 0x15cc10286d480f7)) (q (w 0x3841dd83950516 0x1b9449282730d72 0x280c30a8d731be2 0x1a3c40a86cb1016) (w 0x202420989af0dc6 0x202c4dd8c2b0ca6 0x194c40489af107e 0x2ae2938fc48143)))))) (q (q (q (q (q (w 0x2ac6158ecd0da9 0x160478004815f 0x69a069c00b1191 0x7c61440e1867e) (w 0x33c328880b1406 0x17141c380e1003f 0x3c9c00f41198016 0x46600581191d66)) (q (w 0x387c02a82b71609 0xac10f8f5f052a 0x34c00585c5003e 0x1a0408ec1190a42) (w 0x464097812b1ebe 0x11b408e41258152 0x1a0208ec119070e 0xec00f414f867e))) (q (q (w 0x76c030836301ce 0x27246448b051012 0x53c067865110fa 0x2c08c8521023a) (w 0x49447b82fb0152 0x16c477401f81a6 0x20443fb880b0fba 0x23c46968809135e)) (q (w 0x23dc43e880b1406 0xee06782fb0ca2 0x384236813d0225 0x2c2e283870076) (w 0x3c9c01d401f803e 0x7e054801f029e 0x7c50881e911ed 0x1b840b5401f8036)))) (q (q (q (w 0x232446c81330146 0xb141af860d0c16 0x28ec40589bb1406 0x195440a86cb1012) (w 0x16e5018a948077 0x3866a080a50de9 0x22ec5b4862300b5 0x60c2c780e907a2)) (q (w 0x1e0c49f803b01c2 0xb1440588111012 0x2254530835f0caa 0x23dc00588c9003e) (w 0xe0c5bc403b91e2 0x2a5445d891910c6 0x1fdc40589bb1406 0x28a02dc64d1022))) (q (q (w 0x2464267886305b2 0xf041dd895d07c6 0x1e5c02d89590516 0x1b043708a3b0efa) (w 0x2364326871b1012 0x183430588c90af6 0x28e580864c80b7 0x161a070c4dd01d1)) (q (w 0x100c1e8858f0322 0x204405187830c46 0x3844ae864d1176 0x232447b803b00b6) (w 0x59201dc8f10016 0x6e44f580c101d6 0xd8c38588d903da 0x26bc347835317c2))))) (q (q (q (q (w 0x218c49088ba80b7 0x3e72051caf90146 0x28c02b8847011e 0x225402d80a510fa) (w 0x1a3c1a9814106be 0x26ec3fb89af0076 0x193440588111012 0x23c400588c9003e)) (q (w 0x4ac792403b91ee 0x225202bce0f025e 0x22a41a9835f0252 0x26bc0f68b5f0d1e) (w 0x2c637864d1012 0x7c02b803b11ee 0x18416a401f8152 0xd7c2ad809901ee))) (q (q (w 0x1a3403a8d2d06c6 0x2b444f089b50c2e 0x23b4637887d0e16 0x20444b588c911e2) (w 0x202c5018809135e 0xec00f80cf0c9e 0x7e00d800b11ee 0x17447b881cb0ae9)) (q (w 0x26ec56286d50a66 0x1edc326880b1406 0xadc0ae403b9192 0x193440589bb1ab6) (w 0x19ac01d80eb034e 0x238c19f800b1192 0x17c13e80d480b7 0x1b2c02fc3eb1ab6)))) (q (q (q (w 0x205413389bb0e86 0x21f4046891f1016 0x1b94386805b019e 0x232430a8d730d16) (w 0x23642ac85570016 0x69c170815c80b7 0xc4c44a80db023e 0x26bc347835306be)) (q (w 0x193440588091376 0x1d600588c9067e 0xeec03085331395 0x1b843dc804b07d6) (w 0xd840bf86db0dca 0x26bc025c68f06a6 0x99c4dd87430fba 0x23448f880b1012))) (q (q (w 0x16c03a80cf10fa 0x155c00588c90cd6 0x58a02dc8d90ab2 0x17a030cf6918ce) (w 0x35cc34586e50e1a 0x99c2ac85570c2a 0x1f744d786cb0096 0x205413389bb0e86)) (q (w 0x23448f880b1012 0x16c03080cf10fa 0x2c464801f0cd6 0x12e46c85590aae) (w 0x348c4e584450a65 0x1b2c35c803b0776 0x247c40a827304e2 0x2c464866b011a)))))))) (q (q (q (q (w 0x36f4431403b8f6e 0x356a02dc2d90362 0x202c40a89bb0d96 0x1b9402d808d0076) (w 0x232400f86151ae6 0x23642ac85570016 0x12c0a088a91426 0x77201dc04b1906)) (q (w 0x44471a87311866 0x2d7c73581591a06 0x25ac4d785811b76 0x20444048a030fba) (w 0x26b46f889b31016 0xec47684b50c9a 0x23bc46c85570ab2 0x2ab42ba403b8226))) (q (q (w 0x126472a404b8ba2 0x298c1b9828b0096 0x10ac37483e5077a 0x1e0c365872d0776) (w 0x26ec3fe884b1b32 0x204440988151406 0xb1432882c51016 0x211a02dc57b1192)) (q (w 0x1b5427a85271446 0x280c050804b1152 0x26ec61588150d96 0x71c431404b9016) (w 0x12c16c814d00bf 0x16a025c8c90c9a 0x12c44a82c50abe 0x1b94376878f0efa)))) (q (q (w 0x1a2c30a8d730d82 0x23642aa85530c42 0x17c423404b8a9e 0x163a02dcad91d1e) (w 0x22a448e81a10216 0x16c40489af16be 0x7c02589b3112a 0x153c46c800b11de)) (w 0x4b8076 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,59487313999912300347786368258323308585),(3,734173611150237787),(4,1148556459149582519),(5,2072789),(6,17114734827),(8,2089050),(9,14648246068981929533491),(11,8671010159969147633827),(13,120),(14,131957033337000),(15,17047724272),(16,164715443186777187412678794213670278070313),(17,224855228514332),(18,77077728922108319304704181),(20,9335110968167892222042),(23,31608652914097814383393942218866687913352927346709),(24,222656339492894),(25,77078356115912626026242229),(26,1053945679448416410),(27,129758144037029),(29,76776124651942389540970586),(30,5679758057313661730065217503830024),(31,1270046982769172501),(33,140203236450487),(35,102762089250983202271731730),(36,117110270763177),(37,76776124651999564548481119),(38,17249042672),(39,208922914226301),(40,13020446871),(41,12215058489),(43,1153060608599826522),(50,4464575984432985866295),(51,25692551669660033990508562),(52,873797844385112213),(53,52178446091567276756332044664770592821),(54,846777347407585433),(57,7464649727700932872029064166416418),(59,1135009371954053173),(61,68623971425746554798493502729877905458),(62,8855477597407708258457),(63,927844889882189994),(64,113950629850039493792858168),(65,9408686257138436579481),(66,1540281106178695199),(67,23576045938027306682605586),(68,873798943896707223),(69,5172611206760758424999701288788077),(72,77682892808186038754705595),(73,1135006073419169900),(75,17249059068),(77,8744716069821694279861),(78,7464808181607076608694477899677724),(82,76776124656503170081972405),(83,1153061708111863994),(85,1531273906789720093),(86,8855491066420986871864),(87,117278940115682214432907317),(88,101716906541208),(89,101717040758936),(90,1612350795918270511),(91,58639912838315223733813410),(92,6288126397753543026389018359554098),(93,1032474334998084107652286603308),(94,7859159752197920850084),(95,1441182120549802009),(97,792373507637284014229966618656),(98,1144042963649085561),(99,71032214168626262086713493),(100,1040449723704975513),(101,14094276342698436419647),(103,12080586809),(105,2072660),(107,16175161470),(108,131953610063929),(109,102814874558554),(110,208923316428859),(111,1540348726613565465),(113,8560113508450185797768),(114,9408879919618994905257),(118,9334971336238478729369),(120,89469366124565920641122340),(122,12544920993785147252809),(124,1878069770197835800),(127,940945655644488539371551129641),(128,102761830978570466076491804),(129,5132036484032476596724663793778844),(131,10805772437),(134,77380144848958513820844200),(135,1744986),(137,1761370),(138,1327194),(139,129206375243866),(141,1441184869865881631),(143,76472380365899293970047128),(144,68623971410890367263769360730253762585),(145,129758144258138),(147,129758144356442),(148,76472491145444577565401269),(149,139103053652058),(150,121509659238490),(151,139103053258842),(152,122610379219034),(153,1720563082667417631),(154,8892393622245230207066),(155,7896080263042750005400),(157,117661972586587),(160,17047175231),(162,1720492717614555227),(164,563016481123295317),(165,113945317268822605552902172),(166,10201538617),(167,1153060608666984629),(168,1148536114761277492),(173,8117526771866264838297),(174,102768177433229580668674133),(178,1139539909885001818),(182,25692219515670119061856277),(183,4612231004015783534648),(188,1148557009375158455),(194,8518926508086559994754101569749036),(195,227075257024571),(197,886472674627851054566368518217),(198,954863185084186687),(199,69825901027375),(203,960752695830175122421360869404),(204,8892393622245230215258),(206,1765480880501809182),(207,1062978718434410586),(209,7343049355335212795869379200303146),(210,104575551798932478733279283),(214,8523359633541422145688),(216,1491001),(217,628929761796811337279447785608),(218,14353287334229588009006),(221,7896035226495780937880),(222,959367887982076073),(223,12214804539),(224,1747438440150294556),(225,1441218405373247533),(226,1144006672785547321),(227,118209782292633),(228,11275280441),(230,72544183207967431637016660),(232,12483739769),(233,8670811988390464225443),(237,1720492713923272766),(239,1058463022971060378),(240,1531292598890307604),(245,7748737187786591752495411304816727),(250,7895778487226925039672),(253,89464975092337560468635673),(262,14463967798671845343323),(267,167680623869980),(272,7890798281476144283454302411104286),(273,208922914275453),(274,7464768567526741948844504399462428),(276,1914091971288031279),(277,792373507637275007030577659936),(286,9445818463007631278248),(294,127007083274398),(314,1878102211830980715),(331,129758144405691),(334,107605835413450544845873187),(340,102266796671027),(345,1878102211830652996),(351,8120623157),(356,207273646833789),(357,819747501359702073),(402,1540340482491244631),(404,1044962119962255511),(406,1387139475112828948),(411,208915598319661),(426,9372081028507381202968),(437,1720444883556589615),(440,21104030033893782720988294599976140828),(445,113945723119710774787432504),(450,139650796044470),(467,1914070528260866115),(468,9335133493865227919517),(476,8458710699116307488826641302667292),(491,1540300897388191817),(504,127008023011494),(508,9334894773944160854171),(511,23576488718443417216237598),(515,127558852468899),(517,59157136450922666026787890048545521692),(521,27716444195),(527,140200350539935),(528,140754602877111),(531,9371905357332434174073),(551,129758144422075),(560,959370086871015577),(570,126045755457431397817032763),(571,1477241706377764937),(575,56494644202893744638279983109465374738),(588,831994842449396930543895257113),(591,128655343722617),(598,69825900961833),(602,139653682085999),(612,8855491114249071943764),(619,563016480049291320),(621,9408807862024956977305),(622,127008022913191),(654,4612231004014105788445),(664,3431499767861028945948),(672,1387175209240772653),(688,855784546662342809),(694,7342970121430263846237767754678306),(722,382843905034723349),(743,1486240109874995269),(745,1747465382212231196),(762,959367338091905177),(763,129205368479907),(771,13578415989046484197455),(779,1720571878760570959),(781,33854018603831621241389086),(783,38085258972482823352860702),(789,16913350765),(794,1745058),(795,229256563875893),(804,1144052856032034879),(816,140202095337647),(825,1824166764683681836),(834,873797844385079445),(856,213859441066002),(857,563016481123008565),(858,216058464321554),(859,216059135492124),(860,218257487577106),(861,220456510832658),(862,161082882932754),(863,220457182003228),(864,224855362748446),(869,3547457),(874,213310356422684),(875,2878034374362090684444),(876,217708402933788),(878,222656205258780),(880,213860246470686),(881,210015244378174),(882,217708537167902),(887,3252501),(891,210015244632111),(893,3514649),(895,3186971),(901,210015244656687),(907,3252517),(909,210015244443679),(910,69293758047160790948467864244087668764),(917,3481897),(919,3186987),(923,8855473075662380572712),(924,7748821341412801931671571618168862),(929,3416373),(941,3416379),(943,3416411),(944,1860200505545285666),(945,1751961284318208030),(954,3252549),(960,12175328522440708546626),(961,3481929),(962,3187019),(963,107605171330660042675683368),(973,66526628192329),(986,121504424468540),(993,828761848514101396),(1002,103372012978046321784741958),(1003,6491123774565774360724352868352029),(1006,3416427),(1011,37480832969676653955743772),(1013,210015244501039),(1019,3481969),(1022,3416114),(1024,129758144110765),(1031,1486237360290619461),(1039,1711499815500619836),(1055,210015244476447),(1057,563016479579480093),(1068,563016479982395465),(1069,1085494517078352041),(1072,1040440378393026711),(1082,1711436583984865309),(1087,959370087005331609),(1092,14094753694017871347743),(1118,117110136447129),(1131,4686017992405652463672),(1164,127007083389097),(1165,100066833408057),(1166,1761442),(1167,8120631346),(1170,215509513912350),(1171,2877989338365145890834),(1174,208915598770229),(1177,139104127639708),(1178,1603410124433064061),(1179,14353287334229856444462),(1182,23892107372),(1183,3383607),(1188,15495837047796296826933),(1195,12618144953603627343897),(1196,213312839983132),(1198,14228717637),(1204,186926976696405),(1205,3481959),(1210,563016481055899684),(1211,140204713058526),(1215,1711554783766814749),(1220,103366240927781),(1221,127558852714679),(1230,15704498285),(1232,1540287703517159503),(1236,1612476689999913039),(1237,8744603467185351049364),(1239,3383679),(1241,69827109437495),(1245,3416405),(1246,33551196717980477080977436),(1250,1040432131384615062),(1251,11584834533905645584426),(1253,544986138151518264),(1258,3416445),(1260,563016480049299512),(1262,208915598639163),(1269,227057674674255),(1273,25703686199),(1275,3449209),(1278,4464440851152175808532),(1280,139104396091548),(1281,3416421),(1282,572023680512278584),(1283,210015244394575),(1298,139650460467263),(1309,3383639),(1312,210015244501047),(1315,1135009372893061174),(1320,66526628192324),(1324,69827109306430),(1326,3121273),(1328,210018935758942),(1333,3383346),(1344,32342123319906909152313362),(1354,195720318197833),(1358,1387175209643450404),(1361,1711499812279394396),(1365,188029843726358),(1368,195720653922372),(1381,195721458982985),(1382,1612358492768493606),(1384,27984830499),(1386,1612358492768493638),(1391,66527701696548),(1393,127006882062499),(1394,8121057316),(1404,1657386792662171689),(1410,544986138151419924),(1414,11363464596172608708628),(1420,1414164371814653978),(1431,69827109437534),(1435,9445818463005818871979),(1438,139103993028781),(1440,563016481123303480),(1443,65289853400927223680278664),(1446,563016481458847800),(1452,1720444882751512635),(1455,210015244632123),(1462,1657393389933281360),(1468,1657386792527724585),(1470,195720653414436),(1487,842274297670394025),(1496,1040435979876753577),(1498,1080980467190964308),(1501,1058450378654703779),(1502,1720444883825385566),(1510,16107151469),(1515,1540300897656692806),(1521,132507057873052),(1522,140202632241327),(1524,563016481123041336),(1526,9371900821843076685915),(1533,127008023109798),(1536,210015244501051),(1548,11806479191216354689072),(1553,1058449279075770522),(1557,186923084324941),(1561,195720250761257),(1564,27984879669),(1571,563016481458552885),(1576,38386272807148185243189276),(1581,1657386792661942313),(1588,140754602877115),(1589,1720444882952609823),(1590,27985920180),(1604,4464526443736432287763),(1605,108209781791902498289950756),(1612,132506655056073),(1622,23891517517),(1623,191869879681052),(1625,1769983380348567580),(1629,208915598368813),(1630,195721458720809),(1631,15495837047792337354805),(1643,881445951957044213214049804316),(1663,11363464596172608577555),(1681,139101912670389),(1682,31133049908326391303356434),(1686,195720653479981),(1689,3136257265096450080786),(1693,139104396075210),(1695,1720444882751512631),(1702,129758144192687),(1705,68727597793340),(1706,208915598770235),(1707,33618507613225018087701479953782101196122192330780),(1708,11476992165),(1712,544996034964021289),(1713,68727597662268),(1719,856739739850376759401481732117),(1720,27985420365),(1721,1751970081485447198),(1727,115457101651563058035015710),(1738,1139513522209980564),(1740,27984846867),(1742,139654890127590),(1749,210015244001311),(1751,1720444882751512638),(1753,37782953672049479398031388),(1754,140754602647735),(1756,195717969240100),(1757,1720444883825385534),(1758,132506654793897),(1760,1720444882751307807),(1761,1711436583984922653),(1762,1333096279047479334),(1763,1540281106178498585),(1765,138554573168797),(1767,25502392365),(1768,968378385838825631),(1772,2804202359321729925138),(1773,103373488145576027773673492),(1784,991282),(1785,1720444884026613847),(1787,4169315483214023999516),(1796,14463967798669093511201),(1799,1153060608600146101),(1808,112162871140533),(1818,23576045938032805247467550),(1819,129758144291011),(1827,1711436585126027341),(1830,195721459228708),(1833,8120729636),(1834,22971509232241996432949276),(1836,1441211808303480877),(1838,66528037658660),(1845,210015244574767),(1848,1720444884227645487),(1853,116561655308396),(1857,1697925783156621341),(1864,94569275646117),(1865,101167216959525),(1866,14021128878653820608619),(1872,8121057348),(1873,1720571878760570927),(1878,959370086870974617),(1879,103912238424172),(1880,129758144192675),(1881,1139540462862295221),(1890,968374537346662553),(1891,1148520721666203814),(1892,10920801280799883427865),(1908,1657386792662163497),(1917,127558852468911),(1923,14027415752),(1933,963877533245440151),(1934,7896107292886314451095),(1939,16108044397),(1946,1135028614817333413),(1948,1144046258962169919),(1957,945824577541351404649922805790),(1958,963862687354896441),(1972,1153060609002799285),(1996,1040435979809628329),(2001,113262516986039),(2012,68727597834293),(2013,1612347497383321641),(2031,1139540462862434485),(2033,106663500767381),(2045,206720401080441),(2050,139651869827258),(2053,1062978718501658782),(2058,846776247090618516),(2059,1720503715952541823),(2068,968380584794800279),(2069,959373385405841557),(2085,824258248953856148),(2086,121508182917277),(2087,208922913775708),(2093,1135006073419169829),(2095,195721190613069),(2103,846777347407683748),(2107,1035930177400258623),(2112,1720503715952058462),(2122,12483723315),(2126,8388976681),(2130,208919692550252),(2131,4464494909192990515237),(2140,14094267337698205089876),(2141,92369178271801),(2144,1612358492499927119),(2154,1058448727910678691)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2441063 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x38d415a81290009 0x39ac0c1815906a6 0x26bc2c08dbb202e 0x204440487fd12d6) (w 0x3144d9864d1016 0x236402588ed096a 0x154c2a7855511de 0x2982002c00b0076)) (q (w 0x2c201dc89513e6 0x21c42d809f023e 0x1e402283d1055e 0x134426788a906a6) (w 0x28ec600871b0d22 0x202c40487fd135e 0x193414c800b003e 0x1854089804b91b2))) (q (q (w 0x1401d88ef0c26 0x148408005165e 0x16e3268809135e 0x50409480af10f9) (w 0x280c00588950096 0x1a441a9880b1376 0x184c3f589371482 0x34c40489af0d1a)) (q (w 0x20244d78bbd11da 0x193402d800511de 0x130401f8508800b 0x9fc729404b8ebe) (w 0x1ff41348d330986 0x23da02dc9bb15a2 0x12a002c01b000a 0x41c09f404b9376)))) (q (q (q (w 0xa5401c86851fc6 0x79c10881e3070a 0x4c409681650332 0x45c6918fdf025e) (w 0x49c69d81230b7a 0x17e00f80050bce 0x1862f38eb10229 0x21f203ac005003e)) (q (w 0x289415488a9138e 0x179c2de81d500ea 0x202c3ad801f000a 0x17e02f80cf0ca2) (w 0x57402382e1108d 0x9c01440478a42 0x9c402340279fbe 0x26ec0e18df104e6))) (q (q (w 0x193440a86cb1016 0xa3c0bd88628053 0xac01482b705b2 0x9c097812b0cf6) (w 0x1ac43e402780ae 0x26bc5af8027019e 0x202c40487430eb6 0x22a42f3864d14b2)) (q (w 0x17c00f800500c2 0x14030814101a6 0x9e00d88f7003e 0x1b944dd80130ff9) (w 0x23b4327818f1016 0x225446c82c5014a 0x154c2a785551192 0x3acc29080270016))))) (q (q (q (q (w 0x23dc00f80050bce 0x6c45488f70076 0x225415f887c8053 0x6a01dc01b0057) (w 0xa601d8029037e 0xa446ca82df006d 0x3acc2908b0500aa 0x7c00285e7067e)) (q (w 0x1d8c0e040378052 0x1a1c18d8395060e 0xee29085270a06 0x23b473583ff1be1) (w 0x12fc4ae83bb1932 0x104c0ed86e30076 0x22a40a0869116be 0x1b2c3ad8c2b006e))) (q (q (w 0x20244d7883f102a 0x7c00285e71192 0x9c328880b1376 0xc9420e40378016) (w 0x540e3849d11b2 0x28ec1da895d0b42 0x193440588090566 0xadc431884701da)) (q (w 0xdc16c88c905b6 0x9c005801f0052 0x2362014c01b11ee 0x22ea01bc54f089e) (w 0x27ac23b88d91932 0x16bc310857b0c36 0x1a343f588110f06 0x15da01dc809135e)))) (q (q (q (w 0x1adc0b9832d097a 0xdc01d88ed041a 0x20fc3a18a031152 0x21f40558809135e) (w 0x194440589bb1856 0x300201dc8c9019e 0xec1ac8b190a06 0x20244d7880b0eb6)) (q (w 0xee43e80cf0ca2 0x425438180370095 0xeec2a08a9d0d72 0x130425f8d330b4a) (w 0x2b44055803b1912 0x26ec464887d107e 0x20244d7880b0e86 0x142f380cf0ca2))) (q (q (w 0x2c0148027003e 0x1ca002c01b11ee 0x1c543c7801f892e 0x9e2098e5d030e) (w 0x5d413983bb0d79 0xa672e8df11562 0x3954825852712d1 0xa4433857502ce)) (q (w 0x30ac13b8af904aa 0x218a014c6290022 0xea47598dd90206 0x225429085271b32) (w 0x30ac6ca80550982 0xeec72e81671376 0x19344058a031562 0x1400888f101a6)))))) (q (q (q (q (q (w 0xde47781d10016 0x280482681050069 0x7447b4833f029e 0xde00280370d46) (w 0xcfc1bc8083023d 0x9a01dc0050016 0x2ac401483bb0c02 0x3c9c54a8c2b11e2)) (q (w 0x22a4008841304ee 0x20443fb8a031012 0x2324326880b1376 0xb6c1ca402791de) (w 0x2494378822d00c6 0x1ad435d85d10296 0x3bc06682fd0852 0x69413980bb0776))) (q (q (w 0x12fc26085090a0e 0x1ff420986cb1856 0x202440a89bb0ebe 0x44454864d1016) (w 0x14844bb854b04ee 0x34c00286a31ed2 0xec0058005004e 0x308a013c8ef006e)) (q (w 0x2fec48e815f07f2 0x24cc2274029867e 0x2445f280390052 0xa619f841f18d2) (w 0xde162835b0815 0xdc30f818b0139 0xdec1128df70c62 0x26ec50182c5010a)))) (q (q (q (w 0x25ac3c187f71016 0x1b2c4048a3b1022 0x36646994037902a 0x3a841a981c3053a) (w 0xdc46c80910d3e 0x2054501893f0d96 0xb14326880b1012 0x3acc47888950b8a)) (q (w 0x148429385231c1e 0x342d780110d12 0x34c0138005067e 0x2cf409d817c806f) (w 0x107c008800b049a 0x1b92023c33f000a 0x2d44d48df10026 0x3654042804711da))) (q (q (w 0x1544dd896b1476 0x2c1440588111012 0x22ec46c82c50c9a 0xdc3cd88f1112a) (w 0x14013800d0022 0x1740b6401381a6 0x40546f8884704da 0xadc44a80f10386)) (q (w 0x36540b380550522 0x1cac36584c100aa 0x202c40888151376 0x1a7c1a9864d14a2) (w 0x4c63480910052 0x9c0068037067e 0x4e0e880d3000a 0x14403489c51355))))) (q (q (q (q (w 0x24cc0f985c30766 0x9409d86790bde 0x198401d80110016 0x46c0cb400b800a) (w 0x34cc3588255063e 0x8462d40258776 0x15dc2ed81011caa 0x2df2010c0250ae6)) (q (w 0x1c543c78959003e 0xadc16d847508fe 0x26a43fe82730042 0x236400588ed0316) (w 0x149c2908e0f04ee 0x202c4dd8a030a46 0x20444b587830fee 0x22a440484131476))) (q (q (w 0x193440a86cb0076 0x4406988f10026 0x7e0028027001a 0x41bc13990bb0049) (w 0x59c1e0806d0ffa 0x181c75086791266 0x54401988ed15ca 0x104c365801f0086)) (q (w 0x23c445487f712d6 0x202c4088809102a 0x34c32685270a46 0x9dc00885211c1e) (w 0xec0028027001a 0x2c053401f8026 0x65a005c03b000a 0x141c285855101de)))) (q (q (q (w 0x9cc35c8789085e 0x23b44d487fd0ec2 0x1d7c2d788d90016 0xeec2608c2b1476) (w 0x3447889bb097e 0x4401d88a90826 0x19e44c4400b800a 0x10840a8803315ca)) (q (w 0x20243cd82770016 0x154408896b0fee 0x193440589bb0982 0x1400f80270026) (w 0x13246b0400b81a6 0x6a009c8cb10ba 0x7e015800b8016 0x202c4dd80ab00b5))) (q (q (w 0x280c4788d2d0ca2 0x31b2010c6511016 0x84002800b02f2 0x7c002887d0022) (w 0x2c06786511016 0x211a002c01b01a6 0x223a005c89501be 0x36e435c40138026)) (q (w 0x3e4405401f8db2 0x26bc09983708043 0x9632888091476 0x394a010c0210c99) (w 0x37c41348d33214e 0x202c4ea83371086 0x195c4058ad10c9a 0x36c5f18134804f))))))) (q (q (q (q (q (q (w 0x36ec11a8d248053 0x23d2015cad5159a 0x21f40138033800a 0x9e00d80cf1192) (w 0x2eec0f880171f45 0x281c5b64037822a 0x186a01dc925033a 0x37cc09983d70472)) (q (w 0x10e51d89af1b5e 0x15d465682070a61 0x100466b404781fa 0x94c2bc8631036e) (w 0x1fdc4058a03040e 0x12e32788110e56 0x1b54385883f0dc1 0x26bc46b85290096))) (q (q (w 0x275433880fd1012 0x2d342eb864f1016 0x20fc35b803a8097 0x175c1038ade8077) (w 0x20443fb85290076 0x3f440489af1ce2 0x193c40589d50ce2 0x14da01dcb4d0bae)) (q (w 0x3f41434051995e 0x146028805781f6 0x16e6b986f7126d 0x17e41f87e70daa) (w 0xe8c1b08553124d 0x99c28583970a12 0x15dc02080ef01e6 0x17c1978b0d0502)))) (q (q (q (w 0x1d7c3a18a0300a2 0x20fc40a86cb1016 0x1063278809135e 0x43542c78e37016d) (w 0x60448383530306 0x7e42e88e591b8a 0x146002886d0b8a 0x192202fc4570aed)) (q (w 0x1040028e5900a2 0x280c39586cb00be 0x1dc4058811102a 0x12ec436905b0c9e) (w 0x106002887d004e 0xfe586803f0a19 0x51c67f80d10a19 0x281423e803f0456))) (q (q (w 0x20fc1b089250aa6 0x1c3c37f8331197e 0x1b7435b86d50e7a 0x30e44d786cb10ea) (w 0x27dc4ea87430ebe 0x193c4058809102a 0x21f402085e10bc6 0x1060028093007f)) (q (w 0x102028c83f00b5 0x23dc43e803f0d66 0x4cc3f5861a807f 0x26bc2a78df313d6) (w 0x16e46f80419476 0x1a3404a84810fa9 0x11c42a982b50072 0x353435b89250336))))) (q (q (q (q (w 0x17841a983611e72 0x32fc41f881f0b8a 0x21d44578331125a 0x129c0a2405f866e) (w 0x26bc51d805f1b7a 0x20244fb89d51872 0xfc43e80271016 0x202a01fc64f0066)) (q (w 0x242448a864f0c6e 0x243c002887d01ae 0x2cdc086403f807e 0x16ec11e85931e0e) (w 0x17e2e2899d0b7a 0x9e01f810f004d 0x2d0201fc1272015 0x21f2030c5dd0a52))) (q (q (w 0x9e01980271f72 0x2754478800d009d 0xcc013864f1016 0x9c7dc8032804f) (w 0x1cbc2b6402790fa 0xe9a027c6d51502 0x2f5c3c686b50862 0x4cc69286c1124a)) (q (w 0xcd428e406384e6 0x26bc0da86d500d3 0x3702035c64f1012 0x185c6b8871d18a2) (w 0x1472036c9d51976 0x25ac405806d0656 0x193c40489af1022 0x19c4103857480e7)))) (q (q (q (w 0x1f5c4ec40758bc6 0xee401883350e7a 0x30a018c6171d46 0x36ac1b18e83042e) (w 0x1d440a86cb0062 0x202c6b88a0313aa 0x26bc408896b1d46 0x2522018c64f1012)) (q (w 0x25ac4fb83b906c6 0x1d440489af1022 0x193c40589d51406 0xc40b8805680ef) (w 0x202c3a1833913b2 0x23d431080770c9e 0x23b447b887d000a 0x140138d9d004e))) (q (q (w 0x23d431b88ee804f 0x3443e864f1016 0x23c2013c005004e 0x23d4013887d188e) (w 0x178c6594027800a 0x1de002886c80af 0x230a041c005069d 0x144284085800a)) (q (w 0x136002804c810f 0x25a046c005113d 0x146ce408f800a 0x24e0028a468123) (w 0x3cd204ac00506a9 0x143154097800a 0x2760028dca8133 0x22050c00501e9)))))) (q (q (q (q (q (w 0x9c00d4005800a 0x174c72386d48013 0x28e1bb8dd0804f 0x2600d80cf0011) (w 0x31aa052c32b1b85 0x18436b40a78ab2 0x1494464406191ae 0xba055c66f0153)) (q (w 0x25fc012402f8f02 0x21344ab889a815f 0xdb46e040b191be 0x2de13b8008816b) (w 0x1b6476806d11ed 0x2024295896b135e 0x193c4ec880b1022 0x2041ac88f68177))) (q (q (w 0x193c4548323099a 0xcc45483230176 0x2ee02b89248103 0x2d7c44489bd0729) (w 0x26bc3658cbb1802 0x2054741852d13aa 0x193c26b880b1012 0x2bc46440c18646)) (q (w 0x19c03140af91b2 0x4cc82f836b0056 0x104c4b590c104e6 0xd644448d7e8057) (w 0xd6474140638646 0x18c05383b900cf 0x205436588a900e6 0x202c50189d500ea)))) (q (q (q (w 0x26bc408896b1d46 0x36ca031c64f1012 0x26bc65d8d551b5e 0x202c404806713aa) (w 0x236c32784d70182 0x20403188ab20ee 0x228a031c03311ee 0x193a033c8a5152a)) (q (w 0x20600680738592 0x84420406380c6 0x18e0318032814f 0x212060c4db0011) (w 0x19444a40858142 0x19645d88ed11b2 0x2754050c0dd1151 0x18c061c64f1016))) (q (q (w 0xb7c0dd40638066 0x164c4c540cd8012 0x1904400825e819f 0x88c2c98dbd1df6) (w 0x202c4ea90a50b8a 0x34604780630ca2 0x23c031805f1aa9 0x1944454880b13aa)) (q (w 0x19041248c1881a7 0x20543658a25011e 0x275485285c51152 0x34406ac6511016) (w 0x20604080630b26 0x23544528b59118d 0x16c48740d18a4a 0x204061405b8bae))))) (q (q (q (q (w 0x2ec419489c48103 0x36f42ca80d481b7 0x34a06ac0630022 0x34e06180d50022) (w 0x236445d804311ed 0x228c42c88a48087 0x120c116861a81ab 0x42e41ac8c01072a)) (q (w 0x277405a85250cda 0x18842d780630af6 0x20543658809135e 0x275425380d51aaa) (w 0x34c040864f1016 0x2d40b788d4816b 0x34c04084a701aa 0x10c40440b5801a))) (q (q (w 0x18842d780630af6 0x20406980b50c9e 0x22031c0c3001a 0xccc01340498092) (w 0xc8c033408180a2 0x267450189d50ce2 0x18e031807280cf 0x182039c0b1121d)) (q (w 0x18c0194061907e 0x640d9902880c7 0x66c4e281c707e2 0x51a00cc00905be) (w 0xb6016823703f6 0x275445480a500d9 0x21bc16e885280db 0x18c15b81bc814b)))) (q (q (q (w 0xac6f840b18012 0x280c45488d91192 0x202451d89af1022 0x23b447b864d1016) (w 0x1b2015c0b10226 0x2044404896b135e 0xac036c64d1016 0x1b4087402b8066)) (q (w 0xac0e4806280db 0x1de16c80768057 0x232058c2d910b9 0xac0e8408d858a) (w 0x242ca80da8057 0x18c15b802b0392 0x2ae52e80aa816b 0x2d603180b50361))) (q (q (w 0x30e42e82dd1081 0x40142c783b107e9 0x71c03e819b1f32 0xae00480b50056) (w 0x175c6a982c50125 0xac04680b501b2 0xb6c04a402b80c6 0x14c05a891900fb)) (q (w 0x163a046c0630056 0xe2404680191e3a 0x66c7cc89c50272 0xac02980b500fa) (w 0x1b200cc00900c6 0x132c20b802b880e 0x1dc15b84f1168e 0x20c084809700de)))))))) (q (q (q (q (q (q (q (w 0x42ec43f85f5043a 0x2403180191236 0x1b400e802a80db 0x1dc05a82b70f86) (w 0x6485d891b00de 0x1cda00ec00900c6 0x2b8a015c07705b2 0x68415880791556)) (q (w 0x28ec55180d1022a 0x202c40489d5135e 0x246c15b8f4d0c9a 0x714015801d00ee) (w 0x32403180b50032 0x71485d80b50056 0x2403180191236 0x354c7498ae48033))) (q (q (w 0x2ac008401d8012 0x3404588bd0057 0x2400c80c101ca 0x284019406d8066) (w 0x1b4326880b13aa 0x1e645e800880db 0x202c4dd80670109 0x4400680790c9a)) (q (w 0x212033c06d0032 0x202c4dd89d50142 0x1b403380790c9a 0x19e0e880190022) (w 0x246c03b8eaf10fd 0x19c00c800d0132 0x42036c00900c6 0x3404c80770292)))) (q (q (q (w 0x19c03680b10032 0x2974050406d80c6 0x1b4031807700fb 0x3424f406780ce) (w 0xb6c04340198032 0x1f2031c06700c6 0x45200cc0630032 0x242d0801501c6)) (q (w 0x2445e88c8802b 0x38842f4819e80c7 0xa408a81f11846 0x3932014c0090032) (w 0xb141af829d1caa 0x14b444a88ef1b9e 0xa44ce904f0a5e 0x202450189d5127e))) (q (q (w 0x6ac031864d1016 0x5647b80b7002a 0x19e004817703a5 0x39ea036c019022a) (w 0x5403c806d133a 0x39346568e54802b 0x23bc162835f053a 0x413c19a8333112a)) (q (w 0x202450189d5127e 0x26743268d531016 0x5447b8029016e 0x18a00ac0330356) (w 0x5600a809f0042 0x27c010c0211191 0x5600a803280c7 0x27540148e9511dd))))) (q (q (q (q (w 0xb84326880b1406 0xa4062406d8012 0xa7430a856c80ef 0xd7c52089b30b9e) (w 0x8c36e878d0e6a 0xbec2b98cad00ea 0x1f633780fd0032 0x26bc49f889511de)) (q (w 0x202450189d50fba 0x2fa401486511016 0x1b448d807700be 0x56a02fc08f002a) (w 0x21fc18d8e210f6a 0x1b603180090032 0x26bc25380cb03e9 0x246c03bc64f1012))) (q (q (w 0xcd41dc406d80da 0x17c03680628107 0x24d202fc8f7002a 0x19344058a030052) (w 0x109a02fc05f021e 0xb842fa87c302be 0x23da036c00900de 0x54036891b00ee)) (q (w 0x27c02f802100be 0x8630b8184802b 0x22444f5871b0e71 0x1aa02fc9af1132) (w 0x2c4465909d095a 0x1ae292852910ba 0x20a037c83f0771 0xca03bc8cb107e)))) (q (q (q (w 0x34fc4634015802a 0x3abc2304083911e 0x25d447740858012 0x2fa418d8ead02ce) (w 0x6400280851236 0x2400a800d133a 0x34008899d0156 0x2200ac033002a)) (q (w 0xb7c004408785c2 0x2360bb80088117 0x22049c2890011 0xa4400440958676) (w 0x26614a8008812f 0x22038c0710011 0x3e64004409f9d8a 0x2ae4e280088143))) (q (q (w 0x22058c0bd0011 0x158400440b584ea 0x30605b8e54817b 0xf204dc09b0011) (w 0x17d4004403d816e 0x3168158008816f 0x22064c87f0011 0x4404840099d5a)) (q (w 0x5404840cb802a 0x13400c8c6901a3 0x2f3404240d3802a 0x3b1c0684085802a) (w 0x32404a80851d22 0x25600c8087016e 0x2f34476860701fd 0x1941fd886311e2)))))) (q (q (q (q (q (w 0x25ac3fb880b13aa 0x1e448d86511022 0x19600a80d3012a 0x19603280630195) (w 0x540268db500d9 0x222036c01900f2 0x163c47783ef00ce 0x26bc34788f10bfe)) (q (w 0xddc40488f70072 0x66c326835306f2 0x6405080ab173e 0x19e0328087002a) (w 0x2f203cc4dd013d 0xfc793408786ee 0xccc012403f8b8a 0x3f40e488c90e16))) (q (q (w 0x354c33788f111b2 0x20244ea89af007e 0x36d447b864d1016 0x1b403c8015009a) (w 0x64032808700ce 0x2f32012c06d00c6 0x24f4004403f802a 0x280c01f8d530636)) (q (w 0x21448d864f1016 0xccc0574009804a 0x27544d78e710362 0x354c40588091376) (w 0x23c444a81130c9a 0x4447b8009004a 0x18a00ac03f002a 0x182004c0150012)))) (q (q (q (w 0x563278809135e 0xca012c04b10b9 0xc447b40098012 0x2402018c8ed0356) (w 0xc201fc8db0082 0x23c2018c009029a 0x175c4ce8031001a 0x12e045801c8063)) (q (w 0x15d4060815514d5 0x3f4656804d80ea 0x202450189d50ce2 0x14c7fd8b411016) (w 0xc40d5804b0012 0x14ac294804c8063 0x202450189d50097 0x14c7fd8b411016))) (q (q (w 0x35bc1d1802e809b 0x8c35f878d0e0a 0x1d7c0f0866f08ae 0xcd419989bb13aa) (w 0x19346b18a511016 0x8e292801905f6 0xbe4ce804b209d 0x2c46c854f11ed)) (q (w 0x32f41dc400b8012 0x236443188f70e36 0x23da030ca030a56 0x276446c831b03d6) (w 0x25ac3af801900c2 0x202c40489af1022 0xc400490bb0c9e 0x18e2f4809a80c3))))) (q (q (q (q (w 0x129c0878061007d 0xc485d864f1012 0xfe31085af0012 0x2352030c06b17d9) (w 0x2764105802300ee 0x26bc08980611682 0x202c408880912d6 0xc400490bb0c9e)) (q (w 0x2ea032c03f0b5e 0x15d46458dc71342 0x280c395896b1476 0x202c40888091bb2) (w 0xf0c1dd805d00b2 0x14944e58b050cae 0x240442980a511ca 0x2401888d510de))) (q (q (w 0x35c4030812080b3 0x2104465885d118e 0x1934011880b1012 0xfc032802900b2) (w 0x2442d780310012 0x202c5018046807f 0x42ec3298b411aa6 0x267401880090976)) (q (w 0x844764059807e 0x354c19988ef1192 0x20444b589f7133a 0x42ec3298809135e) (w 0x32b447b80310012 0x194c4058a031682 0x267402c80092176 0x23e2010c031007e)))) (q (q (q (w 0xf1202cc06f00a2 0x247c000804513fa 0x24240b48fbb009e 0x164437890110a6) (w 0x2642b9877500aa 0x25ac4d786d50db2 0xccc0b38a030fba 0x2024294852b0636)) (q (w 0x2fa4572880b1022 0x12ec85d86531682 0xc4004801905f6 0x6010803f133a) (w 0x485d80611681 0x267401880090042 0x24f40584001807e 0x19c418d8a030043))) (q (q (w 0xb2c327880b13aa 0xc40048019000a 0xfe000800d133a 0x2a200ec0b30039) (w 0x141658b41007e 0x2400c800d133a 0xfe00080110062 0x2eec31a4045979a)) (q (w 0xc6c49e80b106f2 0x280c4ea80450ce2 0x4018864d1016 0x8c5da40458032) (w 0x1bbc0a1803c809f 0x1b6407f8401124a 0x15cc5bc82290d6e 0x232c42e83330c0e))))))) (q (q (q (q (q (q (w 0x14ac29288cf1082 0x13c5a086710a52 0x27543fb896b0df6 0x202c40888131406) (w 0x16bc02290bb0c9e 0x400880310012 0x840094045807e 0xc6c40585251406)) (q (w 0xb2c056864f1682 0xfc022899d000a 0x4401880090032 0x28ec00540018002) (w 0x246de8ffb1012 0x2e0878001094e 0x33c11e80b300c5 0x10c00c80090b26))) (q (q (w 0x16bc310857b011e 0x193c404810f094e 0x4004800b2176 0x2b2c060801e8017) (w 0x3264136826f116e 0x20c6e78e8300f6 0xa4011888f031a 0x6ac6de80d700a6)) (q (w 0x280c2d786210af6 0x20244d7880b13aa 0x24000800b0c9a 0x3b241c88e088027) (w 0x1bbc24c803d0ae2 0x3c02b86d90f22 0xb47a5401f8bc2 0xf41c783930d1e)))) (q (q (q (w 0x1adc36c870f0dde 0x7c33786710a52 0x326445b800f00d2 0x1046e7883f118e) (w 0x8c05388d510ba 0x1bec00990bb0052 0x27543958783135e 0x202c40888091026)) (q (w 0x242d7800b0c9a 0x2e31080010af6 0x14ac477808111ed 0x20244ea89af209e) (w 0x26743268d531016 0x68a007c10f0016 0x3043c2800302a6 0x39341038cad0daa))) (q (q (w 0x3f44ce88ef11ee 0x1f43c380b88007 0x1f7402f835f0012 0x1c5c404893f135e) (w 0x280c29683330db2 0x202c4ea904f01fa 0x4e4ce8d530c9a 0x35cc4f5880f0b61)) (q (w 0x1e1408988d90e36 0x15cc6198cad0daa 0x1f7447788f70006 0x3f45018809135e) (w 0x193440589d5209e 0x7e005899d1aa6 0x235446680510da9 0x7c29485250666))))) (q (q (q (q (w 0x27544d7904f01fa 0x19346a9880b1012 0x2e005899d001e 0x15ec326805b1011) (w 0x52007c00b0002 0x371c6ab40158e16 0x214c47288a106f6 0x19c40398333002a)) (q (w 0x24fc51d852b0a52 0x280c4ea87f7135e 0x202c40888091682 0x3c0248ffb00a6) (w 0x16bc00580090356 0x1fa00fc10f094e 0x6b400b90d50126 0x2431a81f10342))) (q (q (w 0x3c00e8019094e 0x16bc253810f003e 0x2182007c0010012 0x2e7c051803907e6) (w 0x6404580ab0142 0x5447840178002 0x14ac0568333003b 0x3c4ce80531682)) (q (w 0x3fec40489af021e 0x5c47b800b0012 0x3147578096803f 0x28406683771e36) (w 0x2400c808b0156 0x240d5801f009a 0x43c007899d0002 0xccc00e88f6803f)))) (q (q (q (w 0x2b4404852b135e 0x2485d864f1682 0x43c007899d0016 0xec447400f803e) (w 0x44c01188d5119e 0x14c005800f0b5e 0xa00ec0170012 0x2c40f8a030fba)) (q (w 0x193440589d5209e 0x14940e688d48007 0x5c00e904f0006 0x193440589d50016) (w 0x4da001c1ab001e 0x2ac05083771e36 0x66c00c80090116 0x2340ca90d4802f))) (q (q (w 0x7e0058bcc803b 0x64000801d0229 0xccc00a88d4803b 0x1cc0118d5300d2) (w 0x26bc2d7801d009e 0x5c02988091476 0x2c007864d0006 0x4a00ac0090002)) (q (w 0x355a009c00900a6 0x22846ed837b0666 0x4c42988e5121e 0x11c2968573097a) (w 0x24fc40887f71406 0x6ac40986fb1476 0x5c404899d00a6 0x207c82780fd0006)))))) (q (q (q (q (w 0x202c4ea800b002a 0xbc00480010c9a 0x280c40481ab002a 0xe326880b13aa) (w 0x2f346a9831b006d 0x25a000c0190002 0x354c18d8115018e 0x6400080b3003e)) (q (w 0xc004800f0016 0x235401288ce8003 0x16bc00080230186 0xc0058009001e) (w 0x23c42ff8ee88003 0x1fdc47b88ef10c6 0x400580031022 0x6ac02540018c9a))) (q (q (w 0x275447780b50166 0x202c4048b411406 0x26740028ffb00a6 0x440048019001a) (w 0xdf400340038002 0x2742fb81df000f 0x2e00882970c6a 0x267400280090099)) (q (w 0x4400c80030016 0x1c31a400d8002 0x356401a80710622 0x6ac05980b1012e) (w 0x14c056831b001a 0x2c00280110012 0x1e00c80010006 0x442d7804f0055)))) (q (q (w 0x2e00180070002 0x1c644478787123d 0x275450185250ce6 0x2d041998ffb1016) (w 0x446a9800500a6 0x2400380010032 0x882006c00b133a 0x9c0068257017e)) (q (w 0x233c466888f0666 0x1b2c29285291082 0x2d0407e89d50fee 0x354c4058811102a) (w 0x26740028ffb00a6 0x4400380030016 0xcc00480190002 0x36)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h48 h49 h50 h52 h58 h59 h61 h64 h105 h112 h114 h119 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u49 := negOk (f:=f) (i:=49) (fun eq => h49 ((cell (p:=z) (x:=48) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have good : Claims4 f s2441063 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3839,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1069 6),Z1812,Z2809⟩,⟨⟨Z484,Z4058,Z484,Z484⟩,(R Z1291 u58 58),(R u7 Z1977 7),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u70 Z664 70),Z4157,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1440,Z2278,Z3443⟩,⟨(R (R Z897 u66 66) u114 114),Z1579,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3654⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3876,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1103 70),Z1850,Z2859⟩,⟨⟨Z532,Z4076,Z532,Z532⟩,(R Z1346 u59 59),(R (R Z2061 u72 72) u112 112),Z3291⟩,⟨(R u7 Z700 7),(R u32 Z1484 32),Z2329,Z3501⟩,⟨Z939,(R u1 Z1644 1),Z2692,Z3713⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4021,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1144 71),(R Z1900 u69 69),(R Z2907 u119 119)⟩,⟨⟨Z578,Z4109,Z578,Z578⟩,(R u32 Z1380 32),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3328⟩,⟨(R u32 Z742 32),Z1516,Z2374,Z3563⟩,⟨Z985,(R u50 Z1707 50),(R (R Z2751 u113 113) u125 125),Z3757⟩⟩,⟨⟨⟨Z440,Z4039,Z440,Z440⟩,(R (R Z1213 u72 72) u96 96),(R u70 Z1941 70),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z622,Z4129,Z622,Z622⟩,Z1404,(R u105 Z2211 105),Z3382⟩,⟨(R u65 Z824 65),(R u32 Z1543 32),Z2422,Z3611⟩,⟨(R Z1028 u5 5),(R Z1768 u3 3),(R u50 Z2770 50),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3858,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1076 6),Z1828,Z2813⟩,⟨⟨Z503,Z4062,Z503,Z503⟩,Z1306,(R u71 Z1993 71),Z3211⟩,⟨⟨(R u70 Z673 70),Z4161,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1456,(R (R Z2299 u41 41) u61 61),Z3465⟩,⟨Z905,(R Z1584 u96 96),(R (R (R Z2642 u113 113) u119 119) u123 123),Z3665⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3880,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1116 7),Z1866,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z552 u44 44),(R (R Z4082 u48 48) u112 112),(R Z552 u44 44),(R Z552 u44 44)⟩,Z1356,(R u121 (R u105 Z2096 105) 121),(R (R Z3313 u96 96) u112 112)⟩,⟨(R u7 Z706 7),Z1490,Z2337,Z3510⟩,⟨(R Z949 u67 67),(R u65 Z1670 65),(R Z2696 u114 114),Z3721⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4026,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1163,(R u6 Z1912 6),(R (R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z590,(R (R Z4115 u48 48) u112 112),Z590,Z590⟩,Z1384,(R u105 Z2150 105),Z3337⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R Z1528 u96 96),(R Z2381 u112 112),Z3569⟩,⟨Z993,(R (R Z1742 u66 66) u114 114),Z2755,Z3778⟩⟩,⟨⟨⟨Z453,Z4044,Z453,Z453⟩,(R u57 Z1226 57),(R u70 Z1949 70),(R Z3103 u123 123)⟩,⟨⟨(R Z631 u69 69),Z4134,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1411,Z2257,Z3388⟩,⟨(R u50 Z849 50),Z1547,(R Z2429 u112 112),Z3616⟩,⟨Z1039,Z1777,Z2782,Z3818⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3862,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u70 Z1089 70),Z1837,Z2819⟩,⟨⟨Z512,Z4067,Z512,Z512⟩,(R (R Z1318 u89 89) u122 122),(R Z2005 u119 119),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u70 Z679 70),Z4165,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1476 u89 89) u125 125),(R u105 Z2307 105),Z3472⟩,⟨(R Z919 u3 3),(R u32 Z1595 32),Z2678,Z3690⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3884,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u7 Z1124 7),(R Z1876 u5 5),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z562,Z4087,Z562,Z562⟩,(R (R Z1372 u89 89) u123 123),(R u121 (R u105 Z2104 105) 121),Z3317⟩,⟨(R u71 Z721 71),(R u32 Z1494 32),(R Z2351 u48 48),Z3519⟩,⟨(R Z973 u52 52),(R u105 (R u65 Z1681 65) 105),(R (R Z2721 u49 49) u61 61),Z3735⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),Z4030,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R u32 Z1174 32),(R u6 Z1920 6),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z601 u5 5),Z4120,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 Z1388 32),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3352⟩,⟨(R u1 Z795 1),(R Z1533 u96 96),Z2395,Z3575⟩,⟨Z1002,Z1746,(R u50 Z2760 50),Z3784⟩⟩,⟨⟨⟨Z466,Z4048,Z466,Z466⟩,(R u57 Z1234 57),Z1958,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u6 Z642 6),(R (R Z4143 u48 48) u112 112),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1421,Z2264,Z3417⟩,⟨(R u50 Z860 50),Z1553,(R u50 Z2560 50),Z3629⟩,⟨Z1048,Z1786,Z2793,Z3826⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3868,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u70 Z1097 70),Z1843,Z2824⟩,⟨⟨(R Z522 u67 67),Z4072,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1322,(R (R Z2035 u8 8) u48 48),(R (R (R Z3258 u119 119) u123 123) u125 125)⟩,⟨(R u7 Z691 7),(R (R Z1480 u89 89) u125 125),(R u105 Z2315 105),Z3495⟩,⟨Z931,(R (R u32 Z1611 32) u64 64),Z2682,Z3707⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4016,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1130 7),Z1886,Z2900⟩,⟨⟨Z569,Z4103,Z569,Z569⟩,(R u32 Z1376 32),(R u105 Z2112 105),Z3321⟩,⟨(R u71 Z729 71),Z1500,Z2361,Z3543⟩,⟨Z978,(R u50 Z1699 50),Z2736,Z3746⟩⟩,⟨⟨⟨Z425,Z4034,Z425,Z425⟩,(R Z1186 u8 8),(R u6 Z1925 6),Z3095⟩,⟨⟨Z612,(R (R Z4124 u48 48) u112 112),Z612,Z612⟩,(R u32 Z1393 32),(R u105 Z2200 105),Z3375⟩,⟨(R u1 Z806 1),(R u32 Z1538 32),Z2401,Z3589⟩,⟨Z1019,Z1752,(R u50 Z2765 50),Z3791⟩⟩,⟨⟨⟨Z474,Z4053,Z474,Z474⟩,Z1271,(R u7 Z1971 7),Z3199⟩,⟨⟨(R u6 Z650 6),Z4153,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1427 u96 96),(R Z2271 u112 112),Z3434⟩,⟨Z876,Z1573,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3642⟩,⟨Z1057,(R Z1798 u67 67),(R Z2802 u114 114),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3840,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1071 6),(R (R Z1820 u44 44) u52 52),Z2810⟩,⟨⟨Z490,Z4059,Z490,Z490⟩,(R Z1292 u58 58),(R u7 Z1978 7),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u70 Z667 70),Z4158,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1450 u61 61),Z2280,Z3445⟩,⟨Z898,(R Z1581 u96 96),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3656⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3877,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1105,Z1851,Z2862⟩,⟨⟨Z538,Z4078,Z538,Z538⟩,(R Z1347 u59 59),(R (R Z2062 u72 72) u112 112),Z3292⟩,⟨(R u7 Z701 7),(R u32 Z1485 32),Z2334,Z3505⟩,⟨Z942,(R u1 Z1647 1),Z2693,Z3716⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4022,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1148 71),(R Z1901 u69 69),(R Z2908 u119 119)⟩,⟨⟨Z579,Z4111,Z579,Z579⟩,(R u32 Z1381 32),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3331⟩,⟨(R u32 Z745 32),Z1517,(R Z2376 u112 112),Z3564⟩,⟨Z986,(R u50 Z1710 50),(R (R (R Z2752 u113 113) u119 119) u125 125),Z3763⟩⟩,⟨⟨⟨(R Z442 u2 2),(R (R Z4040 u48 48) u112 112),(R Z442 u2 2),(R Z442 u2 2)⟩,(R u57 Z1220 57),(R u70 Z1944 70),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z625,Z4130,Z625,Z625⟩,Z1405,Z2214,Z3384⟩,⟨(R u65 Z830 65),(R u32 Z1544 32),Z2424,Z3613⟩,⟨Z1034,(R Z1769 u3 3),(R u50 Z2771 50),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3859,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1077 6),Z1830,Z2814⟩,⟨⟨Z506,Z4063,Z506,Z506⟩,Z1307,(R u71 Z1997 71),Z3231⟩,⟨⟨(R u70 Z674 70),Z4162,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1457,(R (R Z2301 u41 41) u61 61),Z3467⟩,⟨Z907,(R Z1585 u96 96),(R (R Z2644 u113 113) u123 123),Z3668⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3881,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u7 Z1118 7),Z1869,(R Z2882 u52 52)⟩,⟨⟨(R Z553 u44 44),Z4084,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1365,(R u121 (R u105 Z2098 105) 121),(R (R Z3314 u96 96) u112 112)⟩,⟨Z709,Z1491,Z2339,Z3512⟩,⟨Z951,(R u65 Z1673 65),(R Z2697 u114 114),Z3722⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4027,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u32 Z1168 32),(R u6 Z1914 6),Z3052⟩,⟨⟨Z593,Z4117,Z593,Z593⟩,Z1385,(R Z2169 u122 122),Z3339⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R Z1529 u96 96),Z2382,Z3570⟩,⟨Z994,(R (R Z1743 u66 66) u114 114),Z2757,Z3780⟩⟩,⟨⟨⟨Z457,Z4045,Z457,Z457⟩,(R u57 Z1229 57),(R u70 Z1950 70),Z3158⟩,⟨⟨Z633,Z4138,Z633,Z633⟩,Z1415,Z2258,Z3390⟩,⟨(R u50 Z854 50),Z1549,(R Z2430 u112 112),Z3619⟩,⟨Z1041,Z1778,Z2783,Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3863,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u70 Z1091 70),Z1839,Z2820⟩,⟨⟨Z516,Z4068,Z516,Z516⟩,(R (R Z1319 u89 89) u122 122),Z2011,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z682,Z4166,Z682,Z682⟩,(R (R Z1477 u89 89) u125 125),(R u105 Z2309 105),Z3486⟩,⟨Z926,(R u32 Z1601 32),Z2679,Z3691⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3885,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1126 7),Z1880,Z2896⟩,⟨⟨Z563,Z4088,Z563,Z563⟩,(R Z1373 u123 123),(R u121 (R u105 Z2106 105) 121),Z3318⟩,⟨(R u71 Z723 71),(R u32 Z1496 32),(R Z2353 u48 48),Z3521⟩,⟨(R Z975 u52 52),(R u105 (R u65 Z1684 65) 105),(R (R Z2722 u49 49) u61 61),Z3737⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),Z4031,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,Z1176,(R u6 Z1921 6),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R Z602 u5 5),Z4121,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1390,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3353⟩,⟨(R u1 Z798 1),Z1534,Z2396,Z3577⟩,⟨Z1003,Z1748,Z2761,Z3786⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4049,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u57 Z1235 57),(R u7 Z1965 7),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u6 Z644 6),(R (R Z4144 u48 48) u112 112),(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1422 u96 96),Z2265,Z3427⟩,⟨(R u50 Z863 50),Z1560,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3632⟩,⟨(R Z1051 u69 69),Z1789,Z2794,Z3827⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3873,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u70 Z1099 70),Z1847,Z2829⟩,⟨⟨(R Z524 u67 67),Z4073,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1336,Z2038,(R (R (R Z3259 u119 119) u123 123) u125 125)⟩,⟨(R u7 Z694 7),Z1481,Z2317,Z3496⟩,⟨Z933,(R (R u32 Z1612 32) u64 64),Z2683,Z3708⟩⟩,⟨⟨⟨Z368,Z4017,Z368,Z368⟩,Z1132,Z1890,Z2902⟩,⟨⟨Z574,(R (R Z4105 u48 48) u112 112),Z574,Z574⟩,Z1377,Z2117,Z3323⟩,⟨(R u71 Z730 71),Z1512,Z2363,Z3547⟩,⟨Z980,(R u50 Z1701 50),(R (R (R Z2747 u113 113) u119 119) u125 125),Z3749⟩⟩,⟨⟨⟨Z431,Z4036,Z431,Z431⟩,Z1196,(R u70 Z1935 70),Z3096⟩,⟨⟨Z616,Z4126,Z616,Z616⟩,(R u32 Z1394 32),Z2201,Z3376⟩,⟨(R u1 Z809 1),(R u32 Z1539 32),(R Z2404 u48 48),Z3591⟩,⟨Z1022,Z1754,(R u50 Z2766 50),Z3801⟩⟩,⟨⟨⟨Z478,Z4054,Z478,Z478⟩,Z1274,(R u7 Z1973 7),Z3200⟩,⟨⟨(R u6 Z651 6),Z4154,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1428,(R Z2272 u112 112),Z3437⟩,⟨Z882,Z1575,Z2594,Z3645⟩,⟨(R u6 Z1060 6),Z1799,(R Z2805 u114 114),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3841,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u6 Z1073 6),(R (R Z1823 u44 44) u52 52),Z2811⟩,⟨⟨Z493,Z4060,Z493,Z493⟩,(R Z1293 u58 58),(R u71 Z1988 71),(R Z3208 u125 125)⟩,⟨⟨(R u70 Z668 70),Z4159,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1451 u61 61),Z2291,Z3446⟩,⟨Z902,(R Z1582 u96 96),Z2630,Z3661⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3878,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1110,Z1852,Z2863⟩,⟨⟨(R Z550 u44 44),Z4079,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1353,(R (R Z2063 u72 72) u112 112),Z3295⟩,⟨(R u7 Z703 7),Z1487,Z2335,Z3508⟩,⟨(R Z945 u67 67),(R u1 Z1653 1),(R Z2694 u114 114),Z3718⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4023,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1150 71),Z1905,(R Z2909 u119 119)⟩,⟨⟨Z580,Z4112,Z580,Z580⟩,(R u32 Z1382 32),(R (R Z2142 u41 41) u58 58),Z3333⟩,⟨(R u32 Z751 32),Z1525,(R Z2377 u112 112),Z3566⟩,⟨Z987,(R Z1715 u2 2),Z2753,Z3775⟩⟩,⟨⟨⟨(R Z446 u2 2),Z4042,(R Z446 u2 2),(R Z446 u2 2)⟩,(R u57 Z1223 57),(R u70 Z1946 70),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R Z627 u69 69),Z4131,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1409,(R Z2221 u123 123),Z3385⟩,⟨(R (R Z840 u89 89) u113 113),Z1545,Z2425,Z3614⟩,⟨Z1035,(R Z1771 u3 3),Z2777,Z3816⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3860,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1079,Z1833,Z2815⟩,⟨⟨Z507,Z4065,Z507,Z507⟩,Z1309,(R u71 Z1999 71),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u70 Z676 70),Z4163,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1462,(R (R Z2302 u41 41) u61 61),Z3469⟩,⟨Z913,(R u32 Z1589 32),(R (R Z2645 u119 119) u123 123),Z3670⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3882,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1120 7),(R Z1874 u5 5),(R Z2883 u64 64)⟩,⟨⟨Z555,Z4085,Z555,Z555⟩,(R (R Z1370 u89 89) u123 123),(R u121 (R u105 Z2100 105) 121),(R (R Z3315 u96 96) u112 112)⟩,⟨(R u71 Z717 71),(R u32 Z1492 32),Z2346,Z3515⟩,⟨Z952,(R u105 (R u65 Z1675 65) 105),(R Z2699 u114 114),Z3724⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),Z4028,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,Z1170,(R u6 Z1915 6),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z596,Z4118,Z596,Z596⟩,(R u32 Z1386 32),Z2170,Z3341⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),(R Z1530 u96 96),Z2393,Z3572⟩,⟨Z998,(R (R Z1744 u66 66) u114 114),(R u50 Z2758 50),Z3782⟩⟩,⟨⟨⟨Z459,Z4046,Z459,Z459⟩,(R u57 Z1231 57),(R u70 Z1951 70),Z3178⟩,⟨⟨(R u6 Z635 6),(R (R Z4141 u48 48) u112 112),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1416,Z2259,Z3412⟩,⟨Z856,Z1550,(R Z2431 u112 112),Z3620⟩,⟨Z1043,Z1780,Z2787,Z3824⟩⟩⟩,⟨⟨⟨⟨Z187,Z3864,Z187,Z187⟩,(R u70 Z1093 70),Z1840,Z2821⟩,⟨⟨Z519,(R (R Z4069 u48 48) u112 112),Z519,Z519⟩,(R (R Z1320 u89 89) u122 122),Z2023,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z686,Z4167,Z686,Z686⟩,(R Z1478 u125 125),Z2311,Z3488⟩,⟨Z928,(R (R u32 Z1609 32) u64 64),Z2680,Z3694⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3886,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1127 7),Z1881,Z2897⟩,⟨⟨Z567,Z4089,Z567,Z567⟩,(R (R Z1374 u89 89) u123 123),(R u121 (R u105 Z2107 105) 121),Z3319⟩,⟨(R u71 Z726 71),(R u32 Z1497 32),Z2354,Z3524⟩,⟨(R Z976 u52 52),Z1693,(R (R Z2725 u49 49) u61 61),Z3739⟩⟩,⟨⟨⟨Z421,Z4032,Z421,Z421⟩,(R u32 Z1178 32),(R u6 Z1923 6),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z609,Z4122,Z609,Z609⟩,Z1391,(R (R Z2196 u41 41) u59 59),Z3372⟩,⟨(R u1 Z800 1),(R u32 Z1535 32),Z2398,Z3578⟩,⟨Z1004,Z1749,Z2762,Z3787⟩⟩,⟨⟨⟨(R Z471 u66 66),Z4051,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1237,(R u7 Z1967 7),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u6 Z647 6),(R (R Z4145 u48 48) u112 112),(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1423 u96 96),Z2269,Z3432⟩,⟨(R Z866 u2 2),Z1571,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3635⟩,⟨(R Z1053 u69 69),(R Z1794 u67 67),(R Z2800 u114 114),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3874,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1100 70),Z1848,Z2830⟩,⟨⟨(R Z526 u67 67),Z4074,(R Z526 u67 67),(R Z526 u67 67)⟩,(R Z1344 u59 59),Z2049,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u7 Z695 7),(R u32 Z1482 32),(R u105 Z2320 105),Z3498⟩,⟨Z935,(R (R u32 Z1613 32) u64 64),Z2690,Z3710⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4018,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1139 71),Z1892,Z2903⟩,⟨⟨Z575,Z4107,Z575,Z575⟩,Z1378,Z2135,Z3325⟩,⟨(R u71 Z732 71),Z1513,Z2365,Z3550⟩,⟨Z982,Z1704,(R (R (R Z2748 u113 113) u119 119) u125 125),Z3750⟩⟩,⟨⟨⟨Z434,Z4037,Z434,Z434⟩,Z1202,(R u70 Z1938 70),Z3097⟩,⟨⟨Z618,Z4127,Z618,Z618⟩,Z1395,(R u105 Z2207 105),Z3378⟩,⟨(R Z814 u49 49),(R u32 Z1540 32),(R Z2406 u48 48),Z3593⟩,⟨(R Z1025 u5 5),Z1760,Z2767,Z3803⟩⟩,⟨⟨⟨Z480,(R (R Z4055 u48 48) u112 112),Z480,Z480⟩,Z1275,(R u7 Z1974 7),Z3204⟩,⟨⟨(R u6 Z653 6),Z4155,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1434,(R Z2274 u112 112),Z3439⟩,⟨(R (R Z894 u66 66) u114 114),Z1576,Z2613,Z3651⟩,⟨(R u6 Z1063 6),Z1800,Z2807,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1074 6),(R (R Z1825 u44 44) u52 52),Z2812⟩,⟨⟨(R Z495 u3 3),Z4061,(R Z495 u3 3),(R Z495 u3 3)⟩,(R Z1295 u58 58),(R u71 Z1991 71),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u70 Z670 70),Z4160,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1452 u61 61),(R (R Z2297 u41 41) u61 61),Z3462⟩,⟨Z903,(R Z1583 u96 96),(R (R (R Z2641 u113 113) u119 119) u123 123),Z3663⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3879,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1113 7),Z1860,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z551 u44 44),Z4080,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1354,(R u121 (R u105 Z2093 105) 121),Z3301⟩,⟨(R u7 Z704 7),Z1488,Z2336,Z3509⟩,⟨(R Z947 u67 67),(R (R Z1661 u41 41) u49 49),(R Z2695 u114 114),Z3719⟩⟩,⟨⟨⟨(R u1 Z385 1),(R (R Z4024 u48 48) u112 112),(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1153 71),(R u6 Z1909 6),(R Z2910 u119 119)⟩,⟨⟨Z584,Z4113,Z584,Z584⟩,Z1383,(R u105 Z2147 105),Z3335⟩,⟨(R (R Z761 u8 8) u48 48),Z1526,(R Z2378 u112 112),Z3568⟩,⟨Z992,Z1730,(R u50 Z2754 50),Z3776⟩⟩,⟨⟨⟨Z450,Z4043,Z450,Z450⟩,(R u57 Z1225 57),(R u70 Z1947 70),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R Z628 u69 69),(R (R Z4132 u48 48) u112 112),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1410,Z2252,Z3386⟩,⟨Z845,Z1546,Z2427,Z3615⟩,⟨Z1037,Z1775,Z2781,Z3817⟩⟩⟩,⟨⟨⟨⟨Z161,Z3861,Z161,Z161⟩,(R u70 Z1086 70),Z1835,Z2817⟩,⟨⟨Z510,Z4066,Z510,Z510⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z2002 71),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u70 Z677 70),Z4164,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1468,Z2304,Z3470⟩,⟨Z916,(R u32 Z1590 32),(R (R (R Z2646 u113 113) u119 119) u123 123),Z3689⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3883,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1122 7),(R Z1875 u5 5),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z557,Z4086,Z557,Z557⟩,(R (R Z1371 u89 89) u123 123),(R u121 (R u105 Z2102 105) 121),(R (R Z3316 u96 96) u112 112)⟩,⟨(R u71 Z720 71),(R u32 Z1493 32),Z2348,Z3517⟩,⟨Z954,(R u65 Z1679 65),Z2700,Z3733⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4029,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u32 Z1172 32),(R u6 Z1918 6),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z599,Z4119,Z599,Z599⟩,(R u32 Z1387 32),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3351⟩,⟨Z792,(R Z1531 u96 96),Z2394,Z3574⟩,⟨Z1001,(R (R Z1745 u66 66) u114 114),(R u50 Z2759 50),Z3783⟩⟩,⟨⟨⟨Z463,Z4047,Z463,Z463⟩,(R u57 Z1232 57),Z1952,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u6 Z638 6),(R (R Z4142 u48 48) u112 112),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1417,Z2263,Z3415⟩,⟨(R u50 Z858 50),Z1552,(R Z2433 u112 112),Z3627⟩,⟨Z1045,Z1784,Z2788,Z3825⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3866,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u70 Z1095 70),Z1841,Z2823⟩,⟨⟨(R Z521 u67 67),Z4071,(R Z521 u67 67),(R Z521 u67 67)⟩,(R Z1321 u122 122),(R (R Z2033 u8 8) u48 48),Z3247⟩,⟨(R u7 Z688 7),(R (R Z1479 u89 89) u125 125),(R u105 Z2313 105),Z3491⟩,⟨Z929,(R (R u32 Z1610 32) u64 64),Z2681,Z3696⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4015,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1129 7),Z1884,Z2899⟩,⟨⟨Z568,Z4102,Z568,Z568⟩,Z1375,(R u121 (R u105 Z2109 105) 121),Z3320⟩,⟨(R u71 Z727 71),Z1499,(R Z2355 u48 48),Z3531⟩,⟨(R Z977 u52 52),(R u50 Z1696 50),(R (R Z2726 u49 49) u61 61),Z3742⟩⟩,⟨⟨⟨Z424,Z4033,Z424,Z424⟩,(R u32 Z1181 32),(R u6 Z1924 6),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z610,Z4123,Z610,Z610⟩,(R u32 Z1392 32),(R u105 Z2198 105),Z3373⟩,⟨(R u1 Z804 1),(R u32 Z1537 32),Z2399,Z3579⟩,⟨Z1013,Z1751,(R u50 Z2764 50),Z3789⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4052,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1269,(R u7 Z1968 7),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u6 Z648 6),(R (R Z4146 u48 48) u112 112),(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1426 u96 96),(R Z2270 u112 112),Z3433⟩,⟨Z873,Z1572,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3641⟩,⟨(R Z1054 u69 69),(R Z1796 u67 67),(R Z2801 u114 114),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3875,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1102 70),Z1849,Z2832⟩,⟨⟨Z527,Z4075,Z527,Z527⟩,(R Z1345 u59 59),(R (R Z2059 u72 72) u112 112),(R (R (R Z3263 u119 119) u123 123) u125 125)⟩,⟨(R u7 Z697 7),(R u32 Z1483 32),(R Z2326 u125 125),Z3500⟩,⟨Z937,Z1640,Z2691,Z3712⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4020,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1142 71),Z1895,(R Z2906 u119 119)⟩,⟨⟨Z577,Z4108,Z577,Z577⟩,Z1379,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3327⟩,⟨Z735,Z1514,Z2372,Z3555⟩,⟨Z983,(R u50 Z1705 50),(R (R Z2750 u119 119) u125 125),Z3756⟩⟩,⟨⟨⟨Z437,Z4038,Z437,Z437⟩,(R (R Z1210 u72 72) u96 96),(R u70 Z1940 70),Z3098⟩,⟨⟨Z619,Z4128,Z619,Z619⟩,Z1403,(R u105 Z2209 105),Z3380⟩,⟨(R u65 Z821 65),(R u32 Z1541 32),Z2420,Z3596⟩,⟨(R Z1027 u5 5),Z1763,Z2768,Z3805⟩⟩,⟨⟨⟨Z481,Z4057,Z481,Z481⟩,Z1277,(R u7 Z1976 7),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u70 Z661 70),Z4156,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1439,Z2276,Z3441⟩,⟨(R (R Z896 u66 66) u114 114),Z1578,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3653⟩,⟨(R u6 Z1067 6),Z1803,Z2808,Z3837⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
