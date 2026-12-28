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
private def s2441063 : Store4 := (node (node (node (node (node (lf 2113554) (lf 66524279136297) (lf 69825364418639) (lf 131951596797976)) (node (lf 118209782210711) (lf 4228341815) (lf 1657386792661942320) (lf 118209782210711)) (node (lf 12819095707) (lf 128107668906183) (lf 3211529) (lf 12819095707)) (node (lf 7315267629) (lf 51132995510293) (lf 3424585) (lf 7315267629))) (node (node (lf 13691617436) (lf 136901614297257) (lf 195720318058532) (lf 138550545711156)) (node (lf 50031738724379) (lf 140200551866551) (lf 141303956054201) (lf 50031738724379)) (node (lf 93469629776035) (lf 7315497035) (lf 3277079) (lf 93469629776035)) (node (lf 4228259887) (lf 122609976533143) (lf 3490135) (lf 4228259887))) (node (node (lf 1269907) (lf 105016045559979) (lf 136904835670185) (lf 117661166649416)) (node (lf 4093878299) (lf 1441185969377509408) (lf 140754468700348) (lf 4093878299)) (node (lf 11342766243) (lf 5436465223) (lf 3408169) (lf 11342766243)) (node (lf 62125695672361) (lf 1558296054712582170) (lf 3342703) (lf 62125695672361))) (node (node (lf 954848893111279762) (lf 8389107765) (lf 16980517101) (lf 2080894)) (node (lf 14832607389) (lf 179225630408775) (lf 141304291885296) (lf 14832607389)) (node (lf 6789194545579406164104) (lf 1513254010252525640) (lf 3506487) (lf 6789194545579406164104)) (node (lf 1396149973103861798) (lf 12839352759550854397980) (lf 3375485) (lf 1396149973103861798)))) (node (node (node (lf 13020446866) (lf 8120639541) (lf 140202699612367) (lf 98967321215016)) (node (lf 963870386419851410) (lf 4228309039) (lf 1153054011597586608) (lf 963870386419851410)) (node (lf 14966841503) (lf 8560262142083443753096) (lf 3260685) (lf 14966841503)) (node (lf 11879686315) (lf 1531274456545656852) (lf 3211601) (lf 11879686315))) (node (node (lf 1695903) (lf 136901614280857) (lf 15570878630) (lf 131953610063926)) (node (lf 10404368998033204142098) (lf 140200551833759) (lf 136904768684216) (lf 10404368998033204142098)) (node (lf 3557105701) (lf 7315497029) (lf 3195163) (lf 3557105701)) (node (lf 7449468967) (lf 136903762043033) (lf 3277149) (lf 7449468967))) (node (node (lf 46731190509587) (lf 103366643761306) (lf 15839346858) (lf 1736788)) (node (lf 6241394717) (lf 13624729795) (lf 210015244632158) (lf 6241394717)) (node (lf 11745419427) (lf 6375989319) (lf 3195179) (lf 11745419427)) (node (lf 97318457409704) (lf 121510733373595) (lf 3457393) (lf 97318457409704))) (node (node (lf 30238650343447) (lf 68723570810909) (lf 16980484269) (lf 138555109113976)) (node (lf 4228128799) (lf 13893181639) (lf 3187075) (lf 4228128799)) (node (lf 1400875) (lf 131955422757064) (lf 3440955) (lf 1400875)) (node (lf 105015777091751) (lf 139103053717709) (lf 3473789) (lf 105015777091751)))) (node (node (node (lf 11275534473) (lf 3825541145) (lf 1144036915530088654) (lf 1376296)) (node (lf 10330428900450345582600) (lf 8523341855) (lf 3080313) (lf 10330428900450345582600)) (node (lf 2214830105) (lf 13758980291) (lf 3211535) (lf 2214830105)) (node (lf 11879686309) (lf 1761367) (lf 3424597) (lf 11879686309))) (node (node (lf 1812111379) (lf 1116994424494424216) (lf 16175145161) (lf 109963645616186)) (node (lf 102815008776339) (lf 1144019321196232862) (lf 208915598770236) (lf 102815008776339)) (node (lf 99517413499043) (lf 14832738507) (lf 3178785) (lf 99517413499043)) (node (lf 11745452199) (lf 136903761928345) (lf 3514795) (lf 11745452199))) (node (node (lf 10182836931263069331474) (lf 4094124077) (lf 8389533805) (lf 1753174)) (node (lf 10537361557) (lf 5167980613) (lf 17181958366) (lf 10537361557)) (node (lf 1384489) (lf 14027448519) (lf 3375413) (lf 1384489)) (node (lf 1387141674337476628) (lf 1810525) (lf 3408249) (lf 1387141674337476628))) (node (node (lf 47832447049751) (lf 139100906021037) (lf 69826572574799) (lf 47832447049751)) (node (lf 6375596059) (lf 14430101703) (lf 3293443) (lf 6375596059)) (node (lf 12550774955) (lf 1745043) (lf 3440961) (lf 12550774955)) (node (lf 101167352037526) (lf 1135028616763703452) (lf 3408255) (lf 101167352037526)))) (node (node (node (lf 147339658756124) (lf 101717107974313) (lf 892997) (lf 102266661453876)) (node (lf 7969822190145161576584) (lf 69823216672815) (lf 25233924152) (lf 7969822190145161576584)) (node (lf 10805805208) (lf 14698504387) (lf 3326223) (lf 10805805208)) (node (lf 15906218149) (lf 14564384967) (lf 3359063) (lf 15906218149))) (node (node (lf 10403094675) (lf 1414164371881811994) (lf 15638012073) (lf 131953878499386)) (node (lf 981871590655615122) (lf 4094042145) (lf 141304224653501) (lf 981871590655615122)) (node (lf 1368103) (lf 14832738501) (lf 3211559) (lf 1368103)) (node (lf 3288719401) (lf 1794139) (lf 3342701) (lf 3288719401))) (node (node (lf 117110136283283) (lf 33539064504349) (lf 68727060930605) (lf 1785946)) (node (lf 12684894365) (lf 112163609419970) (lf 141304359002353) (lf 12684894365)) (node (lf 10920724719606218129416) (lf 14966972615) (lf 3522869) (lf 10920724719606218129416)) (node (lf 103366442524836) (lf 68725718605901) (lf 3506553) (lf 103366442524836))) (node (node (lf 118208171548823) (lf 851282596235411612) (lf 1974385) (lf 118208171548823)) (node (lf 10805829783) (lf 1477224663142154308) (lf 3482023) (lf 10805829783)) (node (lf 1417261) (lf 1794243) (lf 3227973) (lf 1417261)) (node (lf 3825655849) (lf 69825364451415) (lf 100065759117336) (lf 3825655849))))) (node (node (node (node (lf 1335443) (lf 66524279136281) (lf 69825364418591) (lf 136349643374616)) (node (lf 819742003801809042) (lf 4228341807) (lf 1657386792527724592) (lf 819742003801809042)) (node (lf 14966579355) (lf 128106595147913) (lf 3178765) (lf 14966579355)) (node (lf 4094009381) (lf 186923151433796) (lf 3457353) (lf 4094009381))) (node (node (lf 385055) (lf 136901614297241) (lf 15637995687) (lf 102266795671606)) (node (lf 50031738740763) (lf 140200551866543) (lf 140754200363224) (lf 50031738740763)) (node (lf 1351717) (lf 5436448837) (lf 3490073) (lf 1351717)) (node (lf 7449485359) (lf 999917878962077846) (lf 3539287) (lf 7449485359))) (node (node (lf 1220629) (lf 105015911211163) (lf 1117024664621220008) (lf 1638472)) (node (lf 6241361947) (lf 1441184869865881632) (lf 139104060407996) (lf 6241361947)) (node (lf 100617059377319) (lf 6376005711) (lf 3424553) (lf 100617059377319)) (node (lf 7583703085) (lf 1558297154224209946) (lf 3375473) (lf 7583703085))) (node (node (lf 954862087250813074) (lf 8389107757) (lf 16175177933) (lf 136355548954736)) (node (lf 8117414157133615939732) (lf 179226167328839) (lf 141304291852528) (lf 8117414157133615939732)) (node (lf 8560118009301034123428) (lf 1513271052884099148) (lf 3522871) (lf 8560118009301034123428)) (node (lf 1396149973103861782) (lf 12839492372788972978204) (lf 3391869) (lf 1396149973103861782)))) (node (node (node (lf 40134926082057) (lf 31339638497305) (lf 140202699612319) (lf 100066832859176)) (node (lf 1253401) (lf 4228309023) (lf 1085497268139327664) (lf 1253401)) (node (lf 8191210140627843104918) (lf 1663051) (lf 3293453) (lf 8191210140627843104918)) (node (lf 11611234469) (lf 14564368533) (lf 3342673) (lf 11611234469))) (node (node (lf 1695919) (lf 136901614182553) (lf 15570878630) (lf 136351656640566)) (node (lf 102815008792731) (lf 860289795624386718) (lf 2072701) (lf 102815008792731)) (node (lf 3557138469) (lf 7315628109) (lf 3244315) (lf 3557138469)) (node (lf 7449600047) (lf 136903762026697) (lf 3342685) (lf 7449600047))) (node (node (lf 46732801122323) (lf 104466155389082) (lf 15839346858) (lf 131955623329876)) (node (lf 4093878293) (lf 1630403) (lf 210015244632126) (lf 4093878293)) (node (lf 12282290339) (lf 7449731143) (lf 3309867) (lf 12282290339)) (node (lf 131953275027628) (lf 14967070923) (lf 3482023) (lf 131953275027628))) (node (node (lf 47830836387863) (lf 103916399665325) (lf 139104396091597) (lf 139654889193596)) (node (lf 6375612447) (lf 14430052551) (lf 3195139) (lf 6375612447)) (node (lf 163830319906859) (lf 1761493) (lf 3350935) (lf 163830319906859)) (node (lf 105015642742935) (lf 139103053717661) (lf 3539325) (lf 105015642742935)))) (node (node (node (lf 13423018121) (lf 8120639529) (lf 1004422578034032798) (lf 138549740404776)) (node (lf 6789122479188201341064) (lf 69823216705591) (lf 25233924152) (lf 6789122479188201341064)) (node (lf 1297054836638056472) (lf 14698520779) (lf 3244303) (lf 1297054836638056472)) (node (lf 12685025453) (lf 188022797295686) (lf 3473749) (lf 12685025453))) (node (node (lf 1812127763) (lf 1531963) (lf 16175145129) (lf 116560715481146)) (node (lf 120409073901723) (lf 1144019320927797406) (lf 208915598639164) (lf 120409073901723)) (node (lf 94569275629730) (lf 15906480331) (lf 3211553) (lf 94569275629730)) (node (lf 12819226795) (lf 977398781112287384) (lf 3391845) (lf 12819226795))) (node (node (lf 10182981059645553156114) (lf 4094124061) (lf 7584194637) (lf 131955757547606)) (node (lf 12684861595) (lf 5704851525) (lf 17181958334) (lf 12684861595)) (node (lf 26940786663461) (lf 14966989007) (lf 3391797) (lf 26940786663461)) (node (lf 1387139475112755220) (lf 51133398294605) (lf 3424633) (lf 1387139475112755220))) (node (node (lf 10256632915856673923090) (lf 139100906021021) (lf 69826572574767) (lf 10256632915856673923090)) (node (lf 4228112407) (lf 963883583378350274) (lf 3350935) (lf 4228112407)) (node (lf 12550791339) (lf 1794263) (lf 3522881) (lf 12550791339)) (node (lf 104465886920854) (lf 1135028616360984732) (lf 3441023) (lf 104465886920854)))) (node (node (node (lf 1417373) (lf 101717107974297) (lf 892965) (lf 117659824472116)) (node (lf 7969822190145161560200) (lf 69823216672799) (lf 25233924152) (lf 7969822190145161560200)) (node (lf 11208532131) (lf 981897982156300482) (lf 3522835) (lf 11208532131)) (node (lf 15906349229) (lf 122610110881991) (lf 3408215) (lf 15906349229))) (node (node (lf 1220755) (lf 11584834534455803985946) (lf 136905372803273) (lf 138550948364346)) (node (lf 1286173) (lf 1441185969646010416) (lf 141304224522429) (lf 1286173)) (node (lf 30239724216359) (lf 15906480325) (lf 3227943) (lf 30239724216359)) (node (lf 62125695688745) (lf 52233044189211) (lf 3211631) (lf 62125695688745))) (node (node (lf 99516339658901) (lf 68723570860085) (lf 8389501005) (lf 1966192)) (node (lf 14832378013) (lf 116561924366530) (lf 141304358969585) (lf 14832378013)) (node (lf 101716705222823) (lf 999913480378728646) (lf 3359031) (lf 101716705222823)) (node (lf 103366442524820) (lf 68725718605853) (lf 3539321) (lf 103366442524820))) (node (node (lf 118209782161559) (lf 1135011022429847708) (lf 1657386792662171728) (lf 118209782161559)) (node (lf 12819112095) (lf 1477220814650114056) (lf 3514795) (lf 12819112095)) (node (lf 3288703019) (lf 1794195) (lf 3227975) (lf 3288703019)) (node (lf 3825655833) (lf 52232909938719) (lf 116558433779736) (lf 3825655833))))) (node (node (node (node (lf 1597587) (lf 3825639465) (lf 12913148743045081579550) (lf 138548666662936)) (node (lf 963857191877664914) (lf 4228341791) (lf 141303419347177) (lf 963857191877664914)) (node (lf 12819095703) (lf 128106595131529) (lf 3195149) (lf 12819095703)) (node (lf 7315365933) (lf 186923151433748) (lf 3195211) (lf 7315365933))) (node (node (lf 148439304618014) (lf 101716973658265) (lf 1900742) (lf 116560447045686)) (node (lf 50031738707987) (lf 140200551866527) (lf 140754200363192) (lf 50031738707987)) (node (lf 29140078370853) (lf 6241787981) (lf 3522841) (lf 29140078370853)) (node (lf 7449468971) (lf 136903762043093) (lf 3359067) (lf 7449468971))) (node (node (lf 29138736029715) (lf 104466222637226) (lf 1933514) (lf 138551887888456)) (node (lf 2214830101) (lf 13624713411) (lf 2089087) (lf 2214830101)) (node (lf 11745435815) (lf 7449747535) (lf 3457321) (lf 11745435815)) (node (lf 7583703081) (lf 122610379350219) (lf 3408241) (lf 7583703081))) (node (node (lf 954862087519248530) (lf 8389107741) (lf 16175177901) (lf 138554572243056)) (node (lf 2214846491) (lf 13490512067) (lf 141304157634800) (lf 2214846491)) (node (lf 8560118005452542083208) (lf 132505178579145) (lf 3359035) (lf 8560118005452542083208)) (node (lf 1396146674501730326) (lf 139103053766861) (lf 3416479) (lf 1396146674501730326)))) (node (node (node (lf 145138219417609) (lf 66524279119913) (lf 140202699579599) (lf 116559507521576)) (node (lf 10330428896601853558792) (lf 8523341879) (lf 1153054011597390000) (lf 10330428896601853558792)) (node (lf 1318945) (lf 181424653697099) (lf 3326221) (lf 1318945)) (node (lf 12684992683) (lf 14832803989) (lf 3375445) (lf 12684992683))) (node (node (lf 13825851550) (lf 833265998702641304) (lf 1622182) (lf 138550679928886)) (node (lf 102814874558611) (lf 1144019321196298414) (lf 68726792364093) (lf 102814874558611)) (node (lf 1315079681447624741) (lf 14027432139) (lf 3277083) (lf 1315079681447624741)) (node (lf 11879702699) (lf 119311307448473) (lf 3318163) (lf 11879702699))) (node (node (lf 46732801155093) (lf 1548349) (lf 1654954) (lf 138552693194836)) (node (lf 6241361941) (lf 1663171) (lf 210015244501054) (lf 6241361941)) (node (lf 12282355879) (lf 7449862223) (lf 3457325) (lf 12282355879)) (node (lf 1482805) (lf 14698504347) (lf 3252619) (lf 1482805))) (node (node (lf 47832447000599) (lf 103916399665309) (lf 139104396091565) (lf 47832447000599)) (node (lf 2080595991) (lf 13893165251) (lf 3219847) (lf 2080595991)) (node (lf 11745468587) (lf 1794261) (lf 3375425) (lf 11745468587)) (node (lf 104465954168998) (lf 1135028616763703500) (lf 3359103) (lf 104465954168998)))) (node (node (node (lf 13423149193) (lf 8120639513) (lf 1144036915530088606) (lf 139649252048936)) (node (lf 7969714099905612644488) (lf 69823216705583) (lf 25233924152) (lf 7969714099905612644488)) (node (lf 10805821596) (lf 13893198019) (lf 3260687) (lf 10805821596)) (node (lf 15906250925) (lf 188022797295638) (lf 3490133) (lf 15906250925))) (node (node (lf 1234000593027235859) (lf 11584834534455803985946) (lf 16712016073) (lf 117660227125306)) (node (lf 120409073868947) (lf 4228358177) (lf 1711436585126035516) (lf 120409073868947)) (node (lf 98967590576290) (lf 14832771277) (lf 3277089) (lf 98967590576290)) (node (lf 12819226791) (lf 1117012018962530456) (lf 3424613) (lf 12819226791))) (node (node (lf 99516071190675) (lf 8389107771) (lf 7584194605) (lf 138552827412566)) (node (lf 14832345243) (lf 5704884293) (lf 17114579134) (lf 14832345243)) (node (lf 10920724719606218145828) (lf 13893198023) (lf 3424565) (lf 10920724719606218145828)) (node (lf 11363464596172608667668) (lf 68725718605909) (lf 3449251) (lf 11363464596172608667668))) (node (node (lf 100615582834835) (lf 139100905971885) (lf 1648379043718479918) (lf 100615582834835)) (node (lf 6375596055) (lf 1646665) (lf 3416479) (lf 6375596055)) (node (lf 12550758563) (lf 1761475) (lf 3547567) (lf 12550758563)) (node (lf 1515577) (lf 1826911) (lf 3539327) (lf 1515577)))) (node (node (node (lf 1679517) (lf 136901614297269) (lf 565285) (lf 1474612)) (node (lf 1269787) (lf 105015911309487) (lf 141303956185305) (lf 1269787)) (node (lf 11476967587) (lf 1679437) (lf 3178773) (lf 11476967587)) (node (lf 1433647) (lf 14967038151) (lf 3424599) (lf 1433647))) (node (node (lf 10403111059) (lf 1414163272302936090) (lf 136905372803241) (lf 139650460008506)) (node (lf 2214830107) (lf 1441185969646010400) (lf 140754468831452) (lf 2214830107)) (node (lf 161631296618535) (lf 15906611405) (lf 3309863) (lf 161631296618535)) (node (lf 7583703087) (lf 1558297154291458122) (lf 3285391) (lf 7583703087))) (node (node (lf 117110136316053) (lf 4094074925) (lf 8389500973) (lf 2031736)) (node (lf 12684861589) (lf 1630279) (lf 141304224751857) (lf 12684861589)) (node (lf 97318121824393) (lf 62127843434569) (lf 3408183) (lf 97318121824393)) (node (lf 101167217803412) (lf 68725718556749) (lf 3187075) (lf 101167217803412))) (node (node (lf 100615985488019) (lf 1135011022027194524) (lf 1657386792662171696) (lf 100615985488019)) (node (lf 14966595743) (lf 1477224663142137864) (lf 3547567) (lf 14966595743)) (node (lf 7315234859) (lf 981902380739608722) (lf 3342663) (lf 7315234859)) (node (lf 8120639543) (lf 69825364451407) (lf 117657945423896) (lf 8120639543))))) (node (node (node (node (lf 1597603) (lf 3825639449) (lf 140202699612375) (lf 139648178307096)) (node (lf 963870386017198226) (lf 8523341883) (lf 1153054011597586640) (lf 963870386017198226)) (node (lf 14966579351) (lf 8560226109437932765320) (lf 3244301) (lf 14966579351)) (node (lf 90673421238059478307651620) (lf 186922681532436) (lf 3178833) (lf 90673421238059478307651620))) (node (node (lf 1433759) (lf 136901614280873) (lf 1900710) (lf 1490998)) (node (lf 10404224882845128286226) (lf 140200551833775) (lf 140754200232120) (lf 10404224882845128286226)) (node (lf 3020234789) (lf 6241755205) (lf 3162395) (lf 3020234789)) (node (lf 4228243495) (lf 136903762043081) (lf 3391835) (lf 4228243495))) (node (node (lf 46730922074131) (lf 104466222637210) (lf 1933482) (lf 117661971955796)) (node (lf 4093911069) (lf 1614019) (lf 69826438225983) (lf 4093911069)) (node (lf 12282306727) (lf 7449731147) (lf 3162411) (lf 12282306727)) (node (lf 11216124826914795126824) (lf 14832853195) (lf 3441009) (lf 11216124826914795126824))) (node (node (lf 1237015) (lf 68723570810925) (lf 16980484301) (lf 139654083887216)) (node (lf 2214846487) (lf 118211393167559) (lf 3162371) (lf 2214846487)) (node (lf 8560118009301034123400) (lf 114912791199944) (lf 3391803) (lf 8560118009301034123400)) (node (lf 11437260579666835849238) (lf 139103053766813) (lf 3441021) (lf 11437260579666835849238)))) (node (node (node (lf 110512261243017) (lf 66524279119897) (lf 140202699579551) (lf 117659019165736)) (node (lf 10330428900450345598984) (lf 8523341871) (lf 1153054011328954544) (lf 10330428900450345598984)) (node (lf 2214846489) (lf 13893214411) (lf 3162383) (lf 2214846489)) (node (lf 15906218155) (lf 990910679573102740) (lf 3391829) (lf 15906218155))) (node (node (lf 1543675923) (lf 1116994424628641944) (lf 16712081641) (lf 139650191573046)) (node (lf 120409073885339) (lf 1144019321196298398) (lf 208915598770268) (lf 120409073885339)) (node (lf 99517145063587) (lf 13758980293) (lf 3522847) (lf 99517145063587)) (node (lf 12819243183) (lf 136903762026649) (lf 3342687) (lf 12819243183))) (node (node (lf 46732801187861) (lf 4094124085) (lf 1941613) (lf 139652204838996)) (node (lf 6241624093) (lf 1613893) (lf 141304358756543) (lf 6241624093)) (node (lf 819750800968704162) (lf 14027448523) (lf 3309873) (lf 819750800968704162)) (node (lf 1387141674337476644) (lf 999920078253801626) (lf 3375481) (lf 1387141674337476644))) (node (node (lf 47832446984211) (lf 139100906021045) (lf 1135039063399170220) (lf 47832446984211)) (node (lf 4228112411) (lf 14430036163) (lf 3227907) (lf 4228112411)) (node (lf 11611234467) (lf 1745091) (lf 3408193) (lf 11611234467)) (node (lf 104465954168982) (lf 995415378645057692) (lf 3383707) (lf 104465954168982)))) (node (node (node (lf 630813) (lf 66524279021593) (lf 1144036915261587614) (lf 100067638165556)) (node (lf 7969822186296669536392) (lf 69823216705567) (lf 25233924152) (lf 7969822186296669536392)) (node (lf 10805821592) (lf 14698537163) (lf 3293455) (lf 10805821592)) (node (lf 12684992677) (lf 188022327394326) (lf 3539285) (lf 12684992677))) (node (node (lf 10134659219) (lf 1414164371881812010) (lf 16712016041) (lf 1523770)) (node (lf 837756402579759250) (lf 4228259873) (lf 141304224653533) (lf 837756402579759250)) (node (lf 98967590600869) (lf 15906513101) (lf 3195173) (lf 98967590600869)) (node (lf 1450033) (lf 1117012018962432152) (lf 3457381) (lf 1450033))) (node (node (lf 99516339626131) (lf 33539064504365) (lf 68727060930637) (lf 139652339056726)) (node (lf 10805813397) (lf 1459212463857270853) (lf 141304359002361) (lf 10805813397)) (node (lf 10920724719606218145800) (lf 14966972619) (lf 3506485) (lf 10920724719606218145800)) (node (lf 103916265447589) (lf 51133398294557) (lf 3473785) (lf 103916265447589))) (node (node (lf 100615985504407) (lf 139100905971869) (lf 1648386740299874350) (lf 100615985504407)) (node (lf 86441664369572614550798358) (lf 44535120437257) (lf 3449251) (lf 86441664369572614550798358)) (node (lf 837765199746654370) (lf 1761427) (lf 3195205) (lf 837765199746654370)) (node (lf 3825655861) (lf 52232909938767) (lf 92369177608216) (lf 3825655861)))) (node (node (node (lf 1679533) (lf 101717107875993) (lf 7315431461) (lf 131953475846196)) (node (lf 32437539397651) (lf 105015911309471) (lf 141303956185273) (lf 32437539397651)) (node (lf 11476983971) (lf 5167996997) (lf 3227925) (lf 11476983971)) (node (lf 3288719399) (lf 14430036119) (lf 3473751) (lf 3288719399))) (node (node (lf 1237139) (lf 1414164371814563866) (lf 132506789159081) (lf 116561655005256)) (node (lf 1946378261) (lf 1441185969645944864) (lf 140754468831420) (lf 1946378261)) (node (lf 100616656707747) (lf 1695823) (lf 3375401) (lf 100616656707747)) (node (lf 3288703017) (lf 1558297154291458074) (lf 3309935) (lf 3288703017))) (node (node (lf 117110136348821) (lf 4094074909) (lf 13429788193594314162220) (lf 2064508)) (node (lf 14832345237) (lf 47834058006599) (lf 141304291885304) (lf 14832345237)) (node (lf 101716168335497) (lf 62127843418185) (lf 3424567) (lf 101716168335497)) (node (lf 103366241058964) (lf 68725718556701) (lf 3219847) (lf 103366241058964))) (node (node (lf 118209782145171) (lf 1564735) (lf 13577312605488510795824) (lf 118209782145171)) (node (lf 10671579287) (lf 119311039013063) (lf 3383707) (lf 10671579287)) (node (lf 4094042157) (lf 1744981) (lf 3408201) (lf 4094042157)) (node (lf 31339772715033) (lf 69825364451359) (lf 1245208) (lf 31339772715033))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x185e0fe82090c2d 0x1262336c2130c15 0xddc004449983fa 0x13dc2f3466f86ea) (w 0x92339c4af0ce3 0x177c28846758a22 0x19de000802509d6 0x12c233cc2d30c85)) (q (w 0x19f6228867b84c2 0x8233fc2930995 0x161a340c46908ce 0x173c24846838bba) (w 0x143a342c59909fe 0x17bc2ad46838d06 0x139c2ee85028ab7 0x13c343c0010032))) (q (q (w 0x139e27380008d13 0x141600c84ed0a09 0xccc010468b8a22 0x1a36223844d0336) (w 0x82347c2730d01 0x13fc2c6469187ca 0x19e633c86488d27 0x16da34ac6930b31)) (q (w 0x103c26a45b789f2 0x13430e4697854a 0x17942e846998bfe 0x134234ec5b30d37) (w 0xa8c016469f89b2 0xccc25e46a1854a 0x1a962f7853e8d47 0x10a2353c4db09a1)))) (q (q (q (w 0x1132354c141086e 0x13ac00046ab82ea 0xcc435144eb89da 0x1a8e12d81ce89db) (w 0x1ab617584350851 0x154a357c21d03e1 0x1ac624b869b8d36 0x10a22bdc5cd0af5)) (q (w 0x17542f946b385d6 0x159235bc59d0d6b 0x1ae611b856589fe 0x171a29dc5cd0a75) (w 0x17b235dc5d30baa 0x1afe2e786bd8bde 0x163a360c2270951 0x15fe2bf86c38bca))) (q (q (w 0x1b162ca85b10aad 0x7c227dc4fb0b29 0x93c11b45958432 0x1afe35f84948d8f) (w 0x163c27a85d10929 0x156627e85588d93 0x17b2365c3a70945 0xe9425346a58d4a)) (q (w 0x1b3e2f285e28d9b 0x1b4624d84b30ba2 0x12ca27cc4f90a89 0x8740f7454584aa) (w 0x13fc2e1847c8da7 0x9bc12346d58bda 0x13fc2f684cc8daf 0x1b6e23884c88db3))))) (q (q (q (q (w 0x1b761c9834b0991 0x14a236cc6d90aa1 0x9405485110bbe 0x13341a684ca8a23) (w 0x13dc2e984928a53 0x149e2ee85268dbf 0x132a27bc4f70ba5 0x16c429146b58d6a)) (q (w 0x1b862ad853e8a47 0x16ca371c46d0041 0x1afc26445b38bca 0x154e2f285528dcb) (w 0x15ba373c3450991 0x87425346e98aa6 0x1bb621784a28dd7 0xb2349c6930bd9))) (q (q (w 0x51c2ca46ef836a 0x1bc617584248b2b 0x91a379c40d09a1 0x51c21346f58542) (w 0x1be633885908def 0x1b8a338c6710aa9 0x17542a146e388d6 0x1bee10e84a88a87)) (q (w 0x146237ec451095d 0x16bc279c02509e6 0x11ae23580208a33 0x12c22d7c3430dcd) (w 0x11aa373c25508a2 0x562235c27704ea 0x17bc2cc46ff838a 0x16762ea859c8e03)))) (q (q (q (w 0x1332381c6b70725 0x1af42f04705851a 0x1c2609c84268e0f 0x160a385c6c30ba1) (w 0x174424845838b96 0xe1c2c7870d89ea 0x1c4609f81f08e1f 0x109a389c2090929)) (q (w 0xba421247158862 0x1a461f386908e2f 0x194216dc33905b5 0x1c663218339874e) (w 0x59a38dc2f10849 0xfac371471d828e 0x16fa38fc4c1097e 0x9423a85170b5a))) (q (q (w 0x16fe38685e288eb 0x12ca386c04d03a1 0x13a4273472184c2 0x13d42f1867a89cf) (w 0xe12274c4970ba2 0x19cc2e94723809a 0x1c9610784948ba7 0xe5a281c5030031)) (q (w 0x1a2c012472785ba 0x78435a855e8d17 0x10bc26e84a48d6b 0x1b414081e28e53) (w 0x1cb610e81d88e57 0x12f227ec4fd0ae5 0x136425f457389b2 0x1cc60a584288e5f)))))) (q (q (q (q (q (w 0x1292399c14b0859 0xfd42684735844e 0x1ce61bd80b68e6f 0x11f239dc2d30705) (w 0x16641ca473d838a 0x16662c6806d09fe 0xe1239fc06d0729 0x4a40e947418d92)) (q (w 0x1d160e281568e87 0xe0a3a3c12903a9 0x15823a4c3930d2a 0x8e23a5c5a10b62) (w 0x17b4382474d849e 0x1343a044ff89fe 0x157e2ea855e8e9f 0x163e27a858f0e75))) (q (q (w 0x2623a8c129039d 0x1b7c2f347538446 0x1d562e984928dbf 0x26a3abc7070965) (w 0x17bc2e1475980ba 0x174a2e1c47b0bda 0x12ba2e9c49308a2 0x12ca27ac4f50bc6)) (q (w 0x144c01245ed84b6 0x12442c785d08a27 0xc003837c8b1f 0xa343a581e286fb) (w 0x1d6e03681fb0e7e 0x132a3aec7030991 0x1c2c1c1475f850e 0x172c2e4470b8922)))) (q (q (q (w 0x1d860a084268b93 0x11ea3b1c2d305f1 0x15d42b1476588a2 0x16062ea85808ac7) (w 0x16d23b3c2dd0e05 0x19cc2c845b58baa 0x1da616983830ce7 0x1da22c8c5d50b21)) (q (w 0x714241476988a2 0x1db626b84d08ed7 0x1cc28a85bd0a41 0x13942684073804a) (w 0x143e2ee850e8a43 0xb23b7c2a70059 0x10aa3b8c40f081a 0xbea1cdc39b0dde))) (q (q (w 0x10f439a457f8afe 0x1dd614081e08ee7 0x1823bbc33706cd 0x3760ee81d901ba) (w 0xe4a3bcc4db0945 0xfa4010477b8682 0xd44245477d87d6 0x2c321477f85e6)) (q (w 0xaea046c08d0c22 0x198431b81c5050e 0x19fa3c0c6110cb6 0x100c26645c38b86) (w 0xab23c1c29b0cff 0x7ca156c2af004e 0x51c0f642af8296 0xb5e16b84208f0b))))) (q (q (q (q (w 0x92c12280d30d19 0x12c436785c48f0f 0x114432545c588fa 0x171622885c48f13) (w 0x923c5c1750489 0x178c25846838d06 0x1c1c25845e38bca 0x1e3e00780928f1b)) (q (w 0x15da09ac11d0269 0x5cc12245778bbe 0x15e62e685788f23 0x142a3c9c3f90725) (w 0x782285c0190b5a 0x12ca3cac1ab0352 0xc3c222426984d2 0x143e28780248f2f))) (q (q (w 0x823ccc1710489 0x91a3cdc46308ca 0x354123479d8206 0x1e862f185d08f3f) (w 0x12522aac5d50aa9 0xc5c22245d58f42 0x1e8e178842c8f43 0x72a3d2c01f04f9)) (q (w 0x1c9c21547a78312 0x4d23d4c1e70272 0x83c3a741358316 0x13be27780008e9f) (w 0x62000c4f10001 0x141c00c44f18a12 0x6628680188a0f 0x92284c5150049)))) (q (q (q (w 0x146c01a40258a2e 0x3de29780f6806b 0x61e2e5854d030d 0x1492286c5b10b41) (w 0x15d401a45158aea 0x3de2ba80f6806b 0x159a28bc5ef0b49 0x17942d3451b8bca)) (q (w 0x14be2ee85468a4b 0x152229bc5df0a6d 0x177c2c245478bbe 0x147e2e6851e8a93) (w 0x13c2277c5cd09dd 0x16f428444f18b7a 0x62d680008a13 0x62012c5ad0049))) (q (q (w 0x6b43d340198ad6 0x11140c7844c8a9b 0xa040fc82ba8acf 0x15d610287508ad7) (w 0xeac2c2c4350951 0x76c0cb81328b43 0x169e02c85a583ba 0x11ba2d6c1290d45)) (q (w 0x12c22d8c4450ace 0x96c22885ad0ce2 0x169e00185a68b7b 0x17e22e5c189088d) (w 0x17da2e6c21103f2 0x17362e6860b03f6 0x11122eec1070109 0xa420845df890a))))))) (q (q (q (q (q (q (w 0xa4c2664411882a 0x17963828622882b 0x17942f7c2870999 0x19c621884248bcb) (w 0xd5c226856702ed 0x1e6c22346a38056 0x524216475182ea 0x80c10085f68f4f)) (q (w 0x182c10b85f88403 0x5d43c342018402 0x1e1e12a82ba8407 0x198432c83f90ca1) (w 0x15d612785748f57 0x1eb610982090c11 0x1b6614386d90ae9 0x19823d7c2d50705))) (q (q (w 0x17ba3d8c7ab0db2 0x1ec430847b38be2 0x13bc29547b18c3a 0x1ede21a84a28f6b) (w 0xf0a3dcc2810c5d 0x29434347bb8066 0xebc11184a68f7b 0x1f0621784a48f7f)) (q (w 0x1c4e2ba869b0e25 0x78a3e1c20d0925 0x81415d47c58526 0x3841f747c7838a) (w 0x1f2e12787808f93 0x49612b8125039d 0xaea12bc07b03dd 0x1eb424947cd838a)))) (q (q (q (w 0x117c00c85b88f5b 0x16e61b587b088bf 0x17fa3e7c20d0249 0x7d410584a70752) (w 0x93423087808417 0x1f2a3e8c4c1097a 0x1c8c2ff83a90dda 0x13ec2b787d107a2)) (q (w 0x8cc2ba85570aa6 0x197c3d886110416 0x1eba105c5b90c92 0x139c28187b187a6) (w 0x1f3c0e9804f0096 0x124c2e886c30aa6 0x82c32e820d0252 0x16e432486110cb2))) (q (q (w 0x1a0425f420b8c3a 0x1f2e09484208b73 0x1f4609486b1039d 0x55a3e9c00b05f9) (w 0x13c0e841578016 0x1eda12cc2590fab 0xe9c3db47d78762 0x1f6616984208f6f)) (q (w 0x5523edc04b0e81 0xb23eec1a30352 0x1a141ca47df85e2 0x1f8608f81768d0b) (w 0x1341c28327070d 0x143c29885030226 0x6941a680bd037e 0x133415e82bb01e2))))) (q (q (q (q (w 0x15bc11c82370996 0x154c2b286bd09f6 0x93c14385510aae 0x18443f1c575040a) (w 0xdb432447e58cc2 0x82e10587e50fcf 0x18723f2c4310de1 0x15542d6420b8416)) (q (w 0x1fae1a583928fd3 0x2a236ec4010db9 0x1fb612c81d10096 0x8e23e8c20d0fa1) (w 0x17842aa85650fda 0x1ae42a847ef8bce 0x140c0bec12502fa 0x17b425883dd07be))) (q (q (w 0x1424287852d0fde 0x149c28146b984b6 0x17b411c83dd0fda 0x1b3c28d8259024a) (w 0x1fb62f985f10aaa 0x81412d86b90a52 0x15a235cc6110772 0x69411b87ef8fd2)) (q (w 0x1fb426547f184b6 0x1ae4102825b0fe2 0x8e235cc6110772 0x1fb612d80f10fde) (w 0x1fb426687e90be5 0xa1c30886b9040a 0x1f3a35cc6610416 0xbc1ca46b18d62)))) (q (q (q (w 0xf8427885a88f9f 0x7442aa856887c3 0xf8406180cd0472 0x17b4258832b02fa) (w 0x3c428840c384b6 0x14a405f80310fe2 0x74411c84cb099a 0x17842aa85650d7a)) (q (w 0x30e12d80c30bce 0x82c3088287040a 0x2a20bec6b90772 0x1982054c0ed0066) (w 0x1c1c266417d82fa 0x13341dd85ec87c3 0x159435e85eb0472 0xa1c2d685510ab2))) (q (q (w 0x5f4105825b0cb2 0x198430882050c22 0x82e22d850482fb 0x12c2278c32d06cd) (w 0x5f430e451188ba 0x16a610686b082fb 0x83424a869b04b1 0x16b60b4844684b3)) (q (w 0x1a6e2e885530e85 0x14122a3c54702d5 0x3c433b46b18656 0x14a411b8239034a) (w 0x1f6c143824f0996 0x1f0c2e8851b041a 0x1a1a33bc6110c92 0x12c1c084210656)))))) (q (q (q (q (q (w 0x16cc2a9812903a6 0x16a43e186770ba2 0x1844106864904b2 0xe0634d87c284b3) (w 0x96632e82590bdd 0x14d22d4c30b0889 0xdac3d545358a12 0x17bc34dc36d0cef)) (q (w 0x1f0c32e425984b2 0x9642f984f70c22 0xa1c12787c684b3 0x1ec1d487528d73) (w 0x16161d885848e87 0x4523a9c4350de1 0x1f0e04b809901ae 0x19d23e3c6cf0ab9))) (q (q (w 0x132c07881a50a8e 0x8e411b84cd0a52 0x155428d86bd024a 0x1e042b8856f0ada) (w 0x1374143824f040a 0x742092c6110466 0xee433b45478aaa 0xa1c1bf86d90186)) (q (w 0x14d408940c3840a 0x30c3f186488a6b 0x96430881250cbe 0x49633080c382fa) (w 0x15dc282812705ad 0x966229848282fb 0x12a2092c1250c39 0x93c3e6456d885e)))) (q (q (q (w 0xd8400c858a8aef 0xa5423984ca8cef 0x1b163628386852b 0x1b66164835505e5) (w 0x1c32202c5190809 0x6f415d4519840e 0x178428b83bc8e1b 0x11c416f875c8f03)) (q (w 0x1f3602281d08ebb 0x1f8e0f181a703c9 0x1442206c40d09a9 0x15540e7426784ce) (w 0x98c19286768a23 0x1fa625884af04ca 0x5f61b0817d0b11 0x1fb623d86bb0925))) (q (q (w 0x1fbe13a82770041 0x8a43f8c05d03b5 0x117413184b48fe7 0x1cfc34a8722896b) (w 0x1a1e16a86868d2b 0x4523fac4610889 0x1fde04d809701f2 0x74a2b5c1c50ad5)) (q (w 0x1b1609482d30d8a 0x26c04b80790229 0x1b0c20c838280f3 0x78220cc6cf095e) (w 0x5cc22347f9851a 0xa643ca84ca8ff7 0x4ac12e81ce8ffb 0x20062df84b08fff))))) (q (q (q (q (w 0x1d72401c2550961 0x1e5423e475d8802 0x32c1c24805837a 0x3141c24807819e) (w 0x31640382bd0192 0xc8e19183250705 0x31e16080c70575 0x91a404c5bf0965)) (q (w 0x78a405c27f013a 0x29a406c29b00d2 0x3d4266480f8062 0x10b207ac29b03c6) (w 0xfe42cc429b829e 0x10dc25445998e46 0x22607c80889023 0x3e620082df0725))) (q (q (w 0xaea16fc25f0fa9 0xf8439047d584c2 0x1f521f0c3d507f2 0xa8c125415382a6) (w 0xf541c2481382e6 0x205e26e86ec902b 0x1ea240cc26f03bd 0xe1a3d4c55f0b3a)) (q (w 0xd041b1481b85a6 0x207617e836385f6 0x67e0d3819f0575 0xaec25886cf0add) (w 0x207e15084d4834f 0x13320e5c1af0395 0x1332075c0e901d6 0xa44345482187f2)))) (q (q (q (w 0x209615084d29047 0x1332413c3f90729 0x49c0aa482987fe 0xfec1ca482b837e) (w 0x28c14280f6905b 0x1ae035882c8147 0x3de12e812b03a9 0x212095c4330ded)) (q (w 0x98c258425d81fe 0xd8c3e9428588ba 0x2040f743638016 0x1b1602686c48fa7) (w 0xd261cb83490729 0x76c0ef82270265 0x20be06a80b8905b 0x2da418c18b02ed))) (q (q (w 0xcbc18d40d381a6 0x20ce1fc84c8865f 0x1a2a41ac33b05b1 0xec06e48378386) (w 0xec031483983ba 0x7c4082808480c7 0x7dc0f0483b83da 0x177601f85dc907b)) (q (w 0x16602c805f0171 0x2241fc41b039d 0x109421382e50296 0x68c33a48418862) (w 0x3ae265852901d6 0x13020a2c145084d 0x1b8a13bc68104ee 0x210e26084bd04e6)))))))) (q (q (q (q (q (q (q (w 0x211619e80e10041 0x211e1bd83790011 0x822e0c4f30b81 0x764135c26b04da) (w 0x212e0ba844a9093 0x912426c00500c1 0x884252484f84de 0x9543114851887a)) (q (w 0x2156164844490a7 0x109236dc6bd0db5 0x147c028485785ba 0x216e0c082ba90b3) (w 0x11ea42ec1770899 0xaea42fc343069a 0x84437f486184c6 0x1af436e46ff8016))) (q (q (w 0xd343f546dd8e02 0x12c40bf847c8fd7 0xa64265445988b2 0x6f441b429988e6) (w 0x9941ef84b2837b 0x13d627a859a906f 0x3ce26680f30729 0x140a431c4610979)) (q (w 0x46c099486588aa 0x21a609b812090cf 0x15b2435c2910999 0x10d4212486d875e) (w 0xe3c1b782d890df 0x17062e0847685b3 0x21c6001811b01b9 0xaf416181a1038d)))) (q (q (q (w 0x71e2a981ce8343 0xe0a161c13f03d9 0x1740ef48738d86 0x21de126880090eb) (w 0x130a43cc175088d 0x474099487b84de 0x21fe146883c90fb 0x772440c25b0961)) (q (w 0x15aa441c05d044a 0x86c0f8488584aa 0x8440ac488780f6 0x7dc0e748898016) (w 0xa4e14981e09117 0xb212ec03d04b9 0x47441847178e2e 0x1f860d887e09063))) (q (q (w 0x492061c4c50185 0x741f8488d898a 0x73406143ed87da 0x15d437485768187) (w 0x50e0a181ec87e3 0x19620b1c1b702c5 0x18e22bbc64907aa 0x6c1f9488f88a2)) (q (w 0x224608282aa87e7 0x200a449c31905e5 0x1c1c2f748958d9e 0x109a44cc803112f) (w 0x2c2bf489b829a 0x13fe27f85e08aff 0x12ba44ec1890391 0xd3c27844ff89fe))))) (q (q (q (q (w 0x13c62c88382869f 0xf041de80f1101d 0x140c402850e901f 0xd7c16882f8913f) (w 0x1dbe154876e85f3 0x1862450c0af0491 0x1404248a384aa 0x9c01582f3114b)) (q (w 0x22a603f81f2914f 0xd2359c4390d65 0x14142758049013e 0x12621b8426806b) (w 0x27e1aa82c90635 0x16e213bc2770979 0x22ae1f283e70fde 0x1e72456c1b302ed))) (q (q (w 0xa8c26a479d8212 0x22c63408446915f 0x22ce0cb80e104f5 0x77a45ac28d0ccd) (w 0x3643f848b78332 0x10ae174842a9173 0x9241228101105d 0x6160c2885a905f)) (q (w 0x216e265852908e9 0x10b245dc2130c1d 0xdac32848bd86b2 0x66c199846e917f) (w 0x230635584470d1e 0x230e13982710041 0x2e2462c05f03bd 0x77a463c2490202)))) (q (q (q (w 0x12f2098c13104ea 0x1352464c4c108d6 0xfa43f748cb854e 0x1de21f4c4bf097a) (w 0xfa2466c3ab0876 0x17e238fc71f08d6 0x1e622fcc21503fa 0x1ba40e7479984e2)) (q (w 0xdec00448cf8576 0x11342b387e091a3 0x3ac06486b091a7 0xaf433d87210302) (w 0x15c42f385f30faa 0x51c0f840c984c2 0x53415381ec8303 0xd461a882f28d63))) (q (q (w 0x1e123eac01b0265 0xabc33748d58432 0x121c0ca81c891af 0xbbc2164195891e) (w 0xa7414f802c85df 0x22a4177800891b3 0x236e21c842a9153 0x7cc45483a10f4d)) (q (w 0x1d411843a1829a 0x1c7e26c871e8463 0x19f23dec0a10f79 0x12fa36fc2090dbe) (w 0xaca13ac27508da 0x3fc125446d836a 0x9ac45048a9820a 0x228622384630f36)))))) (q (q (q (q (q (w 0x19246ec409079d 0x19604b809901ae 0x2da46fc1250c75 0xac15840b781a2) (w 0x4041e748e18052 0x6cc22348e38212 0x239e2fc849291cb 0xa6a05bc039016d)) (q (w 0x2d4004429b886e 0x1b1610286c491d3 0x22112c22503b5 0xac155407f80fe) (w 0x23b61b4835a91d7 0x772477c1250c6d 0x1b241c148f18436 0x37c07081de8d93))) (q (q (w 0x23d6094862091e7 0x26c2d38089012d 0x7b410d85dc8113 0x2dc0ef45dd83e6) (w 0x7b41188008816f 0xdc004423183e6 0x188e1468622806f 0x8d62e8851b0469)) (q (w 0x2247bc2870c6d 0x1c2a47cc02d0f4e 0x1c3a47dc70f019a 0x1d7c31b48fd809a) (w 0x18f63dc863c91ff 0x187a01ec03d0011 0xb23dcc6390186 0x98430c490180ee)))) (q (q (q (w 0x1c8430c490384aa 0x1d7a482c4b304aa 0x1512383c5450e0e 0x8a40304897912e) (w 0x1712483c1df03b2 0x5340f64909838a 0x22d645a86289217 0x92a47ac8f50c25)) (q (w 0x22f2125c02d0166 0x19b245ec02d029e 0x34c05b466d83fa 0x34e143863c816f) (w 0x1a2a1f9c01f07e5 0x96c11b41118222 0x1d603a8008921b 0x17da487c75f0c65))) (q (q (w 0x12ca2fbc213042a 0x208a403c3df100e 0x62c43e4823906e 0x6fe0df8860906f) (w 0x130a430c3730ca1 0x151431b487d8fde 0x208e14788229223 0x18da006c00d05f9)) (q (w 0x1d8a489c4b104aa 0x221a2c34b068a 0x5a411e476386de 0x24563a6861c847b) (w 0x245e12782090575 0x3248cc2030011 0x1ce41e7400d8a02 0x14060d98246879f))))) (q (q (q (q (w 0x76a39cc1ad0919 0x48248dc0d701b2 0x16ac1f1491d82ea 0x22ac13b40198032) (w 0x16ae34084c287c7 0x22455c68f0981 0x1dbc26a491f80aa 0x248e18984449243)) (q (w 0x1862492c40709a1 0xa8c48c46198cf6 0x18664018618924f 0x200c11b844f0b59) (w 0x24a612a86cf0a36 0xf3e00e833d079d 0x12bc2598255111d 0x24ae18b85b0911f))) (q (q (w 0x21f2496c3170acd 0xaa426a49239246 0x23ae01488ea925f 0x222498c11b0011) (w 0x22602e8229075e 0x1302499c33d08dd 0x1a44464446b88d6 0x12a213ac4dd04ea)) (q (w 0x34403049358456 0x24c406e40398072 0x3761bd83791076 0x81c02685470191) (w 0x1cae0fd872a8a8f 0x12922a3c2550a8d 0x23ac26a483b843a 0x151e14385469263)))) (q (q (q (w 0x122200cc3270031 0xea425449378326 0x21160cd88449273 0x34a162c2c5065d) (w 0xe4445f40d38466 0x23060ba88c0865f 0x27a36dc4010db5 0x6cc22688e50666)) (q (w 0x103c377842d005a 0x249426986f309a2 0xe8615383a091cb 0xe1206ec37301b9) (w 0xd0c23f404f809e 0x14642ff4343869a 0x24962f7866088ff 0x134a374c6e90ae9))) (q (q (w 0x19cc391493b89b6 0x123c3bb84888ce7 0x14628e80508e47 0x147639f874b0e55) (w 0x80a235c46b0ae5 0x12fa2b9c4cd04fe 0xf941f388c30dc6 0x24ca1f2c4dd1086)) (q (w 0x1aac423474b87e6 0xc642264777862e 0x24d2493c173124e 0x204a499c3b10882) (w 0x1b4a05ac927016a 0x228203ec29f00fa 0x136c3b9481382ea 0x1c4603d87109143))))))) (q (q (q (q (q (q (w 0x78a13ec19b04f9 0xa3430e892783ee 0x7e430449358c4e 0xa740a1493d83ee) (w 0x187412785188287 0xa7631b86490bfe 0x92228cc2291271 0x6c23745018a02)) (q (w 0x64c122493f803a 0x13320c4c1c90312 0xd5421241938f1a 0x250611087848f1b) (w 0xdec1bc87610011 0x52408f824a8ec3 0xbcc47c424b884e 0xdec1bc89189287))) (q (q (w 0x25163fd802c9233 0x9224a3c6ef084d 0x2cc0ba88c19182 0x252648c8847128e) (w 0xdcc4a180b31181 0x211c003800302ea 0x1cca059c949086a 0xacc35588c186aa)) (q (w 0x2cc01580291232 0xc5c35540b3908e 0x252641e861c9287 0x12c431385e70abe) (w 0x2524313494b8cbe 0x924126894a9293 0x2bc46c8139089e 0x1d444a18427088e)))) (q (q (q (w 0x246413f881302ea 0x211c05983e5085e 0xf9600e87a48167 0x1e960b88465088d) (w 0x189a409c2f30f4d 0xa3431649198e0a 0x253641b82489297 0x249a3abc7570991)) (q (w 0xbb421249278abe 0x25464a384d4929f 0xb24a9c7690c85 0x246c08a49439286) (w 0x22bc4a188469237 0x1a8412549438166 0x255611485848497 0x250c204824b108d))) (q (q (w 0x204c016424b8166 0x10d44238813800e 0x250c20384090496 0xa9426a424b8166) (w 0x2cc125840b1287 0x255e17984248497 0x15724acc4510cb5 0x17fc39582550bc6)) (q (w 0x178e32886270c6e 0x184c31d83f10c41 0x178e2f1865e92b7 0x10923e0c4db0f81) (w 0x24f44ad495d8592 0x1dd4313495b8c5a 0x177c0d984d292bf 0x12142234961889a))))) (q (q (q (q (w 0x10b437781b109a6 0x25864b0831905e6 0x197a4b1c21b03dd 0x10e40a249659222) (w 0x21f43f788b692cf 0x25a62ad8948916f 0x51c215496b8b9e 0x9c01589508857)) (q (w 0x25b61c2864892a3 0x5124b7c95f0c6d 0x14742ff4971886e 0x147631b86510c4e) (w 0x25ce24a81fd0c59 0x7824bac3930ca1 0x1e9c423497783fa 0x1c041fa839305ba))) (q (q (w 0x124420386510b9e 0x5a411f49798cba 0x113421a889292f7 0x6d40d98947085a) (w 0x101e2058409080e 0x197a449c9290add 0x25e420384d309ae 0xa04449888492fb)) (q (w 0x196c4b886270c22 0x25e4203893b0c6e 0x1ac205ac97d016a 0x134c0a68427093e) (w 0xb44bc80b5080e 0x11f205ac4090816 0x71422783430b82 0xbcc4b38611088e)))) (q (q (q (w 0x67401584c506f2 0x13540da842d0366 0x10b416e8393016a 0x156c38081e300e2) (w 0x12542eb85cf0b92 0x1974313865b03fa 0xa9c0da827f0d3e 0x5361c880b509aa)) (q (w 0x6f428282510575 0x6ce05a84d4833b 0xac4a8871512c1 0x148426a81b5004e) (w 0x21840a68391016a 0x18dc1408626829b 0x174428d89148503 0x10d440944078926))) (q (q (w 0x9c0158847084e 0x2d40a684d5036a 0xb4c387414d86e6 0x139c0378348836b) (w 0x1dc4b143498a1e 0x102e497802c8813 0x11f423d83230379 0x2d40a6840a88f7)) (q (w 0xd2403787e28a43 0xd26283850309de 0x250c3bb814d0059 0x94400c46b1816a) (w 0x10c2b58385070e 0xc0c21c80950c22 0x17fc21682f30602 0x196c4b7872b0272)))))) (q (q (q (q (q (w 0x13f42e7855b0c6e 0x12542e886c30bb6 0x1a7c25583b903fa 0x174436180c5016a) (w 0x7f424a85db09fa 0x109c09c81e08033 0x173c2ad8019012b 0x9fc31381fd092a)) (q (w 0xaac07d889106f2 0x1f9c0d9814d0d62 0x18da00cc6510a42 0x19c0f881f5080e) (w 0x12442e78701072e 0x1ccc05b809d05ba 0x20c43f0837b11ba 0x24b422684b7115a))) (q (q (w 0x9fc014814d0f42 0xc5c26a88eb09a2 0x6ce00c80b50d62 0x1a4441880b711b9) (w 0xa4496844d06f6 0x27411a40b7862e 0x23741048497049e 0x12dc31a861b02d2)) (q (w 0x9fc3d081b3089a 0x2dc18b84d509a2 0x2d40a686b10032 0x27608f814e8033) (w 0x12141798447085a 0x125205bc4310866 0x189a0d9c61712d6 0x8d62e7855b12ee)))) (q (q (q (w 0x504180c91f0f1d 0x125447381f50cda 0xbcc09c81b3046a 0x139405b8425084e) (w 0x9fc1bc889101f6 0x2d426a802d09a2 0x102c00c86b1029a 0x109a05bc0b5029a)) (q (w 0x113449685df0fc2 0x2dc26884e5062e 0x197435880b50032 0xa040f1401986e6) (w 0x2d43b640b78c4e 0xb2417941b38032 0xc0e4798906846b 0x101e49e855d03c1))) (q (q (w 0x178a24bc24b1261 0x26408f8447089e 0x127424f829b002a 0x3ec2168425086e) (w 0x125c44882ab05e6 0x92c26a8379029a 0x6cc00c80b509a2 0x1e841e7892a892f)) (q (w 0x135420582a9062e 0x1d2c3f08446879f 0x24a420343f387e6 0x196c4ad86370c4e) (w 0x6c0cd89070496 0x47c08d844708de 0x2344189837b0282 0x109c09c83f311c6))))) (q (q (q (q (w 0xde413f8497086a 0x6cc35383cf0556 0x92c0a680b509aa 0x661b9836d0032) (w 0x14d205ac7e90ed5 0xd82072c0e5017a 0x172c244414d8646 0x7ec301419b88ca)) (q (w 0x3a407381e28367 0x73c0a987f881cf 0x17ac2aa855f09fa 0x98414687210192) (w 0x17c0cc802081d3 0x26a0a9c1db1092 0x17c11483af1172 0xdbc1b880088137))) (q (q (w 0x83c02281d2839f 0xaae19e83ee808b 0xde62098019082d 0xaec15e81b90221) (w 0x6e621b86f68223 0xfa21bdc4370949 0x15dc32f43cf908a 0xfce094851087d3)) (q (w 0x192203c1470d65 0x114c432440b80f6 0xa3449385f28827 0x1a6c38244178e0a) (w 0x79c2af85f308cb 0x198414684270272 0x189c2ff865100da 0x9541ee8110892f)))) (q (q (q (w 0x1eac12586371222 0x6fc38285290f06 0x1ea42b885e70be6 0x1b4330828d0c92) (w 0x125c25bc5ff0ca2 0x189c3bc822903ea 0x12a436086110df6 0x191224bc8170cbe)) (q (w 0x34c311451185a6 0xac0ca40d38c7a 0x18b21a8c2f306a2 0xecc24b452190a6) (w 0x1c428945df885e 0x3e4017813b09de 0x16741c3896f0f8a 0x18dc0fc85910abe))) (q (q (w 0x69407246038c4e 0x8e415e88ff0a52 0x15a42b885f3046e 0x18dc12a81f90c06) (w 0x189c32f86490cf2 0x194406986110c86 0x22c11487290cc2 0x173425b45df8bbe)) (q (w 0x255430886270cbe 0x147225bc42f0bbe 0x255425b82750f56 0x17cc41042758bbe) (w 0x1964146873f0b3a 0x1eac32886610c4e 0x253225bc2750496 0x12fc37188f301aa))))))))) (q (q (q (q (q (q (q (q (w 0x147626e884304de 0x1c1433c84f10be5 0x189c324895509e3 0xfa425b86610bfe) (w 0x9d412587ab0a3a 0x14942d483bc84eb 0x1c1427f85f1089e 0x109c04e8446896f)) (q (w 0x2444257844f0ff6 0x147633c838289ff 0x16443f285a98c92 0x197c1f484ff0bce) (w 0x1e5420245df885e 0x179c1a6855f101a 0x7ec27f88970e0e 0xd0434144058c4e))) (q (q (w 0x2c17d82fd103a 0x4ec35686430cf2 0x16044b7880d0272 0x189c2ff81fb0abe) (w 0x14a4078811085fb 0x17cc11c81bf0bca 0xf7417e85690ae2 0x92c31b8255080a)) (q (w 0x7ec14685df0772 0x17fc31386490cbe 0xe4423c86610c22 0x3c621782750a32) (w 0x164c2c1885705f5 0x1c6433c800b0b52 0x14641c886110bfe 0x3c440b83a7085e)))) (q (q (q (w 0x11ac1f4411184ea 0x6fe1e8801909b6 0x6fc07884dd1191 0xd4421241bf87a2) (w 0x6fc1d583a506de 0xe2c0ee4275885e 0x9d60df82750942 0x9d40cb8867084d)) (q (w 0x1dfc2124275885e 0x109c43381910332 0xe941d5842f06de 0xe2c0ef42fb837e) (w 0x9d60df827505f6 0x9d4217836b092d 0xfd435341bf837e 0x79a13ac7010e7e))) (q (q (w 0xa342d185630e12 0x18da17dc06d03f6 0x196439582fd8496 0xd060368661104e) (w 0x113c25685ad046d 0x146c12585e30c6e 0xa3432f83410aba 0x1b433088270cb2)) (q (w 0xbec31385ff0ca2 0x189c33085ff0ca2 0x22841138729085e 0x1d841f44351837e) (w 0x10bc3608351075e 0xd460df82270e52 0xd441d2837307d1 0x6fc11386c10e52))))) (q (q (q (q (w 0x52c21341bf885e 0x10bc1f4884706a3 0xe2e0df821d0e52 0x6fc1d5c42f0ded) (w 0x109c0a58762880b 0xe2c20285a7085e 0x255a0dfc1bf043a 0x18da1c5c95d0f1a)) (q (w 0x101631385ff0e56 0x189c32f84b70cb1 0x1d8a235c6610f56 0x169c1c982dd0e62) (w 0x2084126880a892f 0x14942f984b3077e 0x125c2cd859d0d9e 0x194432c88970c6e))) (q (q (w 0x1eac23586610cbe 0x1ca43e081bf06da 0xeac2b683a5085e 0xd043e389108757) (w 0x189c3d582fb0496 0x197c32885ff0cc2 0x1c143d485f285f7 0xa3403681fb05f6)) (q (w 0x189c33085ff0ca2 0x6fc43683a50756 0x10bc2b687290f82 0x19843ad85fe85f7) (w 0x210403e87168683 0x6fc257844f0ff6 0x16542d2407d885e 0x25b41ca804300ce)))) (q (q (q (w 0x1f42f385910b3a 0x198444b863706a2 0xecc1a0865f0c4e 0x10bc2b687c1037e) (w 0x1f61c8872905f6 0x12bc25a83211045 0x179c32c84cd077a 0x92c35e85170dba)) (q (w 0xe0c31b858d0b22 0x19843248679112e 0x1f0417d807d12aa 0x215c1c94341837e) (w 0x14441c1858d0e02 0x1f44aa83410c9a 0x1ca417d842f037e 0xd061cc842480fb))) (q (q (w 0x1be42d44391885e 0xe461c8856c8757 0x1eaa03ec07d0ca2 0x1f43e0824b0722) (w 0x125e1d385a888d7 0x164424b44b38f56 0x255406e8404892f 0x125c32883830cf2)) (q (w 0x179c2c8855f0966 0x11ac32f86491222 0x1f0439482fb00fa 0x179203ec1bf0ada) (w 0x119206ec5e10d7a 0x189c27f85e10d7a 0x131407881bf085e 0x1f4113821d0956)))))) (q (q (q (q (q (w 0xd9c00f81c881e3 0x9d4472865085f7 0x17fc27f84db0bc2 0x10bc07886610c4e) (w 0x8a4113821d037e 0x3ec48d40f180fa 0x3ee114874304ae 0x8a404d805d00f1)) (q (w 0x8740884079874a 0x652088c07d037e 0x5820dfc72305f6 0x1f209ac1350a9a) (w 0x5c44584257844e 0x119c0a942758036 0xd9e137822705f7 0x17c232c8c7109d))) (q (q (w 0x7640ed85a7106e 0xc44222446b84de 0x8408e80090d02 0x135c33044978316) (w 0x119613784648967 0x119225ac811106d 0x764125805b092e 0x9bc11481db00aa)) (q (w 0x37c08e882c80ab 0x63c3be80210606 0x12fc260833d105e 0x37c416433d84de) (w 0xc2dc84978036 0xcf225bc26f0982 0x20b219ec4b70496 0x4740c5849700c2)))) (q (q (q (w 0xe340ef40618606 0x20bc030877d0316 0x135c02a826f0166 0xdb42324061867a) (w 0x18443d801b031e 0x127c2368426823b 0x63e1248101043a 0x63c0ed836d00b1)) (q (w 0x9bc42782490202 0xbea02cc33d09ae 0x63e19e826f0942 0x1a04233805f05b1) (w 0x127c18442d990f6 0xdb41b3801108d6 0xcf402a833b066e 0x17c0ba882c8023))) (q (q (w 0x63c16c80110042 0x18443d826f00b2 0xac18d4011823a 0x40400e82b3089a) (w 0x213c1248465000e 0x9bc0cc88370266 0x5d40a7842680b3 0x77c01c82490a02)) (q (w 0x89c10e849f00b2 0x21ec26b805504de 0xcf4008824b00c2 0x1274165842480b3) (w 0x9240ba8009096a 0x1640ec81db0072 0xcf402a826f0022 0xcf426b80b28023))))) (q (q (q (q (w 0x16610e81da80ab 0x7c00d83ef116d 0x44001826f105a 0x156008803b00aa) (w 0x152030c02b0565 0x4c2008c01106e2 0x134a02ac77d071a 0x10dc06140b391d6)) (q (w 0x13240d584cc823b 0xaa4215802c8263 0x1c0c410418f854e 0x1adc41341d987f2) (w 0x10cc0a742a79042 0x190436286468553 0x19c216cc5fd0c1e 0xcb422242fb85d2))) (q (q (w 0xeda181c4630916 0x109219bc38f06d6 0x217219dc333013e 0x664099433d8056) (w 0xd9e0ba82488333 0x1b2a1b8c6f91029 0x8841bd438d8882 0x20f409c8048876f)) (q (w 0x10ae14680498ab6 0xa3428e80490b19 0xf4430e83b70c4e 0xfb43d5838d0022) (w 0xfd426886610496 0x1a8426940498c92 0x1982232c6f30883 0xf441c6846509e2)))) (q (q (q (w 0x17fa024c6490092 0x196430e86510b32 0x17fa235c24b0cc2 0x11b630e86510d2a) (w 0x253c0af82db060d 0x236c268835906a6 0x134c15282a3005a 0x8ac02483b308d6)) (q (w 0xf4421b837b0946 0x192412583ed0022 0x1241db86268093 0x57e115837a8093) (w 0x14941df87b5014d 0x1bc2a885f105be 0x7dc215870500e2 0x189c3288661082e))) (q (q (w 0xaca16dc7ab0cb2 0xace12482450202 0x192411981b905b5 0x135c00883d10c3a) (w 0xb6e12583ed0092 0xc1e11583a91021 0x24417813f0269 0x884125837506ee)) (q (w 0xe142c6842b0c4e 0x12ec00882f50026 0xc1c2ff804d0cc2 0x12426e84d705b6) (w 0x19241e8824b07da 0x1243a986428093 0xfb4008861d05b6 0x1b1432440498496))))))) (q (q (q (q (q (q (w 0x1134199831a85b7 0xdd41b98333888e 0xa60148060876f 0x1a1a030c781095d) (w 0x107c02281d5019e 0x1154387804d041e 0x1c942e88553009a 0x2440178052808b)) (q (w 0x41c0164053811e 0x135c269408f86b2 0x15e02b80088123 0x76a0eac01907dd) (w 0x12fa02dc05b0436 0x12fa107c4bd0f92 0x17ba155c4c10556 0xcd424343ed87f2))) (q (q (w 0x24dc010433589ba 0x12f425f80e1066a 0x17fa19ac46109ba 0x1874308864305b6) (w 0xfbe1bc86a685b7 0x11ae269810909a1 0xcd216cc2d90c35 0xd643994335885e)) (q (w 0x4241bc80b30d46 0x1192059c4d309a2 0x12cc1c6448789ae 0xd0624e8340871b) (w 0xe8a1d5c3ab1209 0x1a8415282f10106 0x133c1bb865f0756 0xdcc1b584d707d2)))) (q (q (q (w 0x1cca041c8e50682 0x20c1a0c76f05e2 0x103c47c40838cde 0x13541bb8375073a) (w 0x1822041c083081a 0x18221cec2070422 0xeae30f88a31212 0xdc2206c6c50c21)) (q (w 0x196432f8721009a 0xfa430e85ff0c92 0x103e1b58373066a 0xdc62bb83710e41) (w 0x4fc09181350241 0x156431381d30442 0xe1c2c685970856 0x81c009866f0cf2))) (q (q (w 0x192433085ff009a 0x10341b5840f0106 0xdac2ff86490c86 0xe6440840838c3a) (w 0x179a090c66f0d52 0x81433e826107e6 0x1e9c0ba82b2826b 0x4744678637049a)) (q (w 0x197c26b8661051a 0x7143138129026a 0x129c32d807b073e 0x19bc2b6893900ca) (w 0x20c1d4836b06ee 0xeda032c61d040a 0x1e2c0ba811d8052 0x9341278637090e))))) (q (q (q (q (w 0xa3446742078cde 0xe6626b88e48567 0x4a410382b30cc2 0x196c0e28627040a) (w 0x194111861d066a 0x81e04180150c22 0x1bb426d80e90cc1 0xfa432f81350cb6)) (q (w 0x1941118627040e 0xdcc30e8611040a 0x5404183a906d6 0xddc111840a80cb) (w 0x192074c3a906d6 0x52032c083060e 0x19bc11180e90e22 0x138439a40838106))) (q (q (w 0x8ac40840e9886e 0x4244a34207875e 0xde41ab86aa8567 0x2cc23582a3117a) (w 0x16e21bbc4d309a2 0x12f21cfc4c107d6 0xe7c138868f0efa 0xede1d784a884e3)) (q (w 0x2221f5c05d11e1 0x1b5203cc01500f2 0x1c5a044c2950376 0x37c0494145828a) (w 0x21e01f80868127 0xe5206fc94b0cd5 0x232a038c3fb00e2 0x6ee015802706f2)))) (q (q (q (w 0x2e2042c0030109 0x1405c40038006 0xfe01f8008800b 0x2201dc03b0011) (w 0x2c400440418082 0x2605680088163 0x4f2056c2570221 0xa3c26540b98a7a)) (q (w 0xa4433f411188e6 0x1b2419484ae84af 0x12542e886cf07ba 0x115409387d88653) (w 0xd340d1850e872b 0xe7c1e7827687e7 0x2160828084873f 0x8740a581ed0d5e))) (q (q (w 0x1abc08288a4879f 0x452205c21d03da 0x25c04d875900ee 0x81c1d7805d002a) (w 0x2ca03bc21d0b42 0x1341b840b391ca 0x4561118584809b 0x32206c3ff10d5)) (q (w 0xcac19284eb0f96 0xf407f8004801b 0x1407f8002800b 0xebc04d87f6800b) (w 0x100c079403d80ba 0x3ce1ea84188137 0x49203ec21d00f9 0xf542c740ff8ef2)))))) (q (q (q (q (q (w 0x103e0f5842c864b 0x9a21d0c3a10ee1 0x86c3f8426987b6 0xb445482ae8833) (w 0x212c0ba88c111b2 0x8e2157c7fb039e 0xaec15f839d01ca 0xeac14381c508e2)) (q (w 0x159427e82951206 0x18242f085eb0d7a 0x200c31b87b90186 0x18dc26288df08a2) (w 0x1f5442640c38f72 0x3962d288390076 0x80a14ac0d10009 0x4763378175023a))) (q (q (w 0xe7623883fd0dc9 0x1c721d5c4390ded 0x8a401e44878872 0x184409a861c807b) (w 0x12860368826892f 0xe6a251c6e10e89 0x1db21cdc46b0de6 0x88c1db446b86b2)) (q (w 0x12ce1e781ce876f 0x1da432344b58c3a 0x24225bc6410caa 0x2352159c76d0566) (w 0xde445744bb831e 0x2502260c02b004e 0x2364122418f831e 0x5d43468366848b)))) (q (q (q (w 0x40400144dd839e 0x8741e780e48203 0x13c643c81ce81cb 0x20ea236c46d0c91) (w 0xc427544ff89c2 0xc7c18645118712 0x3bc33a85490a22 0x1324266813108e2)) (q (w 0x178435e85e70b22 0x3be1df8451095e 0x11bc085801b0231 0x1c5c18983cd0796) (w 0x47c0a488d3088e 0xab44238427010e 0x10d44aa87b709fe 0x223a043c4e10496))) (q (q (w 0x9b434640dd81ba 0x1040a7850102e6 0xdf4212842705ca 0xfa4330865f01ba) (w 0x21e21a80870f56 0x1edc043843509fd 0x1a9437f408789c2 0x24040f740dd8ebe)) (q (w 0x22ac25e41499216 0x124435d84828797 0x11be12a86d0879b 0x243225ec3db0da1) (w 0x113c28d82870b5a 0x17b227fc6cf0cf6 0x13fc330451187d2 0x144228cc01909ff))))) (q (q (q (q (w 0x144628c86cf0956 0x11241ab836b07dd 0x9fc084890d02d2 0x256426d86a709a6) (w 0x220428d8511089e 0x20fa1f7c4ff0d9e 0x19742a9825b0412 0x96e1f786cf1102)) (q (w 0x194a074c0ad01d1 0x159c19e44ff8f26 0x19bc16582f306aa 0x66c0d681c8867b) (w 0xf20d6c4470912 0x4bc0e74519802a 0x24010451d9106 0xf761ee87ae8013))) (q (q (w 0xaca00fc01f0fc1 0x792159c42508d6 0x4e41cb85a30ac6 0x17fc036842505ba) (w 0x109c0a0866f0ca2 0x189c2ff81fb086e 0x19e43a4446b8372 0xe0c4b4858c8a7b)) (q (w 0x90401d82250cf2 0xb43c6894f089a 0xfd426a827f054a 0x4e421282dd0a7a) (w 0x12dc32484270282 0xacc2c2801907d2 0x109c0a0866f040e 0x1f0432d89710372)))) (q (q (q (w 0xee23584370456 0x50421285850679 0x11ac1158437084e 0x8d42d8403b8076) (w 0x16c211ac4251256 0xc44010433d813e 0x5d40b880b10156 0xa943ce84d48157)) (q (w 0x123c0d784d28623 0x87c388446b8862 0x178428b80ee891f 0xf542288061095e) (w 0x8fc06080a880c3 0x10e40a240a9846e 0x11341ab83328183 0x7c404281ec81df))) (q (q (w 0x1b40ff81e6810b 0x79e1a881ce828b 0x1944313806d1269 0x2c25141ed8bfe) (w 0x190c4af85ff0c22 0x77a0ffc5cd0cb6 0x1540e742378332 0x6fc1a9819480ab)) (q (w 0xde20dfc4db0d4e 0x21a2013c02b004e 0x73c234814b02ea 0x19d21a9c011055e) (w 0x7140d3437988e2 0x11cc04441a788a2 0x1efc1d284b28113 0x11ac0ca43a58dd6)))))))) (q (q (q (q (q (q (q (w 0x6440b341958862 0x1a74210416582ca 0xd9418441678926 0x8341c04191887e) (w 0xc260fe8628841b 0x192408983df0ed1 0x189c29882bf074a 0x7e4108850f09fa)) (q (w 0x1b9c0d380890bd6 0x190c09281c508a2 0x10dc21a865b0c22 0xa1c2008403085e) (w 0x18dc12a87370cc2 0x13443d540898ca2 0x2241b2c3f50496 0xe0618988d28113))) (q (q (w 0x211c3eb814b0809 0x200c2f3855f046a 0x12ac04484270702 0x1eac4ac86510c6e) (w 0x198211ac365098a 0x8d61fa823509a2 0x2252000c0010171 0xa4c223855d089e)) (q (w 0x109c0cd81390fc2 0x2240fc80b98466 0xfd435386270cc2 0x7dc05c419b846a) (w 0x66c30887730c3a 0x1a9c33080890c4e 0x49205cc23507ea 0xfd4353883b10a2)))) (q (q (q (w 0xbf411a80890172 0xfd411a86a70f56 0x2e609584e08113 0x66e00c80890956) (w 0x13840cd807d1119 0x92c31b80890956 0x4920cdc0190cc2 0x12ac270823581e2)) (q (w 0x92c31b80190112 0x1574384887e8527 0x10f4078861d07de 0x18dc0cd86270526) (w 0x6427086610496 0x1a22078c0890956 0xec3d5419b8096 0xa54369429381e2))) (q (q (w 0x16431b82a10dea 0x17fa12ac24d04aa 0x4ec1448295828a 0x140c313850f0fe6) (w 0x1714126826304aa 0x196c09a861d038a 0x184404487ab09b6 0xf6c1ec85770526)) (q (w 0x196432883f707f6 0x6a414a428981e2 0x140c313850f0fe6 0x1eac126826304aa) (w 0xfdc1fd82930c22 0xe3a14ac0f10cb2 0x1dc2ff42fd860a 0x69c0fc82110c4e))))) (q (q (q (q (w 0xa2426a827f052a 0x15dc32883d907b6 0x4d430e855f07ea 0x2243d584db0cb6) (w 0xa4c30880f10cb2 0x5401e85fe80ef 0x5f40d382f50422 0x16d42af837f052a)) (q (w 0x7141a181350c3a 0x1cf426a827f0ed6 0x1dc25785e90b92 0x22426d865b08a2) (w 0x1eac1fa82930c22 0x49c0c341a781e2 0x143c28281a504c6 0x1da41b085870b12))) (q (q (w 0xd0c39e81a70c92 0x17a42e4876b038a 0xa4c3088077095e 0x1eac26d865b08a2) (w 0x3c432c83fb0112 0x190c19e886e824f 0x1dac255831d06be 0x1dc25785e90b92)) (q (w 0x1eac26d865b08a2 0xa4c308808901e2 0x207c11c8636830f 0xafc0fc80bd0c4e) (w 0x61c0938265018e 0x17ac27e85e10aca 0x12bc26a827f038a 0x136c32d845100ee)))) (q (q (q (w 0xfd414986110112 0x1de32880f10f56 0x196a05ec1570c85 0x2243d584db0dfa) (w 0x49e03b85e701e2 0x9fc0a286e10179 0x1354287813b0bfe 0x140c31380790b9a)) (q (w 0x12c417a826304aa 0x4d422880b50c3a 0xf641ed83fb07ee 0x179c09385770ca2) (w 0x196c0e280770b8e 0x196426d82930c22 0xfd404480f10f56 0x24ec1cd86a680ef))) (q (q (w 0x22626d842f0dda 0x9e3538027037d 0x27205ac2a10405 0xba417283330362) (w 0x27600c8427084a 0xcca05ec57f070d 0xfe43ad40f18052 0xb8c02380bc824f)) (q (w 0x19d4289857b09d6 0x11cc09d86b4808f 0x37420d85c2817b 0x17d206ec47106ba) (w 0x103408780690146 0x2f406e804707fe 0xdea023c1fb024e 0x1cea034c2210172)))))) (q (q (q (q (q (w 0x2472051c64d07d2 0x2fc1df40b9827e 0x17cc2c883d7070a 0x91a06ec5f10a4a) (w 0x21c061410f8162 0x1eda034c24b00d2 0x35c08c408789c2 0x35e23686268187)) (q (w 0x1842093c3d512a5 0x11fa09dc1350076 0x155409d84e102be 0x4d433e86110bce) (w 0x11e4255861d04c2 0x18dc03b88988277 0x114432c824b06e6 0x1984056865b024e))) (q (q (w 0x8a41d9414586fe 0x136c3e080890dda 0x6432c81270cb6 0x209a093c37f028a) (w 0xa3c2cd87eb00e6 0x1d5c0258291051a 0x15dc1b883e101e6 0x1ce130837f0cb2)) (q (w 0x18dc0a2c5110f65 0x194403b80730496 0x61e093861d06fe 0x19840c3812700c9) (w 0x10bc01340658116 0x22426d815f004f 0x49c09d865b00ca 0x64026865880cb)))) (q (q (q (w 0xdc432c408986fe 0x19e41c3413b86fe 0x92c2a38636830f 0x1a6404486610276) (w 0x49c30e80650bfe 0x18dc0a2861c80cb 0x641258661015a 0x1ca044c37f00ee)) (q (w 0x1314056861d009a 0x19641bf80770ca2 0x228406b404d8112 0x19c417f8195031e) (w 0x198426d86ed0fae 0x1dc032843b009a 0x1d4c1bf80890aee 0x25542ff404d80ca))) (q (q (w 0x1674367873f0c32 0x179431385f30be2 0x194328807700d2 0xdfc125865b08a2) (w 0x13425580190cc2 0x1942558019010e 0x1bc40324069809a 0x19401d809c80e7)) (q (w 0x1bec0c78496810f 0x13432d8065010e 0x21c0308660810f 0x13432d807300ee) (w 0x1cfa030c0690cb2 0x1ce2ff807709ea 0x10c2d2818f01d1 0x12bc2f3859112da))))) (q (q (q (q (w 0x189c255821d079e 0xe9c19c83b100e6 0x1a42bb806500c2 0x13432d845106fe) (w 0x1cc339861c80e7 0x15dc03083b10bfe 0x1144032837f00d2 0x19421a804d0cb6)) (q (w 0xc405f80a6809b 0x13541a0866e80c3 0x5d4080824880cb 0xe41b340698f16) (w 0x111c44e848c80e7 0xbe01781e2810f 0x140a044c28d0c49 0x123c337409d82f6))) (q (q (w 0x2fe10b8156815b 0x156c14580e70579 0x35e2ed84fd0b9e 0xd5c2248241097d) (w 0xa8c01684610d3e 0xca434540e7854a 0x3a624a85cf0dba 0x1fac42f877b0fd9)) (q (w 0x173c38085d70b92 0xc3c18a8008824f 0x5cc0b880ab005a 0xc9c16f85028013) (w 0x2ae1c280f7070e 0x912068c0d11031 0x19bc0a581750f46 0x1a6c033868481ef)))) (q (q (q (w 0x231209dc1f1117e 0x19ba0a2c6810972 0x39c269415790f2 0x17411240e789b2) (w 0x1bd400281ee82e3 0x1610d82a100b6 0x19ba02dc41d0e1d 0x1f742e0417b8296)) (q (w 0x65612f81d0831f 0xd4a0d2c2090ffd 0x13432441a78372 0x4404141b18cbe) (w 0xb9c07783a28107 0x24743c588d903d6 0x4dc337837502ea 0x92c0ab84690d1e))) (q (q (w 0x20c1d380110372 0x91c34784448107 0x6fe12e88a5020a 0x11140a4846711d9) (w 0xb340df842d03d6 0x38a0a4c03f0596 0xb341de804107a2 0x9cc1b4835b0616)) (q (w 0x1e5c010401d803a 0x17c4292801d0d02 0xb6403181171042 0xa7c37782750f86) (w 0x7c40f7842304fe 0x19843d584110292 0x196426b849f093a 0x92c1be8011066a))))))) (q (q (q (q (q (q (w 0x760dc8435002a 0x1eac41087670859 0x9fc15081e90cc2 0x1112020c24b0cb2) (w 0x18e461868f09da 0x38e031879f0555 0xecc16c84a70082 0x10d412580110372)) (q (w 0x106041801d0796 0x24a071c0e30795 0x52403182ab01b6 0x88c07182a10822) (w 0x5400e83cb0082 0xcd40dc843506fa 0x194200ec24b0106 0x198421282dd03b2))) (q (q (w 0x7432c827f0542 0x7ba020c24b0106 0x88c16d40638292 0x6e4262841100c6) (w 0x92c1be8011066a 0x42c139811880c7 0xb94058803f048e 0x45444d84250e2e)) (q (w 0xacc330841100c6 0x92c041837d0082 0x1a200ec1b1003a 0xabc49f81cf04fa) (w 0x12ca020c4ab003a 0x1f427087bf0d9a 0x104255801d043a 0x10421781e68083)))) (q (q (q (w 0x9ac0a94041803a 0x1040d3865e80c7 0x73c00e4041803a 0x741b68041016a) (w 0xd9c13684dc803b 0x135c1384041839e 0x1dc0c9866080d3 0x1a9c49f407d8cbe)) (q (w 0x9fc13e807d01de 0x5d4003804106da 0x1a3c227824d06d6 0x5d422381cf06ce) (w 0x1a449f4041839e 0xccc07780290d4e 0xdbc0808447003a 0x73c020824306da))) (q (q (w 0xa410181ce8053 0xf2c26b80f08053 0x1a043c5836701aa 0x1c0ba88790d1e) (w 0x1092003c24b003a 0xb3422640418536 0x762034c24b0666 0x10416e8651051a)) (q (w 0x10633086590c4e 0x135c125801d0cde 0x1a6003806902e6 0x74034802b0081) (w 0x1c33784d70496 0x92c00e80408057 0x354280866f06ee 0x1c3478681003a))))) (q (q (q (q (w 0xa401583cb0092 0xfd43b687aa8057 0x4430e40418496 0x1840ca80a68093) (w 0xcc07684ef0a56 0x17c42aa8525077e 0x7dc38284170be6 0x7431382330cc2)) (q (w 0x124020824b0cb2 0x1114276820e8067 0xa4125803309ae 0x10dc0b140338056) (w 0x8ac09c81230576 0x7b44a4888b03ee 0x157c2aa828d0c3a 0x1c142fa84fd0be6))) (q (q (w 0x1842024c6610c4e 0x12449e82bb038a 0x1c1432d85f509fa 0x93426b8661051a) (w 0xcc1e884c30796 0xcd400e86270082 0x1c337802b0022 0x1340148648800f)) (q (w 0x1132003c0070cbe 0x460b987fb0676 0x192200ec73f0ca1 0x1872014c04d06d6) (w 0x1b9c32d402b8aea 0x12a400a843b0067 0x96c30e8229007a 0xebc00386370d9e)))) (q (q (q (w 0x1062ff804d0c92 0x5402c88b305f9 0x1c01e805d07d6 0x192201ec3b7075e) (w 0x17fc32f804d040e 0x255401e80788093 0x196c21780fe807b 0xebc0038637110a)) (q (w 0x1a6308804d0c92 0x88c43685bd0cb5 0x187410280690c4e 0x1844020856f007a) (w 0x197c02686490092 0xf62ff80070c6e 0x18dc3df84d70249 0xfc431b4041800e))) (q (q (w 0x196c30e8205000e 0xa04308803d066a 0x1c2ff803d0082 0x1044aa85188083) (w 0x135c05940418bfe 0xf4034c0070093 0xe0c349882080f3 0x9dc1f183d10cb2)) (q (w 0x18dc14386490cf2 0x216203ec651000e 0x1ec41c385070f9e 0x16d42c8859d072a) (w 0x20841fc85f301ba 0x24e1af82588107 0x10c49184b903b5 0x19641c1838707a2)))))) (q (q (q (q (q (w 0x2a404980348163 0x19d42a5852d02d6 0x4441ca80250a12 0x15942db85c904ae) (w 0x16342c985970d7a 0x71433c80830162 0x1d7414381cd0c92 0x196c328807d0c86)) (q (w 0x255411480410c22 0x198401e83350bfe 0x96003863700f2 0xb04294840d0a69) (w 0xd62b885f3018e 0xccc3de851b12f5 0xb041ba83d30ade 0x264021810d0712))) (q (q (w 0x4e403387a3012e 0x157c1ca87f9016e 0x196401a85b50b22 0x19e40fc80bd06e6) (w 0x941d480fb0c4e 0x5403c8661050e 0x18dc11489550c86 0x18440e285ff000e)) (q (w 0x192401e83350cb6 0x1c47740158082 0x5601e8069002a 0x9600a83070bfd) (w 0x4e443f84e700a1 0x19c0c084290c4e 0x76415387cf05ba 0xa1c21b86590f56)))) (q (q (q (w 0xd633080070c6e 0xd2020c1391291 0xe0c1c380cd0ec2 0x8ac2c8855f0b3a) (w 0x57c26b8649086e 0x81c33c80250ca2 0xf42ff80151266 0x20843b08658806b)) (q (w 0xa1c01a80518be6 0x10dc0af84d70cc2 0xf400a80250ca2 0x5600386370bfe) (w 0x6e4202855f00a1 0xa1c21b80150116 0x194433080070c6e 0xa601480258076))) (q (q (w 0x884313842b0cc1 0xdac14e85510c3a 0x22c1138007004a 0xe340c34035802a) (w 0x155c27d8035098a 0xdac324829d0d32 0x1c11380290cbe 0x48401280150116)) (q (w 0x11c32c4025804a 0x1341cc865e8053 0x10d41d940358c92 0x135c25284a7006a) (w 0x22c324804d0cbe 0x7740154035802a 0x1bfc04681230086 0x168c2a984f90a2a))))) (q (q (q (q (w 0x18dc1cb859b0b3e 0x943088211000e 0x194400a85a10c86 0x1b40f886268077) (w 0xb74216403d80ce 0x54328803d0076 0xee01a87c10cb6 0x1c31b85750969)) (q (w 0x154c2ad84050c22 0x4e43a285410a7e 0x196c321800b0076 0x1c32887c10b42) (w 0x9430882110116 0xd41b58035002a 0x20dc3d18332806b 0x19bc1ba883910e2))) (q (q (w 0x22c012836b06e6 0xdcc014403b802a 0xa1c32186490cf2 0xa630880070c6e) (w 0x233c0e283910cb5 0xec30e824f0252 0x5401286110422 0x18dc01a8661050e)) (q (w 0x21401b403b800e 0x55409c86af0816 0x93402c872d0246 0x15d420282bb0c3a) (w 0x150c2aa855f09fa 0x84404585f30bea 0xec3288287002a 0x18dc01a8661038a)))) (w 0xf60128611000e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,25291452112914),(1,981874339568910491),(2,77077064627628293817278617),(3,2039995),(4,914333540170350747),(6,7221349935676132313813194616537106),(8,127557980086447),(10,2039832),(12,2089179),(14,1540348726613565465),(15,112712425496743),(18,2039977),(19,9408961006404600660136),(20,5050852369606606542960466244067353),(21,169336870756393),(23,11437260579666835709971),(25,208923316428859),(26,17114800312),(27,106663500767381),(28,116558635663509),(29,16711868600),(30,210573188333681),(31,13020446871),(32,1396215952123945022),(34,36574175498446683272290329),(36,140204713124026),(38,16711131221),(39,1531274456545533981),(41,5679758057313661730065217503830024),(42,139103053717685),(43,873797844385112213),(45,66526158037012),(48,1270046982769172501),(49,8744716069821694279861),(50,140202632470711),(53,1540281106178498585),(56,1540281106178695199),(57,7822266266798072725653),(58,873798943896707223),(59,136903559979103),(63,968380584794800279),(66,7896035226495579611288),(67,9445818463005818863784),(68,954863185084186687),(71,122608902586519),(72,140204713124030),(74,1396243431994884151),(77,1720563082667417631),(78,1747438440150294556),(79,119860459299015),(81,12544920997089587986505),(85,117278349675744570674421780),(86,118209782292633),(89,17181958330),(90,140200283398307),(91,1396218151280508950),(92,842273746974965923),(95,89464975092337560468635673),(96,13490266270),(97,10805772437),(98,12545227168736659046429),(99,1441185969377509405),(100,15495837047792337354805),(104,9334894773944160854171),(105,139650460467263),(107,1697890048626057247),(111,1144052856032034879),(114,75263528432337952278118552),(115,140204713058491),(116,21104030033893782720988294599976140828),(117,14463967798669093511201),(121,229256563744853),(122,14094708658021329199135),(123,118210117984439),(124,1540300897388191817),(135,7158192487895150117023),(136,210015244656687),(142,139652406665398),(146,139650057699387),(147,113945723119710774787432504),(149,16174735529),(152,210015244501039),(154,68727060471849),(157,9371905357332434174073),(161,842274297670394025),(162,9482765994898857828516),(166,12545299226331972223048),(171,15839453371),(178,8560118007651766681736),(179,544994933103591460),(184,959370086871015577),(189,14429905063),(190,7220805239338911248834310493773852),(194,1441211808303480877),(196,855786745417285800),(199,732898588515791479482817478686),(200,72845750548569687986610312),(204,130303403532450),(205,382847753325477909),(206,65304815943805186527097967172892475420),(207,1441184869865873447),(208,792373507637275007030577659936),(210,169332911284269),(214,1153054011597586600),(217,1116976278525124663),(218,66526158331924),(221,140202095337647),(222,4169315483214023999516),(227,1878034033720860708),(229,131954214576300),(231,1745058),(234,1148539415243096220),(243,15571001527),(255,72542928694254735662211110),(256,819747501359702073),(257,12752216227),(261,1769983380348567580),(262,66524010586132),(280,614076899398386931573699428514),(282,9372067518254093934651),(283,8744603467185351049364),(286,1414224295265525786),(290,927844889882189994),(299,210015244443679),(301,229256563482677),(307,208915598319661),(308,1711436583984865309),(309,112162871140533),(314,16980074669),(315,140754468700341),(320,12483739711),(322,25502392365),(332,1720444884227645487),(340,8892380082308417642658),(342,139650796044470),(353,855785096552456355),(354,119860593516741),(363,107606351922296704683540516),(375,14430003366),(380,1477242805352472646),(381,16174932169),(384,4077244706686494667585091468992662),(385,132506722082992),(388,1080963974248136761),(392,140200350539935),(401,186922681638989),(402,563016479982395465),(407,1761493),(410,16980582641),(411,74961518342876125981769876),(413,130307698933963),(418,1477241706377764937),(420,6937351633570168954709604454088732),(423,14027415752),(424,15570755747),(433,831994842449396930543895257113),(435,103366643703962),(444,14462819373070820950046),(446,119861130461347),(453,127557711782088),(462,4686017992405652463672),(463,140754468642997),(464,140202699579575),(469,13490380969),(486,544997684567212080),(494,186925366026317),(497,140754468692149),(498,138552223965364),(500,138553096568925),(501,959367338091905177),(502,1720444882751512635),(505,1751961284318208030),(514,1396218151281295447),(515,118210990366889),(516,855784546662342809),(518,210015244476447),(519,108864470442135),(521,213312839983132),(522,1720444882952609847),(524,959370087005331609),(544,140754602803387),(556,14021182889409192509485),(559,4575296993366718644252),(562,140754602877115),(567,563016480049291320),(570,504464186395705374),(573,7464768567526741948844504399462428),(579,7416419880579802407048),(588,25233924151),(592,12618144953603627343897),(605,9408884423218622275753),(606,4612231004014105788445),(608,140202095370415),(622,117110538993818),(627,3186706),(628,563016481123008565),(629,3219474),(631,3252242),(632,15839436987),(633,224855362748446),(635,3449209),(636,3481897),(638,3547457),(639,103372012978046321784741958),(641,213310356422684),(642,216059135492124),(643,217708402933788),(645,222656205258780),(646,3514711),(647,213860246470686),(649,217708537167902),(653,3416379),(654,117110136447129),(655,3252501),(656,1135009372893061174),(657,3514649),(658,3416411),(659,3186971),(660,210015244378174),(663,3186987),(667,3219749),(669,3252519),(674,208915598639163),(676,3219787),(681,3416373),(682,3449141),(685,3383607),(687,3449143),(693,11806425146921314607145),(697,1720477872932511838),(698,169328750534697),(700,3252549),(705,3481929),(711,66526628192329),(714,100617462030486),(720,136903493492920),(722,828761848514101396),(725,139102986403996),(727,210015244394575),(729,3416421),(735,3121273),(736,567514581178892318),(740,3481969),(741,15839142061),(745,563016481458847800),(746,563016481123041336),(750,8228211731660604350630),(759,210015244501051),(763,92369178271801),(764,100065759666233),(822,100066833408057),(823,1761442),(824,16174883014),(826,215509513912350),(827,2988723862498156314652),(828,14228717637),(829,208915598770229),(832,16980484252),(835,382843904430669842),(837,2878034374362090684444),(843,140202162479263),(845,17047396447),(848,140201558532283),(853,13557522595),(854,136903627710630),(860,11806488226453155913769),(862,3383679),(863,25703686200),(865,3416405),(867,1414164371814653994),(871,3416445),(875,1139515171880214682),(876,117661368910023),(877,1860056472676393039),(878,227057674674255),(879,68727597834293),(882,572023680512278584),(884,176475576115241),(890,1148521271623344282),(891,15570755753),(896,3383639),(901,66526628192324),(902,11806425148020893351983),(905,66524413337641),(906,16174882982),(907,127556839129246),(909,15571017935),(911,1148557009375371445),(915,188029843726358),(919,1148557009375559868),(921,13289054371),(924,9445818463005818871979),(926,1657386792662171689),(928,544986138151419924),(931,11363464596172608708628),(934,1414164371814653978),(935,544986138151395353),(936,132503701840028),(937,16711868617),(938,563016481123303480),(940,65289853400927223680278664),(943,210015244632123),(946,1657393389933281360),(949,1657386792527724585),(951,140201558532279),(952,140202699579566),(954,1396148323836420134),(961,1720444882482815007),(962,104465954169001),(963,11806479191216354689072),(964,1080980467190964308),(965,104466222637219),(968,104466222637231),(970,1396176911138742319),(972,139100973129901),(973,16175177884),(977,14430101670),(978,16174768301),(981,139652608213087),(982,206720266993785),(984,186923084324941),(989,12765570287404727853075),(990,409869351492354075),(998,11363464596172608577555),(1000,66524480446505),(1001,968378385838825631),(1005,4464526443736432287763),(1006,10920972421984172711972),(1007,118210856075422),(1010,16174997705),(1015,139101912670389),(1018,16980517066),(1021,15839223983),(1022,14094708658021329199151),(1024,68727597793340),(1025,208915598770235),(1026,111232612894837719274283055),(1027,1711554783766814749),(1028,68727597662268),(1031,856739739850376759401481732117),(1036,1139513522209980564),(1037,186922681573396),(1039,140202632241335),(1040,1720444882751512638),(1042,140754602647735),(1044,1720444882751307807),(1045,1333096279047479334),(1049,1720444884026613847),(1050,130305551278274),(1051,11476992165),(1055,1387168612640817205),(1059,1794210),(1063,1139515171880214698),(1066,15839322307),(1069,14093884491043585769502),(1073,140754468872412),(1080,7822248249101296885912),(1081,229254349103172),(1082,959370086870974617),(1083,103912238424172),(1084,15839223971),(1085,1139540462862295221),(1086,1139540462862434485),(1090,11806479219253901189161),(1091,968374537346662553),(1092,10920801280799883427865),(1095,1711499812279394396),(1101,15570755759),(1103,500947153984637787546144484524857690931228),(1106,963877533245440151),(1107,7896107292886314451095),(1110,860289794953273506),(1111,140202632241327),(1112,16979935388),(1113,1135028614817333413),(1114,1144046258962169919),(1117,963862687354896441),(1118,8228067607675428683934),(1119,1744982),(1120,113813078073507),(1126,1148554810352115913),(1127,2287666511907509370916),(1130,104465887043753),(1131,118210252169366),(1132,113262516986039),(1136,139651869827258),(1139,206720401080441),(1140,986394983572717723),(1146,1135006073419169829),(1147,12483289151),(1149,66526158290973),(1150,544982288719847449),(1159,14094267337698205089876),(1161,208919692550252),(1163,11806461176817845182512),(1164,210018935758942),(1166,102815478612131),(1167,873797844385079445),(1168,140202632396983),(1170,210023767326779),(1183,138554573168797),(1186,129756198035614),(1188,1396215952123084838),(1196,16107151469),(1202,208924122234972),(1207,1396218151280508966),(1209,1693492010571235449),(1210,188030850416710)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2441063,get4 s2441063 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2441063 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x101430e836d01c9 0x22c2aa855f0aea 0x1eac0128611002a 0xa1c328803d099a) (w 0xd433080070c6e 0x21c442340478076 0x190c21a85a1084e 0x1874209876b06be)) (q (w 0x171c35c80c7033a 0x143c3d580470ae2 0x14a426682570cea 0x22c0e2803d0222) (w 0x5401286110422 0x19440038637050e 0xee01a86610076 0x196c19a82350cbd))) (q (q (w 0x1c31b80350076 0x8740154035804a 0x22c2aa855f080a 0xd400a80250c22) (w 0xae32880070c6e 0xee00389250c6d 0xec4668025004d 0x192403b802b0be6)) (q (w 0xdac19a865f009a 0xcd432f804d0c92 0x22c3a981fe804f 0x5401380070c6e) (w 0x1ab4014402b804a 0x541b5802b0272 0x189c01280270cb6 0x197a014c035043a)))) (q (q (q (w 0x1924026802b8092 0xdac0148661000e 0xee1d080648053 0x540458029045a) (w 0x1ae201ec035004a 0x18dc01e86610dd2 0x1844013865b000e 0xa601280290c3a)) (q (w 0x233c32f827f0121 0x93c0e28129026a 0x84400386370c3a 0x54013865b0c22) (w 0x1c31b8125004a 0x1c9c212403d804a 0x10543d583e3093e 0x1584286806d0cc2))) (q (q (w 0x15c4442865f0be6 0xa432884050abe 0x9430880150116 0x9c32d80070c6e) (w 0xd401e821d0c4e 0x15c4442802a808f 0x22c32884050abe 0x18dc0128611002a)) (q (w 0x189c013865b000e 0xd401e821d0052 0x6432c4007808e 0x96003865c802b) (w 0x2622380090889 0x1392013c1890915 0x6cc3154029800e 0x1112015c0070bf2))))) (q (q (q (q (w 0x12fc13b87ef0662 0x22c201ac46109b2 0x39c0708279031a 0x1cbc26c8863006a) (w 0x133c3c8403588c2 0x1c6c016403d8ee2 0x1aac45e40118022 0x1104269810906ae)) (q (w 0x10cc242882509a2 0x13dc24c8626808f 0xfa2024c4af0bce 0x197c024804d839e) (w 0x113c01a8359103e 0xcec3558425004a 0x12600c84c1008e 0x1b3c2ec84af12e5))) (q (q (w 0x1344ba859b0a1a 0x188447a81c680a3 0x7d43d685d50ba2 0x4ac0f7824d04d6) (w 0x41c1fa80510dea 0x1a8401684d50206 0xcec16e86ab0092 0x642608047084a)) (q (w 0x94231844f006a 0x11942428010808f 0x11e00c80470d2e 0x197432f85bf1225) (w 0x1c01a844f008e 0x1b0c1b580a2808f 0x6432284910ba2 0x18cc2c786308093)))) (q (q (q (w 0x641b583e90a8a 0x12424885d10d9e 0xb241aa82f30cba 0x111401a8715085a) (w 0x2592024c007008e 0x174436781cf07d2 0x12408f80250922 0x11c22380350032)) (q (w 0x93402688088093 0x1b64216814f0dea 0xd400c838b0866 0x21e400487fb088a) (w 0xed2004c0470092 0x56c0e781910602 0x9c04780fd02ba 0x135418183e5065a))) (q (q (w 0x1a84162809f021e 0x10c4338871705ca 0xd400c82fb0e2a 0x1243fd8879088a) (w 0x197a013c007008e 0x9401380350012 0x207c154842c8013 0x1a5c3b887df0022)) (q (w 0x12443c87fb0012 0x184a004c0470032 0x1c334863b0e26 0x9e41b84468023) (w 0x137a01ac0070885 0x1c3314047800e 0x13600384e28093 0x8c2028c007045d)))))) (q (q (q (q (q (w 0x1c19b4059800e 0x5940e58784800f 0x1872032c147090e 0x10e403240698412) (w 0x24330400f801e 0x126184804880cb 0x12036c4390975 0xee405140058032)) (q (w 0x36193800c8033 0x196203bc36d0cb1 0x211c32c407986e6 0x20e189865880fb) (w 0x1962045c3190cb1 0xf1c32c408d862e 0x2460578658811f 0x1962049c3c90cb1))) (q (q (w 0xf1432c409787ce 0x27e47486588133 0xdf2051c3b90635 0xee400140a98772) (w 0x174436183228007 0x6c0ea40af8922 0x2304456887d039e 0x11141ab84d5061e)) (q (w 0x7c2ee401b888e 0x6c3b789210146 0x2cc014803b059a 0x111c2228009002a) (w 0x21401f81f08037 0x2c61ea846e803f 0x20da05ec17b110d 0xe40ed81df0432)))) (q (q (q (w 0xe6137884f0dae 0x19d2046c08d0889 0x31e35e86dd0f06 0x1e94010c0830041) (w 0x8422240cd888a 0x35623983788043 0x27a045c08b0889 0x27e048808b0ea2)) (q (w 0x21206dc0830895 0x7f431340dd8296 0xac2071c02501c3 0x7c40b08105035e) (w 0x212072c13f0586 0xdac0e7851d027e 0x39e1098610810b 0x38c0fa8085004a))) (q (q (w 0x39609780e481db 0x77c0ed812f00a1 0x1c163883481df 0x113446080a2800f) (w 0x3c641086508147 0x130c230804d073d 0x46c01a842681f7 0xe7c0e781450a3a)) (q (w 0x17c00384c308c2 0x1e02a85ab0986 0x194207ec8f701e1 0x1afc07840ff9066) (w 0x21610c80848203 0x1132077c0ef039d 0x17c07741039182 0x28c00a40ef8b56))))) (q (q (q (q (w 0xdbc10c88370332 0x3ec07781df03b6 0x130c2d5846700be 0xb3c0b3405f80aa) (w 0x3b4261838f089e 0x77c09183ad004a 0x154003805f00ba 0x1af407e8660800f)) (q (w 0x3b403b84950b9e 0x156003826f004a 0x15202fc8f70cc1 0x119c00d405586d6) (w 0x8e405083488147 0x196c31381c301ae 0x156c2e8851b0c6e 0x13f415d85cf0e02))) (q (q (w 0x5418e849b0bb6 0x1fbc02a871f04de 0x3b4003824d004a 0x9bc140832f0ca2) (w 0x1fbc02a80a3000e 0x3a003c00704de 0x131c48c400f843e 0x286078805581fe)) (q (w 0xaf405284eb01d5 0x1af427e8239122e 0x17442e785db0a36 0x187402f824f0926) (w 0x15ca051c0690c6e 0x1a424a85cf0d7a 0x940e7869b000e 0x28c03b40d78cc2)))) (q (q (q (w 0x1c06b8661004a 0xd54020842c8147 0x80c355827f0d42 0x173c2ad8007016a) (w 0x73c0038069092a 0x2020c0250146 0x93c3e8806f033e 0x194431380b712de)) (q (w 0x13f42e7855b0c6e 0x1a430e84950bb6 0x1be1b580070082 0xbe422687bd0479) (w 0x190c1b582dd0db2 0x1bdc0d2842d0872 0x154c28d8583028e 0x1f442e885d70c22))) (q (q (w 0x18dc32d824f0926 0x1bc004861d002a 0x28c00380690082 0x106141870c800f) (w 0xd2003c0070049 0x78404a813d02a2 0x86340802080df 0x2560da802f09d5)) (q (w 0x28e1b081bd0905 0x6f422a86770901 0x104c23d40b588f6 0xb4c36d88fb0a1e) (w 0x35e13780f6816f 0x472076c1fd0ee9 0x12c27540d781ae 0x95c06a850f0156))))))) (q (q (q (q (q (q (w 0x1af4361847308e2 0x12442e885530b9e 0x116022874e8157 0xf343b581c30259) (w 0x28c16a80af0842 0x2ac28785870826 0x174436185b3018a 0x176c27e85d70b92)) (q (w 0x100423984c70922 0x11ea051c0d50a6e 0x10b2055c0b508a6 0x1ff442d40af85d6) (w 0x2d635e855b081a 0x1922027c3d7009d 0x25406340c5800e 0x1924328809b0146))) (q (q (w 0x156c0fe828d08e6 0x25624c85cf0e02 0xbc275853900dd 0x1be36182f51036) (w 0x31e4b780d71291 0x4e4057806f0c85 0x173c2ad8095018e 0xa3424c81fd0ba2)) (q (w 0x1c32486271232 0x1be32d866108e6 0xf4402582770c39 0x2562c781b509d6) (w 0xeac308814d0ed5 0x174436180950c86 0x25624885d70b92 0xe4c30882130145)))) (q (q (q (w 0xb4c33c82e10756 0x162c04a841311f6 0x19d428787010afa 0x124412b85cf09e6) (w 0x11cc23886490ca2 0x66c025800c812b 0x9dc30e81a511fa 0x154c2c183d11036)) (q (w 0x175c43985b30d86 0x3624882d30ba2 0x190a025c17b015d 0x1bc04a804b001a) (w 0x1c324804d0cc2 0x2ec010404b8cb6 0x3fc05b86dd0156 0x1e6414881110ca2))) (q (q (w 0x1be35e84cb04fe 0x3430884070c85 0x1ec46b400d8e7a 0x187400680450bfe) (w 0xa34313806f01ae 0x12c265827f00be 0x173c36185c90d7a 0x13424885d10bae)) (q (w 0x198432d80070c92 0x30c085400d804a 0x77c016891f006e 0x5bc0c5816d055a) (w 0x2640498021019a 0x20c3f7887d012e 0x2343fa808b088e 0x1f2010c00d08c2))))) (q (q (q (q (w 0x3401bc46110f2 0x18dc363861c808b 0x111c0b4804501a6 0x174428d800d08c2) (w 0x860108069092a 0x494041808f10f9 0x18dc230812b088a 0x94010800d006e)) (q (w 0xa3405a85ce8043 0x38423c86270932 0x8400680250cc2 0x206410c8026806f) (w 0xf443a0804303b6 0x34230826f10f6 0xfcc04e4027806e 0x130c12682bb0476))) (q (q (w 0x1161e883d70776 0x1141c187e50cf1 0x17c266875f01e2 0x146c3d880270c6e) (w 0x1af420685db09fa 0x3423086490b9e 0x8424a85d10d86 0x4ac3084027800e)) (q (w 0xdc01380458426 0x9e0128661001a 0xde1fc81570ca1 0xd1432887e50c85) (w 0x160c23c84750dba 0x1af426481310bae 0x103431b80370b9e 0x1a424a85cf0d7a)))) (q (q (q (w 0xeec2f740378c92 0x146c01b82870e9a 0x12542e786bd0ba2 0x1a1a01bc61d00d2) (w 0xdc3ed8383034a 0x1b0c324861d009e 0x1a424a85d10aa6 0x9c010800d08c2)) (q (w 0x360128661000e 0x15ac11c80a50001 0x1401c40018082 0x34003826f0542) (w 0x46c0688366800b 0x8613787a30cde 0xb4010868102ad 0xc44232803d115e))) (q (q (w 0x7f43ca402184de 0x1c4093847b0b82 0x17242e886c303fa 0x173c380855b0bae) (w 0x9c0108650804f 0x196c313844f0922 0x13141e883d710f6 0x3140068009002a)) (q (w 0x9d40548132804f 0xc4400a80070182 0x10c40c826f001a 0x189c32181fd0e82) (w 0x8406280270b1e 0x20140b54021801a 0x140c227823f0a5e 0x93412884c30f7a)))))) (q (q (q (q (q (w 0x156c27e80ed0002 0x173c2ed851b0b92 0x7f424885d10bae 0x196c31386370502) (w 0xf4432483d707a6 0x340048015000e 0x94428140278042 0xbc00084e704a6)) (q (w 0x146c2ad84fd01da 0x17442e785db05aa 0x7f4248870b0e82 0x196c31386370502) (w 0x19240068009002a 0x60108007004e 0xfc02b8595046d 0x1a040bb844d059a))) (q (q (w 0x6c05484b908d2 0x6ec0028015000e 0x1400680b3001a 0x9400680010076) (w 0x66c02d81d28003 0x1b0c3d881a5000b 0x1a424a85d10aa6 0x1c30e80150c92)) (q (w 0x60128001001a 0x1e313801d0bfd 0x3a2006c0f30ba1 0x173c38086bd0136) (w 0x34248401b892a 0x2443cd809e801b 0x99c1ee8004803b 0x86000865e800b)))) (q (q (q (w 0x1b3c361861d000a 0x192424a85d10aa6 0x2362002c02500d2 0x1f43c581750206) (w 0x3542d78764804f 0x6ac23a402f8cea 0x2084419809b01f2 0x5f201bc7010d7a)) (q (w 0x1084241815905ee 0x17442d981830382 0x124c2eb84f90b92 0x444206850e8073) (w 0xe741ec80390a06 0x12c406785cf0d7a 0x114424985d10d9e 0x141401740398ba6))) (q (q (w 0x131c3dd403b881a 0xc3409e81e103ca 0x144c2a484eb0a76 0x5fc23e80f5005e) (w 0x17242e8852508a2 0x1af414c855b0bae 0x174c1ec84930b9e 0x17241ce83d90076)) (q (w 0x173c35e82990bae 0x174436784b1019e 0xbe2e984510926 0x154c22f825f107d) (w 0x16201dc4930ba2 0x4e448e842d10aa 0x614415813704fe 0x4309844f02f2))))) (q (q (q (q (w 0x14ac01884ee807b 0xc840e9880f0782 0x37a00bc0170656 0xec0008185007a) (w 0x149427c84fd002e 0x175c2ed82330aa6 0x23d424980110ba2 0xf0a008c0010c3a)) (q (w 0xf0a00bc74700c2 0x68408987cd014e 0xff43728347002e 0x324206828f0cea) (w 0x153c299852704c2 0x9a428585050a06 0x149412d86bd09fa 0x176c27b86cf0aa6))) (q (q (w 0x117424985d10b9e 0x4630e801108b6 0x19141fc87e50ca9 0xc9c18f82d1077a) (w 0xdc45f40178002 0x694283857905ae 0x14940e380cb002e 0x173c10685b30aa6)) (q (w 0x23d424981670ba2 0x141bf86650c26 0x13a400080110c3a 0x46330861d0022) (w 0x1b7404d813108e9 0x1c0435e83f91066 0x13fa018c653002f 0xb426480810696)))) (q (q (q (w 0x51c19f83fd03e6 0x22d43fd85050cea 0x113c22d827f051e 0x18e433d80c9081a) (w 0x28201dc26704d2 0x1c0401d812b06d6 0x13dc367825b0d7a 0x187400285d10b9e)) (q (w 0x4624980210022 0x4600880650ccd 0x10c41a78739010d 0x113c2238445035a) (w 0x4403b80048077 0x460468944800b 0xf622b83d90ea9 0x8400286df0c39))) (q (q (w 0x14004865a800b 0x1436f8020800b 0x99425e40058c3a 0x10622e820a807f) (w 0x9ea021c0010c25 0x4322404b8002 0x13e0008604809b 0x18b2014c0010051)) (q (w 0x402340578002 0x1660008520808f 0x24fa02dc0011165 0x400c405f8002) (w 0x1600280248003 0x1200cc29f0fa5 0x1a2a002c02500d2 0x192201ec39d007a)))))))) (q (q (q (q (q (q (w 0x6a030c4af07aa 0x12843144069900e 0x20a2037c6530c02 0x7340024071852e) (w 0x1944034864880f7 0x20600685fa80d3 0x18da000c0010099 0x174436780338066)) (q (w 0x10c40f3404d8926 0x12242e581c88107 0x113c218812b1136 0x12542e886cf1226) (w 0xec4014087808e 0x18dc2e886cf008e 0x6dc3c3403b892a 0x13f406980470912))) (q (q (w 0x244c22786370bb6 0x22e24a85d10d9e 0x21e0048431010e 0x193c31983ed0c8d) (w 0xc4333408d87aa 0x21c026403188a2 0x4ac219808a810f 0x5401d408b802a)) (q (w 0x198201dc04d0116 0xde3288643006e 0x22e31883250c65 0xaec1a681a308e9) (w 0x12b448782870bde 0x11e42a2807107aa 0x176c27e85cf0d7a 0x1b3c1b5808b1006)))) (q (q (q (w 0xec04384930ba2 0x1c4058864e80e3 0xec043836b0116 0xdc2e740718012) (w 0xec038849308f2 0xee0268009010e 0x199a026c0850009 0x103401e406f80de)) (q (w 0xee01d8020807b 0xbbc00980e500fd 0x8640a38595015a 0x2fc0894013800a) (w 0x10a011c0230352 0x7f402b40438426 0x116022803a80af 0x38a030c5bf00c1))) (q (q (w 0x17ea022c03b008a 0xbca038c60d042e 0x2354470842d0596 0x114056800f028e) (w 0x7f402c400f800a 0x11402484511002 0xec007804980ae 0x3c1d5802a801f)) (q (w 0x229c21640578076 0x41415880570026 0xac0a388d50b2a 0x3e002803b001e) (w 0x1d641c7830506a1 0x16c02e81f5075a 0xfac0cb804b01b2 0x3c33685f70832))))) (q (q (q (q (w 0xd42009c0050076 0x7d42d28013006a 0x17dc336805d008a 0x4e002803b001e) (w 0x7c403387270e65 0x223c046807d0296 0x173c36786bd0e02 0x7d445d84910ba2)) (q (w 0x3c00980430cda 0x17dc05e803b008a 0x1401d800f0cda 0x4e0308014801f) (w 0xd6002806d001d 0x2025c51d0009 0x174436186cf0066 0xd4022804b0922))) (q (q (w 0xea000c00f002a 0xca000c0010092 0xec021800f8b7e 0x13a000c001008a) (w 0x6000803b042a 0x60008045001d 0x3e002851d0c91 0xd9c135846301b5)) (q (w 0x400e807d02ea 0x4bc05c401d800a 0x340074033800a 0x34324400f803a) (w 0x3e0078020806b 0x1af41b580550201 0x4ea01dc4930b9e 0x86c1f585a50236)))) (q (q (q (w 0x1982021c00500ba 0x3c021866d0076 0x8400e8035003a 0x1443b8170801f) (w 0x3e004800e808b 0x12024c21b0009 0x4bc002404f8432 0x15e0eb800480ab)) (q (w 0x1202cc1db0009 0x2354002405b910e 0x1862ca800480bb 0x12033c4090009) (w 0x1ec029406380c6 0x1643a800480a7 0x11600789590089 0x3c01488250085))) (q (q (w 0x1d2021c0010096 0xb421682ed0066 0x1840a18147053e 0xce024800100ba) (w 0x19a024c17b00b5 0x113c008404b853e 0x444131801a8023 0x194406780e70c92)) (q (w 0x4440084af0cb6 0x17442e786cf0d7a 0xa441286610922 0xcc0218049001e) (w 0x10c01a80010096 0x6e00789588023 0x48c2dd87dd08ed 0x98c09380050a0a)))))) (q (q (q (q (q (w 0xf64067803b0e7a 0x184432d8651049a 0xdac00d8801095e 0x175c36785c909f2) (w 0x19b400784930ba2 0x1603b8011008a 0xa64071826300d1 0x173c36186cf0d7a)) (q (w 0x1e424888010ba2 0x14008865b0c4e 0x6c00780150cc2 0x3c0028034801f) (w 0x173c35e803c800b 0xe4306400f8926 0x1600280208023 0x1c32883f90cc1))) (q (q (w 0x118c0314007800a 0xa600687888037 0x239c2e78701000d 0x1dc1b580050256) (w 0x6b4028801a800f 0x400284310106 0xdac23c8047006e 0x17dc24985cf00ee)) (q (w 0x2d2003c005000e 0x7400686250112 0x11e409580650056 0x1400384910b9e) (w 0x222415b80ea8037 0x147c1b18053083e 0x2c02085070b12 0x8c42d403388b6)))) (q (q (q (w 0x14c15a82b90996 0x141428385330a3e 0xcc25784b107b2 0x1f9431f800b007e) (w 0x5c142840d0c8e 0x34040864f0c1a 0x148c00d85f7003a 0x1b3c27c85830d7a)) (q (w 0x17442eb85cf0bb2 0x11e400280070922 0x124401885ce800f 0x444007400b800e) (w 0x49c035889e801f 0x3c30386570c5e 0xf64258806f04c6 0x1af42ad870107b6))) (q (q (w 0x173c3aa86cf0b92 0x239c01585d10bae 0x1c002800b009a 0x182a00bc07706d6) (w 0x141008039005e 0x124c2e7870100de 0x6e00380050402 0x40c48e80570489)) (q (w 0x73c0ba814b01ba 0x76000836b000a 0xd240c1818f08b1 0x1c04400812700d6) (w 0x1b3c2e484f90ab6 0x175c2e783db07b2 0x195c333862f0ba2 0x124c3aa86150c0e))))) (q (q (q (q (w 0x2c00e82010036 0x141b58077002e 0x103a005c37f000e 0x50c00c802d05e2) (w 0x4027806100ba 0x192c0178624802f 0x2c03c800d0c9e 0x140158151000e)) (q (w 0x229400f4017802e 0x13c030805d053e 0x660a38001000a 0x6e02a81411239) (w 0x1f200ec00712b1 0x193a00dc0010036 0x200401f8263001e 0x6c014806f001a))) (q (q (w 0xac2e787010d7a 0x2c24880170032 0x9a007c005000e 0x44ac8801049a) (w 0x1f40398058802f 0x14400e8801049a 0x2c0038001002e 0x192a00bc00f000a)) (q (w 0x34038864f0022 0x1c002800b002e 0x1e0048005801e 0x80c26e82a50005) (w 0x5427881cf00be 0x60008005000e 0x1400a80290025 0x9401080070002)))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h48 h49 h50 h52 h58 h59 h61 h64 h105 h112 h114 h119 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u49 := posOk (f:=f) (i:=49) ((cell (p:=z) (x:=48) (s:=0) (by decide) (by decide)).mpr h49)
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
  have u113 := (R u49 Z2488 49)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R u57 (R u49 Z2927 49) 57)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u51 := (R u57 (R u50 (R u49 Z2490 49) 50) 57)
  have u53 := (R u57 (R u50 (R u49 Z2493 49) 50) 57)
  have u33 := (R u57 (R u50 (R u49 Z2496 49) 50) 57)
  have u17 := (R u57 (R u50 (R u49 Z2497 49) 50) 57)
  have u115 := (R (R (R Z4141 u48 48) u51 51) u112 112)
  have u117 := (R (R (R Z4142 u48 48) u53 53) u112 112)
  have good : Claims4 f s2441063 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17) u33 33),Z1384,Z2399,Z4028⟩,⟨Z519,(R u32 Z1535 32),(R (R Z2884 u52 52) u64 64),Z519⟩,⟨(R u71 Z726 71),Z1833,Z3352,(R u71 Z726 71)⟩,⟨(R u6 Z1073 6),Z2135,Z3654,(R u6 Z1073 6)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1410,(R (R (R u50 Z2567 50) u52 52) u58 58),Z4061⟩,⟨Z590,Z1573,Z3097,Z590⟩,⟨(R (R Z840 u89 89) u113 113),(R u6 Z1915 6),Z3427,(R (R Z840 u89 89) u113 113)⟩,⟨(R u7 Z1118 7),Z2214,Z3722,(R u7 Z1118 7)⟩⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z1456,Z2693,Z4103⟩,⟨(R u6 Z641 6),(R (R u32 Z1612 32) u64 64),(R (R Z3207 u122 122) u125 125),(R u6 Z641 6)⟩,⟨(R u115 Z928 115),(R u7 Z1965 7),Z3509,(R u115 Z928 115)⟩,⟨Z1176,(R (R Z2301 u41 41) u61 61),Z3825,Z1176⟩⟩,⟨⟨(R Z469 u66 66),(R u32 Z1494 32),(R u117 Z2781 117),(R (R Z4146 u48 48) u112 112)⟩,⟨(R u70 Z679 70),(R (R (R Z1769 u3 3) u33 33) u51 51),(R (R Z3314 u96 96) u112 112),(R u70 Z679 70)⟩,⟨Z998,(R (R Z2033 u8 8) u48 48),Z3578,Z998⟩,⟨(R (R Z1344 u25 25) u59 59),(R Z2351 u48 48),Z3873,(R (R Z1344 u25 25) u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u32 Z1388 32),Z2422,Z4032⟩,⟨(R Z526 u67 67),(R u32 Z1539 32),(R Z2907 u119 119),(R Z526 u67 67)⟩,⟨(R u71 Z732 71),Z1851,Z3376,(R u71 Z732 71)⟩,⟨(R u70 Z1086 70),(R (R Z2142 u41 41) u58 58),Z3690,(R u70 Z1086 70)⟩⟩,⟨⟨(R u71 Z312 71),Z1417,(R (R u115 (R Z2644 u113 113) 115) u123 123),Z4073⟩,⟨(R Z602 u5 5),Z1579,(R (R Z3102 u122 122) u123 123),(R Z602 u5 5)⟩,⟨(R u50 Z860 50),(R u6 Z1924 6),Z3443,(R u50 Z860 50)⟩,⟨(R u7 Z1129 7),Z2259,Z3746,(R u7 Z1129 7)⟩⟩,⟨⟨Z428,(R (R Z1479 u89 89) u125 125),(R (R (R u117 Z2750 117) u119 119) u125 125),(R (R Z4115 u48 48) u112 112)⟩,⟨(R u6 Z648 6),(R u65 Z1679 65),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u6 Z648 6)⟩,⟨(R u115 Z937 115),(R u7 Z1976 7),Z3519,(R u115 Z937 115)⟩,⟨(R (R Z1210 u72 72) u96 96),Z2311,Z3829,(R (R Z1210 u72 72) u96 96)⟩⟩,⟨⟨Z480,Z1500,(R u117 Z2788 117),Z4165⟩,⟨(R u7 Z694 7),(R u115 Z1778 115),Z3318,(R u7 Z694 7)⟩,⟨Z1004,(R (R Z2063 u72 72) u112 112),Z3593,Z1004⟩,⟨Z1353,Z2372,Z3877,Z1353⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u32 Z1392 32),(R Z2429 u112 112),(R (R Z4040 u48 48) u112 112)⟩,⟨(R Z553 u44 44),(R u32 Z1544 32),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z553 u44 44)⟩,⟨(R u32 Z751 32),(R u117 Z1884 117),Z3384,(R u32 Z751 32)⟩,⟨(R u70 Z1095 70),Z2170,Z3710,(R u70 Z1095 70)⟩⟩,⟨⟨(R u1 Z373 1),(R Z1427 u96 96),(R u115 Z2679 115),Z4078⟩,⟨Z618,(R Z1584 u96 96),(R (R (R Z3180 u58 58) u61 61) u64 64),Z618⟩,⟨Z876,(R u70 Z1940 70),Z3469,Z876⟩,⟨(R u71 Z1148 71),Z2269,Z3763,(R u71 Z1148 71)⟩⟩,⟨⟨(R Z442 u2 2),(R u32 Z1483 32),(R u50 Z2764 50),(R (R Z4124 u48 48) u112 112)⟩,⟨(R u70 Z664 70),(R u50 Z1705 50),(R (R (R Z3258 u119 119) u123 123) u125 125),(R u70 Z664 70)⟩,⟨Z951,(R u71 Z1991 71),Z3563,Z951⟩,⟨(R (R Z1292 u25 25) u58 58),Z2329,Z3859,(R (R Z1292 u25 25) u58 58)⟩⟩,⟨⟨Z493,Z1516,Z2814,Z493⟩,⟨(R u7 Z701 7),(R u115 Z1789 115),Z3325,(R u7 Z701 7)⟩,⟨(R u117 Z1039 117),(R u121 (R u105 Z2100 105) 121),Z3616,(R u117 Z1039 117)⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z2378 u112 112),Z3882,(R (R Z1372 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1403,(R u50 (R u49 Z2547 49) 50),Z4049⟩,⟨Z578,Z1552,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),Z578⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),(R u117 Z1895 117),Z3390,(R (R (R Z791 u72 72) u96 96) u112 112)⟩,⟨(R u70 Z1102 70),(R u105 Z2198 105),Z3716,(R u70 Z1102 70)⟩⟩,⟨⟨(R u65 Z399 65),(R (R Z1451 u25 25) u61 61),(R u115 Z2683 115),Z4086⟩,⟨(R Z628 u69 69),(R u32 Z1601 32),Z3199,(R Z628 u69 69)⟩,⟨Z898,(R u70 Z1949 70),Z3500,Z898⟩,⟨(R u32 Z1168 32),Z2276,Z3817,(R u32 Z1168 32)⟩⟩,⟨⟨Z457,Z1487,Z2768,(R (R Z4132 u48 48) u112 112)⟩,⟨(R u70 Z673 70),(R (R Z1742 u66 66) u114 114),Z3292,(R u70 Z673 70)⟩,⟨(R Z977 u52 52),(R u71 Z2002 71),Z3570,(R Z977 u52 52)⟩,⟨(R (R Z1317 u89 89) u122 122),Z2337,Z3863,(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨Z507,(R Z1528 u96 96),Z2859,Z507⟩,⟨(R u71 Z717 71),(R (R Z1820 u44 44) u52 52),Z3335,(R u71 Z717 71)⟩,⟨Z1057,(R u121 (R u105 Z2107 105) 121),Z3635,Z1057⟩,⟨(R u32 Z1380 32),Z2394,Z4017,(R u32 Z1380 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1385,Z2401,Z4029⟩,⟨(R Z521 u67 67),(R u32 Z1536 32),(R (R Z2885 u52 52) u64 64),(R Z521 u67 67)⟩,⟨(R u71 Z727 71),Z1835,Z3372,(R u71 Z727 71)⟩,⟨(R u6 Z1074 6),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3656,(R u6 Z1074 6)⟩⟩,⟨⟨(R u7 Z295 7),Z1411,(R u115 Z2630 115),Z4063⟩,⟨Z596,Z1575,(R (R Z3099 u122 122) u123 123),Z596⟩,⟨Z845,(R u6 Z1918 6),Z3437,Z845⟩,⟨(R u7 Z1120 7),(R Z2221 u123 123),Z3724,(R u7 Z1120 7)⟩⟩,⟨⟨Z421,Z1468,(R Z2699 u114 114),(R (R Z4105 u48 48) u112 112)⟩,⟨(R u6 Z642 6),(R (R u32 Z1613 32) u64 64),(R (R Z3209 u122 122) u125 125),(R u6 Z642 6)⟩,⟨Z929,(R u7 Z1967 7),Z3510,Z929⟩,⟨(R u32 Z1178 32),(R (R Z2302 u41 41) u61 61),Z3826,(R u32 Z1178 32)⟩⟩,⟨⟨(R Z471 u66 66),(R u32 Z1496 32),(R u117 Z2782 117),Z4162⟩,⟨Z682,(R (R (R Z1772 u3 3) u33 33) u51 51),(R (R Z3315 u96 96) u112 112),Z682⟩,⟨Z999,(R (R Z2035 u8 8) u48 48),Z3579,Z999⟩,⟨(R (R Z1345 u25 25) u59 59),(R Z2353 u48 48),Z3874,(R (R Z1345 u25 25) u59 59)⟩⟩⟩,⟨⟨⟨Z161,Z1389,Z2424,Z4033⟩,⟨Z527,(R u32 Z1540 32),(R Z2908 u119 119),Z527⟩,⟨Z735,Z1852,Z3378,Z735⟩,⟨(R u70 Z1089 70),(R u105 Z2147 105),Z3696,(R u70 Z1089 70)⟩⟩,⟨⟨(R u71 Z313 71),Z1421,(R (R (R u115 Z2645 115) u119 119) u123 123),Z4074⟩,⟨Z609,(R Z1581 u96 96),Z3158,Z609⟩,⟨(R u50 Z863 50),(R u6 Z1925 6),Z3445,(R u50 Z863 50)⟩,⟨(R u7 Z1130 7),Z2263,Z3749,(R u7 Z1130 7)⟩⟩,⟨⟨Z431,(R (R Z1480 u89 89) u125 125),(R (R u117 (R Z2751 u113 113) 117) u125 125),Z4119⟩,⟨(R u6 Z650 6),(R u105 (R u65 Z1681 65) 105),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u6 Z650 6)⟩,⟨(R u115 Z939 115),(R u7 Z1977 7),Z3524,(R u115 Z939 115)⟩,⟨(R (R Z1213 u72 72) u96 96),(R u105 Z2313 105),Z3830,(R (R Z1213 u72 72) u96 96)⟩⟩,⟨⟨Z481,Z1512,Z2793,Z4167⟩,⟨(R u7 Z695 7),(R u115 Z1780 115),Z3319,(R u7 Z695 7)⟩,⟨(R (R (R Z1027 u5 5) u17 17) u53 53),(R u121 (R u105 Z2093 105) 121),Z3613,(R (R (R Z1027 u5 5) u17 17) u53 53)⟩,⟨Z1365,Z2374,Z3879,Z1365⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u32 Z1393 32),(R Z2430 u112 112),Z4046⟩,⟨Z574,Z1547,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z574⟩,⟨(R (R Z761 u8 8) u48 48),(R u117 Z1886 117),Z3385,(R (R Z761 u8 8) u48 48)⟩,⟨(R u70 Z1097 70),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3712,(R u70 Z1097 70)⟩⟩,⟨⟨(R u1 Z379 1),Z1428,(R u115 Z2680 115),Z4079⟩,⟨Z622,(R Z1585 u96 96),(R (R (R Z3181 u58 58) u61 61) u64 64),Z622⟩,⟨(R (R Z894 u66 66) u114 114),(R u70 Z1941 70),Z3470,(R (R Z894 u66 66) u114 114)⟩,⟨(R u71 Z1150 71),(R Z2271 u112 112),Z3776,(R u71 Z1150 71)⟩⟩,⟨⟨(R Z446 u2 2),(R u32 Z1484 32),(R u50 Z2765 50),Z4128⟩,⟨(R u70 Z667 70),(R u50 Z1707 50),(R (R (R Z3259 u119 119) u123 123) u125 125),(R u70 Z667 70)⟩,⟨Z952,(R u71 Z1993 71),Z3564,Z952⟩,⟨(R (R Z1293 u25 25) u58 58),Z2334,Z3860,(R (R Z1293 u25 25) u58 58)⟩⟩,⟨⟨(R Z495 u3 3),Z1517,Z2815,(R Z495 u3 3)⟩,⟨(R u7 Z703 7),(R Z1794 u67 67),Z3328,(R u7 Z703 7)⟩,⟨(R u117 Z1045 117),(R u121 (R u105 Z2102 105) 121),Z3619,(R u117 Z1045 117)⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z2381 u112 112),Z3883,(R (R Z1374 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1404,(R u50 (R u49 Z2548 49) 50),Z4053⟩,⟨Z579,Z1553,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z579⟩,⟨(R u65 Z821 65),(R Z1900 u69 69),Z3410,(R u65 Z821 65)⟩,⟨(R u70 Z1103 70),Z2201,Z3718,(R u70 Z1103 70)⟩⟩,⟨⟨(R u105 (R u65 Z403 65) 105),(R Z1452 u61 61),Z2690,Z4088⟩,⟨Z633,(R (R u32 Z1609 32) u64 64),Z3200,Z633⟩,⟨Z903,(R u70 Z1950 70),Z3501,Z903⟩,⟨Z1170,Z2280,Z3820,Z1170⟩⟩,⟨⟨Z459,Z1488,(R u50 Z2770 50),(R (R Z4143 u48 48) u112 112)⟩,⟨(R u70 Z674 70),(R (R Z1744 u66 66) u114 114),Z3295,(R u70 Z674 70)⟩,⟨Z982,(R Z2005 u119 119),Z3572,Z982⟩,⟨(R (R Z1318 u89 89) u122 122),Z2339,Z3864,(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨Z510,(R Z1531 u96 96),(R (R Z2880 u52 52) u64 64),Z510⟩,⟨(R u71 Z720 71),(R (R Z1823 u44 44) u52 52),Z3337,(R u71 Z720 71)⟩,⟨(R u6 Z1060 6),(R u121 (R u105 Z2109 105) 121),Z3645,(R u6 Z1060 6)⟩,⟨(R u32 Z1381 32),Z2395,Z4021,(R u32 Z1381 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u32 Z1386 32),(R Z2404 u48 48),Z4030⟩,⟨(R Z522 u67 67),(R u32 Z1537 32),Z2896,(R Z522 u67 67)⟩,⟨(R u71 Z729 71),Z1841,Z3373,(R u71 Z729 71)⟩,⟨(R u6 Z1077 6),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3663,(R u6 Z1077 6)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1415,(R (R (R u115 (R Z2641 u113 113) 115) u119 119) u123 123),Z4066⟩,⟨Z599,Z1576,(R (R Z3100 u122 122) u123 123),Z599⟩,⟨Z856,(R u6 Z1920 6),Z3439,Z856⟩,⟨(R u7 Z1126 7),Z2252,Z3733,(R u7 Z1126 7)⟩⟩,⟨⟨Z424,(R (R Z1476 u89 89) u125 125),(R (R (R u117 (R Z2747 u113 113) 117) u119 119) u125 125),Z4111⟩,⟨(R u6 Z644 6),(R u65 Z1673 65),Z3211,(R u6 Z644 6)⟩,⟨(R u115 Z931 115),(R u7 Z1968 7),Z3512,(R u115 Z931 115)⟩,⟨(R u32 Z1181 32),Z2304,Z3827,(R u32 Z1181 32)⟩⟩,⟨⟨(R Z472 u66 66),(R u32 Z1497 32),(R u117 Z2783 117),Z4163⟩,⟨(R u7 Z688 7),(R u115 Z1775 115),(R (R Z3316 u96 96) u112 112),(R u7 Z688 7)⟩,⟨Z1001,Z2049,Z3589,Z1001⟩,⟨(R (R Z1346 u25 25) u59 59),Z2363,Z3875,(R (R Z1346 u25 25) u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z1390,Z2425,Z4037⟩,⟨(R Z551 u44 44),(R u32 Z1541 32),(R Z2909 u119 119),(R Z551 u44 44)⟩,⟨Z739,(R (R (R Z1875 u5 5) u33 33) u53 53),Z3380,Z739⟩,⟨(R u70 Z1091 70),(R u105 Z2150 105),Z3707,(R u70 Z1091 70)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z1422 u96 96),(R (R (R u115 (R Z2646 u113 113) 115) u119 119) u123 123),Z4075⟩,⟨Z612,(R Z1582 u96 96),Z3178,Z612⟩,⟨(R (R Z866 u2 2) u17 17),(R u70 Z1935 70),Z3446,(R (R Z866 u2 2) u17 17)⟩,⟨(R u71 Z1139 71),Z2264,Z3756,(R u71 Z1139 71)⟩⟩,⟨⟨Z437,Z1481,(R (R (R u117 (R Z2752 u113 113) 117) u119 119) u125 125),Z4121⟩,⟨(R u6 Z651 6),(R u105 (R u65 Z1684 65) 105),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u6 Z651 6)⟩,⟨(R u115 Z942 115),(R u7 Z1978 7),Z3531,(R u115 Z942 115)⟩,⟨Z1269,(R u105 Z2320 105),Z3854,Z1269⟩⟩,⟨⟨Z484,Z1513,Z2794,Z484⟩,⟨(R u7 Z697 7),(R u115 Z1784 115),Z3320,(R u7 Z697 7)⟩,⟨(R u117 Z1034 117),(R u121 (R u105 Z2096 105) 121),Z3614,(R u117 Z1034 117)⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z2376 u112 112),Z3880,(R (R Z1370 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u32 Z1394 32),(R Z2431 u112 112),Z4047⟩,⟨Z575,Z1549,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z575⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R u117 Z1890 117),Z3386,(R (R (R Z789 u72 72) u96 96) u112 112)⟩,⟨(R u70 Z1099 70),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3713,(R u70 Z1099 70)⟩⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R Z1449 u25 25),(R u115 Z2681 115),Z4080⟩,⟨Z625,(R u32 Z1590 32),(R (R Z3184 u58 58) u64 64),Z625⟩,⟨(R (R Z896 u66 66) u114 114),(R u70 Z1946 70),Z3472,(R (R Z896 u66 66) u114 114)⟩,⟨(R u71 Z1153 71),(R Z2272 u112 112),Z3778,(R u71 Z1153 71)⟩⟩,⟨⟨Z450,(R u32 Z1485 32),(R u50 Z2766 50),Z4130⟩,⟨(R u70 Z668 70),(R u50 Z1710 50),(R (R (R Z3263 u119 119) u123 123) u125 125),(R u70 Z668 70)⟩,⟨(R Z973 u52 52),(R u71 Z1997 71),Z3566,(R Z973 u52 52)⟩,⟨(R Z1295 u58 58),Z2335,Z3861,(R Z1295 u58 58)⟩⟩,⟨⟨Z503,Z1525,(R (R Z2829 u51 51) u53 53),Z503⟩,⟨(R u7 Z704 7),Z1799,Z3331,(R u7 Z704 7)⟩,⟨(R u117 Z1048 117),(R u121 (R u105 Z2104 105) 121),Z3620,(R u117 Z1048 117)⟩,⟨Z1375,Z2382,Z3886,Z1375⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1405,(R u50 (R u49 Z2551 49) 50),(R (R Z4055 u48 48) u112 112)⟩,⟨Z580,Z1571,Z3095,Z580⟩,⟨(R u65 Z824 65),Z1905,Z3412,(R u65 Z824 65)⟩,⟨Z1110,(R u105 Z2207 105),Z3719,Z1110⟩⟩,⟨⟨(R u65 Z405 65),(R (R Z1453 u25 25) u61 61),Z2691,Z4089⟩,⟨(R u6 Z635 6),(R (R u32 Z1610 32) u64 64),(R (R Z3205 u122 122) u125 125),(R u6 Z635 6)⟩,⟨(R (R (R Z921 u3 3) u17 17) u51 51),(R u70 Z1951 70),Z3505,(R (R (R Z921 u3 3) u17 17) u51 51)⟩,⟨(R u32 Z1172 32),(R (R Z2297 u41 41) u61 61),Z3823,(R u32 Z1172 32)⟩⟩,⟨⟨Z463,(R u32 Z1492 32),(R u50 Z2771 50),(R (R Z4144 u48 48) u112 112)⟩,⟨(R u70 Z676 70),Z1746,Z3301,(R u70 Z676 70)⟩,⟨Z983,Z2017,Z3574,Z983⟩,⟨(R (R Z1319 u89 89) u122 122),Z2346,Z3866,(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨Z512,(R Z1533 u96 96),(R (R Z2881 u52 52) u64 64),Z512⟩,⟨(R u71 Z721 71),(R (R Z1825 u44 44) u52 52),Z3339,(R u71 Z721 71)⟩,⟨(R u6 Z1067 6),(R u105 Z2112 105),Z3651,(R u6 Z1067 6)⟩,⟨(R u32 Z1382 32),Z2396,Z4022,(R u32 Z1382 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u32 Z1387 32),Z2420,Z4031⟩,⟨(R Z524 u67 67),(R u32 Z1538 32),(R Z2906 u119 119),(R Z524 u67 67)⟩,⟨(R u71 Z730 71),Z1848,Z3375,(R u71 Z730 71)⟩,⟨Z1079,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3689,Z1079⟩⟩,⟨⟨(R u71 Z311 71),Z1416,(R (R (R u115 (R Z2642 u113 113) 115) u119 119) u123 123),(R (R Z4069 u48 48) u112 112)⟩,⟨(R Z601 u5 5),Z1578,(R (R Z3101 u122 122) u123 123),(R Z601 u5 5)⟩,⟨(R u50 Z858 50),(R u6 Z1923 6),Z3441,(R u50 Z858 50)⟩,⟨(R u7 Z1127 7),Z2257,Z3735,(R u7 Z1127 7)⟩⟩,⟨⟨Z425,(R (R Z1477 u89 89) u125 125),(R (R (R u117 (R Z2748 u113 113) 117) u119 119) u125 125),Z4113⟩,⟨(R u6 Z647 6),(R u105 (R u65 Z1675 65) 105),Z3231,(R u6 Z647 6)⟩,⟨(R u115 Z933 115),(R u7 Z1974 7),Z3517,(R u115 Z933 115)⟩,⟨(R Z1186 u8 8),(R u105 Z2307 105),Z3828,(R Z1186 u8 8)⟩⟩,⟨⟨Z474,Z1499,(R u117 Z2787 117),Z4164⟩,⟨(R u7 Z691 7),Z1777,Z3317,(R u7 Z691 7)⟩,⟨Z1002,(R (R Z2059 u72 72) u112 112),Z3591,Z1002⟩,⟨(R Z1347 u59 59),Z2365,Z3876,(R Z1347 u59 59)⟩⟩⟩,⟨⟨⟨Z187,Z1391,Z2427,Z4038⟩,⟨(R Z552 u44 44),(R u32 Z1543 32),(R Z2910 u119 119),(R Z552 u44 44)⟩,⟨(R u32 Z745 32),(R u117 Z1881 117),Z3382,(R u32 Z745 32)⟩,⟨(R u70 Z1093 70),(R Z2169 u122 122),Z3708,(R u70 Z1093 70)⟩⟩,⟨⟨(R u1 Z370 1),(R Z1426 u96 96),(R u115 Z2678 115),Z4076⟩,⟨Z616,(R Z1583 u96 96),(R (R (R Z3179 u58 58) u61 61) u64 64),Z616⟩,⟨Z873,(R u70 Z1938 70),Z3467,Z873⟩,⟨(R u71 Z1144 71),Z2265,Z3757,(R u71 Z1144 71)⟩⟩,⟨⟨Z440,(R u32 Z1482 32),Z2753,Z4122⟩,⟨(R u6 Z653 6),Z1693,Z3247,(R u6 Z653 6)⟩,⟨(R Z945 u67 67),(R u71 Z1988 71),Z3550,(R Z945 u67 67)⟩,⟨(R (R Z1291 u25 25) u58 58),(R Z2326 u125 125),Z3858,(R (R Z1291 u25 25) u58 58)⟩⟩,⟨⟨Z490,Z1514,(R Z2805 u114 114),Z490⟩,⟨(R u7 Z700 7),(R u115 Z1786 115),Z3321,(R u7 Z700 7)⟩,⟨(R u117 Z1037 117),(R u121 (R u105 Z2098 105) 121),Z3615,(R u117 Z1037 117)⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z2377 u112 112),Z3881,(R (R Z1371 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),Z1395,(R Z2433 u112 112),Z4048⟩,⟨Z577,Z1550,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z577⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R u117 Z1892 117),Z3388,(R (R (R Z790 u72 72) u96 96) u112 112)⟩,⟨(R u70 Z1100 70),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3715,(R u70 Z1100 70)⟩⟩,⟨⟨(R u65 Z396 65),(R (R Z1450 u25 25) u61 61),(R u115 Z2682 115),(R (R Z4082 u48 48) u112 112)⟩,⟨(R Z627 u69 69),(R u32 Z1595 32),Z3198,(R Z627 u69 69)⟩,⟨(R (R Z897 u66 66) u114 114),(R u70 Z1947 70),Z3489,(R (R Z897 u66 66) u114 114)⟩,⟨Z1163,(R Z2274 u112 112),Z3780,Z1163⟩⟩,⟨⟨Z453,Z1486,Z2767,Z4131⟩,⟨(R u70 Z670 70),(R (R Z1715 u2 2) u33 33),Z3291,(R u70 Z670 70)⟩,⟨(R Z976 u52 52),(R u71 Z1999 71),Z3569,(R Z976 u52 52)⟩,⟨Z1306,Z2336,Z3862,Z1306⟩⟩,⟨⟨Z506,Z1526,(R (R Z2832 u51 51) u53 53),Z506⟩,⟨Z709,Z1812,Z3333,Z709⟩,⟨(R Z1051 u69 69),(R u121 (R u105 Z2106 105) 121),Z3633,(R Z1051 u69 69)⟩,⟨(R u32 Z1376 32),Z2393,Z4015,(R u32 Z1376 32)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1409,(R u50 Z2560 50),Z4059⟩,⟨Z586,Z1572,Z3096,Z586⟩,⟨(R u65 Z830 65),(R u6 Z1912 6),Z3415,(R u65 Z830 65)⟩,⟨(R u7 Z1116 7),(R u105 Z2211 105),Z3721,(R u7 Z1116 7)⟩⟩,⟨⟨(R u105 (R u65 Z409 65) 105),(R (R Z1454 u25 25) u61 61),Z2692,Z4102⟩,⟨(R u6 Z638 6),(R (R u32 Z1611 32) u64 64),(R (R Z3206 u122 122) u125 125),(R u6 Z638 6)⟩,⟨Z926,Z1958,Z3508,Z926⟩,⟨(R u32 Z1174 32),(R (R Z2299 u41 41) u61 61),Z3824,(R u32 Z1174 32)⟩⟩,⟨⟨Z466,(R u32 Z1493 32),(R Z2777 u53 53),(R (R Z4145 u48 48) u112 112)⟩,⟨(R u70 Z677 70),Z1751,(R (R Z3313 u96 96) u112 112),(R u70 Z677 70)⟩,⟨Z985,Z2023,Z3575,Z985⟩,⟨(R (R Z1320 u89 89) u122 122),Z2348,Z3868,(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨Z516,Z1534,(R Z2883 u64 64),Z516⟩,⟨(R u71 Z723 71),Z1830,Z3341,(R u71 Z723 71)⟩,⟨(R u6 Z1071 6),Z2117,Z3653,(R u6 Z1071 6)⟩,⟨Z1383,Z2398,(R (R Z4024 u48 48) u112 112),Z1383⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
