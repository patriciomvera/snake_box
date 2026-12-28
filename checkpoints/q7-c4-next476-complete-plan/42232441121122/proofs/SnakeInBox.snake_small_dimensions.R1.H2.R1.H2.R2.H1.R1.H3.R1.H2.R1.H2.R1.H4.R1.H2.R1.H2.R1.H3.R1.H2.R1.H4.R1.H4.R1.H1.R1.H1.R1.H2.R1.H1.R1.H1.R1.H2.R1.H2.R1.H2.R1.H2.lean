import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2475784 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 10201636888) (lf 286739) (lf 286739)) (lf 7315234853) (lf 15906611405) (lf 17114718443)) (node (node (lf 29138736029715) (lf 116558433779736) (lf 29138736029715) (lf 29138736029715)) (lf 11437260579116744491030) (lf 136904298930391) (lf 141304358904033)) (node (node (lf 120409073868947) (lf 117661971955796) (lf 120409073868947) (lf 120409073868947)) (lf 103916399665325) (lf 12913148743045081579550) (lf 3162411)) (node (lf 99517413531813) (lf 56630687899719) (lf 136905372803241) (lf 3408215))) (node (node (node (lf 1122437) (lf 14630821978) (lf 1122437) (lf 1122437)) (lf 1958065) (lf 12396716465226540220432) (lf 141303419314353)) (node (node (lf 7822230220957683957892) (lf 15033761832) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 31339638497305) (lf 52233044189267) (lf 3482023)) (node (node (lf 14832345243) (lf 126458467762266) (lf 14832345243) (lf 14832345243)) (lf 140200551866551) (lf 141302345490593) (lf 3506485)) (node (lf 12282306727) (lf 1477220814650114056) (lf 130307900137643) (lf 3457381))) (node (node (node (lf 237585) (lf 12214255623) (lf 237585) (lf 237585)) (lf 132503030833321) (lf 102157552558725185994768402) (lf 17249018073)) (node (node (lf 117659959230615) (lf 16644472884) (lf 117659959230615) (lf 117659959230615)) (lf 33539064487979) (lf 122610245001371) (lf 3293455)) (node (node (lf 86441664369572614550798358) (lf 139653681234026) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 5033746499) (lf 6913024035) (lf 3522881)) (node (lf 128104984289445) (lf 1663051) (lf 7584194605) (lf 3375473))) (node (node (node (lf 270353) (lf 12482723857) (lf 270353) (lf 270353)) (lf 11363464596172608782356) (lf 52232641470535) (lf 69826438225983)) (node (node (lf 101715631349897) (lf 119859250413626) (lf 101715631349897) (lf 101715631349897)) (lf 1548349) (lf 123709890977949) (lf 3178785)) (node (lf 3422904355) (lf 5704851525) (lf 1612345298024710182) (lf 3162443)) (node (lf 129204227498147) (lf 7315497035) (lf 62129856897103) (lf 3391869)))) (node (node (node (node (lf 1204357) (lf 12080685108) (lf 1204357) (lf 1204357)) (lf 12684992683) (lf 6376005711) (lf 62129856946257)) (node (node (lf 29139004497941) (lf 126454038577176) (lf 29139004497941) (lf 29139004497941)) (lf 101167352037526) (lf 136903762043033) (lf 141304291786976)) (node (node (lf 2214830107) (lf 128657088397396) (lf 2214830107) (lf 2214830107)) (lf 103915929829532) (lf 140202833862871) (lf 3309867)) (node (lf 810742502000967812) (lf 98531217785703672605851654) (lf 1117024664621465768) (lf 3539287))) (node (node (node (lf 73735) (lf 15436128358) (lf 73735) (lf 73735)) (lf 1564839) (lf 123159329734856) (lf 9445818464107209818288)) (node (node (lf 47830836387863) (lf 16644374568) (lf 47830836387863) (lf 47830836387863)) (lf 136901614297269) (lf 51133398278171) (lf 3211529)) (node (node (lf 14832345237) (lf 139652607492186) (lf 14832345237) (lf 14832345237)) (lf 4228358193) (lf 9445746397716005191888) (lf 3424567)) (node (lf 15503515811) (lf 110514274869385) (lf 129758144315562) (lf 3408231))) (node (node (node (lf 630829) (lf 14362001415) (lf 630829) (lf 630829)) (lf 3557187603) (lf 51132995510293) (lf 16711884985)) (node (node (lf 13745439023113) (lf 116560447045686) (lf 13745439023113) (lf 13745439023113)) (lf 11584834534455804051482) (lf 122060489179290) (lf 3277077)) (node (lf 10625473221738958618640) (lf 97322144410151951708749891) (lf 7315677221) (lf 3457347)) (node (lf 8560118009301034123428) (lf 12175256455500821782594) (lf 892973) (lf 3482023))) (node (node (node (lf 1543675923) (lf 14630469649) (lf 1543675923) (lf 1543675923)) (lf 12685090997) (lf 1540282755446259734) (lf 141304358887647)) (node (node (lf 7969822190145161576584) (lf 131953878499386) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33539064504365) (lf 123709890928797) (lf 3195173)) (node (lf 93469629776035) (lf 117111478853827) (lf 130857454854342) (lf 3178833)) (node (lf 15772115115) (lf 6241755205) (lf 69826438324303) (lf 3506557)))) (node (node (node (node (lf 1597587) (lf 12483338298) (lf 1597587) (lf 1597587)) (lf 15906250925) (lf 7449731147) (lf 13577312605488510795824)) (node (node (lf 83417800140907063963435012) (lf 139648178307096) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3825655861) (lf 119311307448473) (lf 3195139)) (node (node (lf 6241394717) (lf 119861129461846) (lf 6241394717) (lf 6241394717)) (lf 8523341883) (lf 139653010940118) (lf 3309873)) (node (lf 56627600613411) (lf 127008023044291) (lf 1925227) (lf 3277149))) (node (node (node (lf 1122313) (lf 16107217008) (lf 1122313) (lf 1122313)) (lf 1450033) (lf 6107603027) (lf 811059)) (node (node (lf 84022336846697872777953286) (lf 109963242962996) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 101716973658265) (lf 52232909840411) (lf 3244301)) (node (node (lf 4228128799) (lf 2031840) (lf 4228128799) (lf 4228128799)) (lf 1441185969646010400) (lf 9445746397715736690848) (lf 3359035)) (node (lf 26940786663461) (lf 128107668906181) (lf 7584194667) (lf 3539303))) (node (node (node (lf 1417373) (lf 15704342535) (lf 1417373) (lf 1417373)) (lf 3959840803) (lf 12544200348022960848916) (lf 1153058409375531192)) (node (node (lf 10330428900450345598984) (lf 126456051843126) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 105016045559963) (lf 51133398294557) (lf 3408153)) (node (lf 15033704600) (lf 111063963566275) (lf 195720318304292) (lf 3227975)) (node (lf 8560118009301034107016) (lf 129207314784459) (lf 131957302050988) (lf 3473779))) (node (node (node (lf 1812127763) (lf 16107044881) (lf 1812127763) (lf 1812127763)) (lf 31339772698647) (lf 122060287959190) (lf 140754603065566)) (node (node (lf 50029859676187) (lf 117661166649416) (lf 50029859676187) (lf 50029859676187)) (lf 4094124061) (lf 1826911) (lf 3211559)) (node (lf 3557072931) (lf 954873085387358340) (lf 130857387475110) (lf 3342675)) (node (lf 3288703019) (lf 13758980293) (lf 132507192090855) (lf 3408255)))) (node (node (node (node (lf 73733) (lf 14228168788) (lf 73733) (lf 73733)) (lf 8707709976289488486564) (lf 1712209) (lf 141303419347177)) (node (node (lf 117108525670547) (lf 109962437656616) (lf 117108525670547) (lf 117108525670547)) (lf 3825655833) (lf 136903761928345) (lf 3326211)) (node (node (lf 85837127663781805736280084) (lf 131955757547606) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 69823216705591) (lf 123710025179345) (lf 3375413)) (node (lf 10847144904496058220550) (lf 126458200121538) (lf 13355938164705535475786) (lf 3514795))) (node (node (node (lf 110512261243017) (lf 17046741118) (lf 110512261243017) (lf 110512261243017)) (lf 11216124826914660876304) (lf 5839151171) (lf 2039989)) (node (node (lf 118209782161559) (lf 15033860148) (lf 118209782161559) (lf 118209782161559)) (lf 833265998702641304) (lf 12765570287405265141786) (lf 3162383)) (node (node (lf 6375596059) (lf 16644882534) (lf 6375596059) (lf 6375596059)) (lf 1597507) (lf 811075) (lf 3350935)) (node (lf 10920724719606218129416) (lf 8560226109437932765320) (lf 7315742765) (lf 3457387))) (node (node (node (lf 253969) (lf 10200743953) (lf 253969) (lf 253969)) (lf 33538661834789) (lf 14832804037) (lf 208914457788476)) (node (node (lf 101715094462601) (lf 139650191573046) (lf 101715094462601) (lf 101715094462601)) (lf 104466222637210) (lf 6241820701) (lf 3195163)) (node (lf 3422855203) (lf 5167947843) (lf 1892455) (lf 3424585)) (node (lf 1342104577746755618) (lf 128657491845314) (lf 62129856929895) (lf 3449251))) (node (node (node (lf 10403094675) (lf 98966247473176) (lf 10403094675) (lf 10403094675)) (lf 11437260579666835947558) (lf 119311441764553) (lf 1153061708313116862)) (node (node (lf 10404224882845128286226) (lf 128656283091016) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 499757) (lf 69825364451407) (lf 3408169)) (node (lf 3557138469) (lf 47833655337027) (lf 136904835915977) (lf 3473749)) (node (lf 3288703013) (lf 14832771277) (lf 16175194343) (lf 57349))))) (node (node (node (node (node (lf 548883) (lf 11274616837) (lf 548883) (lf 548883)) (lf 7315365933) (lf 8707854109071898132676) (lf 17114718439)) (node (node (lf 46730922074131) (lf 117657945423896) (lf 46730922074131) (lf 46730922074131)) (lf 105015642742935) (lf 123709622509721) (lf 141303956250849)) (node (node (lf 102265051635858) (lf 119860995244116) (lf 102265051635858) (lf 102265051635858)) (lf 103916399665309) (lf 12913288357382577569822) (lf 3195179)) (node (lf 6641602578041397330052) (lf 56630687883331) (lf 132506789159081) (lf 3424599))) (node (node (node (lf 1220741) (lf 1835013) (lf 1220741) (lf 1220741)) (lf 1400999) (lf 132505178579145) (lf 9445818464107210014928)) (node (node (lf 1237015) (lf 126455112319016) (lf 1237015) (lf 1237015)) (lf 3825541145) (lf 52233044189259) (lf 3514795)) (node (node (lf 10805813397) (lf 128657491050586) (lf 10805813397) (lf 10805813397)) (lf 17114325179) (lf 141302345474265) (lf 3522869)) (node (lf 15503532199) (lf 1477224663142154248) (lf 130857723322570) (lf 3506533))) (node (node (node (lf 368657) (lf 12482723847) (lf 368657) (lf 368657)) (lf 3691421747) (lf 1744981) (lf 17249018041)) (node (node (lf 117659959222418) (lf 139650057355316) (lf 117659959222418) (lf 117659959222418)) (lf 34638576115755) (lf 122060556427466) (lf 3326223)) (node (node (lf 1318945) (lf 16644964464) (lf 1318945) (lf 1318945)) (lf 5570617411) (lf 7181459523) (lf 3547567)) (node (lf 128104447385737) (lf 58829979623499) (lf 7584194637) (lf 3408241))) (node (node (node (lf 401425) (lf 13422362641) (lf 401425) (lf 401425)) (lf 11363446580124630417428) (lf 1540282755446358086) (lf 210015244632158)) (node (node (lf 6789122479188201341064) (lf 15033909306) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4094124085) (lf 121510733455565) (lf 3211553)) (node (lf 6644129827) (lf 5704884293) (lf 1612349146650951718) (lf 3195211)) (node (lf 129205167038635) (lf 5436448837) (lf 69826572574799) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 12214255621) (lf 1335429) (lf 1335429)) (lf 15906218155) (lf 7449747535) (lf 62129856946225)) (node (node (lf 46731190542357) (lf 128653061865496) (lf 46731190542357) (lf 46731190542357)) (lf 855785096552431766) (lf 123709622493385) (lf 141303889133792)) (node (node (lf 1946378261) (lf 131955623329876) (lf 1946378261) (lf 1946378261)) (lf 1564735) (lf 140202699612375) (lf 3457325)) (node (lf 810742502202318980) (lf 118210990497987) (lf 1080992019110232232) (lf 3359067))) (node (node (node (lf 188423) (lf 15704342533) (lf 188423) (lf 188423)) (lf 1958055) (lf 131955422757064) (lf 9445818464106941382832)) (node (node (lf 47832447000599) (lf 139649252048936) (lf 47832447000599) (lf 47832447000599)) (lf 101717107875993) (lf 51133398212635) (lf 3227913)) (node (node (lf 14832607389) (lf 15436873830) (lf 14832607389) (lf 14832607389)) (lf 4228259873) (lf 8302034753247350751392) (lf 3473719)) (node (lf 127005875298467) (lf 114912455614601) (lf 130857655943338) (lf 3424615))) (node (node (node (lf 9887797121271134814212) (lf 14630469639) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3959873587) (lf 1531274456545771588) (lf 141303956185305)) (node (node (lf 18143619768329) (lf 117659958689846) (lf 18143619768329) (lf 18143619768329)) (lf 11584834534455803985946) (lf 1810525) (lf 3227927)) (node (lf 123705863938201) (lf 13356277955) (lf 6644342821) (lf 3490115)) (node (lf 8560081976655523119240) (lf 12175328513094859710530) (lf 132507057873101) (lf 3359091))) (node (node (node (lf 1812111379) (lf 1835025) (lf 1812111379) (lf 1812111379)) (lf 12685058213) (lf 12617996332616565440534) (lf 141304358887615)) (node (node (lf 7969822190145161560200) (lf 16644522042) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33539064504349) (lf 1008927827197264028) (lf 3227941)) (node (lf 1351717) (lf 117111747289283) (lf 130857454854310) (lf 3211601)) (node (lf 129205167022243) (lf 7315497029) (lf 69826438291535) (lf 3539325)))) (node (node (node (node (lf 1597603) (lf 13422362629) (lf 1597603) (lf 1597603)) (lf 12684992677) (lf 6375989319) (lf 1657386792661942320)) (node (node (lf 83418980732527781374738436) (lf 98967321215016) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 31339772813353) (lf 136904298930377) (lf 3219847)) (node (node (lf 4093878293) (lf 15034138710) (lf 4093878293) (lf 4093878293)) (lf 4228309023) (lf 139652943790294) (lf 3162419)) (node (lf 56628540153895) (lf 117661167575234) (lf 61030211084331) (lf 3162463))) (node (node (node (lf 40134926082057) (lf 2031621) (lf 40134926082057) (lf 40134926082057)) (lf 3288703017) (lf 5704933443) (lf 679987)) (node (node (lf 84023517438318590189256710) (lf 116560312827956) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 136901614280873) (lf 12765570287955625001034) (lf 3260685)) (node (node (lf 6375612447) (lf 17047486590) (lf 6375612447) (lf 6375612447)) (lf 1441185969645944864) (lf 9445746396616225063072) (lf 3391803)) (node (lf 10920724719606218145828) (lf 128106595131529) (lf 62129722712109) (lf 3359083))) (node (node (node (lf 1679517) (lf 16107044871) (lf 1679517) (lf 1679517)) (lf 3959840787) (lf 1531274456545656852) (lf 25502253148)) (node (node (lf 10330428900450345582600) (lf 128655075131446) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 103916399583387) (lf 6241869901) (lf 3490073)) (node (lf 1335331) (lf 1613893) (lf 195719646969892) (lf 3342663)) (node (lf 1400875) (lf 129207314768067) (lf 130307833036972) (lf 3506547))) (node (node (node (lf 3422773267) (lf 2031633) (lf 3422773267) (lf 3422773267)) (lf 34638307680295) (lf 118761685827734) (lf 140754603065534)) (node (node (lf 50031738724379) (lf 119860189937736) (lf 50031738724379) (lf 50031738724379)) (lf 4094074925) (lf 52232909938767) (lf 3227943)) (node (lf 29140078370853) (lf 954875284410613892) (lf 136905372803303) (lf 3375445)) (node (lf 3020251173) (lf 14832738507) (lf 140203907735787) (lf 3441023)))) (node (node (node (node (lf 172037) (lf 14362001413) (lf 172037) (lf 172037)) (lf 1450155) (lf 62127843434569) (lf 132507057856721)) (node (node (lf 99516339658901) (lf 116559507521576) (lf 99516339658901) (lf 99516339658901)) (lf 31339772715033) (lf 9150562459341049888920) (lf 3350935)) (node (node (lf 10805813403) (lf 16644751446) (lf 10805813403) (lf 10805813403)) (lf 69823216705567) (lf 141302345490649) (lf 3391797)) (node (lf 11342766243) (lf 1646665) (lf 13355938164705535475754) (lf 3375461))) (node (node (node (lf 92369178402948) (lf 10200743943) (lf 92369178402948) (lf 92369178402948)) (lf 11879686313) (lf 5839151123) (lf 1745077)) (node (node (lf 118209782145171) (lf 126455917625396) (lf 118209782145171) (lf 118209782145171)) (lf 1116994424628740264) (lf 122610379350219) (lf 3211535)) (node (node (lf 4228112407) (lf 139653412798566) (lf 4228112407) (lf 4228112407)) (lf 4765294659) (lf 811043) (lf 3375425)) (node (lf 101716705222823) (lf 8560262138234951729288) (lf 7315742797) (lf 3285391))) (node (node (node (lf 647185) (lf 11274616849) (lf 647185) (lf 647185)) (lf 33538661834773) (lf 14295802005) (lf 208914457788476)) (node (node (lf 119307280507017) (lf 109963645616186) (lf 119307280507017) (lf 119307280507017)) (lf 855787295844155546) (lf 12839352759550854397980) (lf 3277083)) (node (lf 6644080675) (lf 5704818755) (lf 61029808365607) (lf 3457353)) (node (lf 1342130966025822242) (lf 1679437) (lf 69826572574827) (lf 3187075))) (node (node (node (lf 10403111059) (lf 100065759117336) (lf 10403111059) (lf 10403111059)) (lf 11437260579666835947542) (lf 136903762043093) (lf 140203706269886)) (node (node (lf 10404368998033204142098) (lf 131954818023496) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 499741) (lf 69825364451359) (lf 3424553)) (node (lf 88253503491431971867082756) (lf 56629748359235) (lf 136904835915945) (lf 3490133)) (node (lf 4094042157) (lf 15906513101) (lf 17114734831) (lf 1089543))))) (node (node (node (node (node (lf 548899) (lf 11275378728) (lf 548899) (lf 548899)) (lf 90673421238059478307651620) (lf 5436465227) (lf 1144046262788374758)) (node (node (lf 29139004465171) (lf 119856968712216) (lf 29139004465171) (lf 29139004465171)) (lf 104465954168998) (lf 136903762043081) (lf 141304291852528)) (node (node (lf 119857237680274) (lf 15034122324) (lf 119857237680274) (lf 119857237680274)) (lf 103916332548268) (lf 123710025195735) (lf 3244331)) (node (lf 774711505958748292) (lf 56630687948871) (lf 136904835670185) (lf 3473751))) (node (node (node (lf 1351813) (lf 1835141) (lf 1351813) (lf 1351813)) (lf 1564843) (lf 132506252353741) (lf 9445818464107210014896)) (node (node (lf 47830433718291) (lf 128654135607336) (lf 47830433718291) (lf 47830433718291)) (lf 101717107974313) (lf 52233044189211) (lf 3547567)) (node (node (lf 14832378013) (lf 131956025983066) (lf 14832378013) (lf 14832378013)) (lf 17114325175) (lf 141302345474257) (lf 3359031)) (node (lf 127005875314855) (lf 1477224663142137864) (lf 130857723322538) (lf 3539301))) (node (node (node (lf 630801) (lf 13422362631) (lf 630801) (lf 630801)) (lf 3959857203) (lf 51132995624981) (lf 16712016089)) (node (node (lf 1253401) (lf 102266795671606) (lf 1253401) (lf 1253401)) (lf 34638576115739) (lf 122060556427418) (lf 3178773)) (node (node (lf 2214846489) (lf 139654083887216) (lf 2214846489) (lf 2214846489)) (lf 5570650179) (lf 7181459491) (lf 3391811)) (node (lf 101716705222793) (lf 58829979639883) (lf 7584194605) (lf 3441009))) (node (node (node (lf 663569) (lf 14227767313) (lf 663569) (lf 663569)) (lf 11363464594523139899412) (lf 1540282755446358038) (lf 210015244632126)) (node (node (lf 7969714099905612644488) (lf 126456320278586) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4094124077) (lf 121510733455517) (lf 3277089)) (node (lf 11208532131) (lf 97926090784102505085681668) (lf 13208364209366475784230) (lf 3293515)) (node (lf 12550758563) (lf 6241787981) (lf 69826438324327) (lf 3441021)))) (node (node (node (node (lf 1597573) (lf 12214902838) (lf 1597573) (lf 1597573)) (lf 11879686309) (lf 5302214727) (lf 1657386792662171728)) (node (node (lf 46732801155093) (lf 131951596797976) (lf 46732801155093) (lf 46732801155093)) (lf 104465886920854) (lf 136904298930389) (lf 3162371)) (node (node (lf 6241361947) (lf 16644735060) (lf 6241361947) (lf 6241361947)) (lf 4228341815) (lf 123160269373654) (lf 3178801)) (node (lf 1368103) (lf 127007083520195) (lf 1117020816129196200) (lf 3391835))) (node (node (node (lf 319495) (lf 15704563818) (lf 319495) (lf 319495)) (lf 1958079) (lf 131956429430988) (lf 9445818463007429755056)) (node (node (lf 47832446984211) (lf 100067638165556) (lf 47832446984211) (lf 47832446984211)) (lf 136901614297257) (lf 52232909905995) (lf 3178765)) (node (node (lf 8117414157133615939732) (lf 15705309290) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11806195463340117327904) (lf 9445746397716005191840) (lf 3506487)) (node (lf 15503646887) (lf 128107668906183) (lf 1941613) (lf 3457383))) (node (node (node (lf 1286277) (lf 1835015) (lf 1286277) (lf 1286277)) (lf 3691405347) (lf 1531274456545771540) (lf 141303956185273)) (node (node (lf 10330428900450345598996) (lf 119858981978166) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11584825526706189451290) (lf 51133398294605) (lf 3277079)) (node (lf 10805805208) (lf 13624713411) (lf 7315431461) (lf 3195205)) (node (lf 8560118005452542083208) (lf 12175328519692063703115) (lf 132507057873069) (lf 3391859))) (node (node (node (lf 3422724115) (lf 15435874321) (lf 3422724115) (lf 3422724115)) (lf 1499191) (lf 122609976533143) (lf 141304358756543)) (node (node (lf 1269787) (lf 139650460008506) (lf 1269787) (lf 1269787)) (lf 4094124085) (lf 995415378645057692) (lf 3309861)) (node (lf 29139809902627) (lf 117111747322053) (lf 127558852591782) (lf 3244369)) (node (lf 1053944578930204834) (lf 7315628109) (lf 13503521126143666995278) (lf 3359103)))) (node (node (node (node (lf 106663500726404) (lf 13422862408) (lf 106663500726404) (lf 106663500726404)) (lf 15906218149) (lf 7449731143) (lf 1657386792527724592)) (node (node (lf 99516071190675) (lf 100066832859176) (lf 99516071190675) (lf 99516071190675)) (lf 31339772813337) (lf 123709622395033) (lf 3227907)) (node (node (lf 6241361941) (lf 126458199326806) (lf 6241361941) (lf 6241361941)) (lf 8523341879) (lf 123710025212113) (lf 3195187)) (node (lf 56628540137507) (lf 126457260597442) (lf 59930565173291) (lf 3318163))) (node (node (node (lf 79790579942186610048679940) (lf 2031749) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7583703085) (lf 5704933395) (lf 203416228479026)) (node (node (lf 100615582834835) (lf 117659824472116) (lf 100615582834835) (lf 100615582834835)) (lf 136901614280857) (lf 12765570287955625000986) (lf 3293453)) (node (node (lf 2080595991) (lf 128658296356966) (lf 2080595991) (lf 2080595991)) (lf 1441185969377509408) (lf 843875) (lf 3440955)) (node (lf 10920724715757726105608) (lf 8560262142083443769540) (lf 893035) (lf 3391851))) (node (node (node (lf 1679533) (lf 2031623) (lf 1679533) (lf 1679533)) (lf 92484965266054652776169490) (lf 14564368581) (lf 25502253116)) (node (node (lf 101715094462613) (lf 131953610063926) (lf 101715094462613) (lf 101715094462613)) (lf 105015911211163) (lf 6241869853) (lf 3522841)) (node (lf 2617548835) (lf 46734143692867) (lf 1603340847549022244) (lf 3375433)) (node (lf 58827831877675) (lf 119860459299010) (lf 131957301805228) (lf 3539315))) (node (node (node (lf 5570256915) (lf 17046683665) (lf 5570256915) (lf 5570256915)) (lf 34638307680279) (lf 122060220711062) (lf 140754602934462)) (node (node (lf 50031738740763) (lf 15034024008) (lf 50031738740763) (lf 50031738740763)) (lf 4094074909) (lf 69825364451415) (lf 3309863)) (node (lf 3020234789) (lf 954875284611965060) (lf 132506789404873) (lf 3391829)) (node (lf 4094009387) (lf 15906480331) (lf 16175194347) (lf 3473791)))) (node (node (node (node (lf 303109) (lf 14362386518) (lf 303109) (lf 303109)) (lf 1450151) (lf 62127843418185) (lf 132507057856689)) (node (node (lf 117108525703317) (lf 117659019165736) (lf 117108525703317) (lf 117108525703317)) (lf 3825639465) (lf 9150593986187843141784) (lf 3416479)) (node (node (lf 10537361557) (lf 139652339056726) (lf 10537361557) (lf 10537361557)) (lf 69823216672799) (lf 141302345490641) (lf 3424565)) (node (lf 100616656707747) (lf 44535120453701) (lf 13355929156955920744490) (lf 3391845))) (node (node (node (lf 109961364447364) (lf 11274616839) (lf 109961364447364) (lf 109961364447364)) (lf 16174686381) (lf 6107586627) (lf 16644735156)) (node (node (lf 100065759912082) (lf 128654940913716) (lf 100065759912082) (lf 100065759912082)) (lf 1116994424494424216) (lf 122610379350171) (lf 3244303)) (node (node (lf 6375596055) (lf 131957099724906) (lf 6375596055) (lf 6375596055)) (lf 5033730115) (lf 7181492323) (lf 3408193)) (node (lf 128105521160359) (lf 8560262142083443769480) (lf 7315742765) (lf 3309935))) (node (node (node (lf 1216014782356914182) (lf 12080021521) (lf 1216014782356914182) (lf 1216014782356914182)) (lf 29140480991253) (lf 990910679573102740) (lf 208914457788476)) (node (node (lf 88520954912905) (lf 116560715481146) (lf 88520954912905) (lf 88520954912905)) (lf 103366643761306) (lf 123709890978005) (lf 3522845)) (node (lf 2886000675) (lf 46734412161093) (lf 1612349146651181126) (lf 3490121)) (node (lf 12550774955) (lf 5167996997) (lf 62129856929871) (lf 3219847))) (node (node (node (lf 84672462880915) (lf 102264782405656) (lf 84672462880915) (lf 84672462880915)) (lf 11437233557518980268054) (lf 119311441764505) (lf 141304358969585)) (node (node (lf 120407060603027) (lf 16644636744) (lf 120407060603027) (lf 120407060603027)) (lf 4094074925) (lf 69825364418639) (lf 3457321)) (node (lf 95119098552483) (lf 47834058006599) (lf 128108608430249) (lf 3539285)) (node (lf 7315267629) (lf 14832738501) (lf 140203773485287) (lf 1089553))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12080021509) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11611234469) (lf 5436465223) (lf 1974385)) (node (node (lf 46732801122323) (lf 15033630744) (lf 46732801122323) (lf 46732801122323)) (lf 104465954168982) (lf 119311441666201) (lf 141304291852512)) (node (node (lf 1286173) (lf 126458065109076) (lf 1286173) (lf 1286173)) (lf 103916332548252) (lf 140202833862875) (lf 3260715)) (node (lf 810740302977712260) (lf 98530627489893313900199942) (lf 1117024664621465800) (lf 3490135))) (node (node (node (lf 1613957) (lf 15435874309) (lf 1613957) (lf 1613957)) (lf 1958059) (lf 132506252353737) (lf 8892402629997261095088)) (node (node (lf 30238650343447) (lf 131952670539816) (lf 30238650343447) (lf 30238650343447)) (lf 101717107974297) (lf 51133398278219) (lf 3383707)) (node (node (lf 12684861589) (lf 16644784218) (lf 12684861589) (lf 12684861589)) (lf 139650796044470) (lf 141302345375905) (lf 3408183)) (node (lf 12282290339) (lf 128106595147973) (lf 1071986469458493610) (lf 3359079))) (node (node (node (lf 368669) (lf 14227767303) (lf 368669) (lf 368669)) (lf 3557187619) (lf 46734814781461) (lf 16712016057)) (node (node (lf 18143619768341) (lf 109963377180726) (lf 18143619768341) (lf 18143619768341)) (lf 11584834534455804051498) (lf 120960977551514) (lf 3227925)) (node (node (lf 2214830105) (lf 17047683198) (lf 2214830105) (lf 2214830105)) (lf 6644392003) (lf 7315677253) (lf 3424579)) (node (lf 6789194545579406164104) (lf 58829979607107) (lf 893005) (lf 3457393))) (node (node (node (lf 1204243) (lf 14362001425) (lf 1204243) (lf 1204243)) (lf 11363464596172608667668) (lf 1540278906820018198) (lf 210015244501054)) (node (node (lf 7969822186296669536392) (lf 128655343566906) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 499771) (lf 123709890928845) (lf 3178789)) (node (lf 11476967587) (lf 112713432342723) (lf 128108608413863) (lf 3342667)) (node (lf 15771984035) (lf 7315529805) (lf 61030076833871) (lf 3473789)))) (node (node (node (node (lf 1335443) (lf 12482723845) (lf 1335443) (lf 1335443)) (lf 12685025453) (lf 6375989323) (lf 1657386792662171696)) (node (node (lf 46732801187861) (lf 16644243480) (lf 46732801187861) (lf 46732801187861)) (lf 1515577) (lf 123709622493337) (lf 3187075)) (node (node (lf 2214830101) (lf 139652204838996) (lf 2214830101) (lf 2214830101)) (lf 4228341791) (lf 139653010940122) (lf 3244337)) (node (lf 30239321546787) (lf 127008023060679) (lf 1117024664621220008) (lf 3440987))) (node (node (node (lf 581639) (lf 16107044869) (lf 581639) (lf 581639)) (lf 1071961176731369638) (lf 5839167571) (lf 811091)) (node (node (lf 47832447049751) (lf 102266661453876) (lf 47832447049751) (lf 47832447049751)) (lf 136901614297241) (lf 52232909905947) (lf 3195149)) (node (node (lf 2214846491) (lf 16107962480) (lf 2214846491) (lf 2214846491)) (lf 1441185969646010416) (lf 9445746397716005126304) (lf 3522871)) (node (lf 1384489) (lf 128107132035269) (lf 7584194667) (lf 3506535))) (node (node (node (lf 1417349) (lf 15435874311) (lf 1417349) (lf 1417349)) (lf 3691405331) (lf 1531270608053633044) (lf 141303956054201)) (node (node (lf 10330428896601853558792) (lf 15033876534) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11584834533905444192282) (lf 6241869909) (lf 3375385)) (node (lf 15033704604) (lf 13624729795) (lf 195720318304324) (lf 3211591)) (node (lf 8560118009301034123400) (lf 120410282221763) (lf 131957302051020) (lf 3424627))) (node (node (node (lf 5570207763) (lf 15704342545) (lf 5570207763) (lf 5570207763)) (lf 34638441930775) (lf 122060287959238) (lf 140203773386943)) (node (node (lf 32437673631771) (lf 116561655005256) (lf 32437673631771) (lf 32437673631771)) (lf 4094124077) (lf 1008927826794610844) (lf 3326245)) (node (lf 2751766563) (lf 918844288368394372) (lf 1071984270166769830) (lf 3342673)) (node (lf 1417261) (lf 14027432139) (lf 13503584176538450182222) (lf 3383707)))) (node (node (node (node (lf 1089541) (lf 14227767301) (lf 1089541) (lf 1089541)) (lf 15906349229) (lf 7449862223) (lf 141303419363561)) (node (node (lf 117108257235091) (lf 102265856147496) (lf 117108257235091) (lf 117108257235091)) (lf 3825655849) (lf 136904298930329) (lf 3293443)) (node (node (lf 6241624093) (lf 128657222615126) (lf 6241624093) (lf 6241624093)) (lf 8523341855) (lf 141302345490653) (lf 3227955)) (node (lf 10846928731713944436742) (lf 126458200129735) (lf 61030076801099) (lf 3342687))) (node (node (node (lf 79791760605864921497911300) (lf 17046683653) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7583703081) (lf 6107619411) (lf 2040021)) (node (node (lf 118207768879251) (lf 119858847760436) (lf 118207768879251) (lf 118207768879251)) (lf 136901614182553) (lf 12765561280206010400794) (lf 3326221)) (node (node (lf 4228112411) (lf 131956831289446) (lf 4228112411) (lf 4228112411)) (lf 1441184869865881632) (lf 876643) (lf 3522875)) (node (lf 10920724719606218145800) (lf 7969930299079227113608) (lf 7315742797) (lf 3441003))) (node (node (node (lf 112161730035844) (lf 17046683655) (lf 112161730035844) (lf 112161730035844)) (lf 1482805) (lf 14564368533) (lf 25502122044)) (node (node (lf 101715631349911) (lf 16644489270) (lf 101715631349911) (lf 101715631349911)) (lf 104466222637226) (lf 6241820749) (lf 3162395)) (node (lf 2885984291) (lf 4899512387) (lf 195720318058532) (lf 3408201)) (node (lf 58827831861283) (lf 128656552321218) (lf 1957999) (lf 3252619))) (node (node (node (lf 10134659219) (lf 92369177608216) (lf 10134659219) (lf 10134659219)) (lf 93694038668630720082395158) (lf 123709622509781) (lf 1153061708313116862)) (node (node (lf 50031738707987) (lf 126457259802696) (lf 50031738707987) (lf 50031738707987)) (lf 499765) (lf 52232909938719) (lf 3375401)) (node (lf 3557105701) (lf 1630279) (lf 132506789404841) (lf 3424597)) (node (lf 7315234859) (lf 14027432133) (lf 140203907735783) (lf 3539327)))) (node (node (node (node (lf 565253) (lf 14630469637) (lf 565253) (lf 565253)) (lf 1564849) (lf 12396576851988690042896) (lf 141303419314385)) (node (node (lf 6641530511650192507012) (lf 119858042454056) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3825639449) (lf 1794139) (lf 3449251)) (node (node (lf 12684861595) (lf 15034171482) (lf 12684861595) (lf 12684861595)) (lf 12819325111) (lf 123710025113761) (lf 3473717)) (node (lf 127004935774371) (lf 1477224663142154308) (lf 131407546245323) (lf 3424613))) (node (node (node (lf 109962438189188) (lf 12080021511) (lf 109962438189188) (lf 109962438189188)) (lf 16174686377) (lf 6107586579) (lf 17249018089)) (node (node (lf 117657945956498) (lf 131953475846196) (lf 117657945956498) (lf 117657945956498)) (lf 1531963) (lf 121510733373595) (lf 3260687)) (node (node (lf 6375858207) (lf 16644915306) (lf 6375858207) (lf 6375858207)) (lf 5570601027) (lf 6913024067) (lf 3440961)) (node (lf 128104447402121) (lf 8560262142083443753096) (lf 925805) (lf 3342703))) (node (node (node (lf 139273) (lf 12214255633) (lf 139273) (lf 139273)) (lf 11363464596172608782372) (lf 1761367) (lf 2089087)) (node (node (lf 101715094446217) (lf 117660227125306) (lf 101715094446217) (lf 101715094446217)) (lf 104466155389082) (lf 123709890977997) (lf 3522847)) (node (lf 3422871587) (lf 5167980613) (lf 1612349146651181094) (lf 3539273)) (node (lf 15772000427) (lf 6241755211) (lf 69826572574823) (lf 3375485))) (node (node (node (lf 1220629) (lf 109961363914776) (lf 1220629) (lf 1220629)) (lf 11437260579666835849238) (lf 123709622509769) (lf 141304358969569)) (node (node (lf 120409073885339) (lf 139651399532616) (lf 120409073885339) (lf 120409073885339)) (lf 4094074909) (lf 69825364418591) (lf 3522857)) (node (lf 99517145063587) (lf 56630151028807) (lf 136905372803273) (lf 3359063)) (node (lf 4094009381) (lf 15906480325) (lf 16040943847) (lf 10200743941))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f924a4c0390399 0x2536329894b8d3e 0x1aea4a7c6bb00b9 0x1c02e86910fba) (w 0x23d24a9c19512a3 0xe3c237495586c2 0x256617b865492af 0xc64332495b8b7e)) (q (w 0x257e3f7872492bb 0x12c34687db0d59 0x23c4b1c00712c3 0x16a24b3c08712cb) (w 0x1a34003496987a6 0x25ae2ec855e8d1b 0x1abe02586930d5d 0x8a40b4496d8d76))) (q (q (w 0x85c1fa805692df 0x25824b8c5a50b56 0x1dca4b0c00702f2 0x1dd422649738d4e) (w 0x1a4400349758d3a 0x9824bbc693010e 0x24124bcc69d0e36 0x25cc3bf495592aa)) (q (w 0x25ee055827a92e7 0x153c4bec6a10f41 0x26061ad854e92ff 0x1eb24c1c1010989) (w 0x261e39589858f92 0x2626443808d1171 0x262e05780ad12a5 0x24aa4c6c3f5098d)))) (q (q (q (w 0x19f4338498f8bb2 0x264e3f787b29323 0x25642cc89958fbe 0x16624cbc5370b6a) (w 0x16aa4ccc5370b6a 0x16bc2cd499b8be2 0x31c13d499d8a6e 0x1cec39482610662)) (q (w 0x1fcc353869f0e32 0x1a4cfc2430fda 0x1a4e34986910a72 0x15424d0c4310c69) (w 0xd842a949a38a6a 0x269e3f787a6934b 0x26a612282ed04bd 0x1c1e36d87bb0e0d))) (q (q (w 0xe1429e85e70ab9 0x26b615482889357 0x11ca4d7c639100d 0x10c4227447988f2) (w 0x26ce1c083a09363 0x15b23a8c7d70ea1 0x1f643f949b5871e 0x15724dcc783136f)) (q (w 0x26ee1c28463082e 0x154a3aec6a30eb9 0x6c13149bd8f3a 0x1a9c39849bf803a) (w 0x1bca4e0c2c70e63 0x14d42a946f38fae 0x27161bf855c9387 0x20ba4e3c50b08e9))))) (q (q (q (q (w 0x1fbc3f649c98b7e 0x27364be871e9397 0x1c823bac7e30ee9 0x27463bd89cf8f32) (w 0x274e3d087c90ef1 0x1a744de49d5889e 0x275e351877a937b 0x1c8a4ecc2a50511)) (q (w 0x137426247238d4a 0x1a9c3f6866493b7 0x277e284847093bb 0x109c29849e188ee) (w 0x2796278847093c7 0x1c624f3c69d0f51 0x120441149e992be 0x1a9c37b81b493d7))) (q (q (w 0x177c41746f78e4a 0x26c24f6c6830cca 0xa224d8c01f0036 0x18dc40b49ef834a) (w 0x1a743f0865693e3 0x27d63f187e093e7 0x1f2a4fbc5f70ce5 0x27e631a87190fde)) (q (w 0x195a37ec6a10df9 0x10bc22749fb85ce 0xcbc305865493fb 0x1fb439e87e50cca) (w 0x182e353869d0d3e 0x27fe00f801b13f9 0x1c6438d860b0e39 0x7400d82f704ce)))) (q (q (q (w 0x1a9c3e0860e8c17 0x27fc4f84a018fda 0x27c639086a30ef6 0x280e35387ed0ccd) (w 0x198a502c5e30cc5 0x1c62503c463082a 0x16fc4d14a039406 0x1b663ee86d89413)) (q (w 0x1aee02e80fb0d76 0x282e33384170cc9 0x1cea36bc7db0dad 0x1992506c7250fde) (w 0x26dc3324a0f8bbe 0x1b4e3cc86d2936f 0x11c23cec7e30f39 0x26c440f8a118a0a))) (q (q (w 0x284e3f1871a9363 0x1cf250ac40b0cc5 0xa7c4d74a179426 0xa2411482869433) (w 0x27660d289d89437 0xb6250ec38f0ad1 0x6942b54a1f8642 0x14d42ef855e9443)) (q (w 0x289629a85609447 0x1dda513c5350ab9 0x252c38e4a299296 0x7c00e89c29457) (w 0x28be5158656945b 0x1bea518c9cb0f35 0x17ac33146fb8fb2 0x1bfe35286fe9467)))))) (q (q (q (q (q (w 0x194a51ac10105bd 0xa1c4054a378b7e 0x1c841334a39862a 0x1a8e3bd82f70d46) (w 0x208c31c89b1100e 0x18dc40b801d0036 0x113a4d8c0a31036 0x27ac4d84a3b8c66)) (q (w 0x6844d649b19036 0xa8c40588071006 0x209a4d6c299053e 0x26b44d849eb945a) (w 0x1a8c4ff49ad8146 0x7400d8637102e 0x1a8e4d68639100e 0xb224d6ca310cc5))) (q (q (w 0x286435149b185da 0x17434d86c28d47 0x1e4a361c7970d37 0x102450a47938fb6) (w 0x28662df8654942b 0xe042ae4a3d85ce 0x20ca520c53d147f 0x15cc4f546a38d46)) (q (w 0x290e4d3879a93d7 0x1dfa522c4971045 0x1f643c1477f8fde 0x291e4dc84628f07) (w 0xcba524c3150ccd 0x20dc17b8237062a 0x208c341867f105e 0x98c38d869d0e7a)))) (q (q (q (w 0xadc40588030486 0x201c00e801b055e 0x1c6e35187ff0c72 0x256a525ca310aa9) (w 0xc2c51c4a4d8fca 0x19fc41788370c16 0x28c38d88230d06 0x182e4198639100e)) (q (w 0x208c4ef8a49106d 0x1a9c3f6847109e2 0x202c12182630e32 0x28c00e801b055e) (w 0x1ffc2448639100e 0x27242ab471b8d46 0x1a843d089c993d6 0x90c13189eb8e3e))) (q (q (w 0x1c6c50d86511016 0x7c00e801b0912 0x201c35187ff0146 0x17cc4c8471b8c72) (w 0x6c4f882629473 0xabc4058243003a 0x293e522865093e3 0x6c17b89eb04cd)) (q (w 0x27c4527801f003a 0x7c00e89c893d7 0x1c6c4f5881a9393 0x1a8c3ff8639100e) (w 0x20ca305c8330c16 0x272c3ef471b935e 0x20dc4ad89ed135f 0x208c341867f105e))))) (q (q (q (q (w 0xa2418581a5104e 0xa744058803050e 0x27ae14780a30522 0x199c4f6c9af0ca5) (w 0x20cc4f5871a93e3 0x29143ff471b8c16 0x27ae14786510d46 0x13c441b826f0ccd)) (q (w 0x286c23889df1016 0x27243cd86a70fda 0x1ffc522828f1046 0x9be05189eb0d46) (w 0x1de413789ff1035 0x272440b87a10d42 0x182c38d89eb0c6e 0x1e842a9426f9066))) (q (q (w 0x15aa305c7790d42 0xc5433246a1831a 0x1e862da882a8e37 0x1d6a4e4c18d04f1) (w 0x66c0e6475b8f92 0x18b4110862293bf 0x27fe23e847293d7 0x14c2522c62f1349)) (q (w 0x17ec33c4a4f892a 0x166425686348cf3 0x1f7c35387b30f96 0x17e431544ad8cb6) (w 0x29461fe83728f67 0x294e24284931225 0x294c47a848111e1 0x295620085d294a7)))) (q (q (q (w 0x17e452bc1a90ad5 0x296e0d281ce94b3 0xc1618380510609 0xc1e1a683f106e5) (w 0x15423b0c7db0ec1 0xf0c4b14a5d939a 0x12cc07980f7078e 0x297e0ea81d7096a)) (q (w 0xd842a789d30895 0x298e4a6879e94c3 0x2341304a658a9e 0x29a617b865694cf) (w 0x1fa63f489d70899 0x118a535c5b50ca5 0x1a3c3464a6d8702 0x1a743f089588d1b))) (q (q (w 0x29be4ea854e8d1f 0x1132538c3610a9d 0x14ba539c42f011a 0x1ab40254a7589e2) (w 0x29de17183308d5b 0x9824fec08d13f9 0x16d44ac4a798112 0x29f6121827a94f7)) (q (w 0xcba53fc0ab08cd 0x25b402e41f983f2 0x1a463ee869092db 0x153a540c0070de2) (w 0x2a1629b8a838b5e 0x1952543c24b0c69 0x1fbc3674a898b6a 0xd8c2a746cf8e4a))))))) (q (q (q (q (q (q (w 0x15822dbc5370b6e 0xc3413d47258326 0x153a546c0ab1517 0x17942af4a8f86be) (w 0x252e4a5879e9523 0x2a22549c1b10c1d 0x17942ae4a959296 0x2a663cd8550952f)) (q (w 0x1d0254dc7ed0d4e 0x1fdc19886a58d4a 0x29c41b089d48e83 0x2a7e1eb84c8953b) (w 0x1542550c3d70985 0x10bc2264aa38a6e 0x2a9e2eb8670954b 0x1c62554c5db0cc5))) (q (q (w 0x10bc2254aab8efe 0x2abe2eb8626955b 0x982558c2370c1d 0x2ac2324aab9556) (w 0x2ad60bb89c29567 0x112a55bc17704cd 0xe041b0846312e6 0x1f8c3e64973885e)) (q (w 0x2a1e5438ab98f02 0x1f2e35387cb0c69 0x1e643964abb8486 0x6542af4abd8f0e) (w 0x2e40744abf8a6a 0x1a9c3f68a489583 0x97c4e689a48d4f 0x1f643d54ac382ee)))) (q (q (q (w 0x1ca2563c7f3158b 0x2b263f987298fb2 0x98a4f3c9e70f99 0x1fcc3314acb811a) (w 0x268a566c7ab0d3e 0x2e44ff4acf82ee 0x2b46121825e93ff 0x2b4e2ec853d0ab9)) (q (w 0x198a56ac17704bd 0x26bc32b4ad7935e 0x2b6e3f787c095b3 0x2b7630687ed8fda) (w 0x5dc3f5872304bd 0x269c3ef4adf8cae 0x1a743f0865295c3 0x1a743f08a6895c7))) (q (q (w 0x2b9617686568d3b 0x132c573c5bf0cb9 0x1a7c38e8ad495d3 0x2bae517825e8d3f) (w 0x153a576c9950b35 0x40454f4aef86a6 0x16c43294af18022 0x2bd62eb862895e7)) (q (w 0x1eb63e487ad0ab9 0x17257bc4630f0a 0x291c33146bd8d7a 0x2bee2d78aa295f3) (w 0x199257ec381144d 0x273c1304aff8622 0x1f243e3477b8ef6 0x273e1bb84628f8f))))) (q (q (q (q (w 0x1e12580c5d70b45 0xd842294b03930a 0x2c162eb85a488a7 0x29c629a85bf14e1) (w 0x1832583c5fd0ce1 0x1ec54f4b098b7e 0x1d0c3974a9f8022 0x1f94394827a8e5f)) (q (w 0x1d663ec87589617 0x90c53482911615 0xcc4506827a961b 0x2c4618a8b0c961f) (w 0x1e7a3d6c7ad0fe9 0x2b8c3e1479f8fb2 0x25343bb4b138c1a 0x2c561b0844b129b))) (q (q (w 0x1dda583c67f160d 0x16fc58a47778fb2 0x2c5e11b8614962b 0x112a58cc7e50cb5) (w 0x91412f460b8c16 0x1afc3dd86cc9637 0x19c2058c05d0162 0x2ae423146cd8d16)) (q (w 0x290c2a74ab98c6a 0xd341eb4b1d8aba 0x2c864e6825e963f 0x1ae24bfc97f0fa1) (w 0x279c2ae46b98fb6 0x279e12283810c6a 0x2c8e29a85371269 0x2c860bb8b21159d)))) (q (q (q (w 0x25fc4d04b258522 0x90c462497f86c2 0xd8430549a1848a 0x17ec3154b2782ee) (w 0xc8c3394b29847e 0x18d2596c5fb1657 0xc3413c47cd8f9a 0x2cc614b8b2f8496)) (q (w 0x239a530c53514c1 0x26dc3d54b3385ce 0x25724dbc5630f57 0x13fc3334b3595ba) (w 0xb2259cc31d166f 0xa1259dc24b0632 0x1542e84b3d834a 0x47c4b845cf8b9e))) (q (q (w 0x1f0a2e8c2df05ae 0x2cfe307865513ea 0x19425a0c4371205 0x2b6c3d34b438b0a) (w 0x2b6e2df8b3e8f4f 0x2d161a98419076d 0xb5a5a3c50b0cf5 0x17943314b4983d6)) (q (w 0x161424286509697 0x15b40c6827c969b 0x2d462fe867a969f 0x2d4e3f187e10ca9) (w 0x22025aac9af0ca9 0x59c0c44b578156 0x1e408e80a096b3 0x161424c865096b7)))))) (q (q (q (q (q (w 0x1d363ee874c96bb 0x1a5afc1e905ad 0x2af423446918d22 0x90c055829504fa) (w 0x18941fd862a96c3 0x2d8e2d8865487f7 0x1f863f187e11431 0x1ad602587950d69)) (q (w 0x195a5b2c11504c1 0x142433a4b6785fe 0x2dae278867496d3 0x1725b6c5070ce9) (w 0x78c16b46b98d72 0x172c2e6805696df 0x2dce0ee822e96e3 0x240a3dac7e30f69))) (q (q (w 0x1f6438e4b7589ea 0x131a5bbc25f0e3b 0xe40754b798b42 0x1ee63e487b896f7) (w 0xef25bec29512f5 0xe743064b7f8072 0x2e0e3f686649703 0x13bc5c2c0550611)) (q (w 0x5ec2a84b878256 0xc1a5c4c631049a 0xfc458f4307804e 0x2d6e0118b5a963f) (w 0x61a0c1c0250305 0x940c24187804a 0x6260128188830b 0xdba1bac02706e9)))) (q (q (q (w 0x9c1b9436f804e 0x62e012818a86e7 0x2825c5c1f103b1 0x8c04f40a18046) (w 0xdc60138370813f 0x2d62528c02714a1 0x6c0484b59840e 0xde00c80368123)) (q (w 0xd2210c0650841 0x19420f40358032 0xd9600f8364883f 0xe1a1c4c02f0711) (w 0xb40cb4387805e 0x6660168198832f 0x24a0bdc01d02f5 0x1840a440938036))) (q (q (w 0x8e603182388293 0x2d72059c02b0165 0x17645204b5d856e 0x254e0168952971b) (w 0x2c724c5c02b1315 0xa544cf4b1d8a6a 0x25fe29b897e933f 0x1a34ac695000d)) (q (w 0x1a6400346978d2e 0x1a66359804a800f 0x12a358c6b10095 0x1afc02e404b8d6e) (w 0x176360805c8d67 0x50208cc6dd0231 0x1c2c10241418dbe 0x1ade38b8254840b))))) (q (q (q (q (w 0x95235fc71304a9 0x1d2c1a442558e2a 0x1b763a383488d83 0xd2236fc7450691) (w 0x1dc422043498e92 0x1c2e3e886348883 0x18d2389c7cf0c69 0x1f5431a47158fa6)) (q (w 0x8163e482048c6b 0x1e1a1a4c7c90691 0x1e6436047178f32 0x1b563a186d48d83) (w 0x46239bc7430e6d 0x1d0c0a041198e86 0x1d0e3f7878a8283 0x1e32399c7e30e65))) (q (q (w 0x1f8c36f47458fc6 0x1d1e3f187cc8dbf 0x1c4a36ec7d90db9 0x1f6c38047138fb2) (w 0x1afe3ed86be8e03 0x1c0a374c7dd0dd1 0x1f743b147038fba 0x9563ee82548e93)) (q (w 0x1b1a355c7d70d55 0x1f5c36546c78fae 0x1bae3eb86ea8d97 0x1ada34ac7d70d29) (w 0x1eec34c46b78fae 0x1ace3dd86b28d33 0x1a5a3a5c7950ec9 0x1e5402e46978f2a)))) (q (q (q (w 0x1bbe39c86ee80bb 0x12a003c739000d 0xa401b404b8e72 0xd60148034806f) (w 0xd201bc05f006d 0x8401e403580be 0xee010803a807b 0x2d6201fc021007d)) (q (w 0x5c00a4739804a 0x1d963fd80148ec7 0x523b8c0210029 0x208400a47878ffa) (w 0x1e3640880148f17 0x523cac8050029 0x200400a47999052 0x1f2640480148f77))) (q (q (w 0x523e6c8150029 0x20e400a47cf905a 0x1f4e41a80148fa3 0x523eac80d0029) (w 0x207400a47d79032 0x1f6e41880148fb3 0x268a3eec2431711 0x283419747e382ea)) (q (w 0xa5c0c982790fdf 0x60a410c24b061a 0x82c2d54183840e 0xf4c1a8482d8b46) (w 0xc3414b832e96b3 0x91414e8ad49713 0x1394416805695ab 0x5dc4d44b8f8976)))))))) (q (q (q (q (q (q (q (w 0x60e0b381829723 0x2e4e2d1882d0ba9 0x19525cac0530205 0x16fc5c88b979456) (w 0xeb42c74b9985da 0x2e4a5cdc56b0ae2 0x2e3a5cec34d06d6 0x2ac4664b8f89c6)) (q (w 0x2e444564b9f910a 0x23ac5cc88c09743 0xa5c43d4ba39152 0xa6443b4ba58546) (w 0x24b25d2cba5112a 0x18642d1498f931e 0xc643334ba78c2e 0x16fc2da893c9753))) (q (q (w 0x2eb629b854e9757 0x2a225d7ca491189 0x16d42a74bb185ce 0x25025dacb231767) (w 0x17642cc4bb7975a 0x2eee2da89409773 0xc443334bb7976e 0x2a425d7cbaf177b)) (q (w 0x2dc42d14a918a7a 0x7ac5b885a4977f 0x2f0e0d485709783 0x2f16113822b02d1) (w 0xb225e3c5b511a5 0x17425e4c8e7061a 0x92c13c4bcb83d6 0x247c27a8912979b)))) (q (q (q (w 0xb8c56a4bcf9266 0x280e1888a0315ab 0x112a5e8c5351229 0x1c3a94bd386c6) (w 0x2f56017840d0712 0x91431a872315a9 0x2f663a387f097af 0x1fc45de4bdb9752)) (q (w 0x1b2e36586bc97bb 0x166a102c5b90409 0x297e3a1899314be 0x2b525efc2450e8d) (w 0x8dc4104be18e32 0x2f8e18688d89043 0x8125f2c0f712c5 0x5d4172823303aa))) (q (q (w 0xb9618d896c840b 0x1fda5f3c31904f5 0x1d843564be98d4a 0x10f407a895097d7) (w 0x64c5484bed887e 0x5ce0b9825e97df 0x2e414342e985d2 0x2fce0c8895097e3)) (q (w 0x11f45fac0b908e1 0x21b4427896c97ef 0x2fee21f869497f3 0x1a325fec08d10ed) (w 0x2b525ffc433086a 0x111c2a949e993d2 0xba2600c2630c5e 0x177c49742e9848a))))) (q (q (q (q (w 0x176c4ae4c039256 0x301e2f88568980b 0xe92604c1770aad 0x10bc3894c0b8066) (w 0x303e2178464981b 0x9820f0c1e10b49 0x150c3894a17942e 0x23422945438866)) (q (w 0x3ec38381da9823 0x304e1b085568e0f 0x2ca60ac54303b5 0x112a059c27b0d96) (w 0x1312365c361148a 0x14dc49f4a4581da 0x17c03181b8982f 0x30661b0844e8373))) (q (q (w 0x247254cc7cb1531 0x28c4f24c1b885e 0x1c9c3f8827b0cce 0x24bc2ed892c93cb) (w 0x2a941f4844e983b 0x3ec280808d0876 0x1ab436c87970292 0x1ae44a7869b0dc2)) (q (w 0x4e420b81090466 0x19943338331065e 0x272c4eb873d0592 0x1c643908a130e62) (w 0xa741718311048a 0x1e5e2f2892c8db3 0x213424f86d915a9 0x24cc450886b1046)))) (q (q (q (w 0x1a4e29d86928db3 0xe8260fc5751439 0x22c0694c2186c2 0x22f42ed88be9847) (w 0x309e29b88bc984b 0x291e27e8a471465 0x281a614c41508c5 0x14d45614a0789fa)) (q (w 0x12642bc86509857 0x30be4c2870a985b 0x992618c48917e9 0x270438c4c33811e) (w 0x9924e0c2e903ee 0x1b4c0674c35810e 0x2e40734c378e42 0x16562ca81da9873))) (q (q (w 0x195261dc5e51271 0x9144e04c3d9296 0x136c34c87909383 0x98438e8734987f) (w 0x30fc08681150592 0x2b9432a83ed1382 0x1aea620c24505da 0x282c085806b0272)) (q (w 0x272c13082c90cce 0x1f943ef871d0e62 0x213412282ed1882 0xc4414e886b1046) (w 0x24cc36c849f1142 0x1b664d786668d77 0xb2433384a515c9 0x1c8c39889cb0fd6)))))) (q (q (q (q (q (w 0x247c1888b910e32 0x228435d824505da 0x1aee49988a1053a 0x31064a785c70d5d) (w 0x310e3f889f513f5 0xbbc622c5c90ca9 0x2f9e1258be6988f 0x253a3f1c5c90fc5)) (q (w 0x7dc163431b8636 0x22e2624c2ef0caa 0x74c2d246bb8d76 0x9141758a789897) (w 0x31361f686ae94f3 0x2d9612282eb16c9 0x313e08e8079013d 0x15c2628c1a70509))) (q (q (w 0x1acc3724c53835a 0x31562ed892e8dcb 0xdba62bc31912f5 0x131a62cc34b074e) (w 0x14d43894c5b8206 0x28762bc8a1c98bb 0x286262fc42f08c5 0x1dfc3aa4c6185da)) (q (w 0x31964fa89e498c7 0x28ca633c43908c5 0x1eb62f5837f0f5a 0x1fc2515ca2b04c1) (w 0x31a617687e18fc2 0x30d60bb8c350d25 0x1f8617687e10ccd 0x1652635c71d04c1)))) (q (q (q (w 0x1b940a4459582c6 0x319e1bc8c668dcb 0xe7a636c4310895 0x31be2318c6398c6) (w 0x31c61a683f106dd 0x15062a081910abd 0x268a639c1931799 0x2a4e51185bf1526)) (q (w 0x171617785c50ca9 0x118a63ac2f10cad 0x255a63bc55d0c5e 0xbac6194c7988fe) (w 0x13344b14c33848a 0x12e425980f701e6 0x1336025876e8973 0x14f43a34c7b883e))) (q (q (w 0x31fe2ed866498fb 0x3206017802b08cd 0x2a120dcc1770371 0x18c3094c8386c2) (w 0x25f43854c8580ca 0x32265188aa8990f 0x27442274a85950a 0x2bee0bb8afa9917)) (q (w 0x1402646c34f0725 0x23460c45018d86 0x1c7c4be8afa8d87 0x323e0198c209833) (w 0x1c52533c29f14cd 0x1cdc3f54c9193ae 0x1f7c3a184b29927 0xb1c2c98664992b))))) (q (q (q (q (w 0x250c15f8ba28b27 0x150c2a289769747 0x134c26a896c92ef 0x13ec27c8ae50b8a) (w 0x2e8e14e8ba2992f 0x1ffa64cc4fd1235 0x6413789bf186e 0x18dc48540198036)) (q (w 0x1cd43f9859284df 0x282c09c894e8b27 0x1c6439889cb0592 0x13644e086af1722) (w 0x914572865509ae 0x1c2460a49bf85da 0x4e435e805d0d2a 0xb24505816d010e))) (q (q (w 0x26a413082e9058e 0x1f7c38e87311396 0xbb412289bf0fca 0x20bc429826f053a) (w 0x5b6501831110e2 0x30fa174c78308cd 0xb242e189bf821a 0x2b9432a85c5192e)) (q (w 0xbb412289f50e66 0x305661a894e9383 0x1f7a61ac29d1731 0x30d40b649dd93ba) (w 0xdf457c416d9746 0x7cc0ed4af98bc6 0xa7c0494ba382ae 0x994035810b186f)))) (q (q (q (w 0x1b243848ba31352 0xb2409c86b300ba 0x1f7c38e8731058e 0x282c2ed8c610fca) (w 0x1f844e087f10cca 0x200c42d82ed048a 0x1a4c38947e1907a 0x30cc04380fb0862)) (q (w 0x1b6c3848ba304ca 0x4e4359805d129e 0x1c7439882c70592 0x176c63087e50fbe) (w 0x31a433386651416 0x216c17682450fc2 0x229c188883d1006 0x10c425a47e182da))) (q (q (w 0x27062f8856a9007 0x25aa619c4f91465 0xd5c4b1496b8a7a 0x15442a985c70b92) (w 0x2240408631048e 0x1c743cf826704be 0x982634c2f7053e 0x73264bc0810492)) (q (w 0x253a64dc1a5055a 0x113264ec413027e 0xbb4267826113a2 0x45c0fd86ae93a3) (w 0x19943298655193a 0x1e6c4be89cb0fce 0x183c20e839d0a9e 0x177c29a85bf0c1a))))))) (q (q (q (q (q (q (w 0x11dc237439d805e 0x1f143cf8a7110ca 0x327e642886b10ce 0x45c64ec6af1939) (w 0x195433281ff06be 0x268c2a78a2d0ca6 0x1f043cf89f51396 0x14d42df87c50f86)) (q (w 0x19523e0c02f0bbe 0x272c3f386650652 0xe74516879b12fa 0x177c2df87c10c1e) (w 0xddc2ef84f1193e 0x2e042a7439d8702 0x1fcc3fa879f0f8e 0x14d42df839d0cc6))) (q (q (w 0x25640bd439d8bbe 0xfa408b86b50dda 0x195464281ff02aa 0x28b45118a930ca6) (w 0x27d43e389a30a9e 0x1fc43fa879f158a 0x177c29a85bf0fe6 0x104c1f1841e8ddb)) (q (w 0x194c1f2841e8f83 0x1f042a7897d0fce 0x321430686b90ed2 0x199409f85350b7e) (w 0x198c209839d005e 0x32723e0c5df0dda 0xaa41424a93805e 0x9cc12c885f10ba)))) (q (q (q (w 0x10d4139c71310e6 0xc2c3a6869106ca 0xd961f4818d02aa 0x1d3c1c3846104e5) (w 0x45c0ff8a9306ca 0x195419d818d07d2 0x153c5168a230ca6 0x1e7c56289f51346)) (q (w 0x104c3e087c50f86 0x14d42df802f073a 0x1bb4332830b0cc6 0xca430742738bbe) (w 0x2b144fa87c50caa 0x1994139855d0f52 0x16fc29a85df0dda 0x14ec123874684e7))) (q (q (w 0xd9617e8c448677 0x325c1cec17112c1 0x118617b829f04ce 0x1bb629d82470e25) (w 0x132409583f300ad 0x321c2a7474d898a 0x1f060a685328e9f 0x15443e2c63104bd)) (q (w 0x31ea4b0c79f0e3a 0x194c17d82f907ca 0x321c57d43e58caa 0x1e743e14a238a6e) (w 0x176c2a78a939562 0x2c2c4ac4b818a6e 0x2582585c3150486 0x311617b829d02ee))))) (q (q (q (q (w 0x20820aec15d03b1 0xbdc5904c7b85ce 0x82416f4c858486 0x5dc455420985b2) (w 0x25e64bc8726990f 0x1c4a64ec7470e4d 0x1e7c2a74c9f886e 0x14ca651c7e51943)) (q (w 0xd2c1cc4ca5884e 0x32a621383bc994f 0x10bc046877b089d 0x32b607f84c69957) (w 0x32be1868c9d04f5 0x32c61c1838512a1 0x9fa659c57f077d 0x1cbc0db80d10656))) (q (q (w 0x1e143c486fd0daa 0x2ac1c0803314fe 0x2c0c2b0432b8326 0x174a65ac4670f13) (w 0x2a8a65bc05300a2 0x1f2c3ef4aa382f2 0xd8c1ad89629973 0x205265ec08f1977)) (q (w 0x15fc3cc87951856 0x2c00485730b02 0x2a45f94c2b801a 0x15e41c94bf38ac2) (w 0x33062fe8672997f 0x2922661c1770f29 0x1cfc1974cc589ea 0x331e0bb823712c2)))) (q (q (q (w 0x10bc0468aab1565 0x33261b08caa9557 0x29fa665c2730f31 0x2e22666c7150e2e) (w 0x1a7c39f4b89846e 0x333e3f286548d3f 0x32aa5cbcb9704c1 0x14ec4b14cd185ee)) (q (w 0x2f45084cd38a72 0x332e66587da99ab 0x30e601180211871 0x1e5266bcc450f29) (w 0x15cc2c08799156a 0x2ad6006800b0012 0x2694131862f1915 0x742645c17706c2))) (q (q (w 0x8401281cd043a 0x14e429d868c99b3 0x8c420c8af499b7 0x6dc1d2855f0b5a) (w 0x1bf43ad89850a9e 0x2f34393872b0f3a 0x15a20dbc5350326 0x28c5874af58bf2)) (q (w 0x8407580e70286 0x151c2254b0f8046 0x307a2a3c7750e8e 0x151c3294cdd8be2) (w 0xc5413c454793ea 0x33860f485a499bf 0x1852671c2e70ca9 0x2be2672c2310832)))))) (q (q (q (q (q (w 0x44c5524af989fa 0x43c5524ce7822e 0x339e67383310222 0x29fa4e8c08d13a1) (w 0x10c44e84ce98702 0x33ae19e83c893a3 0x1c4c58c4ced8822 0x33be26b86529633)) (q (w 0x20743dd8cc91029 0x2424084970926 0xefa664c00d0016 0x9c010842708fe) (w 0x9ec09e866699e3 0x17a435c4cf3863a 0x33de111856a99eb 0x9f267cc5db1339))) (q (q (w 0x332a367c0cf0d9e 0x2c004857f0af2 0x15fc6784ccb801a 0x114c3e68ae71062) (w 0x1f94006800b0012 0x984390871d13ae 0x20341218291011a 0x33543c54ae785ee)) (q (w 0x18dc40c8ae7099e 0x3400580090902 0x19fc2964ae7818a 0xc5426581431072) (w 0x1b4c13d8a73019a 0x1c64390895f13ae 0x3324555826109e2 0x18dc40c82f7011a)))) (q (q (q (w 0x207405582430522 0x29ca066c80d15ce 0x29a23bdc08d0ef6 0x98438e8ae78fca) (w 0x336066882499ab 0x1f4a678c53d0e29 0x340058009019a 0x199c5058500819b)) (q (w 0x33f61ad869499f7 0x33fe013802308b9 0x8400480c301cd 0xadc6614d018046) (w 0x2441a8a2f04be 0x90c148800d0016 0x33fc26582f7101a 0x334400845f1a02))) (q (q (w 0x28be0668801091e 0x330e22f80090185 0x29de148830d14ed 0xdf627e837d08c5) (w 0x9ea67fc6810ce1 0x90c1488313015e 0x2c00487d29a07 0xbdc1974d05801a)) (q (w 0x13d436c8a689a0f 0x6c46834d09899e 0x1a9412f82791a17 0x1fcc3fb871d0e52) (w 0xbdc18a82430522 0x27d44ad85ec9a1b 0xcc439f873d0a86 0x2b407286910286))))) (q (q (q (q (w 0x8400b827b1986 0xbdc12182910046 0x1743de894f0cca 0xc546868a0b1672) (w 0x64c0c787fd0ff6 0x340415b8795101a 0x24066880108be 0x1d1a0c7c00d0016)) (q (w 0x5c3938a13182a 0x150e3fe87fb05ee 0x2ce42a1818f04f1 0xa4418a8d0d1416) (w 0x2064217880d0486 0x340415b8795145e 0x2004682845f092e 0x340058009019a))) (q (q (w 0x150e17b869e831f 0xcc40a180c301c9 0xa4401180210a86 0xadc3ca880d0486) (w 0x200422f84971a02 0x340058009019a 0x4122a1c2f71a0a 0x1e3433a82d90a0e)) (q (w 0x2c004830b061a 0x150c406804d001a 0x95c027804d0612 0x34140c788390cfe) (w 0x7a419182de831f 0x1a7e37981988a87 0xfb4088813312d9 0xcc43338a0b0402)))) (q (q (q (w 0x1fcc4ac8a6904be 0x1ca44fa8a130e7e 0x1ff43fd80170e4e 0x1a405947bd85ee) (w 0x272c1308a0b19e6 0xcc439f873b0e3a 0x9ec05180e50286 0x8c01083150f7a)) (q (w 0x90c14887fd0ff6 0x63c3ec8483101a 0x3417b80cd1002 0x1cf2059c0090016) (w 0x1e2c19884cf0d3a 0x278450881431032 0x34005800901ca 0xbdc24180230042))) (q (q (w 0x14b433f87d28d3b 0x28c06b8b0d0996 0x2cc41c85090d3a 0x63c3ec8483161e) (w 0x3417b80cd1002 0x90c14880090016 0x89c33d40cd901a 0xc343c6869d85ae)) (q (w 0x3400580090616 0x1f6428480cd101a 0x24006800b031e 0x95c18480b31072) (w 0x1572027c04f009a 0x7a416f40b38826 0x63e2bb856a819b 0x20923c5c14f01c9))))))))) (q (q (q (q (q (q (q (q (w 0x7cc4b1404f809e 0x1ef60d1856e8f1b 0x7e617981f904bd 0x5ca406c32305ad) (w 0x18e4404417385e6 0x133c226404f809e 0x133c32b4a2f8862 0x30561ad844a961f)) (q (w 0x132c20c814314e9 0x2ab460580d1181e 0x1dd43ad86d30e2e 0xcc393872b0e5a) (w 0x330e1aa896294eb 0x1082679c06912c5 0xe94680c3a1080e 0x93c21a8746874b))) (q (q (w 0x2402787d29a1f 0x97a027c00d0016 0x2072688c15f02aa 0x1cf2689c0a308ce) (w 0x345e32a8d1593ea 0xc8433d4d19865e 0x2e42418a109a37 0x19ec30b86749a3b)) (q (w 0x4c409986669a3f 0x348621784668263 0x1f6405c848308e5 0x2c00483770702) (w 0x326a691c04f001a 0x840128c9b8af6 0xa3c66c4d25809e 0x349e0d0828499b3)))) (q (q (q (w 0x38c0738497029d 0xe0465a42838506 0x2e40c6881d085e 0x13c14382850146) (w 0x87c0e34d298a6a 0xa0c01080251a57 0x13c02680230042 0x1362c287cc804b)) (q (w 0x1e640128cd91a52 0xa7c40288011a4a 0x20d431c87c9053a 0x2c004800d051e) (w 0x13c2448c38804b 0x1f5c31b87d28507 0x2c00480251873 0x13d43334025801a))) (q (q (w 0x34a618b896c99b3 0x3412696c3210ce5 0x8ac1424d058c6e 0x34be02783210ce6) (w 0x1e7c3cc8a710099 0x256c40287e51a4a 0x194461587db1732 0x34bc40882451992)) (q (w 0x18e43e482f70cfe 0x1360058009001a 0x1f94408cd2519ad 0x9cc2df895b1052) (w 0x335e006800b0012 0xa0c0738d231a25 0x275c227808d1002 0x1e8c31987990efe))))) (q (q (q (q (w 0x2ad461585730f36 0x843288cd71062 0x18e43e482f70046 0xd840058009001a) (w 0xde4210839e8047 0x136402584610ede 0x29a44ad836509ae 0x1d6c39187e506fa)) (q (w 0x1de43be87770efe 0x2074046844f0ee6 0x125c24086330f76 0x5c1b080231992) (w 0x1f2417b87fd0ff6 0x2c004800d0c72 0x2064412804d1072 0x1942011c0251a0a))) (q (q (w 0x8c3e684931996 0x20e4006800b0012 0x341440c8825009a 0x335c3ed4023804a) (w 0x13441c80230d06 0x1f246828819004a 0x2c004800d0c72 0x28542104023904a)) (q (w 0xa0e27a8464809b 0x20921bcc18d0399 0x8c3e94461884e 0x8e006800b0012) (w 0x5c12482470d19 0x14e42a947fb8ff6 0x1794332481986ae 0x322c31889a4903b)))) (q (q (q (w 0x10dc141483982ee 0x2ad627e8a328507 0x1fee1ad87fb0d59 0x2c82615c2a90fa5) (w 0x2022664c2e3048a 0x109c65948099856 0x16fc3e688311857 0x1c7c4be8acf134a)) (q (w 0x2432482f704ce 0x9c010800d0016 0x323a665c1770a6a 0xabc3e94c8f8702) (w 0x3d4187814099af 0x1eec0468cca8283 0x20d415482af0f92 0x1e540118025009e))) (q (q (w 0x30e4006800b0012 0x2094006800b0012 0xbcc0bc82668f77 0x332e15687d29873) (w 0x3400580090f76 0x8a3ddc023009e 0x2c004804f1996 0x20164028ccb801a)) (q (w 0x113c3fdc3630ff5 0x98c133863305ea 0x1ff400b87751426 0xe3c24283ba9a0b) (w 0xeee2bc80270042 0x184c0d985d70d41 0x1eec4148025046e 0x118441841b382ee)))))) (q (q (q (q (q (w 0x841df84190366 0x34143e186f9004e 0x2c1b087cd0af2 0x6bc15e800d0012) (w 0x20a40118257018a 0x9440281770f76 0x124c4124461811a 0x241b087cd08c2)) (q (w 0x6bc15e800d0016 0x20140118257018a 0x25f4645881488c3 0x98c3ec871f0776) (w 0x2c0048633085e 0x20e21ddc177001a 0x113a350c36113aa 0x6bc15e83bb08c2))) (q (q (w 0x20140118257018a 0x943dd8829011a 0xbd43fd855288c3 0x1c8c13182670c62) (w 0x11843bc877d12fa 0x1ff400b880502ee 0x1f6a00bc08d004a 0xefc20c84270366)) (q (w 0x20943e684930af2 0x1e5415e83bb0d42 0x1c7c3e386fd1996 0x2c00480171872) (w 0x940138021001a 0x3143dd88290046 0xaf200bc08d04ae 0x15dc51040218c6e)))) (q (q (q (w 0x1f3c2f88021004b 0x242df85b51062 0x86027800d0016 0x2c00488111069) (w 0x20a412b8021001a 0x2562013c0230f76 0x8c01080270fca 0x31412b87bb1052)) (q (w 0x3400580170fae 0xbe432a40178012 0x5c40440218b92 0x2c0048023009e) (w 0x34046054017801a 0x6ce3b580278066 0x2002131c5ff19c1 0x24011801719ae))) (q (q (w 0x26027800d0016 0x2e15685810ca1 0x10bc006c08d0d41 0x5d40b78962802f) (w 0x119c20984648047 0xd8c1ad839c809f 0xeee17b865c85eb 0x198a230c5fd0ae1)) (q (w 0xffc1b7465d89ea 0x1eee1498c848dfb 0x1fee095812105b5 0x15a3fec00912e1) (w 0x245b840578012 0x174600485d09003 0x2e3a00ac0090029 0x245df48058012))))) (q (q (q (q (w 0x20460048bca9013 0x1d3240ac0091781 0x31cc46f40098012 0x2084457474d922a) (w 0x224c45d88ad117e 0x64c0558888904b 0x20a63a6827904f6 0x20c6121829104f1)) (q (w 0x5241ac5490f89 0x742ab4971871a 0x4c44a749d5803e 0x165c3894b719416) (w 0x1f9425a84b3058a 0x2a3a2cbc7df0e86 0x68c2b54a8f8b8e 0x14a25dfc577171f))) (q (q (w 0x154a5e0c4270916 0x2f2e3cf871d0f8a 0x2fea605c11b0205 0x4ac02b4bfb887a) (w 0x1dfc63b4c738802 0x10ec5f94c77934e 0x11a42f5862f0872 0x269c3bf8c7708c6)) (q (w 0x170c17886ac97e7 0x1742642c6530cae 0x167e2cf821512de 0x15a4b7c69b0f7d) (w 0x16a2181c3010606 0x16bc2cc4c8b83d6 0x5dc52e8ad49997 0xef465383be94bb)))) (q (q (q (w 0x3a403b80c2994f 0x2f6466c4cd781d6 0x1c9c4bd4d01886e 0x1e743c04d058e8e) (w 0xd84231854f1a27 0x1f9c4ac4d238702 0x4042634d2592fa 0x34c668a83309a5f)) (q (w 0x34ce4be87e712b5 0x194a69acac50ab9 0x16fc5324d37899e 0x34ee2da85509a73) (w 0xcc269ec10105b9 0x6f41434d3f828a 0x7f419741bd851a 0x28ee0468a3a9a83))) (q (q (w 0x2a726a1c2a11955 0xf4c2614d45811a 0x352618a897a9a8f 0x352e20484170c19) (w 0x281a6a6c2f9065d 0x30a2503c77f1396 0x13fc2324c29882e 0x2341334d4f8152)) (q (w 0x354e62287e49aa3 0x25e46a44d5592b2 0xa6404682f70486 0xf042d685a29aaf) (w 0x29226acc4b30ca6 0xd742254d5b9a1a 0x136432b435d89ae 0x11926afc2fb1abb))))))) (q (q (q (q (q (q (w 0x29b26b0c6670276 0x9826b1c43709ea 0x128c2cc4d658486 0x35a61a783949acf) (w 0x2e0e2ed8b831561 0x14d40c987ab0abd 0xabc05f47ab862a 0x6ac0c581689ad7)) (q (w 0x35be18b86669adb 0x15a26b8c2f90d5d 0xd2c1b94d738af2 0x35de56c86649aeb) (w 0x9f25bec24316f9 0x1d1c3c046f78dee 0x2a0654081969af3 0x15422f7c96f0bdd))) (q (q (w 0x9f24b7c53b02aa 0x16141df427d8486 0x35f611c83369af7 0xa126bfc5bf0f75) (w 0x59c0c24d81833a 0x30244e68b1a9b07 0x2c526c2c29302ee 0xbdc5cb4d87885e)) (q (w 0x362e18a88309b13 0x29226c6c2ed0ca9 0xb9c5c4499f933e 0x23414a82609713) (w 0x36461768b969b1f 0x364e05c82a70511 0x24a6cac3210509 0x365e12f82670492)))) (q (q (q (w 0xe7a6ccc7751559 0xa445684d9b8eba 0x2f326cec2f715a3 0x1b543be4d9f8632) (w 0x22a40d289388dab 0x368e03d80be9b43 0x226c46e8c351215 0x1ec05e4da58c6e)) (q (w 0x16560fb85949b4f 0x2a5a5dfc5f9177d 0xd045ea4a978a7a 0x5ce14e817297ab) (w 0x332a664c29d1991 0x209c5fc4ccb8a6e 0x2aae14a8aaa97f3 0x2742585c2911615))) (q (q (w 0x197c35d49d1848a 0x1f8612b87e09b53 0xcaa658c02f1961 0x7417a432b852e) (w 0x8e00e802285eb 0x12e2663c29d198d 0x16e455144b98862 0x2a8e2c88bb48b73)) (q (w 0x3522555c2431555 0x16bc5c04bb58532 0x5b60d7816c9703 0x24626a4c0ed05bd) (w 0x16d42df89170be6 0x36b601c81ce9b57 0xbdc2df829d1641 0x19c26d7c919113a))))) (q (q (q (q (w 0x8b43384db18cfe 0x73a6dac5091b67 0x36d45b44db7843e 0x25ea6dcc67f1b6b) (w 0x318c536497992f2 0x36ee300867298c7 0x49c1844dbd864a 0x17426dfc1e3024f)) (q (w 0xe40734dc183d2 0x370e0a781510246 0x13ba6e2cc2f15a5 0x1324261812107fa) (w 0xfbc2164dc7860e 0x4841fc84ee87df 0x10b61f784c90986 0xc8c6e4c1e505ad))) (q (q (w 0x2c0447c47718ee2 0x1f945628ad30aba 0x34e2580c8b10776 0x2c04482853506c2) (w 0x24bc49585bf0a6a 0x2c061bb86370c72 0x2c041df838b0ee1 0x2e1c27781030802)) (q (w 0x130c03d81210996 0x18e46e3842d0992 0x1dc6238863f0c6e 0x2f4580c32518a1) (w 0x133c48f4c51802a 0x289c4954dcb920a 0x373629a854e944f 0xc9445e8b0d11a5)))) (q (q (q (w 0x175c33d85a30616 0x24ac29a855d15a6 0x18dc6e58639125e 0x11c4586c0a3158a) (w 0x372c32987e506ee 0x16aa6e7c7710c6e 0x180433d8dd1844a 0x22ec53888b09ba7)) (q (w 0x173a6eac8bf1166 0x2c326e7cdcf1ba6 0x22fa586c4710b5a 0x374e32985bf14d2) (w 0x19ec6ebc2250b49 0x37642eb8a269bb3 0xd3c1ec83d507ea 0x1f94562846f06ee))) (q (q (w 0x373a1eccdcb1ba6 0x374c3f283d9161a 0x372c23783770c72 0x36cc33a43d98c6e) (w 0x2c3603d8102944f 0xfcc18484c505ae 0x89c1eb805300aa 0x16fc4744dcf8c02)) (q (w 0x18e43358dce9ba7 0x289c1ec8771069e 0x13ba335c46f08e2 0x6241f98dcf80a2) (w 0x369c00781c9098a 0x18dc31c8c510076 0x11c451386430c7e 0xf5a628c46f069e)))))) (q (q (q (q (q (w 0x62c02a82151bb2 0x2dc01c801502d2 0xc94112821f18a2 0xefc335867b0452) (w 0x10b43b88d69069e 0x289c31f83d91b8e 0x18dc31c846f08e2 0x19ae090810287b3)) (q (w 0x20923b8c4c90986 0x2252412c8af05ce 0x2252628c291053a 0x5dc44b4ba19742) (w 0x23946bf88c49bb3 0x194a6edc8e9112e 0xa445454ddd9972 0x37864ab83d89bbf))) (q (q (w 0x22b26f1c3f307ad 0xed26f2c8af0496 0x29826f3c57f0926 0xe0458e4de9885e) (w 0xe4a6f6c3611bd7 0x14dc5d94def87a6 0x2a8c2fa88bc9767 0x15fc21383b506a6)) (q (w 0xddc1c088b10926 0x1fcc3cf8ac50aba 0x175c13988bf0cc6 0x37c631c88bb0a6a) (w 0x297c25a8d49115d 0x22f457987df0e86 0x89c30084cf0b7e 0x19bc2fd88b7117e)))) (q (q (q (w 0x14d46f888c30a0e 0x2174403883f1176 0x18dc31c88b3085e 0x22ba52fc5d709e2) (w 0x1c4c6a4c2d70582 0x33e432a853705c2 0x17fc45f8bab117a 0x1ed4113822d0bf2)) (q (w 0x198c3f987f113ea 0x175c52f86031186 0x18dc31c88b3085e 0x8a416b4a5f89e2) (w 0xb042bc88af0ad6 0x33e445882e103a6 0x27d43da8c830caa 0x1fcc3f8879f0e26))) (q (q (w 0x18dc45985371552 0x33e631c85bf09e2 0x7a46f8cce3115d 0x6a40b44df38c72) (w 0x130416e8df09beb 0x19541708df30b56 0x37ce31c88bf0b7e 0x37de6e08bbd115d)) (q (w 0x1f7c4e586670616 0x37ce31c84f11be6 0xf6c3a48c150795 0xf0409b8b93129e) (w 0x198c25984b50bc6 0x1ddc4e587430cce 0x133c32987e50fbe 0x33e445e8df3116e))))) (q (q (q (q (w 0x217441f88bf0b7e 0x13c431b88b3085e 0x31ba67cc63914be 0x106421388b106c2) (w 0x15a41bb821d0c56 0x33e434185730ad6 0x18dc31c88b3085e 0x318a637ca5f09e2)) (q (w 0x109c45883610702 0x22c2631c42f0832 0x18a42bf85ad1a46 0x33e629a842f0c56) (w 0x22f4691c5e50f55 0x187414285a5115a 0x87410d821f0c8e 0x9cc45f823f1126))) (q (q (w 0x27d46714df38c72 0xb5c3f888af1bf3 0x32dc2f283090cc6 0x37ee2d68639117a) (w 0x338c6fec9af1779 0x3704700c8af1bff 0x37cc31185ad1bf6 0x22fc10f821b047a)) (q (w 0x318c67c863904e6 0x22ec13988bf0d06 0x18e431b88b318de 0x16aa631ca5f09e2) (w 0x14dc25988bd0782 0x1f943ef87130e86 0x22bc45689fb0496 0xc8c1128325099e)))) (q (q (q (w 0x19fc2838673116e 0x13c452f8c631186 0x18dc31c88b3085e 0x16b42d288bc94bf) (w 0x1fc44fa865314d6 0x18e418582250cce 0x37044fd88ae98c7 0x22cc2678a6b117a)) (q (w 0x3772637c6370c72 0x16b416280f70d26 0x20fc6e085a3115e 0x18e445984cf100e) (w 0x33dc16f42c58c6e 0x22fc45d88af0ae6 0x22f42ed85e50b2e 0x3b409b894f058a))) (q (q (w 0x12cc25a84110782 0x272c3a186670cc6 0x133c6318c6f0fbe 0x217431b88b3107e) (w 0x9d423542c58c72 0x15a40d68377115a 0x22fc45d85730ad6 0x199c3318aa90bca)) (q (w 0x1f943ef87831396 0x14dc2da8a6b1bba 0x18e431b88b3085e 0x104631c8df684eb) (w 0x22f46e088af1886 0x9d631c8c6304ea 0xb9c2d68c4b0595 0x37044578ce30622)))))))) (q (q (q (q (q (q (q (w 0x9d426584c501da 0x19c446182c5116e 0x18dc459842f14be 0x1fc439989f50c72) (w 0x15c2cf80148b2f 0xf4c1e880ff0202 0x16942d68df11887 0x1fc44fa8597044a)) (q (w 0x9d426584c50986 0x19c446182c5116e 0x18dc459842f14be 0xc2c20845978c72) (w 0x230c2cb8c638cce 0x165e31c8a5f0ce2 0x22fc45d85730ad5 0x1ed44cc85db0bca))) (q (q (w 0xc2c11486670fe2 0x74c6a44cf78c72 0x1ed4544859d05c2 0x1fcc3f8871313ea) (w 0x33e631c85b50a6e 0xd3c10e83fb07ad 0x22ec2b985690ad6 0x198c55485e5117e)) (q (w 0x165c45e8cf719f2 0x9d426584c30782 0x22cc21782c5116e 0x297c33888c30c6e) (w 0x132c6f442758c72 0x15a408188bb098a 0x85c008834f05ae 0x174c1eb8cb71162)))) (q (q (q (w 0x18ac1fd8625084e 0x18dc4598223043a 0x230c13a84f5116e 0x22f42da8a5f0ce2) (w 0x13646b84cf78c72 0x1f9c3298a8909ae 0x22ec2f289990f72 0x22cc4038cf70ad6)) (q (w 0x217427f894f0c6e 0x230c13a84fd107e 0x22f42da8a5f0ce2 0x2c7267bc3c10c72) (w 0xd841c08d498bca 0x15fc2b988b11176 0x230c31b88b319ee 0x22f42da8a5f0ce2))) (q (q (w 0x7ec3084cf78c72 0x135c26c841f0d5e 0x1f0c64186531512 0x1ee43da879f0fce) (w 0x22fc2ed89990f6e 0x18dc45983c119ee 0x1ae43b4894f100e 0x13f442e883f09fe)) (q (w 0x297c33888c304ea 0x18e445e85b51172 0x58416181d883f7 0x1a4213ac59b0cca) (w 0x94c1288cf7982a 0x37c62178807107e 0x18e4459806d1549 0x5642a84aa58c6e))))) (q (q (q (q (w 0x37c43cf8aa504aa 0x377453587e50eee 0x22cc29b85b5085e 0x33da12ac6390c6e) (w 0x20fc12a824f049a 0x22cc2178ddd100e 0x1ddc29b85b50c6e 0x95631c8a6b0fca)) (q (w 0x13fc333813b08d5 0x4ec12a894e8277 0x20fc53587e50f06 0x18dc459842f10ba) (w 0x15cc2b483770bd2 0x179445d85db117e 0x18e452f86711186 0x108c249852884ab))) (q (q (w 0x130c1a783d70726 0x95426584cf116e 0x22fc45d85730ad2 0x18dc45985db0bca) (w 0x19c446188bd08be 0x7ea211c63914be 0x19c446186650616 0x133c45b84c30b22)) (q (w 0x297c31c86371166 0x7ee2c884230996 0x7bc02b425584aa 0x138426f82750847) (w 0x22dc4a784c30e06 0x13f427a84ff0782 0x1ee412a86631332 0x7ec5358ddd0fce)))) (q (q (q (w 0x22cc217885d107e 0x297c33888c30c6e 0x7ee31c85b50a6e 0x7d4356870103b1) (w 0xf042ce81610582 0x133c26c88b70986 0x194c54484cb09ae 0x1fc438989f50f6a)) (q (w 0x14dc2da81fb0fe6 0x22cc217885d100e 0x7d631c8a5f0c6e 0x22ca0fdc16103b5) (w 0x1e7c31b86391302 0x2f1410982d684ab 0x79c62185a5045a 0xf441e980570f92))) (q (q (w 0xb5a13ac10101fe 0xca430849818612 0x199455484fd07ca 0x2a244588a1d116a) (w 0x1f9c3fa87c31906 0x1edc3dc87b50f3e 0x217440386371166 0xca631c85db0b6a)) (q (w 0x132c26784c3116d 0xf9631c86371166 0x224c18a8a211159 0x176c2da86651562) (w 0x22e2552c63f0c72 0x287445a8aa503ea 0x272c4be8c831162 0x29ac3f387df0f8e)))))) (q (q (q (q (q (w 0xca44cc83c107ca 0x18e431b88b30bb6 0x19c433f88b88653 0xca467bc8c3154b) (w 0x8a42b543298c72 0x22dc28288b49be3 0x37ce45c84cf14be 0x22c46fbc3611a72)) (q (w 0x14dc31b88b30af2 0x37dc4594dfb8c72 0x37de31c85370c6e 0x287445a8a5f1171) (w 0xca431c8df71162 0x36e452f88b48653 0x230c701c8b90c72 0xca431c88bb04e6))) (q (q (w 0x22ec13988c3154a 0x3782194c6390652 0x18e445c4aa5890a 0x15e4115856c9bc3) (w 0x164419486070c0a 0x137c21181d89c0b 0xb7c2618703023e 0x22bc45b894f05ae)) (q (w 0x58416184f509fa 0x1994331813b0782 0x1ee44e58999133a 0x1f943f387df0f06) (w 0x217441f8a6b1bba 0xca42eb85b50a6e 0x18e4459842f1bc2 0x35c44a742c38c6e)))) (q (q (q (w 0x1f9c09f84fd1512 0x33e43dc86650cc6 0x13641f283c11332 0x89c11682c309ae) (w 0x22d42178e0506ee 0x22cc41f849312ae 0x175c42e88070c6e 0xca430386051bc2)) (q (w 0xb0e31c88c30b22 0xf94211c3c11331 0x320c3cd8d391326 0x22cc16188b106c2) (w 0x175c31c85370c6e 0x8b433a42c38652 0xca46f082c30cfe 0x255e31c8e028587))) (q (q (w 0x297c2884cf98586 0x15b4458838f116a 0x18146fd822b1bee 0x181c19482c319f2) (w 0x29aa161c5910c72 0x37cc459432995ae 0xca267cc6390c6e 0x35c667c84f10bae)) (q (w 0xca26f9c1ad0ad5 0x22ba6fbccf909e2 0xe4435d87c9146a 0x143e31c85110a1e) (w 0x141445b84310589 0x88c2878a5f116a 0x15a46f88bbf14b2 0x179445d85730ad6))))) (q (q (q (q (w 0x22cc2788d711bee 0x230c16188bf0c6e 0x366c3d142c58c72 0xd843d9854f0832) (w 0x307c2b588b1043a 0x14dc31b88b30ae6 0x18e416188bf0b6a 0xd8458e450f86ee)) (q (w 0x188c11e8a54963b 0x109c294857f0c56 0x22ec2f28b1d1162 0x120423783770a1e) (w 0x18dc45981f5116a 0xb1446185b50b22 0x18e416188bf0d06 0x22bc4e58afe83eb))) (q (q (w 0x85c53582d70fbe 0x14a431684cb14aa 0x16442bf84270926 0x22fc34182c51186) (w 0x11ba287c6390586 0xe0445a8a558902 0x143c4588b1d06ee 0x89c11685f91176)) (q (w 0x22cc0fa85d70442 0xb0c45f85b50c6e 0x18e445c82c50c72 0xb163bb8c6c83eb) (w 0x143e57f89af19c5 0x1a0c4f14d71915e 0x366e2fd899093c7 0x18e416188bf03ea)))) (q (q (q (w 0x7d631c81f51c06 0x37c2161c649039d 0x375c45e4df78ae6 0x3e26fdc63903ea) (w 0x272c6314e0380e6 0x7d445e86530fbe 0x255c4618cf909e2 0x27d46374c638c72)) (q (w 0x104428287f1116e 0x7d445e8a5f116a 0x37ec4ab88c309e2 0x104631c8c630b5a) (w 0x160431286430391 0x7a445784110d76 0x22fc4ab82230436 0x16b42d287390b7e))) (q (q (w 0x18e40fa88bd18c6 0x1a9e35387de8823 0x22ec4618273117d 0x17fc30085f512af) (w 0x1a9e353865294bf 0x7d445e8a5f0821 0x1f1c30744118c72 0x31be1568b3c98c7)) (q (w 0x18e40fa8a5f1179 0x22ec1398cf699f3 0x33e467bc6390822 0x22f458388b89bf7) (w 0x37ec31c841103ea 0x33e431f8df0960f 0x16fc4f84e059bf6 0x18e458388c30616))))))) (q (q (q (q (q (q (w 0x15e4215852893e3 0xf44114856b0c8a 0x133c1f288b9116e 0x22cc70289f10996) (w 0x18e40fa88bd0c6e 0x37ec67c86070822 0x191431f852893e3 0x14ac03d8c0a960f)) (q (w 0x15a41c984811422 0x302e262842b160e 0x22dc26282751c01 0x22cc26584cf07ca) (w 0x16fc0fa88bd0c6e 0x10444f8867b1186 0x2c524f8c63919f2 0x38061b08d390c5e))) (q (q (w 0x37ec4f88a1d1162 0x33e431c86371166 0x15e44e785689c0b 0x22d42178d871162) (w 0x194c3f287831c0a 0x22cc67c8dfb13e2 0x273e31c85bf0c6e 0x27c618c824b0501)) (q (w 0x22e42088cf91b61 0x10643064dfb8c72 0x1f1c2b483b50bae 0xd4c2df86530fce) (w 0x18e413988bb0af2 0x22bc1288ddc9c0b 0x8a46e086910d26 0x2174403883f129e)))) (q (q (q (w 0x1a41ad81f5117a 0xddc2338cf90ad6 0x112c27e84ff1c0a 0x9cc45d85790f06) (w 0x10bc2268dfb1186 0x18dc45987e50eee 0x16fc32988b90926 0x361c4588639139e)) (q (w 0x381631c86371166 0x1a52703c67f144d 0x18c4128825304aa 0x1f7c39882c90d7a) (w 0x338c18882e70fca 0x3b442e8807107e 0x273c27f84fd115e 0x22f41f284c504ea))) (q (q (w 0x132c26788b703ea 0x230c31b88b30822 0x18e42df8e051bf6 0xf441e98c0a84ab) (w 0x133c1f288b9116e 0x22f431b88b30996 0x273e208863903ea 0x18e431b8e011165)) (q (w 0x37ee13a84c49817 0x133c1f289cf116e 0x28744588c0b0996 0x7d445e86371166) (w 0x95445a86070822 0x95667c8cf70c72 0x11bc3298d6907c9 0x22e44be84810fce))))) (q (q (q (q (w 0xd8429a84110a9e 0x22ec45886371166 0x297c2d149cf8c72 0x1044240846f1ad2) (w 0x302e31c81f5117a 0x22e267bc431116d 0x18e44e785ad1816 0x190c10d8624939f)) (q (w 0x169412a88bf0afe 0x18e40fa88bd0b5a 0x38060e486ba9817 0x381632886831171) (w 0x22fc2bf8cf91816 0x302e242863904aa 0xf942648cf71bb9 0x104429a86371166))) (q (q (w 0x1a0c70043e58c72 0xf942d086250c86 0x2ec03d88ad0496 0x88c10d88af0f92) (w 0x1ce467c81e903ce 0x22f412a88bf1472 0x1044238863903ea 0x190e15b8b7a87cb)) (q (w 0x138409281290d76 0x190c4f186ba8e73 0x1ce42628b5b0236 0x381239cc6370c72) (w 0x69c0b4818b055a 0x15fc03d8da7002a 0xf5439c85cd08e2 0x16ac237838b0b96)))) (q (q (q (w 0x12142fa85a51002 0x22fc0fa88bd1472 0x1ce631c841104aa 0x13144f1c4e11171) (w 0x172c1ea88010e72 0xf942fa85ab0b4a 0x1044237838b1816 0x121412a88bf0afe)) (q (w 0x1ce631c81f5117a 0x22bc13a800905b9 0x17342e583d50e72 0x22f42fa85a50b56) (w 0xe2c60583e503ea 0x22fc2bf841108de 0x273c242863904aa 0x1a4213ac6391176))) (q (q (w 0x94412983cd0d82 0x153c3a784d70f46 0xd8421785351bd2 0x41c02b43e58702) (w 0x17242d186ad07a2 0x22bc1f285ad0b8e 0x201c41f81e903be 0x10bc1c08a4710ba)) (q (w 0x9d445a86371166 0x22ec2088a391186 0x22f412a88bf0bea 0x1ce631c88b703ea) (w 0xf942708dfb115d 0x16ac2d285ad1002 0x253c35c87670e72 0x13d427f88b70d36)))))) (q (q (q (q (q (w 0x201c41f85f50b2e 0xe04523868310ba 0x22d431b88b3085e 0x22fc51c88c304ea) (w 0x7d445e841104aa 0x18e445c86391176 0xf960e2803a84eb 0x4944008a5f0c45)) (q (w 0x124c21385290a62 0x1a0c13a88b10afe 0x10440fa88bd1172 0x9d631c8255117e) (w 0x165e2d684190c45 0x15ac39cc2230b49 0x22f452fc5f1139f 0x22fc13a857303ea))) (q (q (w 0x2002605c63904aa 0x22fc0fa88bd13c6 0x1f224f1c63904aa 0x278c26280fd14b2) (w 0x301c208834f07aa 0x172c40082750ae6 0x7d445e8255117e 0x88c4cd44118c72)) (q (w 0x17c42b58c0b0822 0x9d42b981f5117a 0x7d631c8255117e 0x9563f287771559) (w 0xcba13ac1f51181 0x22f2208c2f9046a 0x3fc16e499b8bca 0x301e17388ae93c7)))) (q (q (q (w 0x1e444a784fb09b5 0x45c0ff86990d5e 0x16d45358551151e 0x19ea605c5371512) (w 0x4405f4cf78c06 0xa326fdc39319f3 0x15f44da4e018176 0x38162bd856a936b)) (q (w 0x11a2704c34f07a9 0x2c0e1c08b8d1606 0x382e2d482270b45 0x15a706c4e3098d) (w 0x1a72273c4e709d2 0x48458644e98646 0x383e116856a8d3b 0x14b429883f90855))) (q (q (w 0x384e18a89449c23 0x3856339822b0519 0x1a44357824702e5 0x385e14f8c9682e7) (w 0x41270cc2ab17e1 0x13a411382df023e 0x278428480bb0cf6 0x34ee29b8d3a9c37)) (q (w 0x35e14280d70519 0x138e27284e300ad 0x15a560c2ab1581 0xb5c16c81e301fe) (w 0x387e11386729c3b 0x2bb26a0c2031a81 0x388629b8a890b6a 0x25b2711c3151195))))) (q (q (w 0x187c2964e258786 0x38a630186729c4f 0x1ed438982c10b35 0x15b2160c7f30fe2) (w 0x2b345484e2b8726 0x27345c84acd8bca 0xfb46794e2d95f6 0x7e41308d11022a)) (w 0x9e413d8a6912b2 0x1c7439489f50d4a 0x19943f987f10fee 0x33ce17b82910486)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15089733908562725355524),(4,999919526484476058),(5,9445854494552153841833),(6,25692699261632521009700889),(10,13020446866),(11,26297272851904277854363673),(12,684577933243072517),(16,3113005),(17,188186834760201105790816354310),(18,1085498367583641769),(19,831994842449396930543895257113),(26,145138219417609),(27,145140367032329),(29,11275534473),(30,13423018121),(31,13423149193),(37,15089778950057228369924),(38,14094825751615399141452),(39,1540278906820091926),(43,13691617436),(46,1824000732051931142),(72,10182836931263069331474),(73,10182981046451145187346),(79,810733705035423890),(80,954862087519248530),(88,193134967733996863837343711238),(89,13208364209366475989071),(102,129205368479898),(107,855784545655726233),(140,130869614444426742494085140),(147,103915929829525),(152,210015244001311),(157,115465033918148490453106719),(160,130869688371029469389119510),(164,1297054836638056472),(174,1342104577746755623),(182,8855247873136459685929),(185,534975057619179537808024170889405196713988),(189,10773132750418941878306),(193,98967523492005),(194,94569275629730),(195,98967322140834),(196,98967590576290),(197,98967590600869),(199,1085498367583527078),(203,1324087979945549858),(204,1324114368224616482),(217,970644126849359521332597170201),(219,348489188809682956153051139841527734673416),(220,1333096279584350225),(222,1049443179064270998),(240,1071986469458256035),(250,2039860),(252,96725429042773705840017453),(253,1342130966495592491),(258,1914088669464338473),(260,104466155413658),(284,1369155862660481064),(298,1715922041402204228),(305,129758144553147),(311,136905304703060),(313,8523751527),(314,1474612),(318,11437233557519181594646),(321,1540300897656692758),(352,948295319537619351837998555195),(353,75264192537638754862809224),(354,1896066026765459524),(370,21103076649220553042591711637287256068),(372,1896063277382287382),(378,210470662604424519479910858758),(385,112162871140533),(386,12685099188),(387,14228742341),(397,118479416146543790858043398),(404,572017632996999260),(405,31133049957880832020783129),(413,229253677752355),(420,128451984265228652957433923),(430,1531270608053706825),(434,25501802541),(439,112163609419970),(440,116561655931074),(441,116561924366530),(442,116561924391109),(444,8560118005452407636007),(446,12618144951404268740681),(451,12027664488512367419458),(452,12027736546106405347394),(462,1541626553982344917482255098626052),(466,101561870416186148748034056),(477,208914457788469),(492,631424684523288057319761051863),(498,101716705083529),(503,131956429430987),(509,9445818464106941358256),(520,1441214007326736429),(527,1513254010252525640),(528,1513271052884099148),(529,199025228628075),(534,8855446083757605028049),(544,123313754401981196552126482),(553,1531274456545697812),(560,1148547113099509926),(572,968391031363518614),(598,2231332483792551053195901590274098),(604,3858156880637452716452745203461301552986243076),(614,12433447803443052937220),(625,121510733455532),(627,123709890928812),(628,140202632249531),(640,28715309017133161539305478),(647,69826371223611),(672,1612349146650714147),(673,140203504656538),(675,1878051627853299762),(713,1039908020416364322709259640882),(714,163834548215851),(715,9445818464106940571729),(719,71637525696214962395234467),(731,195720251088973),(732,195720250826797),(738,208914793062445),(743,16108069098),(744,1071985916682657962),(759,311994441502579288905561014278),(773,3615976216347537866788),(794,237501088940082),(801,75263602169766953224446100),(814,1720444884026613847),(821,121508518387858),(828,1153061708514443454),(838,14351864145614343290884),(839,27985281077),(840,14499438098204019703812),(841,1769969080590188548),(842,14647012050793696116740),(843,14942159955973048942596),(844,14794631044877875544068),(845,1842015130561413126),(846,121508518387863),(847,1787985129843777570),(848,25692699261632521009700884),(849,1677910021),(850,3547457),(851,572016532612939831),(853,3252489),(854,14315015698961427202052),(855,14499483139698522718212),(856,14610163604140780027908),(857,1805986333542449158),(858,14942204997467551956996),(859,119988027662287466500734994),(860,1751943138014003206),(861,1144037462735388731),(862,1783468335405596678),(863,117570176023058208151322642),(864,129660910084843282132140099),(865,12544168821175697711129),(867,3252501),(869,13135613054937746448420),(870,9408956502256828285150),(871,138665908974827849842021269512),(873,3514649),(874,2793753),(875,3186971),(876,209465488687166),(878,127243058445614023782727747),(879,126034132625999394608021571),(882,23575271102717517331824646),(884,3219749),(885,3252517),(886,231452701007907),(887,3350821),(889,3252519),(891,138665908974841367788668502024),(893,3449129),(894,130305551278274),(895,3547433),(896,3186987),(897,3219755),(899,2150158260493919022278032306167826),(901,233103042428978),(905,231453774987314),(906,235302065684530),(907,3514711),(909,210015244632119),(910,3449141),(913,3547445),(914,13208332681418425950249),(916,3449143),(919,3547447),(920,3383611),(921,3416379),(923,3547451),(924,130857723322535),(928,1724912746170351648),(929,3383643),(930,3416411),(931,229254751731762),(932,3219787),(933,3318091),(934,6288116494234483031871838868660265),(935,486442641329258546),(936,3252551),(940,3449161),(941,3481929),(942,3514697),(944,3187019),(945,106663500726277),(946,106663500726279),(952,999919527357005970),(954,3416405),(955,3449173),(957,227807264501303328064137478169),(959,3383639),(961,3449175),(963,106663500726289),(964,1544791303614152742),(965,67707815594504740886708360),(966,12629004705464568999712994250933190660),(969,3187039),(970,873790697559441448),(971,1053965466630742119),(972,1035934577795940454),(974,3416421),(975,3449189),(976,15704367109),(979,3023207),(981,572017632728244265),(982,4685936919366223913033),(985,9445818460808339390640),(986,3416427),(988,3481963),(989,486445388296265769),(990,1071984270166769833),(992,77379554481080115716653208),(994,11363640238757300838436),(995,3481969),(996,873797294629208116),(997,227055728476210),(998,900826588974825544),(999,1053948976305422442),(1000,1144020968852832382),(1001,136352462291090),(1002,873798394140835894),(1003,954869784503271508),(1004,963876983758012502),(1005,1080970574069645424),(1006,881501563540767069599198150660),(1008,1080956278068961333),(1009,195719982325801),(1012,1715922041267961876),(1014,3137905),(1015,1400653572999675952),(1021,995399983804268701),(1022,1071985916615409820),(1024,132507057873052),(1025,12765570287955625025562),(1026,8781708647608557986005),(1028,1085498367852232860),(1030,140200350539946),(1032,1071985916682657955),(1034,8892402629444485013660),(1036,195717969240100),(1038,1720444883825385534),(1040,4169428064409286533161),(1042,72544035516921255206125620),(1044,51512250320768887432064321741725777961),(1046,130857655943341),(1048,1396149973036736550),(1050,11363685296194319745077),(1052,107597534220988089853354004),(1188,70125113957521374682841241),(1189,3121509),(1190,22885007452),(1191,1765453936896114694),(1192,193138594659056679163395096580),(1193,2089281327771555914135819929124868),(1194,123159531028549),(1195,1144046262183952436),(1196,25502253109),(1197,25502294069),(1198,1720444884026351671),(1199,3383607),(1200,15532644931812305838116),(1201,1541626551262151142884897198227460),(1202,115708633757849303062952939926953771712516),(1203,14124589081768713752801872549542674436),(1204,1062978719374139562),(1205,1612350796187099174),(1206,193141617342540602708081033220),(1207,195720317820963),(1208,1040442028197167250),(1209,3800452668132514504777),(1210,1878051627853299732),(1211,69958594530104525375331509517569540100),(1212,1764723158218520291320311362822164),(1213,93694961032856553415655449),(1214,3481957),(1215,3984978655114875707442),(1216,7010605020107538514076),(1217,999920078253678739),(1218,3481959),(1219,2941239),(1220,1008905282778734613),(1221,2089303614319446410256819423412228),(1222,1067474072664383642),(1223,1053968771675201647),(1224,1148554810352320734),(1225,3383659),(1226,3121515),(1227,60480320782389),(1228,199018987479114),(1229,8633886944255435137076),(1230,1630365194897940522),(1231,38386863039906499629850649),(1232,102266795630643),(1233,195720318345252),(1234,1603335349118509092),(1235,3383655),(1236,1387141124581662756),(1237,1612347497383649359),(1238,196271349284958),(1239,3137917),(1240,11584834533905645584410),(1241,12101528030948740333576),(1242,1040449724912836774),(1243,4685968447310783823910),(1244,3137879),(1245,108211478892380371997573199),(1246,229254751617060),(1247,230284051237417362433620705284),(1248,1085496718383702182),(1249,195719982514212),(1250,13208364209366475857993),(1251,1148538315932745878),(1252,11437733460926311882802),(1253,3383679),(1254,2924853),(1255,1071986469458739431),(1256,3357690259822816436249),(1257,2924885),(1258,23891640325),(1259,3514709),(1260,1040432131384615062),(1261,1013431976647631002),(1262,209465488818238),(1263,8560118005452407857288),(1264,1148541614467752086),(1265,986391685037899933),(1266,1030031402612367521627907743794),(1267,272377942098592433878585532469),(1268,170978017976361),(1269,1153054011597586640),(1270,25703579740),(1271,1040432681274646678),(1272,11437553315291882373142),(1273,27985150012),(1274,3416445),(1275,1153061708514517182),(1276,169881123831858),(1277,25502122043),(1278,12544177830023884349465),(1279,968391031162069145),(1280,1724940787072729136),(1281,572008833682415657),(1282,1720444884227965007),(1283,1860056470931521615),(1284,195720653889572),(1285,210015244378174),(1286,2629943),(1287,1720444884228038718),(1288,1013430327178879126),(1289,3416373),(1290,210015244394575),(1291,11843079942089057124372),(1292,25502294076),(1293,12349530262),(1294,1121527164602867913),(1295,1148521271623344282),(1296,1071984270166646953),(1297,4169446090902021226537),(1298,196819494158374),(1299,17181958366),(1300,3121493),(1301,14056689230934203318292),(1302,23891599365),(1303,186923084324884),(1304,3137893),(1305,1720444883556876367),(1306,986392784549527699),(1307,25502294108),(1308,1148554810352296158),(1309,12544168813477774123033),(1310,25502294075),(1311,13208364209366475923529),(1312,13208364211565834723401),(1313,2941285),(1314,122060556427291),(1315,4685936913318104653894),(1316,210015244501047),(1317,1724938037488025636),(1318,28186648629),(1319,77379554490082916455153817),(1320,121510263562434),(1321,136903760986184),(1322,1121520017173307590),(1323,130857454854307),(1324,132506722295971),(1325,70126220762173494508462216),(1326,486442639785631785),(1327,1085497268340850919),(1328,3984960641266122113097),(1329,23958749276),(1330,59380205322308),(1331,11363577188362316300313),(1332,25502122037),(1333,25502244956),(1334,12618036868861838114889),(1335,3984938119419493122068),(1336,1603343596663775305),(1337,12544200349122673680409),(1338,423353804309270153937199632748207908528150),(1339,1441184320042999840),(1340,11363460092572981239833),(1341,25502244917),(1342,11437260579666835972118),(1343,12617964804669589348377),(1344,163424407160150178755680190468),(1345,1603343596932317252),(1346,572019282264440900),(1347,1544788553761251383),(1348,25502244924),(1349,11437247068867953836054),(1350,93694961019345754533543961),(1351,195719647043657),(1352,1612358492768493606),(1353,1607847196761096233),(1354,23958741052),(1355,1612358492768493638),(1356,486442641329111076),(1357,210563725279268),(1358,3984938119419493163028),(1359,8634076146023561093267),(1360,8634076146574323974338),(1361,195728505659460),(1362,77078208559968388015382729),(1363,140754602934383),(1364,1720444884228071518),(1365,28412966877251568434323481),(1366,1531274456680013892),(1367,8892393620597372223599),(1368,1657386792662171689),(1369,12617996332616565317657),(1370,1720444883556819023),(1371,11363464596172608708628),(1372,3615985224646304251954),(1373,1860040527677153333),(1374,2810167),(1375,1612349146650828835),(1376,65289927183393321821347976),(1377,242661940067096226279310377001),(1378,3449191),(1379,3137895),(1380,3137847),(1381,93090424309049696622772249),(1382,572015983461122086),(1383,1603340847884443689),(1384,1387141674270367780),(1385,1612350796187099206),(1386,169328750534697),(1387,209465488818270),(1388,25703448636),(1389,62129789435952),(1390,1724940787072729168),(1391,3394471156330082484265),(1392,3121511),(1393,27985281116),(1394,208913383776309),(1395,28186476597),(1396,208922041262140),(1397,3394471156330082484260),(1398,14056914439506498437162),(1399,195726291075170),(1400,8634076146023561388179),(1401,208914793455708),(1402,132506722296006),(1403,33249260510085932840009798),(1404,4685981949314378358857),(1405,1603343596931948585),(1406,1612349146651091017),(1407,210015244632123),(1408,140200082071715),(1409,34156102471267492534231062),(1410,129758144053359),(1411,9187528011130492125392),(1412,202317723713616),(1413,572016529995374614),(1414,102265051635863),(1415,208913316880444),(1416,572007733902352406),(1417,508967238280904784),(1418,508957341132669001),(1419,1657386792527724585),(1420,3984938123267783753778),(1421,11363464597822077575204),(1422,4058770141606411051078),(1423,15705137349),(1424,32644797429120939409686569),(1425,15705358435),(1426,32644797429120389653872681),(1427,29622077164319030540410921),(1428,9445881516150992011433),(1429,140754603065531),(1430,140754603090107),(1431,1396148323836420134),(1432,1396148323769196582),(1433,128655343566909),(1434,38387564232380472663433271),(1435,1720444882482872351),(1436,1720444882482815007),(1437,11585127268431583174682),(1438,1040435979876753577),(1439,508967238280642608),(1440,981901272838471763),(1441,9445854480807251869865),(1442,7969898772228406386757),(1443,1148548761561784510),(1444,1058450378654703779),(1445,1720444883825385566),(1446,9445854480257496055977),(1447,767592950577760924499639156758),(1448,1148547113099706558),(1449,27985281084),(1450,25703579708),(1451,7822104082230603603991),(1452,1058466322244468931),(1453,116560313409685),(1454,1153058407294771353),(1455,129205368488123),(1456,28412966809694825110355993),(1457,208914793455676),(1458,11363613216609780801565),(1459,208913383727133),(1460,1153061707440644286),(1461,140754602672223),(1462,1153061707440677054),(1463,1058450378654703789),(1464,118488824206697212969877510),(1465,8781505965831096737958),(1466,8043735249083731468372),(1467,15532428756830967447588),(1468,8744815157811736830106),(1469,65289410679062857581273236),(1470,11437373172956055117849),(1471,70125667467947571359850649),(1472,572019282264227881),(1473,4685981960860928032809),(1474,112712626897052),(1475,1008927826794487988),(1476,1441214007125401641),(1477,1342104578082299938),(1478,13208377722364716834889),(1479,130857454854313),(1480,1387141124581662761),(1481,1080994768224878794),(1482,112712425365650),(1483,3984766966688788135956),(1484,508939197244416041),(1485,74962256325246108887744678),(1486,8855509141298811019459),(1487,8043600154838470156311),(1488,93094003535909572592468022),(1489,163834346430501),(1490,100066833662009),(1491,1157557611157856458),(1492,1720444882952609847),(1493,16108044397),(1494,195720318378052),(1495,1720477324451766366),(1496,25502244923),(1497,23891632196),(1498,11437553330685045260313),(1499,1603421121025130564),(1500,109411956125732189210689610),(1501,139653681234029),(1502,210015244501051),(1503,16175128745),(1504,77380144799411771899814089),(1505,130857387475107),(1506,16040362147),(1507,128655075156022),(1508,777497073694332478412865028122),(1509,15532464787827211018276),(1510,11437260581316170539046),(1511,1144037465285902431),(1512,126458199302230),(1513,1531274456545771597),(1514,30830375736082308503060484),(1515,441397847418904617),(1516,210563054059570),(1517,38387010757986372278476850),(1518,228706942173243),(1519,1878054926186668085),(1520,226503355179049),(1521,1144014369366466619),(1522,123875410563966681466545386598760192196612),(1523,11437553315291949621270),(1524,3137857),(1525,12212086874558538317828),(1526,1845904795555053733128031566872580),(1527,13208440772759499759657),(1528,968378385838825625),(1529,562167573737144375381204210022444532023300),(1530,999917878961954969),(1531,999917329071923353),(1532,69516998114954769623924764),(1533,14647124667723489001476),(1534,6198790602642570936341),(1535,14351949740946371952644),(1536,881506398395621404264207106084),(1537,1080990369439539311),(1538,14093884491596361588791),(1539,102266661478452),(1540,1603340845535633449),(1541,517288350941769860767930458103329769701380),(1542,1896069325031907378),(1543,1540282755446382614),(1544,12544200348022356746265),(1545,1603340846676647972),(1546,1531274456545771587),(1547,16644915299),(1548,1391674414445535273),(1549,1144031961552691283),(1550,1080992568462794863),(1551,1085498367583903945),(1552,1477227411921223688),(1553,84627943571735746118361096),(1554,8855491096657959706676),(1555,128654940856372),(1556,1540292101295194191),(1557,75264524615082871033987208),(1558,9445854489053589078169),(1559,197368914526258),(1560,1121518367435841689),(1561,1720444883556851791),(1562,62126366826537),(1563,83418980863148113956872210),(1564,1387139475112828948),(1565,1117019159948812395),(1566,23958749244),(1567,230284051237417362433687814148),(1568,269894504241143987066414088196),(1569,71637525768281353465708699),(1570,231454445838377),(1571,25501851693),(1572,14020939660391073857581),(1573,130857723322411),(1574,118780983586204341577580548),(1575,98966449619093),(1576,100066832883765),(1577,130857387475127),(1578,1080987064394965099),(1579,767561210961707746907247755289),(1580,128106796474565),(1581,8117553791813754781842),(1582,231454110531634),(1583,1540282755446382662),(1584,208914793062453),(1585,1914091971422289968),(1586,943375599862390902384969048114),(1587,1540282755446284355),(1588,1042367577930015173592267931652),(1589,15532428756830967447572),(1590,1531274456948449348),(1591,1121523313560445097),(1592,13624737989),(1593,130306960498860),(1594,208913383776285),(1595,15237506057474258165830),(1596,1040455223880638665),(1597,508963386701570089),(1598,1878059875398467634),(1599,1720444884228071486),(1600,188022327492615),(1601,1603343596932210761),(1602,960756322607697007355940175876),(1603,1144006672784990245),(1604,1607854893543809118),(1605,1062978718233223331),(1606,117661368910023),(1607,99135717629538678218235929),(1608,187473309876274),(1609,3121467),(1610,14056842373115293614154),(1611,11363464596172608577555),(1612,1117010363855659087),(1613,9187518980837935972488),(1614,170980635459634),(1615,1896069325300359218),(1616,231454446207044),(1617,209464213651524),(1618,77380144799410672119652512),(1619,70126184012817579743191176),(1620,72846340934460285912662152),(1621,215427259018350419494434127897),(1622,990912328102273181),(1623,29621708112329671178600470),(1624,255041944848955752161738883076),(1625,75264524574546076341141640),(1626,31133455808773400576704534),(1627,15906717853),(1628,209463542431794),(1629,1724175665335251888982071854546948),(1630,14124447072712326717601454937149063172),(1631,9187528014428489965762),(1632,1153061708111863998),(1633,115708633899865784369771796588578694283268),(1634,1720444882751512631),(1635,4169450583507002105897),(1636,486445388564701225),(1637,1630365194897940554),(1638,29621892683360896285032473),(1639,28186607676),(1640,26297272829386279717584921),(1641,245135098992517561557031370756),(1642,3394471156330082484244),(1643,65289890294415920855195784),(1644,1720444882751512638),(1645,1751954682080706564),(1646,1085496718316462281),(1647,11437553313642615029798),(1648,130857723322555),(1649,25502253115),(1650,1657439573716639852),(1651,102770500975310554949681181),(1652,103366957998188231062380569),(1653,12175256455500821782597),(1654,12175351037690066329669),(1655,208914457731149),(1656,1927599471299543090),(1657,2576138386421968595135417725009924),(1658,117572721930475793989894150),(1659,140203236507838),(1660,117660831645847),(1661,945824576729604571421774839814),(1662,119989023854011543407607812),(1663,1148550412104376542),(1664,4685914397519326462002),(1665,1396163716932083743),(1666,242662544862056434120058617881),(1667,1441185969377550384),(1668,4685882870122777395253),(1669,96716353217666192903561253),(1670,1724948479962685481),(1671,1878054926387961875),(1673,2924887),(1674,3121473),(1675,21542830140),(1676,486422848643465264),(1677,1148548761762881719),(1678,1013430327111508121),(1679,1148550411768807614),(1680,1540278907021344790),(1681,572015983460802601),(1682,23958749237),(1683,104465954169001),(1684,2576059161281805723769204740505604),(1685,7047484991408358850696),(1686,1153061708312830135),(1687,990912328102273171),(1688,1715905546915610656),(1689,23958790197),(1690,1896075923175522374),(1691,208914457780309),(1692,62128984391748),(1693,23891632164),(1694,986391685037899923),(1695,11806195463340117188633),(1696,1441211808303480877),(1697,215427259018350417844965285913),(1698,32644613074284487991795737),(1699,1058467972988494019),(1700,4685959442312766996548),(1701,1657386792527847503),(1702,1441185969377509421),(1703,12618144951404268347417),(1704,93090424327065744601022489),(1705,209464213282857),(1706,7248191529),(1707,4685864854622742945817),(1708,940939010721994251028346396754),(1709,572008833413980201),(1710,208912914022429),(1711,25502064669),(1712,115465033918152339079446559),(1713,12618144960200965808201),(1714,11363464596172743024660),(1715,896301837887633380293108015195),(1716,126457461932231),(1717,9187442420744721719442),(1718,69822218401818314871734435),(1719,210015244501023),(1720,6862999513179251114036),(1721,1121527164602753222),(1722,116561924382917),(1723,572017631990104124),(1724,188572821504050),(1725,75263602201309745218134152),(1726,792373507637275007030577659936),(1727,508963386433118249),(1728,855785096552456355),(1729,94569476980901),(1730,32643506157037429142757417),(1731,508957341266911305),(1732,486419549638770708),(1733,1396185707164639270),(1734,208914457518133),(1735,93090424327065194845323289),(1736,3984762463089160765460),(1737,968374537346662553),(1738,1148520721666203814),(1739,6247665526216056093914274134720536),(1740,1878051627987542084),(1741,140204444623070),(1742,169328482099236),(1743,11437553315291949621286),(1744,1116993324109840424),(1745,117658147291287),(1746,9187559514883781984309),(1747,100065961246871),(1748,1008905283852820539),(1749,1148549310981185622),(1750,70125113957525223174881433),(1751,72543445140002666189332530),(1752,1148554810150887646),(1753,140754602934463),(1754,140754602959063),(1755,8560149538896472227976),(1756,140204444491991),(1757,140754603040958),(1758,140754603040951),(1759,8670820997789480476821),(1760,130857655845051),(1761,67707815797183767823786134),(1762,34156102471269691221917746),(1763,1008928377020252357),(1764,104466222637219),(1765,123159933780061),(1766,195720318345284),(1767,1008927826794610861),(1768,130857655943359),(1769,131953878474810),(1770,107603253418801853084631092),(1771,130857723322559),(1772,837761893560393765),(1773,72544035516921254399918133),(1774,486442642000461874),(1775,11437247068318063804438),(1776,16711942196),(1777,128657693171906),(1778,837769598329061427),(1779,75264524615078472987492548),(1780,3984960641266256355401),(1781,4058770141606545268804),(1782,4058770141606545367113),(1783,8670956120623252308167),(1784,130857454854335),(1785,130857454854327),(1786,127005002858659),(1787,1121528814340202687),(1788,27985281083),(1789,963880284775973015),(1790,209465488687163),(1791,69826236891195),(1792,968378385771577491),(1793,10404224894390134603803),(1794,1121527164602491046),(1795,140204444491998),(1796,119860459299015),(1797,15839617226),(1798,986405430141468826),(1799,127558852534438),(1800,77380107905923624212168864),(1801,1144046254264148023),(1802,1153061705091571862),(1803,1387141674135920659),(1804,968378385771602073),(1805,631417430156646070257620312247),(1806,8670956115124821655739),(1807,140754602672299),(1808,60480320667690),(1809,963870384338944063),(1810,17780270336038497213182697681903992836),(1811,596757527166580597898155270304),(1812,140754603008190),(1813,8560329699376322068646),(1814,4169446078257838858281)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475784,get4 s2475784 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475784 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x344615782ad0075 0x3132717c2230b55 0x29a40fe8b710222 0x1fcc683833112b2) (w 0x7f617b873f0fca 0xc542ad853f19e5 0x3fc1e880568a7f 0x12da2adc4c50986)) (q (w 0x10bc55c4b71899e 0x33ce11f8626989b 0xc941424e318bea 0x15f42b74e33835a) (w 0x38de1528d269c6b 0x27ec16484cb1489 0x318e2d88c629c73 0x2cf271dc237167d))) (q (q (w 0xf4c7054e3d854a 0x390637586b09c7f 0x15c2611c1471845 0xbdc1984e438722) (w 0x12e61aa84b89c8b 0x180c723ce430029 0xe4400a4e499c02 0x39360468b969c97)) (q (w 0x63a727c3d30b45 0x684145418f8bee 0x394e0d0828c9ca3 0x2da272ac2ed16c5) (w 0x324c1644e579b66 0x396e1768d8d1cb3 0xa34724846d1785 0x16bc5494e49835a)))) (q (q (q (w 0xe3c71a4e5d95f6 0x2f960798be49c6b 0x293a72fc07f01d5 0x10c44884a4f884e) (w 0x131a730caad0896 0x14f46e24e63963e 0x39963da87a89b8b 0x6d60bb829d0369)) (q (w 0x10bc1cf875d0e29 0x133c4904e678702 0x39ae03d80c29cd3 0x39b602b83d11011) (w 0x246a737c95304f1 0x1c9c46b888f16fa 0x39c6518854e96fb 0x2e0449a4e738cce))) (q (q (w 0x24dc1c088fa9ceb 0x230c6bf88d89cef 0x35226bfc8ab1276 0x24dc49e89191cee) (w 0x18a26a4cbab128a 0x2a8c49f4e798d0e 0x26f45be4e7b8f3e 0x1a0429449bd82d6)) (q (w 0x30ee61d893e9cfb 0x24e440e8a311545 0x251c1858e7f927e 0x3a0e5d9893e9d03) (w 0x2a8c45e81771149 0x1e7c742cb230aa6 0x3a1c3f986669d0f 0x237c21788dc9d13))))) (q (q (q (q (w 0x242c21789189d17 0x3a3e29e855e9d1b 0x39c07481230141 0x22f45c688b081d3) (w 0x225a091c8bb116a 0x3a465d58d8d1812 0x153a749c2451361 0x18dc4984e959756)) (q (w 0x3a6635d88ea9d2f 0x23a208ec11d0205 0x23b44728e9b84e6 0x15f46b64e9d8d76) (w 0x3a7e0078c5a9adb 0x1e6c4e58667128d 0x2c8c27885531d43 0x3a9673f89469d47))) (q (q (w 0x8dc2ec82e715b5 0x24ec4768941128a 0x14c74f4ea79156 0x3a7e0098373060e) (w 0x375a0b6c16d1181 0x269c4b54dd7845a 0x23645db81930f36 0x22ac49d8941128a)) (q (w 0x228c73a89369d53 0x22a45c0893e9ceb 0x15f4755c9471286 0x3a02756c5750af2) (w 0x3a52757c3231916 0x3a5633387f30f3e 0x15fc2788b231d52 0xc7c7568eaf0b0a)))) (q (q (q (w 0xdc464584c30646 0x4c1858353060e 0x7940b44e9f9d3e 0x5a2756c2291d53) (w 0x18dc13a8b23137a 0xe9c0728bc30c76 0x30c1b783b10766 0x47408d850b00a6)) (q (w 0x2c7c73184c30206 0x4c007830b06a6 0x894114822d1d3e 0x398a4decdd7064a) (w 0x3c1b780530206 0xe9c5e14eaf8026 0x3a8a757c22d1d5e 0x3abc4de830b06a6))) (q (q (w 0x5ac0078b1f0ee2 0x18dc114822502d2 0x2c0a4decdd71d3e 0x28c469d4b038156) (w 0x5ac4a3893f0cce 0x130c278830b1d5a 0x26f64de8323163e 0x22ac49d8bbb0f75)) (q (w 0x3a243ddc8c311b2 0x25146998bb69d13 0x2eac7398d339186 0x2c8c74485811ce7) (w 0x3a7c31b89bc9d13 0xd2c1b849bd9bae 0xfdc3144e9f874e 0xebc1fb83749d47)))))) (q (q (q (q (q (w 0xdd40088b949d5f 0x9cc4a14b9586e2 0x338a758c939128e 0x2eac32a4eb39296) (w 0x2c8c74a89329d6b 0xc2c3368ea49d2b 0xd4c31485750afe 0x2e5410f822d1d5e)) (q (w 0x3ae63f38ce29d6f 0x153c3a7897d1d16 0x376c4d08e5a9d77 0x16140768bab03ea) (w 0xc9428389310af2 0x3a9275ecb950616 0x3a7c18583530ae2 0x27d474881f49d7f))) (q (q (w 0x199c3f987f10f3e 0x3afc2bc85851d4e 0x8a4116830b06a6 0x130c75e8b9509e2) (w 0x472748c307098e 0x10bc511411d80f2 0x130c75b8e909d4f 0x250a748c307098e)) (q (w 0x1fcc3cf893f1506 0x3a0a541c9470cce 0x18a431f8e839d42 0x305c5414ea189e2) (w 0x1e6c4d38b8c9d6f 0x2edc48e893b11fe 0x3a2275ec941128a 0x3a8475b85710c72)))) (q (q (q (w 0x3abc74f835309e2 0x1ca453e88d69d6f 0x3b0614888d69d7f 0x87c18f8eb70985) (w 0xc2c11682290646 0x25aa748ce91060e 0x40400a496b8326 0x5a761c4c71d6f)) (q (w 0x2c7c2614ec5853a 0xebc1fb84289d8f 0x23ac5d58e5a9d93 0x3b431d88c11342) (w 0x3b3617b8cc69d97 0x161a765c6371d95 0x18a47654ecf8c6e 0x3b24185821f064a))) (q (q (w 0x3b1c337866d0a0e 0x22f2765ce911cc6 0x153c5d686311cb6 0x2eac4758eb912fa) (w 0xd2c00a807b13b2 0xd4c2c3858f0ae2 0xd2c1c94ed181da 0x18a431b86869da7)) (q (w 0x146c3144ed59d92 0x15d476985709daf 0x3b5e28c8ed69db3 0x8a41a98ed91d01) (w 0x87c7638ed50a0a 0x18dc7488ecb045a 0xe9c7684e819d22 0x239a768ce630ae2))))) (q (q (q (q (w 0x15ec73986bb0a6e 0x13c41a98ed10c72 0x3b5605d80149da3 0x3b3c1d3836908f2) (w 0x3b4a23cc5111da2 0x18ec7394ecf874e 0x3b3c1a985711646 0x13c474084790a0a)) (q (w 0xc9c11682291d8e 0x3b2c74889bd0616 0x2eec6f5893a88f3 0x22ea739c91d11fe) (w 0x3954460499b9336 0x3956475893f1286 0x3a0a6eccdd9115d 0x18dc278830b06a6))) (q (q (w 0x18ec0c34e818642 0x3a0e2788e829d97 0x3a22765c5811d95 0x15c4765858b0302) (w 0xdac02b82191d06 0x87c00a834b06d2 0x3a04191822d0452 0x3fc16a830b06a6)) (q (w 0x2c7c26184f105a2 0x11e44de8e630202 0x2c0c48542d19d22 0x232447789071102) (w 0x25121b4c9091202 0x2a5a23cc9410b62 0x176457b49bd958e 0x24ec1c0842f0a7a)))) (q (q (q (w 0x250447f8945123a 0x232c3a6889c95ef 0x2c0e61288c28e9b 0x23ac4a3816d1151) (w 0x309611685a282db 0x2512168cdd705a1 0x343445f4d7f9afe 0x19542df88d5114e)) (q (w 0x36ba740c7f113ea 0x26843bb892b155a 0x194c0fa87e51b4a 0x18a45d589310b0a) (w 0x8a41928571043e 0x19b4337850b0a0e 0x4433584cb0992 0x29965918a649d07))) (q (q (w 0x19ac2644e899756 0xc1c52880110cd7 0x2eaa765c2d11d23 0x14142b88a651cf2) (w 0x87c114822d0996 0x194c36c894694cb 0x144428b86291756 0x13c4265830b14ca)) (q (w 0x3a22532c21f045a 0x299473cc57f0af2 0xd4c7418ecb0996 0x29447578e9f060e) (w 0x3a0e16883fd06ea 0x275c4868aad1235 0x34e44a14e898f46 0x3ae44be8aa29d3f))))))) (q (q (q (q (q (q (w 0x2eac5714ecb8b6a 0xb4422c8e8295c7 0x2b9464982c69d07 0x1aec4714ed185da) (w 0x24e429a8e9e9da7 0xb4422c8e909db3 0x3a4425d8c249d23 0x2302741c2d11d06)) (q (w 0x3a4645489431cba 0x22fa76dc1690029 0x20744834edd8246 0x22fc57988bc9dbf) (w 0x242476f890e9dc3 0x3b8e27080569dbf 0x3b9600883d30cd5 0x3b9e4758ae51181))) (q (q (w 0x11ba774ca5105a1 0x11647744eeb8a16 0x142c6d94ee985a2 0x3bbe2c1836e9ddb) (w 0xb441a98dd714c9 0x3ba41a58eaf0646 0x25a47524a659d06 0xd4c53284c905aa)) (q (w 0x3ba41a683230616 0xff41ba85751d06 0x78c2d44a6585a2 0x299422c82d09d07) (w 0x2eac744854e94cb 0x183c535893c9d13 0x25f43ce87e70f86 0x14dc74f4ee98a9e)))) (q (q (q (w 0xd4c5328e9f927e 0x29966eb82d10996 0xdca778c57f06dd 0xdd2779c3fd08b2) (w 0xff426583531cf2 0x11646eb8a6505a2 0x179449e42d185a2 0x176c49a4a65926e)) (q (w 0x2cca532ca650bbe 0x23aa73cc65714d6 0x2ccc5e44bb19762 0x22e44d08bb111a6) (w 0x23025d8c7350fca 0x1c7447588a91722 0x115466b8ba51762 0x8bc0d6863b0576))) (q (q (w 0x3b4081800f03da 0x38343108681029e 0x19cc5a3805300aa 0x31c41b78371007e) (w 0x2f262ba85770bee 0x68431d8e7b1761 0x7b42fd823f045e 0x3b40818507001e)) (q (w 0x1541fe8e0d0986 0xdbc1b8858d00a6 0xb445e4835318e2 0x25f475c88ea9763) (w 0x24b42da8aa31deb 0x294418384c30a0e 0x3bd277bc3530c76 0xd4c49f8e850b6a))))) (q (q (q (q (w 0x2f245d885831dee 0x13745284bb185a2 0x141c34085291793 0x235c18c8ea49deb) (w 0xc444734ef791d6 0x23ac1888ea49df3 0xdbc1fe84c29d4b 0x18ec74c4efb98e2)) (q (w 0x371c2c18bb11d33 0x11dc5084efd9df6 0x14dc2da8a5c9dff 0x23ac49f88a91182) (w 0x3bf45e48ec69e03 0x234c5e38bac9dfb 0x2ece5d988e69e07 0x3c161d883af0a51))) (q (q (w 0x25045db894b14d5 0x3c0c18c8bb29e0f 0x15dc7298ef69767 0x14c7068b0d1d32) (w 0x31c41b78371128e 0x11cc2884e0d86a6 0xc1c2638053161a 0x160c74c8a5106e6)) (q (w 0xb4470683b1074e 0xa32706cefd1762 0x131c5868e99835a 0x175c7528e729def) (w 0x8fc0d081ed045e 0x16342638103001e 0x141458f83531dee 0x2ea45188bac83db)))) (q (q (q (w 0x23ac49f88d70b6a 0x13c4752c9471ce7 0xdbc029805503da 0x38345e482d106a6) (w 0x26b20f6cbb11dfa 0x24fc49c8aa30bca 0x15d41a9894709e2 0x7b65d88efd03da)) (q (w 0x26b614281a70029 0x168a4d0c9a11bc9 0x2ec60f685f318e2 0x4b411180d702a1) (w 0x35c0ef8e6c81af 0x130431d845b060a 0x19cc5d385a5060e 0xebc77a85f31a3e))) (q (q (w 0xb440f68bb10762 0x29dc75f873e81af 0x235c460830d052e 0x39c05188eb1152) (w 0x54615d814302a2 0x39b403e81e10fa5 0x54466b812d0182 0x18ec22d83050576)) (q (w 0x168c68f83070982 0x3bd42c183b30be6 0xec41d38eeb075e 0x35c16881ed1762) (w 0x17c42d140d79de6 0x131a0a8cc710b1a 0x148409641e1823a 0x15c34380fd098a)))))) (q (q (q (q (q (w 0x5410d81df0c52 0x79c31d845b060a 0x168c2d283d1060e 0x7b40a883af0bea) (w 0xfc470540d781ae 0x3bcc0f680d71dde 0x4b60f385a481af 0x23120a8c2ed0599)) (q (w 0x1a2c33941ed862a 0xece2838930860b 0x29441f8c3070986 0x1a1e217874e8a43) (w 0x2ec65328e710cc5 0x363445c4de5928e 0x39b676088c09c1b 0x2352518ca311765))) (q (q (w 0xaac3e04bb384e6 0x13c47528b3d0d0a 0x161c63883530986 0x39c6282846e8b0f) (w 0x22a446b8d851181 0x15c10c82e111d6 0x6b400a818701fa 0x15c45e18223043a)) (q (w 0xdb47318bab0c06 0xfc61a983f10c76 0x251c5d58dff11c5 0x251c74c8e729b0b) (w 0x130c2638b0d09e2 0xd4c1b9830700a6 0x3afe3428f049ce7 0x52777c58f1da6)))) (q (q (q (w 0x1ec11380511ada 0x6b474c8571161a 0x398c77784f11d4a 0xd4c1f88e730c76) (w 0x163c1d3858905a2 0x68c2b843f181ae 0xaac6d14d6d8c06 0x39ce0d08285051a)) (q (w 0x39ee72a8e7b0fc9 0x18ec2858ecf1ada 0x3bcc1a985211d8e 0xc1c31d8e7a8a43) (w 0xd4c77d84c30afa 0x252c6c64e7b9de6 0x39ec2788d849d4b 0x28c43314d858a42))) (q (q (w 0x38dc5918a651506 0xdc431e857d128e 0xfdc2c34a3186a6 0x37922c3c36f00a6) (w 0x11542c3857d1646 0x39ec2788d851462 0xd4c77983f10a42 0xfc606b8bab05a2)) (q (w 0x5b222ac3071c15 0x1154168863b16a2 0x14861f880d70b12 0x3304334873908c1) (w 0x161c31d816c8b0f 0xe9c22a82d10a42 0xfc406b858f0b12 0x31c42ff85a282db))))) (q (q (q (q (w 0x77c2d243a78afa 0x22fa290c60108ab 0x5a22c3c8e915ca 0x1a2c70f466982fa) (w 0x28c609680148e73 0xc12541c19b02d1 0x35c1f882d10c02 0x77c5418014860b)) (q (w 0xe9c1828eb09507 0x5b606b83f102da 0x46c182c52100ad 0xec41d783d10a56) (w 0x141c77d84c3098a 0x3afc77d43a79792 0xfc40b683a71792 0x88c2b843af81ae))) (q (q (w 0x3b3c2ff85a51b0b 0xfc40b683af0a0a 0xfc40b683a71d62 0x1dc00a40d781ae) (w 0xe9e5e1801482db 0x235a1d7c24b0e8d 0xc3446443f18496 0x387e18688d49bcb)) (q (w 0xa32720ce4102f5 0x29b44684e7b834e 0x5cc4a74ebf918e 0xc1607e830482e7) (w 0x29fa166c1db0599 0x3bbe44688d51cee 0x3bd648a8ab31111 0x3b6e2d2822b1db5)))) (q (q (q (w 0x243a77bc1e702d1 0x16c46714c1b9836 0x23b423c8ce29dfb 0x3c1618888e49e07) (w 0x525f1cbe311d9 0x1f8445f4f0980f6 0x16c43074f0b91d2 0x24b42f2892a9e1b)) (q (w 0xa32787c9cb0cc6 0x130a06ac28501aa 0x27ec4744f118a0a 0x195c3298b330b62) (w 0xb9c17b88ae9e27 0xb9c53488ae9e2b 0x64c5984f178cae 0x27ec4d78afe9663))) (q (q (w 0x37f66fe89fa9e33 0x2b6a5b6c67f16d9 0x263c1738f1b846e 0x22e278ec92f1142) (w 0x30d649788a1186a 0x22cc664c5bf1991 0x18e461a4f1f9136 0x15fc2c28b6d11c6)) (q (w 0x30d616880d706e2 0x3c864518ad51175 0x30d606b86371869 0xdc26edcddb115d) (w 0x1f02791c5790c6e 0x2362792c64d055e 0x24ec4a288ab18f6 0x177c72e4c7b91da)))))))) (q (q (q (q (q (q (q (w 0x23b447488af11ce 0x22b2793c89711ca 0x22fc45d88931042 0x31ec79387e105ce) (w 0x2bde57b890e9043 0x131a63dc63901ad 0x20847928287161a 0x294461a82d11c16)) (q (w 0xdcc02983071d5e 0x15e42c2857f0762 0x3a7463d80d706e2 0x15fc2c2857918f6) (w 0x208661a80d706e2 0x30d64558cc91185 0x3c9463dc1ad0509 0x35c31b88209993))) (q (q (w 0x20862838e7c81af 0x3aa273ec50719ed 0x162400a817f0336 0x3c9606b83071a5e) (w 0x235a793cc8b0fa5 0x3cae73f8f29862a 0x227448b8d231195 0x69c7954d23922a)) (q (w 0x34bc4a387d31d52 0x3c947578f271042 0xd4c06b83071a5e 0x1f9c544893e9043) (w 0xb5c170855312fa 0x2c8c0b5818502ce 0x3c942c18f271042 0xb441838d2f06a6)))) (q (q (q (w 0xdcc02a80d706e2 0x69c75441859262 0x2a5654a8aa29043 0x35c1838d2f1e4d) (w 0x3aa413582d69e4b 0x1f6a135c1a903ca 0x9ac3ca87cf1702 0x15f42ba8353128e)) (q (w 0xc1c6978f251cfa 0xdc40c280d705a2 0x9ae29b892c830b 0x3ad20c2c1851261) (w 0x2eac2a7897d0fce 0x18e40c247959646 0x6141d88370830b 0x2d8a0c2c63b14a2))) (q (q (w 0x1ed42cd4e7d85ee 0x3c9e18a88d09e4b 0x2a52796ce1311a9 0x3cbe460893f05ee) (w 0x2d8a798cbc50ce5 0x2252576c5b115da 0x3cce12188d515f6 0x1f6c3e78a850fa1)) (q (w 0x2a160d48ea88f9f 0x142c7678603074d 0x13c43e74ecf9d8e 0x3aaa3e7c3531d8e) (w 0x2b5c75a4eab86a6 0x8bc17085d71d8f 0x2a140f281c105ae 0x706278819f128e))))) (q (q (q (q (w 0x280655485db1401 0x3aac2be81c11df5 0x398c0808ecf0f9e 0x1bda0e0c0d705a2) (w 0x5dc14980330156 0x22a447e888f0486 0x2a123e7c91b1182 0x1f4c1b780550316)) (q (w 0x31c40c285771a5e 0x70606b81c10aea 0x702755cd2f0fa5 0x234a0e0c0d704c6) (w 0x2c7c7554ecf862a 0x2a5449f4f3581ae 0xb5c17083531e6f 0x3cd40e082d103ca))) (q (q (w 0xb8479b41c181ae 0x198a79cc2d71e6b 0x2a544a04f3b94ca 0x3cfe2da892c9e7b) (w 0x3fc1844f418caa 0x1f4c5e288109e87 0xb4416b89830426 0x70406b855b03c6)) (q (w 0x3d160808542978b 0x16a626382d30b51 0x3d1e2d484c10199 0x3aac7a4c4c105b1) (w 0x2d245e280d705a2 0x3d1c0e080d705a2 0x70406b82d1178a 0x2d247a48ec28383)))) (q (q (q (w 0x156a5e2c2d101ae 0x35c1688bc516de 0x2f1631b830696df 0x2dbc06b85a90382) (w 0x2dbe58f8ec28b53 0x16a406b82d11b92 0x3fc5c28ef09d57 0x7047558b1f098e)) (q (w 0x3b0e2d480d7030a 0x3b0c79e8a651d8d 0xb8479184f106a6 0x3b0e0e08eab0b52) (w 0x62a763c67d1659 0x18dc10983710b0a 0x2dbc761863f1e62 0x16a40e0818505a2))) (q (q (w 0x130a0c2c0d71d56 0x6160e08185178a 0x7741138ea300ad 0xdc652488d28383) (w 0x16a611f81c11e71 0x18f25b7c1dd05ad 0x2dbc1b5c05706d6 0xd4c79a80ff05a2)) (q (w 0x6141a684c71c16 0xd4c2d4858c978b 0xc0c5b745a985a2 0x2f142d4836700ae) (w 0x131c70580ff05a2 0x8622d4c185069a 0x15c25e2c23d0382 0x3a8e2fc8629043a)))))) (q (q (q (q (q (w 0x4c0c38bc506d5 0x39c3e788d686d7 0x141473582bb08b6 0x3b2428c818d035a) (w 0xdd41078629045e 0x17e4169803f00ae 0x15d42bb82d106d6 0x6141a684c701fe)) (q (w 0x3fc1b58b850b52 0x15dc0c2834d098e 0x86c0e0436b8b52 0x3a8a10dc2d70383) (w 0xdac10d830307ee 0x3fc1a582d10b52 0x86e0c2834d098e 0x166a1b5c42f14d9))) (q (q (w 0x16d42f2879b1326 0xd4c49f89391546 0x251c16b81d31646 0x68411743f785a2) (w 0xd4c79a83f688b7 0xb446c282d687ef 0x14661fb86170696 0x8bc0d68f291d41)) (q (w 0xfdc28c82d3128e 0x86c30f86170c42 0x382c26382d106a6 0x3cb210dc185069a) (w 0xb4e33383711552 0x24fc4a18c891759 0xd4c10d8bab128e 0x6141a68e0b09e2)))) (q (q (q (w 0xfde10e82188437 0x86a28cc2f71585 0x35b42c7421b8766 0x22cc0bb889a8b1f) (w 0x88c11385708b53 0x23b41738f3c8f9f 0x3ae44be8bac9327 0xd4c475893f0b6a)) (q (w 0x6141a68e0b0436 0x2f16713852a8437 0x6141a6821b0985 0x198c2f283708437) (w 0x2e565ca84c686e3 0x2602644c6370435 0xb4431f86390382 0x6141a684c701fe))) (q (q (w 0x15fc644837500aa 0x14c62d41c18436 0x4464483751303 0xd340e0821b0afe) (w 0x5c44541c1830a 0x229448b88bd1212 0x3024452401791f2 0x2eb445e4c5b975a)) (q (w 0x1fcc3cf8c5b98b6 0x33241694c899756 0x18e46448d331e76 0x13c41a98eaf0c8a) (w 0xd345b684c701fe 0x2c8c5d88af69913 0x32242c2857b1756 0x70427883530c6e))))) (q (q (q (q (w 0xb4410d8b6d0a0a 0x2bde0c2834d1c16 0x2f45d8c2230509 0x28418480eb05ae) (w 0x1914323863908e6 0x2861ba803f00aa 0x774644c2e105ad 0xd9c2bc80570f2a)) (q (w 0x441a980a106cf 0x286288814f0696 0x1e5679682731e4d 0x349a664c9331d2a) (w 0x2842bd8cc9055a 0x86c16883530c6e 0x3fc0e084f11c16 0x2bdc0c2834d098e))) (q (q (w 0x2bde31f8e288143 0xd9e1a983670b16 0x2c8c5d58ca312b1 0x2841b3857b03ea) (w 0x382c10d82d106a6 0xd3426380ff0382 0x18e476940a1830a 0x162e5918ca086cf)) (q (w 0x40c08d863f0a65 0x3abc5ca83b1098e 0x328631b834d0022 0x15e4664c6391d39) (w 0x18dc6508b950b0a 0x7040c2834d0436 0x18dc1ba4b958142 0x398c08180531943)))) (q (q (q (w 0x15e478e88e29a67 0x2e545b68d330b0a 0x86c00882d10142 0x7040c2834d1c16) (w 0x2860c2834d0986 0x61625e820909c5 0x382a0e0c4590141 0x2a2210dc0a10976)) (q (w 0x3cda5cac5b51aa6 0x34ce46088eb05da 0x15c25e82d10411 0x354e05083fd09c2) (w 0x198c3f889f51cf1 0x354c28384f11e0e 0xd4c11e86290bae 0x145428b821b0996))) (q (q (w 0x2841fe84e100ae 0x28426583531d3e 0xfda10dc9310436 0x2cc446343f78446) (w 0x145646d889911ee 0x2841fe857f1941 0x2b8c3f84ca18436 0x382c2bc8f071e76)) (q (w 0x132c1a984dd06ea 0x28425d84f107fa 0x86a6a9cca10436 0x354c2884d6d8c6e) (w 0x1f9c16c8f129aa7 0x2c8c5d5854f12fa 0x4ac1ba85791c16 0x132c1a98d6d09de))))))) (q (q (q (q (q (q (w 0x28425e84bb07fa 0xb4410d8b6d1942 0x397445944bb9aa6 0xdd26a9c89b1212) (w 0x389e6b680a107fa 0x3324277812b05b1 0x35b471385850af2 0x328425d85050a16)) (q (w 0x28425e83fd05a2 0x15fc1ba421b8436 0x32862bc83748977 0x3a3c2b1838111f1) (w 0x332611e8b728ac7 0x35b644d81931191 0x389e5b485231dd5 0x245c46581931d1d))) (q (q (w 0x2f8a731c89d122a 0xbdc4604e798622 0x3cac15382849d1f 0x332430b8531029a) (w 0xc0c16b820707ee 0xb441a989471e5e 0x15c74183b11d5e 0xc1c10d8dc709c2)) (q (w 0x70405083fd06ea 0x132400881031d62 0x86c6e384e1060e 0x2841fe81c106e6) (w 0xfde34086788763 0x3a0c1fb8b231d11 0x15c18384cb06a6 0x31641d88e2709c2)))) (q (q (q (w 0xff40e0821b1b8e 0x138408182d10142 0xc1c10d8dc70992 0x2841fe83730022) (w 0x8c477443b18382 0x1ea42af818d045e 0x3c1c5718a651cea 0x7743028bab1646)) (q (w 0x371c27080571d06 0x86c26582d106a6 0xec42c284bb060e 0x70405083fd06ea) (w 0x1324270810287ef 0x44183821b1b8e 0x70405083fd06e6 0x2db46e343f787ee))) (q (q (w 0x86c16883b107ee 0x3a0c74f42d18382 0x15d46e384e100ae 0x132c1a9830706ea) (w 0x2841fe82d10436 0x137449841c18382 0x441a6866a8763 0x86c05081c101ae)) (q (w 0x35c22c8ca081af 0x28605083fd05a2 0x35e49c8a97127d 0x7f20e0c2130611) (w 0x86e43788511056 0x373a1a6c6950e09 0x17d46e043f780aa 0x3b8a25dcdd708b3))))) (q (q (q (q (w 0x375c5af466b89be 0x2600482d88cf3 0x22571c9f516c5 0xfcc27740098412) (w 0x1324271866b0256 0x4044c1820905b2 0x3fc1e780568257 0x19921e7c4c50986)) (q (w 0x8ac2d249ed93da 0x52650c1eb02d2 0x373e2608cc986a2 0x251a271c4e30989) (w 0x29943324e759e52 0x3cb42ef8f269d13 0xb7274ac6670cc6 0x1d2418d4b7996f2))) (q (q (w 0x3a760a3896c8637 0xe841d183e30841 0x4ce09980d08843 0x3a7e1768245058d) (w 0x2c12099c13d0265 0x1fcc163866503a6 0x1dbc2104b058e6a 0x3f42624ea18d36)) (q (w 0x3aae2d68b049d47 0x3ae623a83ad08e1 0x52220c0070881 0xb9c71d40b5816a) (w 0x136426b86ac9c77 0x3b263dc87f49d87 0x377c09a807112a5 0x15a038c24b1d26)))) (q (q (q (w 0x318c3fa4ee3884a 0x52631caff046e 0x2b8a774c0bb0716 0x130a160c7f10582) (w 0x108e53584cb0846 0x5341db80dd08b9 0x2f1430c811b0142 0x109c24584dd1782)) (q (w 0x27d421140dd93b6 0x5dc69d44238f6a 0x3bae335852895c7 0x1d1a778c4dd1781) (w 0x46c0a64f078486 0x10345f58cea9e27 0x26641f481ff022e 0xca469d8aa31512))) (q (q (w 0x1ed44fa87f30f3e 0x33aa4ccc6630fe2 0x171c2a74beb881e 0x357c6944f1d86c6) (w 0x81e1038d829a53 0x35326aec2ff1ab9 0xb42b042338466 0x137c2014d4d805e)) (q (w 0x153a6c1c5cb07a2 0xc0c70e4f2387da 0xe2c05d8a309e53 0x3cc623784711e57) (w 0x3cc42e686191dd5 0x3bae213847f0bea 0x360a798cf1d0d5d 0x31d279ac5cb0142)))))) (q (q (q (q (q (w 0x101c2ae4c7589b2 0x3ce604b8014880f 0x5340968f3d88ba 0x186430b811b0142) (w 0x276c5e08bc51a8e 0x1b7230bc48b09ba 0xf343488cb106b6 0x1f2c3a4825304a2)) (q (w 0x246c27f842f129e 0x3c7459888d71dd6 0x1f7c20b879f0e52 0x127c32b8f190fca) (w 0x14d443988551066 0x23ac17384f10b22 0xb2c0fd82c89783 0x1abc384894f0272))) (q (q (w 0x1e7439987e30d6a 0x1f8c4a580209e8f 0x246c77588d69e93 0x253c39384ff1662) (w 0x21544198a0b1e8e 0xc44278859110e6 0x3bac64c4f4b85ce 0x1ca459888d71e8e)) (q (w 0x1abc7a587f30fe2 0xb9c5e084d909ae 0x20cc25d88eb0622 0x3d242c8887310aa) (w 0x3266486893109e2 0x1a541ad83830db9 0x10bc3a3825304a2 0x141477546dd8a6a)))) (q (q (q (w 0x10342f5855c9dd7 0x3bac48d86dd079a 0x24c4598876711ae 0x1ca4562804b0d62) (w 0x171c3f987f109b2 0x23ac6ff8bbd1bfa 0x127c7a48c990976 0x22a443988551066)) (q (w 0x163448685910a6a 0xe142ae46dd9272 0x18ec36e4c998bd6 0x3d3638e81fc8dbb) (w 0x20cc46b8e7515a2 0x7f27a7c87310aa 0x3d4e3f28f519a52 0xd6c124808f02e5))) (q (q (w 0x1c745e5871304ce 0x3d240bb85351ea6 0x3c744a5865682e7 0x10bc0b98f5589ae) (w 0x3bac48d84fd09fe 0x20cc747829d1e9e 0x5dc29a887310aa 0x24c4454890d1182)) (q (w 0xd6c124896482e7 0x2f2c376871304ce 0x28cc7a949658e3a 0x3d5429a89650fe6) (w 0x2154419891b085e 0x2596486853510e6 0x3d3c4b28eeb1261 0x1634747829d1e92))))) (q (q (q (q (w 0x22a446081771272 0x3d3e08080cc9dd7 0x24e42c681731dd5 0x185c49841738dba) (w 0x393c3e94eeb89e2 0x4ac2fa8e4f9022 0x12ec4754f55863e 0x23040b98eeb1406)) (q (w 0x5ce2c686dd1152 0x11bc3d4837701ad 0x24fc2f2847f0846 0x1e7c79846dd9272) (w 0x166c71087b705f6 0x31f43d44a038b6a 0x280c0ec854102c2 0x13fc217894f0e06))) (q (q (w 0x21cc42a883309fa 0x24fc2f28f490a6a 0x1b744984a039272 0x13c415f8a031236) (w 0x280e6928ace8dbb 0x179428786dd11d5 0x163449f85b51272 0x35a36ec90d1152)) (q (w 0x20cc4cc8663158e 0x24e449f85e510e6 0x24c41bb80dc958f 0x179421187a901ae) (w 0x2b1c278893f1272 0x37656386dd093e 0x5ce2c6849f02e6 0x24c4775c66b0ab5)))) (q (q (q (w 0xc0c5bc4f3189e2 0x3a3c14e896496f3 0x2de446081771e92 0x3fc3358eeb0a0a) (w 0x24c449c88a91e62 0x18ec50188c092cb 0x173440085cb12ca 0x5cc2d688a91272)) (q (w 0x3762c6849f01ba 0x135c4e586af1e95 0x3d246718bc10fbe 0x24c447588731066) (w 0x185c35d4965921a 0x22a427889650c76 0x20046ff810711d6 0x5cc2d689390b1a))) (q (q (w 0x24c206ec0dd11d6 0x2b1c27886dd1de2 0x18642c6849f01ba 0x60410c40dd82e6) (w 0x5ce180824103c6 0x23922c6c4251b05 0x4e4280461793f6 0x25962fa84548dbb)) (q (w 0x1ab2501c5f50259 0x46c2624b7986ca 0x23da5e0c66b0a5e 0x17a4436884f1816) (w 0x16d421189d50bca 0x27d43ce844309e2 0x280c75187d29817 0x5ca2c6c58d00ae))))))))) (q (q (q (q (q (q (q (q (w 0x2f0440041738b9a 0x186e30c861b0b9a 0x38fc050866b0b19 0x24c4278858d92ca) (w 0x1f4e27889310c36 0x14024b2c5cd0975 0x39fc6f58413027e 0x21cc42a8361163a)) (q (w 0x24e449f85e50b6a 0x1ab43cf8a8e9783 0x38842cd82ff0f6e 0xd923dbc5b502ba) (w 0x1eda6c1c5b91296 0x4fc02e86b90e12 0x35c54886650826 0xafc60587a90fe2))) (q (q (w 0x23f443988551066 0x360c49c85e50a6a 0xc6c1e447b7927e 0x35c2cc86650826) (w 0x1f7c56287b91396 0xd7c1ab87e50fce 0x1edc4758d331b1a 0x2f04486863b1182)) (q (w 0x1f4c49f85b50bca 0x21cc49c88fd0a6a 0x3742c1849f10aa 0xc6e2128f3481af) (w 0x104e547862f06b9 0x21544198d290ccd 0x141477547b790e6 0x2a46158888e8fa7)))) (q (q (q (w 0xdac48d87d31261 0x8043db87f30f06 0x27d44d28f1d0a9e 0x14d43d683610f3a) (w 0x5ce0b9858311fa 0x3ca42e58f4f1c9d 0x198c33385d70616 0x16320b9c1730fe2)) (q (w 0xdac48d89310a0a 0x16b45de87f30f06 0x23f41b0879d0a9e 0x243429a88eb0b06) (w 0x24340b988eb17ba 0x1a541bd86de82e7 0x2ffc1e687470492 0x5c435686b10ec2))) (q (q (w 0x269478e83651aba 0xd8429a879d13ea 0x141430d8e4e86f7 0x23f41b5891b1e9e) (w 0x1636498830b121a 0x175c2c68bbd11d5 0x1e043f886630cce 0x1eb40b988c106f6)) (q (w 0x24e447e890d0a6a 0x127c419885510e6 0x164406b80dd0b06 0x38746df85d082e7) (w 0x32b4400437b88ba 0xe8a168c2d118e2 0x19402f88670702 0x16366b4846e8747))))) (q (q (q (q (w 0x137428284771e22 0x15c1208ed68ba3 0x136c2d681071eaa 0x27d45478a6912b2) (w 0x136e221849f0f3a 0x18cc6be85c9172d 0x29b423480cb0192 0x1cf43ab87810842)) (q (w 0x1e443b7871109b6 0xc5c359869b00ba 0x223c7478e75053e 0x175c185837b091e) (w 0x6bc30386630cce 0x14d43d6887310aa 0x32e460838109ba 0x262c46b831f0379))) (q (q (w 0x289463384690146 0x32c3f98783158a 0x21cc41982d10c76 0xc6c06b85350f5a) (w 0x174448d838109ba 0x160c47e893902e6 0xc2c14540cb81ba 0x2d94086828f1362)) (q (w 0x28c4c58c3f11ae 0x11a44608ee70c66 0x311c31d8a6d18ce 0x1ccc5478a25031a) (w 0x1c743c18ac513ea 0x2ef43f987f10f3e 0x246c1c080cb11d6 0x5cc221849f0ba2)))) (q (q (q (w 0x14d43d688731066 0x160c47e80d71272 0x26f2065c93101ba 0x23e42f286631332) (w 0x2b1a06ec81310c6 0x32e24f80d70196 0x35e47182451171 0x5ce46f82451169)) (q (w 0x1e745098c010e8d 0x16647328a40837b 0x130c2e883c11236 0x23f426e89390a6a) (w 0xb463b98a728517 0xb6218dc2450f95 0x278c07f837b844a 0x2fbc0de87a88843))) (q (q (w 0x90c29a81770526 0x154c4e68ad0837b 0x32e065894689b7 0x242a2e8c2731231) (w 0x8b45c9461b84e6 0x32e0658eb08e23 0x4ca0b4c1eb02d1 0x1e4c3548503006e)) (q (w 0x2dea01bc6ad0d5e 0x1254158809b0296 0xb8c1228b048137 0x1c6c46245038622) (w 0x140c47446a995fe 0x1e460f18d3c8e37 0x22fa3c9c6331595 0x29e417a471b8e36)))))) (q (q (q (q (q (w 0x268c17a854e8f5b 0x385c3d647b78a6a 0x1d063a0881c8f5b 0x523e9c08705e9) (w 0x142c3384999816e 0x26f62f986709363 0x273619188110029 0x29064718f3f19c5)) (q (w 0x2da253cc3250ce5 0x92c1644ac79dda 0x2d965538afc9597 0x241c4808afd11dd) (w 0x22c4217831a96f7 0x22e25e0c8ef11e2 0x33b42ce4bef92b2 0x1ab40e987610b36))) (q (q (w 0xb8408b81ff05ae 0x16d469d801f07d2 0x45e5358aa31512 0xe8e43683a310c5) (w 0x338c16385ad1895 0x167617389f50e66 0x235a4c5c98b1501 0x17ec3394a819662)) (q (w 0x16d4553828a97ff 0x141c77889bd127e 0xa2e06589310d02 0x1f9454489bd127d) (w 0xc9446b824b0e26 0x10bc68f89bd85ce 0x2b1c48d828b121a 0x32c49885070d02)))) (q (q (q (w 0xa2e47589390a6a 0x2b1e12582ed1649 0xa2e06583230515 0x45a592cd350fc9) (w 0x45e3ce89f50f6a 0xecc065828b1a3d 0x12f4104428b8196 0x30061f984c8897b)) (q (w 0x239446882e71595 0x2cc44c387249597 0x24e2633c3811817 0x47422e4a819502) (w 0x2ee629e8bb8995b 0x33b609683050029 0x2a7c26483f30989 0xa9c05f407b80f6))) (q (q (w 0x2a7e1f48f22817f 0x1c1e198812f0e0d 0x229a68fc3250cf5 0x246a699c8d51662) (w 0x1d41a64c0d981a 0x1c4c0ab8ba3067e 0x92c18682c9058e 0xd3642a883311ae)) (q (w 0xb9c671830d1cb1 0x347c46b8d358496 0xd326c1c4c501da 0x1e7c3988a0905ce) (w 0x3b643f287df1a3e 0x24e429a84cb0ca6 0x250c2df88eb0b22 0x16fc47580cb1b06))))) (q (q (q (q (w 0x396a1a6c28b1286 0x5ec18780ef0492 0x1bbc025869b000e 0xcf42028ceb0ece) (w 0x28243068bb907c6 0x1e7c3e387b903ae 0x1f9c79b8aed046a 0x338c1738adb0fca)) (q (w 0x14d443988551066 0x24fc2d789390bb2 0x16240d7834d01df 0xa2c475849f1286) (w 0x1bbe04787d2869b 0x3bc1a686010195 0x6bc4758943093e 0x3712065c28b0b12))) (q (q (w 0x1a7426440ef848a 0xe046e2428b8986 0xd841258686869b 0x245447b88d10b6a) (w 0x319c44d469d920e 0x24d23e9c8ef1192 0x1a7659188e50d3a 0x92c4638bc71bd9)) (q (w 0x17ec33847d38fa6 0x360e6cd80ca98cf 0x36fe48485e5121d 0x371647c85e511fd) (w 0x2eda4cdc99b1185 0x1fd43328edf06c2 0x28fc3d489850f3a 0x179448b4a3f9646)))) (q (q (q (w 0x35a41454bb7923a 0x12045088e3f88de 0x22cc2da8ac69c9f 0x237448488c91136) (w 0x396e1b08e849cb3 0x371473fc5b50a1d 0x3a1647c88ff11b6 0x24244878dbf1cfd)) (q (w 0x2a5c4c94e7f91ba 0x2a8c3cd89a70702 0x2edc287499386c2 0x16d44c9891d11be) (w 0x2a5e2c58cce9327 0x3a1c4cd829d1ea5 0x291c54b85c70c72 0x3d242178381147e))) (q (q (w 0x229448b8b331df2 0x2504415885110de 0x3a1473f83611326 0x16042bf8e4f1057) (w 0x3b2a4c9c0cb1b06 0x24d448388f706c2 0x32c2bf899311ca 0x6da4c9c0cb0c6e)) (q (w 0x6de01983190536 0x16d42f2850f11c5 0x266e4c9892d1326 0x24ca211c4230f51) (w 0x24ac4c98d831336 0x17ac4b649939326 0x3534392855d10be 0x2a5e71f84709337))))))) (q (q (q (q (q (q (w 0x264c51c858106cd 0x219c4b643678196 0x35344cd838106fe 0x18e4065496d8a6a) (w 0x2cce31c86ba9337 0x26926c1c361036d 0x9140bb87cb0f36 0x302e605887a9c7f)) (q (w 0x2a3c673813b12d9 0x1dfc3528ba51e92 0x1e743ba89cb134e 0x1d5c3aa875f1016) (w 0x14d46058c8f036e 0x4ee1b083810622 0x3d323afc24b1999 0x22cc56a829d0622))) (q (q (w 0x205c43288471136 0x2bf43308b0492db 0x1d3c38987a90b5a 0x7d41228bdf189a) (w 0x10bc1c083610a6a 0x2b0a605c2e7160b 0x227445a829d048a 0xb9c29a8c0b199b)) (q (w 0x22c2605c58112da 0x302c44c8bc117c2 0x2f8629a85810afe 0x291c5e584d71ea5) (w 0x3d2414e82f70c16 0x22bc6ec838106c2 0x2374745884311b6 0x203c43088df112e)))) (q (q (q (w 0x160429a899b17c2 0x15fc4c983671c9e 0x2b2413f43678196 0x32c31b83669593) (w 0x264c51c893306cf 0x38fc4614be18196 0x2f847278c1b0c72 0x23fc2c088ab121e)) (q (w 0xd9c29a88ed0afe 0x18dc06589931472 0x29d441443678196 0x2454444829b0156) (w 0x185a414c8e50496 0x3d3230bcaad1452 0x23947828f21053a 0x21b442788271146))) (q (q (w 0x24ec2c08a759176 0x264c51c899b0196 0x29c21b3c3670196 0x3a6c47649939d66) (w 0x243c4c988fe97c3 0x338a4c9c5bf04e6 0x16fc46e8b7b15c2 0x237c6f688da95c3)) (q (w 0x23fc1b08ebc9817 0xd846a44e3f921e 0x38fc139861b11f6 0x243c1b088fe9a93) (w 0x24bc13989329cff 0x2a5c3258a269d0b 0x17644a04e878196 0x361c48e4ea394ca))))) (q (q (q (q (w 0x1752759c90f11fe 0x283c60d4ebd8802 0x375412287131d1a 0x1f943ef879f1396) (w 0x306a507cbe11e2e 0x23ea765ce8d04e6 0x3b5e48c890b1bd2 0x30d276ccf0b1289)) (q (w 0x30d676c8be104e6 0x1325ccc2931731 0x17241f384d9099a 0x1d3c5078e670fe2) (w 0xd84188824517be 0x3a3447d88bf0a6a 0x251441788711216 0x2f844c98be11232))) (q (q (w 0x306c1b0874e809b 0x9cc2df890f11fe 0xd9c61a43e78a6a 0x39dc58e44cd9336) (w 0x1744139861b11f6 0x242c58288fa9327 0x9141f38919128a 0x2f841f3c1f505da)) (q (w 0x299458e4a0f9a92 0x2c164a2890b11f6 0x3a8c4878b1d11fd 0x283a582cb0504e6) (w 0x13342c28645152e 0x2f02266c3670196 0x1f943ef879f14e2 0x283e2df853519c6)))) (q (q (q (w 0x39de482892f11c6 0x3b664858f1f11b9 0x3b7e21780d70e25 0x9146d74ee78a6a) (w 0x1f947738daf916a 0x3b9e2df858519c6 0x161476c892f11c6 0x19345804e779cee)) (q (w 0x11bc1c58a27002a 0x3a1c75c84850176 0x2b844854b018196 0x23ec4f388be9df3) (w 0x14d447489191d1a 0x16fc5078c0a93cf 0x302e2eb8ef913ce 0x3a344538bd7117d))) (q (q (w 0x224a77cc53511d2 0x28242af82450362 0x1f943cf8ac50e26 0x16fc29a8ce3167e) (w 0x6c66d7842f05ce 0x6c444b8ecd115d 0x175c76c8ef90b7e 0x19c46058585167f)) (q (w 0x39dc5b6867f0616 0x32c4cd83671602 0x175c6d84b01899a 0x279e4f3892f1b5f) (w 0x42c1ab835f0739 0x3aec4b08d9100d6 0x256c1488d350fca 0x211c45988c911de)))))) (q (q (q (q (q (w 0x16fc4d0881710ca 0xd7e29a8a0f05ce 0xd844718daf1bd5 0xd7c46f88dd11b6) (w 0x266c1b389e70b7e 0xd7e58084cd0196 0x22cc44d8ac71191 0x19fc773439d91ba)) (q (w 0x19c41858b3e93cf 0xe744f38675141f 0x16146ed8ef90b7e 0x13341b3835f0196) (w 0x22521afc99b1602 0x1e7c3948acf1bbe 0x24bc2df8ce30fca 0x19fc41289a11bb6))) (q (q (w 0x161475c80a3144e 0x1334580835f1d0e 0xd7e4cd83670196 0x1102038c30d00e1) (w 0x18dc1af439d82e2 0x1fbc418435f8196 0x398c4c3874c8883 0x1d361af892a899b)) (q (w 0x113c26c808719a5 0x5e42178d8706ba 0xd8460989150a9e 0x1f842c288f71c9e) (w 0x36343f2879f0eee 0x213c41380cb0b7e 0x23941b3893710da 0x1d341af893b06be)))) (q (q (q (w 0xd7c483899b1176 0x2db433f8db286bf 0xd7c065874d06cf 0xd7c31b80ca86bf) (w 0xd7e2d78b828197 0x23d23a6c5af1561 0x306c59347ef9906 0x209646188ff1156)) (q (w 0x112a4c3c53517ad 0x2ec50d499b9922 0x2b1e558889293cf 0x22d444e8e5d122d) (w 0x22fc4f48d329603 0x27a645388e9126e 0x266a59fced7126d 0x6f44674b8386c2))) (q (q (w 0x24cc45c88a1125a 0x14d45c141bd920a 0x153c2eb85969707 0x25f41b08afd1cce) (w 0x165e21785350e16 0x2f5e5de8bdf0fe1 0xa444f24c91885e 0x9441298cfc99a7)) (q (w 0x1ddc38986bd0896 0x37f43f285eb09fe 0x10bc29a89fb1e32 0x1d1c3938bb49a67) (w 0x13fc6204daf8496 0x2ef44ac8d5f0042 0x1c4c3f887e5156a 0x18e445c80d717be))))) (q (q (q (q (w 0x21344118913085e 0x14d4471890510d6 0x2a5255ac92b1266 0x31ac0fe4bdf86c2) (w 0x31ae14f808d1883 0x7f46d8c7291bbd 0x11c414880a31b67 0x221c6188489119e)) (q (w 0x18e445c80d718d6 0x24cc1738311156a 0x2134435890511c6 0x1c4c0fe4ab59046) (w 0x371c21683be9bb7 0x122454b84990072 0x234515442d8196 0x22342c382ed052a))) (q (q (w 0x161e4d088bf11aa 0x2ad26f5ce851255 0x32745984e639b36 0x32e44ad4e678496) (w 0x22e429a842f1cef 0x24ac49780d71226 0xe72742ce63120a 0x325c504854f067e)) (q (w 0x1e7c38e8713053e 0x91421687e51102 0xb9c2df853512b6 0x211c459890b1db2) (w 0x398c24f88dd102e 0x39321cece8508be 0x221c17385bf053e 0x238c49780d71172)))) (q (q (q (w 0x2a9454b8489073a 0x24ac7428ab51cc6 0x2e5c2238d38873b 0x161c3f285bf0e26) (w 0x268429a82e715ca 0xe7631c839c885b 0xb22223c16b1349 0x27ec2c3cc49137e)) (q (w 0x1e744fa8733151e 0x92c14c897b0e4e 0x23bc480853505ce 0x21944408de51192) (w 0x165a4dfc907102e 0x220c18881fd158a 0x224441d885910fe 0x212418881fc954b))) (q (q (w 0x2f042cb8c1b10ce 0x1c6438e89850f96 0x2a9404682610e3e 0x6617385350032) (w 0x217c420831118d5 0xa4446c887b1016 0x36ba405c2e70032 0x21e445a8aa5885e)) (q (w 0x366c40588c3115a 0x125c24084931342 0x18e429a86830ca2 0x14ec04187069017) (w 0x2a245658c49058e 0x1d1c39f84d9089e 0x185c3ba89f50e66 0x25ec1b087270e52)))))))) (q (q (q (q (q (q (w 0xc3414c824b085e 0x234448a88f705ce 0x125c4df880b1112 0x1a0c32884930902) (w 0x185e24f839d0196 0xde2405c32516d9 0x2b146348a2502d6 0x25b418881fd06f3)) (q (w 0x2404487829f0702 0x2194423888111de 0x6255ac03d102e 0x30bc2cb4019848a) (w 0x14d443f8883085e 0x2ad400c829f1783 0x3c146354ab5848a 0x21b448388891276))) (q (q (w 0x202c55a8827109e 0x18e40fa82e7048a 0x194424b84810926 0x1d7a55ac0cb0d06) (w 0x247444888d90702 0x185a3afcc1b11fe 0x2f0230bc39d156a 0x227255ac87b0496)) (q (w 0x2f0652988cb1b06 0x732006c2a10019 0x225c0c6879d088e 0x29fc1958cb50f02) (w 0x111e1c085350156 0x1724617ca471ea5 0x23b453787770b8e 0x202c04689fd053e)))) (q (q (q (w 0xf422388c503ea 0x21f44218861101e 0x237c1c08535092e 0x124c46d83610902) (w 0x237474586830ca2 0x1944240861711ca 0x111e1ce86830196 0x242230bc49f137d)) (q (w 0x2c8448785b51472 0x22cc4b6889b048a 0x125c30b82a9055a 0x241c14784930902) (w 0x27cc39349bf85ce 0x243a4f9c88112f6 0xadc4b68e591472 0x27ca537c8dd056a))) (q (q (w 0x185c21385290996 0x23246f2824b14de 0x26fc173828f0d06 0x185e483890111ba) (w 0xab44b6880b121d 0x185e46e86170552 0xab43948ddf1191 0x243c188896d03fa)) (q (w 0x18e40fa8db9048a 0x26fc30b84710146 0x219440b88dd051e 0x165c4634617908e) (w 0x1d1c39387a912f6 0x1f4a4b6c42f0a6a 0x175c4b689a10566 0x2db451c89910616))))) (q (q (q (q (w 0x1f4e29a828f0d06 0xacc463813b1129 0xc444b689a10496 0x10bc3e9813b8ebe) (w 0x125c55a8535051e 0x157a3e9c6830926 0x257c39888b500e2 0xacc1a1837f134e)) (q (w 0x133458e874f0f36 0x245c2eb8dab1546 0x14d41478a391322 0x92c1b088671036) (w 0x22d2038c8cb061a 0x1d7c5e08c6b0566 0xb9c125830d00e2 0x219c4248a531196))) (q (q (w 0x125c55a87d31036 0x185c34180cb0926 0xd0e29a839d088e 0x14c429481250299) (w 0x5363418427024b 0x366c0a6813b1569 0x14d414786830196 0xd2c5e4413b885e)) (q (w 0x384659837f877a 0x1a0c2138a4f0a52 0x13342cb8514899b 0x26843a387270f52) (w 0x10bc09d82b5056e 0x14d430b86830196 0x22d4159889c8277 0x1c448e8c6b036e)))) (q (q (q (w 0x220c0a688f106c2 0x2124433881b0d06 0x232c125830d05ce 0x133466688f080e3) (w 0xb9c03882b5056e 0x32c29a83430276 0x1c61ce84470c2e 0x22ec15988291145)) (q (w 0x23dc44483611956 0x24541478493092e 0x24ec75586548277 0x27d43a38b231472) (w 0x6de17387270e52 0x29d449d8a390d39 0x222415a82b7099a 0x10bc09d81b712f6))) (q (q (w 0x2454173830d0496 0x1a0c065807111a2 0xe742238617051e 0x1dd44fe88ae80e3) (w 0x29fc44b87810566 0x4ee1b083810656 0x6de46d84930299 0x237c472887d0276)) (q (w 0x225c28c88da8277 0xadc26688af1342 0x14d409d8497056a 0x1c44728e8b118a) (w 0x111c30b828f0196 0x3d1c5f94071873a 0x1d5c3aa84d909ae 0xc445238c8f1a66)))))) (q (q (q (q (q (w 0x230c44985910702 0x20fc42e88791162 0x202c00c882b100e 0xa3c34180cb085e) (w 0xaa417382af0c2e 0x1c4156839d0926 0x3334529413b888e 0xab41ce86170276)) (q (w 0x111c03882a905ce 0x53400c413b8a6a 0x32c09d81f51016 0xe7430b828f0d06) (w 0x111c03882a9055e 0xd4c2498c2a8033 0x9140068d4311ee 0x22ec4518889085e))) (q (q (w 0x185c1738019122a 0xabc15682a9073a 0x6622380711a22 0x225c43e800d036d) (w 0xabc00c8e8b115e 0x185c03882a9055a 0x49200cc39d088e 0x12047278427099a)) (q (w 0xe7434180cb0032 0x3b1447b4019888e 0x245445d88a31112 0x21f400688da80e3) (w 0x10641da413b912e 0x1574306835306ee 0x2b143e384930a9e 0x1f943f38ae10f3e)))) (q (q (q (w 0x19fc33886550bae 0x14d42df890f05ce 0x2374483890b0c36 0x6de00c839d0196) (w 0x223446a8d57117d 0x1f9467185bf128a 0xcae21789a10e26 0x32c328867f0c72)) (q (w 0xe7424981b70032 0x1314574888c8687 0xb2413080ed011a 0xcac5b6830b03ea) (w 0x1f2c39a87e50e32 0x10bc17389a10e26 0x6dc00c839d0c72 0x14d41a1828f0a6a))) (q (q (w 0x1c743d689608657 0x195475d87e503ea 0x16fc173824b0532 0x219c42488cb1106) (w 0x6dc00c832b1232 0x283c5b6432b8a6a 0x194431c82ad186a 0xd0e00c839d0196)) (q (w 0x16b42df871b1289 0x1c4c3f28eb519c6 0x18e40fa82e7048a 0xab41548c34888f) (w 0x19fc76584468a33 0xcac1a1c343088f 0xe7424980190a6a 0x92c14c8a8c8657))))) (q (q (q (q (w 0x18e41568f208b2f 0x91463546178ca2 0x1c6e0fa869d85ce 0x185c33f893b1e0a) (w 0x1c74394859711a2 0x16fc17386550fca 0x21b449b89151112 0x32c1958827109e)) (q (w 0xe7424981b70032 0x19c42eb81b08657 0xadc15a89e9186a 0x6dc00c80cb0ca2) (w 0x6c6195839d0926 0xdfe292837f077d 0xe7400c84470361 0x6429a83430a6a))) (q (q (w 0x13120d8c39d0926 0xadc01c865106fe 0x34d45c480ed1146 0x1fac352849311a2) (w 0x29121a1c5bf19c6 0x3c1401c82c906fe 0x7d449d8f21048a 0xd0c30b867f0c72)) (q (w 0x1f943ef871d0e62 0x24dc2df82e719c6 0x32c249832b0362 0x19c20d8c019073a) (w 0x18e402686391816 0xf9c6a4404d8032 0x641ce804d0cfe 0x1ac3c6404d8362)))) (w 0xb9c1868d35058e 0xcae67187df0e62 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,15089733908562725355524),(4,999919526551707802),(5,9445854494552153841833),(6,3136315827835799674905),(10,13020446866),(11,4746613749671752969906445811007544),(12,75264524637604168913813690),(16,3113005),(17,188186834760201105790816354310),(18,1085498367583641769),(19,831994842449396930543895257113),(26,145138219417609),(27,209532385112560134757971849019156937063467977046884356),(29,11275534473),(30,13423018121),(31,13423149193),(37,15089778950057228369924),(38,5050889510830800836892404120084539),(39,1540278906820091926),(43,13691617436),(46,1824000732051931142),(56,569517102982132678900369375317),(61,1053964373293457555),(72,10182836931263069331474),(73,10182981046451145187346),(77,8301940156211544694937),(79,810733705035423890),(80,129758010237125),(88,193134967733996863837343711238),(89,13208364209366475989071),(90,873798943896707223),(95,7896039730096213516434),(101,1049465171914481850),(102,129205368479898),(106,855784545655660693),(107,123157786034227),(110,579425458999455453097990242376),(116,534854176828936405283429826696),(119,34156102471260894323499061),(139,1032511513009239970413812596752),(140,130869614444426742494085140),(142,12483518613),(145,886435798775245886824387584052),(146,9445746397715736690840),(147,103915929829525),(149,999919526551707795),(150,130857723322531),(152,210015244001311),(153,10330604554030355259400),(157,495232236963554792860790767669),(160,130869688371029469389119510),(164,1297054836638056472),(166,75264524615086170575544472),(168,11584821019808027197466),(174,1342104577746755623),(180,1058448727910678691),(182,106663500767381),(185,963872586918969395),(189,10773132750418941878306),(193,98967523492005),(194,8228243272802927886523),(195,98967322140834),(196,98967590576290),(197,98967590600869),(199,1148550411634155686),(203,1324087979945549858),(204,1324114368224616482),(216,5050889510830800836892405127397435),(217,970644126849359521332597170201),(218,1333094629511577608),(219,616563660990087992784717299796),(220,1333096279584350225),(222,628944270382516843665996185703),(224,103915929772188),(240,990912328102264981),(246,837769594772381754),(250,2039860),(252,96725429042773705840017453),(253,1342130966495592491),(254,1039908018682140691248810344452),(258,1914088669464338473),(259,11476992165),(260,104466155413658),(269,126945844707777990367838261),(281,1441185969377484841),(284,1369155862660481064),(298,1715922041402204228),(305,129758144553147),(309,15705309283),(311,136905304703060),(313,8523751527),(314,1474612),(318,11437233557519181594646),(321,1540300897656692758),(325,999919527357005975),(352,948296226305775547653221400635),(353,75264192537638754862809224),(354,1896066026765459524),(358,6369414459848786694579663816376346),(360,15200531495736849113113),(361,115461787800179096280883294),(370,21103076649220553042591711637287256068),(372,1896063277382287382),(378,210470662604424519479910858758),(385,112162871140533),(386,77077728922101723442667667),(387,14228742341),(397,1860040527677186101),(404,572017632996999260),(405,9865983570145487900807252475611580448727508238340),(413,229253677752355),(420,128451984265228652957433923),(422,34156102471263643907989554),(430,1531270608053706825),(431,572019282264178729),(434,25501802541),(435,1148554809278447835),(436,39881586526911834102938031823738617940),(437,12618036868861838139465),(439,112163609419970),(440,14094366414690983927902),(441,116561924366530),(442,116561924391109),(444,38458348969188317341403284571224584993843634552836),(445,103366643769498),(446,12618144951404268740681),(451,12027664488512367419458),(452,12027736546106405347394),(462,75264118782212949539455162),(465,1477307135977652241),(466,101561870416186148748034056),(467,1071983718196330642),(471,1878054926186668087),(472,136354274697429),(473,140204377366747),(477,208914457788469),(487,8191345281054673428652),(492,631424684523288057319761051863),(498,101716705083529),(503,131956429430987),(504,136351656140851),(507,123160135106733),(509,9445818464106941358256),(515,13208364209366475874383),(520,1441214007326736429),(521,1603468390025502793),(527,1513254010252525640),(528,120409141239965),(529,1616914326714433643),(534,326701980486847176440612979719004148400181),(544,18740564065547416613814310),(553,1531274456545697812),(554,130857723322541),(556,132506923286715),(557,8781505963632073457833),(560,1148547113099509926),(572,1144046262451945581),(598,2231332483792551053195901590274098),(604,31606021166182012653198222890172974050588663791620),(605,132506990764219),(606,8228243272801384358061),(614,41377110003992175093813712289237770393),(621,3615868116210773565476),(625,999919528095088794),(627,123709890928812),(628,140202632249531),(640,28715309017133161539305478),(641,15496328000629222367285),(647,69826371223611),(650,93700237423229859704143944),(652,76775977105043837517488231),(656,140203572158637),(671,2576121065234798348200332058738692),(672,1612349146650714147),(673,140203504656538),(675,1878051627853299762),(685,8670969634721742938284),(689,108207494832516212732911654),(707,4237568997827772171462770621338113009332125700),(709,1896144101419352132),(710,8486502191785355862216),(711,77078171666485189002461382),(713,1039908020416364322709259640882),(714,163834548215851),(715,1396163717200535577),(718,15385656543381857722418),(719,71637525696214962395234467),(724,954862088324022309),(731,195720251088973),(732,195720250826797),(738,208914793062445),(743,16108069098),(744,1080981566836760662),(759,311994441502579288905561014278),(773,3615976216347537866788),(779,6247616058489021201484042937876539),(781,1080980467325132884),(794,237501088940082),(801,75263602169766953224446100),(814,1720444884026613847),(820,779216205366214819),(821,123709890977964),(828,129758144200891),(835,3984938120519206076466),(838,14351864145614343290884),(839,27985281077),(840,14499438098204019703812),(841,1769969080590188548),(842,14647012050793696116740),(843,14942159955973048942596),(844,14794631044877875544068),(845,1842015130561413126),(846,2576076488210967817020008919252996),(847,1787985129843777570),(848,25692699261632521009700884),(849,1677910021),(850,3547457),(851,572016532612939831),(852,1720477324451766382),(853,3252489),(854,14315015698961427202052),(855,14499483139698522718212),(856,14610163604140780027908),(857,1805986333542449158),(858,14942204997467551956996),(859,119988027662287466500734994),(860,1751943138014003206),(861,1144037462735388731),(862,1783468335405596678),(863,117570176023058208151322642),(864,129660910084843282132140099),(865,12544168821175697711129),(867,3252501),(869,13135613054937746448420),(870,9408956502256828285150),(871,138665908974827849842021269512),(873,3514649),(874,2793753),(875,3186971),(876,209465488687166),(878,28715309017133161337978886),(879,126034132625999394608021571),(882,23575271102717517331824646),(884,3219749),(885,3252517),(886,231452701007907),(887,25692219556204164505796614),(889,3252519),(891,138665908974841367788668502024),(893,3449129),(894,130305551278274),(895,3547433),(896,3186987),(897,3219755),(899,3568263526443546791099684667418792828747341842),(901,233103042428978),(904,1080993116877045951),(905,231453774987314),(906,235302065684530),(907,3514711),(909,5050634453771205750954822878674948),(910,3449141),(913,3547445),(914,13208332681418425950249),(916,3449143),(919,3547447),(920,3383611),(921,3416379),(923,3547451),(924,9408956502255888482475),(928,38387342839901100647579680),(929,3383643),(930,3416411),(931,229254751731762),(932,3219787),(933,3318091),(934,1657386792662163497),(935,486442641329258546),(936,3252551),(940,3449161),(941,3481929),(942,3514697),(944,3187019),(945,106663500726277),(946,106663500726279),(952,999919527357005970),(954,3416405),(955,3449173),(957,227807264501303328064137478169),(959,3383639),(961,3449175),(963,106663500726289),(964,1544791303614152742),(965,67707815594504740886708360),(968,8670956106328527184019),(969,93090424430648536030543897),(970,9372026979811073187903),(971,1053965466630742119),(972,1035934577795940454),(974,3416421),(975,3449189),(976,15704367109),(979,3023207),(981,572017632728244265),(985,9445818460808339390640),(986,3416427),(987,7220805245081456353340006162628614),(988,3481963),(989,76775423657683430598312062),(990,1071984270166769833),(992,77379554481080115716653208),(994,11363640238757300838436),(995,3481969),(996,873797294629208116),(997,227055728476210),(998,900826588974825544),(999,15503769771),(1000,1144020968852832382),(1002,873798394140835894),(1003,954869784503271508),(1004,963876983758012502),(1005,1080970574069645424),(1006,881501563540767069599198150660),(1008,1080956278068961333),(1009,195719982325801),(1012,1715922041267961876),(1014,3137905),(1015,13135090696756478697557),(1021,995399983804268701),(1022,1071985916615409820),(1024,132507057873052),(1025,12765570287955625025562),(1026,8781708647608557986005),(1028,1085498367852232860),(1030,140200350539946),(1032,1071985916682657955),(1034,8892402629444485013660),(1036,195717969240100),(1038,1720444883825385534),(1040,102816619462819),(1042,42207329826773290011733107440286924885),(1046,130857655943341),(1048,1396149973036736550),(1050,11363685296194319745077),(1052,107597534220988089853354004),(1188,70125113957521374682841241),(1189,3121509),(1190,22885007452),(1191,1765453936896114694),(1192,193138594659056679163395096580),(1193,2089281327771555914135819929124868),(1194,123159531028549),(1195,1144046262183952436),(1196,25502253109),(1197,25502294069),(1198,1720444884026351671),(1199,3383607),(1200,15532644931812305838116),(1201,1541626551262151142884897198227460),(1202,132506923262125),(1203,14124589081768713752801872549542674436),(1204,1062978719374139562),(1205,13208377722364716572713),(1207,195720317820963),(1208,1040442028197167250),(1209,3800452668132514504777),(1210,1878051627853299732),(1211,69958594530104525375331509517569540100),(1212,1764723158218520291320311362822164),(1213,93694961032856553415655449),(1214,3481957),(1215,3984978655114875707442),(1216,8117553793464096211090),(1217,999920078253678739),(1218,3481959),(1219,463915845555757097),(1220,1008905282778734613),(1221,1148606808949327275358136940518730555954610180),(1222,1067474072664383642),(1223,1053968771675201647),(1224,1148554810352320734),(1225,4868347821979825846333459447775335),(1226,3121515),(1227,60480320782389),(1228,968380583385440407),(1229,3615976216347537866802),(1230,1630365194897940522),(1231,38386863039906499629850649),(1232,102266796671027),(1233,195720318345252),(1234,1603335349118509092),(1235,3383655),(1236,1387141124581662756),(1237,1612347497383649359),(1238,873802793664045202),(1239,3137917),(1240,1153061708313092311),(1241,12101528030948740333576),(1242,1040449724912836774),(1243,4685968447310783823910),(1244,3137879),(1245,108211478892380371997573199),(1246,5192928282917156319125358932279355),(1248,1085496718383702182),(1249,195719982514212),(1250,13208364209366475857993),(1251,1148538315932745878),(1252,11437733460926311882802),(1253,3383679),(1254,9408911463508822417554),(1255,1071986469458739431),(1256,3357690259822816436249),(1257,2924885),(1258,23891640325),(1259,3514709),(1260,1040432131384615062),(1261,1013431976647631002),(1262,209465488818238),(1263,8560118005452407857288),(1264,1148541614467752086),(1265,986391685037899933),(1266,1030031402612367521627907743794),(1267,118209849516179),(1269,1153054011597586640),(1270,572017633064091710),(1271,1040432681274646678),(1272,11437553315291882373142),(1274,3416445),(1275,1153061708514517182),(1276,169881123831858),(1277,25502122043),(1278,12544177830023884349465),(1279,968391031162069145),(1280,4685981960860928294960),(1281,132506990764195),(1282,1720444884227965007),(1283,1860056470931521615),(1284,195720653889572),(1285,210015244378174),(1286,2629943),(1288,1013430327178879126),(1289,3416373),(1290,210015244394575),(1291,11843079942089057124372),(1292,25502294076),(1293,12349530262),(1294,1121527164602867913),(1295,1148521271623344282),(1296,1071984270166646953),(1297,4169446090902021226537),(1298,196819494158374),(1299,17181958366),(1300,3121493),(1301,14056689230934203318292),(1302,23891599365),(1303,186923084324884),(1304,1071986469458428050),(1305,1720444883556876367),(1306,986392784549527699),(1307,25502294108),(1308,1148554810352296158),(1309,12544168813477774123033),(1310,25502294075),(1311,5152311464786966388432274710929470),(1312,208922914586810),(1313,2941285),(1314,122060556427291),(1315,4685936913318104653894),(1316,210015244501047),(1317,1724938037488025636),(1318,28186648629),(1320,121510263562434),(1322,1121520017173307590),(1323,130857454854307),(1324,132506722295971),(1325,70126220762173494508462216),(1326,486442639785631785),(1327,1085497268340850919),(1328,3984960641266122113097),(1329,23958749276),(1330,1080992568865448047),(1331,11363577188362316300313),(1332,25502122037),(1333,25502244956),(1334,12618036868861838114889),(1336,1603343596663775305),(1337,12544200349122673680409),(1339,1441184320042999840),(1340,140754603065527),(1341,25502244917),(1342,11437260579666835972118),(1343,12617964804669589348377),(1344,11438098344863561375785),(1345,8670843508090297680018),(1346,127006143709347),(1347,1544788553761251383),(1348,25502244924),(1349,11437247068867953836054),(1351,195719647043657),(1352,1116994424561541144),(1353,1607847196761096233),(1354,126451018399804),(1355,69521425968616984666505402),(1356,486442641329111076),(1357,210563725279268),(1358,3984938119419493163028),(1359,195719647174733),(1360,8634076146574323974338),(1362,38387010726462824154325017),(1363,140754602934383),(1364,1720444884228071518),(1365,28412966877251568434323481),(1366,1531274456680013892),(1367,8892393620597372223599),(1368,1657386792662171689),(1369,12617996332616565317657),(1371,11363464596172608708628),(1372,3615985224646304251954),(1373,1860040527677153333),(1374,2810167),(1375,1612349146650828835),(1376,65289927183393321821347976),(1377,242661940067096226279310377001),(1378,3449191),(1379,111227816989079286699622452),(1380,14130485214428430385174),(1381,94909163179791889702830106),(1382,572015983461122086),(1383,1603340847884443689),(1384,1387141674270367780),(1385,1612350796187099206),(1386,169328750534697),(1387,209465488818270),(1388,25703448636),(1389,62129789435952),(1390,1724940787072729168),(1391,3394471156330082484265),(1393,195720250826793),(1394,208913383776309),(1395,28186476597),(1397,3394471156330082484260),(1398,4169459615447818666026),(1399,195726291075170),(1400,8634076146023561388179),(1401,208914793455708),(1402,132506722296006),(1403,1148554809815392446),(1404,4685981949314378358857),(1405,1603343596931948585),(1406,1612349146651091017),(1407,210015244632123),(1408,70730056464659653896028246),(1409,9372026982009962094644),(1410,5152326321277028174817345934254150),(1411,9187528011130492125392),(1412,202317723713616),(1413,572016529995374614),(1414,102265051635863),(1415,208913316880444),(1416,572007733902352406),(1417,508967238280904784),(1418,508957341132669001),(1419,1657386792527724585),(1420,3984938123267783753778),(1421,11363464597822077575204),(1423,15705137349),(1424,32644797429120939409686569),(1425,15705358435),(1426,1715931938080702534),(1427,29622077164319030540410921),(1428,9445881516150992011433),(1429,140754603065531),(1430,140754603090107),(1431,1396148323836420134),(1432,1396172513293557801),(1433,1144051209583525947),(1434,38387564232380472663433271),(1435,1720444882482872351),(1436,1720444882482815007),(1437,11585127268431583174682),(1438,1040435979876753577),(1439,594280739987771709756495724636),(1440,981901272838471763),(1441,9445854480807251869865),(1442,7969898772228406386757),(1443,1148548761561784510),(1444,1058450378654703779),(1445,1720444883825385566),(1446,9445854480257496055977),(1447,767592950577760924499639156758),(1448,1148547113099706558),(1449,27985281084),(1450,25703579708),(1451,7822104082230603603991),(1452,1058466322244468931),(1453,116560313409685),(1454,1153058407294771353),(1455,129205368488123),(1456,28412966809694825110355993),(1457,208914793455676),(1458,108208306737015008109715529),(1459,208913383727133),(1460,1153061707440644286),(1461,140754602672223),(1462,1148554809278423230),(1463,104466222637229),(1464,12765556773307848146970),(1465,8781505965831096737958),(1466,8043735249083731468372),(1467,15532428756830967447588),(1468,117279824370417759823200260),(1469,108207347321670099442450516),(1470,125737435788852380123512885),(1471,70125667467947571359850649),(1472,572019282264227881),(1473,3800443657084633423922),(1474,112712626897052),(1475,1008927826794487988),(1476,1441214007125401641),(1477,1342104578082299938),(1478,13208377722364716834889),(1479,130857454854313),(1480,1387141124581662761),(1481,1080994768224878794),(1482,58827899052073),(1483,3984766966688788135956),(1484,508939197177307177),(1485,74962256325246108887744678),(1486,8855509141298811019459),(1487,8043600154838470156311),(1488,93094003535909572592468022),(1489,163834346430501),(1490,100066833662009),(1491,1157557611157856458),(1492,1720444882952609847),(1493,16108044397),(1494,195720318378052),(1495,1720477324451766366),(1496,104465954169003),(1497,1080963974650716214),(1498,11437553330685045260313),(1499,9371999949412451016790),(1500,13355951675504417628234),(1501,139653681234029),(1502,210015244501051),(1503,16175128745),(1505,130857387475107),(1506,72846377827951733141864608),(1507,128655075156022),(1509,15532464787827211018276),(1510,11437260581316170539046),(1511,1144037465285902431),(1512,126458199302230),(1513,1531274456545771597),(1514,30830375736082308503060484),(1515,4685914399168258334773),(1516,210563054059570),(1517,38387010757986372278476850),(1518,228706942173243),(1519,1035886743872151612),(1520,1144046259230531642),(1521,1144016572148334655),(1522,15121510078609214046209153087049875460),(1523,11437553315291949621270),(1524,3137857),(1525,12175278980096028401733),(1526,1845904795555053733128031566872580),(1527,208922243137644),(1528,968378385838825625),(1529,562167573737144375381204210022444532023300),(1530,999917878961954969),(1531,999917329071923353),(1532,69516998114954769623924764),(1533,14647124667723489001476),(1534,6198790602642570936341),(1535,140754603090110),(1536,999920628009640090),(1537,1080990369439539311),(1538,14093884491596361588791),(1539,102266661478452),(1540,1603340845535633449),(1542,15533275520425351880754),(1543,1540282755446382614),(1544,12544200348022356746265),(1545,1603340846676647972),(1546,1531274456545771587),(1547,16644915299),(1548,1391674414445535273),(1549,1144031967324389459),(1550,1080992568462794863),(1551,1085498367583903945),(1552,1477227411921223688),(1553,10330559518033947336712),(1554,129758144315583),(1555,128654940856372),(1556,1540292101295194191),(1558,9445854489053589078169),(1559,314292913909490487685160007540318757520879837260070916),(1560,1121518367435841689),(1561,1720444883556851791),(1562,9372026955621683495015),(1563,83418980863148113956872210),(1564,1387139475112828948),(1565,1117021365884412015),(1566,23958749244),(1567,230284051237417362433687814148),(1568,21102752091050697517214522398642061316),(1569,71637525768281353465708699),(1570,231454445838377),(1571,25501851693),(1572,14020939660391073857581),(1573,130857723322411),(1574,3615985224646505578546),(1575,98966449619093),(1576,100066832883765),(1577,130857387475127),(1578,1080987064394965099),(1579,767561210961707746907247755289),(1580,128106796474565),(1581,13135135721761327120452),(1582,231454110531634),(1583,1540282755446382662),(1584,208914793062453),(1585,4685981961960439636009),(1586,943375599862390902384969048114),(1587,140754603090142),(1588,1042367577930015173592267931652),(1589,21103218591424550588595411662971912196),(1590,1531274456948449348),(1591,1121523313560445097),(1592,13624737989),(1593,130306960498860),(1594,208912914014237),(1595,15237506057474258165830),(1596,1040455223880638665),(1597,127006345199799),(1598,1878059875398467634),(1599,1720444884228071486),(1600,188022327492615),(1601,1603343596932210761),(1602,960756322607697007355940175876),(1603,1144006672784990245),(1604,104466155388989),(1605,1062978718233223331),(1606,117661368910023),(1608,38387010757989122802409525),(1609,3121467),(1610,14056842373115293614154),(1612,13208440770560141221967),(1613,9187518980837935972488),(1614,170980635459634),(1615,1896069325300359218),(1616,1062978717226401955),(1617,209464213651524),(1618,77380144799410672119652512),(1619,70126184012817579743191176),(1620,72846340934460285912662152),(1621,215427259018350419494434127897),(1622,8117540287062857957531),(1623,29621708112329671178600470),(1624,255041944848955752161738883076),(1625,75264524574546076341141640),(1626,31133455808773400576704534),(1627,15906717853),(1628,209463542431794),(1629,1724175665335251888982071854546948),(1630,14124447072712326717601454937149063172),(1631,9187528014428489965762),(1632,1153061708111863998),(1633,115708633899865784369771796588578694283268),(1634,1720444882751512631),(1635,4169450583507002105897),(1636,909835989534654610),(1637,1630365194897940554),(1639,28186607676),(1640,26297272829386279717584921),(1641,1030031402612367521627840618546),(1642,3394471156330082484244),(1643,65289890294415920855195784),(1644,1720444882751512638),(1645,1751954682080706564),(1646,1085496718316462281),(1647,11437553313642615029798),(1648,130857723322555),(1649,25502253115),(1650,1657439573716639852),(1651,102770500975310554949681181),(1652,103366957998188231062380569),(1653,12175256455500821782597),(1654,631421359829732679748003840155),(1655,208914457731149),(1656,1927599471299543090),(1657,8892402629997261095081),(1658,117572721930475793989894150),(1659,140203236507838),(1660,117660831645847),(1661,945824576729604571421774839814),(1662,119989023854011543407607812),(1663,1148550412104376542),(1664,4685914397519326462002),(1665,1396163716932083743),(1666,242662544862056434120058617881),(1667,1441185969377550384),(1668,4685882870122777395253),(1669,96716353217666192903561253),(1670,1724948479962685481),(1671,1878054926387961875),(1672,136901614297225),(1673,2924887),(1674,3121473),(1675,21542830140),(1676,486422848643465264),(1677,1148548761762881719),(1678,1013430327111508121),(1679,140203706269879),(1680,1540278907021344790),(1681,70730646913600100204798038),(1682,23958749237),(1683,104465954169001),(1684,63140905876276551261260658836693368836),(1685,7047484991408358850696),(1686,1153061708312830135),(1687,990912328102273171),(1688,1715905546915610656),(1690,59377587773466),(1691,208914457780309),(1692,62128984391748),(1693,23891632164),(1694,986391685037899923),(1695,11806195463340117188633),(1696,1441211808303480877),(1698,32644613074284487991795737),(1699,1058467972988494019),(1701,1657386792527847503),(1702,196819494387719),(1703,12618144951404268347417),(1704,93090424327065744601022489),(1705,70729982677683359057821780),(1706,7248191529),(1707,4685864854622742945817),(1708,940939010721994251028346396754),(1709,572008833413980201),(1710,208912913965085),(1711,25502064669),(1712,115465033918152339079446559),(1713,12618144960200965808201),(1714,11363464596172743024660),(1715,896301837887633380293108015195),(1716,126457461932231),(1717,9187442420744721719442),(1718,7822239234750920949799),(1719,210015244501023),(1720,6862999513179251114036),(1721,1121527164602753222),(1722,116561924382917),(1723,572017631990104124),(1724,188572821504050),(1725,75263602201309745218134152),(1726,792373507637275007030577659936),(1727,76775645018612315112931454),(1728,855785096552456355),(1730,130857387475115),(1731,508957341266911305),(1732,486419549638770708),(1733,1396185707164639270),(1734,208914457518133),(1735,93090424327065194845323289),(1736,3984762463089160765460),(1737,968374537346662553),(1738,1148520721666203814),(1739,6247665526216056093914274134720536),(1740,1878051627987542084),(1742,169328482099236),(1743,11437553315291949621286),(1744,1116993324109840424),(1745,117658147291287),(1746,9187559514883781984309),(1747,100065961246871),(1748,1008905283852820539),(1750,70125113957525223174881433),(1752,15532424252681584263190),(1753,172873745109604905061943422448773386780676),(1754,140754602959063),(1755,8560149538896472227976),(1756,140204444491991),(1757,140754603040958),(1758,140754603040951),(1759,9371999948312939389012),(1760,130857655845051),(1761,67707815797183767823786134),(1762,9371999941715869622344),(1763,1008928377020252357),(1764,104466222637219),(1765,123159933780061),(1766,195720318345284),(1767,67405695009240350505263250),(1768,130857655943359),(1769,131953878474810),(1770,107603253418801853084631092),(1771,15839617215),(1772,837768498012176421),(1773,21103482312267604205329930272825720836),(1774,486442642000461874),(1775,11437247068318063804438),(1776,16711942196),(1777,128657693171906),(1779,75264524615078472987492548),(1780,3984960641266256355401),(1781,139654084739296),(1782,4058770141606545367113),(1783,8670956120623252308167),(1784,130857454854335),(1785,130857454854327),(1786,127005002858659),(1787,1121528814340202687),(1788,27985281083),(1789,963880284775973015),(1790,69825297350715),(1791,69826236891195),(1792,968378385771577491),(1793,10404224894390134603803),(1794,1121527164602491046),(1795,140204444491998),(1796,119860459299015),(1797,15839617226),(1798,1711491015783579707),(1799,127558852534438),(1800,77380107905923624212168864),(1801,1144046254264148023),(1802,1153061705091571862),(1803,1387141674135920659),(1804,968378385771602073),(1805,631417430156646070257620312247),(1806,8670956115124821655739),(1807,1080963973643755579),(1808,60480320667690),(1809,963870384338944063),(1810,17780270336038497213182697681903992836),(1811,77077323030681707787894974),(1812,140754603008190),(1813,8560329699376322068646),(1814,4169446078257838858281),(1815,130857655943335),(1816,8892393622248250540201),(1817,140203236196535),(1818,8781690628810659405990),(1819,104465887043753),(1820,940929338725069448447871377458),(1821,508967238280634409),(1822,1040435979809628329),(1823,628946084140262229471575736446),(1824,1541591888941272553707278082113540),(1825,1071983719337189542),(1826,1441185969377550368),(1827,8781690628808310538386),(1828,77077802691065819533131959),(1829,1040449724778561682),(1831,616563661100781970774837231802),(1832,855785096552456342),(1833,104465886945430),(1834,14020642520683947442356),(1835,1153061707440701655),(1837,107603032057855374235705417),(1838,508967238213476393),(1839,7969822190145161461781),(1840,12544767872495180750916),(1842,2974055),(1843,3800470677031586553897),(1844,1035947767908507733),(1845,117659959255191),(1846,136351657132089),(1847,3456755715068729765043245875887660757487321092),(1848,1013430327178879174),(1849,963874786144231579),(1850,139654621216831),(1851,508960639465988146),(1852,1144016572147818555),(1853,104465886896278),(1854,208914793455669),(1855,1144030867007455301),(1856,115763502485010223566151740),(1857,1062978718233223341),(1860,14094393464882962882622),(1861,963886880972759098),(1862,1080981572541087827),(1863,16644472893),(1864,9150666023437828210795),(1865,1414164371814653978),(1866,115461787800176897257627742),(1867,1835221),(1868,127006345191574),(1869,1080966173673971770),(1870,1582216129270203306861189809618948),(1871,1414164371814653994),(1872,6652907672143294846624773991104518),(1873,76775645036653097404719207),(1874,196270073798709),(1875,34156102399204948412088361),(1876,102815478612131),(1878,105015911153827),(1879,128107333427397),(1880,139654621692134),(1881,76774685706865580903899228),(1882,208923317321788),(1883,986394983572717723),(1886,131957301944492),(1887,846820507485345285507434299446),(1888,136351656124469),(1889,14315092282696154611716),(1891,140204444623035),(1892,3137899),(1895,1053942376886517823),(1896,3394480165178604666922),(1897,1144037463138140328),(1898,968380584794800279),(1901,8707921655367378174098),(1902,886437612311621326649788104756),(1903,127247707493553235831742549),(1904,14020606488584768946228),(1905,1085491219281576092),(1906,8670969635271498817722),(1908,7933005284633897877655),(1909,8670983146620136677548),(1910,1153061707037991103),(1911,6937178365188342412731275467743314),(1912,77380144799411771832705225),(1913,14832672962),(1914,846820508001719015980996902967),(1915,129203757678755),(1917,999919527222878402),(1918,208914793455675),(1919,1013430327111753878),(1920,1117021362932056232),(1921,14020669542281711665278),(1922,1035930177400258623),(1923,1878054926186635317),(1924,106663500800151),(1925,8855274923878597517424),(1926,1657386792662163504),(1927,15238064573655764951134),(1928,1013430877136019658),(1929,10805797016),(1930,12483723325),(1931,208919693000796),(1932,69826371092539),(1933,62129789435945),(1934,195719647109197),(1936,11364230276286700634171),(1938,15385080012813586153514),(1939,1035927978377003071),(1941,589330793994136373050939465879),(1942,1144046258962169919),(1943,1117021365884846148),(1945,107603253202604875472871475),(1947,1117021365883928636),(1948,959373384130699413),(1949,14094393464882962882654),(1950,66498890031618932925022361),(1951,15705309293),(1952,208922914586684),(1953,8080525187430774833307),(1954,1148547112294113427),(1956,6912581673),(1960,4683673741992369317230432826359476866879897604),(1961,571695479645807662086129040510033537843204)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475784 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x125c45d89fd1111 0x2fe21a1c6170c72 0x37fc16384ff03e6 0x19fc49d8af91e0a) (w 0x14ec19588d10686 0x153c22786310a72 0x1ddc38e87311826 0x135c3f287df0f3e)) (q (w 0xd846c38ce309b2 0x23dc2df82e7085e 0x213c4368937122a 0x32c0d8804d104e) (w 0x1360db8019073a 0x134472836717c1 0x32aa026c019073a 0x6c612582ed052a))) (q (q (w 0x10b40dbc61b121d 0x2d746d384c50996 0x36e41478519186a 0x32c328863903ea) (w 0xe7424084710032 0xa446d9432b809a 0x235470f81f50496 0x2514417885310e2)) (q (w 0x1f946d888c28687 0x236467186390496 0xd0e1a182730b7e 0x14ac1bfcf130989) (w 0x73c33483ab0cd6 0x69c10f8225186a 0x2ec00a89ad0c72 0x19fc1a18c310a32)))) (q (q (q (w 0x28c00c80cb0656 0x29541c5848108e2 0x377a05dc04d073a 0x18e40fa88d11342) (w 0x1b72195c4810c2e 0x213c74a8acb1416 0xd0e49d8f0510da 0x21b442788270e35)) (q (w 0x3c141a18c311112 0x1cc4195867f1276 0x1f7c38e87291396 0x241c2df8ce30fca) (w 0x32c24f80bb126e 0x11c4051845f0032 0x393c026839d0902 0x2f82026c04d073a))) (q (q (w 0x6402688e51c0e 0x13340a64019873a 0x1a0c249804d8ca2 0x136341804c8177) (w 0x21e20a6c53d1971 0x1a72195c2910532 0xadc32843438622 0x125c15a8650873b)) (q (w 0xf9e24b839c8757 0x25e2216c4990c85 0x2402223c08d052a 0xc6c38c44cd96ae) (w 0x10a4316451984c2 0x6f60de892a8a4b 0x241430bc42f1225 0x11ba34ec7130c87))))) (q (q (q (q (w 0x1b7624284711dd2 0x240444085971191 0x1d7e77a88d08e37 0x24aa3c6cb230e8d) (w 0x32e478b47ad8a6a 0x202e03582cc8fa7 0xcde0308063066d 0x33aa414c21718e5)) (q (w 0x18ec13a482b87ba 0x25e61ee8bea92db 0x379a4dfc2bf1cf1 0x3b946a349e9884e) (w 0x283e23b8e7093e7 0x3a8a0a8c24502a1 0x18044e64a4f8ab2 0x294e1218dde939b))) (q (q (w 0x386a537c2451b21 0x7ac2cf4a758642 0x2a366d281f48b3f 0x310a1eccdb907b1) (w 0x180c72445a18b42 0x1f764ea87dc9547 0x3b421c2c385148d 0xa442204a47848a)) (q (w 0x14fe016853e8883 0x39ba169c65f05a5 0x2ad613d80af015a 0x16ac6eb83f51c11) (w 0x19cc1148571044a 0x19fc33885071597 0x26c45654ae18bfa 0x181c52749b18bfa)))) (q (q (q (w 0x2b2e2188b70949f 0x111a551c3251545 0x176c63144478486 0x2be62e28c8495d3) (w 0x31aa160c5b10581 0x10bc6174b1d85ee 0x2dc600c893096af 0x17062e081791345)) (q (w 0x17cc34089bd0ced 0x13fc1c2894e8cef 0x1abc33b8947177a 0x20cc2da85c9127e) (w 0x24e44a1885510e6 0x357c38987f316e2 0x1f7c32a89fb07da 0x246c21782450f96))) (q (q (w 0x6447582e3121a 0x26f61878e928cef 0x1f2c3ef895b0ced 0x23ac122891b085e) (w 0x19d233bc019121a 0x109c5bf4b71864a 0x10243084b7f892a 0x14d433b4409882e)) (q (w 0x1f92308c0191272 0x19de1228a410d3a 0x228434ec5810c49 0x256456a821f0b5a) (w 0x9143e587df0e32 0x19f42f986730c2e 0x24ca33bc677120a 0x10bc38987f3177a)))))) (q (q (q (q (q (w 0x91433b89051226 0x256a33bc8e309e2 0x9143e5892f0fbe 0x238c33b89050c2e) (w 0xa7c43d46178c22 0x2f0622282608cef 0x2ea25e4c67d17fd 0x25345394beb935e)) (q (w 0x185e3d68616929b 0x1fc44fa87330b0d 0xc446ff8bbd07da 0x205c48782e31bfa) (w 0x1a722c3c24510ca 0x2ef447f469d847e 0x15fc21389ea97ff 0x16fc4a24c0b8d06))) (q (q (w 0x16b45ff8c0b17ae 0x1f7c3f8836b19c6 0x1c543e587470e2e 0x22425ffc42f048a) (w 0x55c34a4c2b94ce 0x312416382650d62 0x1ccc21a8433088a 0x1fc438e871313ea)) (q (w 0x135c26c8bbd0fe6 0x21246fe831105c6 0x2ffc433891d1036 0x13c4122849f0b0e) (w 0x10ce30886170a0e 0x2fca5ffc4931949 0xc5c43e88971962 0x92433382af055a)))) (q (q (q (w 0x1c4c4e582471342 0x19444ac87e50fbe 0x1a0c605857f0b5a 0x2184407884304ae) (w 0x1b7a5f9ce9b0926 0x1d9c34883cd06aa 0x2d2c18b869b129e 0x1dd43f9835d0cce)) (q (w 0x1e043c182470492 0xe041b58c4d070a 0x203c4218bf311b6 0x23b446e849f10c2) (w 0x13c421988df1d16 0xd5630886170a0e 0x24ea219c5810739 0x241c48a88e51922))) (q (q (w 0x185c28384f106aa 0x14fc66f43558c22 0x2fce4dc836a8dbf 0x3a7c35a87090b29) (w 0x1fc44fa87331892 0x37fc33384d709b2 0x21b449d8f051bfa 0x127c2c38535104e)) (q (w 0x161e318850709e2 0xd542c3853511c9 0x24c41aac6110c2e 0x185e1558e508b0f) (w 0x13c429a8bd7128d 0x243448d842f1272 0x18442c3850711d6 0xc945e4458786aa))))) (q (q (q (q (w 0x2acc55e85968c23 0x2ace2c38de08c63 0x113255ec7a90e49 0x2acc4984bd78eee) (w 0x14d41258bda9567 0x302e7638ab297b7 0x1eec59085ad0975 0x90c17b893b1156)) (q (w 0x2562617c8d90522 0x2c8c3e587df1e7e 0x156c5c38420986b 0x310e25d85cd1002) (w 0x10bc61a8243119d 0x28fa61ac9051226 0x23246df88ef062a 0x30d251fc901120e))) (q (q (w 0x30d655981f51886 0x24b445082f71729 0xc7c62180091ce6 0x14440fa8ab3186a) (w 0x90c6ee4b959816 0x1b6636c89589817 0x90c18a82911bb5 0x15742f086bc986b)) (q (w 0x10e421d8cb10d2a 0x1ca41218d030e26 0x6846ca4c49958a 0x31244648c4d855a) (w 0x3114504889b02e2 0x205c4ad87e50f3e 0x16fc29a884710ca 0xc8c3008dc098c7)))) (q (q (q (w 0x31ce1fb8ebc98d7 0x24044838c631215 0x32e2631cb951566 0x233c4ad8c858486) (w 0x323e29a842f125e 0x1f946228c4d1141 0x323c49785bf12b6 0x24ac6318b951566)) (q (w 0x2ace5ca8deb1226 0x7a44e683d30b55 0x22e24e6cf450c02 0x2a4c5674ab39566) (w 0x35b41218cde9527 0x2e5644d829d1192 0x30d2626c2430e25 0x1b7e12182910dbe))) (q (q (w 0x39a631c0ff05bd 0x1e9c5584c8f9cd6 0x22ac23c8a4f12d6 0x11e64a2894111b2) (w 0x1e9e2ea8ebd1319 0x241a4b5c6391565 0xd7c44d41b7836e 0x2636485890f1212)) (q (w 0x1a5223cc4791275 0x93467e4ab3849e 0x1ddc389844b049e 0x2e41578a1a9923) (w 0x329610b87a6992f 0x11c2184c2170611 0x35a426140bd817a 0x8540c54ccd88de))))))) (q (q (q (q (q (q (w 0x33f6109818a99d7 0x1b3a699cda70991 0x16bc46a46cf811a 0xa4453e4d4391a6) (w 0x235472e889494fb 0x39726a4c8ad11a6 0x25144558941149e 0xa5c4494d6d9276)) (q (w 0x1d344514d838522 0xc7c6934d91926e 0x24f454988a49a4f 0x242a549c935117a) (w 0x364449a4d539aa6 0x24143f7892e9b23 0xab45a64d9b925a 0x11c403d80bc9b4b))) (q (q (w 0x13246f184c4817b 0x24b473e88b89b57 0xa644644daf925e 0xb8c5334db19102) (w 0x238c48288871172 0x376e18a827a9b67 0x22e418a82431639 0x213443588cf110e)) (q (w 0x34ca6efc9051046 0x34ce23784711ad2 0xdc61b88f270ccd 0x1b626f1c2ad1a4d) (w 0xc5425d86d98b5a 0x7d462184f1119e 0x1d1c5e086569bcb 0xa444f289f51426)))) (q (q (q (w 0x2f0612182f7062a 0x31926f3cb23119e 0x2a2418a82430522 0x379c48488c905ee) (w 0x37946ef848903ea 0x18e46f18deb12d6 0x16d445e4de59266 0x22846ad88b89bcf)) (q (w 0x1eac4634d5b919e 0x386e47b8dc51132 0x31a270fc31f08b1 0x219442388810b52) (w 0x392631c81f5102e 0x228449685b5159d 0x3d043f2879f1256 0x37ac70f81f505ee))) (q (q (w 0x356c6174e4d9bca 0x39340de8c4309e2 0x37946f581f50c72 0xdee1bd82dc837b) (w 0x2282621cf0f0fbd 0x2cc647188cf1662 0x356e11f81a1039d 0xc2c49986d91bad)) (q (w 0x24cc6218a408db3 0xab40d082850db2 0x7d40de801909e2 0x1b6631c81bd1da6) (w 0x3a7c0e985f50b49 0x25642d688e3137e 0x24ca621c9f50e66 0x310c3f88de5975e))))) (q (q (q (q (w 0x1f7c4e58de49887 0x7d46f58c431482 0x6f400c84f10db2 0x1b6608b87a8837b) (w 0x1752621c22b0b55 0x19d26f2c05300a2 0xf643208deb8646 0x3bb433a43d98a16)) (q (w 0x142c00c83d90cfa 0x33520dec96b037a 0x23421ecc2430522 0xcc2320c8d91766) (w 0x256476e41318262 0x1fcc3f88ac513ea 0x2ece532866512d7 0x137c1ba839716b1))) (q (q (w 0x162a726c0151a8e 0x20a4741458b86c2 0x393e1e98d470cd6 0xc5461a853f136d) (w 0x1f442ef8381085e 0x1d943cc87d90f0e 0x1f543e687db0ec6 0x328229fc7c90fae)) (q (w 0x39342cf86790426 0x19e64c184c30ab6 0x1d8e44482731119 0x24523b2c2431b1d) (w 0x2d2472645d18ba2 0x16623c3c66b0f22 0x25ac79d47999cca 0x1f3638c8ad08f93)))) (q (q (q (w 0x242449a836b11f1 0x14d44ad89368fa3 0x27d46ea82430e26 0x1fcc3f8842f0f3e) (w 0x19040db8e950ba2 0x29b46898a708fab 0x247460d88ff128a 0x1e0c3e847d79276)) (q (w 0x1f662d88a008fa3 0x7940ee83cf0029 0xdfc29747db9306 0x14be10f862a86ff) (w 0xb5c0e580ff0381 0x25ae113822b05be 0xf3a4dbc30916dd 0x8540c443cf8cd6))) (q (q (w 0x2dbe17b8d769403 0xdfe1bf84970a51 0xb5a294c5b51d9d 0x77411e86291052) (w 0x8f6341837f0cd6 0x371447c84230ac5 0x396a1bfc8f711e2 0x368c16f44238f3e)) (q (w 0xdc421187f28ac7 0x199a314ce1b147e 0x344e1708b5596aa 0x363e4838b951165) (w 0x348c79385291bd9 0x375621187f30cca 0xdc454a87d10fe5 0x386c51f83611a46)))))) (q (q (q (q (q (w 0x23fc5ef894086e3 0x1c21b8c371121e 0x318c0e040718bca 0x3aa43e8c1830bcb) (w 0x329c2938cd697bf 0x161401c83e7056e 0x352c01b4c638926 0x25f43e386d30b82)) (q (w 0xd8c26c871f0e42 0x32ac3bd87651556 0xcac2df82f70486 0x21d44a288c31122) (w 0xde49d891d106e 0x22fa2e0c24317b1 0x1f1c32a82f7158e 0x19943f887f513ea))) (q (q (w 0x3b823facbab14ca 0x3a243f889f514d2 0x224417b8446958f 0x243c48e88d91186) (w 0x1fd63fa8d7e97b3 0x3742691c53d0b35 0x18aa6bfc3d1045a 0x37462bf81c50bea)) (q (w 0xb5a297c22d0a5d 0x89c728ccb70612 0x15fc0e2862b0c5a 0x17444a68762838b) (w 0x2b1e3ca8ac6929b 0x2eac5638b051275 0xb7c1078f42958f 0x169a582c22f05ae)))) (q (q (q (w 0x3b6a2d3c5f51002 0x4ac18481c11c9e 0x19ac0f1831f0f0e 0x6f431c867909c2) (w 0x19ac11586688f0f 0x393433c81eb1022 0x34f454141eb8256 0x175410a821716b2)) (q (w 0x35fc6eb837503d2 0x8ac5ef41eb83d6 0x4ac7268b491022 0x3ab469e853e8cd3) (w 0x175410a821716b2 0x35fc6eb837503d2 0x1e1c1cb81eb0cd2 0x23da0f5c1bd0c72))) (q (q (w 0x29945d584231326 0x2432087e51ce6 0x2ecc185831512b2 0x7d40f58e3f1756) (w 0xa120f5c1b70c72 0x8ac51a828d1ad6 0x14fe18f8dc103d2 0x1f5429f8bab0f91)) (q (w 0x18e40f584f10fae 0x137c2ad41eb836e 0x328400a453f80aa 0x387472783090382) (w 0x14fc004812b01fe 0x16862d0837a8ab7 0x8b42ea82171726 0x14fc2ad82179bae))))) (q (q (q (q (w 0x2a4a334c639037a 0x2eac26183c1132e 0x2bbc1a8467994ca 0xabc3f289ad0f3e) (w 0x132c25f894d0ca6 0x2c8c31c81f50cf2 0x1e1e09580091756 0x1f1c0c685651b21)) (q (w 0x1f943f38285158a 0xddc4a68653055e 0x2c8c33c87870996 0x35b453286391756) (w 0x6dc0048e7303ea 0x3a222b2c31f0cd2 0x10bc38987950fe6 0x251233ccb230ba2))) (q (q (w 0x90c33c8c1b1cee 0x19a459185650c82 0x382a2b2c1b703ea 0xb7c07f84c10612) (w 0x35fc10b466985ae 0x85e31c81e90cd2 0x3cec334c68f0fe1 0xda3c3cbab1ada)) (q (w 0x190463182430cf2 0x85c3c381af1bc6 0x7ac1cd856509e2 0x7d40de849f036e) (w 0x16041f340378c72 0x259477541eb8d06 0xa1a10bc037037a 0x2eda1f3c0091b46)))) (q (q (q (w 0x157e512855f0702 0x269c2af8a7b1269 0x108c3f28e5b0f36 0x36fc4cb455f9646) (w 0xdfc2af89071212 0xd441e0863903ea 0x634115823d1d5e 0xabc32889ad050a)) (q (w 0x4ac01b8683092e 0x378c10b81bd063e 0xdd4664423d872e 0xa3421284bf034e) (w 0x368c32485310a5a 0xe5c11e83e71e26 0x4ac00480370d06 0x2ea0d3c1bd063e))) (q (q (w 0x371447b40bb8afe 0xdc05d81a6847b 0x26dc2e941a7837a 0x8fc4b5862507f6) (w 0x18e400480ff06eb 0xb0a1bfc5810d06 0x3c4c114852d047e 0x7ac2c08683098a)) (q (w 0x85411481ca8587 0x9045b785d70c4a 0x2f6416184cb0cd6 0x7ac01e837f0616) (w 0x1a0c31c81f50b02 0x6f401b80bb042e 0x198410d42c3834e 0xbdc6288371152a)))))))) (q (q (q (q (q (q (q (w 0x28fc21183611baa 0x69c16187bb1c36 0x7d40de82170176 0x23da05dc0370c72) (w 0x6342af40dd81ba 0x1c400b41a7850a 0x198c0d3828f055e 0x1c606e84230fe6)) (q (w 0x24246df86d916f5 0x7d4038890710ca 0x1e02038cb230c72 0x23fc4a0836b022e) (w 0x24ec487891d10ea 0x387c18f8b2300e2 0x378c2788037093e 0x344465340718176))) (q (q (w 0x124c2bf84270ca2 0x6f401b868300e2 0x2f6468989e280e3 0x7a418585ad1002) (w 0x1a7206ec4590976 0x18e44b58375196e 0x174a08bc23f0b02 0x10940e5869d042a)) (q (w 0x45c2978229045a 0x7ac01e823f01ba 0xdc34186390b02 0x1c40de80bb09e2) (w 0x2d54170842081bb 0x12ec18585ad1002 0x374617862908b2 0x13c401b863903ea)))) (q (q (q (w 0x71206ec0710176 0x45e2bf852f1ba2 0x3845ff84bd0cd5 0x329c29781170572) (w 0x124c2bf84270ca2 0x1a0c05d807101ba 0xde31c81bd006e 0x378c72d8c451131)) (q (w 0x2eac32c87e50f3e 0x7d416b855b05c2 0x19ac0ee84cb0c72 0xc7c2828481199a) (w 0x1c60de8037036e 0x396c47b823d0ab9 0x195c3f2879f158a 0x392457340bb9646))) (q (q (w 0xb5c17080bb11de 0x1c42d38de3063e 0xddc31c81f51862 0x19ac0ee84e10996) (w 0x29546b48481199a 0x1c60de80370a0a 0x37656387110ab5 0x2ec3f287291b1d)) (q (w 0x169c17b87bb0cae 0x1c469980dd03d6 0x137c270866b03ba 0x7d46668d690996) (w 0x29541bb84810c72 0x1c601b81bd0a0a 0x20840c187d105ad 0x18e436e8de3063e))))) (q (q (q (q (w 0x66c5e084788177 0x181459181e5160a 0x1414095855b002a 0xc242d040dd8c82) (w 0x3bac6eb8b9300a2 0xadc6d641178a7e 0x45c05e87f50b0a 0xc2c114822d043e)) (q (w 0x18e40fa81b701ba 0x1c405d8a550716 0xdc0de84810a0a 0x2ec2bf804c8177) (w 0xdc282848100e2 0x141400c4037837a 0x6f40fa803706aa 0x1361958676806f))) (q (q (w 0x64038c32316d9 0x6601b81bd0a0e 0xde2b6822b0ad1 0x244c45c8ea71141) (w 0x354c5d28017125e 0x2f662a89328177 0x2f400bcba5002d 0x307449940bb8176)) (q (w 0x3762ed8908817b 0x351c00a85ff1021 0x15b208bc12b0032 0x620d3c57b0346) (w 0x3ccc00b41c584c6 0x2ee63d8cd70176 0x69c3228647007e 0x2a1400a834f006e)))) (q (q (q (w 0xb5c3f281c10f3e 0x130c5d587db12b2 0x4ac0fa8019022e 0x18e400480ff029e) (w 0x191c3cf80ba822f 0x15ac3f2803f0c8a 0x88c11386531c0a 0x2e1c0e282d71756)) (q (w 0x6408b84cb18e6 0x2407f814f03ea 0x7046fa40bb8c72 0x1f6c1c6801505ae) (w 0x3fc31c812b006e 0x6405d85790012 0xdc0f289708013 0x15e40048b8705ae))) (q (q (w 0x6431c812b0176 0x22ac00688908013 0x3648788ff1186 0x2a1205dcc1311f1) (w 0x191401b41178382 0x7045428e4b08de 0x18e407f87db05ae 0x1fea0d3c983098a)) (q (w 0xd441f984ef0f9e 0x37220e2c0151c96 0x69c0e28639170e 0x64004812b1b8e) (w 0x69e5c382da8013 0x71600c8573006d 0x130c01b834f0029 0x10041fc8626842f)))))) (q (q (q (q (q (w 0x3fc2b584ef043a 0x7141a784c90bf2 0x642b98015042e 0x642b98a590256) (w 0x8a42b840098012 0x16647648664838b 0x176c2d785370437 0xae61148e0e847b)) (q (w 0x375a161c0090032 0xb6e00484c518e6 0x546a38c7312d1 0x2416d810105aa) (w 0xf5c1a781c485ab 0x8b426484c507e6 0xb5600c800905aa 0x191432380eb1bbd))) (q (q (w 0x3fc5ad814f063e 0x15ec01f863905aa 0xb0c2bc89330012 0x33ac13142d58032) (w 0xb5400c8639150a 0xb6e00c82c30af6 0x62c02a83f71541 0x4c00c8639150a)) (q (w 0xb0c2bd82d505b6 0x300457842c38032 0x642b982b885ab 0x2e12004c2c30012) (w 0xb544c142c380a6 0x16fc66342d58202 0x2e4a16dc9451156 0xd5600a83d30bfe)))) (q (q (q (w 0xdae00a83d31725 0x260c3c8882904c5 0x2429f8eeb06aa 0x3a0433243558032) (w 0x230a16dc2db06e3 0x98a16dc2db06e2 0xd547758a85042a 0x22621aac0090032)) (q (w 0x361c12188f91446 0x3cb4580842f1a92 0xb4a16dcd5305b6 0xdc67968eb30cc2) (w 0x23fc47d85db11f1 0x316c1b8898d06c2 0x1f943ef879f1396 0x7d41b8c2db0cae))) (q (q (w 0x173c0c3821905c2 0x8740d681a31756 0xf20c3c1dd0c72 0x8844b581c9056e) (w 0xa141578dfa8393 0x7d40e482db051a 0x175c31c82e10382 0x132c16b80190ad6)) (q (w 0x2433581dd09c2 0x132c33582b9030e 0x392c00a8217071a 0x2400c803705aa) (w 0xc7c63d418786aa 0x2c1c26583710383 0x2eac2bd81f50c8e 0xb0c21582e106aa))))) (q (q (q (q (w 0x642bc80090c72 0x2d6c6478f128393 0x191c70881c106f6 0xfc004863f0c8a) (w 0x6431c85790af6 0x29520c3c1870392 0xb540c381c19c96 0x61e00483550032)) (q (w 0xf5c26184e1022d 0xae416b80130586 0x2ea08bc1e50c72 0x236205dc98d1a76) (w 0x1e7c05d41c99b3a 0xc2c26586530fca 0x84c21582d7160e 0x15ec2bc818b00aa))) (q (q (w 0x2a140f2816b022e 0xd5400c86391756 0xb5a05dc1870012 0x5940b3856b045a) (w 0x78c2e685a4822f 0x18920b2c5f11dd6 0x1a0c10788290bf2 0xb5410b8015079e)) (q (w 0x2ec2b9800902ca 0xae416b41678032 0xf3c0b3857303ba 0x2ec0b282d5002a) (w 0x15cc52c80090032 0x1c4a004c0190176 0x2ee3cf855504ba 0x15aa06ec0dd1215)))) (q (q (q (w 0x23fa0b2c223044e 0x243c4a289411906 0x1f7c3cf89cb05a6 0x8742b541678fca) (w 0x322475a41878442 0x77600484f102ce 0x77463d8d6b1d31 0x59451a8015071a)) (q (w 0x2415c80370a0a 0xf4c00a41dd8032 0x17fc0f485ab146a 0x6415c81dd041f) (w 0xae451a8e4a83bb 0x6401b851102ca 0xda0eec1dd0012 0x712109c5111c96))) (q (q (w 0x373c16f41c5845a 0x243e781c5146a 0x77400c85cf0142 0x59c5d58958838b) (w 0x224c18a835e82cf 0x22fc46188bd115a 0xc7c142421782ce 0x7142b382170c8e)) (q (w 0x15e42bd863909e2 0x716004801903ba 0x16ac2608ca506f5 0x77613185ff03d2) (w 0x71600c8009038a 0x2a140f285e5022d 0xc7c0b341178572 0x7940ee8cfd05ae))))))) (q (q (q (q (q (q (w 0x15ec0fa84f1150a 0x18e40e281170af2 0x189208bc0190012 0x5940c386831ca2) (w 0xae400882130bf2 0x59451a41678ae6 0xae40b38015038b 0x2408b85730c72)) (q (w 0xae410740098032 0x6408b85730012 0x6408b857314b2 0x45e60d800c8013) (w 0x331a0b3cad90cc5 0x1ca453e41dd8b5e 0x1c60388008841f 0x1e2a109c2b919ed))) (q (q (w 0x38a10bc0ff16b6 0xc8c67b42198c9e 0xb4e00c80090443 0x23d4641894b1b5d) (w 0x541c6856885ab 0xb6e00480190c06 0x25643f2879f0fdd 0x2eac497801703ea)) (q (w 0x85c0a78218802f 0x131a0a7c0ff16b6 0x2d8444041a7834e 0x5c0fa89011192) (w 0x68c01f81a7029e 0x15ac0b28639031a 0x15a43398377069e 0x180c19189cd002a)))) (q (q (q (w 0xb6c06184f10032 0x1c400482d30a16 0x1c61918e28802f 0x712061c60314ad) (w 0x6406180170646 0x180c5e140178012 0x2bda061c0130726 0x2400c80170646)) (q (w 0x643018df2802f 0x38a20a7c0170012 0x640a78e330c9a 0x3b1c00480170642) (w 0x17fc2d540178012 0x69e1a78036829f 0x225c4738e5d115d 0x383c59e41c591d2))) (q (q (w 0x8660d282ad042f 0x2e3a169c393006d 0x3c8447242db8bfe 0xdc6598892a86ab) (w 0xdd613d8a0d1c89 0x1c9a1bfc5bf125d 0x8ba1cbc2e716a6 0x36da0efc1df0476)) (q (w 0xa44515423b8452 0xeee17b83bb0486 0x21da1e7c2f707b1 0x368c14643e7853a) (w 0xfde1928e2887e7 0x29ba1fcc3251d31 0x14c58643fb852a 0xa2e14583d71b56))))) (q (q (q (q (w 0x1c2210cc1915a9 0x108e31b85070d16 0x189a215c5b5127d 0x3fc18482c30852) (w 0x5940c382df05ae 0x17dc595866d0c76 0x10a611085070846 0x15a211c4230441)) (q (w 0x100c2b380ff16e6 0x100e0508351098e 0x13041a78d8505bd 0x188430c861f0806) (w 0x10a42fb832313ee 0x18ec16144038846 0x404697837b07ae 0x4060618403002a))) (q (q (w 0x88408083230309 0x18dc1d94101939a 0xece70688e2830b 0x23ac46b8b991181) (w 0x180c5c743d79152 0x108e31d8f008807 0xaec24e811b01c5 0x11740818e6b0c76)) (q (w 0x784263834b035a 0x440d385690ad6 0x1b32071c2d3007e 0x46e0c286370c06) (w 0x1174347848f16f9 0x474185832512da 0x2eac31b84c519ee 0x4042618c710236)))) (q (q (q (w 0x46e31b83b1030a 0x46c2bb86370845 0x18dc345411b8202 0x61410941a78ce2) (w 0x163c01b411b8236 0xf4c4c0836a8427 0x18dc10983930022 0x46c2fe88050202)) (q (w 0x89466040c38186 0x1692109c14f174e 0x8a41118cc10c32 0x84c1e9839308c2) (w 0x30c5df80e30bfa 0x17f40808637100a 0x17f40d340c38236 0xe4c114846081c7))) (q (q (w 0x30c5a889f3034f 0x2d42061c11b0202 0x13742838d47034e 0x11d2061c11b0186) (w 0xc8c5a341019b4e 0x283c1c886030516 0x30c74b850b1dfe 0x69e28582208237)) (q (w 0x13744ed84771959 0x69c4f98efb01c6 0x38e08d80c30a16 0xae41e8861919d9) (w 0x27cc2fe84c3098a 0x20046eb421396a2 0x2d440d3821309ca 0x46c4d880e30a16)))))) (q (q (q (q (q (w 0xc9430b40c38186 0x46e17688ba81c7 0x179c0aa843b1315 0x34ec53684690ac2) (w 0x1e0c5628c4518ee 0x1f943ef83570f3e 0x230474789591e6e 0x14f443988551066)) (q (w 0x24e42158381127e 0x18dc48d88fd0c76 0x69e28584f10186 0x84e120818103a1) (w 0x2a042cb8a911151 0x1e645c6428b91ae 0xaee29e85d90b62 0xaec4a1868118cd))) (q (q (w 0x23f449f89391236 0x130c1e080c30c6e 0x283c0d38e9709ba 0x3a5c26e84c31ad2) (w 0x1042061c1a70186 0x28920d3c5c51a2a 0x180436642bb831a 0xdae4e680c285a7)) (q (w 0xdac47585bf1a69 0x235c4ed80ed1286 0x18dc74b81851a3e 0x33fa1b5c0c30c02) (w 0x30c1b585f3030a 0x124422e40c39d2e 0xec1dc4097812e 0x16221b5c589030b)))) (q (q (q (w 0xe641da83b70072 0xd461c683508763 0x6a41d6c3ad0ad5 0xd440d4c015074e) (w 0xe621d3c1e108ba 0x46c4724399869e 0x16644ca8eb48237 0x108e3ed880c8823)) (q (w 0x882214c34f1b55 0x1764208443b8a0e 0x24fc4a189391d1e 0x18dc5d5843b1646) (w 0x141c261863b0782 0x117408e8e9709ba 0x137406189db0916 0x130c58f8e970a0e))) (q (q (w 0x47674b84dd0a0e 0x8546fa443b939a 0x5402b81e7025a 0xe9c04e83d307a2) (w 0x25e248809708ba 0x2e6a04ec3d306a1 0x117411181650afa 0xeb210ac1e10b56)) (q (w 0x1f40608c53035a 0x4b20d4c4570352 0x27c00a80510f4e 0x235c1fd888e813f) (w 0x16b41fc88c111d6 0x26403b80570a42 0x6a422e807f013e 0x25c10a84c107a2))))) (q (q (q (q (w 0x27421d850b0c6e 0x18ec061811d0bfa 0x25e1928e5280ef 0x7841e983ef0761) (w 0xeca04ec49108ba 0xc2c13a8b7d13ea 0x15c29081df0b5a 0x5b400a80970132)) (q (w 0xdac0e181bf1dee 0xfbc1cc83b7076a 0x115c0f083d307a2 0x30c21d8077013a) (w 0x47430086370a16 0x5f40cd8ef68133 0xf4c1e8801500ae 0x28c204fc103098e))) (q (q (w 0x1445c985d507a6 0xe641dc416d80a6 0x131c2c4803b07de 0x27e0b68103013e) (w 0x13042d582250e71 0x18dc28580c100fa 0x36f2060c11d0c02 0x26404f80c10d16)) (q (w 0x10ec03b809d0c02 0x18dc061811d0a16 0x180440240778c76 0x40a03bc077023a) (w 0x18dc1694099939a 0xf5c4a1409d823a 0x1de03b809c813f 0x16fc29a8b250ca5)))) (q (q (q (w 0x3a946e6409d9272 0x30646088eb1272 0x15c2081c9430b7e 0x5f611482b918b2) (w 0x27a050c0a1139d 0x82c11781a3035a 0x5f405085d50422 0x27c1a98102813f)) (q (w 0x47431b89cd0c02 0x1de061807706da 0x27e182852109c5 0x26203bc63b00ed) (w 0x141c4ed860102da 0x30204cc11d00ee 0x27c33d85ad02fa 0x117431d83530c02))) (q (q (w 0x122c04c8f4500f2 0xf4431b80c313b6 0x1dc28384dd0986 0x8fc22d4077823a) (w 0x21740dc885a80f3 0x27e1928e7a8133 0x23aa050c4290991 0xae45a840c18516)) (q (w 0x141c3408ef08207 0x1de06180771d2e 0x2412061c57d0f79 0x15ec201411d80ee) (w 0x5f60d18e0482db 0xddc39789c90add 0xc346c18ab90c6a 0x22b421088948337))))))))) (q (q (q (q (q (q (q (q (w 0x10bc29b819a8353 0x227417181dc8337 0x6a4186819b116a 0x238c0b68df31342) (w 0x180c27882d50af2 0x142c00b811d0c72 0x24b449880770032 0x37dc5e4411d925e)) (q (w 0x4742fd89310032 0x15e46f7411d80ee 0x89415c84610b56 0x64300850b0452) (w 0x15ec16d416d80ee 0x2e242ce873c8337 0x233c450824b061a 0x6e601580b08353))) (q (q (w 0x640cd86010351 0x2f24471892f00ee 0x4744e6893102da 0x6b431f856a8353) (w 0x640b68cc10c02 0x47449881a900ee 0x15c41a78770823b 0x2fc146416d8022)) (q (w 0x1ec14640bf850a 0x320c46d41a9817e 0x238c18688ce837f 0x24b42da8d348387) (w 0xb9c71c41dd919e 0x238a0efc9f50e66 0xc946d580ed03ba 0x33dc114801702da)))) (q (q (q (w 0x24c400c8603023a 0x32fc23041dd80ee 0x8a40b681dd0206 0x64301801719ee) (w 0x5b608e80771262 0x11c426280511619 0x192c63983f50baa 0x7740818dd70b56)) (q (w 0x8944c8867102da 0x6400b8cf70c06 0x47608e80771262 0x239a0b6c36111f9) (w 0x2b402741bf837e 0x2122027c6b90d1a 0x776017802b1a42 0x78611a85b30c1d))) (q (q (w 0x2be2027c04f0d59 0x63a105c5c51d86 0x2744a1418f831a 0x84638b8466813b) (w 0x32e210ac57b0431 0x10bc1258ce30a6e 0x24fc48d88d711d6 0x180c68f8bab121a)) (q (w 0x47434085070442 0xb84211428b80ee 0x141c5798b630996 0x1f9473e42d3823a) (w 0xc0c26f84c285ab 0x90c2cc88c10782 0x1f943f38c0d0f72 0x243428382d309d2))))) (q (q (q (q (w 0x16c429e88d700ee 0x47434089430bb2 0xc161458939127e 0x23ac1258cb919c5) (w 0x10bc29e85b1060a 0x246c46b89391286 0x474340890d127e 0x24fa182c28b00ee)) (q (w 0xb7c05f8e731d22 0x175c19286810256 0xc1468f822b044e 0x6a205fc11d0a0e) (w 0x141c68f822b064a 0x161c460412b823a 0xa2c18280bf0256 0x148c23740bf80ee))) (q (q (w 0x47428384c50142 0x389c1bb809c8143 0x16641e08f110996 0x1f9c2eb853d0f72) (w 0x8841698b471272 0x24fc2d885070646 0x2fc08e86811286 0x2ee41e08770813b)) (q (w 0x33dc11589391c02 0x235c3dc83251a3e 0x23ac6718d350fce 0x16c405080ed013a) (w 0x1a0405f893f1286 0x37aa04ec11d0a0e 0x28604e811d0a0e 0x250a05fc6030ce1)))) (q (q (q (w 0x1f2c3ef8efd18ce 0x23ac217853d0496 0x24fc48d893911ae 0x395c03b80a1121a) (w 0x141c04e8b71017e 0x170c677409d823a 0x47428381de8143 0x21f43b288ae817f)) (q (w 0x6a620c8b168257 0x42609781090dc9 0x11fc2918d470729 0x4742838a11138e) (w 0x77e3008d1e825f 0x1a5a145c9cd0139 0x2e8c228870900d6 0xb1c0ad862f0a72))) (q (q (w 0x1cc426585570a9e 0x1f7c262879f0eee 0x34d432a80ed0fca 0x375c2be816d0b5a) (w 0x215441985910206 0x141c33d82e7121a 0x2fc39e8b891152 0x1dc125830d0c02)) (q (w 0x23ac3408943013a 0x23f2081c11d0516 0xc401c816d1366 0x230444780c10476) (w 0x243448d85870b2e 0xc649c88d711d6 0x223c01c80db152d 0x2a2c14782990476)))))) (q (q (q (q (q (w 0x32c018812f0146 0x1d5c5c488a90206 0x19ec05f87270e7a 0x250c04e85070c02) (w 0x92c18680770d02 0x47414588eb11ae 0x1de14c888e8063 0x27428381df0061)) (q (w 0x18043384031823a 0x474283809d017f 0x141c1b340318062 0x2432018c031023a) (w 0x6342b7409d82da 0x23ac53788c08183 0x40e39481fc81b7 0x47614f8315176a))) (q (q (w 0xa7c17b84cf0ef5 0x97c6858cde825f 0x1fac38e87290d4a 0xbdc18a8a6903fa) (w 0x28c508893282b7 0x299c38c895f14a6 0x243c00488ed05c6 0x230c46c82431122)) (q (w 0xbdc26783d88477 0xadc448808d1252 0x230c48782ad11b2 0x8ec48e425f8566) (w 0x224447682e3088e 0x230c46c890f056e 0x97c0048be30566 0x10b447f423b855a)))) (q (q (q (w 0x5c438381431906 0x22445688e9f14ee 0x1e7c38e87310d4a 0x1fc0468087011e) (w 0x1f943ef87eb1a6a 0x69c4ad85bf14de 0x1a0c5f189450522 0x86446c82ed1266)) (q (w 0x6400488ed03ea 0x8ec328890f093e 0x97e05b8e46834f 0x30fa145c4311251) (w 0xbfc3a386b117f6 0x29ac5448a9f04b2 0x5c42dc89f50a6e 0x73214cc79d1a76))) (q (q (w 0x2472169c17f033a 0x5fc4ef42ff8ba2 0x10c42178910860b 0x1434018851086a3) (w 0x2c4001838886cf 0x1d4c2178c0f08c6 0x88c62140b18d36 0xdb674e833086d7)) (q (w 0x1d1a1c4c2f71881 0x378c64343998a8a 0x2364122826711da 0x243c3b28a67011a) (w 0x25821d3c71d053e 0x30aa1d6c1770b7e 0x1c743bb88911476 0x5dc3e289a48763))))) (q (q (q (q (w 0xec40f588ab053a 0x39fc487871d0f3e 0x113a1d8c2f70736 0x14ec29c817912ce) (w 0x16fc2a785570c5e 0x215c41b89450826 0x243c3bb879f10ea 0x24cc1d8839b1cfe)) (q (w 0x285c53b43b1928e 0x83c3f943b385c6 0xb621dbca49062a 0xeca093c209024e) (w 0x1b5406942098486 0xece0c387b281a7 0x23321dcc3511681 0x2e7c48843d7862a))) (q (q (w 0xfe62da892287df 0x7b65f189bf03d9 0xd461dc83511201 0xee618582d703d9) (w 0xfee60d803106a1 0x1e02201c34b15e9 0x5c49444219b32 0x10a64b08cce8847)) (q (w 0x10ee329894b1811 0x2b2c401840f0795 0x151a001c00300d6 0x336c3a3444780da) (w 0x1b24223809104b6 0x44c1f586ad0d32 0x2c3c329844b0406 0x44e4fa87750862)))) (q (q (q (w 0xda101c5f9183d 0xda12dc38f0af2 0x28a4534444788da 0x2dc52c801488af) (w 0x2dc182801488b3 0x32a205bc0390562 0x90c1c443058afe 0xc1222dc3150522)) (q (w 0x133c4cd43058926 0x29fc1218d7888d3 0x2c4c5a28d3888db 0x50c2788e1088f3) (w 0x1b4c38b80d108ca 0x109c2c183bc81a3 0x122e0a38d7c877b 0x9244a844918e1a))) (q (q (w 0x16ec329449d848e 0x18c4463449f89ae 0x12f646d88f110fe 0x35ea260cc8311a5) (w 0xd8443f44e38072 0x13a656a889e89cb 0x13be2b9857b0fc1 0xac016827d1081)) (q (w 0x2e46e18ac084fb 0xe2c05b45078072 0x33644dc8282816f 0x14362188ddc8a17) (w 0xef624a80390779 0x232a288c2a717e1 0x2ca2290c8df0496 0x165c4444523884e))))))) (q (q (q (q (q (q (w 0x2222296c8e511a2 0x14dc29a888b15c2 0xf840fb8be48a5f 0x12cc32d8163068e) (w 0x1e3c3f282c9058e 0x122432841638e6a 0x34150879283ef 0x243c45588911186)) (q (w 0x6942bb89c08543 0x172c2128622868f 0x14fe2678e6087c3 0x151632984f517d5) (w 0x222a2a3c5db1285 0x11ba2adc8910bb6 0xe44223c473088e 0x251c78c88ea8abf))) (q (q (w 0x22c0418cc28acb 0x10c4517844b06ba 0x161e5148a2e8adb 0x2d6c093458f9a6e) (w 0xc2c2eb8dc08b3b 0x3cec33386630b43 0x90c67845a78d06 0x16be43d88891116)) (q (w 0x1c4c4d2825d08a1 0x23da12ec79f0eee 0x3322d9c8fb04e6 0xbdc6a840cd863e) (w 0x16ee2e08a488b73 0x16942d583f507a9 0x17061d888fe87eb 0x170e1258c9d1799)))) (q (q (q (w 0xd6634883590d5d 0x17165cf8b0b1199 0x133c4fa8a191249 0x172e3328d770fe2) (w 0x101e2f084070c19 0x38aa2e7cc950ca5 0x15dc10b40138026 0xab44a34217834a)) (q (w 0x84438a4217842e 0x139627288808423 0x228a2e8c9a511b5 0x16d445245e184e6) (w 0x17427d89788bcb 0x103c0ec87090e96 0x8ac10e862480bb 0x1c7462e8354843b))) (q (q (w 0x13d449043559342 0xa2c487440f922a 0x3061bb80c08517 0x4ae462812b11b9) (w 0x14dc4458a671211 0x1f400a4605984e 0x183618888e080fb 0x183e44b82451125)) (q (w 0x226c48389871165 0x261c48a461791ba 0x186646f88b5113a 0x187e44084311109) (w 0x29b2310c6c310ed 0x1c52311c3810f12 0x32340a74629848a 0x3892318c22518a6))))) (q (q (q (q (w 0x67c4da463f878a 0xcac02688ac8c93 0xa7c15188928657 0x192c1f388788c97) (w 0x13444ba86d087cf 0x3c6c449464d9846 0x237232cc8bf180e 0x2342c3413b8276)) (q (w 0x29a2336ca690cd7 0x19de6e585878b0e 0x1f9221dc5bf0875 0xa744ad82f7075a) (w 0x90c14e815a8cf3 0x1a3e284867082b7 0x10ee26783610875 0x1a7647f83b11499))) (q (q (w 0x1b0e5818d711185 0x22442ad850f10f9 0x237406e850e8ab7 0x156c44646cd921e) (w 0x23414f8d888ab7 0x156c36689a10d86 0xc400482151756 0x244a2adc6390032)) (q (w 0x24b429b89051dbe 0x18aa361ca410fca 0x19442fc856b0376 0x1b0c2498683084e) (w 0x642bd80310012 0x237a0ddc6390ab6 0x362438e89170b26 0xbdc0468a671aae)))) (q (q (q (w 0xd8421780ba8b27 0x7f41c485370b6a 0x1ffc445887f1106 0x36221c4c83b10b2) (w 0xe240468593178e 0x2322026c9a1009a 0x2404440811d823a 0x13440b8865108e)) (q (w 0x6c446c404d9342 0x23b44488e7f123a 0x22b2026c1ed009a 0x21e461388b5154a) (w 0x13602688c3115e 0x2404440811d1165 0x205c4328847121e 0x622026c9a1009a))) (q (q (w 0x326c52d8013041a 0xf402682ad034a 0x15ec01880090376 0x156a009c6390032) (w 0x68c00c404d847e 0x27d432789e4823b 0x24cc5208525119e 0xc400481ed1342)) (q (w 0x1ec0e041a3851e 0x68c24085051422 0x640c48a0100aa 0x15ec0e781cb14b2) (w 0x6400982150ab6 0x13401e811d0c72 0x1342fc8e34809b 0x156c00c8013023a)))))) (q (q (q (q (q (w 0x24b4160895c8027 0x10bc05e88e3125e 0x9ac46789051226 0x2434481f71266) (w 0x19a4354404d8062 0x125c0d38bab03ea 0x15ec0188009009a 0x85400982b70032)) (q (w 0x642eb85f90032 0x18dc009c01902fa 0x1ee2fc856e809b 0x24ca08ecc3d0aad) (w 0x313446a41898f2e 0x6c60b58c9a8347 0x6ee0fe82f716ed 0x20d45e041c182ee))) (q (q (w 0x27d431b86551216 0x7f417b89e50e3a 0x214c4178e130522 0x90c4a2848910e2) (w 0x18e464b88d5117e 0x72c6dc892e8397 0xbdc1218ade8397 0x85457188a6839f)) (q (w 0x25643f2879f0346 0x24f45d588bf0a6e 0x10dc4978ae10c72 0xc449281cb1232) (w 0x90c0bb8a988347 0x5dc3e587cc83ef 0x704453420d8486 0x22fc2bd82430522)))) (q (q (q (w 0x214c41786390ca2 0x68c709894510e2 0x125c497426b91aa 0x90c0e0426b84d6) (w 0xad445388bf0383 0x384c135828f056e 0x21c4429882f11aa 0x3d42135c1a3128a)) (q (w 0x30242e385c9053a 0x1dfc4be87e506fa 0x214c3b987790eee 0x22fc10a88a71d1a) (w 0x30b447d83610c72 0x251431b890b055e 0x21c40e589190346 0x3c2a1bec26b105e))) (q (q (w 0x112c26789250012 0xd8431c821506fa 0x30b44858e8d11f6 0x72c13582af0c6e) (w 0x132135c1a3128a 0x23a478584ef05b6 0x251426789250012 0x112c22182570346)) (q (w 0xdf60e58919085e 0x1f7c3c18a070161 0x2c3c18a83170fca 0xbdc21784f51a12) (w 0x149c72f845a8163 0x854271803911aa 0x24940048f0b056e 0x23ec24c86890162))))) (q (q (q (q (w 0x110c1be835306c2 0x3144388853105e 0x25140e589190ab2 0x9bc12b826b0346) (w 0x140c5d540b183ea 0x2c3c492800911d2 0x22fc4ac82f70b5a 0x242c3f281a3128a)) (q (w 0x2c43bb86370c72 0x23a43f081f48013 0x261c2188a8c8163 0xc44928009126e) (w 0x229c47480b1128a 0xcf44b140b183ea 0x68e25a84b30216 0x99a0e5c6370031))) (q (q (w 0x1bb45e58249197a 0x133c3f28aeb0e3a 0x19ca135c431161e 0x3654190867f0456) (w 0x64135892486fb 0x25147a486370c36 0xa740bb892f06fa 0xabc31c88bf05ee)) (q (w 0x24dc4388853105e 0x2c605888a70012 0x7d40e0c2970381 0x23544388853105e) (w 0x2c47968945114e 0x40e081883084d7 0x7d40e7c297039d 0x2c645380b111aa)))) (q (q (q (w 0x2c4137c4cf04dd 0x2c61358031124a 0x2413781cb1249 0x9be00481ca84d7) (w 0x2fec0a1870f1af9 0x5c438986a5085a 0x1f943f5807f02f2 0xa4453483d915d6)) (q (w 0x214c41782f70486 0x9bc49280b1035e 0x9ac00489370a6a 0x2fd448c426b83ea) (w 0x2f842d384f109ea 0x1c4c4e58945048a 0x24bc3f287df0cfe 0x14d44928431161e))) (q (q (w 0x7d4485801905ee 0x2d7413588d50c6e 0x126400489370162 0x2e7437e85a28163) (w 0x31f455e426b98e2 0x2e450d426f8a7a 0x279c31c80e88713 0x3a605c82af007e)) (q (w 0x182c3f28259161d 0x14d41b08b8304ba 0x2c447d893707b3 0x249448584cf0862) (w 0x22fc00486370032 0x3f400a40b18c72 0x10b6734890681fb 0x36ea225c4f51c45)))))))) (q (q (q (q (q (q (w 0x2ac43f44ef8cfe 0x1d7c75f846514da 0x1496058888c8a07 0x226a293c5090d15) (w 0x22122adc89f099e 0x4122b7c881161e 0x44082400f801e 0x19e03380148023)) (q (w 0x29d200ac0950029 0xc40d340958062 0x69e14f85b8820b 0x36ca2c9c24b18ad) (w 0xa4410445a781ae 0x16e62ac8a948413 0x140a203c535080d 0x90c1ba450388be))) (q (q (w 0x186e045864c86eb 0x40a208c5910821 0xa8c1b641038522 0x68e00d81a286db) (w 0x2fd2311c5350c45 0x11fc223462b8906 0x36346498e9e8c9b 0x153c0b883588c9f)) (q (w 0x6621acc6930aa2 0x121c28345518dea 0x44c51744878556 0x85444b41138eea) (w 0x23a45f0867911ca 0x1f142e8450783ea 0x225c6ec857f053a 0x141c34181eb0ca2)))) (q (q (q (w 0x29a43f2879f0e3a 0x231415784971e2a 0x23740fa863911c6 0x115c53945d18c6e) (w 0x7d42e8887d08af 0xeca2e8c63711ba 0x7d431b813b084e 0x1942334c5730d06)) (q (w 0x15cc33482af092e 0x6410a88e30d06 0x18dc46e84cf11c2 0x23142e88507118a) (w 0x141e22f86371d16 0x236c15684931685 0x23a433c8d87112e 0x19fc47084cf0c22))) (q (q (w 0x7d446e85070062 0x141e47188c50c6e 0x1ae22e8c317166d 0x275c5564611882e) (w 0x18dc46e46698f46 0x18dc156812a8d17 0x19fc249865116ba 0x1c4c57346c38b0a)) (q (w 0x36e446f85070486 0x14d40fa84cf11c6 0x64470843111ca 0x30d428346cd91ba) (w 0x203c430884303ea 0x2384218853511be 0x23b4472801911ba 0xe2446246d18d9a))))) (q (q (q (q (w 0x1b4636888c5055e 0x210c31c8c35115d 0x239429a880f10c2 0x237447084310da2) (w 0x1b3600c86cd11da 0x133c78b866b115d 0x238446e887d0c72 0x19ae31b86cd0032)) (q (w 0x40a366c639115d 0x203c430884303da 0x3a2368c8ed118a 0xadc4a440e98912) (w 0x175c3328d0d112e 0x6340b5887d0ad6 0xa4408181bb163a 0x210c46281ed1342))) (q (q (w 0x22bc335880f10c2 0x133c470803111da 0x1b7628388de8db3 0x39c2372c26d1a3a) (w 0x13f450246f5871e 0x1b6413685068dfb 0x133c47086f511be 0x141a36cc66b0926)) (q (w 0x1c1e457887d1aae 0x13c3328be903f1 0x38ac68185d70672 0x1c7439487830ad6) (w 0x7f40dd818d02aa 0x7b44d086d10522 0x23b438386e5118a 0x136426b88e10062)))) (q (q (q (w 0x203c4308843099e 0x10bc22f88af0cd6 0x17fc0e2404f8db2 0x296410c856b0bae) (w 0x5563358ed50356 0x7b4148820f03f9 0x28440518155118a 0x157c47684cf11c2)) (q (w 0x13c46f84811b72 0x19ac40788611086 0x22ba027c8af11c6 0x15ec44b81558cf2) (w 0x19ac027857311d2 0x113c36a80ce809f 0x13a067c0a50106 0x236a027c68b0c72))) (q (q (w 0x203c430884318d2 0x6c409541ab8fca 0x1c8c09d8f15034e 0x237c7458a730efa) (w 0x238c31c8481115e 0x13c335887d007a 0x238a095c63711ba 0x238a095c12b092e)) (q (w 0xf3a095c12b0926 0x18e4457808d009e 0x29a209dc63711ba 0x237c6ec825b0356) (w 0x4ec4628507055a 0x18e434188af0ca2 0x19ac2b9804f11c6 0x325c36e412b8256)))))) (q (q (q (q (q (w 0x7ac47141ab918a 0x6ac02781cf112e 0x4ae366812b10fa 0x2b8447681ed13c9) (w 0x122412d81bf11c6 0x23a431b88dd0cd6 0xa44095824304da 0x1bc40cc86d08357)) (q (w 0x238c46d86930d86 0x237c7458d870176 0x5c43cf871d0356 0x27d444b80870dde) (w 0x19e41dd8aeb0fca 0x374c78a829112b6 0x156440788611086 0x18dc46e804f0cd6))) (q (q (w 0x95c136812b11d2 0x21f2027c1f50486 0x552027c04f0276 0x19ac10a88970c72) (w 0x13c462812b11d2 0x4ae0468676809f 0x193209dc4f10a61 0xe3c2234155871e)) (q (w 0x6c62e486b08357 0x19520dfc2f7161d 0x27d43a38a0904b2 0x35ba0e2c5350f3a) (w 0x13c47541cf89f6 0x83e707828483f3 0x2ce51985eb0165 0x3e00780111e11)))) (q (q (q (w 0x10aa10cc5b51115 0x16d447c425983ea 0xeee2da8908850b 0xfe41a884cf164d) (w 0x16d448b45078032 0x19ae27f8d608c9b 0xe6222cc39108b1 0x133c0894399849a)) (q (w 0x1a2e3418f3e8227 0x24d2361c67d07ed 0x18e421546cd8b6a 0x1b5617b81668da3) (w 0x10aa36cc5f91755 0x37ca361cbab0d86 0x10ac36c8bab0ae6 0x1b763408b2c8db3))) (q (q (w 0x19f40c3c1870c49 0x2eac21585730b5a 0xbdc0c684408dcb 0x2eec2b985290ad6) (w 0x379c36c8bc70dca 0x8c42158bab0c72 0x2eac2b985ad0c4a 0x10ac5d5868b0856)) (q (w 0x110631b83ba8463 0x1b446f382f7161e 0xc5433287f113ea 0x17dc5dd85d70856) (w 0x1b645e38bab0462 0x14a433246e587f2 0x8c42fb8bbb0bae 0x379a294c6d91756))))) (q (q (q (q (w 0x1b645e386d11a1a 0x2eac11885f71776 0x10ac372804d0bca 0x27e43b242318a52) (w 0x8c436645298486 0x1b4626a8b668d9b 0xeea36cc1770ded 0x8c42f28b230a0e)) (q (w 0x2eea283c45f0c6e 0x2d5c4e8804f06fa 0x18dc14f83790776 0x13410c803d07f2) (w 0xe6c3d085c703d6 0x2eac2c086cd0702 0x21442e48507055a 0x7d479f85b510de))) (q (q (w 0x18e47838de686f3 0x86453f87810a0f 0x8c45918bab03d6 0xde45e386cd0702) (w 0x379a372cf3f086e 0x141c3d446ef8c72 0x10dc37285e50e4a 0x1b341c082311646)) (q (w 0x72a1bcc379178e 0xde41fc85078462 0x234267858686f3 0xfe410c86370776) (w 0x325c31c8de70a0e 0x1f021bcc3790c9a 0x14e029842507fa 0x5dc2f281eb1e7d)))) (q (q (w 0x2f1c5918bab09b6 0xff617b823106f2 0x1bbc1fe83610881 0x1096698865687fb) (w 0x8c459185290881 0x2f1c6f382f70432 0x136c218844089b7 0xfe41bc83fd0c72)) (q (w 0xff621583798a0e 0x39a098c3170261 0xefc1a58015016a 0xb4c213849516fe) (w 0x2d38072 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,7018530795329335148238718489501715),(3,15089733908562725355524),(4,1121528264113987696),(5,9445854494552153841833),(6,628937620404921124780940181586),(7,119857237680279),(8,119859854934171),(9,1121524964774281385),(10,873797844385079445),(11,136903896236219),(12,136904634491092),(16,3113005),(17,188186834760201105790816354310),(18,1085498367583641769),(19,831994842449396930543895257113),(24,2089179),(26,145138219417609),(27,15571148998),(29,11275534473),(30,13423018121),(31,13423149193),(37,15089778950057228369924),(38,136904902926505),(39,16711630906),(41,77380144799408472358166680),(43,13691617436),(46,21103421447709748394254100234649075718),(51,13020446739),(56,140754603008187),(59,136349642858551),(60,8892402604705205010601),(61,1085495069048881318),(62,873787398487720084),(72,10182836931263069331474),(73,10182981046451145187346),(74,9408852905719825391799),(75,140200014848150),(76,1333164457022914577),(77,8301940156211544694937),(78,136353670561861),(79,140200014798998),(80,208914793275469),(88,136905305038960),(89,14094924830806597451855),(90,873798943896707223),(91,574469165407708167345565540503),(93,127243427452557489923858453),(94,1144046262452748399),(95,140754603040990),(96,1071984270165729319),(97,1071983718397690025),(101,1049465171914481850),(102,129205167120538),(103,215427259534895282353441234952),(104,4783858334109949655404842350408488611697836040),(105,12580931677442910879752),(106,855784545655660693),(107,123157786034227),(109,9150422829053923229716),(110,8855491114250145751124),(113,1148518521636069526),(116,75263565325835445680275609),(119,34156102471260894323499061),(126,986394981894955163),(128,8191322751510791807128),(129,314455510358071176356681531396),(130,75264192546667947235811454),(132,2877840709131410997254),(137,126033874385065670141329412),(139,628938225310642868455247904894),(140,130869614444426742494085140),(141,1035930180957028413),(142,59378191794212),(145,886435798775245886824387584052),(146,9445746397715736690840),(147,855786745618448533),(149,67707889633648525634347033),(150,130857723322531),(151,3357699281315520987161),(152,14094753694017871347743),(153,10330604554030355259400),(157,9445746394416664543327),(160,130869688371029469389119510),(164,1297054836638056472),(166,1715930288813129778),(167,129208120066218),(168,1414162722144469018),(170,1044962122244219081),(173,314464577301718287724759269380),(174,1342104577746755623),(177,38365521994784986798818936510933061535148403638276),(178,15571148971),(179,572017632124567612),(180,1058448727910678691),(182,136352864313413),(185,963872586918969395),(189,10773132750418941878306),(190,136905171460265),(193,98967523492005),(194,70125372288515545213763736),(195,9445818464107210014951),(196,1144042963245850727),(197,98967590600869),(199,1148550411634155559),(203,1324087979945549858),(204,1324114368224616482),(205,136904970133673),(209,31606021167544139204145519899826778643484100395014),(211,1387155418031357977),(212,1657439569421631529),(213,1044962121640239305),(216,14610312240520669298692),(217,970644126849359521332597170201),(218,1333094629511577608),(219,1144046262184214612),(220,23576045865966414042644496),(221,2576019541155550585671783714701316),(222,1121522766086627540),(223,208913316880437),(224,314455510358071178005948973060),(225,123157786050623),(226,15385093523612199698485),(228,11364338363774450180132),(229,16711991515),(231,210015244476447),(238,188030850342919),(239,140203504943287),(240,1657386792662163501),(245,1121528813467279513),(246,139650460467263),(250,2039860),(251,3984938117768413618217),(252,1523770),(253,1342130966495592491),(254,1039908018682140691248810344452),(257,132506655056073),(258,1914088669464338473),(259,11476992165),(260,265742618141655060),(261,117279824537068540302327812),(262,3615931166605556752425),(263,1044962119492493478),(264,3615953696699328118806),(265,72846340749793457857699976),(266,136904701305001),(267,9372031483960523825278),(268,128653061890072),(269,38387453542908282603651134),(270,1153054011597586599),(272,140203236507835),(280,15705366637),(281,1441185969377484841),(284,1369155862660481064),(285,76775976996971740111642750),(286,572019282264277054),(298,1715922041402204228),(300,15704367156),(301,136904701567177),(302,1042375135155454510495603130421),(303,71939609631197679930515607),(305,129758144553147),(309,8855509141298811044037),(311,32342566073304170633773097),(313,8523751527),(314,1474612),(318,1396215943801511943),(321,1540300897656692758),(322,128656283115592),(325,1144034166347645011),(332,126034464676388372138213380),(336,6247611095545119411700534336274468),(348,15571148991),(349,196823789396038),(352,115758816687716191296962619),(353,13758865588),(354,1896066026765459524),(358,6369414459848786694579663816376346),(360,15200531495736849113113),(361,4888635186667774761822311968743577),(362,230905026011189),(365,129208187412649),(370,21103076649220553042591711637287256068),(372,1896063277382287382),(378,210470662604424519479910858758),(383,1144046262184230998),(385,112162871140533),(386,9187564039926101622920),(387,14228742341),(388,130304812941468),(397,1860040527677186101),(404,572017632996999260),(405,100067638968377),(411,175925887434769),(413,229253677752355),(417,314462461829107905917286924292),(419,1085496718316200105),(420,128451984265228652957433923),(422,34156102471263643907989554),(424,119861130461267),(426,127247928854483225361580114),(428,65305546098163960627262069445190795268),(430,1531270608053706825),(431,572019282264178729),(434,25501802541),(435,15034212566),(436,39881586526911834102938031823738617940),(437,15772237991),(438,3568225412492302653364547103683238041672007684),(439,112163609419970),(440,11438017276772003266728),(441,116561924366530),(442,2287648496959243943958),(444,136904902025289),(445,12617998490),(446,9408960997606695567543),(447,16107962477),(450,572013783364026447),(451,12027664488512367419458),(452,118209849516185),(459,20871741499),(460,1878059873988960291),(462,9445854489604351402137),(465,1477307135977652241),(466,101561870416186148748034056),(467,1042422289055269101519275204633),(469,9445854489604955480217),(470,15532667449810442690601),(471,1878054926186668087),(472,15533302540925483425845),(473,1153054011329142992),(475,572008833413980182),(476,1144017671660322879),(477,128657088421972),(478,8892344063958369771673),(487,50581226299412),(491,981884782848458815),(492,31133234465860564644601909),(496,77380144857965714686615757),(498,101716705083529),(499,98967322034233),(503,8043744286523381202967),(504,136351656140851),(505,7896062248093343768728),(506,1071985918561763498),(507,140754603008183),(508,128657491075162),(509,117661972283475),(510,15704367177),(513,1085495069048873155),(515,13578415989046484197455),(516,13577312604388126744624),(519,8486484176281428344927),(520,72539607947021556789100604),(521,1603468390025502793),(527,1513254010252525640),(528,1544785255562125380),(529,9372067502312450408538),(530,414365254605537312),(532,486421748863377444),(533,16644915309),(534,1035947775290556509),(537,9445854494552153727129),(541,4169374034958592942121),(547,1044962121640239302),(549,7896026188505233973311),(553,1531274456545697812),(554,130857723322541),(555,414379000178581529),(556,72846340961481333786484887),(557,38385424153314360788303876),(560,1148547113099509926),(564,3615971712747910496306),(566,29621892683360896285057049),(572,4381498186131399628722547152666716),(579,8265109729454964678809),(581,6491123774564556857594492190171161),(584,7870367241694127578591702049595417),(590,193138595360127536153602605060),(591,208914390622285),(598,2231332483792551053195901590274098),(604,31606021166182012653198222890172974050588663791620),(605,132506990764219),(606,529898789968132023236887724104),(608,107603031841645752912257078),(614,7896161310237211942935),(625,75263602201309745218134169),(626,954873082366435352),(627,123709890928812),(628,11364176226488867577909),(631,1148554809949561022),(640,28715309017133161539305478),(641,846820507485345317393741307986),(645,572007186294095894),(646,3984938123268387938354),(647,69826371223611),(648,968378385771700377),(650,93700237423229859704143944),(652,242661032893111665791353634836),(656,963872587053187123),(657,77380661380308927698772137),(658,136905304703000),(659,9482775008147238805719),(660,29621818896379103888711705),(662,93700237360177263883894871),(663,9408960997604346060824),(671,12544767872495113642052),(672,1612349146650714147),(673,140203504656538),(674,38387379683865596896174135),(675,1117024657506951275),(680,1819510327235371042),(685,981901278274363432),(687,1044962121640239299),(689,7896062250292635435159),(690,1144050657277100124),(694,462799306980337582646228057695931888353284),(695,14020507397296459579416),(709,15533212478827332804681),(710,8486502191785355862216),(711,59379735502868),(713,93696436884974090198638617),(714,163834548215851),(715,1396163717200535577),(718,954867587158016149),(719,8744815148463740526755),(720,129205166530623),(723,11364203272282331054232),(724,954862088324022309),(727,1059747404275054983727332892696),(729,1080990367828926536),(731,195720251088973),(732,58830784856124),(733,4685914399168258302005),(736,15533302540930449915957),(737,29621708125842119395303462),(738,539796868861600480423515447349),(741,72543592529311519367217212),(743,3984920108869878431818),(744,210015244443679),(752,1035920281795698728),(754,128654135631912),(759,311994441502579288905561014278),(770,762641794182471923899885387826),(773,3615976216347537866788),(774,981886981871714367),(775,837768498012119080),(776,14352066841133484998662),(779,69521056885096928407879762),(780,69521130672073223246102610),(781,27506198712051302064660488),(783,981901277200539672),(784,841850007206675450817648435240),(785,3800452665383399792678),(788,1927594522087743541),(789,1013431976378949785),(792,71939757277234254474371255),(794,237501088940082),(799,2170443155346861240948554052190212),(800,1144046262183968822),(801,123159665344595),(804,1040449724912836771),(805,98967321255961),(807,486422848576331818),(812,8855274923878597378100),(814,1720444884026613847),(820,1607835650345312324),(821,14094852773211485650975),(822,414381199201837081),(827,67707889633648525634347028),(828,7583735849),(835,3984938120519206076466),(837,1157562009607028845),(838,14351864145614343290884),(839,1153061708313141463),(840,14499438098204019703812),(841,1769969080590188548),(842,14647012050793696116740),(843,14942159955973048942596),(844,14794631044877875544068),(845,1842015130561413126),(846,9371900862525074186293),(847,1787985129843777570),(848,25692699261632521009700884),(849,1677910021),(850,3547457),(851,572016532612939831),(852,1720477324451766382),(853,3252489),(854,14315015698961427202052),(855,14499483139698522718212),(856,14610163604140780027908),(857,1805986333542449158),(858,14942204997467551956996),(859,119988027662287466500734994),(860,1751943138014003206),(861,1144037462735388731),(862,1783468335405596678),(863,117570176023058208151322642),(864,129660910084843282132140099),(865,1148546563343573101),(867,3252501),(869,13135613054937746448420),(870,15704367206),(871,1724143482219477548400143193260040),(872,208913316618269),(873,3514649),(874,572017632124567605),(875,3186971),(876,138665909085562366276973805576),(878,140203907621051),(879,6287861445034861686845379528671236),(884,3219749),(885,3252517),(886,231452701007907),(889,3252519),(890,8523409192380991725769),(893,3449129),(894,1720444884227907663),(895,3547433),(896,3186987),(897,3219755),(901,233103042428978),(905,231453774987314),(906,235302065684530),(907,3514711),(909,93699647181460495489728571),(910,3449141),(913,3547445),(916,3449143),(919,3547447),(920,3383611),(921,3416379),(923,3547451),(928,38387342839901100647579680),(929,3383643),(930,3416411),(931,229254751731762),(932,3219787),(934,1657386792662163497),(935,486442641329258546),(936,3252551),(940,3449161),(941,3481929),(942,3514697),(944,3187019),(945,1080990364607701016),(954,3416405),(955,3449173),(959,3383639),(961,3449175),(965,67707815594504740886708360),(966,1878129702909657138),(974,3416421),(975,3449189),(976,15704367109),(981,572017632728244265),(982,15436873827),(986,3416427),(987,7220805245081456353340006162628614),(988,3481963),(995,3481969),(997,227055728476210),(1001,6862999497235124338738),(1004,572019282264440880),(1006,107605171330660042675683368),(1008,1080956278068961333),(1009,195719982325801),(1012,1715922041267961876),(1014,3137905),(1022,1071985916615409820),(1024,132507057873052),(1025,12765570287955625025562),(1028,1085498367852232860),(1029,52178243255081260601996605983754985491),(1032,1071985916682657955),(1034,8892402629444485013660),(1036,195717969240100),(1038,1720444883825385534),(1042,42207329826773290011733107440286924885),(1045,1486237360290619461),(1046,130857655943341),(1052,107597534220988089853354004),(1191,1765453936896114694),(1192,193138594659056679163395096580),(1193,2089281327771555914135819929124868),(1194,123159531028549),(1195,1144046262183952436),(1196,25502253109),(1197,25502294069),(1198,1720444884026351671),(1200,15532644931812305838116),(1207,195720317820963),(1209,3800452668132514504777),(1211,69958594530104525375331509517569540100),(1212,1486240109874995269),(1213,93694961032856553415655449),(1214,3481957),(1215,3984978655114875707442),(1218,3481959),(1219,463915845555757097),(1220,1008905282778734613),(1223,1053968771675201647),(1227,60480320782389),(1228,968380583385440407),(1229,3615976216347537866802),(1230,1630365194897940522),(1231,38386863039906499629850649),(1232,102266796671027),(1233,195720318345252),(1234,1603335349118509092),(1235,3383655),(1236,1387141124581662756),(1237,1612347497383649359),(1239,3137917),(1244,3137879),(1245,108211478892380371997573199),(1246,1414162722144378906),(1248,1085496718383702182),(1249,195719982514212),(1250,13208364209366475857993),(1253,3383679),(1255,1071986469458739431),(1257,2924885),(1258,23891640325),(1259,3514709),(1260,1040432131384615062),(1262,209465488818238),(1264,1148541614467752086),(1266,1030031402612367521627907743794),(1268,9187564039926101622980),(1269,1153054011597586640),(1270,572017633064091710),(1271,1040432681274646678),(1272,11437553315291882373142),(1274,3416445),(1275,1153061708514517182),(1277,25502122043),(1278,12544177830023884349465),(1279,968391031162069145),(1281,132506990764195),(1283,1860056470931521615),(1284,195720653889572),(1285,210015244378174),(1288,1013430327178879126),(1289,3416373),(1290,210015244394575),(1294,1121527164602867913),(1295,1148521271623344282),(1296,1071984270166646953),(1298,196819494158374),(1299,17181958366),(1300,3121493),(1302,23891599365),(1303,186923084324884),(1307,25502294108),(1308,1148554810352296158),(1310,25502294075),(1313,2941285),(1314,122060556427291),(1315,414365254538403882),(1316,210015244501047),(1317,1724938037488025636),(1318,28186648629),(1319,1144042955796766823),(1320,121510263562434),(1323,130857454854307),(1324,132506722295971),(1325,70126220762173494508462216),(1326,486442639785631785),(1327,1085497268340850919),(1328,3984960641266122113097),(1329,23958749276),(1330,1080992568865448047),(1331,11363577188362316300313),(1332,25502122037),(1333,25502244956),(1334,12618036868861838114889),(1335,486421199107563540),(1336,1603343596663775305),(1337,12544200349122673680409),(1339,1441184320042999840),(1340,140754603065527),(1342,1396149973036736534),(1343,12617964804669589348377),(1344,11438098344863561375785),(1346,127006143709347),(1347,1544788553761251383),(1348,25502244924),(1351,195719647043657),(1356,486442641329111076),(1357,210563725279268),(1358,3984938119419493163028),(1361,1148544913539522743),(1362,38387010726462824154325017),(1363,140754602934383),(1364,1720444884228071518),(1365,28412966877251568434323481),(1366,1531274456680013892),(1367,8892393620597372223599),(1368,1657386792662171689),(1369,119988322814695694584037380),(1370,421967250557172199599835668075929242042372),(1371,11363464596172608708628),(1372,3615985224646304251954),(1373,1860040527677153333),(1375,1612349146650828835),(1377,242661940067096226279310377001),(1378,3449191),(1380,14130485214428430385174),(1381,1558295504554115098),(1382,572015983461122086),(1383,1603340847884443689),(1384,1387141674270367780),(1385,1612350796187099206),(1386,169328750534697),(1387,209465488818270),(1389,62129789435952),(1390,1724940787072729168),(1392,1148554809949610209),(1393,195720250826793),(1394,208913383776309),(1396,572019282264154153),(1397,3394471156330082484260),(1398,4169459615447818666026),(1405,1603343596931948585),(1406,1612349146651091017),(1407,210015244632123),(1409,9372026982009962094644),(1412,202317723713616),(1413,572016529995374614),(1415,208913316880444),(1416,572007733902352406),(1418,508957341132669001),(1419,1657386792527724585),(1420,3984938123267783753778),(1421,11363464597822077575204),(1424,32644797429120939409686569),(1425,15705358435),(1429,140754603065531),(1430,140754603090107),(1431,1396148323836420134),(1433,1144051209583525947),(1434,38387564232380472663433271),(1436,1720444882482815007),(1437,11585127268431583174682),(1438,1040435979876753577),(1439,594280739987771709756495724636),(1445,1720444883825385566),(1446,9445854480257496055977),(1447,767592950577760924499639156758),(1450,572016532612694076),(1454,1153058407294771353),(1455,129205368488123),(1458,108208306737015008109715529),(1460,1153061707440644286),(1461,140754602672223),(1466,8043735249083731468372),(1468,117279824370417759823200260),(1472,572019282264227881),(1473,3800443657084633423922),(1476,1441214007125401641),(1477,1342104578082299938),(1480,1387141124581662761),(1481,1080994768224878794),(1482,767586904140746863177292742709),(1483,3984766966688788135956),(1488,93094003535909572592468022),(1489,163834346430501),(1492,1720444882952609847),(1493,16108044397),(1494,195720318378052),(1495,1720477324451766366),(1496,104465954169003),(1501,139653681234029),(1502,210015244501051),(1503,16175128745),(1504,65289926931152704991846453),(1506,72846377827951733141864608),(1507,128655075156022),(1509,15532464787827211018276),(1511,1144037465285902431),(1512,126458199302230),(1513,1531274456545771597),(1514,30830375736082308503060484),(1515,1896066026362781716),(1517,4685936917166395187255),(1518,228706942173243),(1522,15121510078609214046209153087049875460),(1523,11437553315291949621270),(1526,1845904795555053733128031566872580),(1527,208922243137644),(1529,14130669882906021371977),(1531,999917329071923353),(1532,69516998114954769623924764),(1533,14647124667723489001476),(1534,6198790602642570936341),(1535,77380440019376194557911200),(1537,1080990369439539311),(1538,14093884491596361588791),(1540,1603340845535633449),(1541,3984938123267783712821),(1542,15533275520425351880754),(1544,12544200348022356746265),(1545,1603340846676647972),(1546,1531274456545771587),(1547,16644915299),(1551,1085498367583903945),(1552,1477227411921223688),(1553,10330559518033947336712),(1554,129758144315583),(1555,128654940856372),(1556,1540292101295194191),(1561,1720444883556851791),(1562,314466391686580903445161623556),(1563,83418980863148113956872210),(1564,1387139475112828948),(1565,1117021365884412015),(1566,23958749244),(1567,230284051237417362433687814148),(1571,25501851693),(1572,573054283329631686129015550566036861403140),(1573,130857723322411),(1574,1896069324696117301),(1575,98966449619093),(1577,130857387475127),(1583,1540282755446382662),(1584,208914793062453),(1586,943375599862390902384969048114),(1588,1042367577930015173592267931652),(1589,17114685627),(1590,1531274456948449348),(1591,1121523313560445097),(1592,13624737989),(1593,1080994217731006676),(1594,208912914014237),(1596,1040455223880638665),(1597,127006345199799),(1598,1878059875398467634),(1599,1720444884228071486),(1600,188022327492615),(1601,1603343596932210761),(1602,1715925339601297461),(1605,1062978718233223331),(1606,117661368910023),(1608,8539877397150623004739092028112900),(1611,136903627563161),(1612,13208440770560141221967),(1615,1896069325300359218),(1617,209464213651524),(1619,70126184012817579743191176),(1621,215427259018350419494434127897),(1623,29621708112329671178600470),(1624,255041944848955752161738883076),(1625,75264524574546076341141640),(1626,31133455808773400576704534),(1627,15906717853),(1628,209463542431794),(1629,1724175665335251888982071854546948),(1634,1720444882751512631),(1637,1630365194897940554),(1640,26297272829386279717584921),(1641,1030031402612367521627840618546),(1642,3394471156330082484244),(1644,1720444882751512638),(1645,1751954682080706564),(1646,1085496718316462281),(1648,130857723322555),(1649,25502253115),(1650,1657439573716639852),(1651,102770500975310554949681181),(1652,103366957998188231062380569),(1657,8892402629997261095081),(1658,117572721930475793989894150),(1660,117660831645847),(1661,945824576729604571421774839814),(1664,4685914397519326462002),(1665,1396163716932083743),(1666,242662544862056434120058617881),(1667,1441185969377550384),(1668,4685882870122777395253),(1671,1878054926387961875),(1675,21542830140),(1676,486422848643465264),(1677,1148548761762881719),(1679,140203706269879),(1681,13355938164705535516714),(1682,23958749237),(1683,102816686727337),(1684,63140905876276551261260658836693368836),(1685,7047484991408358850696),(1686,1153061708312830135),(1690,59377587773466),(1691,208914457780309),(1692,62128984391748),(1693,23891632164),(1695,11806195463340117188633),(1696,1441211808303480877),(1697,1080992565644075062),(1698,32644613074284487991795737),(1701,1657386792527847503),(1702,196819494387719),(1703,12618144951404268347417),(1706,7248191529),(1708,940939010721994251028346396754),(1709,8892375579808905896072),(1710,208912913965085),(1711,25502064669),(1713,12618144960200965808201),(1714,11363464596172743024660),(1715,896301837887633380293108015195),(1716,126457461932231),(1721,1121527164602753222),(1722,116561924382917),(1728,855785096552456355),(1729,98967321255991),(1731,508957341266911305),(1733,1396185707164639270),(1734,208914457518133),(1737,968374537346662553),(1738,1148520721666203814),(1739,6247665526216056093914274134720536),(1741,13135162773049664241864),(1742,169328482099236),(1743,11437553315291949621286),(1744,1116993324109840424),(1745,117658147291287),(1746,9445854480257496047785),(1748,1008905283852820539),(1752,954863186761908281),(1754,140754602959063),(1756,140204444491991),(1758,140754603040951),(1760,130857655845051),(1765,123159933780061),(1766,195720318345284),(1771,15839617215),(1773,11437553313642615029782),(1774,486442642000461874),(1776,16711942196),(1777,136901748514985),(1778,16108069021),(1779,128654940938292),(1780,3984960641266256355401),(1782,4058770141606545367113),(1784,130857454854335),(1785,130857454854327),(1787,1121528814340202687),(1788,27985281083),(1790,69825297350715),(1791,69826236891195),(1793,10404224894390134603803),(1795,140204444491998),(1796,119860459299015),(1802,1153061705091571862),(1803,1387141674135920659),(1804,968378385771602073),(1808,60480320667690),(1812,140754603008190),(1814,4169446078257838858281),(1815,130857655943335),(1816,8892393622248250540201),(1817,140203236196535),(1819,104465887043753),(1821,508967238280634409),(1822,1040435979809628329),(1824,1541591888941272553707278082113540),(1825,1071983719337189542),(1826,1441185969377550368),(1834,14020642520683947442356),(1840,12544767872495180750916),(1843,3800470677031586553897),(1846,136351657132089),(1849,963874786144231579),(1850,139654621216831),(1851,508960639465988146),(1854,208914793455669),(1855,1144030867007455301),(1863,16644472893),(1865,1414164371814653978),(1866,115461787800176897257627742),(1868,127006345191574),(1871,1414164371814653994),(1872,6652907672143294846624773991104518),(1880,139654621692134),(1882,208923317321788),(1883,986394983572717723),(1888,136351656124469),(1891,140204444623035),(1898,968380584794800279),(1902,886437612311621326649788104756),(1905,1085491219281576092),(1911,6937178365188342412731275467743314),(1913,14832672962),(1915,129203757678755),(1921,14020669542281711665278),(1924,106663500800151),(1925,8855274923878597517424),(1926,1657386792662163504),(1929,10805797016),(1930,12483723325),(1934,195719647109197),(1938,15385080012813586153514),(1939,1035927978377003071),(1941,589330793994136373050939465879),(1943,1117021365884846148),(1948,959373384130699413),(1950,66498890031618932925022361),(1956,6912581673),(1961,571695479645807662086129040510033537843204)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475784 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfe4267866d04b1 0x10ac11884430032 0x19441f28ca684b3 0x15fc21384930c5a) (w 0xeec31b842a87cb 0x8345e3425984b2 0x10c42f282af05ee 0x10cc32883bb03ea)) (q (w 0xc433e863707f2 0x8c45d5857f1646 0xa1412c82190932 0x1942220c42b07fa) (w 0x2f1c15784db8d16 0xa1424c8bab0afe 0x10ac12c821907fa 0x379c15a84da8a0f))) (q (q (w 0xfe42188507186a 0x2c8c3d083bb0032 0xa1424c8bab0afe 0x16d4437885107fa) (w 0x8c421582590432 0x10ac31b84411776 0x22646aa88b08433 0x9663f6865c8463)) (q (w 0xb2c0a4804703f5 0x2ba437087030592 0x1ae44a7864b0212 0x17442f1832f0666) (w 0x3c5432c8311046e 0x1fac4e587310d4a 0x224c42e883f0fbe 0x13c78587e1116a)))) (q (q (q (w 0x3c2c02785bf19c6 0x7ee5ea846a808f 0x2982038c67f00e1 0x22d2142c4cf06f2) (w 0x1f9432d82ed0c72 0xde41b08e610eee 0x244424988f1099e 0x120424689010062)) (q (w 0x38a215ac071009e 0xa1448a42cb8cfe 0x23c448889010596 0x12341fd84930062) (w 0xa16277865f0902 0x1c5438b8b6b0a05 0x18e44d0432f8ab2 0x14f432f83fb065e))) (q (q (w 0x226c0978876865f 0xab4449860f113e 0xc6c16842a98552 0x226c43b855b03ea) (w 0xb442c08d5a85a3 0x12341fd80310552 0x125c01e865f0902 0xaa602782850926)) (q (w 0x12341fd898703e9 0xb46027865f0902 0xde610c84cf1bd1 0x124c19782d10551) (w 0x19fc240848d092e 0x240a154c2850a7a 0x2222168c885011a 0x27da097c907025e))))) (q (q (q (q (w 0x914097432f8cfe 0xd8412a865a8777 0xeec0fa43fd8d9a 0x123401882a91242) (w 0xcbc0278285092e 0x23e41bc89088553 0xcbc15489351246 0x13bc249848d0062)) (q (w 0x16f432d42a9850a 0x31f4128856d05de 0xcbe267877513ea 0x15645d584cf167d) (w 0x123448584ef0902 0xeee2498031124a 0x16d473089d31759 0x38a449b442b86c2))) (q (q (w 0xaa633f82a90776 0x8443978377169d 0x33a446943bb8c6a 0x10aa220c8f91116) (w 0xd34491442b899e 0xcbc3d4434d9242 0x242407788b2865f 0x23cc122834c81df)) (q (w 0xde4077434d916e 0x2c62077c34d0702 0x23bc29e85b1099e 0x91417680ef11f2) (w 0xcbc45840ef869a 0x201c42e88b310f2 0x3bc41f88bd0246 0x46c1fe40ef869a)))) (q (q (q (w 0x3bc47b8907085a 0x13c15486390596 0xfec24984970062 0x13bc32f8481091a) (w 0x158c70a40ef850a 0xd8455588c68237 0x16bc16b89fd05c2 0x1dd438b83691dba)) (q (w 0x140c3c289850f02 0x197c1fd867509e2 0x3b1c113811b0c72 0xa1407780710ce6) (w 0x124c24b867f09de 0x2462077c481091a 0xc8c07741239dde 0x48c29a8a86850b))) (q (q (w 0xeba091c93711aa 0x197c240848d07f6 0xaa63c08285009e 0x2bf41cf86090a9d) (w 0x232446383610702 0x1e743ad89850552 0x123424987810f0a 0x1e7453842cb8a6a)) (q (w 0x3243048a9c865f 0x1ea41cf83a115fa 0xe04233832f0eae 0x2324463887b06c2) (w 0x20c51740c98a6a 0xa044eb838312a6 0x13dc05587150422 0x204c47788f310fe)))))) (q (q (q (q (q (w 0x1ea41d189bb16ca 0x3bc18587270eae 0x92c28184f10a6a 0xfec09182cb0192) (w 0x123424b84930cbe 0x13c018867f0902 0x3241258747050a 0x13c09185350596)) (q (w 0x123432f83fb050a 0x20e24084970926 0x241c3ba842d1cc1 0x324393852c8193) (w 0x20c47b890706c2 0x123424984970062 0x140a041c481050a 0x1e04091ca3909e2))) (q (q (w 0x92c4cd80c91646 0x241c468842d06c2 0x197c1fd803111ee 0x29fc01a40c9809e) (w 0xd61c0824b04de 0x1aac01a842b1191 0xfbc09e86bd1d42 0xe0423383a31376)) (q (w 0xd664085030a6a 0xd443f8597118d 0x140c2788a390882 0x1c9c3ab87810f52) (w 0x181c32f83fb0062 0x4f61d788c6806b 0x92c15481230f19 0xd429a865f07f6)))) (q (q (q (w 0xa1402780830192 0x120424684970926 0x23341b0853e8247 0x1dd409e81231192) (w 0x20c0648535006a 0xfec24984970062 0xa14027865f091a 0xd607783250902)) (q (w 0x12ac0ea81d70971 0xb1c226844f094a 0x1cc43a189d71d26 0xb8c53387190e42) (w 0x219c45a8173011a 0x245c31c88491036 0x240424b88831b7a 0x124c47880311222))) (q (q (w 0xc2c142804f006a 0x123432f83fb01de 0x2e0a041c67f0902 0xfec2908915099e) (w 0x244424988f10cbe 0x20c24689010062 0xd62408035050a 0x309c50982e30c09)) (q (w 0x2ac4bd83bb0e4e 0x2684185865f07f6 0x220427284688107 0x124c24b8031110a) (w 0x197c240848d07f6 0xd8429b84688193 0x232446388cd11a6 0x48e32f83fb0062))))) (q (q (q (q (w 0x4f601a8ae10569 0x322041c2950105 0x48c09e80830a5e 0x12044d081f50c8a) (w 0x3bc2498497091a 0xd45708285009e 0xd631c80ef064a 0x2da415782270235)) (q (w 0x19fc190837d0ce6 0x1c8401980d08107 0x7dc29b8b9111f2 0x248a064c0ab1756) (w 0x1492068c9251c5a 0x19fc21b80c90cf2 0x1c402780d1006a 0x245a064c03115c2))) (q (q (w 0x19ca068c9191c5a 0x15e406440ef8cfe 0x7d40778df10ae6 0x7d2064c1af1b06) (w 0x37dc068411b8526 0x32408d81f51b72 0x1c40278ae101de 0x22944bf889e8193)) (q (w 0x15ec5d5889b1132 0x19cc6f885730af2 0x2b8433f80310c6e 0x350c4bf40c98192) (w 0x232446388cd11a6 0x37c41fb85730af2 0x19fc01886370ce6 0x7d2064c0c915c2)))) (q (q (q (w 0x1c402780c9048a 0x32633f8a7880e3 0x34633f8b2b1342 0x58a077c71714d9) (w 0xd844cd8aad0eee 0x23dc483842d122a 0x213c413886d1242 0x14d407786288237)) (q (w 0x7ac05840ef809e 0x48e28a84bd12b6 0x14a429284331105 0x232c480861912b6) (w 0x1f94393812301de 0x46c29a87130e8e 0x197c1fd80350cfe 0xd6018804f05da))) (q (q (w 0x256c53385230a49 0x19fc2c28b5d0e36 0x309410c40ef85da 0x12cc32d83c10b5a) (w 0x3bc30b84e9099e 0x1e3c3f287270e32 0xfec38987470f96 0xc402782ed0cbe)) (q (w 0x4bc5ae835481df 0x2484216891502c6 0x14d4427882710da 0xc2c278803501de) (w 0x19cc33883fb05da 0x32431b81f51b72 0xc432f807101a2 0x18e433f8b2b009e))))))) (q (q (q (q (q (q (w 0xbb416b804e806b 0x133c401407185c2 0xb7c46688c901da 0x914121804f0106) (w 0x1f943ef87130e86 0xfec5d580710caa 0xc432f863703ea 0x17ec33784f11b72)) (q (w 0x18043018b23044e 0x14c201ac0351c0e 0x31944ac40838286 0x22aa064c243062a) (w 0x16fc06440d18cf2 0x133c69c40ef8522 0x34606889448237 0x48e13986791145))) (q (q (w 0x13a097c4cf1629 0x5a09ec6bb002e 0x15f451041638c6e 0x13cc27b86bc82e7) (w 0x24c000880a84df 0xa1601a892e8503 0x296a093cc4f024d 0x17c42d242a98afa)) (q (w 0x66c0268dca856b 0x132165cdcb037a 0xb2c09e42e38336 0x120423d8dcb0c72) (w 0xb2e1b08bac827b 0x209c4688f270381 0x7d2197c84f10da 0xd44c7434d81a2)))) (q (q (q (w 0x25121b4c93b06ab 0xde65328285850a 0xda21aac355149d 0xd561bc835514ca) (w 0x22841b4c6791171 0xdf633c81f486f3 0x2a40a0439f914a 0x24942ed89228283)) (q (w 0xc5c0a28e448747 0xeee0638e44875f 0x33543f2863317ad 0x23417b829f14d2) (w 0x17444dc8d4e87df 0x29942eb817c87ef 0x2c3a0bec5db073e 0xe8c21884cf0fd2))) (q (q (w 0xd0c17b88e9002e 0x234438882f10a6 0x149432f86391606 0x37631b80dd02fa) (w 0x39f4496417d850a 0x366c6e58a62850b 0x18dc01880351756 0xe7e1aa85d7143a)) (q (w 0x250447f83b105a9 0x175c50e81f5073e 0xd5431b817d01ba 0xe7e6f8867285ab) (w 0x38f21d1c42118bd 0x18e41b443fd864a 0x32121b4c8a102fa 0x85414288cf0a6e))))) (q (q (q (q (w 0x247c21b892d03ea 0xc9463744218062 0x5f421080bc8857 0xb54489836906aa) (w 0xd410a80d0817b 0x108a1b4c03511b2 0x7d2210cf03099e 0x2f406e835506d2)) (q (w 0x243c4bb871286ab 0x18dc41b885707f6 0x2e5c3948d03129e 0xbdc12182910fca) (w 0x16c443a88571cfa 0xd540fa8035123a 0x5f416a89410bba 0x2f606e80bd006a))) (q (q (w 0x194a0bec6391185 0x25142d884430842 0x2944a842d59282 0x18dc48740a58152) (w 0x313446c40a985aa 0x6437a85c085ab 0xe9a1aac4811186 0xda6461889105ee)) (q (w 0x8ec1c48c0b11b1 0x16c429b8afb1156 0x133c1b48481128a 0x243c1aa89290516) (w 0x230c05487e50f3e 0x18dc49989410c72 0x2b4c1bb847886ab 0x14dc16a82151276)))) (q (q (q (w 0x41401c8929099e 0x16c456280bd0b0a 0xfec4878941128a 0x2244499849306aa) (w 0x18e446182f7074e 0x34431b80a90fca 0xec447f86391186 0x230c05487e50c6e)) (q (w 0x277473e40a98c72 0x18dc1b942d5862a 0xc141df834b00a6 0x1a0c2bf84930076) (w 0x10044f54053884e 0x1f41b58ef686ab 0x62c65b85130716 0x13b4028812113d6))) (q (q (w 0xeac01a80191c12 0x14c406c80df0c6e 0x384299835513d2 0x124c32880531966) (w 0xecc2bf8683084e 0x1f62bf8683084e 0x38423985130a61 0xd2c00c830501b2)) (q (w 0x109c01a8ef30806 0x15fc341865100a6 0x36603e86370926 0x2ffc0708d750609) (w 0x15fc341865101b2 0x1f431b80530926 0x14c1ff89ea80a7 0x15fc341842700fa)))))) (q (q (q (q (q (w 0x1f618f82d680a7 0x34206cc2590c25 0xd32068c1f500a6 0x18e408b40df8c0e) (w 0x38606884970902 0x325c0c5cabb11b1 0x5dc29a89c30f36 0x3444558e7f001a)) (q (w 0x230c00c828b1276 0x14d441242598c72 0x133c31c8259121e 0x34449d80191252) (w 0x104c0d84259921e 0x25f44eb86951812 0x1c7c39085390a76 0x90c17b8d9d1586))) (q (q (w 0xabc043808f11b2 0x215c1fd81170d42 0x243c47f8875106e 0xa3c0688e7f0c72) (w 0x7d40bb85730ca2 0x251434180e104b2 0x38ba08bc8ab01be 0x27041f08a1107aa)) (q (w 0x344a084590be2 0x111c2af862f0a6e 0xa8464b81c8801b 0x344d287a50e46) (w 0x18e40fa8177022e 0x243c07082590ae6 0x1a0c06888ff1156 0x24cc31b80df128a)))) (q (q (q (w 0x3465ba8900801b 0x37f206fc44b07ad 0x34da070c4cf09ea 0x1ac3494117935e) (w 0xf2a0d8cd3908a2 0x1d240d883dd06b6 0x199c2f18137129e 0x272c3f287770cc6)) (q (w 0x12d42df86530fbe 0x726139840e8363 0x9660a382fb0849 0xa862e38a631e39) (w 0x37e33180df0cc9 0xc1629d82510f95 0x13b21a6c9991421 0x196a028c05500a2))) (q (q (w 0x217a02ac3eb07d2 0x5dc42d82150412 0x184176824504ca 0x22104c4430032) (w 0x216a004c1eb147a 0x284c4fa800915aa 0x64104808d10b2 0x133c435886910e6)) (q (w 0x27d457284431426 0x82625487468013 0x24432863710e5 0xd5601a886a8013) (w 0x299c292436990ea 0xbb431b895b1216 0xdae4fa82451426 0x13a448f81eb0add))))) (q (q (q (q (w 0xdce50989f505da 0x2c3c1b982b50031 0xbb4122844314ce 0x240a1b9ca1313ea) (w 0x241c00c85350412 0x8641b982b50c6e 0x3a7c74981d306d6 0x25641888a690b5a)) (q (w 0x82639989f5048a 0x16a21b5cdcb15c9 0x26a412b8b9117fa 0xdce176824504c2) (w 0x72c01882e30019 0xd41b542e38412 0x19421b5c2e313ea 0x243a1d5c5810476))) (q (q (w 0xbb41b58929161e 0xb8e171820913ea 0xec6498836b8c6e 0x235c1868c4b1d3d) (w 0x25421eac36b0e66 0xf521eec8551066 0xec434085f314f2 0x8644fa8d8d0b5a)) (q (w 0x250a1d8c9f51b1a 0xec41b58d8d0b7e 0x2e8c74f43b193ea 0x4dc2ca8e9e87ab) (w 0x1114043874701f6 0x195c6c68733048a 0x133c4fa8d5d05da 0x1b243848281059a)))) (q (q (q (w 0xcec34c86b50db6 0x24399824506ca 0x4546c683ed0036 0x9944fa82ed0cae) (w 0x8642c88a1305da 0xa0612289f51b1a 0x20442a8cdb16f1 0xdac00487470502)) (q (w 0x4546c683ed0036 0xbb413289f50cae 0x1a62140ca13048a 0xfb400486c906ca) (w 0x27d417686571b1a 0xa04222806f186e 0x195c08a801b1636 0x914176826513ea))) (q (q (w 0x4dc1ea41159426 0x2a24166807501f6 0x1a6436d8733048a 0x2400e86b50e12) (w 0x804176865707da 0x12a408a89f51b1a 0x55c08685490e8e 0x9141888e9f1d26)) (q (w 0xbb432b81150e66 0x1172004c9f51b1a 0x244a3407586a6 0x1bd2004c3b106d6) (w 0x15ec08240fb88fe 0x11b446c41058032 0x3415b82ad1122 0x133c2df8de8821b)))))))) (q (q (q (q (q (q (q (w 0x243c00c8929128a 0x45649d88ff0c6e 0x5ac4d382bb0399 0x4344fe860b0ee6) (w 0x224401e88c3099e 0x4540f585810c72 0x243c499800d0702 0x24ec29a88ff1cfe)) (q (w 0x18dc00c828b1252 0x3434183aa821b 0x16fc6a241159266 0xacc15b88c31122) (w 0x18dc48788ff001a 0x22441c4818a826f 0x16fc5388d450f36 0x4544a2813703ea))) (q (q (w 0xa2c086891d0902 0x24cc49d80190a6a 0x43631b890f11fe 0x18e446186370d39) (w 0xa54668891c826f 0x230c24088d90486 0x18e408a82171122 0x24cc09b894503d6)) (q (w 0x43431b8e7f121e 0x66c054410d801a 0x124c31b800d022a 0x742054c933021a) (w 0xd4c0b584e319ca 0x2a449d8dcd1412 0x25142c2823b0b7e 0xe43f387c70f3e)))) (q (q (q (w 0x2c3c3f283a71122 0x45448781051252 0x24cc0be82f70926 0x36086800d0c6e) (w 0x6445128415070d 0x6344e040a98a82 0x43668b8336820b 0x26208ac01710d1)) (q (w 0xbdc19b873f0df6 0x7d40d78257053a 0x4de17b83368133 0x177c031806501b1) (w 0x19604c887280c7 0x21ca04cc5f7073d 0x30440fa40d986d2 0x23414a80d310e6))) (q (q (w 0x43202fc05f00c2 0x21c42df82f70522 0x21cc032885b03d6 0x216402f886281a7) (w 0x85442f80d302aa 0x15ec435863910ba 0x17e439806510b6 0x7b4069c29106e9)) (q (w 0x21a450880170146 0x184221805f099e 0x217c31c885d0cbe 0x216c4358481042a) (w 0x17e06c887300ca 0x17c086c63710c9 0x18dc08a405f90e6 0x8244e5886119b2))))) (q (q (q (q (w 0xa44722873d0e76 0x219c4398061062a 0x217a02fc0d900be 0x216c439805f042a) (w 0x18e442e405f80ca 0x21c202fc87300be 0x19442c0806184e6 0x21ac01a848110ea)) (q (w 0x17c5fc806510b6 0x10c02d8041008a 0x21d206cc87300b2 0x2fe401a868300c2) (w 0x16c020804500be 0x36443980590086 0x299c08640d990d6 0xbdc09b873f0e3a))) (q (q (w 0x90c15b8859051e 0xacc42e82ad10be 0x19442d887301b2 0x17c0318bf881b3) (w 0x10c02d8041008a 0x21c406c886700b2 0x4361aa887280c7 0x21d443581eb00c1)) (q (w 0x19442d8859021a 0x11402f8bf910e6 0x164021805b0082 0x2ac18a850a821b) (w 0x219c439803510ea 0x182086c10d01b2 0x217c15686510d06 0x2fe4032885b021a)))) (q (q (q (w 0x16c020804500be 0xd443a80590086 0x1604031406190e6 0x184439806510b6) (w 0x186439803510ea 0x219443184cf12e5 0x13d4030848d0926 0x219c439803510ea)) (q (w 0x11402f8bf901b2 0x164021805b0082 0x17c0e5404190d6 0x106020886910e6) (w 0x1aa2021c4d717a5 0x2e4a022c0df002e 0x8b431840599c12 0x17e53583ca80b7))) (q (q (w 0xcf43a485b50795 0x18e1268ab280c3 0xac01785351969 0x1964258437005a) (w 0x77206cc1b51079 0x18dc42340df88be 0x21542ac81ca821b 0xd4426406580ca)) (q (w 0x4de341884c822b 0x215c09b827310a5 0x211a08ac855022a 0x215209bc6371842) (w 0xbc09b415583ea 0x9f209bc8550052 0x21120bec28f055a 0x21240be8b4d026e)))))) (q (q (q (q (q (w 0x1d7442a811500ca 0x35343d8872f0f5e 0x1bfc0aa80d902aa 0xb40148d4d0f62) (w 0x18e441f40658a6a 0x2c2c41f40d98cf2 0xac10a86391082 0x20f208ac065109e)) (q (w 0x214c2df811501b2 0x213401a868310ae 0x4562bd839c81b3 0x45441e82930db1) (w 0x18e4420883f0486 0xa40158c970912 0x19442780d9005a 0x456046883881b3))) (q (q (w 0xcac42382430d9d 0x85441f86371082 0xb4014802b0c72 0x36441d8065109e) (w 0x1e7408a810c826f 0xa441f81b50df2 0x213c12d8845005a 0x4dc41e82a300ca)) (q (w 0x36631c80d91076 0xe843aa877f01bd 0x211c014802f06c2 0xa631b80d91092) (w 0x14c4ac85bf10a5 0x213431c8215107e 0x1944278029108a 0x77461f40298fbe)))) (q (q (q (w 0x4446a083ed0e2e 0xa44069872d09ea 0x362c1db8a6912b2 0x1f7c016802b0ff2) (w 0x10418a88490e76 0x36401a885703ea 0xa642680291082 0xa43bf81dd108d)) (q (w 0xda014c63701b2 0x31e2015c57d071e 0x17e46f9402d8a12 0xa60148854805f) (w 0x272c3a18aa90361 0x16fc2e786530fbe 0x10401484cf0862 0x34e2be82da80cb))) (q (q (w 0x23ac49c8bdb11ad 0xfc447540d9928e 0x22a473388d681bf 0x1874117410d91d6) (w 0x43608689388223 0x43208ac4950309 0x228a09bc9390a6a 0x231a0aac8bb065e)) (q (w 0x22c4409889902b6 0x14a0adc0410052 0x104356417d83d6 0x62e02086ae830b) (w 0x12a0c8c0410d61 0x10435a404b8082 0x6d602086988363 0x73601480410d65))))) (q (q (q (q (w 0x74601480410d35 0x77602080290d71 0x85e01480410d79 0x8be0148041129d) (w 0x1a5211dc0290d19 0x1045f6427d8052 0xa434842818052 0x1e01480068517)) (q (w 0xb92149c0290d2d 0x1a4a14ac0410052 0x10465842b38052 0xa40208c688577) (w 0xa402082f4859b 0xa4020802285b7 0xb960148bfa8047 0xbd6014804119e9))) (q (q (w 0x7f2195c02919b5 0x2f920fec0410052 0x34a2197c0290082 0x140219bc0290082) (w 0x3d4a19dc0410052 0x1eda19ec0290082 0xd0a1aac0410052 0x1b7a1a1c0290082)) (q (w 0x30d21b2c0290082 0x32421b4c0410052 0x10462443758052 0x1040dc43878052) (w 0xe760208ab48373 0x3902105c0410415 0x104084439f8082 0xa414c41098052)))) (q (q (q (w 0x1041b642998082 0x10422d436d8052 0x10465d43a18052 0xa42f743a78052) (w 0xa424e43ab8082 0x10402e43b18082 0xa40dd405d8052 0x10408141bb8082)) (q (w 0xa40e041038052 0x1040d141c18082 0xa430841a38052 0xa41ac43b78082) (w 0xa431f43598082 0x10467d43d58082 0x10405243e98052 0x10408940a58052))) (q (q (w 0x10413741138052 0x1041ee426f8052 0xa601480628083 0xbfc27a81c91249) (w 0x7260ee818480c7 0x26942a78201073d 0x1334285420186c2 0xf7611d818485ff)) (q (w 0xa440fe872906c9 0xfc606f87ca87db 0x24fa071c0b901c5 0x86432943fb8a8e) (w 0xc0e181837a8803 0x16941fdc0bd07f5 0x42419844038bae 0x103e1b38a268213))))))) (q (q (q (q (q (q (w 0xfce19083f3143d 0x65e10b86f3032d 0x207c1d0863705a1 0xfbe1f781f485a3) (w 0x66c1eb80bd13d9 0x9cc2df8921042a 0x7ac4928035001a 0xfbe48f83ef110a)) (q (w 0x240a20ac035123d 0x23321f7c3ef0c6e 0xa7c19e44218742 0x27f41c285c90eee) (w 0x135c40f8361153a 0x18e445b808d0a6a 0x9cc49281eb110a 0xfbc6e58035001a))) (q (q (w 0xcf631b8903085e 0x19442d682ad0b89 0xcf4479849307ca 0x22dc0f5855908be) (w 0x249434185810c72 0x372c01a800d04e6 0x108219ec63707de 0x244409e8651055a)) (q (w 0x221445b808d067a 0x160434181eb0c72 0x240c40f8273124a 0xfbc6e58035001a) (w 0xb44466413d8c6e 0x7ac01a800d042a 0x22dc31b83ef1b96 0xb4609e89210c72)))) (q (q (q (w 0x66c1eb80bd0b95 0x3448182f7042a 0xd4168813d1242 0x4f631b83ef1b96) (w 0x4f609e8639116d 0x702168c5e3045d 0x227c40f88cd07ae 0x3494571433d827a)) (q (w 0xfe4491813d113e 0x8dc68c43d783ea 0xc7c5af43ef8b7e 0x22dc006833d07ae) (w 0x47c06643f98c72 0x18e445b83f9067a 0x1ff219ec00d07ae 0xcf402b81e30bea))) (q (q (w 0x24941fc82c307ae 0x22dc09e889f0cf2 0xa740dd433d8c72 0x18e445b8177048a) (w 0x4f444f881f0c1a 0x4f619e804f001a 0x4f212ac25513f5 0x160c169413d882a)) (q (w 0x1d603f807485a7 0x8443d482711449 0x16e431b895484e3 0x13c451c857f125a) (w 0x2a9c56d433d85ce 0x15ec49788a1046e 0x70a1ebc4f10ae6 0x1cdc16482851b7a))))) (q (q (q (q (w 0x1f2c31a84a50fbe 0x22e406b892f0fa6 0x24ac3d68639067a 0xc409e843707ae) (w 0x35e02782e71226 0x2f3c065857b1665 0x32e278804f01ae 0x35e2078163179d)) (q (w 0x90c6f040cb8196 0x103c5e741c39bba 0xf5e74981f4867b 0xfe663982230805) (w 0x2f3c2788a4507ad 0x1cc418883f90cbe 0x15ac31b8ce30fbe 0x143c2eb8c030196))) (q (q (w 0xf5e06b837f009e 0x13c41eb80bf0019 0x12c420840bf925a 0xfe617385371a6a) (w 0x233a201c2930aa1 0x13c433a832507f2 0x2f406b804f06fe 0xc409e80bf0b22)) (q (w 0x2fc1eb800c817f 0xcf42c8804c817f 0x22e410c8d5481af 0x35c45085910c72) (w 0x1c9c2d68df881af 0x6341118d9f056a 0x22e414881cb1382 0x2f3c06588cf0c72)))) (q (q (q (w 0x35c4968a39001a 0x72a065c0bf09e2 0x2f3c31c86bb068e 0x2fc06584f11472) (w 0x13a065c0d7125a 0x28e45e780cb02c6 0x13c405f80d7125a 0x6f41a3804c817f)) (q (w 0xc405f86890c6e 0x13c31c8da88197 0x35e018800d02c6 0x270402640cb8196) (w 0xdac3938d8b031a 0x16040e586391172 0x13c06588cf01ae 0xc4344800d02c6))) (q (q (w 0x23c1ee404d817e 0x14dc25640cb810e 0x19f405e813d0946 0x24b405f804d179e) (w 0x1f9c3dc82431996 0x22e42d882f7050a 0x24b433e80bd125e 0x2f3c10a88cf0336)) (q (w 0x35e31c80bf009a 0x65c12482bb0ac1 0x10dc27b83870e26 0x352c0b88913158a) (w 0x1e7c3e38a09145a 0x16fc4ad87e50fce 0x14d431c892f1172 0x4f405f8bcf0cfa)))))) (q (q (q (q (q (w 0x35c49581af009a 0x3e08f800e81af 0x27d43da8d670ca5 0x16c455885370f86) (w 0x228409e80bd125a 0x2f3c33e892f01ae 0x22e20b1c0bf009a 0x24bc0dec6790c76)) (q (w 0x228405f8bcf0cfa 0x1346e581cb81ae 0x72e02681ca850b 0x361c20f81dd0ed1) (w 0x8dc20481cb120a 0x194c3f387c7162e 0x16fc06b88a1050a 0x2fc5e7867d125e))) (q (q (w 0x72e026813d09ee 0x373449580591ae5 0xf6c20e83e311ea 0x175c58b81630f3e) (w 0x194c3f387c71562 0x19f449785bf050a 0x228405f804d179e 0x1c0c117405981ae)) (q (w 0x244c02c81ca82c7 0x19f451b892e80b3 0x1f9402680bf179e 0x6f46e5405980b2) (w 0x35c450892f00b2 0x2fc0268bcf0cfa 0x14f42ec8aec809b 0x16649f89431272)))) (q (q (q (w 0x19f405fc5730131 0x6f601a840e81af 0x15a41c6822307e9 0x72e01885fd0ad6) (w 0x1dba07dc0fb0031 0xbd40c242858096 0x4e0cd8012856b 0x6219ec1cf045d)) (q (w 0x1f8402740138026 0xf0c0ea83dc86d7 0x188444c41d5878e 0x4be218812e86ff) (w 0x29c4450819b1255 0x23d42218d9b0cf2 0x256c3f2879f0c0e 0x1344b943879172))) (q (q (w 0x6e414143d79226 0xc5c18a87811852 0x34240898167010e 0x110c09e8dcb0cee) (w 0x2f72141c2f71046 0x5c02783f985c6 0x244c02686430506 0x102631c88b90886)) (q (w 0x2f040dd85490191 0x208c18a82430522 0x233a064c6391172 0x1224064840f992e) (w 0x326062800d0812 0x13c1b882e30e4d 0x122421980e91d8e 0x24aa06bc67d01ae))))) (q (q (q (q (w 0x19f447a83d7017e 0x32406b80311b96 0x18e445c8387125e 0x4ac09e40bf8886) (w 0x4f2064c4430062 0x13a06bc4430cee 0x3406b80170686 0x2fc44389890192)) (q (w 0x208c22186391172 0x13c1fc88b8817f 0xc400b800d0c72 0xa0a064c443009a) (w 0x244c31c88b90256 0x4f42218643009a 0x19f404c40d78192 0x2fc2bf80d71266))) (q (q (w 0x2d419c827c8133 0x204410b8249050e 0x17ac3768713055e 0xc5c3f288cf0312) (w 0x16ec0b3804f0616 0x37f417b8d0914d2 0x4f4321804d1046 0x244c22180191b96)) (q (w 0x24ac29a81f50cbe 0x115c44340d78132 0x175c36a40e99226 0x1340fa80e901ae) (w 0x26422180191b96 0x24cc33e81bc8133 0x19f421940998132 0xda410689331142)))) (q (q (q (w 0x103c17b85351046 0x12140d5892b03ea 0x8ec24840d78afe 0xd6c0bb82db01d3) (w 0x1a9422881a71872 0x91c12487770e3a 0x29a466a87e50fd6 0x181c41182f7053e)) (q (w 0x26244438dcb03ea 0x6409e843101ae 0x110c2bf84850356 0x26631c80bf0132) (w 0x32206bc177034d 0x2fa064c0bf04b6 0x14dc0e1412b84b6 0x2fc46781cb125a))) (q (q (w 0x10c404c892f0b7e 0x110c0648dcb027a 0x18e4215837882cf 0x59e04c892f02ce) (w 0x1340b380650019 0x26449788230256 0x85a064c0c9027a 0xd5420384b501e2)) (q (w 0x1f0c3cf874304fa 0x91c124835b0f52 0x34e40e287e50fbe 0x208c026895b1bba) (w 0x26449785350b7e 0x378c2d3404d8862 0x1c7456788a1090e 0x13452688b90f3e))))))))) (q (q (q (q (q (q (q (q (w 0x16fc05f84431172 0x18e4026c099125e 0x3c609e84431b96 0x2c5c30a82350fb9) (w 0x1db420386e7083e 0x1e7c56287c70476 0xd8c126824f0052 0x37743f287e706b6)) (q (w 0xe6c41186531a72 0x24bc29a85bf017e 0x10c407888cf0132 0x64495813d1b96) (w 0x233a064c4430192 0x16fc45c804d03ee 0x2642c288a1125e 0x10c449585351b96))) (q (q (w 0x3242bc8019027a 0x13631c8443017e 0x100204cc375042d 0x3e205fc0bd15ae) (w 0x21fa035c06b0216 0x6fa064c8b1011a 0xeb443b40f19452 0x42e3018d1e81f3)) (q (w 0x4ae00f801b08a1 0x2c444680d7114d 0x29a43f2871d0246 0x133c01a800d12ae) (w 0x13431c8017027a 0x334a06bc25b0886 0x1902091c243062a 0x29a44fa81231bc6)))) (q (q (q (w 0x3406b825b12ae 0x4f42678493006a 0x110c0268639002e 0x1a0c6d2805281af) (w 0xb6c1ad80e882cf 0x69c70b84511872 0x4ac43d86ed011a 0x1ddc38e86a50246)) (q (w 0xbdc3f287eb13ea 0x6bc267843114d2 0x5f4303800d00a6 0x15fc328828f03ea) (w 0x1a0c01a81670926 0x4f406b80e9809a 0x144a06bc443002e 0x1a0c0928017006a))) (q (q (w 0x496249817d084e 0x227207cc0f90a49 0x3e453981a702ee 0xbdc3f287770e3a) (w 0x13d403240f994d2 0x19742d080be80cb 0xd400684f519b2 0x49400b813d099e)) (q (w 0x4ae221804d01ae 0x7d40c4c6791139 0x28dc3ef89cb0256 0x5c09e84cf0162) (w 0x13422180d7024a 0x6260c488b48257 0x168c16c8de50611 0xc2c2eb83c101da))))) (q (q (q (q (w 0x197405f84b3096a 0x1d0c0c484f519b2 0x10c451b87df1396 0x110c00b813d099e) (w 0x2fe0268035001a 0x2fc1f380f9117d 0x5c09e84cf0256 0x110c06b81250c72)) (q (w 0x115c44640f9809a 0x4ae48c88bf0162 0x8540cd80bd0089 0x378c74a40bd801a) (w 0x1f7c4e580bd00c6 0x3407c812b146e 0x18e400b813d099e 0x13401a80d7024a))) (q (q (w 0x1f8400640d78886 0x32ac40d40f9809e 0x9141a1829f003e 0x640318bbc824b) (w 0xb8c07c87f1017a 0xd406b800d009e 0x18e0fa8443009a 0x48c15b83890c81)) (q (w 0x27d40158a670ec6 0x3458787e50e3a 0xd424986391e2a 0x110c03180fb027a) (w 0x13c0fa8245009a 0x340fa87e101ae 0x13401a80d7009e 0x3ec074813c8057)))) (q (q (q (w 0x18e221804d0056 0x4f468481251105 0x14c18880630026 0xac0be81f505da) (w 0x3422180d7009e 0x6fa015c04d006a 0x6fc09e40638fca 0x3a60bb86ca81af)) (q (w 0x5dc07481a710fd 0x1e7c3bb871d06fe 0xdca06bc0d70fca 0x5c027871d0c96) (w 0x297a074c1f50886 0x3c2c2d682190ae6 0xd40068c611b1a 0x13c00c81f5009a))) (q (q (w 0x1f9207dc443002e 0x32a074c0fb01d2 0x9942e485c70a76 0x5dc60489a51032) (w 0x1ffc43f887709ca 0x1f943cf871d01d2 0x13c12282ed01f6 0x7d40158443002e)) (q (w 0x10c426780d68197 0x7d401580cb027a 0xcac12e80628197 0x10c42e485c7030a) (w 0x32c009813d099e 0x21c047801b0886 0xac064836103ea 0x222c0cd88888037)))))) (q (q (q (q (q (w 0x1f9405d85370a6a 0x2341b0801b1a6e 0x10c40fa802b0192 0x110c0658013027a) (w 0x139407884508037 0x133c21881f50056 0x110c0658013027a 0x6fc0fa40638036)) (q (w 0x21e2218013027a 0x1c74228854d034d 0x7d404387e50eee 0x4c09e84cf0862) (w 0x6c031858f0886 0x110c0658013027a 0x18e09184c08037 0x18c47c82d5118d))) (q (q (w 0x66c10a80dd017a 0x27d424b81f50056 0x1f7c4e587e50f3e 0x7ac05885bf1a6e) (w 0x110c009813d0036 0x21e0268035001a 0x2f441c4812311a1 0x16cc1b08d8704ba)) (q (w 0x34dc3f289f5010e 0x10c426782730b7e 0x7ac15b813d0162 0x110c01a800d0026) (w 0x6c24b81f50056 0x10ec09e4013809a 0x3400c85e10b66 0xac221804d006a)))) (q (q (q (w 0x6c058801303ea 0xe2405f8046810f 0x13401a800d055e 0x11e00d80b10026) (w 0x7d401a80bf01f1 0x6c0588013009a 0x23e3cf8062811b 0x133c3f289f502b6)) (q (w 0x89409e895b07ea 0x8a41938e43002e 0x7d401a800d045a 0x23402380b1092e) (w 0xac00d8013010e 0x23a05dc443009a 0x3ad411887e513ea 0x32047c5ff0432))) (q (q (w 0x2c424b81f500c6 0x8c404680470036 0x1e7c4fa802b0026 0x13401a86550fca) (w 0x18c6e0836a80c7 0x11c046808f0176 0x125c00980b1010e 0x3401581f50036)) (q (w 0x86205fc04d006a 0x23c05f85ad0b4a 0x2c424b8035001a 0x4c043808d008e) (w 0x1c4026802b0036 0x18a05fc1f50176 0x2a1477b8f150432 0x2fc11180130306))))) (q (q (q (q (w 0x133c52340c9810e 0x167409e804f03da 0x32412f80e71422 0x2fc0e98223044e) (w 0x7d401a84430176 0xac009803f092e 0x6c0468087008e 0xd341fa40bb809a)) (q (w 0x16fc047806314ae 0x157c15c816500e2 0x11c04680bb0c8e 0xd400680b1010e) (w 0x6c24b81f50056 0x13a023c013009a 0x39403f859d14de 0x874238851f0b5a))) (q (q (w 0x15ac14784590766 0x17e432884470572 0x125c0fa84430ae6 0x1a0c0158013007e) (w 0x18e026801b008e 0x10c40aa83d902b5 0x3464b8087899e 0xac00981f5006a)) (q (w 0x6409e804d0036 0x3b8a031c44300c6 0x2f1429880510252 0x162c3f2405181d6) (w 0x23610c84010462 0x20046eb8bb10b49 0x144c028814b0bea 0x21c1578651011a)))) (q (q (q (w 0x3400c813d099e 0x1a0c24b81f5006a 0x4c01f804700c6 0x110c026802b0036) (w 0x13c00b813c807f 0x1fc44fa82e31a6e 0x175c2f880450432 0xabc22181f5001a)) (q (w 0x125c01f85730ca2 0x18c00d80470d06 0x2e82022c04d006a 0xee402789a104f2) (w 0x1c74394830905ae 0x19542d587e5196e 0x88c1c98071069e 0x15a42d6818d0452))) (q (q (w 0xabc02281870ad6 0xfc2b98651051e 0x4c023868300c6 0xd40fa801b092e) (w 0x9ea009c02b009a 0x5d40e4401b80d2 0x4a015c11d09fe 0x122c0c240138c72)) (q (w 0x5e40b8823b0e1a 0x153c1668a8f06ae 0x2b3c29a87eb0d4a 0x1c7470b829f0f3e) (w 0xd4201fc2f70fca 0xab446483650246 0xfc47784930ca2 0x1a0c0f585811102))))))) (q (q (q (q (q (q (w 0x9cc56781b71136 0x4c4838019102e 0x1e7c4fa8035001a 0x240201fc7e50e52) (w 0x29a2022c4811ac6 0x114006403f807e 0x48c4644045806a 0x124c0be83e502ce)) (q (w 0x11e3418035001a 0xa440f583bb0c3d 0xd9458883cf062a 0x4c40b88c9172a) (w 0x1fac35287e50e52 0x13601a800d14d2 0xa7457588190761 0x134005889b0b52))) (q (q (w 0x1a0c02388ef008a 0x30cc01f85ad036e 0x1e7c3c189cb039e 0x29a43f287df13ea) (w 0x240c17b881704ae 0x3400989070032 0x30cc0ee403f806a 0xb346cb4045839e)) (q (w 0x1b2402287f30e3a 0x3d2447781b5030a 0x226c2d48053053a 0x241c17b881704ae) (w 0xfc26984d5001a 0xd40db80191206 0x57c0cb40478026 0xe141c086231572)))) (q (q (q (w 0x24041a880d107ee 0x2c249848111de 0x14d401a800d04da 0x7ac44081af0d06) (w 0xc54250899e8017 0x220400588c906d2 0x6dc29a804703d6 0x6448182f7102e)) (q (w 0xd40068013120e 0xc54081400b807e 0x51418b87408033 0x11e31b800a807f) (w 0x4c026c6371209 0x27d43a28d5880a3 0x1d0c0d1826680a7 0x91c124871d1796))) (q (q (w 0x18dc00988c880c7 0x1c60cb8a2480d3 0xd6c2a580290f95 0x2363868238810f) (w 0x8ba047c96f0331 0x77410540b18626 0x2fe2e3818a8177 0xb7a059c0b30675)) (q (w 0x189a007c07d001e 0x338a064c6250a3a 0x4f449340cb8432 0x376087826081af) (w 0x6a072c3250a21 0x171c0c2401b80da 0xf1c1e183dc81d3 0x3c6006894681d7))))) (q (q (q (q (w 0x18e44598215008d 0x3ee619833c81f3 0x40e00980f91209 0x2412092c0351209) (w 0x4a60fa8013008e 0x10a42d682630431 0x4c44d829d05ee 0x40c00985a903ea)) (q (w 0x40e31b81290c72 0x4a61118e090b55 0x2e00586391165 0x14400986370ab2) (w 0x15a4094856a8257 0x17c4341857307c2 0x4a41be890a8253 0x226c00b812b120e))) (q (q (w 0x4a602880130c6e 0x4ae24b82ff1201 0x18dc005819b0251 0x4aa005c0510026) (w 0x3418a80130902 0xa640914051806a 0x2d52091c10300d2 0x86417b812301a2)) (q (w 0x35c02886391166 0x2c4848817002e 0x40c034800d062a 0x18dc0098125120a) (w 0x5e0b181d88017 0x91414e85a90375 0x205c44d86391166 0x3400986370622)))) (q (q (q (w 0x146005804f006a 0x2f9c1d080c714ed 0x7ac0348db11102 0x4c31b881701f2) (w 0x82439e872700a2 0x2c0278035001a 0x2f9c06383a081a3 0x85403440f9853e)) (q (w 0xc4414f833101f2 0x82439e872705ce 0x2c0278035001a 0x1a407780bc81f3) (w 0x3e44408497042a 0x8243f880d11216 0x13c01a800d008e 0x4c31b88170016))) (q (q (w 0x4c02681f500a2 0x14d465c8a3c8017 0x4e01880d6801b 0x42a01ac00917b9) (w 0x92c65740479546 0x13e0058930809b 0x1e2028c5f714f1 0x1efa034c1e9063e)) (q (w 0x1b74027407983a2 0x2c710893e817b 0x3be0058f2e81a3 0x34b470a8227001d) (w 0x117207cc3210062 0xe543c584eb0752 0xc44ff847d0a12 0x11741a980ee8207)))))) (q (q (q (q (q (w 0x40c1b385170a36 0xb0c31e80111e72 0xb7c134811f057a 0x8ac1118d1b05ae) (w 0xc407c809f012e 0x2c1908287051a 0x441908e988023 0x25e10c8bee8023)) (q (w 0x346c07c80bd0a4d 0x44190800f044e 0x49a04fc00b0062 0x15f40b240d581aa) (w 0xb84161836f00b2 0x2f467c83f3057a 0x35422e8d9503a6 0xd9c28d85170446))) (q (q (w 0x3c1138d1b013e 0x3e401880110642 0x3ba05ec00b0c7a 0x2f405a834b18a6) (w 0x18f406a845d06a6 0x146c28b822303ca 0x89c68d809f06ce 0xc40088321001e)) (q (w 0xfca05ac00b01f2 0x27c05a82a704d2 0xc400782231b2a 0x36f2007c0110642) (w 0x37a448640118d02 0x27e005891b11fa 0x37c48d8d05111d 0x246a05ac00b0a6a)))) (q (q (q (w 0x235a05ec00b086e 0x2d600580bd016a 0x1de005807711ad 0x1d1c13840b5816a) (w 0x23f421b83810a6a 0xc406b80df1236 0x2f600588d70016 0x206206ac00b11ad)) (q (w 0x3e6380823b1746 0x6140a481f10659 0xb2407980f90dc2 0x1e6c39a8a8f058e) (w 0x65405780ad0e7a 0x1343a387cb0e26 0x10dc17385350b86 0x37c48d88fd11d6))) (q (q (w 0x31405e80d51066 0x2c01880d7016a 0x329a026c68f0b22 0x2d62c18039092a) (w 0x4343938597111e 0x23ac21b85350e8e 0x109c46b80df1236 0x35c2ac8323009a)) (q (w 0x1a0434780110062 0x46005830b0be6 0x11840a7834f07e9 0x24e40188229044a) (w 0x4600580110be6 0x17cc00886810ce5 0xc629c832e8023 0x4600580111261))))) (q (q (q (q (w 0x4da026cc8d0ad1 0x4e470140bd8016 0x1622079c4b3096e 0x2c49c40f98016) (w 0x42e005888e8207 0x126a086c00b1219 0x2c48d411f8016 0x49600588fc8247)) (q (w 0x250a093c00b0c79 0x2c49f41298016 0x4de00588328257 0x1a1209ec00b1151) (w 0x2c6d0414f8016 0x56e0058e5482ab 0x3b020afc00b1d61 0x2c74741638016))) (q (q (w 0x59e0058e7482cb 0x2a020bec00b1819 0x2c0b641838016 0x276005809c82db) (w 0x159206dc00b01b5 0x2c60b41878016 0x36600580d88313 0x37a020c00b0081)) (q (w 0x2c02c40df8016 0x63600583f080b3 0x30ea0ccc00b1cd9 0xaac144400b8016) (w 0x2cf20cdc1a10172 0x35a0d1c2a9043e 0x130c06b41a78992 0x68e01c81a28357)))) (q (q (q (w 0x9205cc0b913dd 0xaac05c41b78bf2 0x7600e839e8173 0xb4a00fc01f074d) (w 0x1a8c05241bd854e 0x45608a83b4814b 0x33a030c3eb00c1 0xa7c1d740cf886a)) (q (w 0x50627b8140837f 0xd62001c4cf0005 0x10c430d41c393aa 0x2a600280a8838b) (w 0x35a0e5c31507d9 0xf4c06b41cf87a2 0x7ae26e80d683cb 0x35a0f6c4df01ad))) (q (q (w 0x141406b41f189c2 0x3fe07f80d683eb 0x35a0fbc4bf01ad 0x3adc06b40fd81fa) (w 0x82e26280d68413 0x50206bc4c701ad 0x18cc0794141828a 0x8360f581aa81e7)) (q (w 0x15840cb80010371 0x52c0f8852a8003 0x65e12285188297 0x6e606a82970279) (w 0x8562188cb9161d 0x14e267843100a5 0x87629e85e71389 0x4a210fc5090441)))))))) (q (q (q (q (q (q (w 0x88636180110b7e 0x88e1c1835b0745 0x58c14e80250279 0x6646b2402584ea) (w 0x3b52112c27501aa 0x6941168a591c86 0x8ae71e89d90aee 0x6aa118c2f50cc9)) (q (w 0x3c06a42358782 0x82a123c24303f2 0x7c402b424b81da 0x17e462941ed83da) (w 0x976104820a84b7 0x6aa12fc3830475 0x7b40d54261839e 0x82a026c04d105a))) (q (q (w 0x612133c05701fe 0x4dc0ee8041010a 0x178c56e86fc810b 0x2b402041dd8836) (w 0x116423840ad815e 0x7fc00e4037806e 0x2be2a785570a76 0x1c4a0ffc24b1675)) (q (w 0xfa407b84af0566 0x168a125c139045e 0x2054104426983ca 0x1432138c0ff04d2) (w 0x19a41654273899e 0x4ac092810d013a 0x7542cd42798432 0x164410c81370b32)))) (q (q (q (w 0x2c57e810283ab 0x6746958d8084f7 0x5c4ce419d82fe 0x68e15581a28507) (w 0x4f2138c5f504e1 0x3d44de428794ba 0x91417580dc81eb 0x352c09f828281bb)) (q (w 0xa0e5548c7f0bb6 0x38f203cc0790bd9 0x8b416f428d80b6 0x11cc0618f09044e) (w 0x11fc324857d0abe 0x68c09e40c3871e 0xa7c0b1829d0216 0x14ec29c80ac82c7))) (q (q (w 0x37c06a87131bb6 0x69410741a38e52 0xe3c629420f8afa 0x7d423842278bfe) (w 0xa460fa846e845b 0xa5e27c840d0965 0xa74085819b0279 0xc7c70c42a9853e)) (q (w 0xabe0fa862a855b 0x200a15bcf130415 0x9f419784d104de 0x199213ec35b003e) (w 0x1ac40142b982ce 0x10c43ba8745089a 0x5e41798ad080d7 0xace159854e857b))))) (q (q (q (q (w 0xb2610b896f0d3d 0xb36086809d0d0d 0x31e2169c4d9003d 0x79412e42d583ea) (w 0x2964104425d8356 0x4dc0b381c085af 0x14aa0e0c0d501e2 0x7d423f8427056e)) (q (w 0x3fc4008270856f 0xbf40bc842881ff 0xa8626b82a084e3 0x1ddc2aa82d30899) (w 0xa7c08542d38f3e 0x91e122824685b7 0x2c2216fcc3d0aa9 0xb8e11782d1142a))) (q (q (w 0xbae17e817912c1 0x1f2a179c13105c5 0x273a17bc189048e 0x1e217ec5f10aea) (w 0x10dc32e8a070cd6 0x16aa17fc77f1396 0x8fc064430983ca 0x8fe64685708193)) (q (w 0x6946ca82ab07e5 0x7d42c681aa865b 0x1a62fa80688663 0xc861908e730a85) (w 0x3c9205fc5c9017d 0x2d2c56687f102ba 0x17602e8b4a82bb 0x23219cc1390965)))) (q (q (q (w 0x4c41db817702f2 0x199c68386650376 0x24188873d0fe2 0x11dc116408d848a) (w 0x195436880e8867b 0x8e4683873d13ea 0x10f4172823b0e1e 0x5e453e80a3067a)) (q (w 0x6ec0ca806f0e52 0x641d081cb03fa 0x3540b381c10486 0x35a2037c0f1026e) (w 0xa4431581ab056e 0x3a623b81eb03ea 0x3440b883c5002d 0x9c4214803f132e))) (q (q (w 0x1a410c812b0016 0x3a408182ad0216 0x4dc303808d03f2 0x16b425d8218802f) (w 0x1bc00b813d1aaa 0x2340fc804f024e 0x9d407881650c0e 0x33200bc103026e)) (q (w 0x1fc402e403f81fe 0xa644cb80d102e2 0x2c07782710852 0x49c22182190256) (w 0x40c0b28275026e 0x1f9403187de80bb 0x172031c65715d6 0x181c04681f900d2)))))) (q (q (q (q (w 0x1be09b827502ca 0x8ba066c5ad1c61 0x32641248093037e 0x2b1438986a5156e) (w 0x1b1c3f987f70e3a 0x135405f819101f6 0x35547a485c700c6 0x10dc037813d02ee)) (q (w 0x49c221803f09ea 0x48c081853503f2 0x181c046805d002e 0x3c409b827502ca) (w 0x2b1464c839c807f 0x72c0fe84390e52 0xfc06a81670486 0x40c29a80170246))) (q (q (w 0x5e0788275026e 0x17c4670403f836e 0x4f46aa85ad0432 0x181c04681f9007e) (w 0x4dc13a80f102ca 0x41400c403f802e 0xcfc201405d826e 0x8640c4854f06d2)) (q (w 0x15dc0b8801b00ba 0x4f40dd879f0e52 0x90c00c83a103fa 0xfc06a81670382) (w 0x9d409b80170ab2 0x31fc0ed401781e2 0x349a00cc3110c9e 0x34c092403f8556)))) (q (q (w 0x385c14582b306ae 0x1e7c09b803f0216 0x19e409e87e50e3a 0x7e43dc82830256) (w 0x1f1c17987030032 0x272c3f586a50fce 0x10a40b8895b0fbe 0x4a42df827102ca)) (w 0x1984ea 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,59485042142223985770703438355024248855),(1,856754247476720975063967506451),(3,1842008533760098308),(4,27984879669),(5,128658296529007),(6,508963388245106738),(7,140203437547703),(8,17114734827),(9,2089050),(10,873797844385079445),(11,139654151438392),(12,8855477587511901937720),(13,11437260579666835709971),(14,22971509232241996432949276),(15,3136257265096450080786),(16,3113005),(17,2804202359321729925138),(18,1085498367583617081),(19,831994842449396930543895257113),(20,1787965339641208836),(21,172881388900824173294280542275708876193796),(22,1148544913673740489),(23,132506722295991),(24,245139633645072363017155600388),(26,69825297080373),(27,72846340961485183218540697),(29,11275534473),(30,13423018121),(32,351317057100562450),(33,186922681647181),(34,1752110270291697755),(35,140203236450487),(37,1842014031989407748),(38,4827795387613782636471170652242010),(39,224),(40,1153061708514517175),(41,15385656543384005468245),(42,208912377225276),(43,13691617436),(44,1080992568864899114),(45,8671010163818579353783),(47,114860128128852471673610306),(48,1769974582175424581),(50,4685981951513737207812),(51,13020446739),(52,1085496715363410089),(53,1032527225502692247679283970078),(56,886396200846194710691126198302),(58,990910679572062229),(59,12215058489),(60,4132570630350539702302),(61,1085495069048881318),(62,103366643867818),(65,9445746397715736690721),(66,193141618154300933540032004117),(67,1022658461473636684649176801284),(71,13135405898152121008167),(72,10182836931263069331474),(74,9408852905719825391799),(75,208922914586804),(76,8539137107193483349982728750874628),(77,8301940156211544694937),(78,14228717637),(79,7896161336627102015580),(80,208914793275469),(82,3210084785882562502679),(84,108210888596563415215185955),(86,3210084785883971862551),(87,881445951772531728233001189404),(88,215509514051639),(89,7748766872050261677673334553886750),(90,596756620472179851531178549401),(91,574469165407708167345565540503),(92,1040449723704877209),(93,114852122210399283195396100),(94,1035930181091786834),(95,216061349953540),(96,1071984270165729319),(97,8523409190180961607849),(100,72846562344937564032196777),(101,25503285307),(102,8892389116997744795757),(103,26297272829386277838282760),(104,128650242916394),(105,129208120058025),(106,1490998),(107,120959836307546),(108,9371981919625543401554),(109,837768493985628180),(110,11363460092572981272605),(111,12483739699),(112,572007186294284347),(113,1148536114761769113),(114,1148536114761867417),(117,264946674236677399775751061508),(120,2080894),(121,856739739850376759401481920540),(122,1414180314733256735),(124,131957033582760),(125,1765621069173809243),(126,873787398689087578),(127,1085496715363180634),(128,8191322751510791807128),(129,1884262),(132,96716943540501998670667800),(133,1245208),(134,1736788),(136,72846562349441711066136742),(137,1878051078097010692),(138,70125999509340898132000936),(139,210563725221973),(140,130869614444426742494085140),(141,508960640070230084),(142,59378191794212),(143,977398781112287384),(145,1753174),(146,1638472),(147,1736884),(148,1966192),(149,1917034),(150,130857723322531),(151,62128514572361),(152,14094753694017871347743),(153,10330604554030355259400),(155,5),(157,9445746394416664543327),(158,1376296),(160,15975290243231277899801),(164,1297054836638056472),(165,68010268680583497376800858),(166,1715930288813129778),(167,17249059056),(168,1414162722144469018),(170,100616521957416),(173,1711499815501119668),(174,49516318981387233615791066179722231852),(175,17047617766),(177,127007082356789),(178,1474621),(179,17047142463),(180,1058448727910678691),(182,13422469189),(185,1071983718397567145),(189,10773132750418941878306),(190,1896133097444515890),(193,1396242340536344617),(194,1747438439814627332),(195,139650459877468),(196,1917027),(197,1769956437951479812),(198,1860088912900014162),(199,1148550411634155559),(200,1783467236833591300),(203,29621708116834920140546068),(204,12215287865),(205,118209782292633),(206,6789226077374068842632),(209,1042401734844089119538898649144),(211,122059347935322),(212,1657439569421631529),(213,122060556288090),(216,1823999633479925764),(217,970644126849359521332597170201),(218,1805985234970443780),(219,132506654793897),(220,12215189561),(222,72846082571938719637774489),(225,118790096345335697382801426),(226,3357690258171736825864),(228,2878034373261639516164),(230,26911293470),(231,129206375243866),(232,27448164382),(234,7342504655672929123519164234039314),(238,4685981960859585994825),(239,140203504943287),(240,1657386792662163501),(242,129206240960602),(245,123709890928730),(246,123709890592858),(248,123709890469978),(250,123710025162842),(251,121509659238490),(252,1523770),(253,465523227511552004791115300514372415275012),(255,777493448171346823622775234615),(256,59152633699042693170467129635004186628),(257,132506655056073),(258,1914088669464338473),(259,11476992165),(260,873801142919979098),(261,122060555894874),(262,1013431976244887642),(263,1040442027190706345),(264,3615953696699328118806),(265,72846340749793457857699976),(266,441402796966117426),(267,26575749150),(268,1917037),(269,38387453542908282603651134),(270,1612347497383583817),(271,1148544913673740475),(272,140203236188269),(273,3800452668132514504771),(274,1387208752868327444),(275,1058472920455127223),(277,8892371093251708854441),(278,1013428677843796058),(279,26307313694),(280,14353287334229856206878),(281,1441185969377484841),(282,122060555370571),(285,1751936541212688388),(286,572019282264277054),(287,8781690628261038063782),(291,140203436449843),(293,573098979107760356471263454841399593361412),(298,414379000178704443),(300,414365254336880665),(301,132506654916791),(302,8670969634719595249754),(303,117571836378654073933676548),(304,1058467972988379226),(305,129758144553147),(307,8191345272807799226458),(308,1071986469458436186),(309,8855509141298811044037),(311,217709678387287),(312,59377386430509),(313,486442641933377586),(314,1474612),(316,1053958874459766871),(317,13208922725541204385865),(318,470965917551810995147875068117717396635652),(320,27506124907062258319974404),(322,1517754858818732036),(323,756664117603295285),(325,1769950939722170372),(326,71032915262001801529303209),(328,1013428677844189274),(329,1823994135250616324),(330,314460346836157933512206548996),(331,104576769284041344838918215),(332,1878059874123161604),(336,6577365069),(340,118209781375029),(343,1013428125940523098),(345,14500744182781242916868),(346,314470321617926425320769159172),(347,72846082657524706085896282),(348,1720514707847110766),(349,31133049908319793965056004),(350,169328482099245),(352,115758816687716191296962619),(353,13758865588),(354,1896066026765459524),(356,107598382901831963441946654),(357,1603340848153141321),(358,7822320266558529265714),(360,1765480880501809182),(361,69952814021080332591034183866044809234),(362,1040455223410761818),(363,72846340961469788109103194),(365,10201014325),(367,486442640389668900),(369,14463967931164607258654),(372,1896063277382287382),(373,1896074820509409325),(377,970660456793756192564658536504),(378,1751970081485447198),(379,1860126849540702261),(382,1085497268340842697),(383,124826276852666623742140503),(385,112162736873626),(386,227054654545955),(387,14228742341),(388,1071985917018062938),(397,1860040527677186101),(400,9408897941164598419625),(404,572017632996999260),(405,213861655527428),(406,77077544360068350601519273),(407,225328059175747842285173432324),(408,69521536653585026551185498),(411,940872816387959588486860079108),(412,104575478007447637203345435),(413,427891448395448350),(419,1085496718316200105),(420,128451984265228652957433923),(430,1531270608053706825),(431,572019282264178729),(438,53170702047531346281834648604441255940),(442,1042465502581863159758189944836),(445,12617998490),(450,572013783364026447),(452,118209849516185),(459,20871741499),(460,1878059873988960291),(466,101561870416186148748034056),(469,4649079464414407147550),(478,8892344063958369771673),(490,32342123319906908883877892),(500,14093884478950568607774),(503,508940846780317737),(507,572004986935042073),(509,131957099847791),(510,1148544910854889641),(512,25503285340),(515,13578415989046484197455),(521,1603468390025502793),(530,414365254605537312),(553,1531274456545697812),(554,130857723322541),(556,72846340961481333786484887),(560,1148547113099509926),(591,208914390622285),(627,123709890928812),(645,572007186294095894),(647,69826371223611),(648,968378385771700377),(657,77380661380308927698772137),(674,38387379683865596896174135),(713,93696436884974090198638617),(719,8744815148463740526755),(731,195720251088973),(743,3984920108869878431818),(744,210015244443679),(794,237501088940082),(828,7583735849),(850,3547457),(851,572016532612939831),(859,119988027662287466500734994),(863,117570176023058208151322642),(864,129660910084843282132140099),(867,3252501),(873,3514649),(875,3186971),(878,140203907621051),(884,3219749),(885,3252517),(886,231452701007907),(897,3219755),(901,233103042428978),(905,231453774987314),(910,3449141),(916,3449143),(920,3383611),(921,3416379),(923,3547451),(929,3383643),(930,3416411),(932,3219787),(934,1657386792662163497),(935,486442641329258546),(936,3252551),(940,3449161),(941,3481929),(942,3514697),(944,3187019),(954,3416405),(955,3449173),(961,3449175),(974,3416421),(975,3449189),(981,572017632728244265),(986,3416427),(988,3481963),(995,3481969),(1004,572019282264440880),(1009,195719982325801),(1024,132507057873052),(1025,12765570287955625025562),(1028,1085498367852232860),(1038,1720444883825385534),(1045,1486237360290619461),(1046,130857655943341),(1196,25502253109),(1197,25502294069),(1198,1720444884026351671),(1200,15532644931812305838116),(1209,3800452668132514504777),(1212,1486240109874995269),(1214,3481957),(1218,3481959),(1228,968380583385440407),(1230,1630365194897940522),(1233,195720318345252),(1234,1603335349118509092),(1237,1612347497383649359),(1253,3383679),(1260,1040432131384615062),(1264,1148541614467752086),(1266,1030031402612367521627907743794),(1270,572017633064091710),(1272,11437553315291882373142),(1274,3416445),(1277,25502122043),(1281,132506990764195),(1283,1860056470931521615),(1285,210015244378174),(1310,25502294075),(1313,2941285),(1316,210015244501047),(1317,1724938037488025636),(1320,121510263562434),(1339,1441184320042999840),(1342,1396149973036736534),(1346,127006143709347),(1356,486442641329111076),(1357,210563725279268),(1358,3984938119419493163028),(1362,38387010726462824154325017),(1366,1531274456680013892),(1367,8892393620597372223599),(1375,1612349146650828835),(1378,3449191),(1380,14130485214428430385174),(1381,1558295504554115098),(1389,62129789435952),(1407,210015244632123),(1415,208913316880444),(1418,508957341132669001),(1419,1657386792527724585),(1424,32644797429120939409686569),(1425,15705358435),(1429,140754603065531),(1430,140754603090107),(1431,1396148323836420134),(1434,38387564232380472663433271),(1436,1720444882482815007),(1437,11585127268431583174682),(1438,1040435979876753577),(1445,1720444883825385566),(1450,572016532612694076),(1472,572019282264227881),(1476,1441214007125401641),(1477,1342104578082299938),(1481,1080994768224878794),(1483,3984766966688788135956),(1492,1720444882952609847),(1493,16108044397),(1494,195720318378052),(1495,1720477324451766366),(1502,210015244501051),(1503,16175128745),(1506,72846377827951733141864608),(1529,14130669882906021371977),(1531,999917329071923353),(1538,14093884491596361588791),(1545,1603340846676647972),(1546,1531274456545771587),(1551,1085498367583903945),(1553,10330559518033947336712),(1561,1720444883556851791),(1571,25501851693),(1583,1540282755446382662),(1589,17114685627),(1590,1531274456948449348),(1592,13624737989),(1594,208912914014237),(1597,127006345199799),(1601,1603343596932210761),(1605,1062978718233223331),(1606,117661368910023),(1612,13208440770560141221967),(1615,1896069325300359218),(1617,209464213651524),(1628,209463542431794),(1634,1720444882751512631),(1637,1630365194897940554),(1644,1720444882751512638),(1646,1085496718316462281),(1649,25502253115),(1651,102770500975310554949681181),(1657,8892402629997261095081),(1664,4685914397519326462002),(1666,242662544862056434120058617881),(1671,1878054926387961875),(1681,13355938164705535516714),(1683,102816686727337),(1690,59377587773466),(1691,208914457780309),(1692,62128984391748),(1693,23891632164),(1695,11806195463340117188633),(1709,8892375579808905896072),(1711,25502064669),(1716,126457461932231),(1731,508957341266911305),(1737,968374537346662553),(1745,117658147291287),(1754,140754602959063),(1760,130857655845051),(1782,4058770141606545367113),(1790,69825297350715),(1791,69826236891195),(1817,140203236196535),(1819,104465887043753),(1821,508967238280634409),(1825,1071983719337189542),(1826,1441185969377550368),(1851,508960639465988146),(1882,208923317321788),(1898,968380584794800279),(1926,1657386792662163504),(1929,10805797016),(1941,589330793994136373050939465879),(1950,66498890031618932925022361),(1956,6912581673)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2475784 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x6c722810f0385 0x6406a8167044a 0x1f1c4e586a505e6 0x1fac3cf871d0e52) (w 0x9c43f287e70fbe 0x4a40af85bf12b6 0x3c413a8165002e 0xbb459681f8802f)) (q (w 0x6600882471642 0x6e34085830a45 0x21201fc6811b69 0x1cdc0bc817101ea) (w 0x2a643ef805506ae 0xbdc3a781970c6a 0x87401f8123086e 0x91c009801b024a))) (q (q (w 0x6409e81650256 0x440c482190206 0x1ea400b804f0d02 0x7e200cc2750012) (w 0x5c02780190dba 0x3540c78b2e8033 0x1b740fc868100a2 0x7e40048727050e)) (q (w 0x62410c80190dba 0x9d402780170022 0x11d45018ed48033 0x7d40d58d6903ca) (w 0x15621380b480a3 0x194c2cc84cb0469 0x198a02ec9f50f6a 0xaa413a4063822e)))) (q (q (q (w 0x3cf2037c0190332 0x1c463881e502a6 0x13fc27e81eb041a 0xd468087a909e2) (w 0x123c18882450012 0x1a40fc40858a6a 0xe04078826d010a 0x4f40938055024a)) (q (w 0x6640278275053a 0x40c03781230032 0x9ec14c87a880d3 0x15409280690256) (w 0x4dc02781270886 0x4f4037812301e2 0xb6c13a8019053a 0x48a034c2750032))) (q (q (w 0x1f9408580e3193e 0x25c123813d053e 0x640cc8b23053a 0x1a413a80110026) (w 0xc6c3ef895880df 0x14f46da8123086e 0x40c095821903f2 0x9d4007806f0d02)) (q (w 0x66403480130022 0x17e401240698032 0x7b200cc01900d2 0x62c168402583c6) (w 0x99403a855680d3 0x1be0f7817909ce 0x7d40f6826104cd 0x21600c815e80eb))))) (q (q (q (q (w 0x752046c50903bd 0x1f9c04080890f72 0x36c29e85d903ae 0x2eac095805902b6) (w 0x7e45fb810b011a 0x4c02780950a12 0x4a40b2808504ea 0x42a02cc1030032)) (q (w 0xa7414f813d01c6 0x49c042827500b2 0x9d4122800c80b3 0x4c091843703f2) (w 0x4a40818059010a 0xc8409e40818032 0x4a413a80810cf2 0x20604280590032))) (q (q (w 0x91c007814d02b5 0x40c13a80190256 0x4c02c8123086e 0x76202cc081010a) (w 0x17642d88d23157e 0x101c14580b08103 0x29f40b8843f087a 0x2b144b087130f8e)) (q (w 0x28c3f287e70e52 0x278429a85bf12b6 0x4dc0cc8013009e 0x40c00c812902ca) (w 0x9d402c80d50486 0x14d473b4089810a 0x4c0448123086e 0x90c08180190252)))) (q (q (q (w 0x21413a805901aa 0x197c00b4059824e 0x3c40238058802f 0xc43894047802e) (w 0xcb40fc824502a2 0x16ac1ed82c303a6 0x5cc64682eb1726 0xbdc37685fd08c2)) (q (w 0x4dc0238123086e 0x16fc00b80f10026 0x156433c8155027a 0x1f7c39887e500b2) (w 0x64094827512b6 0x146c28b845c8063 0x23c0638276808f 0x70c37186f10292))) (q (q (w 0x2e5c33c80590ab2 0xaf4394879f0486 0x1f7c39880f5061a 0x1a9453b80dd02ca) (w 0x256c3f2871d0fd6 0x35469a80f704ea 0x6409485bf0062 0x21600b80f10026)) (q (w 0x5c078821f00b1 0x22604281f9009e 0x2cac02383230cf5 0xbdc2fe80d304d6) (w 0x7e40448123086e 0x4f43ef807f010a 0x16fc33c895b172e 0x4a40b28127009e)))))) (q (q (q (q (q (w 0x5c07880130032 0xc406a824300b2 0x8fc106401784ea 0x3364278804f0bae) (w 0xc4401a8aff024e 0x15640aa816301e2 0xa7c08580b90246 0xa7409e819900b2)) (q (w 0x9d400487f1002e 0x74c19781508013 0x32345c985ab07b6 0xbdc29c85fd08c2) (w 0x55409b87130dda 0x1cc409184370ab2 0x594247806f0fbe 0x256c3f2871d0f3e))) (q (q (w 0x16fc0278127048a 0xa7c08580b90252 0x4c14e813d0332 0x9d400b81630012) (w 0x260fc801900b2 0x4f4004831f1679 0x5c1478199053a 0x95c004c05904ea)) (q (w 0x6631d8008802f 0xdb2018c4170675 0x17d479540358262 0x11e23f8291045a) (w 0x11c15b81f11001 0xc3c69f4047855e 0x1be072800880b3 0x33ca017c575005d)))) (q (q (q (w 0x1fe21385750bf2 0x84c1df83ff0ba5 0x109c24a82b10072 0xa9410740858012) (w 0x15dc02640898012 0x8a46c9404d8be2 0x3f2046c0090a22 0x15a047c269025a)) (q (w 0x2202bc08f08aa 0x27d463a408f851a 0x61414a82308127 0xcc09983e8812b) (w 0xf40ce8ed4812f 0x6944ec80b91c86 0x2022051c009054a 0x2c60d381ab0242))) (q (q (w 0x52a000c9850001 0x8ac00440b589e2 0x1fc40080848173 0x1fe00485770136) (w 0xc0a042c1f50355 0xda063c0d7039e 0xde2bb81f50906 0x31a012c02505b9)) (q (w 0xbf410c40c781fe 0x31c00440d78b5a 0x9607f8025018f 0x22063c1ed018d) (w 0xa9c00440db8562 0x38e152800881bb 0x22072c17f0011 0xc0400440e98302))))) (q (q (q (q (w 0x24600b809081df 0x1afa07ac01702f5 0x5c35b40f7802e 0x41671b800881ff) (w 0x7204dc09b0011 0x2dc004401d802e 0x5600a8008816f 0x22087c1bd0011)) (q (w 0x5c100411787fa 0x260ce80088243 0x5200bc017015d 0x31ac00740159916) (w 0x13ec18e8666815f 0x2a141c68208824f 0x166203dc57500f6 0x67c0b441319056))) (q (q (w 0x3bc01240e581ca 0x7dc16e4025818e 0x31e07781e3105a 0x302077c5d105e9) (w 0x2c19440c18bae 0x143a099c0f10256 0x52607882190016 0xd2c1838a510355)) (q (w 0x160c1de8039077e 0x1ccc0ff414b884e 0x2ebc6fe87f10996 0x53606a81f905ce) (w 0x2cea0a8c4830661 0x1f7c19d87310272 0x132c0c389fb0bd6 0x7d40a5814d02a2)))) (q (q (q (w 0x120c06a80df042a 0x14d4078845f0336 0x13c0fc82e70206 0x2ef20a5c019021a) (w 0x290c038415197e6 0x48609b85350242 0x14d438580010421 0x48404987a88003)) (q (w 0x13fc000825100e2 0xe04150838502a2 0x14d4136810f024a 0x621780c5035e) (w 0x338c6af80bf045d 0x3643ef84ff09fa 0x48c2178001031a 0x7e408185350296))) (q (q (w 0x64086804f01e2 0x30540204001826e 0x1f942f584fb0eee 0x94c12881871bfa) (w 0x8542678431161e 0x3c40fc82e70a6a 0x3f44004071821a 0x214028820b03ca)) (q (w 0x71a049c04703ea 0x7b407482410342 0x11c01e80090126 0x1c402781f90292) (w 0x38c00080190206 0x94c128825e8013 0x1e0c0be818518be 0x1fcc2e485c709b2))))))) (q (q (q (q (q (q (w 0x3c45de8dff1bfa 0x4dc09181030a6a 0x368c0d082888127 0x2aba06cc0e30416) (w 0x7b40c385cd0482 0x160c06c80e98996 0x2f146ad40d9884e 0x3f6071820b1e26)) (q (w 0x47c07e84cb04a9 0x13c406c809d007a 0x52400481230126 0x1c4086804f03f2) (w 0x2608180190002 0x109c15b858301d1 0x82c6b48100807b 0xcea06cc1f5010a))) (q (q (w 0x3a621285eb028a 0xf406c84cb030e 0xb9c22f81f5029a 0x1c402780f10622) (w 0x52408180190216 0x4004807703f2 0xf45528122807b 0x4085800901aa)) (q (w 0x14d40788019021a 0x2cea000c1f90206 0x17ac399873f0212 0x60c3d587270e52) (w 0xc4417380d50372 0x8ba004c103027a 0x24c01ec4ff09fa 0x48c7a484d90316)))) (q (q (q (w 0x40c29a80f10542 0xd6c1a44071826e 0x94c15d8041079a 0x7440be83050ece) (w 0x13fc3f287e70fbe 0x61c6fe89fb0bd6 0x7e40a4859100e2 0x40c29a80f10542)) (q (w 0x1c609b8123085e 0x48c00c810d01c2 0x3c40628009011a 0x26000813d03f2) (w 0x37f2049cca319c5 0x144265818701d2 0x11c04e80930b5a 0x3c418882e70a6a))) (q (q (w 0x6422f810b0546 0x13c000813d0012 0x11e08181f90292 0x17ac27d86a506d9) (w 0x2c3c0c38dfd0fd6 0x4341508047099e 0xc4417385350032 0x409e8f4903f2)) (q (w 0x2408580f10206 0x12a41f44047826e 0x1fcc4fd8b3b00b2 0x1ca44fa87330e7e) (w 0x3540c180bd0e4e 0xc44173845f008e 0x42c15180f103f2 0x11e000813d0012))))) (q (q (q (q (w 0x4f403880190219 0x8ba028c0470002 0x2b140a0818b1932 0x1fcc3fb85c709aa) (w 0x13d466c8dff1bfa 0x42c023812300a2 0x409e8f490012 0x14d407881f90622)) (q (w 0x1fc2000c1370206 0x864005881d00ba 0x40c0fa80250256 0x7400f85528013) (w 0x27d4687824d1abe 0x17242e3879f0e26 0x292435387f30fe2 0x66c06a81af0a6a))) (q (q (w 0x11e08684cf0862 0x2004183801501cd 0x26c1df80b70716 0x109c2c183bd0072) (w 0x5606d80190906 0x1e7c12680f51349 0x357c17d87e5042a 0xe609b85c9017e)) (q (w 0x1bac01c8ca31a6d 0x49404e8217045e 0x207201cc10d0a6a 0x54089812b0fe2) (w 0x11c27d84f90072 0x43406a81670012 0x3c40d780190336 0x31400081030a6a)))) (q (q (q (w 0x2200ac137009e 0x14d407882af02ce 0xe602780010206 0x11e52480530fe1) (w 0x357c028c3750fc9 0x13ec10b822f0316 0x10c429a82a1008e 0x2c2f58137099e)) (q (w 0x23406a87ab0bae 0x3d2400c810d0072 0x40c0788015027a 0x1fc40598b4a802b) (w 0x2c18b805d0f52 0x94004812b0432 0x40c29a80f103ea 0x26027845f0002))) (q (q (w 0x31b201cc0e31a4d 0x343c1268d5f003e 0x17243bb871313ea 0x292435387f30fe2) (w 0x34da029c4cf0862 0x85c11780bf00a2 0x4dc26782590862 0x59c02984fb09f2)) (q (w 0x43401c80d500ee 0x146085853501e2 0xe64127802101d5 0x1354253871313ea) (w 0x142029c7f30fe2 0x5400081030032 0x18425940518012 0x1ddc3a1808b08a2)))))) (q (q (q (q (q (w 0x8bc3f287df017e 0xc5c2678431066e 0xa5c2ae405d826e 0x1fcc3f88ac50e8a) (w 0x3fa030cc330bd6 0x46422980730152 0x1c4c17d81470116 0x62c3a88777158a)) (q (w 0x8bc10b87e50fd6 0x3d2429a8317066e 0x1402f4071826e 0x200c079807301fe) (w 0x1fc438989f50e8a 0x1d8402284fb0fe6 0x6140c8822f0dae 0x3d2403882590316))) (q (q (w 0x133c03082a10546 0x17e09b85350862 0x8bc02280a71591 0x64c12c818b030a) (w 0xa84030805f062a 0x640868431099e 0x14409e8f490546 0x117c00a810b0012)) (q (w 0xafc081853501e2 0x13a004c1370002 0x1540274015804a 0x2c6f68045824a) (w 0x24091810d01e2 0x400c80150432 0x25e416f40518206 0x272c0f985991696)))) (q (q (q (w 0x1f9c3ef80d10f72 0x4ac29a802105f2 0x13640c540558432 0x2ab202fc13709ae) (w 0x1f9c3bb87b90262 0x15402f84010fca 0x86409585350e92 0x8bc086842f070a)) (q (w 0x42c1fb838500ab 0x48c086842f00a2 0x6400080150016 0x14608180f10012) (w 0x6c4384803d02b9 0xf609b84d900be 0x4cc27f84fd00a9 0x4f47a482a1007a))) (q (q (w 0x4ac10c800b00a2 0x3c400c810d002a 0x415f81030a6a 0x112005c0090246) (w 0x6408684cf12e6 0x3c400584f50206 0x17200ac0090246 0xf2c66c85cf0b92)) (q (w 0x1d9c03582a10fe2 0x88c0e681d10db6 0x17ac00a810b07ee 0x415f81030a6a) (w 0x133c0998591086e 0x2c27a8019021a 0x56004812301e2 0x160c00a80cd00c5))))) (q (q (q (q (w 0x40c4b98125084e 0x4342678133009e 0x48c078800b09ea 0x3fa00ac0190012) (w 0x12cc03983cb000a 0x1f7c0be87431006 0x85c19b87490fca 0x29242e88cd901f6)) (q (w 0x48c27a84370206 0x11aa002c137099e 0x1d9c09a83cb0706 0x12cc05f804b045e) (w 0x1d1469b8d5f1006 0x1fcc3f8878313ea 0x3d241508061000a 0x4cc2c88015027a))) (q (q (w 0x13d400c810d099e 0x24091800b086e 0x40c29a8001057e 0x13a000c13701e2) (w 0x9f2002c001007e 0xc145d685b704a6 0x1e7c38982050e86 0x196c3f287e70fbe)) (q (w 0x133c21b853d05ce 0xc4c13f4009826e 0x9341ad80ad0576 0x2eb44d58561049e) (w 0x1e7c3948ac50e26 0x6e40c986530fca 0x240fc800f01aa 0x4ac29e8219027a)))) (q (q (q (w 0x43426784370206 0x27c00d81370026 0x86400c810d099e 0x48c02781030022) (w 0x60008013000a 0x104c0134005836e 0x1e743ba875b0ed2 0x3414393872b0656)) (q (w 0x7e406f83190b26 0xcc067842f0c0e 0x6408680d50536 0xc9c0884009826e) (w 0x4c012812d03ce 0x1b02005c0010bf2 0x132c01480850782 0x357c20086330322))) (q (q (w 0x1a943f389e50466 0x1e8c3d2897d0f3a 0x8640c48bad0542 0x26642b3800b0256) (w 0x8b41bb839108b2 0x59c0dc813d0522 0xdc241809d01aa 0x4340008203055e)) (q (w 0x13c00980f10032 0xbc000400b826e 0x200405a8dfe802b 0x3c401282fd03f2) (w 0x424a84270026 0x37c65c80ca8037 0x8ba01bc18903f2 0x282c2e8823300be)))))))) (q (q (q (q (q (q (q (w 0x1e6c3d289cb0d4a 0xf60b3812301e2 0xfe07880ef0571 0x116086803d0a9d) (w 0x5ac0118a8500cd 0xa465c802080a3 0x174401f8217030a 0x59c06a80f11416)) (q (w 0x841694029826e 0x1fc44fa8d0f0732 0xe3402880290fe6 0x11241a9835b022a) (w 0x4c26b84d9008a 0x640868123085e 0x4f421380010aea 0x262014c1b901aa))) (q (q (w 0x1a9c3f285e909fe 0x434217840113da 0x11609b81890256 0x4ac0c480370052) (w 0x5406a81670036 0x3c4000807f01ae 0x48c2178013009e 0x6e00c810d0016)) (q (w 0x406e805b18f5 0x1b2401081b48053 0x25f403680910fce 0x1d3c1508a9d09b2) (w 0x8640c482790596 0x10bc06280290256 0x43400d8125013a 0x4dc00581230032)))) (q (q (q (w 0x15dc064804c8053 0x1e2026c0010be2 0x37fc287813909fa 0x134028c5ad1a6a) (w 0x181c2c8802503f2 0x48c07880010ab2 0x113a026c0d50026 0x1fc43bb8d0f0122)) (q (w 0x614363803f0fe6 0x354086842f0322 0x1b140484055826e 0x272c227824f007e) (w 0x1f943ef87770e26 0x135c26c80550042 0x4ac10c8189008a 0x354086842f01e2))) (q (q (w 0x1fc4505405582ce 0xb1c39a87330346 0x16e0fc82e701be 0x16c0e980510b49) (w 0x9402681f90372 0x59c02a85910be2 0x6c04e802901aa 0x3140058123085e)) (q (w 0x43400085590c0e 0x13c00980f10032 0x2fc3ac81b28017 0x132c32b82590fca) (w 0x16b42e380570416 0x17c405881cf0c0e 0x6e09b82a30002 0x1a941ae8a0b0069))))) (q (q (q (q (w 0x18bc0ba87771396 0x4743f287df0fd6 0xc4400d8ce30126 0x4f40fc82a305ce) (w 0x4340008347004a 0x4dc00980f10032 0xd605c80008053 0x308c01380210509)) (q (w 0x25f4369875d0fce 0xcc16582a10f46 0x62401a813d0546 0x181c014812b0432) (w 0x7d4005810b021a 0x416a809d024a 0x9e09b8019009e 0xc2014cbbf0001))) (q (q (w 0x34d46ff850f0272 0xb9c00d801301e2 0x117c085802503f2 0x416a812503ea) (w 0x292200dc13d01aa 0x1e8c4e586d3012e 0x4ac10c82cb0f36 0x1dc014813d0036)) (q (w 0x27401380d502ce 0x43422f82d5024a 0x42c027801301e2 0x6e00c80010016) (w 0x17c42d18c8d04b5 0x104c01140278002 0x1f9429c879f0eee 0x338c049811d020e)))) (q (q (q (w 0x33c01385ad1002 0x49404e82e70066 0x434012802f03f2 0xa8c09180190002) (w 0x13c00d8005027a 0x252011c00b0216 0x272c3528ce70086 0x1fac2f48777040a)) (q (w 0x143c3f287e70fbe 0x43421780cb0622 0x9e09b82190256 0xb6410381ad00f5) (w 0x86432a82e100fa 0xa8c011802703f2 0x10bc1fb8005027a 0x6c091810b021a))) (q (q (w 0x4c07880010016 0x17a014c30b0032 0x1554556822f02ea 0x1f7c3cf8777140e) (w 0x10bc1fb80290fca 0x3c400c810d0246 0x1409e810b0026 0x62410c800b0036)) (q (w 0x5bc07b402f8046 0x1c4c2aa844f00da 0x19943f9879f0eee 0x612018c10d05ea) (w 0x4dc0108d5f093e 0x10c1198184806b 0x1fac3bb86a519ce 0xbc01880350fca)))))) (q (q (q (q (q (w 0x62410c812b04da 0x4f41518023004e 0x43421783f7000a 0x2c00d81230216) (w 0x4dc00c801301e2 0x2940b0859a805f 0x281c23184670cc2 0x1f7c3c187130f72)) (q (w 0x3c401487e50fce 0x48c21780130216 0x8c0c482190256 0xddc00c810d06b6) (w 0x15d40178353022a 0x6c00284270002 0xb62014c04f0016 0x86432a82e105ae))) (q (q (w 0xd4c08a831f071a 0x7e42138575005e 0x4f41518023004e 0x10bc1fb804f000a) (w 0x6c091810b021a 0x4c07880010016 0x8cc15a40278032 0x272c3528ce70cca)) (q (w 0x1f943ef87eb0eee 0xbc1b18029004e 0x434091842f07ee 0xa8c00980f10032) (w 0x42c00d8005027a 0x4dc011812b0016 0x8402f876a804f 0x25f43ae87e7074a)))) (q (q (q (w 0xcc16584d70f46 0x9c092809d04f2 0x4f4011812b0432 0x42c0868607000a) (w 0x6c09180190016 0x8e06b8000800b 0xfa013c3970b25 0xd400e801f1496)) (q (w 0xae200ec10d0042 0x272c13f84670182 0x1f943ef87290f06 0x7e0b380d501e2) (w 0x1fcc10d834105d1 0xd401f82f50476 0x3414127824d003e 0x7e4012812b0312))) (q (q (w 0x13c2ba8023004e 0x4086842f07ee 0x4c0b380f10032 0x1406a80ab00ee) (w 0x6c091800b0216 0x2409e4023826e 0x4c0788025009a 0x72004c1250246)) (q (w 0x40d78577003e 0x7600c810d085e 0x7409e803d0595 0x135c26c824f049a) (w 0x8640c480451a0a 0x49404e80090256 0x59c03b80ab0046 0x48c217800501aa))))) (q (q (q (q (w 0x13c005810b0036 0x64086801301e2 0x2ab417f8772800b 0x27463640098246) (w 0x2fc3ad81b28017 0xcc63681c50ef2 0x133c303810b0546 0x642e3810d000a)) (q (w 0x234004401b826e 0x35c092809d0036 0x8841a380f1027a 0x156430382190b6a) (w 0x43400284cf0002 0xb143f240098032 0x27408684cf0ca6 0x640028009002a))) (q (q (w 0x56023810c8013 0x1dcc4e580790cc9 0x27427c84fb18da 0x16d42f88cdd002a) (w 0x133c2ac86070432 0x35400c810d000a 0x4004816701e2 0x307c3bb800a802b)) (q (w 0x194c4f687e50bae 0x142678001002a 0x59c0788019021a 0x2ac08940018012) (w 0x48c662850b0fe2 0x43407881670002 0x2406a80050032 0x1b7401b4001826e)))) (q (q (q (w 0x2402780010022 0x6408680050862 0x412002c1290003 0x26000815f064a) (w 0xd4c3e381a9077d 0x133c3298d390fce 0x11fc01d8019021a 0x40c29a85bf00de)) (q (w 0x13c07c815f0026 0x40028009027a 0x6413e810c8017 0x1d0c3f18b1707c6) (w 0x94c128879f0f8e 0x343f287e70fbe 0x2bc0fc8a3d0126 0x4f408185350b7e))) (q (q (w 0x2c09184370012 0x1409b815f0026 0x27408d40098002 0x64005c005021a) (w 0x14d40af80130012 0xa02004c0010206 0x268c20382c702ae 0x1e7c56287c70e62)) (q (w 0x343f287e70fbe 0x28f4173830d1a6a 0x35408181f901be 0x57c00985bf0012) (w 0x360008005026e 0x133c21883391595 0x17640f080808023 0x101c02080110796))))))) (q (q (q (q (q (q (w 0x1ee43a187090ece 0xa4c0038ac50f8e 0xd8c3f287e70fbe 0x194c127824d06b6) (w 0x43426782731a72 0x4c00682bf0032 0x40c0af85bf0a6a 0x4dc002800901aa)) (q (w 0x262ac80078002 0x2ea006c5bf0009 0x4dc3f287f31672 0x34c0034015800a) (w 0x28459c80688037 0x1f943f98d5f0042 0x23a00ec137000a 0x1c00d85ff0146))) (q (q (w 0x82c0f5804e803f 0x37fc69a84f101da 0x8e06a81f9001a 0x11944f884ff0591) (w 0x1e7c3948783015a 0xb3400a85390a76 0x43400681af085e 0x5600280090bc6)) (q (w 0x1e7c4fa80170ca9 0x135c26c87f30fe2 0x6bc4f6895d004b 0xcea013c319001a) (w 0x546ff8d350272 0x43404e80270bc6 0x7c06a80df0046 0x6c078800d03f2)))) (q (q (q (w 0x13c45aa4015800a 0x13643cf825d002e 0x361c00e84cb09ae 0xe406a800d035e) (w 0x5e003800501ca 0x7d403a80c704b9 0x3942eb80170246 0x199200bc007009e)) (q (w 0x59c00b89ed004a 0x64086809d0072 0x6bc00d8125002a 0x49200ac0f1001a) (w 0x4340448017962a 0x76a00ec005000e 0x1c0c59d82cf05de 0x49c50582d10496))) (q (q (w 0x15144ae8ba9060a 0x7406a80df0632 0x1f943ef89cb0e62 0x43421884cf1a6e) (w 0x342c881f90032 0x1409b801501e2 0x13c0618122803b 0x7401c80d5198a)) (q (w 0x43469b87df1396 0x3c400a800d0032 0x124001401f800e 0x1ba43a482b301ea) (w 0x2c17184510a76 0x7c092809d1826 0x1f1c4e58743024e 0x1f9c3ef879f0eee))))) (q (q (q (q (w 0x10c42678d370fca 0xe406a8019021a 0x6bc2c88015003a 0x1409b80f1001a) (w 0x133c00d80168007 0x4c00c810d0862 0x4ea001c0050006 0x50c0278dff092a)) (q (w 0x2c5c199810b0832 0xfbc3e386a50546 0xb9c11b87e70fd6 0x4f40a78311147a) (w 0x7e407885bf0006 0x48a005c001000a 0xe24085401580ca 0xfbc14781b90546))) (q (q (w 0x7e409e831105ce 0x37fa00bc0050006 0x135c26c82e70056 0x5c0918d8703ba) (w 0x7e407885bf027a 0x2c0928003013a 0x1409b8019021a 0x1c2ff8dc08017)) (q (w 0x73c2cf85d4802f 0xdec18485ab0412 0x1c000826303d2 0xfbc17080070bfe) (w 0x5c185831f0372 0x140058003027a 0x2c00a80f08017 0x1409b8019021a)))) (q (q (q (w 0xcd42788082802b 0x3540b381b90d4e 0x106400a822708fe 0x1a940a78237162e) (w 0x34dc3f387eb0f8e 0x13c00c810d099e 0x16fc001813d0016 0x4002800701e2)) (q (w 0x64097810c802b 0x140058015024a 0x1c06e8e328017 0xa8c02c83aa802b) (w 0x102c06a80150216 0x1f1c3528b171712 0xb9c71d87e70fd6 0xc09e8591147a))) (q (q (w 0x7e4005865f0b7e 0x2c63580050012 0x143a005c12b0007 0xc0fc80f107f6) (w 0x13a00ac00d0002 0x3c45c0816d05aa 0x5e00380050016 0x43400b80390279)) (q (w 0x5200bc0150032 0x13f40e440158072 0x1f6409f82f905f6 0x8dc1af82a115b6) (w 0x5c0918015027a 0x3c41fd8019021a 0x2c00281370312 0x332a00bc0030002)))))) (q (q (q (q (w 0xbe417d87b507aa 0xd7c56d87c3062e 0xfec09e82370e9a 0x4dc005800501e2) (w 0x5c00a80030002 0xf242028b34802b 0x311c178804b0ece 0x27d41a283df1d6a)) (q (w 0x1fc416089ed047a 0x3c41fd8c050632 0x40c4801501aa 0x4dc00680050016) (w 0x55c54d40178006 0xbec0d8870903b2 0x1ed40108eb5133a 0x8f43f883df13ea))) (q (q (w 0x5c0b382b913da 0x5407883fb0312 0x4dc005800d000a 0x8f200bc0030002) (w 0x59c15c89ed00a6 0x35407883fb0312 0x4dc0058017002a 0x4001800d000a)) (q (w 0x13a009c0130003 0x4940008007005a 0x10043f2879f1906 0x1400c810d099e) (w 0x56009800b0006 0x45c13e81750279 0x5640fc80df04a6 0x400381370026)))) (q (q (q (w 0x9bc0fd8010802f 0x21c12780ad042e 0x48c00b800f01aa 0x17741398159002a) (w 0x1f7c3a187830862 0x1e7c69d85b71906 0x34e41ad84010fca 0x640868189099e)) (q (w 0x400981370012 0x2c002800d0006 0x4f408b80368013 0x10dc00481f91c76) (w 0x1c00180150246 0x4c00680050002 0x3540438704800f 0x1c15f800f1716))) (q (q (w 0x34ec786899d02ae 0x1f7c3cf87c70f72 0x100469c87e50fce 0x62400c810d099e) (w 0x5409184370012 0x140018001026e 0x130016 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h44 h48 h50 h52 h58 h59 h61 h62 h64 h79 h87 h114 h122 h123 h125 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u72 := (R u87 (R u71 Z302 71) 87)
  have u67 := (R u87 (R u71 Z309 71) 87)
  have u103 := (R u87 (R u71 Z313 71) 87)
  have u23 := (R u87 Z1110 87)
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475784 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3904,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1076 6),(R u70 Z1951 70),(R u87 Z2847 87)⟩,⟨⟨Z424,Z4021,Z424,Z424⟩,(R Z1348 u59 59),Z2255,Z3298⟩,⟨⟨Z625,Z4113,Z625,Z625⟩,Z1512,(R Z2404 u48 48),Z3517⟩,⟨Z882,Z1754,Z2691,Z3718⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3922,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u87 (R u71 Z1146 71) 87),(R Z2035 u48 48),Z2903⟩,⟨⟨Z472,(R Z4040 u48 48),Z472,Z472⟩,Z1389,Z2277,Z3335⟩,⟨⟨(R u70 Z668 70),Z4134,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1573,Z2471,Z3569⟩,⟨(R u87 Z929 87),(R (R Z1823 u44 44) u52 52),Z2736,Z3780⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3949,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1202,Z2086,(R u122 Z3090 122)⟩,⟨⟨(R (R Z525 u67 67) u79 79),(R Z4060 u60 60),(R (R Z525 u67 67) u79 79),(R (R Z525 u67 67) u79 79)⟩,Z1433,Z2317,Z3388⟩,⟨⟨Z709,Z4161,Z709,Z709⟩,(R u1 Z1653 1),(R u57 Z2503 57),Z3619⟩,⟨Z990,Z1852,(R u50 Z2766 50),Z3826⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3987,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1292 u58 58),Z2181,Z3231⟩,⟨⟨Z570,Z4081,Z570,Z570⟩,Z1481,Z2359,Z3469⟩,⟨(R u1 Z809 1),(R u50 Z1707 50),(R (R Z2618 u52 52) u59 59),Z3661⟩,⟨Z1037,(R u6 Z1915 6),Z2812,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3908,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1091 70),(R u7 Z1967 7),Z2862⟩,⟨⟨Z433,Z4026,Z433,Z433⟩,(R (R Z1372 u89 89) u123 123),Z2259,(R (R Z3314 u96 96) u126 126)⟩,⟨⟨(R u6 Z635 6),Z4118,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1533 u96 96) u126 126),Z2414,Z3524⟩,⟨(R Z896 u114 114),Z1769,(R Z2695 u114 114),Z3724⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3928,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u87 (R u71 Z1153 71) 87),(R (R Z2059 u72 72) u103 103),Z2909⟩,⟨⟨Z481,(R Z4045 u60 60),Z481,Z481⟩,Z1405,Z2283,Z3352⟩,⟨⟨(R u70 Z677 70),Z4139,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1589 32),Z2482,Z3575⟩,⟨(R u87 Z937 87),Z1829,(R (R Z2751 u113 113) u125 125),Z3786⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3959,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u57 Z1226 57),Z2135,(R u122 Z3094 122)⟩,⟨⟨Z529,Z4066,Z529,Z529⟩,(R Z1451 u61 61),(R (R Z2328 u105 105) u125 125),Z3417⟩,⟨(R Z761 u48 48),Z1661,(R u50 Z2548 50),Z3627⟩,⟨Z999,(R Z1874 u5 5),(R u62 (R u50 Z2771 50) 62),Z3830⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3997,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u122 Z1308 122),(R (R Z2195 u44 44) u59 59),Z3245⟩,⟨⟨Z578,Z4086,Z578,Z578⟩,Z1486,Z2368,Z3489⟩,⟨(R (R Z840 u89 89) u113 113),Z1721,(R (R Z2641 u113 113) u123 123),Z3689⟩,⟨(R u87 Z1045 87),(R u6 Z1923 6),Z2820,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3912,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1099 70),(R u7 Z1974 7),(R Z2883 u64 64)⟩,⟨⟨Z442,Z4031,Z442,Z442⟩,(R u32 Z1376 32),Z2264,Z3319⟩,⟨⟨(R u6 Z648 6),Z4123,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 Z1538 32),(R (R Z2433 u79 79) u103 103),Z3550⟩,⟨Z902,Z1786,Z2700,Z3746⟩⟩,⟨⟨⟨Z141,Z3932,Z141,Z141⟩,Z1163,(R u57 Z2070 57),(R u57 Z2927 57)⟩,⟨⟨Z495,Z4051,Z495,Z495⟩,Z1415,Z2291,Z3375⟩,⟨⟨(R u7 Z694 7),(R (R Z4144 u48 48) u60 60),(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R u32 Z1610 32) u64 64),Z2486,Z3589⟩,⟨Z952,Z1839,(R u62 Z2755 62),Z3792⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3969,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1234 57),(R Z2142 u58 58),(R Z3103 u123 123)⟩,⟨⟨(R Z552 u44 44),Z4071,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1457,Z2336,Z3433⟩,⟨(R (R (R Z790 u72 72) u79 79) u96 96),(R (R Z1687 u105 105) u113 113),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3645⟩,⟨Z1003,Z1886,(R (R Z2801 u114 114) u126 126),Z3839⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4007,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1330,(R (R Z2219 u105 105) u123 123),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z584,Z4103,Z584,Z584⟩,(R u62 Z1491 62),Z2382,Z3500⟩,⟨(R u50 Z854 50),(R Z1743 u114 114),(R (R Z2646 u113 113) u123 123),Z3706⟩,⟨(R u6 Z1060 6),(R u70 Z1938 70),Z2833,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3918,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1105,Z2011,Z2896⟩,⟨⟨Z454,Z4036,Z454,Z454⟩,(R u32 Z1381 32),Z2269,Z3327⟩,⟨⟨Z656,Z4128,Z656,Z656⟩,Z1547,Z2466,Z3563⟩,⟨(R Z921 u23 23),(R (R Z1798 u67 67) u103 103),(R Z2721 u61 61),Z3763⟩⟩,⟨⟨⟨Z187,Z3938,Z187,Z187⟩,(R Z1186 u23 23),(R u57 Z2078 57),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z510,(R Z4055 u48 48),Z510,Z510⟩,(R Z1422 u96 96),(R Z2302 u61 61),Z3382⟩,⟨⟨(R u7 Z701 7),(R Z4155 u60 60),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1640,(R u57 (R u50 Z2496 50) 57),Z3613⟩,⟨(R Z977 u52 52),Z1848,(R u50 Z2760 50),Z3806⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3979,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1274,(R u122 Z2160 122),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨Z561,Z4076,Z561,Z561⟩,(R (R Z1477 u89 89) u125 125),(R u62 Z2348 62),Z3443⟩,⟨(R u1 Z800 1),(R u50 Z1699 50),Z2594,Z3654⟩,⟨(R (R Z1025 u5 5) u23 23),(R (R Z1904 u69 69) u103 103),Z2807,Z3861⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4016,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1344 u59 59),Z2251,(R Z3262 u123 123)⟩,⟨⟨(R Z601 u5 5),Z4108,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u62 (R u32 Z1496 32) 62),Z2396,Z3509⟩,⟨(R u50 Z863 50),Z1748,Z2681,Z3712⟩,⟨(R u6 Z1069 6),(R u70 Z1946 70),(R u87 Z2839 87),Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3905,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1077 6),Z1952,(R u87 Z2850 87)⟩,⟨⟨Z425,Z4022,Z425,Z425⟩,Z1365,Z2256,Z3307⟩,⟨⟨(R (R Z627 u69 69) u79 79),Z4114,(R (R Z627 u69 69) u79 79),(R (R Z627 u69 69) u79 79)⟩,Z1513,(R Z2406 u48 48),Z3519⟩,⟨Z892,Z1760,Z2692,Z3719⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3923 u48 48),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u87 (R u71 Z1148 71) 87),Z2049,Z2906⟩,⟨⟨Z474,Z4042,Z474,Z474⟩,(R u32 Z1392 32),Z2278,Z3337⟩,⟨⟨(R u70 Z670 70),Z4135,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u87 Z1575 87),Z2473,Z3570⟩,⟨(R u87 Z931 87),(R (R Z1824 u44 44) u52 52),(R (R Z2747 u113 113) u125 125),Z3782⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3951,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u57 Z1220 57),Z2117,(R u122 Z3091 122)⟩,⟨⟨(R (R Z526 u67 67) u79 79),Z4062,(R (R Z526 u67 67) u79 79),(R (R Z526 u67 67) u79 79)⟩,Z1439,(R (R Z2323 u105 105) u125 125),Z3390⟩,⟨⟨Z739,(R Z4162 u60 60),Z739,Z739⟩,(R u1 Z1655 1),(R u57 Z2505 57),Z3620⟩,⟨Z993,Z1860,(R u62 Z2767 62),Z3827⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3991,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1293 u58 58),(R (R Z2191 u44 44) u59 59),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z574,(R Z4082 u48 48),Z574,Z574⟩,(R u32 Z1482 32),Z2360,Z3470⟩,⟨(R u1 Z811 1),(R u50 Z1710 50),(R (R Z2619 u52 52) u59 59),Z3663⟩,⟨Z1039,(R u6 Z1918 6),Z2814,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3909,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1093 70),(R u7 Z1968 7),Z2863⟩,⟨⟨Z434,Z4027,Z434,Z434⟩,(R Z1373 u123 123),Z2260,(R (R Z3316 u96 96) u126 126)⟩,⟨⟨(R u6 Z638 6),Z4119,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1534,Z2420,Z3531⟩,⟨(R Z897 u114 114),Z1774,(R Z2696 u114 114),Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3929,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u87 (R u71 Z1155 71) 87),(R (R Z2060 u72 72) u103 103),Z2910⟩,⟨⟨Z484,Z4047,Z484,Z484⟩,Z1409,Z2285,Z3353⟩,⟨⟨(R u70 Z679 70),(R Z4141 u48 48),(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1595 32),Z2483,Z3577⟩,⟨Z939,Z1832,(R (R Z2752 u113 113) u125 125),Z3787⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3961,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u57 Z1229 57),(R (R Z2138 u44 44) u58 58),Z3095⟩,⟨⟨Z532,Z4067,Z532,Z532⟩,(R Z1452 u61 61),Z2329,Z3425⟩,⟨Z778,(R u65 Z1670 65),(R u50 Z2551 50),Z3629⟩,⟨Z1000,(R Z1875 u5 5),Z2782,Z3833⟩⟩,⟨⟨⟨(R u1 Z373 1),(R Z3999 u48 48),(R u1 Z373 1),(R u1 Z373 1)⟩,(R u122 Z1313 122),(R Z2196 u59 59),Z3246⟩,⟨⟨Z579,(R Z4087 u60 60),Z579,Z579⟩,Z1487,(R Z2379 u126 126),Z3491⟩,⟨Z845,Z1724,(R (R Z2642 u113 113) u123 123),Z3690⟩,⟨Z1048,(R u6 Z1924 6),Z2823,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3915,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1100 70),(R u7 Z1976 7),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z443,Z4032,Z443,Z443⟩,Z1377,Z2266,Z3320⟩,⟨⟨(R u6 Z650 6),(R Z4124 u48 48),(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1540 32),(R (R Z2434 u79 79) u103 103),Z3553⟩,⟨Z907,(R (R Z1794 u67 67) u103 103),Z2704,Z3750⟩⟩,⟨⟨⟨Z161,(R Z3933 u60 60),Z161,Z161⟩,(R u32 Z1174 32),(R u57 Z2072 57),(R u57 Z2928 57)⟩,⟨⟨Z496,Z4052,Z496,Z496⟩,Z1416,(R Z2297 u61 61),Z3376⟩,⟨⟨(R u7 Z695 7),(R Z4146 u48 48),(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R u32 Z1611 32) u64 64),Z2487,Z3591⟩,⟨(R Z973 u52 52),Z1841,Z2757,Z3801⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3971,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1235 57),(R (R Z2143 u44 44) u58 58),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R Z553 u44 44),Z4072,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1462,(R u62 Z2337 62),Z3437⟩,⟨Z792,Z1693,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3651⟩,⟨Z1004,Z1895,(R (R Z2804 u114 114) u126 126),Z3840⟩⟩,⟨⟨⟨(R u1 Z385 1),(R Z4009 u60 60),(R u1 Z385 1),(R u1 Z385 1)⟩,Z1333,(R (R Z2220 u105 105) u123 123),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z590,Z4104,Z590,Z590⟩,(R u32 Z1492 32),Z2393,Z3501⟩,⟨Z856,(R Z1744 u114 114),Z2678,Z3707⟩,⟨(R u6 Z1063 6),(R u70 Z1940 70),Z2834,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3919,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u87 (R u71 Z1139 71) 87),Z2017,Z2897⟩,⟨⟨Z459,Z4037,Z459,Z459⟩,Z1383,Z2273,Z3328⟩,⟨⟨(R u70 Z661 70),(R Z4129 u60 60),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1550,Z2467,Z3564⟩,⟨(R u87 Z925 87),Z1799,(R Z2722 u61 61),Z3775⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u72 72),Z3943,(R (R Z188 u67 67) u72 72),(R (R Z188 u67 67) u72 72)⟩,(R u87 Z1190 87),(R u57 Z2080 57),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z516,Z4057,Z516,Z516⟩,(R Z1423 u96 96),Z2304,Z3384⟩,⟨⟨(R u7 Z703 7),Z4157,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u1 Z1644 1),(R u57 (R u50 Z2497 50) 57),Z3614⟩,⟨Z982,Z1849,(R u62 Z2761 62),Z3823⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3981,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1275,(R u122 Z2163 122),(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩,⟨⟨Z562,Z4078,Z562,Z562⟩,(R Z1478 u125 125),(R Z2351 u48 48),Z3446⟩,⟨(R u1 Z802 1),(R u50 Z1701 50),Z2607,Z3656⟩,⟨(R (R Z1027 u5 5) u23 23),Z1905,Z2808,Z3866⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4017,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1345 u59 59),Z2252,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R Z602 u5 5),Z4109,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u62 (R u32 Z1497 32) 62),Z2398,Z3510⟩,⟨Z866,Z1749,Z2682,Z3713⟩,⟨(R u6 Z1071 6),(R u70 Z1947 70),(R u87 Z2841 87),Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3906,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1079,(R u7 Z1962 7),(R Z2853 u103 103)⟩,⟨⟨Z427,Z4023,Z427,Z427⟩,(R (R Z1370 u89 89) u123 123),Z2257,(R (R Z3312 u96 96) u126 126)⟩,⟨⟨(R (R Z628 u69 69) u79 79),(R Z4115 u48 48),(R (R Z628 u69 69) u79 79),(R (R Z628 u69 69) u79 79)⟩,(R (R Z1529 u96 96) u126 126),Z2409,Z3521⟩,⟨(R Z894 u114 114),Z1763,Z2693,Z3721⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3924 u48 48),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u87 (R u71 Z1150 71) 87),Z2051,Z2907⟩,⟨⟨Z478,Z4043,Z478,Z478⟩,Z1403,Z2280,Z3339⟩,⟨⟨(R u70 Z674 70),Z4136,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u87 Z1578 87),Z2475,Z3572⟩,⟨Z933,(R (R Z1825 u44 44) u52 52),(R (R Z2748 u113 113) u125 125),Z3783⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3955,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u57 Z1223 57),Z2124,(R u122 Z3092 122)⟩,⟨⟨Z527,Z4063,Z527,Z527⟩,Z1440,(R (R Z2325 u105 105) u125 125),Z3412⟩,⟨⟨(R u32 Z745 32),Z4164,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u1 Z1658 1),(R u57 Z2506 57),Z3623⟩,⟨Z994,Z1866,(R u62 Z2768 62),Z3828⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3993,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1294 u58 58),(R (R Z2193 u44 44) u59 59),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z575,Z4084,Z575,Z575⟩,(R u32 Z1483 32),Z2362,Z3472⟩,⟨(R u65 Z821 65),Z1715,(R Z2620 u59 59),Z3668⟩,⟨(R u87 Z1041 87),(R u6 Z1920 6),Z2817,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3910,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1095 70),(R u7 Z1971 7),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z437,Z4028,Z437,Z437⟩,(R (R Z1374 u89 89) u123 123),Z2261,Z3317⟩,⟨⟨(R u6 Z642 6),(R Z4120 u60 60),(R u6 Z642 6),(R u6 Z642 6)⟩,(R u32 Z1535 32),(R (R Z2430 u79 79) u103 103),Z3545⟩,⟨Z898,Z1775,(R Z2697 u114 114),Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3930,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u87 (R u71 Z1156 71) 87),(R (R Z2061 u72 72) u103 103),Z2911⟩,⟨⟨Z490,Z4048,Z490,Z490⟩,Z1410,Z2287,Z3372⟩,⟨⟨Z682,(R Z4142 u48 48),Z682,Z682⟩,(R u32 Z1608 32),Z2484,Z3578⟩,⟨(R u87 Z942 87),Z1833,Z2753,Z3789⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3963 u48 48),(R u70 Z274 70),(R u70 Z274 70)⟩,(R u57 Z1231 57),(R (R Z2140 u44 44) u58 58),Z3096⟩,⟨⟨(R Z550 u44 44),Z4068,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1453 u61 61),Z2334,Z3427⟩,⟨(R (R (R Z786 u72 72) u79 79) u96 96),(R u65 Z1673 65),(R u50 Z2560 50),Z3633⟩,⟨Z1001,(R Z1876 u5 5),Z2783,Z3835⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4003,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1322,Z2214,Z3247⟩,⟨⟨Z580,Z4089,Z580,Z580⟩,(R u62 Z1488 62),(R Z2380 u126 126),Z3495⟩,⟨Z847,Z1730,(R (R Z2644 u113 113) u123 123),Z3691⟩,⟨(R Z1055 u69 69),(R u6 Z1925 6),(R Z2829 u23 23),Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3916,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u70 Z1102 70),(R u7 Z1977 7),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z450,Z4033,Z450,Z450⟩,Z1378,Z2267,Z3321⟩,⟨⟨(R u6 Z651 6),Z4126,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1541 32),Z2463,Z3555⟩,⟨Z913,(R (R Z1795 u67 67) u103 103),Z2707,Z3756⟩⟩,⟨⟨⟨Z162,(R Z3934 u60 60),Z162,Z162⟩,(R u32 Z1178 32),(R u57 Z2074 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z503,Z4053,Z503,Z503⟩,Z1417,(R Z2299 u61 61),Z3378⟩,⟨⟨(R u7 Z697 7),Z4153,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R u32 Z1612 32) u64 64),(R u57 (R u50 Z2490 50) 57),Z3593⟩,⟨(R Z975 u52 52),Z1846,(R u62 (R u50 Z2758 50) 62),Z3803⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3973 u60 60),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1237,(R u122 Z2157 122),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z556,Z4073,Z556,Z556⟩,Z1468,(R u62 Z2339 62),Z3439⟩,⟨(R u1 Z795 1),Z1695,(R (R u50 Z2566 50) u58 58),Z3652⟩,⟨Z1013,(R (R Z1900 u69 69) u103 103),(R (R Z2805 u114 114) u126 126),Z3841⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4013,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1334,(R (R Z2222 u105 105) u123 123),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z596,(R Z4105 u48 48),Z596,Z596⟩,(R u32 Z1493 32),Z2394,Z3505⟩,⟨(R u50 Z858 50),(R Z1745 u114 114),Z2679,Z3708⟩,⟨(R u6 Z1065 6),(R u70 Z1941 70),(R u87 Z2836 87),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3920,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u87 (R u71 Z1142 71) 87),Z2023,Z2898⟩,⟨⟨Z460,Z4038,Z460,Z460⟩,(R u32 Z1386 32),Z2274,Z3331⟩,⟨⟨(R u70 Z664 70),Z4131,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1553,Z2469,Z3566⟩,⟨Z926,Z1800,(R Z2725 u61 61),Z3776⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z3945,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,(R u87 Z1193 87),(R u57 Z2081 57),(R (R u122 (R Z2998 u114 114) 122) u126 126)⟩,⟨⟨(R (R Z521 u67 67) u79 79),Z4058,(R (R Z521 u67 67) u79 79),(R (R Z521 u67 67) u79 79)⟩,(R Z1427 u96 96),Z2306,Z3385⟩,⟨⟨(R u7 Z704 7),Z4158,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u1 Z1647 1),(R u57 Z2499 57),Z3615⟩,⟨Z986,Z1850,(R u62 Z2762 62),Z3824⟩⟩,⟨⟨⟨(R (R u7 (R Z298 u5 5) 7) u23 23),Z3983,(R (R u7 (R Z298 u5 5) 7) u23 23),(R (R u7 (R Z298 u5 5) 7) u23 23)⟩,Z1277,(R Z2165 u105 105),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨Z564,Z4079,Z564,Z564⟩,(R (R Z1479 u89 89) u125 125),Z2356,Z3458⟩,⟨(R u1 Z804 1),Z1704,(R (R Z2615 u52 52) u59 59),Z3658⟩,⟨(R u87 Z1032 87),(R u6 Z1912 6),Z2809,Z3868⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4018,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1346 u59 59),Z2253,Z3295⟩,⟨⟨Z613,(R Z4110 u60 60),Z613,Z613⟩,(R u62 Z1499 62),Z2399,Z3512⟩,⟨Z872,Z1751,Z2683,Z3715⟩,⟨(R u6 Z1073 6),(R u70 Z1949 70),Z2843,Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3907,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1089 70),(R u7 Z1965 7),Z2859⟩,⟨⟨Z431,(R Z4024 u48 48),Z431,Z431⟩,(R (R Z1371 u89 89) u123 123),Z2258,(R (R Z3313 u96 96) u126 126)⟩,⟨⟨Z633,Z4117,Z633,Z633⟩,(R (R Z1530 u96 96) u126 126),Z2411,Z3522⟩,⟨(R Z895 u114 114),Z1768,(R Z2694 u114 114),Z3722⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3927,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u87 (R u71 Z1152 71) 87),Z2054,Z2908⟩,⟨⟨Z480,Z4044,Z480,Z480⟩,Z1404,Z2281,Z3341⟩,⟨⟨(R u70 Z676 70),(R Z4137 u60 60),(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1583 u79 79) u96 96),Z2481,Z3574⟩,⟨(R u87 Z935 87),Z1828,(R Z2750 u125 125),Z3784⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3957,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u57 Z1225 57),Z2126,(R u122 Z3093 122)⟩,⟨⟨Z528,Z4065,Z528,Z528⟩,(R Z1450 u61 61),(R (R Z2327 u105 105) u125 125),Z3415⟩,⟨⟨(R u32 Z751 32),(R Z4166 u60 60),(R u32 Z751 32),(R u32 Z751 32)⟩,(R u1 Z1659 1),(R u50 Z2547 50),Z3625⟩,⟨Z998,Z1869,(R u62 (R u50 Z2770 50) 62),Z3829⟩⟩,⟨⟨⟨Z368,Z3995,Z368,Z368⟩,(R Z1295 u58 58),(R (R Z2194 u44 44) u59 59),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z577,Z4085,Z577,Z577⟩,(R u62 (R u32 Z1485 32) 62),Z2366,Z3488⟩,⟨(R u65 Z824 65),Z1720,Z2630,Z3670⟩,⟨(R u87 Z1043 87),(R u6 Z1921 6),Z2818,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3911,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1097 70),(R u7 Z1973 7),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z440,(R Z4029 u60 60),Z440,Z440⟩,Z1375,Z2262,Z3318⟩,⟨⟨(R u6 Z644 6),Z4122,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1537 32),(R (R Z2432 u79 79) u103 103),Z3547⟩,⟨Z900,Z1780,(R Z2699 u114 114),Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3931,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u87 Z1158 87),(R u57 Z2067 57),(R u57 Z2926 57)⟩,⟨⟨Z493,Z4049,Z493,Z493⟩,Z1411,Z2289,Z3373⟩,⟨⟨(R u7 Z688 7),(R Z4143 u48 48),(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R u32 Z1609 32) u64 64),Z2485,Z3579⟩,⟨Z951,Z1837,(R u50 Z2754 50),Z3791⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3967,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u57 Z1232 57),(R (R Z2141 u44 44) u58 58),Z3097⟩,⟨⟨(R Z551 u44 44),(R Z4069 u48 48),(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1454 u61 61),(R u62 Z2335 62),Z3432⟩,⟨(R (R (R Z789 u72 72) u79 79) u96 96),(R u65 Z1679 65),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3644⟩,⟨Z1002,Z1883,(R (R Z2800 u114 114) u126 126),Z3837⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4005,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1328,(R (R Z2217 u105 105) u123 123),Z3257⟩,⟨⟨Z583,Z4102,Z583,Z583⟩,(R u62 Z1490 62),(R Z2381 u126 126),Z3496⟩,⟨(R u50 Z849 50),(R Z1742 u114 114),(R Z2645 u123 123),Z3696⟩,⟨Z1057,(R u70 Z1935 70),(R Z2832 u23 23),Z3881⟩⟩⟩,⟨⟨⟨⟨Z35,Z3917,Z35,Z35⟩,(R u70 Z1103 70),(R u7 Z1978 7),Z2890⟩,⟨⟨Z451,Z4034,Z451,Z451⟩,(R u32 Z1380 32),Z2268,Z3325⟩,⟨⟨(R u6 Z653 6),Z4127,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1544 32),Z2464,Z3557⟩,⟨(R Z919 u23 23),(R (R Z1797 u67 67) u103 103),Z2712,Z3757⟩⟩,⟨⟨⟨Z164,Z3937,Z164,Z164⟩,(R u32 Z1181 32),(R u57 Z2076 57),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z504,Z4054,Z504,Z504⟩,Z1421,(R Z2301 u61 61),Z3380⟩,⟨⟨(R u7 Z700 7),Z4154,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R u32 Z1613 32) u64 64),(R u57 (R u50 Z2493 50) 57),Z3596⟩,⟨(R Z976 u52 52),Z1847,(R u50 Z2759 50),Z3805⟩⟩,⟨⟨⟨(R (R u70 (R Z280 u69 69) 70) u72 72),Z3977,(R (R u70 (R Z280 u69 69) 70) u72 72),(R (R u70 (R Z280 u69 69) 70) u72 72)⟩,Z1269,(R u122 Z2159 122),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z559,(R Z4074 u60 60),Z559,Z559⟩,(R (R Z1476 u89 89) u125 125),(R u62 Z2346 62),Z3441⟩,⟨(R u1 Z798 1),(R u50 Z1696 50),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3653⟩,⟨Z1022,(R (R Z1901 u69 69) u103 103),Z2806,Z3854⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4015,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1343,Z2250,(R Z3261 u125 125)⟩,⟨⟨Z599,Z4107,Z599,Z599⟩,(R u62 (R u32 Z1494 32) 62),Z2395,Z3508⟩,⟨(R u50 Z860 50),Z1746,Z2680,Z3710⟩,⟨(R u6 Z1067 6),(R u70 Z1944 70),Z2837,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3921,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u87 (R u71 Z1144 71) 87),(R Z2033 u48 48),Z2902⟩,⟨⟨Z468,Z4039,Z468,Z468⟩,(R u32 Z1387 32),Z2276,Z3333⟩,⟨⟨(R u70 Z667 70),(R Z4132 u48 48),(R u70 Z667 70),(R u70 Z667 70)⟩,(R u87 Z1571 87),Z2470,Z3568⟩,⟨Z928,(R (R Z1820 u44 44) u52 52),Z2729,Z3778⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u72 72),Z3947,(R (R Z190 u67 67) u72 72),(R (R Z190 u67 67) u72 72)⟩,(R u87 Z1196 87),(R u57 Z2083 57),(R u122 Z3089 122)⟩,⟨⟨(R (R Z522 u67 67) u79 79),Z4059,(R (R Z522 u67 67) u79 79),(R (R Z522 u67 67) u79 79)⟩,Z1428,Z2311,Z3386⟩,⟨⟨(R u7 Z706 7),(R Z4159 u60 60),(R u7 Z706 7),(R u7 Z706 7)⟩,(R u1 Z1649 1),(R u57 Z2502 57),Z3616⟩,⟨Z987,Z1851,(R u62 (R u50 Z2764 50) 62),Z3825⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3985,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1291 u58 58),Z2170,Z3211⟩,⟨⟨Z567,Z4080,Z567,Z567⟩,(R (R Z1480 u89 89) u125 125),Z2357,Z3467⟩,⟨(R u1 Z806 1),(R u50 Z1705 50),(R (R Z2616 u52 52) u59 59),Z3660⟩,⟨(R u87 Z1034 87),(R u6 Z1914 6),Z2811,Z3873⟩⟩,⟨⟨⟨Z421,Z4020,Z421,Z421⟩,(R Z1347 u59 59),Z2254,Z3296⟩,⟨⟨Z616,Z4112,Z616,Z616⟩,(R u62 Z1500 62),Z2401,Z3515⟩,⟨Z873,Z1752,Z2690,Z3716⟩,⟨(R u6 Z1074 6),(R u70 Z1950 70),(R u87 Z2845 87),Z3903⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
