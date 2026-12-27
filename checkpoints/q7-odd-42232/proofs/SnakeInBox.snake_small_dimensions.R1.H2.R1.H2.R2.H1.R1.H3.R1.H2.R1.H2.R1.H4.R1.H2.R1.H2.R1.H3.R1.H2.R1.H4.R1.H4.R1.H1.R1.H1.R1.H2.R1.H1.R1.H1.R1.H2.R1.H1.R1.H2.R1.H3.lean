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
private def s2441063 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 128654940913716) (lf 548883) (lf 548883)) (lf 3288719399) (lf 5436448837) (lf 141303956054201)) (node (node (lf 47832446984211) (lf 136354877866086) (lf 47832446984211) (lf 47832446984211)) (lf 104465954168982) (lf 188022327394326) (lf 3293455)) (node (lf 4228128799) (lf 8389107757) (lf 140202699612319) (lf 3195205)) (node (lf 127004935774371) (lf 5704851525) (lf 68726792478797) (lf 3424627))) (node (node (node (lf 630813) (lf 139650191573046) (lf 630813) (lf 630813)) (lf 3288719401) (lf 8707854109071898132676) (lf 140754468831452)) (node (lf 10330428896601853558792) (lf 3825639449) (lf 977398781112287384) (lf 3522847)) (node (lf 14966579351) (lf 4228341807) (lf 7315677221) (lf 3293521)) (node (lf 10920724719606218129416) (lf 12027664488512367419458) (lf 1135039063399416012) (lf 3416479))) (node (node (node (lf 1812127763) (lf 131954818023496) (lf 1812127763) (lf 1812127763)) (lf 3691405331) (lf 1712209) (lf 141304358969585)) (node (lf 50031738707987) (lf 136901614280873) (lf 1810525) (lf 3195179)) (node (lf 6644097059) (lf 105015911309471) (lf 136905372803303) (lf 3440987)) (node (lf 10994520702001000833058) (lf 1477224663142137864) (lf 17114685615) (lf 116558433779736))) (node (node (node (lf 10182836931263069331474) (lf 131955757547606) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 103366442524836) (lf 1761427) (lf 3514795)) (node (lf 4093911069) (lf 103916399583387) (lf 995415378645057692) (lf 3424567)) (node (lf 99517413531813) (lf 1441185969377509408) (lf 1630362445917470762) (lf 3424615)) (node (lf 7315234859) (lf 58829979607107) (lf 17248952557) (lf 119858042454056)))) (node (node (node (node (lf 1597587) (lf 139650057355316) (lf 1597587) (lf 1597587)) (lf 4228243495) (lf 7315497029) (lf 140754200232120)) (node (node (lf 118208171548823) (lf 136355146301546) (lf 118208171548823) (lf 118208171548823)) (lf 1515577) (lf 14564384919) (lf 3227925)) (node (lf 4228112407) (lf 103916399665325) (lf 1004422578034032798) (lf 3227975)) (node (lf 127005875298467) (lf 117111747322053) (lf 7584194605) (lf 3252619))) (node (node (node (lf 1679517) (lf 1523770) (lf 1679517) (lf 1679517)) (lf 7583703085) (lf 5302214727) (lf 139104060407996)) (node (lf 119307280507017) (lf 66524279119897) (lf 52233044189259) (lf 3309861)) (node (lf 2214846489) (lf 4228309023) (lf 195720318304292) (lf 3424597)) (node (lf 101716168319113) (lf 118211393167559) (lf 17114734827) (lf 3359103))) (node (node (node (lf 10403094675) (lf 119860995244116) (lf 10403094675) (lf 10403094675)) (lf 1482805) (lf 1513271052884099148) (lf 141304157634800)) (node (lf 120407194837147) (lf 1116994424628740264) (lf 68725718605901) (lf 3522863)) (node (lf 93469629776035) (lf 140200551833775) (lf 128108608430249) (lf 3211615)) (node (lf 129205167038635) (lf 119310502109321) (lf 1144046262452797614) (lf 126454038577176))) (node (node (node (lf 117110136283283) (lf 1785946) (lf 117110136283283) (lf 117110136283283)) (lf 1499191) (lf 1744981) (lf 3211529)) (node (lf 6241624093) (lf 103366643761306) (lf 1826911) (lf 3359035)) (node (lf 1368103) (lf 5033730115) (lf 15906726091) (lf 3359083)) (node (lf 7315365933) (lf 129206509478091) (lf 141303419347177) (lf 131952670539816)))) (node (node (node (node (lf 40134926082057) (lf 117659958689846) (lf 40134926082057) (lf 40134926082057)) (lf 1450159) (lf 14832738507) (lf 208915598770268)) (node (node (lf 118209782210711) (lf 138554572243056) (lf 118209782210711) (lf 118209782210711)) (lf 66524279136309) (lf 136903762043093) (lf 3408153)) (node (lf 10805829787) (lf 139100906021021) (lf 843875) (lf 3162443)) (node (lf 1035927981531652258) (lf 1630279) (lf 8389500973) (lf 3449251))) (node (node (node (lf 148439304618014) (lf 136351925076026) (lf 148439304618014) (lf 148439304618014)) (lf 97318457409704) (lf 14027448519) (lf 210015244501054)) (node (lf 7969822186296669536392) (lf 66524279021593) (lf 1558297154291458074) (lf 3227943)) (node (lf 10805821592) (lf 34638576148527) (lf 196819494387782) (lf 3359063)) (node (lf 8560081976655523119240) (lf 1035941177416278210) (lf 16175128783) (lf 3473791))) (node (node (node (lf 1269907) (lf 131955623329876) (lf 1269907) (lf 1269907)) (lf 29140480991253) (lf 131955422773452) (lf 3219847)) (node (lf 120409073868947) (lf 34638576115755) (lf 12839352759550854397980) (lf 3375413)) (node (lf 29140078370853) (lf 1144019321196298398) (lf 136904835670185) (lf 3375461)) (node (lf 129205167022243) (lf 7969930299079227113608) (lf 1144042963649282222) (lf 138548666662936))) (node (node (node (lf 810733705035423890) (lf 1884262) (lf 810733705035423890) (lf 810733705035423890)) (lf 11437260579666835947542) (lf 186922681532436) (lf 3244301)) (node (lf 10805813397) (lf 4094124077) (lf 69825364451407) (lf 3309887)) (node (lf 56628003282983) (lf 13624729795) (lf 129758144315562) (lf 3285391)) (node (lf 15906218155) (lf 981897982156300482) (lf 2039929) (lf 100067638165556)))) (node (node (node (node (lf 110512261243017) (lf 128655075131446) (lf 110512261243017) (lf 110512261243017)) (lf 12819226791) (lf 15906513101) (lf 1711436585126035516)) (node (node (lf 963870386419851410) (lf 139654889193596) (lf 963870386419851410) (lf 963870386419851410)) (lf 31339772715033) (lf 136903762026697) (lf 3244315)) (node (lf 10671579287) (lf 1135011022429847708) (lf 7181492323) (lf 3342667)) (node (lf 31339370061863) (lf 56630151028807) (lf 139104127639757) (lf 3187075))) (node (node (node (lf 13825851550) (lf 117661166649416) (lf 13825851550) (lf 13825851550)) (lf 3557187619) (lf 1695947) (lf 17249067199)) (node (lf 50029859676187) (lf 101717107875993) (lf 14832853147) (lf 3424553)) (node (lf 2885984291) (lf 69823216672815) (lf 15638257831) (lf 3490135)) (node (lf 1400875) (lf 40136939708425) (lf 17114685671) (lf 98966247473176))) (node (node (node (lf 46732801122323) (lf 119861129461846) (lf 46732801122323) (lf 46732801122323)) (lf 11363464596172608667668) (lf 1745091) (lf 3350935)) (node (lf 1286173) (lf 11584825526706189451290) (lf 139103053766813) (lf 3506485)) (node (lf 10773132750418941878306) (lf 4228259873) (lf 1117024664621220008) (lf 3506533)) (node (lf 1417261) (lf 8560262142083443753096) (lf 1657386792527724592) (lf 102265856147496))) (node (node (node (lf 47830433718291) (lf 2064508) (lf 47830433718291) (lf 47830433718291)) (lf 105015777091735) (lf 990910679573102740) (lf 3162383)) (node (lf 14832607389) (lf 68723570860077) (lf 12913148743045081579550) (lf 3440961)) (node (lf 10846928735012546469922) (lf 4899512387) (lf 62129722712109) (lf 3457393)) (node (lf 12684992677) (lf 5436448843) (lf 25233924152) (lf 117659824472116))))) (node (node (node (node (node (lf 548899) (lf 131953475846196) (lf 548899) (lf 548899)) (lf 4228259887) (lf 6241787981) (lf 136904835801273)) (node (node (lf 47832447049751) (lf 138553901154406) (lf 47832447049751) (lf 47832447049751)) (lf 101167352037526) (lf 1540282755446259734) (lf 3326223)) (node (lf 6375612447) (lf 8389107741) (lf 140202699579599) (lf 3227973)) (node (lf 100617059377319) (lf 5704884293) (lf 68726792478765) (lf 3473779))) (node (node (node (lf 630829) (lf 109963645616186) (lf 630829) (lf 630829)) (lf 62125695688745) (lf 1695823) (lf 140754468831420)) (node (lf 10330428900450345598984) (lf 8120639541) (lf 1117012018962530456) (lf 3178785)) (node (lf 14966841503) (lf 4228341791) (lf 6644342821) (lf 3342673)) (node (lf 92919941079177) (lf 12027736546106405347394) (lf 1135039063399415980) (lf 3441021))) (node (node (node (lf 3422773267) (lf 138551887888456) (lf 3422773267) (lf 3422773267)) (lf 3959840803) (lf 62127843434569) (lf 141304224751857)) (node (lf 10404224882845128286226) (lf 136901614280857) (lf 51133398294605) (lf 3244331)) (node (lf 11208532131) (lf 140200551866551) (lf 132506789404873) (lf 3277149)) (node (lf 10994736874783114616866) (lf 119311039013063) (lf 17114652879) (lf 117657945423896))) (node (node (node (lf 10182981059645553156114) (lf 136353804124246) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 103366442524820) (lf 1794243) (lf 3547567)) (node (lf 6241394717) (lf 105015911211163) (lf 1135028616763703452) (lf 3473719)) (node (lf 94569275629730) (lf 1441184869865881632) (lf 13355929156955920744490) (lf 3457383)) (node (lf 3288703013) (lf 12175256455500821782594) (lf 16175177937) (lf 1376296)))) (node (node (node (node (lf 1597603) (lf 102266795671606) (lf 1597603) (lf 1597603)) (lf 11142112670088899674150) (lf 7315628109) (lf 136904768684216)) (node (node (lf 118209782161559) (lf 138554169589866) (lf 118209782161559) (lf 118209782161559)) (lf 3825655861) (lf 122610110881991) (lf 3277077)) (node (lf 6375596055) (lf 103916399665309) (lf 1144036915530088606) (lf 3408201)) (node (lf 819750800968704162) (lf 112163609419970) (lf 68727060930637) (lf 3375481))) (node (node (node (lf 1679533) (lf 126456320278586) (lf 1679533) (lf 1679533)) (lf 7583703081) (lf 6375989323) (lf 2089087)) (node (lf 119307280490633) (lf 3825541145) (lf 52233044189211) (lf 3326245)) (node (lf 2214830105) (lf 8523341879) (lf 195719646969892) (lf 3473749)) (node (lf 128105521160357) (lf 127007486189767) (lf 16175161551) (lf 3383707))) (node (node (node (lf 1220755) (lf 1736788) (lf 1220755) (lf 1220755)) (lf 31339638579237) (lf 114912858317001) (lf 3162371)) (node (lf 120409073885339) (lf 1116994424628641944) (lf 68725718605853) (lf 3244337)) (node (lf 1351717) (lf 140200551833759) (lf 136905372803273) (lf 3318163)) (node (lf 102816082649251) (lf 128106595131529) (lf 1080992568866095278) (lf 128653061865496))) (node (node (node (lf 99516339658901) (lf 126458467762266) (lf 99516339658901) (lf 99516339658901)) (lf 34638441930791) (lf 51132995510293) (lf 3227913)) (node (lf 10537361557) (lf 104466155389082) (lf 52232909938767) (lf 3391803)) (node (lf 30239321546787) (lf 6644392003) (lf 15906726059) (lf 3391851)) (node (lf 11879686315) (lf 129206375243971) (lf 9445818463007429755056) (lf 136350717116456)))) (node (node (node (node (lf 145138219417609) (lf 119858981978166) (lf 145138219417609) (lf 145138219417609)) (lf 11745452199) (lf 15906480331) (lf 208915598770236)) (node (node (lf 819742003801809042) (lf 139654083887216) (lf 819742003801809042) (lf 819742003801809042)) (lf 3825655849) (lf 136903762043081) (lf 3424537)) (node (lf 10805829783) (lf 139100905971885) (lf 876643) (lf 3195211)) (node (lf 1384489) (lf 47833655337027) (lf 139104396091627) (lf 3473785))) (node (node (node (lf 1433759) (lf 138550948364346) (lf 1433759) (lf 1433759)) (lf 131953275027628) (lf 14966989007) (lf 210015244501054)) (node (lf 7969822190145161576584) (lf 101717107974313) (lf 1558296054712582170) (lf 3309863)) (node (lf 10805805208) (lf 34638576148511) (lf 196819494387750) (lf 3408215)) (node (lf 8560118005452542083208) (lf 1035945575865442498) (lf 16175128751) (lf 3506559))) (node (node (node (lf 1220629) (lf 136353669906516) (lf 1220629) (lf 1220629)) (lf 11363464596172608782372) (lf 131955422773448) (lf 3227907)) (node (lf 837756402579759250) (lf 94902964506261946789871642) (lf 12839492372788972978204) (lf 3391797)) (node (lf 3020234789) (lf 1144019321196232862) (lf 1117024664621465800) (lf 3391845)) (node (lf 837765199746654370) (lf 8560226109437932765320) (lf 1974385) (lf 139648178307096))) (node (node (node (lf 954848893111279762) (lf 1917034) (lf 954848893111279762) (lf 954848893111279762)) (lf 11437233557518980268054) (lf 1531274456545656852) (lf 3260685)) (node (lf 12684894365) (lf 4094124061) (lf 69825364451359) (lf 3350935)) (node (lf 56628540153895) (lf 1630403) (lf 1941613) (lf 3375473)) (node (lf 11879686309) (lf 1053955576194228418) (lf 3080313) (lf 102266661453876)))) (node (node (node (node (lf 11275534473) (lf 131953610063926) (lf 11275534473) (lf 11275534473)) (lf 1433767) (lf 14832738501) (lf 141304224653501)) (node (lf 1253401) (lf 66524279136297) (lf 119311307448473) (lf 3277083)) (node (lf 12819095707) (lf 1135011022027194524) (lf 6913024067) (lf 3178833)) (node (lf 10920724719606218145828) (lf 56630687899719) (lf 139104127639725) (lf 3219847))) (node (node (node (lf 1543675923) (lf 1638472) (lf 1543675923) (lf 1543675923)) (lf 3557187603) (lf 14966972615) (lf 140754602934462)) (node (lf 50031738724379) (lf 136901614297257) (lf 14967070875) (lf 3457321)) (node (lf 3422855203) (lf 69823216672799) (lf 128108608413863) (lf 3539287)) (node (lf 58827831877675) (lf 44535120437257) (lf 15772475599) (lf 100065759117336))) (node (node (node (lf 46731190542357) (lf 1753174) (lf 46731190542357) (lf 46731190542357)) (lf 103916265447589) (lf 1745043) (lf 3416479)) (node (lf 1946378261) (lf 11584834533905444192282) (lf 139103053717709) (lf 3522869)) (node (lf 95119098552483) (lf 1441185969646010416) (lf 1925227) (lf 3539301)) (node (lf 3288703019) (lf 1663051) (lf 202317723467824) (lf 109962437656616))) (node (node (node (lf 30238650343447) (lf 2080894) (lf 30238650343447) (lf 30238650343447)) (lf 101717107859607) (lf 1761367) (lf 3211535)) (node (lf 1302559) (lf 4094074925) (lf 12913288357382577569822) (lf 3522881)) (node (lf 10847144907794660253730) (lf 5167947843) (lf 8389501035) (lf 3482023)) (node (lf 15906218149) (lf 5167996997) (lf 25233924152) (lf 119858847760436))))) (node (node (node (node (node (lf 141841429446674) (lf 136351522422836) (lf 141841429446674) (lf 141841429446674)) (lf 3154468903) (lf 7315529805) (lf 140754200363224)) (node (node (lf 10256632915856673923090) (lf 139653412798566) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 855785096552431766) (lf 14967054551) (lf 3490067)) (node (lf 2080595991) (lf 68723570810925) (lf 140202699579551) (lf 3342661)) (node (lf 127005875314855) (lf 11953868503918762827842) (lf 8389533805) (lf 3506547))) (node (node (node (lf 147339658756124) (lf 116560715481146) (lf 147339658756124) (lf 147339658756124)) (lf 7583703087) (lf 5436465223) (lf 140754468700348)) (node (lf 10330428900450345582600) (lf 31339638497305) (lf 1117012018962432152) (lf 3178789)) (node (lf 8191210140627843104918) (lf 8523341883) (lf 7315431461) (lf 3375445)) (node (lf 128105521160359) (lf 12027736550504854511682) (lf 1080994218401956012) (lf 3473789))) (node (node (node (lf 10109040946669330530323) (lf 139651399532616) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 3959840787) (lf 62127843418185) (lf 141304291885296)) (node (lf 10404368998033204142098) (lf 136901614182553) (lf 68725718605909) (lf 3260715)) (node (lf 11476967587) (lf 140200551866543) (lf 136904835915977) (lf 3342685)) (node (lf 102815948431523) (lf 128106595147913) (lf 17114652847) (lf 119856968712216))) (node (node (node (lf 99516071190675) (lf 138552827412566) (lf 99516071190675) (lf 99516071190675)) (lf 101167217803412) (lf 1794195) (lf 3383707)) (node (lf 4093878293) (lf 104466222637226) (lf 1135028616763637916) (lf 3506487)) (node (lf 98967590576290) (lf 1597507) (lf 1630362445917274154) (lf 3506535)) (node (lf 4094042157) (lf 12175328513094859710530) (lf 16175177905) (lf 126455112319016)))) (node (node (node (node (lf 13020446866) (lf 109963377180726) (lf 13020446866) (lf 13020446866)) (lf 11879702699) (lf 14027432139) (lf 1153058409375531192)) (node (node (lf 100615985488019) (lf 139653681234026) (lf 100615985488019) (lf 100615985488019)) (lf 31339772813353) (lf 14967038103) (lf 3211543)) (node (lf 6375858207) (lf 139100906021045) (lf 1144036915530023070) (lf 3424585)) (node (lf 1035923583082487970) (lf 116561655931074) (lf 68727060930605) (lf 3408249))) (node (node (node (lf 13691617436) (lf 128655343566906) (lf 13691617436) (lf 13691617436)) (lf 11216124826914795126824) (lf 6375989319) (lf 25636626526)) (node (lf 6789122479188201341064) (lf 8120639529) (lf 52232909840411) (lf 3162407)) (node (lf 1297054836638056472) (lf 8523341871) (lf 195720318058532) (lf 3490133)) (node (lf 6789194545579406164104) (lf 127008023060679) (lf 16175161519) (lf 3408255))) (node (node (node (lf 10403111059) (lf 126458065109076) (lf 10403111059) (lf 10403111059)) (lf 33538661834789) (lf 132505178579145) (lf 3187075)) (node (lf 120407194820755) (lf 1116994424494424216) (lf 68725718556749) (lf 3309873)) (node (lf 2751766563) (lf 860289795624386718) (lf 136905372803241) (lf 3342687)) (node (lf 129204361715875) (lf 119311039013001) (lf 1144046262452601006) (lf 131951596797976))) (node (node (node (lf 117110136316053) (lf 131956025983066) (lf 117110136316053) (lf 117110136316053)) (lf 30239992635415) (lf 186923151433796) (lf 3178765)) (node (lf 12684861595) (lf 1548349) (lf 69825364451415) (lf 3440955)) (node (lf 56627600613411) (lf 13624713411) (lf 130307900137643) (lf 3441003)) (node (lf 11611234469) (lf 129207314784459) (lf 811059) (lf 138549740404776)))) (node (node (node (node (lf 145140366901257) (lf 1490998) (lf 145140366901257) (lf 145140366901257)) (lf 12819226795) (lf 14027432133) (lf 208915598639164)) (node (node (lf 963857191877664914) (lf 138555109113976) (lf 963857191877664914) (lf 963857191877664914)) (lf 3825655833) (lf 119311441666201) (lf 3490073)) (node (lf 12819112095) (lf 139100905971869) (lf 811075) (lf 3244363)) (node (lf 26940786663461) (lf 56629748359235) (lf 132507057873101) (lf 3506553))) (node (node (node (lf 1695903) (lf 139650460008506) (lf 1695903) (lf 1695903)) (lf 3691421747) (lf 1712335) (lf 210015244501054)) (node (lf 7969822190145161560200) (lf 101717107974297) (lf 1558297154224209946) (lf 3375401)) (node (lf 1335331) (lf 69823216705591) (lf 1612345298024710182) (lf 3424599)) (node (lf 8560118009301034123400) (lf 1646665) (lf 17114734799) (lf 3539327))) (node (node (node (lf 29138736029715) (lf 138552693194836) (lf 29138736029715) (lf 29138736029715)) (lf 11363464596172608782356) (lf 1761493) (lf 3293443)) (node (lf 981871590655615122) (lf 11584834534455804051498) (lf 139103053766869) (lf 3424565)) (node (lf 3557105701) (lf 1144019320927797406) (lf 1117024664621465768) (lf 3424613)) (node (lf 1053937981860438178) (lf 8560262138234951729288) (lf 202317723697232) (lf 98967321215016))) (node (node (node (lf 954862087519248530) (lf 1966192) (lf 954862087519248530) (lf 954862087519248530)) (lf 11437260579666835849238) (lf 14564368533) (lf 3293453)) (node (lf 12684861589) (lf 8389107771) (lf 69825364418639) (lf 3375425)) (node (lf 56628540137507) (lf 1663171) (lf 7584194667) (lf 3408241)) (node (lf 12685025453) (lf 1053962173398212802) (lf 25233924152) (lf 109963242962996)))) (node (node (node (node (lf 13423018121) (lf 136351656640566) (lf 13423018121) (lf 13423018121)) (lf 1564847) (lf 15906480325) (lf 141304224522429)) (node (lf 18143619751945) (lf 66524279136281) (lf 136903762026649) (lf 3408159)) (node (lf 14966579355) (lf 1564735) (lf 6913024035) (lf 3211601)) (node (lf 10920724715757726105608) (lf 56630687883331) (lf 139104396091597) (lf 3375485))) (node (node (node (lf 1812111379) (lf 126457259802696) (lf 1812111379) (lf 1812111379)) (lf 3959873587) (lf 1695943) (lf 141304359002361)) (node (lf 50029859659795) (lf 136901614297241) (lf 14698504347) (lf 3522857)) (node (lf 2886000675) (lf 96114251522628260181950494) (lf 15503777959) (lf 3359067)) (node (lf 58827831894059) (lf 1477220814650114056) (lf 15772475567) (lf 102264782405656))) (node (node (node (lf 46732801155093) (lf 126458199326806) (lf 46732801155093) (lf 46732801155093)) (lf 103916265447573) (lf 1794263) (lf 3449251)) (node (lf 6241361947) (lf 105016045559979) (lf 139103053717661) (lf 3359031)) (node (lf 99517145063587) (lf 1441185969646010400) (lf 59930565173291) (lf 3359079)) (node (lf 3020251173) (lf 58829979623499) (lf 1657386792527724592) (lf 116559507521576))) (node (node (node (lf 47830836387863) (lf 128658296356966) (lf 47830836387863) (lf 47830836387863)) (lf 105015642742935) (lf 188022797295686) (lf 3244303)) (node (lf 2214846491) (lf 4094074909) (lf 140202699612375) (lf 3547567)) (node (lf 10847144912193109418018) (lf 5704818755) (lf 7315742797) (lf 3359091)) (node (lf 15906349229) (lf 6241755211) (lf 141303956185305) (lf 1474612))))) (node (node (node (node (node (lf 1335443) (lf 138550545711156) (lf 1335443) (lf 1335443)) (lf 4228243499) (lf 6241755205) (lf 140754200363192)) (node (node (lf 100615985504407) (lf 131957099724906) (lf 100615985504407) (lf 100615985504407)) (lf 104465886920854) (lf 14564384967) (lf 3178773)) (node (lf 6375596059) (lf 68723570810909) (lf 1144036915530088654) (lf 3162439)) (node (lf 100617059360931) (lf 112713432342723) (lf 7584194637) (lf 3539315))) (node (node (node (lf 1417373) (lf 117660227125306) (lf 1417373) (lf 1417373)) (lf 62125695672361) (lf 6376005711) (lf 1153060608667254972)) (node (lf 119307280507029) (lf 66524279119913) (lf 1794139) (lf 3227941)) (node (lf 2214846493) (lf 4228309039) (lf 195720318304324) (lf 3391829)) (node (lf 128104447402121) (lf 113812943986883) (lf 16175161575) (lf 3539325))) (node (node (node (lf 10134659219) (lf 117661971955796) (lf 10134659219) (lf 10134659219)) (lf 92484965266054652776169490) (lf 1513254010252525640) (lf 141304291852528)) (node (lf 102815008792731) (lf 833265998702641304) (lf 51133398294557) (lf 3309867)) (node (lf 11476983971) (lf 140200551866527) (lf 136904835915945) (lf 3162463)) (node (lf 129204227498147) (lf 128107668906181) (lf 1144046262452797646) (lf 1245208))) (node (node (node (lf 99516339626131) (lf 139652339056726) (lf 99516339626131) (lf 99516339626131)) (lf 103366241058964) (lf 981902380739608722) (lf 3178761)) (node (lf 6241361941) (lf 104466222637210) (lf 1135028616360984732) (lf 3522871)) (node (lf 98967590600869) (lf 4765294659) (lf 1630361895557480490) (lf 3539303)) (node (lf 4094009381) (lf 120410416455883) (lf 17248952553) (lf 128654135607336)))) (node (node (node (node (lf 1122313) (lf 116560447045686) (lf 1122313) (lf 1122313)) (lf 12819243183) (lf 13758980293) (lf 2072701)) (node (node (lf 118209782145171) (lf 136355548954736) (lf 118209782145171) (lf 118209782145171)) (lf 31339772813337) (lf 999917878962077846) (lf 3375385)) (node (lf 86441664369572614550798358) (lf 139100906021037) (lf 1144036915261587614) (lf 3457353)) (node (lf 1035927981531660455) (lf 116561924366530) (lf 8389501005) (lf 3424633))) (node (node (node (lf 647199) (lf 131953878499386) (lf 647199) (lf 647199)) (lf 132503030833321) (lf 14027448523) (lf 25636626494)) (node (lf 7969714099905612644488) (lf 8120639513) (lf 1558297154291458122) (lf 3211559)) (node (lf 10805821596) (lf 8523341855) (lf 1892455) (lf 3539285)) (node (lf 8560118009301034123428) (lf 963883583378350274) (lf 17114734823) (lf 3441023))) (node (node (node (lf 1237139) (lf 128657088397396) (lf 1237139) (lf 1237139)) (lf 33538661834773) (lf 114912791199944) (lf 3195139)) (node (lf 120409073901723) (lf 1531963) (lf 68725718556701) (lf 3195187)) (node (lf 3557072931) (lf 1144019321196298414) (lf 132506789159081) (lf 3514795)) (node (lf 129205167055019) (lf 8560262142083443769540) (lf 1144046262184165550) (lf 136349643374616))) (node (node (node (lf 117110136348821) (lf 138553095848026) (lf 117110136348821) (lf 117110136348821)) (lf 11437260579666835947558) (lf 186923151433748) (lf 3195149)) (node (lf 14832345243) (lf 4094124085) (lf 52232909938719) (lf 3522875)) (node (lf 30239724216359) (lf 1614019) (lf 15772246187) (lf 3457387)) (node (lf 12684992683) (lf 129207314800843) (lf 24831082546) (lf 139649252048936)))) (node (node (node (node (lf 145140367032329) (lf 126456051843126) (lf 145140367032329) (lf 145140367032329)) (lf 1433771) (lf 14832771277) (lf 1711436585126035516)) (node (node (lf 963870386017198226) (lf 139654620758136) (lf 963870386017198226) (lf 963870386017198226)) (lf 8120639543) (lf 136903762043033) (lf 3522841)) (node (lf 14966595743) (lf 851282596235411612) (lf 811043) (lf 3293515)) (node (lf 22542605918217) (lf 47834058006599) (lf 132507057873069) (lf 3539321))) (node (node (node (lf 1695919) (lf 116561655005256) (lf 1695919) (lf 1695919)) (lf 3959857203) (lf 13893198023) (lf 17249067231)) (node (lf 1269787) (lf 136901614297269) (lf 14832853195) (lf 3408169)) (node (lf 2617548835) (lf 69823216705583) (lf 15638257863) (lf 3473751)) (node (lf 8560118009301034107016) (lf 44535120453701) (lf 17114734767) (lf 92369177608216))) (node (node (node (lf 46730922074131) (lf 139652204838996) (lf 46730922074131) (lf 46730922074131)) (lf 11363446580124630417428) (lf 1794261) (lf 3326211)) (node (lf 981886983818403986) (lf 11584834534455804051482) (lf 139103053766861) (lf 3473717)) (node (lf 3557138469) (lf 4228358193) (lf 1080992019110232232) (lf 3457381)) (node (lf 1053944579064430763) (lf 8560262142083443769480) (lf 202317723697200) (lf 100066832859176))) (node (node (node (lf 1237015) (lf 2031736) (lf 1237015) (lf 1237015)) (lf 105015777091751) (lf 14832803989) (lf 3326221)) (node (lf 14832345237) (lf 68723570860085) (lf 69825364418591) (lf 3408193)) (node (lf 56628540203047) (lf 1613893) (lf 68727060930667) (lf 3441009)) (node (lf 15906250925) (lf 1679437) (lf 25233924152) (lf 116560312827956)))) (node (node (node (node (lf 13423149193) (lf 138550679928886) (lf 13423149193) (lf 13423149193)) (lf 1450033) (lf 15906611405) (lf 139104127525053)) (node (lf 10330428900450345598996) (lf 3825639465) (lf 136903761928345) (lf 3490079)) (node (lf 12819095703) (lf 4228341815) (lf 7315677253) (lf 3244369)) (node (lf 10920724719606218145800) (lf 56630687948871) (lf 139104396091565) (lf 3391869))) (node (node (node (lf 3422724115) (lf 128656283091016) (lf 3422724115) (lf 3422724115)) (lf 3691405347) (lf 1827023) (lf 141304359002353)) (node (lf 50031738740763) (lf 101716973658265) (lf 999920078253801626) (lf 3162411)) (node (lf 3422871587) (lf 105015911309487) (lf 127558852591782) (lf 3391835)) (node (lf 58827831861283) (lf 1477224663142154248) (lf 17114685647) (lf 109961363914776))) (node (node (node (lf 46732801187861) (lf 128657222615126) (lf 46732801187861) (lf 46732801187861)) (lf 103915996881045) (lf 1761475) (lf 3482023)) (node (lf 2214830101) (lf 105016045559963) (lf 1135028616763703500) (lf 3408183)) (node (lf 99517413499043) (lf 1441185969645944864) (lf 1630362445917470794) (lf 3408231)) (node (lf 4094009387) (lf 58829979639883) (lf 16175177961) (lf 117659019165736))) (node (node (node (lf 47832447000599) (lf 131956831289446) (lf 47832447000599) (lf 47832447000599)) (lf 104465954168998) (lf 188022797295638) (lf 3260687)) (node (lf 2214846487) (lf 8389107765) (lf 140202699612367) (lf 3178821)) (node (lf 100616656707747) (lf 5167980613) (lf 7315742765) (lf 3391859)) (node (lf 3288719403) (lf 7315497035) (lf 141303956185273) (lf 126455917625396))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x226e14b82a30fe1 0x99244ec2ad0fad 0x60429f489f82ba 0x117c230800c9143) (w 0x1df43d5878a9147 0x1e8a452c5ef0bea 0x22a630888a78cba 0x19ea455c67b0061)) (q (w 0x14018864f0f36 0x22be0ba8177115b 0x184a458c3811075 0x22d62c288b385fe) (w 0xb245bc3350c5d 0x1c6a45cc59b0b32 0x22f638888bb8f32 0x22fe332878b0be5))) (q (q (w 0x22ec33c48c18e62 0x230e0a585289177 0x1e2c462c7ab0db9 0x192c3cc866c918f) (w 0x232e00288c9804a 0x192c00248cd80be 0x233e32680590c97 0x19be01286510cdd)) (q (w 0x52c0a4467b8cf6 0x234e18888b891a3 0x232246ac4d70059 0x1c92464c00502ae) (w 0x1c9c23748d78cca 0x1b4c12a48d98cb6 0x13fc01c48db8cb6 0x22c442548dd8a02)))) (q (q (q (w 0x235e46b873091bf 0x9c2470c17304dd 0x197c3ab48e380fe 0x11ba473c52711cb) (w 0x1dec3b148e980a6 0x14cc476c6e311d7 0x1743fe48ef84de 0x20445748f18f8e)) (q (w 0x1e843c648f38106 0x158a47bc75311eb 0xd1401c45638aea 0x1eac35a48f9868e) (w 0x23f60cd875d11f7 0x52247fc1cb05d5 0x144c2b3490182d2 0x241610e80389207))) (q (q (w 0x1e743b4c7ab0ed1 0x15ec459855f120f 0x15ec2af49098a26 0x52c133490b8a26) (w 0x6042a3853e921b 0x144c2ba8560921f 0x171421e80389223 0x245621e89049227)) (q (w 0x1248bc1ff0381 0x1946328864f0a2a 0x1394208841f0ae1 0x1444294491981f2) (w 0x24761c0852a9237 0x94a48fc7ab0eb9 0x1b12490c23705ee 0x14fa362c69b0ee2))))) (q (q (q (q (w 0xa0a491c3ad0a8a 0x23d43694925856e 0xe7c23e48f58bf2 0x1e24384492789d6) (w 0x24a61d6853e8e13 0x1cd4495c7910f5d 0x24be1cf8530925b 0x24c6332878b0bf5)) (q (w 0x1ac2374c6650dd1 0x144429546b18f12 0x1e3432d87531267 0x1e443bb49358bf2) (w 0x23dc2fc49378f1e 0x24ee3d587a89273 0x24fe317893d8f16 0x239436b49418bf6))) (q (q (w 0x2516160860a9287 0x1c2c4a3c7a10e4d 0x252e3a786d89293 0x1dec395494d8e5a) (w 0x2546238894f8eae 0xa0a330c6610e59 0x24f42fb49538566 0x25562db8038927b)) (q (w 0x1e342fb49578a0a 0x1b6a4acc7270cb6 0x23d412946db8cc6 0x257632d875e92b7) (w 0x18124afc8c50da1 0x23ec3d449618926 0x2596248860892c7 0x1e7a4b3c4910c15)))) (q (q (q (w 0x25ae3c689698f42 0x1df24b6c5fb0c2a 0x17bc4b7c6d10f56 0x1aee32f86ba92e3) (w 0xa024b9c2f50c29 0x23ac2994975856e 0x1dcc2eb49778f26 0xb9a4bcc7a90cca)) (q (w 0x1ea4318497b861a 0x246a4bec6d10cca 0x15444a2497f8b0a 0x19743c785f49303) (w 0x261632e878e9307 0x1bd636e87ab0de9 0x18ba4c3c54b0c09 0x1d3c34a49899256))) (q (q (w 0x262e46286b48d2b 0x1d4a4c6c59f0059 0x24f4316498f8f42 0x1b4e3d086d2927b) (w 0xadc30449918dee 0x26562a086049327 0x254a4abc9570c75 0x22fc3d44953830a)) (q (w 0xb9a4ccc62f132f 0x1444299499b8686 0x267e2888534933b 0x1ca24d0c5110a61) (w 0x229c36a49a3914e 0x26362ce898c934b 0x1ea433287510a55 0x8641a949a78c5e)))))) (q (q (q (q (q (w 0x24ec3a849a98246 0x1ae63c886b89357 0x182a35ec6630d79 0xbdc16b49ad856e) (w 0xc432c8682935f 0x1d1a341c74d0cb3 0x167401647478f32 0x26ce213862c9363)) (q (w 0x26d617a85850c25 0x14644dbc39b0a61 0xc5418989b09373 0x26ee48f87509363) (w 0x1cc24dec22b0341 0x1e4439a49bf8f56 0x2706496847c8e6b 0x1d424e1c32b0c61))) (q (q (w 0x1e8c45a49c58f56 0x272649d879c938f 0x1d5c29549cb8c22 0x181a32fc72b0cbe) (w 0xb0c30449cd8586 0x2746195862e939f 0xa0a4e9c9470f19 0x1dec38749d58312)) (q (w 0x275e4c285f28e1f 0x276632d878d0be5 0xa0a4edc4710e4e 0x23dc2f949dd82fe) (w 0x278615185f693bf 0x278e332877d0bdd 0x279e30b89e58f3a 0xe3a46ac4d911a9)))) (q (q (q (w 0x124c42d49e98836 0x62a4f6c83b13d7 0x6d24f7c53f0b66 0x13744c649f1830a) (w 0x9924f9c6250c46 0xe3a13dc14304f6 0x1c424fac36d081e 0x250c29447118f32)) (q (w 0xf841ee88ca93ef 0x12bc4fcc0bb0182 0x27ee0dd81bf0962 0x27f6293894f08d9) (w 0x27643cf49ff8702 0x2806454875493b3 0x17412a4a038a4e 0x281e17f8614940b))) (q (q (w 0x11f2504c57b0c21 0x19343254a0b8736 0x196c3cf88b28c97 0x28361bb83d28c9b) (w 0x149a507c9510a4d 0x1742374a118702 0x1e3e454878e9427 0x9250ac2a90bed)) (q (w 0xbbc129466d8cda 0x22ba50bc2a3046e 0x22fc3ae48af80aa 0x286602e8470917f) (w 0x159c2b083ff07c5 0x287611a82709437 0x120250fc0570141 0x78c1ad4a2180fe))))) (q (q (q (q (w 0x19ec0184a2383ce 0x193e3cd864e8cf7 0x282512c0050d5e 0x15d42934a278772) (w 0x1ebc3174a298a26 0x28b64c486e09457 0x28c61958a2f84de 0x982519c63d0c41)) (q (w 0x8f42f74a3585da 0x28e62bd8612946f 0x28ee2a086430c0d 0x144c2be83830a4d) (w 0x28fe0b98534947b 0x1fc520c31f04e1 0x29161bf85269487 0x1d52523c2b704c1))) (q (q (w 0x6542eb48a7914e 0x292e11e82709493 0x14a2526c8a71471 0x293e3d1865d0eaa) (w 0x1bea528c7510a51 0xe044a846638cc6 0xabc2fc46fb9422 0x295631f862094a7)) (q (w 0x14a252bc63f0c45 0x1d4c2944a598a26 0x1d4e2fb878d0cb6 0x14a252dc1890a7d) (w 0xb0430349df93be 0x297e15d828294bb 0x1b42530c46501a5 0x13043104a63937e)))) (q (q (q (w 0x299e176825294cb 0x175a534c38108d9 0x298c12a4a6b8456 0x1994398847e94c7) (w 0x11fa398c72500fe 0x25642374a6d80fe 0x29c64df878a94df 0x1852539c22b033d)) (q (w 0x235c2364a7585da 0x29de1cd838108fa 0x29e639987a10efd 0x29ee39c874f0dc9) (w 0x14ca53ec2ef05ad 0x270a53fc51102ea 0x29ba332c6650f52 0x250c48e4a8180ba))) (q (q (w 0x1d82541c15504a6 0x2a1e3d78a858f22 0x1ebc370c7910dc1 0x2a2619589c304de) (w 0x14cc4aec95d0efd 0x2a360b985ef1517 0x182a547c1730a65 0x247c3924a918926)) (q (w 0x196c3938a689527 0x19743d7862c8e4f 0x265c316465d8ec2 0x2a5e24b89ce952b) (w 0x246a36ec9c50db9 0x1b416549c582aa 0x1d7429942c98592 0xbb42b986229533))))))) (q (q (q (q (q (q (w 0x2a7605b84b09537 0x14c254fc23504a5 0x5541294aa18a32 0x2a9615e80b29547) (w 0x17d24c1c9830f45 0x27243164aa78f1e 0x2aae4e486149553 0x1ea4556c7ab0ee5)) (q (w 0x94a557c5d50f53 0x1e72558c7a70db6 0x16143c74ab3923e 0x1df255bc5f5156b) (w 0x23ee2f7819d11f6 0x196e32d879f0c21 0x158255cc2f70c29 0x15dc3084abb920e))) (q (q (w 0x1dec3b18530957b 0x2b0623e8737157f 0x2ad42f94ac38736 0x19f633e8030956b) (w 0x2b1613888f304dd 0x1e32563c2ed0c45 0x119a393c5f30e4e 0x9c2233c0070016)) (q (w 0xa54536832b14f6 0x27043164ac980fe 0x2962566c39b1597 0xe6c4d04acf8aea) (w 0x2b4e192862e95a3 0x252e396894b04a9 0x274e2f989d308d9 0x9fa3bcc77b0ef1)))) (q (q (q (w 0x2a1c3184ad5863a 0x1e0256cc9a115af 0x24ae2f7862d1256 0x1cda498c9310eb9) (w 0x16145084adb91d6 0x16142ea4add8a22 0xcac14b894095bf 0x1b9e37e86e695c3)) (q (w 0x1ec2386c7910e19 0x1e443494abf957e 0x1d3c3d9862c8d27 0x1e443aa4ae38e72) (w 0x22a645487288eab 0x2b9e1c08ae588da 0x2b9a394c7910e51 0x8ac2ee4ae78b0a))) (q (q (w 0x2bae2c4852895d3 0x11b2576c14b1235 0x190444a465f8cbe 0x29e423e4aef8c7e) (w 0x26ec2934af18bde 0xdb41f949bb8a62 0x2bd64a1825295e7 0x208c57bc2370bdd)) (q (w 0x239e473878295f3 0x19ea33cc7990cf1 0x249c1ee81bb037a 0x1dbc399855f0ac2) (w 0x1e0c3bf877b0f42 0x234448d4afb8bde 0x1d8c2998169001a 0x23463c1877b0eae))))) (q (q (q (q (w 0x23464688af71051 0xe6c2f7895d0a61 0xc440eb88d092bb 0x23460fe8573131a) (w 0x29e651b8a7914d9 0x116422d88d110e1 0x16bc2d48a550b6e 0x1444289887c91a3)) (q (w 0x16bc2d488d115ef 0x12fc1ba83f291a3 0x212257fc8dd15fb 0x209411b8aff15f6) (w 0x263406c831101da 0x295407d85730b3a 0x2344427884d0072 0x16a457b85b70b6a))) (q (q (w 0xe6445748498b5e 0x14c4299825506f2 0x1d5c3b186d10a4e 0x1e0c3be877b0f56) (w 0x8dc468ca37115f 0x209440787c1106e 0xd2c14484970926 0x18ec30386050622)) (q (w 0x14142b985df131a 0x213401c8a5501f6 0x16dc2da884710a6 0x16bc2d48af705da) (w 0x2bfe22a886295f7 0x2bd60aa8af51389 0x1f7c15d88d11021 0x15cc57b82ed15ea)))) (q (q (q (w 0x1f0c2d486070512 0x3ec24c8839093a 0xc4441382370072 0x177c3028491131a) (w 0x212457d8a5515fe 0x16bc2da85b715de 0x2bfc302849110ba 0x212457d8a550bbe)) (q (w 0x2a62424caef0b5e 0x1edc00e81b102d2 0x954129805d0296 0x1d5c3d5877b0dae) (w 0xe0454185270ea2 0x16a457b82ed13da 0x18142f285730b5e 0x29542ef86070512))) (q (q (w 0x141431d45e58c7e 0x2a6601c834b11a3 0x23e44684aef9016 0x2bbe57788d18072) (w 0x2bee22784170c41 0xe04473c8e70bdd 0x2bdc3ed87dd15ff 0x2134541883c9603)) (q (w 0x2bdc580829f15ea 0x8dc11a880a9607 0x2c1e1a48038960b 0x21c257dc5e315f5) (w 0x9522f2c5af0bca 0x1794424496f92de 0x2bba2f2c5f10c1e 0x1792424c237046a)))))) (q (q (q (q (q (w 0x29542ef8605092e 0x16d42db884908f6 0xe0432f45e58c82 0xc5a584c15515df) (w 0x2c2e2f280f90492 0x2c2c015845509c1 0x179622e85e501f2 0x208a4c3c493130d)) (q (w 0x1cac177882514d2 0x55429487570ef6 0x1d5e57b8b011606 0x179452b85df0c09) (w 0xe2580c641130e 0x1d5a581c5050a06 0x16bc2db85b51092 0x164c2b986250982))) (q (q (w 0x19044c385e514ae 0x2be23abcb010922 0x1efc177805d12de 0x2c144fe83811046) (w 0x22bc2f7484995ee 0x213440787c105de 0x21245828825106e 0x16dc57b803901f6)) (q (w 0x130430382890576 0x1d5c24b86250a9a 0x19044c38b010bca 0x16dc46847578b6a) (w 0x16d432087571093 0x17bc3a787848eaf 0x1792396c46d0e5a 0x1d5c2b98a571092)))) (q (q (q (w 0x17962da8641130e 0x179424888491601 0x16bc2d485b50c82 0x1d5e4a483bc8bcb) (w 0x177c30389b1058d 0x1304424ca550c4a 0x190442448af8c82 0x1eac3be8a369093)) (q (w 0xe043a88823101a 0x99c0a5865f0a52 0x187c2ce84e101ee 0x8c230fcaf70ae6) (w 0x187c52b85eb0626 0x187e3208607058e 0x1df60b98a8b146d 0x20f441187db101a))) (q (q (w 0x5240a5865f0702 0x138401588a303ae 0x187c2ef8a5701f2 0x22bc0c78af715f6) (w 0x11742da85a91092 0x187e32089870b5e 0xaac11e817311dd 0x213440787c10fba)) (q (w 0x23e418e861f104a 0x123c24b84550696 0x19044c3845f0762 0x16a42d78af7023e) (w 0x187e2da80390a0a 0x153430382c10ff9 0x179632085e50c3e 0x187e3d0877f0bdd))))) (q (q (q (q (w 0x16dc2f2477f8dbe 0x17962da864112ae 0x9ba424c54d14b9 0xa4c457c23d063e) (w 0x252628889fe91df 0x1ca4abc2f51059 0x25be132826101ea 0xd4a4c3c6410c09)) (q (w 0xac18b49fd8246 0x109423e49ff8052 0x6ac0d483d8946f 0x137426d802c8353) (w 0x2be61a089149517 0x20ea57dc43d075d 0x2c0605087e30022 0x18ba4c4c9890ec1))) (q (q (w 0x2c362f68b0b957e 0x18c2557caaf116d 0xd3a587c33b09ee 0x16921a7c3510066) (w 0xa1a1a8c029004e 0x1d842994b118312 0x61413f47618f22 0x14b428a83849627)) (q (w 0x1e643834b158a52 0x168401585a28e0f 0x184c4b487748b43 0x1d8c4ce45a38bae) (w 0x21423b1c7930ef6 0x2ab43ae4b178b0a 0x2ab62c285a28ebb 0x2c6610f81690359)))) (q (q (q (w 0xc258dc1d105c9 0x7b417248bb9176 0x1e843cf8612963b 0x2c7e4e486128f3f) (w 0x1f02590c92d14d9 0x127c0594b2380fe 0x51c1724b258032 0x2ca60a28164964f)) (q (w 0x2cae02480eb00e9 0x2cb62a8849f0c19 0x1c02597c575109d 0x73c17247018f36) (w 0x1c0e3c487029663 0x1cca327c64f0009 0x15dc3094b3392d2 0x2cde276847c966b))) (q (q (w 0x19d6012874b0ce9 0xc259cc1f103a9 0x72417246798cf2 0x16542cb802c9677) (w 0x2cf608e82e68b2f 0x1e3259fc0ef05cd 0x1e843b54b418f3e 0x1b563c886d48ed7)) (q (w 0xe4429f4b4384a6 0x2d1e00c80b4968b 0x1dba5a0cb410bed 0xa3c471476f8ef6) (w 0x2d261db85d48ef7 0x18ba5a5c4350bd5 0xac18d4b4d8f52 0x139e07c84e7169f)))))))) (q (q (q (q (q (q (q (w 0x14a25a8c1eb0465 0x2d4e2f6823f02b2 0x2d560ae816103a9 0x245a579c40f15e5) (w 0x7b459441db83b6 0x2c961628b24922f 0x2a02594c2c51659 0x14444dd4a818552)) (q (w 0x2cb62898afe9377 0x12329c6530009 0x195c00246558caa 0x195e3398024800b) (w 0x92338c6710049 0x19fc01840258cee 0xc634080308ce7 0x43a022c6850089))) (q (q (w 0x1a7c08746778d3a 0x43e350810e8cff 0x91a105c6c90415 0x1e0c2f742478d9e) (w 0x1a163c085ee8d03 0x17ba34ec7850bdd 0x1d3c39c45ef8f0e 0x1163a780448d3f)) (q (w 0x1a5a33fc74f0cfd 0x1bf437746978dfa 0x43e37e810e8d43 0x1cf2105c6fd0415) (w 0x1e8437546c98f56 0x1bae3d0873e8d9f 0x1ab2342c7910d09 0x1e6435f46ad8f32)))) (q (q (q (w 0x1b063cd86c08d7f 0x91a377c79b0e25 0x1e2433542478f36 0x1a263c486888cd7) (w 0x194a353c7890d4d 0x1dc432b46538f12 0x19ce3b886728caf 0x1c8237ec74b0e2d)) (q (w 0x1d2c32a47138e96 0xc63a580308cab 0x12355c6f30d55 0x1bcc01240058de6) (w 0x8361068b50804b 0x246a379c23516a5 0x1bd41ad471782a6 0xa4c0b9826f0deb))) (q (q (w 0xd6a390c23d063e 0x2a8a39cc31f0526 0x182a39ec237053e 0x1d2e24c873f8a8a) (w 0x99413181f902c5 0x24823b8c0690e9f 0x2694309478182aa 0x1e0617b85850f02)) (q (w 0x204a3b8c0070ee1 0x1eea3c1c7c500fe 0x1eda3c2c2ab0526 0x1e163c287d7052a) (w 0x2523c3c38907a1 0xd428347898242 0xcc28745078a16 0x1e4621f85cf0a17))))) (q (q (q (q (w 0x221a3ccc3350c61 0x149a3cdc5850af6 0x270c40547a18a26 0x24862bd85268f57) (w 0x1e8444649a595ee 0x2d4e2bd888c96a3 0xc943184b5196a2 0x14ca3d5c7ab16af)) (q (w 0x86c0a44b598a32 0x15ec40c4b5b842e 0xa7414d87b696bb 0x1f5c15887ba853b) (w 0xc7c16b429d853a 0x10ec1eb4b5f905a 0x141401c44338866 0x2d8611e826e8877))) (q (q (w 0x21ec43484ed10b5 0x1cf6177873c96c7 0x2d9615682a30fa9 0x25f6192897d0e79) (w 0x187a5b3c51110b9 0x194c38a4b698a22 0x2db6288884c96d7 0x29925b7c38308d9)) (q (w 0x1b6c39e4a658ae6 0x1eb25b8c2370bde 0x2dd63cc8b738c3e 0x181a5bbc7ad16ad) (w 0x194c34c4b79857a 0x1da44fd856096f7 0x8dc30f4b7d8d92 0x1c86115872096ff)))) (q (q (q (w 0x2e064f1878b13c1 0x2e0e15e849f0c11 0x18125c2c54110e1 0xc7c4104b878a8a) (w 0x2e2e06088ca9713 0x12745c6c2bd0c11 0x2e462a08606971f 0x24aa5c9c49b079d)) (q (w 0xcd4138492b8a32 0x8ac14f835a972b 0x2e6633187b4972f 0x19b25cdc0f909c1) (w 0x8ac2ed4b9d8e22 0x2e860b98b58973f 0x94a5d1c7070dfd 0x22c140415182a2))) (q (q (w 0x2e9e115835a974b 0x2ea60b8816d1159 0x17d25d5c4910c09 0x257c39e4bad96ca) (w 0x2ec62618b6e975f 0x14b25d9c8b90c45 0x15f42b04bb582aa 0x9525dcc513176f)) (q (w 0x127c5c34bbb80be 0x2efe289885e977b 0x31606286c50385 0x14b2362c493170d) (w 0x1645374b878702 0x2f0e28988889783 0x2e32460c8c108fd 0x278c5284b8d892e)))))) (q (q (q (q (q (w 0x5b400a819c94a3 0x24ec317466b8cd6 0x1cf419286d1178b 0x2f2643d8bc78fc6) (w 0x19425e5c4571095 0xe041de46518a2e 0x2f3e02d80a4979b 0x1ff25e8c5131001)) (q (w 0x13d45654bc99792 0x2f4e27a862c9597 0x1a025eac5111505 0x1642374bd791d6) (w 0x2f6e01d847e97b3 0x161448d88a70c25 0x134432b874297bb 0x2f7e5e2879c89a3))) (q (q (w 0x19ba5cecb9d07c9 0x16443094be18b1e 0x2e5611e8b9497c7 0xb525f2c5910e2d) (w 0x78617c861303c2 0x2d8217cc6cf05b1 0x231e0b985f5118e 0x9fa5f3c1731101)) (q (w 0x1bac25a4be9830e 0x12c41fe84b497d7 0x2fbe2de803897db 0x11545b14bf18b76) (w 0x14443424bf388ae 0xc941778b9697eb 0x22c24b8aa4972f 0x1cfe24f873e954b)))) (q (q (q (w 0x4ba5fbc1691339 0x2fe605880b301e2 0x2afe1cc8abf0c59 0x9525fdc9690dbd) (w 0x54c58a4bfd8daa 0x1c06380866f17ff 0x300628e816d0a65 0x1772601c17316c1)) (q (w 0x292448d4c058b0e 0x182a524c99d0b0a 0x161c5da4c078a82 0x233c3364c098706) (w 0x2ec26188ca919f 0x302e25a84af0182 0x111c606c0250e45 0x304628c861e981f))) (q (q (w 0x18ba609c3811451 0x1de42ea4337866e 0x305e4728680982b 0x306651489ab0c59) (w 0x11c260dc71b088d 0x554567494d929a 0x307639a8a0a959f 0x2b3a27cc68309f1)) (q (w 0x2f32341c6d711ca 0x7f418b4bcd8022 0x28161508a04983f 0x1e9a610c22506b5) (w 0x1cd42404c238d42 0x309e278862c984b 0x30a602a823b04a9 0x9ca1c9c3930901))))) (q (q (q (q (w 0x22aa615c2710412 0x24a616c42d021a 0x1d742eb4c2f8232 0x16141048203133a) (w 0x3a40f2866e9863 0x18443098c31185a 0x239449d87a50c5e 0x11141db85270ea2)) (q (w 0x14442c285d50bae 0x30d63378c2c9867 0x79c1bf80e91862 0x149c30886130c5e) (w 0x1d544b4893b1236 0x16143bb87750ee6 0x149a1bfcc330a22 0x1ec43aa87791692))) (q (q (w 0x16141bf862d0f5e 0x22cc0ac437f8a22 0x101c07486750d52 0x184430981e7026e) (w 0x246c293899d1492 0x1d5454289690ef2 0x16143d787ad0f62 0x100422347738a22)) (q (w 0x100c2234a49885a 0x149c47287a50c22 0x175433c871b1492 0x30c408685110b0a) (w 0x18b4216837f0c5e 0xadc13f437f8ee6 0x3a40f38c349493 0x18443098b49880e)))) (q (q (q (w 0x1d544b4891b0a4e 0x16141bf87770eea 0x18bc618862d0a22 0xd5c2eb437f8ee6) (w 0x2a144b487770c26 0x18bc1bf85310ebe 0xdfe2c285110ee6 0x1dce28b82390c3d)) (q (w 0x2b52182c30517c5 0x53c4644ad582d2 0x145c11c86849193 0x30c61a182e497c7) (w 0x14a4619c5ed04a5 0x30de3aa86d5186b 0xc0c1808403181d 0x1c7261cc6130c22))) (q (q (w 0x2b3a380c4470e02 0x1dd238ec513182e 0x30ee5358c17931e 0x30da61ec5130a4e) (w 0x30fe17f829f02aa 0xb9c17482151671 0x81409e81c09883 0x175449b85f49887)) (q (w 0x311e17a8720988b 0x312617381ef05d5 0x11c246dc8db0dbd 0x9c2625c05d1296) (w 0xc540164c4d8efe 0xe7c4564c4f8626 0x10c41d94c51873a 0xd6413a4c5386e6))))))) (q (q (q (q (q (q (w 0x1a5c373819f0146 0x288439b873b0d76 0x5cc03f839b0022 0x1a5e56d8534833f) (w 0xb0c56dc06d04c5 0x29660ab8a5898ab 0x315e2c883010c31 0x284a62cc117025d)) (q (w 0x232a46bca6d11ae 0x17c62dc38306fa 0x31765ec8157029e 0x4ba62fc5510c15) (w 0x318605a80b10226 0x8ac61b86f906b5 0x298c5364c6382aa 0x1a7c5104a6380ba))) (q (q (w 0x1ce2632c39b0d3a 0x145c46547398456 0xb143044c678a2a 0x95a635c49718d3) (w 0x25360aa8381129a 0x31b628a85170c95 0x2d40588089025d 0x31c60aa875298df)) (q (w 0xa9c0aa85130ea5 0x187c28f846c98e7 0x31d64b48611128e 0x18ba63bc32b04dd) (w 0xbec12943398672 0x27643094c7982ae 0x31f617a861298f7 0x11ba63fc2250bad)))) (q (q (q (w 0x11ba640c0e901ca 0x32041ae80e301be 0x1004201846c81bf 0xd84070835a9907) (w 0x321628c8a8c81c3 0x5cc14d89770be9 0x321e4f1878a92ef 0x9ca313c2ed0c4d)) (q (w 0x276430a4c898dce 0x32361b483e29917 0xe6c647c51115e1 0xc7405b82e69923) (w 0x120264ac4b11927 0x1ec1384a7194e2 0xf4061433b8676 0x32662038610992f))) (q (q (w 0x199c00a805d0709 0x26cc22340158dfe 0x284c27687309937 0x1744a58a128e63) (w 0x327610b82ea9297 0x1b5464fc7a3140d 0x146434e4ca184aa 0x32963278c2c9947)) (q (w 0x262653c5470c15 0xe5c23e41138226 0xbf45dd439789ea 0xca404182709777) (w 0xd6a654c2350516 0x13b45444cab85fe 0x32be5b486de995b 0x9bc655c1951955))))) (q (q (q (q (w 0x1b54370866304a6 0x8d414587af0f6a 0xd52658c2ff0656 0x10b42984cb3843a) (w 0x32de0e782ea996b 0x54265cc5a90c91 0x1314237415185f6 0x32f632189949977)) (q (w 0x99a65fc4c50c29 0xe042384cc1861a 0xef421284489987 0x90430f4cc58782) (w 0x3326100835a998f 0x332e09f813704a5 0x187a664c2091991 0x25a437b4ccd8476))) (q (q (w 0x168a667c35b0c26 0x632668c22b05fe 0x179c31d42198432 0x83e107823299a7) (w 0x335608081030c61 0x18c266bc63f0c75 0xcbc33d4cd989da 0x3376276847e99b7)) (q (w 0x5544a685ed1239 0x337e10d818c929b 0x2bd2670c091050d 0x2f3257ac2ef046e) (w 0x13bc23f4bcd8736 0x2fc191810e99c7 0x338e03e8ce2821f 0x962672c077050d)))) (q (q (q (w 0x2532673c2fb02ae 0x22ca4a6c38112a2 0x46404a49518f46 0x1644180861299d3) (w 0x33b6048828099d7 0x95a677c05d1299 0x232a678c14f0472 0x33ce0a9814d829a)) (q (w 0x1f423f8103013d 0x33de0b8853299eb 0x53648d87170299 0x1c5e240842d08fd) (w 0x232267cc2091949 0x18ca464c38306fa 0x33f627b8cfb865e 0x98c13382c102c5))) (q (q (w 0xa4411a895a99ff 0x340607780d492b7 0x34a681c1ed03a5 0x7d41194d0581da) (w 0x342620783f09a0f 0x144c643cc870be5 0x3436276862c9a17 0xe2a60acc150f25)) (q (w 0x3174237438b883a 0x343e114867a98bb 0x344642e8c03104d 0x1fc440187210fe5) (w 0xf52689c7d50ffe 0x252629c3d918a6 0x345613f8283023e 0x345e11a828b04dd)))))) (q (q (q (q (q (w 0x1e22647c235191d 0x1bc06a4789809e 0x23dc5144d1980d2 0x14846194d1b8bea) (w 0x347e5c888169a3b 0x14aa522c58f1489 0x34863aa86d51866 0x348e45c83150c49)) (q (w 0x189431083111319 0x107c07c802c9a4b 0x34a6231800c9a4f 0x26fc23e4d2b88ca) (w 0x34be2a389449a5b 0xb2698c2030c5d 0xc2c0164d3383fa 0x34de1308d358612))) (q (q (w 0x99413080f51a65 0x34e60e885709a67 0xa0269dc00900e5 0xd6a10cc2830432) (w 0x15d42af4d3d8cc6 0x350618682e49a7f 0x15346a1c2bb0c0d 0x5544fb873c9a8b)) (q (w 0x351e17a880a93ef 0x352601886b302f1 0x352e29585ed04ad 0x33626a6c93b0c59) (w 0x1b7c4714d4f96e6 0x26fc5054d518c3e 0x2b962bb8ae49aa7 0x1842501c5851405)))) (q (q (q (w 0x1a240304d558992 0x35662bd85289aaf 0x14aa6adc0d105d1 0x6c26aec5f311ee) (w 0x6941404d5f82d2 0x11c4b74d61850e 0x15d44ef4d6384ca 0x359e11583629acb)) (q (w 0x17526b4c32b11c5 0xaac4de4d6b884e 0xcb431749bd8022 0x35be49d8bd29adb) (w 0x184c6b8c1e50bad 0x13dc23f4d738b1a 0x17412c4d7580fa 0xc042c68b409aef))) (q (q (w 0x19643a684fa9af3 0x35ee22385dc8e9b 0x35f64598c3f0f45 0x175a6bfc14705d5) (w 0x343a2c6c58d0452 0xaf43054d0f844a 0x360e26786149b03 0x196c3994d858606)) (q (w 0x18c4084847e8cb7 0x3626071835c9b0f 0x5926c5c5930c41 0x5960db81b50286) (w 0x29aa6c6c1730ec1 0x1ec43174b4d969a 0x5cc4c485329b1f 0x19b26c8c32b0a22))))) (q (q (q (q (w 0xab42fa4d938b12 0x365e0a181629b2b 0x3666176814b04c1 0x15ec2898a390a52) (w 0x36760b381489b37 0x301a0f2c1e50459 0x1abc0be4d9f893a 0x1abe300828082fb)) (q (w 0x149a3bdc2350ef5 0x36863c68511131e 0x368e31782091339 0x5e26b2c5131ac9) (w 0x4dc2944a25944a 0x8d41394da58a2e 0x1c0a1896e9b4f 0xd8c101822c9b53))) (q (q (w 0xc7c525420386ba 0x292e0bf827e845b 0x99a6d5c94708d9 0xbb463d4dad80da) (w 0x36c618686289b5f 0x1d9a6d9c14502c5 0xcac68b4c899912 0x36de17b86129b6b)) (q (w 0x36e603682bf04c9 0x9526ddc2f50e71 0x8626dec05d051e 0x358e4b78d63000e) (w 0xa0a038c00700e1 0x9fa6dfc08b056a 0xdd41f84dc18686 0x4415581a086eb)))) (q (q (q (w 0x371624386049b87 0x33a254fc28b153d 0x1346174ce9809a 0x340e0a28d02985f) (w 0x2bd20a8c29f02a1 0x144c69f4af5853e 0x298e1478a629a7f 0x2f22638c2a718e1)) (q (w 0xa4c0cf4dc78c56 0x318e14f8c62833f 0x137e26f802909c5 0x138e2e380370b91) (w 0x26922e3c57f14b1 0x8d453145c98ab6 0x296614a8d68934b 0x371a531c5751879))) (q (q (w 0x86c01c4c3d8326 0x371e00c81b49ad3 0xe3a6e4c11f1229 0x372e1ea83d7082a) (w 0x238a549ca9308d9 0x2ca43e848db91b6 0x172a6e6c7ed1086 0x51c0c64dcf843a)) (q (w 0x26726e8c2bb05d6 0x23ac399847f11e6 0x1a0430f839f073a 0x374e11a8511191e) (w 0x4c407880190161 0x60c13f4131825e 0x2f5e5eb8aa09bab 0x10be217840d08a1))))))))) (q (q (q (q (q (q (q (q (w 0x21a26ebc21f035d 0x149a6ecc84b098a 0x1340694ddb8a22 0x377e2c2882e9bbb) (w 0x1f5a6f0c11f0699 0x1f626f1c28b053e 0x27943084de582aa 0x29061458a409bcf)) (q (w 0x37a63f9823d0fe1 0xe046f5c39b1375 0x248628989209bdb 0x31f46f7c9c916ad) (w 0x187c3d686349be3 0x2b4c4e48c7c9be7 0x37de0dc85609beb 0x30a3abc0110ead))) (q (q (w 0x19943ce4df98086 0x1fc3dc46658c22 0x37f61628b469bf7 0x325a6ffc72908d9) (w 0x325e25984af020e 0x1aa2700c0190945 0x31fc33c46a98caa 0x5d40ac4e038cda)) (q (w 0x25a44da417582e6 0x2c1e1a58b069c0b 0xba2703c23d1a15 0xbd43f94e098196) (w 0x38362888a109c17 0x2526eec1191bb9 0x15244944e0f8012 0x348e69186209253)))) (q (q (q (w 0x1364708cc4f1765 0xa5c5624e1389ae 0x85c0e94e15863e 0x2b5c4ce41d38ae2) (w 0x385e543899c95af 0x94a0c5c21b0315 0x1b6c137819b06ae 0x1d443ad88c50d7a)) (q (w 0x5cc28881550a56 0x48c59e4357851a 0xa0c6e4853e8d7b 0x23541f684be967b) (w 0xc4418782df005a 0xf3c24f801a9b93 0xc6270cc54507a6 0x24a70dc1f901f2))) (q (q (w 0x5cc4384e1d88c2 0xcac4494e1f902a 0x388e6b482869c43 0x99a712c5010071) (w 0x313c3118e2783f6 0x35662898d589c53 0x2b6a5c0c2371701 0x7a41294e2b81e6)) (q (w 0x3402716c1571236 0x340617482e50236 0x16ac717c5ad0071 0xc3c0e282e49c63) (w 0x38ce06a802d0236 0xa4c11f816b18ed 0x28e42bd8aba9c6b 0x115442d4e378a26))))) (q (q (q (q (w 0x98416482669c73 0x38ee31f8d248593 0x2a2a71ec37708f1 0x18fc71d89f3061e) (w 0x38fe0c483549c77 0x19ea720c32b1021 0xc3c0164e4387ba 0x1bc1334e458622)) (q (w 0xba408d80d49c8f 0x392e28c8b809c93 0x39360af831304cd 0x393e15188f5142d) (w 0xe2728c1f10c45 0x2bec29f41cd839a 0x18944d886209ca7 0x395e0ae82609cab))) (q (q (w 0x2d6272cc57510bd 0x7bc0eb465d8cba 0x188426d8c4e9cb7 0x152c4c34e5d8c46) (w 0x26c472e4e5f8932 0x5fc0064e6193e6 0xa5c3dd4e639a2a 0xacc6994e65855e)) (q (w 0x126415d860a9ccf 0xc3c59d4e698aa2 0xaf415d801a9677 0xd6c4c882529cd7) (w 0x273c24f85569323 0x146c56249cd939a 0x12ca736c6e10d0a 0x6141414e6f898a)))) (q (q (q (w 0x16dc2da80389ce3 0x29c653885f29ce7 0x39d62e185c50071 0x58a218c431075d) (w 0x39de4b78073004e 0x8ca73cc2b31ba9 0x39ee0da81b303e6 0x168a73ec6490c75)) (q (w 0xacc5894e7f8456 0x37de6fb82e49d03 0x19c2741cb111145 0x16cc01c4e858d4e) (w 0x4ac5e74e878b62 0x3a261ed84ae979f 0x3a2e19f83410071 0x39d2670c34b19c1))) (q (q (w 0x21c1424e8d8122 0x2341434e8f8696 0xae47474e918696 0x3a4e1a580389d1f) (w 0x752611cc2305ad 0x47417586bd03de 0x3a5e2ba8c3a9d2b 0x15dc6684e99959e)) (q (w 0x3a6e31f8e6099a3 0x2e9a74ec9f507a5 0x2ec5c54ba7855a 0xcf6378833c9717) (w 0x278a378c4c515c9 0x260c45a4ae5848a 0x23d412a49838546 0x3a7e3998a6c91eb)))))) (q (q (q (q (q (w 0x3a86189859f0c45 0x1d7a5ebc51917ad 0xccc4554ea38ed6 0x1d8c6ca43318662) (w 0x1d8e498899c8667 0x6760aa829f0339 0x24c62ba851311cd 0x3a9608f811905d5)) (q (w 0xb2704cd351c11 0xa5c68d4ea78622 0x3aa63f888031002 0x224444582a31a35) (w 0x9840d281489d57 0x5744fa84bf05c6 0x3aa675488049d5b 0x20743e7877b10c5))) (q (q (w 0x3abe36f878d0be6 0x2252326c79b0c99 0x3aa4757864d1d56 0x4bc03a8099015e) (w 0x27d40148d3908ba 0x2c0038377071e 0xf2c22b83c71d5a 0xc742e185550aa6)) (q (w 0x193627f8343006a 0xb7c25f845713e9 0x18a2326c4ff0c9a 0x18a2755c4bf05be) (w 0x3aac1f38ead9c8a 0x29ac60b89329d57 0x1e6c43a88710fc6 0x63c0a4814b10f2)))) (q (q (q (w 0x12fc2a2855105c6 0xddc4fa838d1a72 0x3aac3268343006e 0x193622b800b09fe) (w 0x305e4398d1b10ed 0x221c44785131ab9 0x98c1448c169d5f 0x1ca60bc47100a6)) (q (w 0x3ac61308267057e 0x3ace3ac8661182d 0x212a75ac79b0a59 0x3ace7578eb51d66) (w 0x224444a8d651115 0x5240a581671d66 0xb7c27185490a72 0x34e475584bf05c6))) (q (q (w 0x2c1c6838f0056 0x3ace1bb864d13ea 0x3aca75ac6470c41 0x31cc4014eb3887e) (w 0x3ade44387e9111e 0x138a759c4571d65 0x298c43e4eb99a72 0x34e42a284e29d77)) (q (w 0x193400589f5071a 0x8d41ab464d9d66 0x3ace160826086af 0x193272bc2c11cad) (w 0xad41aa464d88ae 0xd4130826700e6 0x31c44044ebd806e 0x3afe44b87ef16a6))))) (q (q (q (q (w 0x26142f985c91111 0x5546ae4ec18eaa 0x3b166ae88969d87 0x21c275fcebf1131) (w 0x363c763c8eb0a66 0x3af40a481691d7e 0x363e57b8007063a 0x363c0a589a71d89)) (q (w 0x3aac25f82e305be 0x153c69c8af7063a 0xe3c014838d0a86 0x19344fa85b506ee) (w 0x2202171c43f0016 0x152c1c649a78be6 0xb8e326800b05c6 0x17cc326c8f716a1))) (q (q (w 0x17226c7c8971132 0x222444a862f1356 0x222449088949357 0x20040aa87e69d57) (w 0x3af657b852b0b92 0x12fa171c45705c5 0x34c1a98ebf89fe 0x1c1c789f50052)) (q (w 0xb8c01b80350016 0x213c32e884c85c7 0x200c50c87cc9d8b 0x387c3f14ec990a2) (w 0x213c28c884c9c3f 0x2cc07880749d97 0x2ed43ec4ecd8162 0x222a767c79b1b6e)))) (q (q (q (w 0x8dc4d74ed19452 0x3b4e3cd8526935f 0x3b4c768ced11121 0x115c1714ed3931e) (w 0x3b565e4883285c7 0xd4a76bc0eb01a5 0x12fa76cc035006e 0x205276dc1230236)) (q (w 0x17d444b4edd847a 0x239449d87930c62 0x26ac44b4edf8ea2 0x8ac17a8aac9dc3) (w 0x27d476d89049dc7 0x36543f742e385c6 0x3b9657b8d5c920b 0x5cc3a8891f16b1))) (q (q (w 0x1f9475d887e9dcf 0x2a1e5438ba09d77 0x193644c864d1209 0x2242482ce650be9) (w 0x3ba63cd888b0aea 0x522775c3470071 0x115c1714eed8396 0x3bbe3aa8d5885c7)) (q (w 0x3bc6014802b0631 0x31f2779cb511131 0x1e6c3094ef5914e 0x17cc769878c8f37) (w 0x3bde57b8ed390ee 0x3b5a77cc7a518f9 0xb8c6954ed78092 0x26142fa8eaa85c7))))))) (q (q (q (q (q (q (w 0x3b7c77986310f5e 0xa8c145881c9d57 0x3bce14f8cee9dbf 0x20ba77dc2bf04c5) (w 0x3bf641688311a36 0x1f643f9857b18e5 0x2f2441688331062 0x3bfe026809498e7)) (q (w 0x1fca780c0690019 0xdc1a64de59bca 0x3c165b9862e9e07 0x8dc53e4f078a32) (w 0x204468887de94fb 0x225c61e87ea9a23 0x2e843f64c3d9062 0x3c26445881f1106))) (q (q (w 0x3c2e2a585450b9d 0x27a2786cd3504cd 0x8f44734f0f88c6 0x17cc23688529e23) (w 0x1d6447286610f26 0xb8e78782e29e27 0xb8a78ac0af058d 0x300c40e42e388ae)) (q (w 0x17d441887eb1102 0x1fb2601c6e1130a 0x207c4418895118e 0x16fc01c48c79066) (w 0x3c665e488289e2f 0x201278dc2b504c9 0x3c763f5888f19a2 0x9924acc95908d9)))) (q (q (q (w 0x3e41334f1f8566 0xad40394f2181ee 0x20d2791c26704c2 0x47c01c4f259792) (w 0x15c41f785ce9e4f 0x3ca610e81c907df 0x274c4448a29111d 0x28a44274f2b9e26)) (q (w 0x3c4e7898f2b10a2 0x2062795c457071d 0x17cc4184b5f96be 0x172447287931df2) (w 0x201a77cc8730af6 0xc7c4634ec39d86 0x22543f6881f0536 0x13544f448c79066))) (q (q (w 0x3cbe0aa88069e5b 0x22543f682b51d85 0x61c1438ef90f12 0x231a761caf717d2) (w 0x23746958ec31df2 0xe3452a85430a9e 0x115c22e8cd313d2 0x3b8246ec2e306ee)) (q (w 0x1e82761c831064a 0x20b2770c81916ba 0x44c05849219242 0x2482058c0b50ee2) (w 0x207a089cee1066a 0x1fc2490c833066a 0x1f9a77cc2971dbe 0xa6e77085c90536))))) (q (q (q (q (w 0x3b0e76182891279 0x24843c6898f0225 0x225a089ceab0bea 0x3c44410464d8c9a) (w 0x2bdc41a889916a6 0x1ebc3aa829a912f 0x225c08987ab118e 0x220477385c88227)) (q (w 0x22243f58895103a 0xcd440741138226 0xd401985d08537 0x231e25f80d3112f) (w 0x222444a857b141d 0x9ec762805313b6 0x3b0c140827f02d2 0x13a457b800d18e6))) (q (q (w 0x340c3803896a7 0x2d4c6c74c7384fe 0xa446384e90226 0x21cc5ac88708227) (w 0x17cc3c988eb118f 0xa1c0b48b5390ee 0x1fac5f3881c9d57 0x2d4c0a4814b1dca)) (q (w 0x340eb8eab031e 0x2f9e0698ddd0066 0xa1c13f82b50f11 0x1fac0b9881c9d57) (w 0x1ebc4c289a70be6 0x2d4c0b48eab0f56 0x2f9c25f84e910f6 0x153c089862913fe)))) (q (q (q (w 0x27d4014802b0a86 0x11944f4838f071a 0xddc46e845708ba 0x2c146f4411385c6) (w 0x269e76b826691bb 0x24d25a9c2e319a5 0x20c46f2882b16ca 0x2d9449e49359792)) (q (w 0xa1c0a3800c97cf 0x15c2066c119019a 0x11c0064de9838e 0xc9460187ae9d87) (w 0x276c4124c0395a6 0x14c1448c031062 0x3bc41338f2304c2 0x51449a887b0052))) (q (q (w 0x153c2b881d30b52 0xe344fa802b0a86 0xddc22b8465071e 0xcac40549358226) (w 0x3cb42f38d8a9807 0x2bca089c113126a 0x58413049358872 0xa1c15c8efe95e7)) (q (w 0x20a2762c18304fe 0x3b1401c4ed7864a 0x213c60b88009d8b 0x3b3c17687a1110e) (w 0x251c4b48ed10c26 0x21dc2f9878d131e 0x3bda60bc4571dd2 0x115c1c68c170a92)))))) (q (q (q (q (q (w 0x24e260bc11306ee 0x1fcc6ef852d054e 0x2f2461e87d91bca 0xcc2e749399daa) (w 0x37960ad8148987b 0x12fa767c2170ae1 0x73606981cd087e 0x326c07481e71819)) (q (w 0x2ad42ea852d0c26 0x18bc43a89210b0a 0x263c4b487791276 0x17cc3c687930f16) (w 0x12fa490c87b10ee 0x24e44908eab019a 0xed422e85b90a92 0x173c2808e7c9243))) (q (q (w 0x51c0e680351242 0xfdc2b88ecf03a6 0xe344fa80290056 0x115c23289e9071e) (w 0x44c1718377182e 0x8f418f82d29243 0x2ad66fd87f89273 0x187a606c78b1209)) (q (w 0x326e40a8c17847a 0x34c25f86370c41 0x3cb4232838f0052 0x191c490845713ea) (w 0x248479686210226 0xb642ae8b5e81a7 0x357216cc6cf1aba 0x15d4788455d8bda)))) (q (q (q (w 0x20c4444881d0a26 0x157416c852c96bf 0x39943c68efd131e 0x3abc05a8b5f0be6) (w 0x5240a5825b04be 0x4642e585391622 0x12fc4ff80b70222 0x27d417183770a02)) (q (w 0xf2c1e3862905da 0xcc01581d7006a 0x34c00681131d6a 0x119422b838f071a) (w 0x274a088c9211e5a 0x5620ebc9db01ce 0x149c2c482d99d0a 0xbe43c6455d9aba))) (q (q (w 0x75c2ae42f98be6 0x17b411e880f1036 0x1e344c7882905f2 0x1b8437642f98be6) (w 0x8f418f82d311c6 0x20c443187cf103a 0x6b414482bf05f2 0x2dc06681930492)) (q (w 0x12fc2aa89ff1a0e 0xb8c1bb85010b72 0x18a4176845d0226 0xe3409a83cb07ee) (w 0x51c0dc8f2d071e 0x15c46818465001a 0x248422b89f50222 0x188432380d30066))))) (q (q (q (q (w 0x33608989211e5a 0x34aa069c05d13b5 0x282c41b411196b6 0x1f1a089c84d108e) (w 0x61c14342d380fe 0x2034505881685f3 0x24862808b528abb 0x71c25f80c90059)) (q (w 0x28643e341c78ade 0x21d22b7c84b0ffa 0x20525a9c7e31ace 0x12fa49cc8291272) (w 0x392c4394935926a 0x2d7e41488710ffa 0x340e01c82f90019 0x359e42e8a6d0f91))) (q (q (w 0x37ee43889b71075 0x20a2725c2b304c1 0x46425f4e7d95a6 0x2e2441a4e858242) (w 0x3aae026800c9713 0x3abe4168bc71001 0x3b464178bc71005 0x358a772c5770bad)) (q (w 0x2e645694ee7974a 0x15dc4b9882e9733 0x3bf630a861112ae 0x185417a8a070fe5) (w 0x23be0b988ee9dff 0x3cc64b989c915a5 0x1ca6f7cdef12e5 0x3cce13382610586)))) (q (q (q (w 0x1f8a79ac22b1559 0x21d443c8ee39dc6 0xe342a585511052 0xc7c40b4f37819a) (w 0x3cee2e080389e73 0x3cf63f2873d0ffd 0x188279bc4571e6d 0x33431e845713d2)) (q (w 0x1c843f34f3f9e6e 0x1fc27a0c81910fa 0x7327a1c7d5151e 0x15c42328f0b006a) (w 0x1e820e6cecf03a6 0xdc28541d38eaa 0x3a1674280948a17 0x3b443ec8e990fe5))) (q (q (w 0x1e42757cbc91d5e 0x37746cb84bf1dce 0x20523c8c9751492 0x21d441487e30e42) (w 0x15142a881cd1d76 0xe342a885450f22 0x17fc79f82e306ee 0xc4c17686210c86)) (q (w 0x18a418a8c4f081e 0x115c79b8f2d019a 0x20ac1ab880a819b 0x27fc79541cd8fb2) (w 0x3cdc7968629019a 0x1e4669c800c819b 0x13fc25d88ff0071 0x24f247fcd2b19a6)))))))) (q (q (q (q (q (q (q (w 0x3bb401c4ddd855a 0x24d475f8e249d77 0x207275fc2e10396 0x203a4d5c9ab0656) (w 0x3b3e42687dd1b22 0x21743ef8d911021 0x3b9e6d1867a9da3 0x3b8443e8591161e)) (q (w 0x35bc78485c90a4e 0x75c4c788eb1276 0x17cc3c687930f16 0x2bdc4d58ecf1da2) (w 0x96c326827f1357 0x58c6cb814505ca 0x3469c8ef68c9b 0x36c44fa846506ee))) (q (q (w 0x1e8c51c4b0f819a 0x357443b4ec19d82 0x2c3c49088fe9da3 0x21ca47fc2e3019a) (w 0xccc44149219d82 0x5a449088950fda 0x10fc25f82e10292 0xe2199c2ed1a72)) (q (w 0x3c8c4d5492196b6 0x363c23289210666 0x36c469c889706ee 0x34e401580290c9a) (w 0x11941c783f7001a 0x1722199cdb106ee 0x1174199464d949a 0x27d4587854f11fe)))) (q (q (q (w 0xcce066838d05c6 0x34e4769851310e5 0xccc2a18897801a 0x27d42328db106ee) (w 0x1e6a199c38d019a 0x140449a48ff92d2 0x5147994921819e 0x29ac448493585ca)) (q (w 0x1e943ba879b0fda 0x3ba429388e5131e 0x34e449a82ed15ee 0x152c2a88545001a) (w 0xe3c1c680290666 0x27d42328db106ee 0xcce4f480cd05c6 0x24d60ae81811d75))) (q (q (w 0x3c32199c4570665 0xbaa4d5cd35163a 0x15744084a4d83a2 0x2c7617f8b34961f) (w 0x5226c7c76b0ac1 0x3aea760cebf0a72 0x24847608b270b86 0x3886710881a9d83)) (q (w 0xb8c2dc8ec10019 0x59c4fa8465019a 0xe3c015838d0a92 0x1c72760c33308ae) (w 0xddc44b4ed3846a 0x225e4fa8465019a 0x3b8622b838d0a86 0x150c7708ec11d69))))) (q (q (q (q (w 0x225a2a1c457071a 0x3cbc3f6489788ae 0x1ff4126864c9d83 0x3af43a889e310e6) (w 0xddc57b8ed11d82 0x115c199838d0a9e 0x3343c88543112e 0x225e22b89f508ca)) (q (w 0x3b242998d1b10f9 0x1e343c9894711d6 0x312a75ecaf70be6 0x214c3e7881d046a) (w 0x3aa476f8ebd1897 0x5a40d2817f168e 0x35746254ebd8aaa 0x37045a38ea91dbe))) (q (q (w 0x3af40a4814b0356 0x27d475f8921025e 0xa403a838d078e 0x18a41768457071e) (w 0x225c0068af70aaa 0xccc2328543019a 0x1e4444b8eb506ee 0x33422b89f508ca)) (q (w 0x150e44b86210bce 0x172a44bc5450719 0x2d1e31d84ff16b6 0x2aee2bb8abb1669) (w 0x219c410819f0fa5 0x67e44287ef108a 0x198443989111d91 0x6e43a887590ed2)))) (q (q (q (w 0x4bc1728527016a 0x345a385ff0636 0x115c23280751dd2 0x24845198af702ce) (w 0x33419982e306ee 0xe3c0158029112e 0x15442a583cb078e 0xb8e2a18457071a)) (q (w 0x11940668eb90019 0xb8c1c6854b13ea 0xb8e22b8543112e 0x1fbc40483571041) (w 0x27d43c882e28667 0x336066845708ca 0x18b2171c1c50291 0x5544ad438f92f2))) (q (q (w 0x20043f38819078f 0x6ac0a445439112 0x21ca3c8c17f04fe 0x248630988978af6) (w 0x22724adc2e10ae1 0x5543ee489d852e 0x34144d34a338fee 0x213c67787ca934f)) (q (w 0x2d1e41f87e71002 0x312e3d08bb50fcd 0x1d5462587a11001 0x216a625cee90f5e) (w 0x10fc2e64cef9bf6 0x3a1615e8e849a0b 0x21e2066c4630199 0x23bc4064ea99dfe)))))) (q (q (q (q (q (w 0x3ae641187db107a 0x1fda757ceaf1e49 0x3af63ee884f1d32 0x203a75fc8970c21) (w 0x2052760c7dd02e6 0x3b263f18873190a 0x2042768c4b91891 0x1f7c42e885f1742)) (q (w 0x3b864e8880a9dbf 0xc945c44eed906a 0x3c260f786229def 0x332791c2ff1009) (w 0xc6a066c4571e1e 0x194c3614f2583f2 0xba410a81d49e57 0x8745984f2f85ce))) (q (q (w 0x272e4e5862e9663 0x3cde25f856d05d1 0x112279fc1d10019 0xefe1de83bf0802) (w 0x337a081c1030145 0x42c0814449828e 0x196439183be8207 0x11240c383ee877f)) (q (w 0x2a1455043ef99be 0x11266b5842d0eee 0x39fa32cc51b0a61 0x1dbc3d84e7f85ea) (w 0x3bb65698eec9e8b 0x3d1e15682af0f6d 0xd9c62183e31205 0x14ac2be86c10dde)))) (q (q (q (w 0xc946388155185a 0x15f62e38209085a 0x1acc02f8cf102f1 0xc41958a3d0cda) (w 0x171c2be87dd0cf2 0x15f6104810d085a 0x157c2b3857f1885 0x91e123800107c6)) (q (w 0x28f436086ef0c3e 0x30b45d08c01064a 0x129c2be87d50fee 0x1b4c4c78b6515ee) (w 0x2a84216878d0ed6 0x24ec317820917ce 0x1e4c4758b590f16 0x9622b3c457175a))) (q (q (w 0x159c438457d85fa 0x4346668ba88acf 0x1e3449e862f085a 0x14c4299878b1276) (w 0xa9c2fa879311d6 0x1e344c7852b06fa 0xa9e0aa82a70bea 0x20043f38457109e)) (q (w 0x159e57b856710fa 0x91e37786c1048d 0x91c01181c11771 0x30b43608ad30c3e) (w 0x1dac0b6817302e2 0x24ec550862f085a 0x1e343c9878b11d6 0x129c2fa8763127a))))) (q (q (q (q (w 0x25a46cd416d8492 0xab40b64247931e 0x2d24317416d95ee 0x282451c8aa11b46) (w 0x23ac49d8d590b92 0x1e4c3c5898f12d2 0x4fc30f49038f1a 0x43401886b302f2)) (q (w 0x18bc4e8842d065a 0x1e2c475893b1542 0x17d43b1878d0f26 0x159c0b687e29693) (w 0x159e2158c8c82db 0x149a0b6c16d10e1 0x18525d4c3830b1e 0x19bc5d6c4cf1902))) (q (q (w 0x21ca5dcc4f71156 0x361466d416d82da 0x32060f68db297cf 0x1082183c3071b05) (w 0x2ee427c4cdb87da 0x251c0868531085a 0x1e4c4758da312d2 0x263c5d4878b1276)) (q (w 0x376a5dcc5110f1a 0x25a44c7858f1932 0xc0c6c486149933 0x1e5c331878d12d2) (w 0x36260e4802c9b07 0x26726d9c40b0a4d 0x117442d4f4982e2 0x129c5dc862e9e97)))) (q (q (q (w 0x263c5f2878b1276 0x17cc43c884b0f1a 0x23525dcc8710fc6 0xc944148db11676) (w 0xa9c3fe893f063a 0x17d442585930a22 0x2ee443887e3055a 0x32645f3416d82da)) (q (w 0x32c6c442a792d2 0x377249fc2e705ca 0x18a20b6c7e302da 0x2cec7534bb9989e) (w 0x1094298493f927e 0x5b622b816c9b13 0x33aa6eec9731051 0x9fa453cbe5114e))) (q (q (w 0x5b443b4ea782d2 0x2f9e1968be682db 0x15c2704ce090059 0xbaa704ce0907da) (w 0x15c425e862f063a 0x24ec23184651e7e 0x34e279fc5f30f16 0x383442a4f4d87da)) (q (w 0x3cda706c8831086 0x184430984c105da 0x263c4b48e0d0ae6 0x115c06585f30f1a) (w 0x153c79f85730b2e 0xf02706c4e902da 0x24ec73e40138026 0x3cfe2f98f378f16))))))) (q (q (q (q (q (q (w 0x240c4394e0d9c1a 0x240e70685f310e2 0x310c2bf81dd0a51 0x286c09e8179066a) (w 0x19f436086ef0d62 0x10b46168395021a 0x2d64550862f0412 0x263c3b588eb1276)) (q (w 0x8263c687930f16 0x220c44588430be6 0x153c0c984a71206 0x21dc7068af702da) (w 0x5b42a7883a866b 0x18c42c882a69207 0x23ac49d8a111b46 0x1e343c9878b131e))) (q (q (w 0x212c2888abf0be6 0x21e443883351206 0xcd61288470854f 0x32153c2a710ed) (w 0x115c153490388b2 0x38e0718202854f 0x12dc2f38f090ae1 0x216a55fc59311aa)) (q (w 0x8dc3fe4c2d95a2 0x179c3104e0d9052 0xd6a55fc593157e 0xa9a784c2ef0546) (w 0x9444ed42a7957e 0x4e3348012957f 0x20ec2f9820910e5 0x2bdc2a78193094e)))) (q (q (q (w 0x21c454a816d054e 0x1c039416d90ee 0xa9e4a789c48413 0x10824a7ca61097d) (w 0x8dc4f140cd819a 0x85610a82e694c3 0x2a7a642c2351909 0x21ea4a1c52b1286)) (q (w 0x5a43b1416d82da 0x58c0a28e089e9f 0x3d362ca8f4c9ea3 0x19b4572cae50c95) (w 0x3c407982629ea7 0x21e41bf887481e3 0x5227aac16d10e2 0x11947314f5783a2))) (q (q (w 0x1d142694e6388c6 0x9442954745804a 0x4ec35381589eb3 0x361430f83010ce2) (w 0x40a7adc9690c26 0x1d1c33484fb002e 0x21ea081c66d0cde 0x2d2431646699eaa)) (q (w 0x384e7098d228e8f 0x221c1578b491279 0x35025a4c87f0f9a 0x24ec3178eed063a) (w 0x392c0f889050f16 0x235462781610c46 0x15b40a44f5589ae 0x19c075800d097e))))) (q (q (q (q (w 0xc541308267034a 0x19e23180291772 0x34dc3c5893b1dd9 0x313c0b085f31c96) (w 0x3cfa0d2c4d711aa 0xafc0d28625061a 0x18941868e7c834b 0x17cc3c5893b1eaa)) (q (w 0x5b42aa8647034a 0x117473141a58cd2 0x6960d28876862b 0x2eca2b6cf370be9) (w 0x191c46a84d903f2 0x15b2776c16d0cd2 0x13645d9456d8512 0x3cde0b686690c8e))) (q (q (w 0x20bc5c0c5111701 0x26727aac87f1006 0x20aa45fc169117e 0x1ffa45fc8bf15a6) (w 0x26144ce85f50546 0x5a445f87af150a 0x7d42b68019035a 0x23547768f37061e)) (q (w 0x19a40b685530aaa 0x22e431448bf834a 0x3b865698ee09ddb 0x20aa79bc51113bd) (w 0x52c79b87ff1c9e 0x5b432386249c9f 0x3d527aec8bf0cd2 0x5b4323862111a6)))) (q (q (q (w 0x3d7445f81a50cd2 0x3d7e49d8ad29eab 0x20ac15185f50f16 0x18843344f618ffe) (w 0x22fe0b68647117e 0x175c4ce856d1631 0x643c9877911d6 0x15540d28e4f0be6)) (q (w 0x234c7b0816d0aa6 0x3d747aa88bf0ae6 0x19a22b6c1a50cd2 0x136431248bf8c46) (w 0x19a432388bf1172 0x135c31048bf82da 0x2dcc5694b199c8a 0x20144188e4f846e))) (q (q (w 0x234c58c48318a22 0x220445f86471062 0x694334816d0ada 0x20c60bf81ac8adb) (w 0x21ca45fc57510e5 0xa8c3c5893b0e8e 0x2bdc0c987fd13c2 0x5b42aa81a50ada)) (q (w 0x20a22b6c87710e2 0x18bc18e8b7f127e 0x39143114b198ffa 0x135c58c4f5589ae) (w 0x17cc3c5893b0f1a 0x3ad40d286690a22 0x2c66438816d0cd2 0x3ad63e582a30e8d)))))) (q (q (q (q (q (w 0x32923a3c747109d 0x2f646d2837d040a 0x28a4488862d0c5e 0x267454087cb0aea) (w 0x1dac475893b1342 0x1e4c3c5898f128e 0x1ff442585f30f1a 0x2a044264ca590ea)) (q (w 0x135465287ff0f92 0x15b40d286690982 0x2402652c16d1632 0x24444ce800d0372) (w 0x1dac475846308ca 0x17cc0a5878d0f26 0x200c400857513be 0x18b467c862e9203))) (q (q (w 0x30a43a38a1906fa 0x267475a82a91996 0x1b4c475893b1342 0x1e343c9878b128e) (w 0x115c323862713c2 0x8ec5b546279202 0x34fc30f8c8d06d2 0x1004213814f0ed6)) (q (w 0x31143a9893d0f1a 0xaa42ba85f51a36 0x21fc3ff87c910fa 0x2c6457b8ca50c4e) (w 0x5b42aa8193094e 0x109e2b681a50cd2 0x55c2008425181d 0x246c6ed85d51342)))) (q (q (q (w 0x1e4c4c7877911d6 0x1d1e2f986278f1a 0x1ff43a3816d10e9 0x109c2b988b901b2) (w 0x154c1da8669034a 0x1444480466982da 0x24062888b488e8f 0x8ec14b83291589)) (q (w 0x192c33c81790742 0xd9c38d86ad0e0e 0x53c1008425088e 0x175c2ea89a1133a) (w 0x2314010891b1bb6 0x189c4c7877911d6 0x17cc3c687930f16 0x1d1c2b981931202))) (q (q (w 0x15541da84270cd2 0x5b42a981a50ada 0x2324293402190e2 0x234c312416d9236) (w 0x109e45c84d9034b 0x21da0b6c51102d9 0x275c3b640218042 0x15b65b583e28aa7)) (q (w 0x21ea313c0591191 0x8042eb40218042 0x19a64758779133a 0x82356c8b108e1) (w 0x22cc3f947078b52 0x225c63e474798fa 0x25a443c89019052 0x275e38385f30f1a))))) (q (q (q (q (w 0x2402562c0210c7e 0x2d263c68b1992d2 0x23722efc5df14a9 0x16d466989e3160e) (w 0x177c46a8ea10f16 0x211c568883696d7 0x2bdc5b54ca5909a 0x2b144eb85f30e0e)) (q (w 0x317450b47078042 0x13fc280895493af 0x1c1e0108707158b 0x9b629a826d13c5) (w 0x39ca5b5c8b30ff9 0x1c1c62eccd3068e 0x1c1e0108ac50042 0x79c0748f5b09a1))) (q (q (w 0x35642e48ccb880e 0x25a44c78a390af6 0x3ad61218f5299f3 0x1d32383c70710ed) (w 0x23b451f410b8216 0x3d6e1cd874d91de 0x206a7aec7070c91 0xbd46ef4c17982e)) (q (w 0x376a7b0c6110c2a 0x377c4bf86131996 0x14444b4898f105e 0x305e4da8c169bbf) (w 0x3d8441788b51bbd 0x25a42888c1712d2 0x21c6b04c178f1a 0x8f470a4d618072)))) (q (q (q (w 0x3a4c60b88709bbf 0x17cc3c68b190b7e 0x84253863b043a 0x3d7438385550326) (w 0x305e583863a9633 0x377e1cf839d1bbd 0x157a58ccb1910f1 0x32425f4e158a32)) (q (w 0xcc2e54f5d8ad2 0x10e42e54f61806a 0x269e4d38111097e 0x235430e81611c95) (w 0x3ad61be8eb49ec7 0x20ac7b2c5111149 0xc7c7b288169ecf 0x56448d4f659ece))) (q (q (w 0x14443ff4f678ffe 0x36ce2038db29ed3 0x203c3f88a130f75 0x7fc07e80c49ed7) (w 0xf406d835b06ba 0x31612988f50272 0x12dc2cd8de90019 0x3f6232846311aa)) (q (w 0xe400681c70f21 0x1884314863913fe 0x18920e3c5c10b7e 0x3240768ec50c72) (w 0x71c45c8569097e 0x77406240c98b7e 0xb547b48c3305ae 0x129c176861f1eca)))))))))) (q (q (q (q (q (q (w 0x1e3436786d30ab6 0x23742f987970cc6 0x18a47ae88b8818b 0x32477c8039018a) (w 0x3f423284631052 0x2c642df85c108ba 0x358473140c58042 0x24e20e3c45d0566)) (q (w 0x12fc2b880b70372 0x3ac45dc82ed07da 0x340ae80671172 0x3147098639038e) (w 0x17cc3c686cf01fa 0x2c64231845708ca 0x155401085c10b7e 0xdf451240218e0e))) (q (q (w 0x36ac0a787631782 0xa8c3c687930cd2 0x1fcc4f085751aca 0x20ac4178825105a) (w 0x1e2c57b8a6080cf 0x3f601a8f02818b 0x237457b8ef91149 0x77614b8818838f)) (q (w 0x7fe40089d7109d 0x17ca3c8ca611005 0x2b9435240c5818a 0x35942ba81371ece) (w 0x1ffc3fb899d06fa 0x19c0ff8791018a 0x251c4c7878b15ee 0x1e4c475878d0da6)))) (q (q (q (w 0x3c4c0e382690be6 0x5841898eb080cf 0x235426c81d900ce 0x269a033c1930982) (w 0x3d845af8d2b02ba 0x2c64232845700ce 0x8638385550042 0x19e42f88e30f95)) (q (w 0x31640d88ef0fd1 0x200209bc43907e5 0x89455641c7942e 0x31f418f8c2283b3) (w 0x21da0ffc23d05ea 0x17c31340218042 0x12dc2cd8de887e7 0x396c72844b791aa))) (q (q (w 0x3c42313c17f1bca 0x205c2bd87078702 0x1d123c8c84d107a 0x3d6c3ee48f581ce) (w 0x3ae249cc837101e 0x17bc47586e7136e 0x1e4444149a78d02 0x1e4657b882b10fa)) (q (w 0x207c4068b5d1bd9 0x269c4148939047a 0x3a4c42d879115ee 0x16d422e854d0a96) (w 0x8432085b70c76 0x23d4238479188ae 0xa6e14d882491eb 0x23d64a388f508d9))))) (q (q (q (q (w 0x26de11b82ef1505 0x18bc0b4831d1491 0x91c3af87ad16b2 0x27866fa882893af) (w 0x1e4443d88730af6 0x3d6c40a479190f2 0x187a50bc7e310b6 0xc94288875f161a)) (q (w 0x21c7184a258736 0x28944cf8169124a 0x264c250885b0736 0x153441d8a171076) (w 0x117441485110f22 0x20a45e480210a96 0x843c885a90a9a 0x50c0064a178bce))) (q (q (w 0xa7c11b8a82944b 0x2c2586c7df0ff2 0x2c603682c3093a 0x16a443d8457142d) (w 0x9923c8c8710f22 0x21d250bc14b00a6 0x1a1258cc7911dc6 0x2c644144b5d9dba)) (q (w 0x20ec77a8adc9633 0x20a442588750b0a 0x1e440108b190aa2 0x50c0438d628f23) (w 0x2c1c4ba8a4918e6 0x1e4443c4b19856e 0x47c10e83528f23 0xfbe1f789251492)))) (q (q (q (w 0x1d76535875d151d 0x1d7c2c4858711e9 0x23d61c08ad11bd6 0x2d7e42b83811089) (w 0x2f0643a837f10f5 0x2052611cec30e9d 0x3a4a619c7e3188e 0x18ec623c5c10b7e)) (q (w 0x18ec07e8dce98e7 0x1e4622b879081fb 0x358642b894b0fa5 0x1a1261ec0351879) (w 0x1e8c2888de99c1a 0x37ae414858518fa 0x1bd468b4df590ea 0x3b7c4768d108deb))) (q (q (w 0x1e463c888709ca3 0x39524d8c9b10c49 0x396e3218ea111aa 0x98c0a1806b1a29) (w 0x166445c861b1a66 0x119423183ef001a 0x20521f7ce131cb6 0x364643d87e31b22)) (q (w 0x117470985ff07de 0x21d21f7c0210f22 0x398e01087911cb6 0x29aa758c5751699) (w 0x21cc3f18edf8aea 0x21ec56987b10ef2 0xfbe1f78e631052 0x253a771c1fb04c1)))))) (q (q (q (w 0x336c5dc4ef59db6 0x16645768e6699b7 0xdc2298cdb0ae6 0x2494524811f06a6) (w 0x1d54542853302d2 0x3d8c72d8ad30f5e 0x21ec41485111c26 0xe343c880210aa2)) (q (w 0xfbc010855108c6 0x304e609883a95db 0x1ebc3aa8a85194a 0x21cc43d882915a6) (w 0x154422e8e6315da 0x1eba1f7c02107de 0x14445698aed96ba 0x21c25aec87b1052))) (q (q (w 0x2d7443843ef87de 0x2c243f743ef87de 0x3c62584c809108a 0x14445b843ef87de) (w 0xfbc2a6887496e3 0x23d442d4ca58042 0x398e4258cdb9076 0x21c43c8860f094e)) (w 0x841f78551194a 0x23c10c43ef88ba 0x11f 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,224854557343762),(9,118486831746674119514849304),(10,960664442732669702551944470537),(16,9150634525731852083386),(18,224855228514332),(24,222656339492894),(34,15827531609519291531283),(51,6288126397753543026389018359554098),(56,810737553594581141),(71,69521167556555820678529171),(88,616558824954601489610138919048),(98,93700606277036640299704379),(100,190836766385217720786925276730890736536163879287595154),(102,71335220530913798463791306),(105,544982288719847449),(111,12545227168736659046429),(112,1441185969377509405),(113,6491123774565774360724352868352029),(120,101167217778845),(126,633902377990606257510365479094),(129,3122275845893623452752409115719153539292037145),(133,4649007398022665322519),(135,130869688371029469389119510),(136,14698274980),(137,103371644043211582743494740),(152,65289410679062857648423062),(155,128656552321218),(166,881445952768691939758376714258),(168,1387137825644060713),(178,70124486750212318741995656),(182,107598382906339412232339474),(186,88255385108873683681992741),(190,14462706750640181534754),(197,100066833784994),(206,1333094629511577608),(207,628943061087708304366296563838),(210,9445872506752915439803),(212,65289669010055928265121957),(227,93095921997267403016724516),(230,69520097636384093220847669),(233,231454446280772),(235,66526158290973),(236,68727060529199),(237,1342104578082299938),(238,1053942376483864633),(240,114859537981652103437107245),(242,11216124833512066236456),(255,563009331009085466),(257,792373507637275007030577659936),(260,954852741670437013),(261,15975159617400802197542),(262,16107577515),(263,131954214576300),(266,846779546028302490),(268,8486331036854419472534),(278,1396148323836420118),(291,1878102211830980715),(310,124834799207891880714362903),(317,6752323574330410852500),(333,7822257256847622438975),(334,819747501359702073),(339,1535786853473886249),(356,74961259975859206752632996),(361,83568722632727),(364,22971509232241996432949276),(369,842268249215500451),(380,855784546259722390),(386,208915598319661),(387,1711436583582212125),(394,986389485746200728),(408,1765453939111059511),(409,76773504971112083230613572),(410,12544168813477774123045),(411,210015244214319),(412,210015244181551),(413,93696436745360302324047897),(414,122106156644342787438133278),(423,139650796044470),(424,131957302050973),(427,463908148705927209),(442,119860593524939),(447,69827377897575),(453,130305551278274),(455,572019282331549744),(457,1540278906216013846),(459,1540300897388191817),(479,812122518572179546708199587848),(483,544968543952085033),(503,76775386764217276029370554),(505,382843905034723349),(531,9445872506752915431611),(535,16107839691),(536,963885232645791938),(537,8560293671679284551816),(541,1148540514956066990),(548,4169450608248899756111),(563,119861130461347),(603,1139539913173852323),(616,3431499767861028945948),(623,138553297944788),(625,139654084772070),(627,1135028616360861876),(636,3505286745255513014302),(643,139652943790294),(645,139652943757487),(673,74962034712087604405026876),(681,2973817),(686,103371643980144688172294198),(689,13355951674954057596970),(691,12175278980096028401733),(694,27203708975719462916603922),(695,1531340433619353668),(702,11363446580123690835988),(710,202318529044525),(715,132507057873052),(720,138554573168874),(721,563012083076530224),(739,195720250826797),(740,1603407919570575428),(751,1148557009375535324),(754,1148557009912471767),(759,28991832114),(783,27985199154),(787,5192923326923729491455222891225251),(805,213859441066002),(806,1035896640953155644),(807,216058464321554),(808,26374594578),(809,218257487577106),(810,222655534088210),(811,220457182003228),(812,196819494158403),(813,188574633656412),(814,572015983461122086),(815,441403346721996836),(816,3514709),(817,3547457),(818,4686036004055584309303),(820,1914091971288031279),(821,8052849504285466541877236003528728),(822,213310356422684),(823,216059135492124),(824,217708402933788),(825,220457316237342),(826,222656205258780),(827,125731753507048062728749078),(828,213860246470686),(829,2878034374362090684444),(830,217708537167902),(831,129660762420795607546544150),(832,28454961202),(833,1391674414445535273),(834,28253634610),(836,3252501),(841,3449113),(842,3514649),(843,1544791303614152742),(846,28723396658),(847,3514711),(848,3547451),(851,3252517),(852,161082882932754),(853,3350821),(854,186930399191060),(855,9482747969503688581270),(856,3252519),(860,3449129),(861,3481897),(862,122608164495519),(863,3186987),(864,3219755),(866,1153058409308414153),(868,3383643),(871,3416379),(873,3416373),(874,3449141),(877,3547445),(878,2924855),(880,3449143),(883,3547447),(884,3383611),(885,3416411),(887,3219787),(888,4612194984015260459076),(889,107605171330660042675683368),(890,18740564065547416613814310),(893,486442641530626068),(894,3318091),(896,7220805239338911248834310493773852),(897,3252549),(899,3984938119418889068599),(900,3252551),(902,3449161),(903,3481929),(904,3187019),(905,3318097),(907,188022327468054),(910,508965585322131497),(912,4169428064409286533161),(915,66526628192329),(916,3449173),(918,441403346721996850),(920,314464578630037007611051024409),(922,3449175),(924,11806425146921314607145),(926,169328750534697),(927,1121523314298650777),(930,4575211414528438140956),(931,1711470125062791276),(933,1121523315104096440),(934,3800470670434516787241),(935,828761848514101396),(937,544994935116857380),(938,3449189),(939,12581008259530182959129),(942,4169450606049540628521),(944,231454110662694),(945,66527366152230),(948,3383659),(949,3416427),(951,3481963),(952,959367887847751827),(953,27984830499),(956,3481969),(957,11437373172956055117849),(958,463924641648795689),(959,20871659570),(960,4612194957624632320041),(961,8043600154838470156311),(962,100066833662009),(963,65289853509026811628535944),(964,122609909039255),(967,207266331328604),(968,9298208478321528496314),(972,1720444882952609847),(973,1711499815500619836),(975,229256563884092),(976,195720318378052),(980,3137905),(981,1720477324451766366),(1048,55617340003330373889319048),(1060,1153058409979224233),(1099,15704498285),(1101,100067638714425),(1102,100066833408057),(1103,828761848581218452),(1104,1044962120431902883),(1105,1761442),(1106,66527030607922),(1107,68726389317673),(1108,187475122028636),(1109,215509513912350),(1110,2877989338365145890834),(1111,1396148323836420134),(1112,13422469189),(1113,208915598770229),(1114,208915598811189),(1115,210015244214327),(1116,139104127639708),(1117,185272944148510),(1118,2761035),(1119,15704399981),(1120,66526762426390),(1121,195724143591522),(1122,3383607),(1123,196828286730278),(1124,3136257270044453732370),(1125,2804202360970796040210),(1126,210472778704296257388619669522),(1127,210472778704296257388619726869),(1128,9445881501855595847854),(1129,1139541013624758459),(1130,139103053766828),(1131,28413151353713248679927833),(1132,229254349103124),(1133,1764723158218520291320311362822164),(1134,102266796671027),(1135,14228717637),(1136,93695551328666912121307177),(1137,93694961032856553415655449),(1138,3481957),(1139,59380205125682),(1140,186926976696405),(1141,3481959),(1142,2941239),(1143,1396172513293557801),(1144,98966247743509),(1145,31133049939862585220587543),(1146,37480869836134408256135241),(1147,3088741),(1148,140201558532283),(1149,29620748841097194157408264),(1150,13245014472893621649444),(1151,1878133001713328188),(1152,208922914275453),(1153,14295515282),(1154,206720401080441),(1155,3121515),(1156,68726657990709),(1157,199019994112074),(1158,103366240927781),(1159,1121523314097201315),(1160,199019188805674),(1161,140203236319390),(1162,13356228766),(1163,12080996517),(1164,9298217480572712231082),(1165,195720318345252),(1166,1603335349118509092),(1167,3383655),(1168,208922913775676),(1169,1121523315238314150),(1170,1121496924677259414),(1171,1540287703517159503),(1172,1040449724912836774),(1173,572015983461122098),(1174,3137879),(1175,1612345298024849487),(1176,62129588174898),(1177,195719982514212),(1178,69823066983575850637877406),(1179,3088753),(1180,4300366067002191644385814308880443),(1181,3383679),(1182,69827109306424),(1183,9335110967619680190651),(1184,69827109044280),(1185,3615868116210773565476),(1186,1121523865061073065),(1187,3416405),(1188,486445390779555913),(1189,27808430067875769167003673),(1190,3136275286093304504340),(1191,67103500542403732950991004),(1192,230905831325749),(1193,1040432131384615062),(1194,140203907465374),(1195,1053944575775555645),(1196,544986138151518264),(1197,8707921659766699942043),(1198,463924643527991346),(1199,2548021),(1200,1153058409375523017),(1201,3137833),(1202,1153058408234655928),(1203,1121523864994226360),(1204,3416445),(1205,3121529),(1206,563016480049299512),(1207,7822248249101095469202),(1208,20737441842),(1209,208915598639163),(1210,1121500773102297238),(1211,544992186337779753),(1212,210564060905520),(1213,1139515171880214682),(1214,572008833682415657),(1215,1603350194404778020),(1216,1121515067961417897),(1217,68727597834293),(1218,3449209),(1219,1148554810352271576),(1220,24093122622),(1221,2548009),(1222,139104396091548),(1223,3416421),(1224,18740564065546316900859940),(1225,1153058408301519029),(1226,1153058409979633880),(1227,3137657),(1228,8523817022),(1229,1148521271623344282),(1230,24025817126),(1231,196819494158374),(1232,24025817158),(1233,3121493),(1234,28412966877251568434323481),(1235,4665449441077364333202283170553906),(1236,1144036913717919911),(1237,7527127368819182772372),(1238,1121523865061089461),(1239,11585118262331840045082),(1240,9445872508952072913077),(1241,210015244394575),(1242,208915598811195),(1243,29621818855846157553672233),(1244,1612347497383649353),(1245,59380540686404),(1246,10920981438528873594905),(1247,3383639),(1248,210562785665094),(1249,210015244501047),(1250,1603340847884443689),(1251,230905831366709),(1252,3137917),(1253,572025879401300030),(1254,77380440014875341092094105),(1255,1153058408301502617),(1256,25636626487),(1257,66526628192324),(1258,1040432681274597526),(1259,616549756904145202179428147303),(1260,3121273),(1261,66526158290964),(1262,828762948092846230),(1263,66527702040612),(1264,102263105233004),(1265,27716763698),(1266,25569280050),(1267,4612172461069388185650),(1268,121510263562434),(1269,136903761928278),(1270,136903760986184),(1271,72846340961471986796920994),(1272,70126220762173494508462216),(1273,1153060609002741948),(1274,14228742341),(1275,486442639785631785),(1276,32342123319915156160659483),(1277,104576031423286146071224363),(1278,1144036913717919918),(1279,112712626946228),(1280,196271215050844),(1281,563012082405703748),(1282,11363577188362316300313),(1283,208915598639157),(1284,208915598762076),(1285,1540287703718486089),(1286,8560226109437932273733),(1287,486442641530585108),(1288,1603340847549161545),(1289,1531274456545533977),(1290,206716306628633),(1291,101167216762901),(1292,1531270607113986073),(1293,896368328770778159954463834154),(1294,11437260579666835972118),(1295,84627943571731897357852680),(1296,1540278906014588953),(1297,1441185969377484837),(1298,106663836426386),(1299,693268487515769358554996326420),(1300,195720653922372),(1301,28186763326),(1302,20871897150),(1303,4685752248689140056102),(1304,571987942693027878),(1305,954862088324022309),(1306,101167217803325),(1307,1540282755446349903),(1308,208915598762044),(1309,1139547611097522360),(1310,195720251088973),(1311,13208332681418425950249),(1312,11437247068318063804438),(1313,93694961019345754533543961),(1314,1603350193397932105),(1315,1121499673590669476),(1316,1121500773102297254),(1317,855785096552456355),(1318,1058450378587398298),(1319,209464213651492),(1320,59380204978212),(1321,25233924121),(1322,1148557009375559900),(1323,1148557009375559868),(1324,11437553330685045260313),(1325,1044962120432017571),(1326,1153058409375244457),(1327,1121496923871953046),(1328,227055728287797),(1329,62129588174889),(1330,140754467790941),(1331,11364045560524539576356),(1332,186923151433801),(1333,202317723697193),(1334,1540282755446136857),(1335,544986138151419924),(1336,66526292525078),(1337,10920981429183024775176),(1338,208919893876828),(1339,3800452668132514504777),(1340,3615985224644760625177),(1341,2810167),(1342,1414164371814653978),(1343,196819494035491),(1344,544986138151395353),(1345,242661940067096226279310377001),(1346,3449191),(1347,1724937488067649577),(1348,4685896363877215911974),(1349,139103053717676),(1350,463924641380319273),(1351,1612345298024587305),(1352,1121523864994128056),(1353,197368511897668),(1354,8523817054),(1355,1153058408234393753),(1356,9445881501855595815086),(1357,140754467790909),(1358,1558330689530331227),(1359,1387141674270367780),(1360,196819762864198),(1361,11363464596172608782377),(1362,9187446923243293974664),(1363,563016481123303480),(1364,25569517662),(1365,210564866080828),(1366,68727060529200),(1367,4685981960859116068919),(1368,14056689230934203318308),(1369,3121511),(1370,7896017195047189905431),(1371,563016481458847800),(1372,1711436584052023349),(1373,4612194984015730016298),(1374,1711436585461702748),(1375,4464494909192990515237),(1376,463924643997868102),(1377,463924643997868105),(1378,140203907604699),(1379,140754468831293),(1380,4685896380919646142489),(1381,69824827482182),(1382,572013783833829449),(1383,1603343596931948585),(1384,196819494297673),(1385,25636626491),(1386,101167351193639),(1387,572013783833624614),(1388,572013783833690174),(1389,959370087072440473),(1390,13134644792563941941321),(1391,202318529044560),(1392,8523817015),(1393,23019380830),(1394,15238762559019636187170),(1395,563012082002993225),(1396,1657386792527724585),(1397,1603343596327903268),(1398,210568691335227),(1399,441403346722037796),(1400,441404446367858738),(1401,846777897163530409),(1402,486445388564701225),(1403,15705358435),(1404,109414226288823),(1405,117661167575234),(1406,70730351792736862132076698),(1407,486442641530626098),(1408,84632186827289051451801620),(1409,140202699579566),(1410,102266795630643),(1411,140201558532279),(1412,628933992889538451656137211989),(1413,572013784102125630),(1414,4340881364374100580632849967185979),(1415,103371644043204984465768502),(1416,1040435979809480854),(1417,1040435979876753577),(1418,107606351922296704683540516),(1419,1080980467190964308),(1420,347129391146205195922565300431830515998866),(1421,1058450378654703779),(1422,1711436585461702709),(1423,210564866211900),(1424,1724930340168327193),(1425,7822104082230603603991),(1426,9187383865151929393302),(1427,855787295844130979),(1428,1153058407294771353),(1429,116560313409685),(1430,486447589332951090),(1431,1053958868621434964),(1432,129205234262191),(1433,3121495),(1434,1711436585461702716),(1435,1540300897656692806),(1436,1067481766225600674),(1437,1139539911093215405),(1438,8560329686730864517286),(1439,995399983871516829),(1440,563016481123041336),(1441,15532428756830967447588),(1442,127558852329543),(1443,579420018833505913784975048760),(1444,207273646833789),(1445,9445818463007429746864),(1446,572019282331287593),(1447,1135019818724262044),(1448,13135225823437870047300),(1449,11806997163447685677088),(1450,8633891473697612832933),(1451,210015244501051),(1452,196819762864166),(1453,11745394851),(1454,139650460467303),(1455,1144030867007455301),(1456,11437260581316170539046),(1457,139652608213087),(1458,98967321780281),(1459,126458199302230),(1460,27985240114),(1461,208919289897068),(1462,126458065084500),(1463,186923151433805),(1464,56628808687657),(1465,25703497778),(1466,4685914399166714798130),(1467,228706942173243),(1468,1153058409375260825),(1469,155585324793874),(1470,1022571117394898338274941296699),(1471,229254751543349),(1472,66527366176821),(1473,1153058407294886041),(1474,136905372803174),(1475,1603340846676647972),(1476,1144016572148334655),(1477,27505866598602031528951835),(1478,1153058408234410137),(1479,1153058408100192409),(1480,1153058409979633848),(1481,70125556787483129102762137),(1482,11437553315291949621270),(1483,11806488226453155913769),(1484,21542985787),(1485,995415378645057725),(1486,32039412254177979615510556),(1487,202317723467817),(1488,1612347497383387177),(1489,2679109),(1490,968378385838825625),(1491,11806461204855593074729),(1492,1603350193397997645),(1493,1153058409375523029),(1494,1711554783766814749),(1495,170978017976361),(1496,186923084324941),(1497,1153060608599883932),(1498,1603340845535633449),(1499,1630361895557505066),(1500,1139540462862434485),(1501,11363577186163293044765),(1502,1153058409308299417),(1503,128657222557782),(1504,139654083879015),(1505,136355146301539),(1506,27717001278),(1507,92367500042293),(1508,139650057699387),(1509,1794132),(1510,99135717629538678218235929),(1511,10330559518033947336712),(1512,128654940856372),(1513,210015244443727),(1514,255041340459950029028301619241),(1515,58830784872498),(1516,1531274456545533971),(1517,1540282755445858323),(1518,563012082740985892),(1519,25569517630),(1520,1769983380348567580),(1521,28253265955),(1522,1603350193733214249),(1523,940872817863730640681400000556),(1524,855785096552505507),(1525,1878052727767515162),(1526,1558297154224234522),(1527,129208120098974),(1528,15772475550),(1529,17047396447),(1530,28253675570),(1531,24026341479),(1532,7969822189045649948808),(1533,3121463),(1534,15532428756830967447572),(1535,881511234947454604767563980841),(1536,196819493920803),(1537,837769594772381754),(1538,1657386790648651824),(1539,1121528813870317752),(1540,13134590733973505613865),(1541,7017946483097062294205434597572642),(1542,226511610380409),(1543,2988723862498156314652),(1544,229255355883570),(1545,1603391426090852437),(1546,207265526022224),(1547,1153061707239243959),(1548,572019282264440900),(1549,1747441190875791432),(1550,1896072074280755273),(1551,1067457028019355804),(1552,11806425148020893351983),(1553,7158165462447820128407),(1554,231453036691478),(1555,210015244476495),(1556,11363464596172608577555),(1557,11437233557518980341782),(1558,196826943512649),(1559,100065961246871),(1560,1148521271623344298),(1561,6715371516294735913019),(1562,107605761626473150496022564),(1563,15532644931812305838116),(1564,14020088505351744897096),(1565,196270409744425),(1566,139654084739231),(1567,1896084169847906345),(1568,8744810636617775857818),(1569,1342104577746755623),(1570,544997684567212088),(1571,140203504689335),(1572,104466155413658),(1573,115763945468106458602471492),(1574,3615841092413986062358),(1575,139101912670389),(1576,31133049908326391303356434),(1577,70126184012817579273388168),(1578,1121513417821560985),(1579,208915598639149),(1580,14966595740),(1581,3136257265096450080786),(1582,1148550411768807611),(1583,1121515067961442473),(1584,7969822187946138304648),(1585,4169450583507002105897),(1586,31133455808768451767844889),(1587,445898147504554002),(1588,1153058408301404313),(1589,1153058408234295449),(1590,26106159122),(1591,65289927187889774153334920),(1592,544994935116832809),(1593,1153061708111790263),(1594,1878069770264944690),(1595,11437553313642615029798),(1596,1387139475112869933),(1597,68727597793340),(1598,208915598770235),(1599,202317723697199),(1600,11476992165),(1601,186922681638989),(1602,481941788668895273),(1603,8120975410),(1604,13245014476742516326422),(1605,68727597662268),(1606,12175256455500821782597),(1607,3800452665382594338869),(1608,463922444504735794),(1609,103366642884635),(1610,104579020214661951943041087),(1611,856739739850376759401481732117),(1612,229256563843149),(1613,229260389007419),(1614,104466155430042),(1615,230905831194677),(1616,37782326334113491792052244),(1617,235302669836338),(1619,1121523315305283753),(1620,1396163716932083743),(1621,792319406362154828956076138533),(1622,38386752472029849033523238),(1623,20871700530),(1624,14130777986337360748585),(1625,139650796011678),(1626,1612345298024915023),(1627,1058450378587496602),(1628,1157565308880224491),(1629,1531292598890307604),(1630,1139547611097522392),(1631,1711436583985127484),(1632,1139513522209980564),(1633,186922681573396),(1634,101561870416186148748034056),(1635,229254751510547),(1636,1441184869865873447),(1637,567611759402302397920349338256998538739749),(1638,229254751494163),(1639,4612172441276031369264),(1640,563012083009364009),(1641,1148550411768807614),(1642,210015244001311),(1643,1148557009375445182),(1644,1720444882751512638),(1645,64684910605520627781288021),(1646,1540300897656692758),(1647,126455112851618),(1648,1148536114761744543),(1649,1540281106178498585),(1650,104465886920727),(1651,1387139475112828948),(1652,117658147291287),(1653,25502392365),(1654,968378385838825631),(1655,1612415124798767202),(1656,1387139475112747028),(1657,2804202359321729925138),(1658,103373488145576027773673492),(1659,1612345298024521769),(1660,8458334294923697749305289750249512),(1661,210015244501023),(1662,210015244443679),(1663,9187325324954648723604),(1664,8154442768665032343698),(1665,62266837902638546922160274),(1666,1144046262452740270),(1667,131954080358574),(1668,981897982089142466),(1669,8121049138),(1670,210015244476503),(1671,4169315483214023999516),(1672,6288116494234483464275679225823288),(1673,594280738954618922648581144628),(1674,7896035226495579521170),(1675,1396149973036736550),(1676,8043739782374401204373),(1677,544997684500004920),(1678,11363685296194319745077),(1679,77380440019353652018593846),(1680,15532464787827211018276),(1681,1153060608600146101),(1682,1153060609002799291),(1683,130306960498860),(1684,14698168466),(1685,1794210),(1686,227055460081734),(1687,1121523315305259177),(1688,210015244132399),(1689,1067465274222354596),(1690,112162871140533),(1691,918837140670292132),(1692,1062978718233223331),(1693,954870333856481429),(1694,1950092727538876464),(1695,199019188805706),(1696,1139515171880214698),(1697,1153058409375260841),(1698,1153058409979240617),(1699,837769594638147638),(1700,23576045938032805247467550),(1701,107605761446326966176481300),(1702,27717001310),(1703,4685914397519326462002),(1704,29621892593281207156228121),(1705,1860043277261791305),(1706,1711436585126027341),(1707,14646948997100780822546),(1708,195721459228708),(1709,986391685037899923),(1710,66527030706212),(1711,8560081976655388672039),(1712,5152256971848011428145797326610482),(1713,569516497928940579173858312344),(1714,66528037658660),(1715,103371644043178590817992759),(1716,13825794206),(1717,1657386792527847503),(1718,25636626479),(1719,227057674674255),(1720,1657386792527568941),(1721,1711570176929833005),(1722,1540300897387798553),(1723,93090424327065744601022489),(1724,563016481458552877),(1725,911225422852338103480599773232),(1726,68726724927529),(1727,855786744746107034),(1728,1121523865061089433),(1729,1697925783156621341),(1730,208915598581789),(1731,14094852773211955453983),(1732,1612345298024800335),(1733,1153060609002922204),(1734,1896072074548928553),(1735,1878060425422848042),(1736,139650191917159),(1737,1747458785142210588),(1738,25233924137),(1739,94569275646117),(1740,101167216959525),(1741,14021128878653820608619),(1742,6641602579141110317219),(1743,9187564043225441697945),(1744,207265190436932),(1745,1720571878760570927),(1746,195720317820963),(1747,11437233557519181594646),(1748,7822248249101296885912),(1749,229254349103172),(1750,959370086870974617),(1751,103912238424172),(1752,1139540462862295221),(1753,195719647174733),(1754,1396185707164639270),(1755,1711436585125765173),(1756,959366237774971033),(1757,11806479219253901189161),(1758,93090424327065194845323289),(1759,968374537346662553),(1760,1148520721666203814),(1761,10920801280799883427865),(1762,1153058409375523015),(1763,70125113957525223174881433),(1764,76473229060259465408258235),(1765,70125667485961969869537416),(1766,77380550735813898563551256),(1767,1080992568866095295),(1768,5050889501158213557734320394002586),(1769,463922444504588341),(1770,855785096552505513),(1771,8560118005452542083121),(1772,119860995530845),(1773,195720318345284),(1774,208919692550236),(1775,93696215596118193891401783),(1776,860289795624386711),(1777,100066832883765),(1778,779216205366214819),(1779,563009333626634290),(1780,231459681370210),(1781,837768495126945895),(1782,486445390444011593),(1783,572025878461775931),(1784,572025879401316411),(1785,572011035054555186),(1786,1080966177230921831),(1787,109414797284651491472007266),(1788,10404224894390134603803),(1789,1612415123858407511),(1790,75263602169766953224446100),(1791,231453372358724),(1792,74961407666921880757280905),(1793,911158025053292038076533817372),(1794,229256563925051),(1795,66527634612279),(1796,71335294313368899676373162),(1797,837768495126519860),(1798,12483723315),(1799,963877533245440151),(1800,9445872505651323117724),(1801,1153060608600137909),(1802,1630362445917511754),(1803,25703538726),(1804,75264155603631956639121576),(1805,1135028614817333413),(1806,968373986047230103),(1807,126456052383783),(1808,1144046258962169919),(1809,927845989125177494),(1810,1148540515224502446),(1811,1067456477927940244),(1812,9445872488607349317780),(1813,7859141737248313286809),(1814,107605761603952953134563373),(1815,132506923417758),(1816,16175161502),(1817,626463553862685261213461602450),(1818,1396185707164540963),(1819,68726657876010),(1820,1744982),(1821,1148557009375371451),(1822,990910679572709445),(1823,76775312801574203954585758),(1824,963870384338944063),(1825,264946674347497482404600463388),(1826,139101912670395),(1827,959370086870974621),(1828,65893504672012992762839186),(1829,846777347407683748),(1830,1139510223138218132),(1831,69825565515829),(1832,4746653364356956512055688128086072),(1833,8560329699376322068646),(1834,1153060609002799285),(1835,1121499673456353443),(1836,1053959968133062742),(1837,1139547611097424053),(1838,1153060608667197621),(1839,1148554810352115913),(1840,1153060609002741941),(1841,64685353669658016475832410),(1842,100065759666233),(1844,1121513418693992617),(1845,136901614297225),(1846,1042376646128230051851327168562),(1847,12765709898993914953754),(1848,1040432681274646678),(1849,17114734750),(1850,17114652830),(1851,524942193923181557990164701330),(1852,855784546662473897),(1853,72544109294885952004866184),(1854,25637109887),(1855,563012083076522025),(1856,1040435979809628329),(1857,1040449724174753942),(1858,5050864751123136243077158024700050),(1859,16175128734),(1860,1558357077809397851),(1861,113262516986039),(1862,1148544913002389655),(1863,9408663729243554046105),(1864,1148518521434792083),(1865,1148531167496429742),(1866,70730388551099426396192927),(1867,196270409736233),(1868,62129588052009),(1869,1148557009375371445),(1870,70125519893996081396629640),(1871,1873549127871553561),(1872,1153060609002479789),(1873,2974055),(1874,102815747006615),(1875,104465954168871),(1876,1711506409349611612),(1877,106663500800151),(1878,1139540462862434491),(1879,9372026982010365313192),(1880,572019282264178729),(1881,1121499673456353444),(1882,8376877828248317702314982128320540),(1883,74962256307203669542961260),(1884,93700237423229859704143944),(1885,7600900822769125843102),(1886,8634031088584394416212),(1887,208922913775708),(1888,7822239234750920949799),(1889,106663500767381),(1890,64685132263725575039074459),(1891,233661656743974),(1892,1053942379637956658),(1893,1053968770869780564),(1894,534854176828936405283429826696),(1895,8486457137094229745748),(1896,995415926924337325),(1897,508965585456373801),(1898,9372080998817211940988),(1899,12483289151),(1900,139651869827258),(1901,990912328102305951),(1902,12214296627),(1903,202317723689001),(1904,210019204644991),(1905,1067456478129332397),(1906,1657393389933256752),(1907,7748766872050261587590893558546460),(1908,138554573144173),(1909,1148531167496462510),(1910,1139539913106489500),(1911,231455587131428),(1912,138552223965370),(1913,382846104058011673),(1914,67103500542403733286764700),(1915,1144016572147818555),(1917,846776247090618516),(1918,14020606488585171869788),(1919,1711470125062791260),(1920,959373385405841557),(1922,69825565540402),(1923,572015983460859954),(1924,11806461176817845182512),(1925,9372067513858598183086),(1926,918837140468826260),(1927,121510733447365),(1930,4381458567216062779299190237462664),(1931,140203504550046),(1932,139650460450984),(1933,824258248618221716),(1934,74962256064002689709572203),(1935,824258248953856148),(1936,121508182917277),(1937,1116991672023973949),(1938,1135011022027137180),(1939,113262516879511),(1940,5152326321881675633140641840980141),(1941,164381417816082),(1942,1139532216458059970),(1943,8633923006041897058458),(1944,69827377725499),(1945,75263454537274165730443410),(1946,68727060529193),(1947,66527702081572),(1948,1035927976698961979),(1949,140203504812190),(1950,11364230276286700634171),(1951,12483289209),(1952,579425458335557319527531774011),(1953,108205576281092440229429300),(1954,3137899),(1955,92369178271801),(1956,196819493969961),(1957,1794134),(1958,8892389109850718036131),(1959,91817341935672),(1960,584378731015118026148848926885),(1961,1022568093936507034699261296668),(1962,9445872506202220093627),(1963,1058448727910678691),(1964,13134523170631635591189),(1967,27717001275),(1968,131957100691615),(1972,126455917600820),(1973,102766516906484831129141302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2441063,get4 s2441063 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2441063 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x235462781fb0c45 0xd4477a4ca589ae 0x399e31e863b0c42 0x273407e82b71ac5) (w 0x373c21c8e67194a 0x18f472d8e130c76 0x3bd63c8802107de 0x313c77a8e4b01f9)) (q (w 0x10e473384d7194a 0x18ec72d8e131b9e 0xfbc3c880210c7a 0x182405684a09deb) (w 0x3be43018f149df3 0x378408a846500ea 0x177c26c8b07069a 0x152c2f285b5003e))) (q (q (w 0xfbc31e863b043a 0x1d677a87910042 0x1f522efc21d1e2d 0x1ddc5bf8de194d6) (w 0x5a4299875f150a 0x15d44004f039a2a 0x14cc3af8b7f1e23 0x3c0e68a81691e06)) (q (w 0x1fe43ef8e9910bd 0x117478188709e27 0x31cc43a846515ee 0x3bd403a85571706) (w 0x1e4401083ef0c7a 0x1fcc74c882c9e07 0x31cc43a8f030fb2 0x8431e80751dea)))) (q (q (q (w 0xf42781c3ef0f22 0x118c7968f030c06 0x373c21c84351cce 0x2e0c48a801b18e6) (w 0x1d42ab863b0696 0xfbc3c880210c7a 0x200c5d780c49e07 0x3163f4882f10fe)) (q (w 0x2ebe11581551321 0x31446e8f158fc6 0x2ecc1768f179a26 0x18ec07e831d09b2) (w 0xa2477a80751e06 0x1e441f7863d0c12 0x15a425f4f5b8042 0x3d6c7aec63d0c42))) (q (q (w 0x18ec10e834d0236 0x1d431e8f0301fa 0x3d6e3c8802107de 0x344c24f87851e29) (w 0x13645d982ed1eb6 0xd3408d80c51eba 0x155c78188dd01fa 0x18ec10e831d00ea)) (q (w 0x1e4401083ef0c7a 0x25243fa40759dea 0x1cb2062c7ff0fee 0x189c6954d138702) (w 0xd2c10e88d50bbe 0x843c8863d0c76 0x7f406485a48bbf 0x1894232846313fe))))) (q (q (q (q (w 0x1e4431e85df0c42 0x326010854d08ba 0x21441c08a9315a1 0x21c473188611082) (w 0xd3408d8f5d0982 0x153422e80c901fa 0x183c25380750aa2 0xfbc31e863b043a)) (q (w 0x115c77a87910042 0x21cc64288148043 0x24e203ac7fd0fc6 0x32641288470a22) (w 0x98a1f7c5111a25 0xb1430545df91d2 0x1ca3c8c4970c4f 0x25ba49cc04901d6))) (q (q (w 0x11942318d15144a 0x32160fc802c9527 0x344e5ab8b7f0f59 0xe6c41483251615) (w 0x144442d849f1076 0x2962585c87b10e2 0x296611e861f0dbe 0x1f1c52c8a931029)) (q (w 0x182a68ac85b1052 0x14440108d151616 0x39f2585c87b10e2 0x2c2c3fe8b7f0f5a) (w 0x21c443d85111052 0x2dfe5fe8a2a9617 0x2c2a5fec2a100ba 0x29643e34b0b88ba)))) (q (q (q (w 0x296615b82c3102a 0xc9452c8e0d1e09 0x20a443d885b0a22 0x296622e8b0b10e2) (w 0x21c2585c49f0c15 0x9525e0c8791782 0xb142b7861708d6 0x1f8c392879d0da2)) (q (w 0xbd42bd8af513c6 0x21c44398e0d0ffa 0x16a457b884b1052 0x190401086070512) (w 0x1df43f1461794b2 0xb044148871102a 0x16a457b8617056e 0x296432080210c0e))) (q (q (w 0x238c4778dcc8c2f 0x17bc47586e715a2 0x219440f823d0d02 0x185c4198883182e) (w 0xa2418e85a915ee 0x16d4010845d0c0e 0x185e52c86410c76 0x1df630b8df510e1)) (q (w 0x52c24f846512dd 0x1d5456e897f1076 0x21d42c28c7d0f46 0x185c425882910e2) (w 0x29663be80210c16 0x20a4619cc3310e9 0x296416082b70c2e 0x247230bc8710efa)))))) (q (q (q (q (q (w 0x185c43c477d8296 0x1f24779883c8c2f 0x290a52cc7ff0fca 0x2ff2521c23d052a) (w 0x181a5fec2f5046e 0x290c3e34c7d856e 0x373616286069a2b 0x37d614582950f71)) (q (w 0x18325fec32517f9 0x127c6fe460d858a 0x17414788da9bfb 0x2c8e591884691b7) (w 0x1f1c17788db10b5 0x20546268b23156a 0x2ad646e8af71052 0x3cf2064c0c91099))) (q (q (w 0x1b443738d11134e 0x2bdc46e8a610bde 0x1ffc4d387f89647 0x269e57b88dd1646) (w 0x1f641ab83811045 0x269c41587f31016 0xa24162849f0192 0xa2431d831d156a)) (q (w 0x8431e86050c0e 0x185c72d85a90bca 0x269e53086d08193 0x18ec2da8b070191) (w 0x3f4064c6170c7a 0x1f1a55ac6170c7a 0x212c40a87fd11b6 0x3c5a591c8dd10b6)))) (q (q (q (w 0x2ecc1768b23058a 0xd3408d8f5d09b2 0x18ec10e831d156a 0x32422e86070512) (w 0xd3630b80210c7a 0xf4c21c8f0f1ccd 0x11746e784a1086a 0x39ac5bc86050192)) (q (w 0xd2c48a80210c0e 0x185c31e863b069a 0x185c31e834d18e6 0x384c15b80fc869b) (w 0x18f430380c9069a 0x3582064c6170042 0x6bc14487fd1e0a 0xbb40fc85d10436))) (q (q (w 0x263411786231696 0x2bdc26084d911aa 0x12fc21c8afc81fb 0x18944c6859d01da) (w 0x2f220d7c6430c42 0x396c32181af01fa 0x32401088291dee 0x3f630b8e5b11ba)) (q (w 0x8be2f58b4b089d 0x8ba03ac07510e1 0x23544c6862303ea 0x1d21a6c4d709b2) (w 0x3f40d7834d1652 0x185c72d86430042 0x86c04a828680eb 0x17442328033043a))))) (q (q (q (q (w 0x263431181f51696 0x2de40d784d911aa 0x185c321802100ea 0x64203ac45d0192) (w 0xb1c1e681b1096e 0x17ac0fc86070c0a 0x396c1a681f50b5a 0x362c2c9862311aa)) (q (w 0x127c30240fd8c86 0x190c6c5834d01fa 0x3f46a28f1881fb 0x843218e5b00ea) (w 0x3ae203ac0c90c2e 0x125c30540fd8702 0x1b8468a88148323 0x2a4a0d7cad30f5e))) (q (q (w 0x104c2d2434d856e 0x8f43bf8a42889f 0x219c41a87d31042 0x17466b388168b3b) (w 0x21ea55ac2c31615 0x144443840c98192 0x144472787fc9617 0x2c8e06488711052)) (q (w 0xd3441481af10b5 0x2c8c55a8b230192 0x398c43840c98042 0x324253860f10ea) (w 0x1d622e80750c2e 0x2292064c9e51dfd 0x2c1c66b41af95ee 0x3324299434d8b6a)))) (q (q (q (w 0x2ad60fe8d268c2f 0x1e221b6c36d1a11 0xfec646448d891a 0xfee1fd85668f13) (w 0x38e22b3c2cf1ded 0x8d45204b2388f6 0x2d2e28c8cf69483 0x38a24d5c02b1355)) (q (w 0xcc74a4c4d8056 0x2b2e1cf8aca98e7 0x1bd2646ce3301ad 0x48c63946f58516) (w 0x23e003808e98e7 0x236a549c45d1525 0x1c64648db846a 0x332603a8876991b))) (q (q (w 0x34262c481571235 0x2402688c05f08dd 0x1f1a68ac23713ca 0x16a468a4d27940a) (w 0x35865ab887a9a2b 0x8dc68a86850f5e 0x22d268ac82909d2 0x8dc4f188750f3a)) (q (w 0x2f640b64d159a2a 0x345668a882897b3 0x359e2a5849f130d 0x3736321854d1b99) (w 0x8dc502873d0f6d 0xbbc5864e2985de 0x2b146644b0d9072 0x16745b987aa9c67))))))) (q (q (q (q (q (q (w 0x21e45e486431a8a 0x22622cec2370492 0x2f242ce8dcd1a26 0x345427482491c66) (w 0x2994293459d9992 0x16744144d13931e 0x38ce2a88d428b3b 0xaec71984a10c11)) (q (w 0xbbc4d288149cc7 0xa843dd4e678f8e 0x398c4d38e288f77 0x21e442d863d1cce) (w 0x332468a884b09d2 0x398e5948cda934f 0x2bd42ba85c11e81 0x374c17780390fae))) (q (q (w 0x21e431e88751cc6 0x29dc68987329ba7 0x344e42083811416 0x398e30f873308fd) (w 0xd240c1828500ee 0x2e0c5bc85570072 0x374c15e88790c7a 0x269c42d84a7046e)) (q (w 0x345427484ff0a02 0x60e664859d1096 0x60e0c18e4f10f5 0xa1639e895f11dd) (w 0x1f4a0c1c1831051 0x22a4509459d9426 0x60e0c188709153 0x257e43d8acd1075)))) (q (q (q (w 0x18320c1cb0b0305 0x60c43b460d8a9a 0x34fc51e83e28307 0x269e562807487c7) (w 0x13a443d8aed16ad 0x48421f8038958b 0x27f43fe8ac512ea 0x269e03a89a70a16)) (q (w 0x127c40a8a790f8d 0x30cc42d87fd1302 0x2bc41cd883a94f3 0x21e453c885b1dba) (w 0x1a1e343806094f3 0x251c4b48a750bbd 0xd245f48d2a94eb 0x13fc3fe82b70072))) (q (q (w 0x269c53c80750a02 0x290a53cc07509d2 0x181a53dca6d14f6 0x3b2441d82c10aa2) (w 0x21d4709823d11ea 0x183c25387fd102a 0x27345494ac590b6 0x23d46894aed856e)) (q (w 0x1ff45768e331076 0x18f4562860f094e 0xd2473c4af189d2 0x18f43fc803915da) (w 0x29e431e8ac515e2 0x269c03a84ff0a02 0x60c4258b5d134f 0x21ec1928ad694f3))))) (q (q (q (q (w 0x13a43fe8a4902d2 0x269c03a850b13fa 0x20a40c1884b14f2 0x1d6438851110e2) (w 0x21da0c1c72908dd 0x26c452a407580ea 0x18fc75088d5134f 0x27f611e8b749363)) (q (w 0x19042db8eeb0c75 0x29e62db85b51c4a 0x2052562c5f100ea 0x8d46f34aed846a) (w 0x22c6458846c95e3 0x21cc31689c91471 0x152c30549c985fe 0xfcc1294b5d893e))) (q (q (w 0x8d41958f0496eb 0xbac0678ec497d3 0x271431787e3063a 0x1e740dc87551276) (w 0x15ec51c8e370f46 0xaf45ae88b09867 0x1e8c3948a130f8e 0x33c71748b1940e)) (q (w 0x340e88e8b05d6 0x30cc439846308ca 0x144417f8be9102a 0x21ec2f8807510e2) (w 0x30ce3fe8879158a 0x33261408dd1050d 0x32c0978dfd0629 0xaec26084bf1656)))) (q (q (q (w 0x1d544e287e309d2 0x37b43d183db1076 0x21cc2bd8a391212 0x205445885ab1392) (w 0x21c428882ff17d2 0x212c01a85f100ea 0x216c562887b1866 0x188a458c7fd10f2)) (q (w 0x135c26c8e45131a 0x22c4484c6431a4a 0x1a12458c5f100ea 0x5a429949c9846a) (w 0x272440782bb1b82 0x1e8c5428c3f0fba 0x21442c28511116a 0x2b162f88075109a))) (q (q (w 0x189e24f85510c4d 0x8ec46484cf08dd 0x25fc394868507e6 0x16143aa85110a4e) (w 0x21c443a858512a2 0x34aa1f9c8b1158a 0xd1c4a8c0cf149a 0x2f041f98878958b)) (q (w 0x18821f9c7fd1162 0x40c23f4c339eaa 0xe0c1cf8d091776 0x1d44368868f0e66) (w 0x278c30f88e717ae 0x1f1c144823500fe 0x38cc5948607102a 0x40e42d81930aa2)))))) (q (q (q (q (q (w 0xe7c1ce83f90ad9 0x1dd45508e150bb2 0x8e411d891f0ed2 0x2b3c38e8751131e) (w 0x336c08187e30456 0x216c43a887311ea 0x18f4315860f10e2 0x22c4253884b15ee)) (q (w 0x18f461984270ae6 0x1ff41f985f100ea 0xfe661d89c48207 0xcbc11d82fd1321) (w 0x1c1433c864b004a 0x30041b383850dfe 0x14ac67b89a1125e 0xa7c2888755150a))) (q (q (w 0xfe42c485870456 0x15b64588874884f 0x1f1c02e82a10141 0x5c3058077093e) (w 0x205433382bb14be 0x8d41ce81690c96 0x2f8c4d0899d0476 0x14443498a850d0a)) (q (w 0xc5200bc5510326 0x205415d860b093e 0x5c3d7862f0656 0x129c66d88f50aa2) (w 0x542be40178c1e 0x8ec1be864b0cda 0x1a145f189330342 0x14443aa86b90daa)))) (q (q (q (w 0x22ea00ac155053e 0x18bc5e98447065a 0x1ddc3d785db19fa 0xfe42c38589002a) (w 0x23d400b87e30456 0xfcc30784a710f6 0x21c42b6884b0206 0xc5200ac7fd10b6)) (q (w 0x8d463b40178576 0x1f7414f880f1d82 0x14041a3863a8143 0xc561ce86588207) (w 0x3d421f9cc4903a9 0x32c45c8f331e52 0xc346a08e5705d2 0x34ac5e081d1000e))) (q (q (w 0xfe62f88075002a 0x16fc2e08ac50071 0x17c403a83f90adb 0xba47a68d3487f3) (w 0x16b42d58039019e 0x541fc8d2b03a2 0x21c21fcc5f100ea 0x3ac43f1457d9b22)) (q (w 0x16b643a88730b57 0x3cca271c3f909c5 0x235465281f11ab6 0x18f4311862506a2) (w 0x90432945d9861a 0x1a143388a7f0cb3 0x1e8c114875f06fa 0x168c67c84cf0c9a))))) (q (q (q (q (w 0x21cc40a88790c26 0x64c124887110ea 0xdf479581da8ccf 0x38dc2d18241047e) (w 0x205443c8de71406 0xfdc333887510e6 0xb3c25382ed1a6a 0x138c2ec8ee915ee)) (q (w 0xfe42f88075002a 0x199e1a18a4a8b47 0x212c6958e570b46 0x542f880750582) (w 0x370466f85a389c6 0x17c403a84e3056e 0x10d40664693802a 0xf9c25c80a70c16))) (q (q (w 0x2c641758d371ac6 0x2c0a3814304f6 0x37044ba8693000e 0x17642d082b70686) (w 0x17c403a801509c6 0x1f8a053c5a307f2 0x2bdc43888150eba 0x138c2ec8ee9019b)) (q (w 0xfe42f88075002a 0x29e43a80a70b46 0x9ee439857b10f1 0x37b441d8b5d002d) (w 0x29c72d82c104f6 0x5e438801507f2 0x395c32983650019 0x1334176867108ca)))) (q (q (q (w 0x18443098d8519d6 0x1eb4120823f12d2 0xcac2bd862f1e0e 0x21ec439881510f2) (w 0x29c72d83f9002e 0x212200bc871002a 0x5c42544e38c82 0x5e00a80a709c6)) (q (w 0x21ec43989d710f1 0x396c1fc8871056e 0x5c2be8015014e 0x29c2f8807514f2) (w 0xc7456b401590b6 0x5622e8014802f 0xc6a053c08b13b9 0x8440da43f983fa))) (q (q (w 0x17660fc81668b47 0x1a4e40c85751035 0x200a382c28b1439 0x1c143fe48b19e22) (w 0x18a42108e4491eb 0x205419588f493af 0x206c74c87d691eb 0x1f524eec7f11032)) (q (w 0x1f9250ec28b0526 0x2a8253cc87f1dbe 0xcfc6ea4ac59312 0x15cc30d8df695af) (w 0x30ce75e88509633 0x2b1253cca7910f9 0x21d2562c8730656 0x304e439884b1826)))))))) (q (q (q (q (q (q (q (w 0x201c4488e990fd9 0x2c743fe48079116 0x30ee43a887910e6 0x1e4261fc2bb18bd) (w 0xbbc5024ca58aa2 0x20a442587c70ffa 0x344e3d786d519f3 0x11420c8c2c30321)) (q (w 0xf561eb83d5082a 0x8c21ebc7610f45 0xba2118c5eb0422 0x15343c84215842a) (w 0x205447787e2882b 0x124c62f47619052 0x8d41458ca09a2b 0x1f241bf87cc9943))) (q (q (w 0x356e11a8dbc86ff 0x2a7a6decea30abd 0x2b0c52c4dd18da2 0x37562ab86049ba7) (w 0x34a623281cb1a51 0xb1c3034ded85d6 0x2c7e58f86309bef 0x32c0688c811e65)) (q (w 0x12fa068c2e705ca 0x34d416f8ab50826 0x37f668381b685bf 0x15825b9c23516e5) (w 0xdfc3e84e138a32 0x389615d8ad686ff 0x371a647c39b191d 0x1eea6e3c551058a)))) (q (q (q (w 0x293c30c47bb9bea 0x1f9a30ccee915ee 0x1ddc3d18a6b157a 0x186617f8618949f) (w 0x235221ec43d0a7d 0x243c0064e2f9da2 0x35a429f4e4f875e 0x11942318e4e9cb7)) (q (w 0x22fe45f88749ccf 0x2c4a733ce670029 0x166c3144e798576 0x18a44ad84be9d2b) (w 0x24fe49f859907da 0x20543e3832b11b5 0x212c43d885b0ffa 0xb946e382ed12b7))) (q (q (w 0xcc6948211126a 0x118c00681810b9a 0x39e47338465127e 0x1f8a108ce2f002a) (w 0x2d1c43a87fd0e3a 0x1e145a3471d8f0a 0xc3c6a08166926b 0x1734694811105ca)) (q (w 0x2c22108c211127e 0x38bc108493f8a26 0x25464a88bee8423 0x10846424b09802a) (w 0x44406584bd05ca 0xe342e68ded1a52 0x84458485a108c6 0x96c79244bd88a6))))) (q (q (q (q (w 0x37b469480cb05ca 0x151430385cd0222 0x191400a8b09097a 0x32742e641118422) (w 0x5408889510972 0x84611a87fc8223 0x12f64ee832b145e 0x20244468e990fdd)) (q (w 0x3be414484bd1126 0x275c595812f0c36 0x10d404c830d0622 0x296c0b48b27097e) (w 0x16ec01a843d0872 0x34487801f071a 0x254600a84650222 0x2c4413f84391d09))) (q (q (w 0xb846ce49dd8312 0x2bb46f042e1861e 0x2c643b5877510ea 0x2bc49a871d0bda) (w 0x4bc17086250bfa 0x275c0658b2b0ae6 0x14e421c8435097e 0x2544487801f071a)) (q (w 0x16ec00689dd0132 0x44401a8465002a 0x26418680d08133 0x11940068015121e) (w 0x144c0aa89428133 0x208444687ef0702 0x12f442b88451012 0xbb430d86070512)))) (q (q (q (w 0x5a40c08b270312 0x2bb43fe40af887a 0x17fc05a827f0e3a 0x7c17086250bfa) (w 0x2cac05785470a76 0x2be01a8351025e 0xc34170ce5701a1 0x10dc4eb84bf015e)) (q (w 0x341c680990862 0x5408885bb08ca 0xcac625862e8133 0x205441d8c330702) (w 0x5448789dd015f 0x62405744bd90f6 0xb9479282e30302 0x12fc065802d038a))) (q (q (w 0x12f421884370842 0x118c1c68465001a 0x4442dd887b0b42 0x175443a40af802a) (w 0x10843d284410ef2 0xbb469a892107ce 0x3ba400a890f01a2 0xb82068c8790b42)) (q (w 0x10c421b84211a6a 0x2642d080af01a2 0x16ec231800d071a 0x266088801508ca) (w 0x20ec5738911109d 0x12e417581b910ea 0x21e430887a50ede 0x13042dd8e2f1dd2)))))) (q (q (q (q (q (w 0x26608880150132 0x21d2057c22b0de9 0x2054439832b0b56 0x344ee890f10f6) (w 0x16ec1d5846508c6 0x34608880150132 0x2c48789e91c31 0xeac21a80d11a56)) (q (w 0x117408880150132 0x3465ae896e8133 0x44604b81330249 0xc6c52480d10586) (w 0xa407c8afc81a3 0x51c29f83af01a2 0x312417382eb028a 0x16cc01c85a7019e))) (q (q (w 0x542a08d2b0016 0x1f1a068c90908ca 0x16c406842e19442 0x26622e8099002a) (w 0x18a417480cb1171 0x3466e484b703a2 0xb8e2af8f450c5d 0x202441080af0fdd)) (q (w 0x8742e640af9126 0x26469580d10757 0xf9e48a8e5a81a3 0x1b8440a821104dd) (w 0x5a4057862f0f5e 0x256a057c53f121e 0x34d405783af093e 0x181422e800b07da)))) (q (q (q (w 0x191400a86070512 0x2ad42b840af85da 0x74417480af1db6 0xf9c0678e8b063a) (w 0x34ac06883ab002a 0xb7c70440af8132 0x14e40a481f902ce 0x7445f780cf05d2)) (q (w 0x2bc2a38d2b0132 0x2be04c83ab002a 0x3914068c1c505d1 0x71625f84d711aa) (w 0x151c2dd85ad10f5 0x541aa8189087a 0xdc01a8099063a 0x1fa2057cd2b015e))) (q (q (w 0x345c3fe41f98aea 0x169c00a42df902a 0x2d3a21bc0af0863 0x139c57e84b78052) (w 0x15ec2898d8e8973 0x18bc43988790f5a 0x12e417481b910f6 0xf9c0678437063a)) (q (w 0x2bc48480150a82 0x248443c44bd8132 0x18bc273c7ad12d2 0x2bf229dc2ed10f6) (w 0x51479980291e42 0x12f429d800705d2 0x26418e83e7019e 0x2bc2a08d2b1212))))) (q (q (q (q (w 0x10f221bc437002a 0x16cc21b80351c7e 0x2bc2a080991a56 0x167442b4099802a) (w 0x215c49f888c815f 0x12f67898860886f 0x2024410877b0fa5 0x10fc04c453b90ce)) (q (w 0xfce1f982ea8b3b 0xe40e5821d05d5 0x48c52685cc8397 0x34ac25d81cb0066) (w 0x207a0e5c0990b3a 0x139c31644bb8656 0x223471b889889cf 0x293417681b909ce))) (q (q (w 0x33c09186bd05d6 0x10fc69585b30072 0x13a400a81cb1212 0x320417440998132) (w 0x139e555862c8397 0x1f1a2cec03307e5 0x1b8438245ab934a 0x1bd620b84508b5b)) (q (w 0x264382ce750029 0x2426573883a8e3b 0xe2078c0f1025d 0xb0c39f412f8b86) (w 0x24861a3859c922b 0x366c3f64935819e 0x1de43d1887314d6 0x1ab4395872911ca)))) (q (q (q (w 0x2152356cee910ea 0x14c356884f1c6e 0x24541618e4f04ca 0x51c1858a490222) (w 0xbb425c81b9028a 0x2c17382eb08ba 0x18f43208465126a 0xd1c06781030b72)) (q (w 0x26438e80350a02 0x2cb44164103802a 0x1d3a185c8251046 0xdc472d46ad9cee) (w 0x2cf458943718872 0x396a38ec1850576 0x322451f493f875e 0xe6c0b9829900fe))) (q (q (w 0x12642a8860492a3 0x25be17f825292b7 0x21c24d2cf3d1055 0x127463447618ec2) (w 0x27a6475899e93bb 0x21d2555c5bf11f1 0x25bc3fe4afd8b0a 0x25be46e87a30daa)) (q (w 0x290a584c4991301 0x20a43e38c3b17f6 0x1b7a595c85b102a 0x1f1c52182f50f3e) (w 0x1e7e42d88151052 0x168a5a3c9691d3d 0xa1a2d1c0391ad2 0x144c4fb4b4f99d2))))))) (q (q (q (q (q (q (w 0x2b3e56787e293ef 0x21e2088c0cf0221 0x19045c8479f8f3e 0x1a0e341873c9723) (w 0x2fbe2ba8c150be5 0x222a60ac8af1029 0x255a445c8911a7e 0x1dac445879b1216)) (q (w 0x3a64402488b92d2 0x16bc32448918fd6 0x113e0fe844e9217 0x17ca60fc351183d) (w 0x2b4441f4c3b9b42 0xe6c5104c4b90be 0x312e625887c9443 0x14642bb8dbd1371))) (q (q (w 0x322615a8280990b 0x32765dc8c4f1c4d 0x241e2af89070f35 0x31261a380cf1891) (w 0xbe25a3cb471471 0x640d842f98692 0x3686237884a9a53 0x36f63c6898f1825)) (q (w 0x372643b8dc78be6 0x21c441d8a0b10b5 0x372622b8dc89bc3 0x307e3128c1f0c41) (w 0x2b3e4398acf0ff9 0x29826f6c37d19e5 0x22f42234a618a26 0x21c449783e317de)))) (q (q (q (w 0x1dac514837d147a 0x1e344c7879311d6 0x2bdc425885b0be6 0x129c1f1c87510e6) (w 0x17146e483b508ae 0x20a227ec87709fa 0x29ec3e348bd982a 0x2fbe414885b102a)) (q (w 0x115c704c5c50029 0x29ec3eb44fd89fa 0x2c343fc4e278f6e 0x38be4ec8900961b) (w 0x13f62e085b709f9 0x377e4388ddf1029 0xe271fccdf050d 0x13f627f850109fa))) (q (q (w 0xf8a27fc42f1d39 0xf8e23d8dc7076a 0x17042e28457094e 0x24bc085450190ee) (w 0x377c288847d14e2 0x1e4c47588711052 0x17cc3c589bf118a 0x3d2c2db85008217)) (q (w 0x20a418f88148a03 0x13fc70083ce94e3 0x7fa27fc9f5085e 0x21e440a88730af6) (w 0x382428049f59052 0x144c2b1450188ae 0x371e2d78dc88ac7 0x17cc3c6876b0ac5))))) (q (q (q (q (w 0x200a2b1c5431122 0x223c40d87e9078e 0x158e2a483c78ac6 0x4442b18d29078d) (w 0x5140a382ed0622 0xb9c11983db0372 0x31240e2897b05d6 0x140409780cf0b3a)) (q (w 0x371c23284fd0b5e 0xf1e11a88a48223 0x4ba21ec1810879 0x44608883470a02) (w 0x21dc2b1cdbd0bf5 0x26fc240885a9123 0xe4443b85f70f16 0xb34448854909fe))) (q (q (w 0x370403b80870512 0xfcc0a38b11038a 0xe4067897b05d6 0x140408883430b86) (w 0x44627e85af08ae 0x20a20e2c89b0ac5 0x357a27fc78b14c2 0x2d8400c814b043e)) (q (w 0x206403381c71e12 0x231453884ff105a 0x1b4c3cb86630f16 0x226c46e85f70f1a) (w 0x13fe27f85f6838f 0xbbc2a18549038d 0x7143fe84ff105a 0x20a20e2c4571136)))) (q (q (q (w 0x17dc3c685131936 0x642a48dfc838f 0x263c508880d04c2 0x35942f9814b0f1a) (w 0x227414b86930a26 0x14040e382891cca 0x16bc4258873038a 0x71643b84570222)) (q (w 0x20bc4438e071035 0x4442d781c5111e 0x192c0408716838b 0x288c75a41c78cf2) (w 0x359468d8a3d114a 0x37c4c7878b0a26 0x1e344a387970cc6 0xb444f140df8bee))) (q (q (w 0x1e343b585131222 0x3a3a27fc5f70f16 0x13fc4394543830a 0x158e0438c8889ff) (w 0x212c27f80df10e5 0x37e22b81111052 0x4465b285430f71 0x3a0414080870f6d)) (q (w 0xa242e180390222 0x13fe1a5812e8223 0xabc15182ad0222 0x21dc0e2850101be) (w 0x267206fc5af10ea 0x174c1f1411182ee 0x71606f8457094e 0x20543fe8519078d)))))) (q (q (q (q (q (w 0x320c68743e390e2 0x175a2a1c5d70baa 0x216a2bcc2290af2 0xa5c1f141c5838a) (w 0x71443a88151362 0x8d40d743e381be 0x221c0ee89b11002 0x37c0e283e31032)) (q (w 0x7b40ea41af90ee 0xf8e2da8e9283bb 0x21d401c834b19ad 0x14041a685ca8d27) (w 0x16d443a489189fa 0x37c0d781c51122 0x331c6f640df90ee 0x28f43d088b31996))) (q (q (w 0x282451c8d590a26 0x21e440a8d850af6 0x1e342538969131e 0x37c4398bcb0be6) (w 0x33c1a382e6835f 0x372c4758cee838b 0xacc2fb801b0f26 0x37042518af70512)) (q (w 0x12e41d981470ac6 0x33c0e2800b05d6 0x16bc2da8039126a 0xd0c31d86490bce) (w 0x115c06f850109fa 0x37c43c41af835e 0x37e43b81af1c5e 0x194c0e380811855)))) (q (q (q (w 0xf1a0d7c6710cda 0x15b406f41c58522 0xa5c0bb826e838f 0x20a4538810b047a) (w 0x17cc3c588c510e2 0x129c31581c70217 0x42c40a4177902a 0x37c2dc81768217)) (q (w 0xa462dc887082ef 0x1d240078a1f0c9d 0x128c3e384fb1b96 0x1dc043828908fe) (w 0x3409a828704fe 0x5a41c88e9108c6 0x267407d8531125e 0x1a4c01c8cdb0a22))) (q (q (w 0x84307862b094e 0x1e5434a878b137e 0x71c5e58291062a 0x16e42f9879311d6) (w 0x37c27e850102ee 0x5dc2808e9308ae 0x3e06f85bf10b6 0x216a07dc5b901bd)) (q (w 0x18ac25380fb0216 0x32e431d40fb838e 0x37c07d800f1d26 0x37c2df84fd0a02) (w 0x1b4c5ba846c801f 0x3c43b40df928e 0x29c4138400f88ba 0x7e43f340fb902a))))) (q (q (q (q (w 0x5de2da86488217 0x12020e3c6cf14f9 0x144c3bf41f98d3e 0x21cc3e3823d1486) (w 0x3b6a1e3c85b102a 0x113e3108625089e 0x2ef425cc3c71051 0xd2c2e18463075e)) (q (w 0x542dc891308ba 0x40c27e863d0c76 0x3a27dc457001e 0x1cb2280c4570e0a) (w 0x21cc2b6c8df0a26 0x20a42f3c815047a 0x14041a5884b0206 0x13f42dc863d0c76))) (q (q (w 0x386422b800f002a 0x130426b8f2d08a2 0x1194006890f089e 0x170c31d85af08c6) (w 0x5427e85b90c7a 0x140427d8457001e 0x20cc5738822889f 0x40c42585e7105e)) (q (w 0x13ee7908f3288a3 0x62452d85ff04fd 0x1a4e53587e28bcf 0xf6c44587058eea) (w 0x21d44fa80b7097e 0x393c2f384510982 0x118c232800d075e 0x40c00a84fd0c72)))) (q (q (q (w 0x3ba4280803508ae 0x179e227800f0c82 0x1e7a3a4c755159d 0xbd4631482f922a) (w 0x201c53887fd0fc6 0x20a47748b2b0c4e 0x40c00a882f10ea 0x3c3208ee908ae)) (q (w 0x1e8a417c5e7089e 0x12f44038901184a 0x2c441c88a4900ee 0x20bc38e8a5b0312) (w 0x179c2a286391a56 0x115c08180150c82 0x297225ec00f089e 0xd2c22845e78a8e))) (q (q (w 0x16bc22785010c76 0x3c00a84fd097a 0x393c382445188ae 0xf6c23184651116) (w 0x114426088751db6 0x542d78ee9006a 0x140427e84bd0c76 0x115c0078103089e)) (q (w 0x11445de879e88a3 0x18ec1a585af1dd2 0x40c00a84fd097a 0x3c280844f08ae) (w 0x3c00a85b908ba 0x23fc3c6400f88ae 0x30e4574444f8bea 0x12f622385d488a3))))))))) (q (q (q (q (q (q (q (q (w 0x1f3a27ec3430c75 0x3c43d4501852a 0x1aae35587228e0b 0x3fe08080ff04e1) (w 0x18de31b86390249 0xa8417f84c51295 0x94c6558c768f3f 0x1e9c36a86e10cc6)) (q (w 0xbfc1958a071456 0x27cc2f08628905f 0x1bc0fd802c8bc3 0x319a419c2631a6e) (w 0x197c4a6805900be 0x23f4547488b82aa 0x2d2448c29302e6 0x1bc161849d1c56))) (q (q (w 0x116422d800c816b 0x8ec02a82569137 0x5fc0d948fd8552 0x112c1e948ff82ba) (w 0x22045ac8888926b 0x253620f84e09297 0x1426284800f0a1d 0xe1c01c83a71269)) (q (w 0xe9e0908508870f 0x39ea287ca1708e1 0x61473885470152 0x151c38e4935994e) (w 0x313c1c484789363 0x27d662a806d0c3a 0x397250bc5470c0d 0xbfc5bf4a1f956a)))) (q (q (q (w 0x192c17e866c9447 0x187c3b982590476 0xf1400f4a618da6 0x29f66ec8878878b) (w 0xb62547c62d10f5 0x175c6d281e3032a 0xe6445641959236 0x161461b4399872a)) (q (w 0x6144944b2b82aa 0x2d960458ecc9253 0x364a510c7351441 0x190c5d54b758b0e) (w 0x2bcc0164b7f8a9a 0xcac2d687ae9757 0x15ec0e945ad9386 0x169c31788730f5e))) (q (q (w 0x2f2e5f989c283a7 0x101c1b482411195 0x238c6758a3901d2 0x25a44e582e31c6a) (w 0x1eb42bd85130dc2 0x74c31788730f5e 0x25143f182890b4e 0x216c4c3887b0656)) (q (w 0x205430582c30f8e 0x74e65e8879135a 0x20d2171c32b1025 0x210a471c7d314f6) (w 0x1e0c42c49cb8702 0x2e242b38c028f07 0x2e2608d8cb28acf 0x207a601c2e905ca))))) (q (q (q (q (w 0x144c0334c259a8e 0x30de2b986129857 0x1c1a61ccbfb1471 0x1c1e4088839177e) (w 0x5bc32980830cf9 0x2e541cb85150076 0x1a1423888bd1c6a 0xa4c39486e10e6a)) (q (w 0xe5e40a8829047a 0x237c1cb87af1cf9 0x216c3f1883b1096 0x169c1e3439790f6) (w 0xe5e1cb89151052 0x29b439a87af19b1 0x21ec40a88690656 0xe5c0818b6310b6))) (q (q (w 0x3c8407781ca972b 0x34941868623131a 0x37fc3d741cb8c86 0x2454624c9c311be) (w 0x21ec3e388151096 0x2d8c0e58a7d172a 0x21ca1cbc3970206 0x19942bd8b958b4e)) (q (w 0x19965048b948af7 0x212c631c8df08d9 0x29f45ef866498cf 0x2f7e40a832b10f2) (w 0xf0466284251175 0x20ec46f8011077a 0xcec0b4816f1246 0xa54370870d117a)))) (q (q (q (w 0x2054414823d0f8e 0x20a479884cd1456 0x21e41958bdf0206 0x21ec3f188151096) (w 0x15041cb81910ba6 0x1cb42898b948677 0x212c41488df047a 0x32f424981cb102a)) (q (w 0x33121cbc3970676 0x269c53e43c18e46 0x1c36260800f0c82 0xcec391c6431ca9) (w 0x21e245dc4c10e1a 0x21cc3e3885b168e 0x1c8c5f985a7102a 0x22ec248849d0982))) (q (q (w 0x2c729472385da 0x50c57d89ee917b 0x12642a084591ca6 0x99a4d3c8bb0922) (w 0x22ec39189a708ea 0x150422a81d28e47 0x74e2d788bb0e46 0x1c8e19587351455)) (q (w 0x20a445dcbf30205 0x33744348a4314da 0x28b44d3c07f10f6 0x1f1c42d887b0656) (w 0x205443d8723102a 0x394a4f7c1d309c6 0x118c232800d0302 0x245424e8a7d168f)))))) (q (q (q (q (q (w 0x28ec2a0894513de 0x29f24f7c1d30582 0x28ec4f7849108ba 0x15040e982c1128a) (w 0x1d3c02386ac83a7 0x28ec5498a7c808f 0x394a4f7c1d3056e 0x24542318d2b0312)) (q (w 0x26b453e89ef092e 0x74c15b8a3b0a82 0x2e562a0871c93df 0xaac5804bdf83a6) (w 0x1a3a580c7e30f8e 0x1d3c0298b011a9a 0x29244ba818900ee 0x624481468f856e))) (q (q (w 0x2d8c43d868f167a 0x12443a58d9f1722 0x2f7c3b88541135a 0x115c0e982b713de) (w 0x290c41441d393de 0x216c347c8150f8e 0x20542bd887893df 0x240a580c87b16c6)) (q (w 0x1dc423e839114b6 0x33641768c929207 0x1bac3d786150962 0x240c399873512d2) (w 0x216c4348def1052 0x2d8c580887b10f2 0x28ec5c881d308ae 0x2e5460384910a82)))) (q (q (q (w 0x269c5fd8ddc8c2b 0x20545b187231176 0x21e442d87c710f6 0x205443d88790af6) (w 0x74c6cf84910c2a 0x15ee6038a3b1722 0x21ec3e38b211385 0x62459e827e8c2b)) (q (w 0x22ee0e986648e47 0x14c03b89530e9d 0x1ca439a8da108fe 0x205439188bb0f46) (w 0x2e440e9861510f2 0x185651d857b0a82 0x184462b83ff17cd 0x1e8c4348631095e))) (q (q (w 0x40c49d86c91ade 0x11b441487250e52 0x21ec42588df1bde 0x2e442bd8615122a) (w 0x3534392463183a6 0x22644e5872388da 0x185448a863110aa 0x28ec2bd8b9103a6)) (q (w 0x18c64d18c668c2b 0x74c2d388731412 0x21e44f588bb8af6 0x185630a8a3b180e) (w 0x2d8c24988bb10f1 0x28ec5c88c070206 0x319a45dc6150af6 0x269e5b189038926))))) (q (q (q (q (w 0x1a3a481c7291205 0x11b446f89151526 0x1b844d3890310b6 0x212c6ee87a30e52) (w 0x6f416a490390f2 0x185445d8902934f 0x301c5c88a3b0af6 0x24ec5e5457b83a6)) (q (w 0x74c40a86650f3a 0xadc307862b0676 0x139219dc57b0582 0x16bc43d44e5804e) (w 0xf9219dc33b0c2b 0x39bc25886658856 0x31d2000c001007a 0x31b430f48bb807e))) (q (q (w 0x1a2c45d8061049e 0x394204866d0cae 0x32fc308846d03d2 0x3562072c969128e) (w 0x219a127c5f911ee 0x14fa345c82111c6 0x454078418b8316 0x3c61618aa5174a)) (q (w 0xb0c05a806d18dd 0xadc1cb41158922 0x25320e9c57b03a6 0x1454467439786a2) (w 0xbec17e8c0904ae 0x5ac3aa86d50d0a 0x8d454487af1322 0x8ac0aa832b1386)))) (q (q (q (w 0x8340d6416b853e 0x153432241ad922e 0xb042bd48bb8c16 0x22ee45d8608919f) (w 0xcac14582351445 0x23de2768acc91c7 0x240e66e84ed15c5 0x15461480450db1)) (q (w 0x11611b80c100f2 0x13bc03e81c70ced 0x15605f81290646 0x28bc3d785ed1b19) (w 0x2b0205fc1730c5e 0x7ac0d841c789d2 0x80e095820283d7 0x187a0fbc1f70465))) (q (q (w 0x160430843238de6 0xf142474677899a 0x3c46df808b034e 0x14fa0d3c191092e) (w 0xf521e2ce5306e6 0x7546a044338866 0x310406a80330236 0x20cc034806f0b32)) (q (w 0xb0472b8af304c6 0x39246a04069861a 0x1dc4640806f1397 0x1dc6186826104c6) (w 0x36820c1c1830f5d 0x1f8a511c7af0e52 0x22e46098a6b0c4e 0x288c2608db10ae6))))))) (q (q (q (q (q (q (w 0x190c035805310ea 0xb0c1868adb04c6 0x1ec43bc87af0eaa 0x28ee31e887a9447) (w 0x324e5c30d1395 0xb0c131806508be 0x2d8c511862c954b 0x51431e8a3b154a)) (q (w 0x2b6c081806b1396 0xb0c131806504c2 0x107c3124a23861a 0x7b40168a230c46) (w 0x40c03580651396 0xb0c56d826104c6 0x51467f4065861a 0x2a2c01684fb01ee))) (q (q (w 0x189420f8d0103e2 0x33fa511c30d0c46 0x313207bc02701ee 0x2ecc0168c410092) (w 0x189420f800701ee 0x262552c30d0c46 0x288c0078acd89aa 0x288e1868625154a)) (q (w 0x7b407b807319fd 0x99a552c4fb028a 0x2a9454581ed08ee 0x1941868acd1a02) (w 0x272a0f6ca230c7a 0x36c401381f108ae 0xadc60141f183da 0x98c22b8d189397)))) (q (q (q (w 0x3504174811b1396 0x272e511863d061a 0x16640ea82130369 0x20cc00e81451902) (w 0x18042fe849904c2 0x190c1068065061a 0x1bc45c420d9446 0x84c0a38b3919fe)) (q (w 0x394c2be4599861a 0x11643b885ff135a 0x18f422a845700d2 0xf62552ca231b62) (w 0x1a400d87710bfe 0x19420e841908ae 0x74467f40699446 0x1a401685a500de))) (q (q (w 0x272c1068599154a 0x36c45118643061a 0x300a034c1f103da 0x37820f8c30d1902) (w 0xba2106c7af0e6a 0x24e41a883d98ad6 0x7c41338f330b33 0x19418682c1056e)) (q (w 0x7b46d886430c7a 0x1ca0f8ca2300d2 0x1a40f882630b32 0x19418681ed1b62) (w 0x262032ca230c86 0x1a6511863d08ae 0x3272039c2b704c5 0x33fc015802709c2))))) (q (q (q (q (w 0x1a40328007061a 0x7b61c087be80d3 0x116c032804b00d1 0x11dc726404b80ca) (w 0x38a451940659516 0x1b4412482ef04a6 0xd2427f406993c6 0x13b44e08cd883e3)) (q (w 0x33644968cdc84a7 0x14fc0b48a2e8693 0x13fe15a8ba488ef 0x1666413823d1021) (w 0x1f7c41c8ef3108d 0x290c3e447718f86 0x1eaa3e1c82b102e 0x2d8c58282491a26))) (q (q (w 0x131442b49c18c56 0x288e2628aa69397 0x129623c84550949 0x3792552c1fb02c5) (w 0x168a0adc15b03d6 0x187a0f5ce7b0066 0x744174451b8a36 0x47c0c68a488b47)) (q (w 0x2b3615b82190066 0x20d24d1c9a31975 0x221441087ef11de 0x1fd450587f895c7) (w 0x25862a8896095e7 0x247c3178ad51339 0x319c43887251276 0x258426082bb142e)))) (q (q (q (w 0x2f1256ac10316c6 0x318c3928b018656 0x25842608ad5102a 0x2b5643d810316c6) (w 0x21c443982351945 0x318c33087fd102a 0x2ca441d4b0592c2 0x23ac3bd89b90f8e)) (q (w 0x14642f786810dce 0x21c4439885b046a 0x16fc58287fd102a 0xc741a380390b86) (w 0x2b5427e863b043a 0x40c26f804b0982 0xa023bdc84b09d2 0x171421d4ad58912))) (q (q (w 0x23e421dc5c30c76 0x312443d4b058b86 0x1dec2608961160a 0x1cc43e34b219096) (w 0x21ec43487fd10b6 0x235c3e347318206 0x4ba46bc7fd10b6 0x1672097c347068a)) (q (w 0x170c284811d08ce 0x1cc42dc812f0c76 0x130450b82c51642 0x212c08184df0096) (w 0x263c4a38bd8868b 0x15cc56380de8b3b 0x12c26088d681bf 0x212c3bd810309be)))))) (q (q (q (q (q (w 0x20ec11a83ee8e63 0x1cc44b087fd10e2 0x40c26f804b0982 0x20ea398c3451096) (w 0x2b1e438885b14ee 0x251c2ce80df08dd 0x2ca46358ac681bf 0x1dec26083450e62)) (q (w 0x29dc43843459096 0x38cc15d883b142e 0x1dec260881510b6 0x2a3a2cec3451096) (w 0x1c9449d8ad50686 0x205415d8c630c12 0x25841a2877b0982 0x2dea1a2c59d1096))) (q (q (w 0x12c425780c306d6 0x1b443d68bbb0dd6 0x270c04180810282 0x32b4580832b1a9e) (w 0x21ec2d682350516 0x2d8c434881510b6 0xd1431e84c1059e 0x206425810309be)) (q (w 0x2d8c438895f10b5 0x20c16289348107 0x190c0408e250c4e 0x40c26f83450c7a) (w 0xb9408d83548103 0x2043fe408385d2 0x20608184df0096 0x284c392893b151d)))) (q (q (q (w 0x1ff44258b630f8e 0x18f402584c10102 0x20608184df068a 0x11ca1aaca691081) (w 0x1ca4342891d04a2 0x2e9440a42518eaa 0x1ebc317831d0656 0x237c438851104a2)) (q (w 0x329424b883b194e 0x6b2128c87b058a 0x11840068d0102fe 0x205415d810308be) (w 0x7423787251602 0x21ec30e804b076a 0x20412887c700ba 0x137c1a286430c7a))) (q (q (w 0x11ce42584c10206 0x27b461f89d11029 0x11cc43d847b1076 0x137c1a2863d0102) (w 0x1f1c02e81830206 0x18f4260884b04a2 0x20408184df068a 0x40c26f804b0ffa)) (q (w 0x8ec1ca86528103 0x131c16c86711342 0x8f41f741838276 0x20a44388251902a) (w 0x319a1cac84b068b 0x14ac2c485870306 0x11a446f883b1bb6 0x2a1439487550326))))) (q (q (q (q (w 0x5e20c1c5110d0a 0xb6411a824b0c2e 0x12c4144473827e 0x167611d82450ffa) (w 0x65668485890329 0x14ac16c824d08e5 0x6543388c5b0d62 0x4fc28884c3098e)) (q (w 0x24444fd81da832b 0x1c541f28575071e 0x10c21486530d86 0x1bac3b584b1095e) (w 0x1a14316813f0f5a 0xe0c542899d1342 0xf52021c51106fa 0x2409880350766))) (q (q (w 0x642a88ecd164a 0xadc5494131893e 0x190c26d8d24871f 0xcfc65b44739c8a) (w 0x1dee17f8d768e63 0x212a420cb731385 0x10e42b849359de6 0x8f43bf8b6092bf)) (q (w 0x271436e88e093a3 0xdec33746dd846a 0xa3436e49ed8c9e 0x218403f834893f7) (w 0x1752509c7cd1036 0x3a462d4a8f9b12 0x33c429288fd04b2 0x16244ed805d0552)))) (q (q (q (w 0x28543c686d300ba 0x36fc4d481a68553 0x29820d3c2bd174a 0x14ac673840906fa) (w 0x14444c786d3138a 0x316a47ec29f02aa 0x316a335c6710cd6 0x33c412c823b05fa)) (q (w 0x18a12ccce704ae 0x18e05180a50076 0x182c304854b0c89 0x2960fc869c8147) (w 0x14220fcc5470f21 0x18ec7b089a9887e 0xad41314a158c7a 0x2e6c311406b80d6))) (q (q (w 0xd470e4a618c42 0x10ce21983d5091e 0x2a662df85c11531 0x2536312894d0c45) (w 0x14d20f6c1ed0f81 0x147628e861f027e 0x1fb43f383810de1 0x1fa43ed87dd0fc2)) (q (w 0xc427983fa8de3 0x10ac0e086c70dfa 0x156c0c98ace87f7 0x15d453587770eaa) (w 0x1fc42768a7a8857 0x1ee43fd87f30ff2 0x212418b46fd9012 0x136c20b82310102)))))))) (q (q (q (q (q (q (w 0x8c632180f90056 0x34ac4878a5b058d 0x12641e18a61002a 0x7d42f5822f093e) (w 0x1814118802d189e 0x188431180f90c0e 0x2a8c3eb41f58c86 0x2fd44d2422f8fe2)) (q (w 0x21aa118c8dd0daa 0x3da18bc85d09da 0x198463340f788ce 0x3ae21e1caf70d3a) (w 0x197c3a88381118a 0x17ae57b8ecf0a52 0x17ac41a823d1041 0x124c1e18f210296))) (q (q (w 0xf0e26081d301ee 0x21241e185e501ed 0x26342b982b70096 0x2a2c46a8593156a) (w 0x181430381f50b3e 0x119c0c540f78c86 0xdcc0c543c395f6 0x125c5de83c30016)) (q (w 0x2cb4425418b8c0a 0xb1a1e1c8731076 0x167c54588d50316 0x3dc321860703ea) (w 0x1f8c4fb88288317 0x3a1a2f5c8730ffa 0x17aa34ec2e70682 0x323f4c5930ae6)))) (q (q (q (w 0x3dc3f4408d811a 0x2634077818b0d3a 0x1f1a0c5c1f5156a 0x1ff43f1883b126a) (w 0x221415380ae8d3b 0x1f12057c8090fde 0x31446ba81050962 0x8ec42d847d08fe)) (q (w 0x1b244f18f490472 0x27143a8891f137e 0x2bc43887e316c6 0x2de434e84930ffa) (w 0x2a2c46a84c10ae6 0x3dc32186050b3e 0x2be0fa859315ee 0x1814303849f058d))) (q (q (w 0x2bdc6f942a78c86 0x31440a82350656 0x37dc24b8b63086e 0x13042b980af054e) (w 0x18142cf8a8b11aa 0x164c0c580f70c86 0x2cfc18540af83ea 0xa9e545831d063e)) (q (w 0x1c1c75c8a0b1349 0xc2c36f87330db6 0x2cfc57b861f0bde 0x3f2091c4e90246) (w 0xd1c30f872d0dbe 0x2bdc26081230c76 0x21344fd87dc81fb 0x190c11a82a701fa))))) (q (q (q (q (w 0x179454584c1018a 0x203c4a4880c818b 0x16dc01c80c5102e 0x26342b984a1057a) (w 0x2a2c2c98ab50982 0x181430381f50b3e 0x16d42f2818b01ee 0x1b42062c643015e)) (q (w 0x21f441589a516fa 0x1f7a07ecaf710d6 0x1a2091c7f915ea 0x28343d04069846e) (w 0x2df456087510722 0x48c03488010ff6 0x178c07e88290036 0x266c1a58cd709d2))) (q (q (w 0x2ad42608573058e 0xa244c680ef11aa 0x167c545859315ee 0x16d40628d6712aa) (w 0x7d40c580af0bca 0x1a607b86430c0e 0x2be2f786db19f1 0x23746e685af15ee)) (q (w 0x3dc32186070576 0x167c54580690102 0x1a2a062c1f50b26 0x3f65b186fd1382) (w 0x124c439856d1095 0xaec46e80c501fa 0x3dc0348dcd0102 0x130432186070c0a)))) (q (q (q (w 0x167c54588d50b26 0x2374057406983ea 0x157c0dd89f8815f 0xb540338783027a) (w 0x1db4373822d05ae 0x1a142f789d10dda 0x2054414831f11ba 0x3c2f285af15ee)) (q (w 0x189417685930ae6 0x39546928d4503ea 0x181c1448dcd00d2 0x1e6429d40678c86) (w 0x1a142f787af0dce 0x3de21e893e818b 0x2bdc40a80c51051 0x3404b812501ee))) (q (q (w 0x2d8c283845908b6 0x3cc076845716fe 0x164c6e68e5511ba 0x35140338567069e) (w 0x190c03486251a4a 0x213a04bc1f5131a 0x2f4428987cb140a 0x494245853e818b)) (q (w 0x9c4137807702d2 0xe406286d1118a 0x2bc57b85b10b66 0xbb404b84a1102a) (w 0x395446e80f301da 0x181430382891b9a 0x19c2b3834f0b26 0x1a43128d251a8a)))))) (q (q (q (q (q (w 0x25e0fa898d0c86 0x23744628c2b13c5 0x3143688cf8818b 0x25c2498499102a) (w 0x37343028e5511ba 0x159c2c986070512 0x1a46928d4500ce 0x1f7a033c1f50c86)) (q (w 0x25e3f387db1372 0x3163fd8cd90ff1 0x3ce3ec82370fa9 0x1a472a8d250fd1) (w 0x19e321806703ea 0x2742034c7710ff1 0x20a457b85671c3e 0x208207bc1d3102a))) (q (q (w 0x3f63f887d712fa 0x48e321847313e5 0x1ff453d8b710f91 0x1e1418f8e511c4e) (w 0x257440641259052 0xb1c0928d1f1022 0x3c642d48af711ba 0x15042a686430246)) (q (w 0x152c25080670a96 0xb1c321860900ce 0x52092c0670a9a 0x19c2a0818b88ae) (w 0x21345b887f683eb 0x20f2116c8250fba 0x1fd441187db16e2 0x1f7c5b8885c854f)))) (q (q (q (w 0x2212185c8270ff2 0x202441a87ef16e2 0x3f46478870869f 0x1ebc2b380c5039a) (w 0x8b41c0830b0462 0x7d42a582a7069e 0x316033854d0a82 0x2a0c0e6c5a915ed)) (q (w 0x205c3f28a1d05de 0x2c32118c8dd0ffe 0x237411885111922 0x20aa118c22d054e) (w 0x8c441388231922 0x152c2a688dd018a 0x2982062c0670a82 0x28742b9888b07ee))) (q (q (w 0x1f9411a8bb502a2 0x15042a686430ffe 0x8c6033838103ea 0x282c57983570fbd) (w 0x239436d8b0f0462 0x1c94395872f137e 0x15042a6838108da 0x349426080670a96)) (q (w 0x19aa118c643018a 0x95c06f80590d6e 0xe0c0aa81511776 0xa341ab851112e2) (w 0x1f6c406883d046a 0x15042a682310fea 0x19c2a581250136 0x190c0628d250982))))) (q (w 0xe6c4f48736818b 0x2134407811302e6 0x31442388370fba 0x19c2a0854b0a9a) (w 0x18b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,57495804322383866304505198210952896531),(2,224854557343762),(7,2089179),(9,118486831746674119514849304),(10,136904634491092),(11,860257354729111590),(16,1049465171914481850),(18,224855228514332),(24,222656339492894),(33,8539208914063286591853024137355333),(34,225331383500390860229234073619),(35,64079857656638373778096279),(37,139104932552885),(42,3357699267021869670425),(49,5679758057313661730065217503830024),(50,1139532216055275683),(51,139104932995304),(52,64685353669688806492799062),(53,846777347407585433),(56,810737553594581141),(57,1121499673590669460),(58,8486488679886760657016),(64,1121517817478733993),(65,9371792768990950310058),(70,873798943896756375),(71,8486470648993630453907),(75,108207494895616089901555752),(76,1144051209248342203),(80,767586904140746863177292742709),(81,9372081033454244405432),(82,441400596936146966),(83,7932928714643200041113),(87,7822257256851179765858),(88,616558824954601489610138919048),(90,9187437914944326279304),(95,4685936899572464279593),(98,626472924402967960173791314014),(100,6862999512078934048818),(102,8634112154477198712940),(104,846779545894019226),(105,544982288719847449),(112,1441185969377509405),(113,6491123774565774360724352868352029),(114,126035128795224718052622357),(120,9187446923244703260808),(121,837768498012119080),(123,42208039782920217148889442188816351288),(125,11437819095289929547798),(126,76773504971112081082769462),(127,11437233557518980227103),(129,136903896236219),(133,1080992564704550952),(135,130869688371029469389119510),(136,196819494035503),(138,9187446939737377677448),(145,1139547611097374907),(151,140203236253883),(152,338961118958612368342891422933650494398614),(155,128656552321218),(166,881445952768691939758376714258),(173,8560068465856640999560),(178,70124486750212318741995656),(181,38387564160310232564015145),(182,107598382906339412232339474),(186,88255385108873683681992741),(187,1157565308880224463),(190,14462706750640181534754),(193,127246821973239670804013141),(197,16711991515),(200,1121523864993964185),(202,33618529976616566007642183624421449312265788776466),(206,1333094629511577608),(207,628943061087708304366296563838),(210,9445872506752915439803),(211,76775976992453846698991769),(212,65289669010055928265121957),(214,72542338389438828110987400),(215,3813849393540614601613152230429060357838585884),(226,66527030599733),(227,1004359348329832518),(229,9335174030107950358696),(230,140203907661923),(233,76775977109572177968406696),(235,66526158290973),(236,68727060529199),(237,1342104578082299938),(238,1053937981793280162),(240,114859537981652103437107245),(242,11216124833512066236456),(245,72544109393970641365155976),(246,954873082366435352),(248,140203236253879),(250,139104932995291),(251,131957301584046),(252,1121523315238051993),(255,563009331009085466),(257,6491123774564556857594492190171161),(260,954852741670437013),(261,15975159617400802197542),(262,1725005115483029598),(263,131954214576300),(264,12080046131),(266,103366643802266),(268,8486331036854419472534),(278,8486457139294058643540),(279,762626076966171219227253850162),(291,1878102211830980715),(295,563016481055899684),(296,6715078764175135678523),(297,572007186294161470),(300,93090424367598141247356948),(310,124834799207891880714362903),(317,16913350765),(322,463903200903602217),(328,17114685542),(333,7822257256847622438975),(334,819747501359702073),(339,8486403096098530197576),(340,36574175498446683272290329),(356,74961259975859206752632996),(361,83568722632727),(364,22971509232241996432949276),(367,1396215952123084838),(368,1540314641283465271),(369,981884782848458815),(380,1148518522038804630),(386,208915598319661),(387,1711436583582212125),(389,8486466146493313384534),(394,196819494297667),(395,8486484176281428344927),(401,1032549597935337832948313718824),(408,1765453939111059511),(409,76773504971112083230613572),(410,12544168813477774123045),(411,210015244214319),(412,210015244181551),(413,1121528813870030973),(414,122106156644342787438133278),(418,8486340043498817495113),(420,572007186294095894),(422,1148557009375445175),(424,131957302050973),(426,12544866943991743742037),(438,119860593516741),(440,1044962120767660190),(442,119860593524939),(447,9298240003514221715480),(451,70125261608049452212535432),(453,130305551278274),(455,9187464953586265792664),(457,1540278906216013846),(458,8486457139294192238665),(459,8855504637149964878036),(460,31132533399492327435911186),(467,122609909481623),(469,1144046262452601023),(479,812122518572179546708199587848),(480,123322535169249473892745224),(481,1053958874459897906),(482,1044962121505898662),(483,1053959972763926587),(490,72544109439018734414512264),(491,209463878107174),(492,1067482316921069722),(497,1148550408949915822),(499,1044962120968954014),(503,463921344858890290),(505,8633932013241286017178),(508,1135037410910306460),(509,2576101250941131395784070798860322),(522,1121528812796190873),(531,69953199424006443502169517456754024484),(533,98963630678057),(535,16107839691),(536,1121528814138777812),(537,4868352774344556582668953011290248),(541,1153061707843297470),(542,1044962121035882659),(548,4169450608248899756111),(551,8855491066420986871864),(552,940945655644488539371551129641),(563,119861130461347),(571,574474000999981836818310422578),(582,14966522007),(594,74961518342876125981769876),(603,138552223965364),(604,1053959973032607896),(605,1135007170179334207),(606,111233572125529553647534152),(616,3431499767861028945948),(623,138553297944788),(625,1148554810351853737),(626,1135028616763637933),(627,572025878461775932),(636,3505286745255513014302),(637,75263786686757732990877842),(638,1153061707239088311),(639,968378385771700377),(640,1116976278525124663),(643,139652943790294),(644,122609909481630),(645,139652943757487),(647,12544614731965438394405),(653,229255087153202),(654,1878197864107655203),(673,911226631778157721958199050268),(681,2973817),(686,103371643980144688172294198),(689,855784546662342809),(691,139650460467263),(695,1531340433619353668),(700,202317723689005),(701,1121528813870055605),(702,139653413257384),(710,202318529044525),(715,132507057873052),(716,963872587053187123),(718,139104931438611),(720,138554573168874),(721,1058449279075770522),(725,45942649525101666886934581),(726,572008833413980182),(739,195720250826797),(740,1603407919570575428),(744,103371644043195086847918174),(748,103915929796773),(751,12544632748019657965653),(752,1139543211641577660),(754,1148557009912471767),(755,1153058409308135593),(757,1053944579467051116),(759,28991832114),(774,9445854494552153727129),(778,16175128702),(779,108210667235641126965149743),(780,623994323983120659435657535524),(783,27985199154),(787,136902687924377),(792,209471193808988),(795,9482774959763290800278),(805,213859441066002),(806,1035896640953155644),(807,216058464321554),(808,26374594578),(809,218257487577106),(810,222655534088210),(811,220457182003228),(812,1787965339641208866),(813,188574633656412),(814,572015983461122086),(815,441403346721996836),(816,3514709),(817,3547457),(818,12175328522440708546626),(819,9408681751889541669027),(820,1914091971288031279),(822,213310356422684),(823,216059135492124),(824,217708402933788),(825,220457316237342),(826,222656205258780),(827,1711436585058869325),(828,213860246470686),(829,2878034374362090684444),(830,217708537167902),(831,129660762420795607546544150),(832,28454961202),(833,508965585724809257),(834,28253634610),(835,14314907603774008893458),(836,3252501),(839,1396218151281295447),(841,202321414725740),(842,3514649),(843,1544791303614152742),(846,954873084246294680),(847,3514711),(848,3547451),(851,3252517),(852,161082882932754),(853,2760997),(854,64079857656638373778096274),(855,9482747969503688581270),(856,3252519),(860,3449129),(861,3481897),(862,122608164495519),(863,3186987),(864,3219755),(866,1153058409308414153),(868,3383643),(871,3416379),(873,3416373),(874,3449141),(877,3547445),(878,32644797438128138798669865),(880,3449143),(883,3547447),(884,3383611),(885,3416411),(887,3219787),(888,623994323983066664076133597224),(889,107605171330660042675683368),(890,131956228104398),(893,486442641530626068),(896,7220805239338911248834310493773852),(897,3252549),(898,1794174),(900,3252551),(902,9408961006404466286685),(903,3481929),(904,3187019),(905,3318097),(907,188022327468054),(910,1121523866067722409),(912,4169428064409286533161),(913,572008835897270340),(915,66526628192329),(916,3449173),(918,441403346721996850),(920,1058448729051619482),(922,3449175),(924,11806425146921314607145),(926,169328750534697),(927,1121523314298650777),(930,4575211414528438140956),(931,1711470125062791276),(932,1896144098064400497),(933,1121523315104096440),(934,3800470670434516787241),(935,828761848514101396),(937,544994935116857380),(938,3449189),(939,12581008259530182959129),(942,4169450606049540628521),(944,1396242340805787816),(945,66527366152230),(948,3383659),(949,3416427),(951,3481963),(953,27984830499),(956,3481969),(957,93091900179181632049414169),(958,1603372183630553161),(959,20871659570),(960,4612194957624632320041),(962,100066833662009),(963,65289853509026811628535944),(964,1486237360290619461),(967,207266331328604),(968,1121523864993865881),(973,1711499815500619836),(975,4612095892726279979033),(976,195720318378052),(980,3137905),(981,1720477324451766366),(989,819754098428944437),(993,93700237360177263883894871),(1027,9298240005715124355196),(1047,314474552304802688367904309289),(1048,55617340003330373889319048),(1049,71636714043979869497786549),(1056,572011035054497845),(1060,1153058409979224233),(1096,3800470662187441266724),(1099,15704498285),(1101,1745058),(1102,100066833408057),(1103,828761848581218452),(1104,1044962120431902883),(1105,1761442),(1106,66527030607922),(1107,68726389317673),(1108,4612172457770383482905),(1109,215509513912350),(1110,2877989338365145890834),(1111,1396148323836420134),(1112,1080992565509857332),(1113,208915598770229),(1114,208915598811189),(1115,210015244214327),(1116,139104127639708),(1117,9372081033454244266153),(1118,8560329699376321839267),(1119,16108044397),(1120,66526762426390),(1121,195724143591522),(1122,3383607),(1123,196828286730278),(1124,3136257270044453732370),(1125,2804202360970796040210),(1126,210472778704296257388619669522),(1127,1121528813870031017),(1128,9445881501855595847854),(1129,1139541013624758459),(1130,139103053766828),(1131,64684172861848022866894903),(1132,229254349103124),(1133,26297272802366881110859801),(1134,102266796671027),(1135,14228717637),(1136,93695551328666912121307177),(1137,572025875844210708),(1138,3481957),(1139,59380205125682),(1140,186926976696405),(1141,3481959),(1142,2941239),(1143,1396172513293557801),(1144,98966247743509),(1145,31133049939862585220587543),(1146,1396215952123617302),(1147,572013783632502857),(1148,140201558532283),(1149,29620748841097194157408264),(1150,15385048474968186494996),(1151,70124486763725866201800840),(1152,208922914275453),(1153,69825095983126),(1154,206720401080441),(1155,594281945629602453775893217340),(1156,900788652534890581),(1157,1157565308880224487),(1158,103366240927781),(1159,1121523314097201315),(1160,199019188805674),(1161,140203236319390),(1162,1121523314298626201),(1163,12080996517),(1164,9298217480572712231082),(1165,195720318345252),(1166,1603335349118509092),(1167,3383655),(1168,9408893422719886155930),(1169,1121523315238314150),(1170,1121496924677259414),(1171,1540287703517159503),(1172,1040449724912951465),(1173,572015983461122098),(1174,3137879),(1175,1612345298024849487),(1176,62129588174898),(1177,195719982514212),(1179,3088753),(1180,116558635663509),(1181,3383679),(1182,69827109306424),(1184,69827109044280),(1185,3615868116210773565476),(1186,1121523865061073065),(1187,3416405),(1188,486445390779555913),(1189,13208985778141923311654),(1190,9445872496306011209884),(1191,67103500542403732950991004),(1192,255045269985431156882185461785),(1193,1040432131384615062),(1194,140203907465374),(1195,1053944575775555645),(1196,544986138151518264),(1197,1153058408100339881),(1198,463924643527991346),(1199,129758144356522),(1200,1153058408234557609),(1201,3137833),(1202,1153058408234655928),(1203,1121523864994226360),(1204,3416445),(1205,3121529),(1206,563016480049299512),(1207,115157047326842945460961316),(1208,20737441842),(1209,208915598639163),(1210,1121500773102297238),(1211,544992186337779753),(1212,210564060905520),(1213,1139515171880214682),(1214,572008833682415657),(1215,1603350194404778020),(1216,1121515067961417897),(1217,68727597834293),(1218,3449209),(1219,1148554810352271576),(1220,24093122622),(1221,2548009),(1222,139104396091548),(1223,3416421),(1224,18740564065546316900859940),(1225,1153058408301519029),(1226,1153058409979633880),(1227,3137657),(1228,8523817022),(1229,1148521271623344282),(1230,24025817126),(1231,196819494158374),(1232,24025817158),(1233,1715940183612497940),(1234,11364230279586041364582),(1235,94904624722236330264117295),(1236,14967029918),(1237,855786745685713044),(1238,1121523865061089461),(1239,11585118262331840045082),(1240,136904701305001),(1241,210015244394575),(1242,208915598811195),(1243,29621818855846157553672233),(1245,59380540686404),(1246,10920981438528873594905),(1247,3383639),(1249,210015244501047),(1250,1603340847884443689),(1251,230905831366709),(1252,231453774766133),(1253,9371900821843076685915),(1254,77380440014875341092094105),(1255,1153058408301502617),(1256,3615841094063320653862),(1257,66526628192324),(1258,1040432681274597526),(1259,76473265944734366996922555),(1260,3121273),(1261,66526158290964),(1262,1153058408100077721),(1263,66527702040612),(1264,102263105233004),(1265,27716763698),(1266,25569280050),(1267,4612172461069388185650),(1269,136903761928278),(1270,14499451614501533876242),(1271,1396233544712765592),(1272,70126220762173494508462216),(1274,636377653938227529931797471385),(1277,3984960624771434192937),(1278,572011035054530615),(1279,112712626946228),(1280,196271215050844),(1281,563012082405703748),(1283,208915598639157),(1284,208915598762076),(1285,1540287703718486089),(1287,486442641530585108),(1288,1603340847549161545),(1289,594275903103631374412568813630),(1290,631425893781194106770076385470),(1291,1153058409308160169),(1292,1531270607113986073),(1293,896368328770778159954463834154),(1294,98967321255991),(1295,9445872497955345768629),(1296,15532622428658716827673),(1297,4612231013362035236920),(1298,106663836426386),(1299,693268487515769358554996326420),(1300,195720653922372),(1301,28186763326),(1302,20871897150),(1303,4685752248689140056102),(1304,571987942693027878),(1305,954862088324022309),(1306,101167217803325),(1307,1540282755446349903),(1308,208915598762044),(1309,141304224751742),(1310,195720251088973),(1311,13208332681418425950249),(1312,1396148323769294870),(1313,1396163717200535577),(1314,1603350193397932105),(1315,1121499673590669476),(1316,1121500773102297254),(1317,855785096552456355),(1318,1058450378587398298),(1319,126945844892436023873470556),(1320,59380204978212),(1321,25233924121),(1322,1148557009375559900),(1323,1148557009375559868),(1324,69520614136210963471056981),(1325,1044962120432017571),(1326,1153058409375244457),(1327,1121496923871953046),(1328,9445872506202018709708),(1329,62129588174889),(1330,140754467790941),(1331,11364045560524539576356),(1332,186923151433801),(1333,202317723697193),(1334,1540282755446136857),(1335,544986138151419924),(1336,12483739711),(1337,10920981429183024775176),(1338,15385413319319393894485),(1339,3800452668132514504777),(1340,13577884630819095773286),(1341,423386197688508441),(1342,138553096568925),(1343,196819494035491),(1344,544986138151395353),(1346,3449191),(1347,1724937488067649577),(1348,4685896363877215911974),(1349,139103053717676),(1350,463924641380319273),(1351,111234383782268798545707087),(1352,1121523864994128056),(1353,8080628768573138313368),(1354,8523817054),(1355,1153058408234393753),(1356,1153061708111732919),(1357,140754467790909),(1358,1558330689530331227),(1359,1387141674270367780),(1360,196819762864198),(1362,130303403532450),(1363,563016481123303480),(1364,25569517662),(1365,140203504689339),(1366,68727060529200),(1367,4685981960859116068919),(1368,14056689230934203318308),(1369,3121511),(1370,15906611389),(1371,563016481458847800),(1372,1711436584052023349),(1373,4612194984015730016298),(1374,1711436585461702748),(1375,4464494909192990515237),(1377,463924643997868105),(1378,1053912138705846327),(1380,4685896380919646142489),(1381,69825901289551),(1382,75264118597542821405933727),(1383,1603410122285318257),(1384,196819494297673),(1385,25636626491),(1387,842274297670394025),(1388,572013783833690174),(1389,959370087072440473),(1390,13134644792563941941321),(1391,202318529044560),(1392,8523817015),(1393,93701123002053386583736446),(1394,15238762559019636187170),(1395,563012082002993225),(1396,1657386792527724585),(1397,1603343596327903268),(1398,12214247475),(1399,441403346722037796),(1400,4612172461069388144693),(1403,15705358435),(1404,109414226288823),(1406,16107151469),(1407,486442641530626098),(1408,27717001271),(1409,140202699579566),(1410,1153061707843297467),(1411,140201558532279),(1412,1121513418693976233),(1413,1884259),(1416,1040435979809480854),(1417,1040435979876753577),(1418,107606351922296704683540516),(1419,1080980467190964308),(1420,896346271261645517826315608162),(1421,1058450378654703779),(1422,1711436585461702709),(1423,4686036004055584063548),(1425,1761493),(1427,855787295844130979),(1428,1153058407294771353),(1429,127244054709397895025958953),(1430,486447589332951090),(1431,1053958868621434964),(1432,129205234262191),(1433,3121495),(1434,1711436585461702716),(1435,1540300897656692806),(1437,1139539911093215405),(1438,8560329686730864517286),(1439,995399983871516829),(1440,563016481123041336),(1441,15532428756830967447588),(1442,127558852329543),(1443,8560329702126040711337),(1444,207273646833789),(1445,1612347497383321641),(1446,572019282331287593),(1447,7896062248093343768728),(1448,13135225823437870047300),(1449,11806997163447685677088),(1450,8633891473697612832933),(1451,210015244501051),(1452,196819762864166),(1453,11745394851),(1454,1121528811856789657),(1455,1144030867007455301),(1457,139652608213087),(1458,4381532852685511190742982399770760),(1459,126458199302230),(1460,27985240114),(1461,208919289897068),(1462,126458065084500),(1463,186923151433805),(1464,56628808687657),(1466,213312839983132),(1467,228706942173243),(1468,1153058409375260825),(1469,155585324793874),(1472,66527366176821),(1473,1153058407294886041),(1474,136905372803174),(1475,1603340846676647972),(1476,139650796011675),(1477,27505866598602031528951835),(1478,1153058408234410137),(1479,1153058408100192409),(1480,1148554810352263352),(1481,70125556787483129102762137),(1483,11806488226453155913769),(1484,21542985787),(1486,32039412254177979615510556),(1487,202317723467817),(1488,1612347497383387177),(1489,2679109),(1491,11806461204855593074729),(1492,1603350193397997645),(1493,7527118359970660556956),(1494,1711554783766814749),(1495,34154442070625181694836777),(1496,186923084324941),(1497,1153060608599883932),(1498,1603340845535633449),(1499,1630361895557505066),(1500,1139540462862434485),(1501,11363577186163293044765),(1503,128657222557782),(1504,139654890127590),(1505,136355146301539),(1507,92367500042293),(1508,139650057699387),(1510,99135717629538678218235929),(1511,10330559518033947336712),(1513,210015244443727),(1514,255041340459950029028301619241),(1515,58830784872498),(1517,1540282755445858323),(1518,563012082740985892),(1520,1769983380348567580),(1521,28253265955),(1522,1603350193733214249),(1523,940872817863730640681400000556),(1524,69825565483061),(1525,1878052727767515162),(1526,1558297154224234522),(1527,963872587053727838),(1528,15772475550),(1529,17047396447),(1530,28253675570),(1531,24026341479),(1532,7969822189045649948808),(1534,4686035991408851460121),(1535,881511234947454604767563980841),(1536,196819493920803),(1537,1144017671995965610),(1538,1657386790648651824),(1539,1121528813870317752),(1541,7017946483097062294205434597572642),(1542,226511610380409),(1543,2988723862498156314652),(1544,229255355883570),(1545,1603413424444440776),(1546,1396215944002863142),(1547,1153061707239243959),(1548,572019282264440900),(1549,1747441190875791432),(1550,1896072074280755273),(1551,77380587588830132409155764),(1552,11806425148020893351983),(1553,7158165462447820128407),(1554,1135009372893061174),(1555,210015244476495),(1558,196826943512649),(1559,100065961246871),(1560,1148521271623344298),(1561,8855491114253702987860),(1562,107605761626473150496022564),(1563,208923115102268),(1564,170982447603772),(1565,66527702081604),(1566,139654084739231),(1567,1121515067961434281),(1568,8744810636617775857818),(1569,1342104577746755623),(1570,544997684567212088),(1571,140203504689335),(1573,13208922725547043782762),(1575,139101912670389),(1576,31133049908326391303356434),(1577,70126184012817579273388168),(1578,1121513417821560985),(1580,14966595740),(1581,3136257265096450080786),(1582,1148550411768807611),(1583,1121515067961442473),(1584,7969822187946138304648),(1586,31133455808768451767844889),(1587,186931205439580),(1588,1153058408301404313),(1589,1153058408234295449),(1590,26106159122),(1592,544994935116832809),(1593,1053964920901877919),(1594,1878069770264944690),(1595,11437553313642615029798),(1596,1387139475112869933),(1597,68727597793340),(1598,1153058409375260853),(1599,202317723697199),(1600,11476992165),(1601,186922681638989),(1602,37783101309059610884784201),(1603,8120975410),(1605,68727597662268),(1606,9335034398176925941915),(1607,3800452665382795665461),(1608,463922444504735794),(1610,104579020214661951943041087),(1611,856739739850376759401481732117),(1612,229256563843149),(1614,9335043405377388781716),(1615,230905831194677),(1616,4612100382582146244628),(1619,1121523315305283753),(1620,1396163716932083743),(1623,20871700530),(1624,14130777986337360748585),(1625,139650796011678),(1626,1612345298024915023),(1629,1531292598890307604),(1631,1711436583985127484),(1632,1139513522209980564),(1633,186922681573396),(1635,229254751510547),(1636,616563659809352239834249511062),(1638,229254751494163),(1639,4612172441276031369264),(1640,563012083009364009),(1641,1148550411768807614),(1642,210015244001311),(1643,1148557009375445182),(1644,1720444882751512638),(1646,1540300897656692758),(1647,126455112851618),(1648,1148536114761744543),(1649,1540281106178498585),(1650,104465886920727),(1651,1387139475112828948),(1652,117658147291287),(1653,25502392365),(1654,968378385838825631),(1657,2804202359321729925138),(1658,103373488145576027773673492),(1659,1612345298024521769),(1660,11364149214792748564530),(1661,210015244501023),(1662,210015244443679),(1663,9187325324954648723604),(1665,62266837902638546922160274),(1666,1144046262452740270),(1667,131954080358574),(1668,1603343596663513133),(1669,8121049138),(1670,210015244476503),(1671,4169315483214023999516),(1672,1531274456545533981),(1673,14131160825849181306930),(1674,1121514518205628585),(1675,1396149973036736550),(1677,544997684500004920),(1678,11363685296194319745077),(1680,15532464787827211018276),(1681,1153060608600146101),(1682,1153060609002799291),(1683,11363878943281715257394),(1685,1794210),(1686,227055460081734),(1687,1121523315305259177),(1688,210015244132399),(1689,1067465274222354596),(1690,112162871140533),(1692,1062978718233223331),(1693,954870333856481429),(1694,1950092727538876464),(1695,199019188805706),(1696,1139515171880214698),(1697,1153058409375260841),(1700,23576045938032805247467550),(1701,107605761446326966176481300),(1702,27717001310),(1704,29621892593281207156228121),(1705,1860043277261791305),(1706,1711436585126027341),(1707,14646948997100780822546),(1708,195721459228708),(1709,11363577188362450542617),(1710,66527030706212),(1712,210023767326779),(1713,569516497928940579173858312344),(1714,66528037658660),(1715,1148554810352017561),(1716,13825794206),(1717,1657386792527847503),(1718,25636626479),(1719,227057674674255),(1720,1657386792527568941),(1721,1711570176929833005),(1722,1540300897387798553),(1724,563016481458552877),(1725,911225422852338103480599773232),(1726,68726724927529),(1727,855786744746107034),(1728,1121523865061089433),(1729,1697925783156621341),(1730,208915598581789),(1731,14094852773211955453983),(1733,1153060609002922204),(1735,1878060425422848042),(1736,139650191917159),(1738,25233924137),(1739,94569275646117),(1740,101167216959525),(1741,14021128878653820608619),(1742,6641602579141110317219),(1743,9187564043225441697945),(1744,186931204554772),(1745,1720571878760570927),(1746,195720317820963),(1747,11437233557519181594646),(1748,7822248249101296885912),(1749,229254349103172),(1750,959370086870974617),(1751,103912238424172),(1752,1139540462862295221),(1753,195719647174733),(1754,1396185707164639270),(1755,1711436585125765173),(1756,959366237774971033),(1757,11806479219253901189161),(1759,968374537346662553),(1760,1148520721666203814),(1761,10920801280799883427865),(1762,1153058409375523015),(1767,1080992568866095295),(1768,1855516035516899364),(1769,38219361806446256315481558676411162697),(1770,77380440014875343441166504),(1771,8560118005452542083121),(1772,119860995530845),(1773,195720318345284),(1776,1540357530760839262),(1777,100066832883765),(1779,563009333626634290),(1780,231459681370210),(1781,837768495126945895),(1784,572025879401316411),(1786,98966247514167),(1788,10404224894390134603803),(1789,1612415123858407511),(1793,911158025053292038076533817372),(1794,229256563925051),(1795,66527634612279),(1797,837768495126519860),(1798,12483723315),(1799,963877533245440151),(1800,9445872505651323117724),(1801,1630362445917511722),(1802,1630362445917511754),(1803,25703538726),(1804,75264155603631956639121576),(1805,1135028614817333413),(1807,126456052383783),(1808,1144046258962169919),(1809,927845989125177494),(1810,1121499123834806441),(1814,107605761603952953134563373),(1815,128655343722617),(1816,16175161502),(1817,1153058407294886057),(1819,68726657876010),(1820,1744982),(1821,1148557009375371451),(1822,990910679572709445),(1823,8486358058452183695510),(1824,963870384338944063),(1825,264946674347497482404600463388),(1826,139101912670395),(1827,959370086870974621),(1829,846777347407683748),(1830,1139510223138218132),(1834,1153060609002799285),(1836,1053959968133062742),(1838,1153060608667197621),(1839,1148554810352115913),(1840,1153060609002741941),(1841,441404446367694870),(1842,100065759666233),(1844,1121513418693992617),(1845,136901614297225),(1846,1042376646128230051851327168562),(1848,1040432681274646678),(1849,17114734750),(1852,1121523313560445097),(1853,72544109294885952004866184),(1854,25637109887),(1855,563012083076522025),(1856,1040435979809628329),(1857,1040449724174753942),(1859,16175128734),(1860,1558357077809397851),(1861,113262516986039),(1862,1148544913002389655),(1866,1139539913106489517),(1867,196270409736233),(1868,62129588052009),(1869,1148557009375371445),(1872,1153060609002479789),(1874,102815747006615),(1875,104465954168871),(1876,1711506409349611612),(1877,106663500800151),(1878,1139540462862434491),(1879,9372026982010365313192),(1880,572019282264178729),(1881,1121499673456353444),(1883,74962256307203669542961260),(1884,93700237423229859704143944),(1885,7600900822769125843102),(1887,208922913775708),(1888,7822239234750920949799),(1889,106663500767381),(1891,233661656743974),(1893,1053968770869780564),(1894,534854176828936405283429826696),(1895,8486457137094229745748),(1897,508965585456373801),(1898,9372080998817211940988),(1899,12483289151),(1900,139651869827258),(1903,202317723689001),(1904,210019204644991),(1905,1067456478129332397),(1906,1657393389933256752),(1907,7748766872050261587590893558546460),(1908,138554573144173),(1910,1139539913106489500),(1911,231455587131428),(1912,138552223965370),(1913,382846104058011673),(1917,846776247090618516),(1918,14020606488585171869788),(1919,1711470125062791260),(1920,959373385405841557),(1922,69825565540402),(1925,9372067513858598183086),(1926,918837140468826260),(1932,139650460450984),(1933,824258248618221716),(1934,74962256064002689709572203),(1935,824258248953856148),(1936,121508182917277),(1937,1116991672023973949),(1939,113262516879511),(1943,8633923006041897058458),(1946,68727060529193),(1947,66527702081572),(1948,1035927976698961979),(1949,140203504812190),(1950,11364230276286700634171),(1951,12483289209),(1953,108205576281092440229429300),(1955,92369178271801),(1956,196819493969961),(1959,91817341935672),(1961,1022568093936507034699261296668),(1963,1058448727910678691),(1964,13134523170631635591189),(1967,27717001275),(1968,131957100691615),(1972,126455917600820),(1973,102766516906484831129141302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2441063 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23ac28888dd0d01 0x28fc64787d481bf 0x48c06f839b0a22 0x37e033854d018a) (w 0x1fc43eb8b711015 0x19c2a680df0227 0x3a2206fc0c50246 0x362c2c985710982)) (q (w 0x278c16a8af70372 0xbbc36886e90d92 0x20ac43589a51e72 0x153432180df0ffe) (w 0x2374033854103ea 0x217206fc0c50246 0x1fe440887df050a 0x15042a680df104e))) (q (q (w 0x37e062812300ce 0x37c41e8caf1d71 0x1534062812311ba 0x316033854b0a82) (w 0x15cc3698a670c45 0xcac63b86dd0dbe 0x8d40aa828d02e6 0x1f6c406883d108a)) (q (w 0xee449940df8fea 0x5cc51f8155033a 0x1aec36f898f0a22 0x1f8c092c6e311d6) (w 0x27120a8c0670a9a 0x5443eb822f1536 0x3142f280df1bc6 0x19c2a685410a96)))) (q (q (q (w 0x1b7c369898f0c86 0x48c48e880e845f 0x8bc3eb88dd02aa 0x3142f280df02a2) (w 0x19c2a685410a96 0x1b7c4c785110c86 0x2d7c19941518ffa 0x152c4208ae30246)) (q (w 0x15342a080c50bca 0x2bbc050422f80ce 0x190c69281230982 0x15343eb81550a22) (w 0x3f440540a180ce 0x37c11788210142 0x19c2a685410a96 0x5443fe85110c86))) (q (q (w 0x19a050c0c50bca 0x25f441540c5970a 0x28605080c481bf 0x1fe207ec29b10ad) (w 0x209c47781251cc2 0x20e440887df10ba 0x217432e885e82a3 0x49463b8332845f)) (q (w 0x1f8c11a8a1d02e6 0x1ff4033854d0702 0x3ca062c0c5102a 0x267c1de891d032e) (w 0xe6c1c085111922 0x23ac3878733131e 0x2964079ca0b0e6e 0x1ffc06f87e4824b))))) (q (q (q (q (w 0x153418584ed01e6 0x1c8a06fc0670a82 0x34945b184c10702 0x37e0fa864301be) (w 0x24cc3a88b631aa5 0x21ac3fd838102aa 0x21ea079c8590fc2 0x15042a680f301be)) (q (w 0x29a206fc1f500ce 0x1d6469286610982 0x5545b889330f7a 0x2e343fe83811de6) (w 0x1f8c32180c501be 0x1f22079c0670a9a 0x3cc3ff87e51de6 0x2e3403385410a9a))) (q (q (w 0x31632180c501be 0x21c406fc8f710b5 0x31454b887b01e7 0x65e03385410c86) (w 0x1c2c6b1898f0ef9 0x67c5e68511056e 0x219c3f788850fa6 0x15042a680f308d2)) (q (w 0x65c06280670a96 0x348c260839481e7 0x15042a6878501ee 0x11a40cb864300ce) (w 0x249207bc0c50096 0x23c35681430912 0x3dc15b89931ac6 0x1534321819701e6)))) (q (q (q (w 0x11a406280670a82 0x152c41d81f510d2 0x152c41d40c580ce 0x48473940f380ce) (w 0x13f415e83430502 0x2554583856281ef 0xc7c4e841978b6a 0x1c340cb8344833f)) (q (w 0x31423480670a82 0x25744d2419781e6 0x2bdc4f1830b0da2 0x15042a688dd0b52) (w 0x26da118c5e500ce 0x1ffc3f2882b053e 0xa6e1f18cd2850b 0x16dc1428ac309d2))) (q (q (w 0x19c2a081cc850b 0xa16142830a839b 0xc7e31189ff14c1 0x65c11881cd0509) (w 0x179403385410a9a 0x31720cbc0f3018a 0x72c07b80a109d2 0x19c2a68643032e)) (q (w 0x13a46e940f7818a 0x1a430482c709fa 0x190c0e584a1039a 0x19c2a585410a9a) (w 0x3cc06285e508d2 0x494034419781ee 0x153427484a11326 0x11a4033854b0a82)))))) (q (q (q (q (q (w 0x65c07b80f30bca 0x16dc14d80c50c86 0x1f0a092c0c500ce 0x247c462859915a2) (w 0xe0423687250e5a 0x494118870d039a 0x179407980f7032e 0x11a40338541018a)) (q (w 0x3de00888fa818b 0x2dc43de412582e6 0x23740aa828d024a 0x25443fc41258a22) (w 0x144446e81250f72 0x1dfc139412588aa 0x1fd43df807f051a 0x23740b981251072))) (q (q (w 0x19c2a584550a22 0x1f7c63287b6824b 0x23742a681250fb6 0x19c2a584550a22) (w 0x44e033854d0226 0x28cc76082a501ed 0x20dc3ee87c10fee 0x152c2a685110226)) (q (w 0x3de46e80c500ce 0xc5c089c2311109 0x20f442684550142 0x19c2a5854101ee) (w 0x23ea07bc0c503ea 0x14441528011046a 0x1f043fb8a331d82 0x20dc3ee884d101e)))) (q (q (q (w 0x15042a680f70246 0x3de06280670a96 0x274442385e501f9 0x144414c823d12a2) (w 0x203c3e088251d82 0x152c2a688370fba 0x3dc02580c500ce 0x4963218e6081fb)) (q (w 0x3dc3218e6101f9 0x3f4730884c81fb 0x19c2a0864301ee 0xc5c05040f7818a) (w 0x152c2a6801f0162 0x150442680f703ea 0x2c408980c500ce 0x3dc2a6801f08aa))) (q (q (w 0x2134091854b107a 0x28606280670a82 0x1d8207ec0c51095 0x19c2a685410246) (w 0x2b443b386e701fa 0x48c050864302a2 0x15342a584550a82 0x2c415380fd00ce)) (q (w 0x3dc07e812308aa 0x152c2a6801f0a82 0x1a5c50540a180ce 0x4945e440f78736) (w 0x71a07ec0670a9a 0xd2c2d48cd715ee 0x28407e8e730736 0x150407981250616))))) (q (q (q (q (w 0x5f207ec0670a9a 0x370c28b86510442 0x1aec2f78045033a 0x1b5c36d82ef046e) (w 0x1ffc0088155054a 0x3f43f287c91e7a 0x19c2a0854d0616 0x190c0508b8f04d2)) (q (w 0x1fea022c0f3024a 0x1143f0886b16e2 0x19c2a0854d024a 0x20a4062884b03ea) (w 0x3ce091884a808b 0x3ca022c0c5008a 0x115411640f3818a 0x31403385410a9a))) (q (q (w 0x212a033c0f3008a 0x11403389930922 0x11605080c50c86 0x2c12033c3df1c85) (w 0x28ec4b040a18c7a 0x151c6e2890e818b 0xe5c18f40f39146 0x22fc2f540fd983e)) (q (w 0x3cc2dc8b050b5e 0x44e3948c6681e7 0x3ca091c6311dfd 0x25bc77e40f38c72) (w 0x31c175412590f2 0x52c48b802d024a 0xfd42d081b10842 0x16e448982890466)))) (q (q (q (w 0xe342438ca70b8a 0x243c0c0871d02b6 0x7422f88a30a8e 0x29f432085c308a6) (w 0x115422e863d09be 0xd52092c0f30876 0x1e94394877914d6 0x3ba461986110f46)) (q (w 0x21e453e85b90de2 0x190431e845508ba 0x3ce079843b024a 0x35a404886af091d) (w 0x1f8a092c45f0762 0x1ff4439887519a2 0x4942df887902a3 0x3cc31e88a302fe))) (q (q (w 0x3cea092c63b0c82 0x21e40a8815b8b7e 0x49413f8ce10576 0x49631d863d0c82) (w 0x1414281848d1a05 0x496230845f024a 0x205417f805d1941 0x21e43fe884b0f8e)) (q (w 0x115422e863d14fa 0x2d6c0d582c682a3 0xe40a886050c12 0x49445184850a0a) (w 0x29f430c87fc82a3 0x17045ad814b10f2 0x3daa0bec63d0c82 0x1e8c39486d5153e))))))) (q (q (q (q (q (q (w 0x48a0cbc2ff140e 0x65c0a5814903a2 0x63c53e88790ffa 0x15c401583f08247) (w 0x51c0db81f70466 0x172c09181eb144a 0x7430085fd02fa 0x20a2091c6410c7a)) (q (w 0x1b847b587fd1482 0x21e477f87a30e52 0x24c6178f61149a 0x29f4091848f00ee) (w 0x54431d863d0c82 0x118422f88a30762 0x494079845508ba 0x14644e487fc8127))) (q (q (w 0x21e2091c87110e6 0x29f43d187fd140e 0x1ca40918f6a82a3 0x16fc31e8a7d02a2) (w 0x49404985030c76 0x24e079845508ba 0x3dac3fe823517e9 0x7b2091c72914fa)) (q (w 0x212c237846d00ba 0x18f453e87290ffa 0x542092c63d02a2 0x115422e88710246) (w 0x44c3d18ea88247 0x3cc04981230686 0x44e22e845514fa 0x48e6fa87bb0fe1)))) (q (q (q (w 0x3cc4388511015d 0x1d4460940af88aa 0x20543fe823513c6 0x24c05788f90b7e) (w 0x2bdc0898455008a 0x24c05788f90b7e 0x2a6407e40af81e6 0x44c02280af0686)) (q (w 0x117422a8093024a 0x131c46c86908127 0xdfc3e940af979e 0x382c79a87d481e7) (w 0x3bcc3f140fd9006 0x281c02e89a28227 0x1f1c425886910f2 0x11740228a7d0ffa))) (q (q (w 0x268c503412588aa 0x6b40a441519bb2 0x352c15d817f0296 0x2c0447286db102a) (w 0x11c4392872b0e5e 0xa8400e88a311be 0x212c43d87c700ba 0x44c22a81250126)) (q (w 0x11543e3884b1076 0x121c65340938ffa 0x1e8a089c8a3121e 0xa7c45a82ff1656) (w 0x298c5f88872824b 0x3b3443a808911be 0x125c22a8461180e 0x2e2458d40898126))))) (q (q (q (q (w 0x298c43981498b46 0xbb417788290142 0x5f602288751146 0x65e11a832b1321) (w 0x21cc0cb85b910f5 0x5540be89430a26 0x205414f845511be 0x1ff402288750456)) (q (w 0x7c3f18089057a 0x20bc43d417d8126 0x49443a89950c82 0x8d40be8a7d10f2) (w 0xa7c04482bd102a 0x11743fe88710fc6 0x7c049849708aa 0x8d414f882e8113))) (q (q (w 0x118415e8b6482fb 0x21c20cbc49708aa 0x226049808903f2 0x1f54404832b017d) (w 0x1e8c3aa8adc817f 0x1ff453e8879140e 0x115422e884b1076 0x28c443d419d8112)) (q (w 0x8d41458dd50c7a 0x174c29787fd1c3e 0x224049849704d2 0xcac51541ab833a) (w 0x212c434887b0306 0x6740d58c690c7a 0x24c24b845508ba 0x29c40a41838112)))) (q (q (q (w 0x20520cec8a3058a 0x60c0ce801f032e 0x11443a41838126 0x65c053801e833b) (w 0x65e04988a3057a 0xe040aa8d21193d 0x204c40f84c505fe 0x378c22a880f08ba)) (q (w 0x1fc440d84150fae 0x65c049819d101a 0xbfc5ea41ab8306 0x21e43f182350516) (w 0x1154425883b0ffa 0x60c0ce80890356 0x22420a88748113 0x352044c0930306))) (q (q (w 0x30c41758311009a 0x3d842e58e23042e 0x1361a184fd087e 0x285a049c12f0c75) (w 0xcc1b8412f858a 0x4de21c85cd026e 0x115c00780991d5d 0x17fc7718183808a)) (q (w 0x151c2d281fd0c4a 0x540078413026e 0x12e20cec04508ae 0x2640c1845d1526) (w 0x115c00a8547001e 0x6ae0ce86210bfe 0x6b622e838f0971 0x674314809913fe)))))) (q (q (q (q (q (w 0x115c00a81ab026e 0x227a09bc045001e 0x2640d6419d8582 0x253a0d5c457001e) (w 0x6b600780330a16 0x6c601483511771 0x6b4695843d0b99 0x151c007809908ba)) (q (w 0x3abc0228457002a 0x26402281ab026e 0x34120d5c00f08ae 0x3b425f845d0a16) (w 0x3c0d583510c52 0x3aba09bc045026e 0x3c04c89150c4e 0x6ae0228457002a))) (q (q (w 0x208411e8b5f1261 0x6b64468893106a 0x71e40a823d1051 0x71c2b385131e09) (w 0x3c04c81ad10e6 0x11422b81370356 0x9fc76c83aa835b 0x118c232800d0312)) (q (w 0x11400a800f0132 0x115c09b81ad057a 0xe04706872c826f 0x212c439883b0a26) (w 0x130422b800f0132 0x320d5c1370356 0x118c23284fb02be 0x6ac189845702bf)))) (q (q (q (w 0x18ba0d5c13711aa 0x115c04c83251a26 0x26441481ab001e 0x23720d5c00f08ae) (w 0x151c38281ab0e3a 0x5400780990306 0xc4c0af418388ae 0x115c09b88d50306)) (q (w 0x151c3228a5c826f 0x3c00a88cf02bf 0x1eec5584183826e 0x37a20d5c8b305fe) (w 0x24043d188730a26 0x60c007809910f2 0xb146534099826e 0x115c04c4183893a))) (q (q (w 0x28e24c80a2835b 0x71e1d68a5b1145 0xaf404589d51145 0x15141d684768397) (w 0x28ac17f8b42839b 0x7b631e860483d7 0x7d611a815514a1 0x8d40aa89e31ba1)) (q (w 0x189426e8bb283fb 0x234c54586208443 0x345a116c221061e 0x12743054231945a) (w 0xa6e0368f1a850b 0x2c600f81150161 0x7c04780f11d99 0x25e2047c08b057a))))) (q (q (q (q (w 0x21b208ac3370446 0x3902111c8931426 0x1fc3df42a589da 0x17442ae847f1416) (w 0xc2e25d8898854f 0xc4e1d48495091d 0x21fa199c5771cfd 0x1f943e4883d137a)) (q (w 0x2560038094866f 0x35a1a2c00701a9 0x2406a4007800e 0x13e027800c8013) (w 0x32024c0490019 0x233c0e9400d80a2 0x35622e8b4680a3 0x33e206bc2a10ef5))) (q (q (w 0x14bc32641d39c1a 0xd56288875c869f 0x2a3a1abc0451429 0x11ec15343718a22) (w 0x2be02d80ae854f 0x241a026c00f0099 0x9240d5437f8ab6 0x23e0e5808e8357)) (q (w 0x193c33e8331134d 0x27b20e5c23d0ca6 0x19442948527029e 0x5ee359817a8663) (w 0x3964a380e51975 0x162417d81571869 0xe3664c8ee685f7 0x19dc1c7cbe70c5d)))) (q (q (q (w 0x25642048610872b 0x17dc3c68969099a 0x30c01783e4872f 0x625884af0002) (w 0x15141d689ad0865 0xbe24989810036 0xeae2c48153170d 0x22ea1d8c185050d)) (q (w 0x1f41df43b98576 0x1c2c3998481124e 0x287c69143bd8736 0x125c04742218442) (w 0xef65a583bc811f 0x24941dfc11f0129 0xf7e15b818904fe 0x9fc492811f1c1d))) (q (q (w 0x2454058411f856e 0xfd602e815087c7 0x32fa209c2bd0e7d 0x934309441585fe) (w 0x263c4b4861f12fe 0x13cc67d44378a22 0x17cc4b58306887b 0x116e09d815888a7)) (q (w 0x100c1988bb50025 0x18b2009c0230816 0x4640044023996a 0x4641a243319d56) (w 0x2d463043318662 0x361a05ac06d093a 0x2284451440389ee 0x39626280e488bf)))))))) (q (q (q (q (q (q (q (w 0x2f22230c2b70af5 0x25c46ad4463930e 0x16d44684465846a 0x2b6a239c6410b6e) (w 0x115404b4477856a 0x1e8c5428d7d0fca 0x2d43fe88971166 0x182c5ae854d003e)) (q (w 0x205424e82bd1b3e 0x443af83bc812f 0x12163d48d0c877b 0x3a94588448794d6) (w 0x74421c8e8b0072 0x12262de889b1a72 0x3b544148bc701f9 0x5cc0cf40fd8c56))) (q (q (w 0x67e262897282e7 0x2fa245c21d1e4d 0x2fe3ff87f1143a 0x2fa24ac0eb0661) (w 0x23b447040bf8c56 0x12ee08188288973 0x40a26fc4f11279 0x385c68644fb88ae)) (q (w 0x2af45598aa08a0b 0x10f461386788a17 0x15762a489f08a77 0x2d22b3c3810f41) (w 0x4943fe40b58586 0x1fc66e456d8fc6 0xa3c11a8d508b33 0x205476987fc851f)))) (q (q (q (w 0x14aa2cfc7e310e6 0x143e4c789470a1e 0x29ca2d0c391166d 0x24b46ba45b19316) (w 0x2c7443945b399fa 0x173615e82848b97 0x1ff42e8c3df1135 0x1ff414787c68bc7)) (q (w 0x19b2147c85b102a 0x7c474045e58992 0x7c60f88e788bd7 0x18663d1814b1ddd) (w 0x1e603e80791159 0x176a03ece8b05c9 0x2d6c2e74485890a 0x190e25b807c8c63))) (q (q (w 0x19362b8843907e1 0x190a335c11b0689 0x226c0e8864d12be 0x191463e464388b2) (w 0x88e71082228cef 0x1842152c2a505c5 0x2ea2171c5851552 0x2622345c58f1402)) (q (w 0x12ea348cf49065a 0x240c370886f1486 0x2194317807f0f5e 0xc2e3e8830b103e) (w 0x20a47708e050f59 0xc2e43d830b0206 0xa9631682a50c5d 0x1b1433b830b10e9))))) (q (q (q (q (w 0x191400a8545122a 0x29f4171887a8617 0x88c185887916c6 0x88e1858bc1122a) (w 0x88c33b85451781 0x88c3628bc08447 0x2c32642238c8a 0x2b4c4b189bc8617)) (q (w 0x194c1b48c968977 0x193632b86710d36 0x278a0d2c1a50c41 0x12ba33bc5170486) (w 0xe861d08429085a 0xe161d18ba30709 0x1a5e2f989370bb9 0x25b2356c49918bd))) (q (q (w 0x22d443a46af8996 0x10c443446d792d2 0x25a417b8469197e 0xb3c142868e8863) (w 0x1b6e5ab87af0dc2 0xa2436ecd1d0c3d 0x8dc36982f70db6 0x20ea36dc9691166)) (q (w 0x39a4374c87115a2 0x2d5c3d78a850db6 0x169c3158b6310b6 0x15344b488b3112e) (w 0x269236dc4550dae 0x8dc12482cf16d2 0x225c2d386db0da6 0x1b6e4b488b30dae)))) (q (q (q (w 0x78436d84a709a1 0x10c44d780dd0816 0x1b3c19286d7112e 0x8dc4b48a071166) (w 0x3745b4884c81bb 0x1b5c44b84310b4e 0x3764b482371166 0x21ea0f0ca7d1571)) (q (w 0x102e00780dd81ba 0x102c4b4860f03c1 0x225c2d48afc83c3 0x37606e89691b6e) (w 0xbdc11b82a30db9 0x25a46db88770da6 0x1440af42f781ba 0x52c1768eb282bf))) (q (q (w 0x1d443ce85290c26 0x92e12585f68817 0x2d2218c8971681 0x57444d46d7803e) (w 0xcac1a446db9b72 0x1bb62668b6e8dbb 0xa1c14082b919bd 0x18ec31e88768de3)) (q (w 0x3bb237ec3470d7a 0x23c42374705818e 0x1c1e2f9878d128e 0x20543fe85110389) (w 0x29ca378c7070de2 0x1c1e43a87e31c3e 0x1c2e0298efb02c5 0x1c3614382b319bd)))))) (q (q (q (q (q (w 0x1c3416581a918cd 0x3304131870b0946 0x72423780530de2 0x17cc3c6894705ca) (w 0x21c44258b1b1146 0x130454584170836 0x18ec31e86fd0e0a 0xb408c86bd0b72)) (q (w 0xb940e482e7018e 0x8fc32c41c9868e 0x29e15c80a68947 0x117a32cc5b71605) (w 0xb8a22fc549075a 0xd2c04a42e3898a 0x9fa1a5c9251492 0xc2a1dfc283077e))) (q (q (w 0x9d2208cd390822 0x1f9213ac07f0532 0x5ae18b884d02d6 0x4c214cc73514d9) (w 0x14440b54131858a 0x21d443d8131017e 0x11fc03b86851bc2 0x18b43d7873510b6)) (q (w 0x21a205fc87b16c6 0x1202098c07f0dba 0x1e4c475816b84da 0x268218bc78b137e) (w 0x19b235eca7f18a2 0x1dd236ecceb1b0a 0x160433646f19b1e 0x5a400b45818b06)))) (q (q (q (w 0x225200bc2830502 0x8045ac45839472 0x8063bc88eb0bae 0x34c410386f11dc9) (w 0x146410087b10c5e 0x77c1fe866e8403 0x77e309861101d2 0x9ac09e819902f1)) (q (w 0x1de45ac85f50bae 0x1e8c3d28a85130a 0x22ac70a8e1303be 0x2664086867d0d62) (w 0x265c31685530402 0x14c42148e148333 0x1ebc3d68a850ed6 0x77e28c84490c5a))) (q (q (w 0x126c23c41998332 0x6f40df80788403 0x9ae33c8c1a837b 0xff644d81811179) (w 0x226c22a81890789 0x112637788aa8853 0x142401c821d0c75 0x205403f88f48937)) (q (w 0x16c2284c7c710b6 0x30543e387e30022 0x154e3c288751076 0x290c37187790d25) (w 0xd0c5a7899a8b63 0x139601584e48d27 0x373a032c0651135 0x312a1abc357008a))))) (q (q (q (q (w 0x27d44e646b18aea 0x1bc65848499008a 0xd4a25cc4b91741 0x11241f24353987a) (w 0x1bf60e8889a8893 0x1c167808acd1c1d 0x5aa1a9cc4706a5 0x18ea0b5c91f137e)) (q (w 0x13f42d485c106a6 0x48408e8cc88e17 0x4861a185b71ce6 0x3672142c2c50509) (w 0x226c2cd818903a2 0x333a386c04b0912 0x253238ec5850456 0x2de2391c62306a2))) (q (q (w 0x155a396cb830aae 0x2e3c24c84910ba2 0x6d2397c99318fa 0x1220d9c1b303e6) (w 0x19d436641b58012 0x19d668d887483e7 0x13547228c8d01a1 0x21c2068c4db1516)) (q (w 0x206a26ac83b185a 0xb143474737852e 0x25c3e3473f8ec2 0xd3c4b488df077a) (w 0x1f8c51c839b0e9a 0x152c2a688731076 0xbd442d85d30b52 0x37ea04bc00f10d2)))) (q (q (q (w 0x39fc54287e31612 0xbd459a85770f46 0x2c2441d434f8a5e 0x1c8411e87e312ba) (w 0xd3c439870b102a 0x14bc42d82f509d2 0x14c41028c50869f 0x1c2c43988c71576)) (q (w 0x8f41228243102a 0x67c3d18a850d0a 0xbd4274834f1096 0x216c007886909de) (w 0x67e04b88750a5e 0x151c43a8f350fc5 0x1c2c53842058a82 0x1e7435082d70b96))) (q (q (w 0x3244f185ef0956 0x25c3fe8e0d10ea 0x8144388b0b033e 0xbd4274800f10d2) (w 0x133c57340979052 0xd7c397884b025a 0x19e433188150d46 0x4543d382930556)) (q (w 0x8ac2c289b50e3a 0x21d43f1883b1792 0x13dc2a085470a8a 0x21ec010832509ea) (w 0x20a417a809716c6 0x2d8a010c85b09d2 0x25e27484fb0126 0x142a064c0cd10e9))))))) (q (q (q (q (q (q (w 0x20ec1cd8c850952 0x21cc2bb80c90aa2 0x13f41a3849b0b7e 0x13a400788690c76) (w 0x216c43a809710e2 0x25e30780971782 0x126a066c4fb16c5 0x45631d83470b6a)) (q (w 0x13a40108097019a 0x2e8452e87e28043 0x1e8c11a8a850ffa 0x14646ec8abd1bce) (w 0x12a43d18abc812f 0x20ec3e38c851442 0x25c3028499093a 0x21cc42d887510e2))) (q (q (w 0xd1c40a849b0b7e 0x21a4049863b09fa 0x8427d84e916c6 0x2bf44f0409795fa) (w 0x39b43d140cd812e 0x29743fe87470516 0x2054390823d0fc6 0x17041a9887109d6)) (q (w 0x18ec2dc8869063a 0x21d4066887b001e 0x2bf401084e910b6 0x21cc04b882905ea) (w 0x7fc256837e825b 0x5ea0cfc2f50a26 0x67c40a417b8caa 0x18ec2e18b0703ff)))) (q (q (q (w 0x25c4148afd09d2 0x8160078869025a 0x1ff2066c0cd10f5 0x21d21a7c87519a2) (w 0xd3c63e88150e42 0x25c41482f50042 0x3341028871025a 0x20a457e81fe840b)) (q (w 0x3340078869012e 0x8143f18d43025a 0x16d460b40978042 0x1a3c06e86de819b) (w 0x181c162885b0ffa 0x3344248021059e 0x336274809716c6 0x2d8c06681151051))) (q (q (w 0x1422066c09709d2 0x6b2096c7af0dc2 0x35f2066c0cd0ab6 0x8463e87fd112e) (w 0x8606687e30ab6 0x3343f18cb10c5d 0x2054007887b0656 0x2a1c31741ff8042)) (q (w 0x7fc3fe833b10e2 0x25c007887b0656 0x8440a80cd0fc6 0x21c461c88ee83ff) (w 0xbd406687e30b5e 0x4544148021102a 0x13a404b81ff16c6 0x2d8c2d3818a8043))))) (q (q (q (q (w 0x8443980970b52 0x542d381ac8043 0xcec0c5409788ae 0x8430786451792) (w 0x25c27d8829001e 0x84307800f0c8a 0x33602c88cc812f 0x21a4254851313cd)) (q (w 0x8d469f8873012e 0xbfc2e587a50ede 0x190443a87fd0aee 0x7c440a85b910e6) (w 0x62e010809716c6 0x3ba42898a3506fd 0x16e443986410c1e 0xb04010809716c6))) (q (q (w 0xd1c00441ad8316 0x3cbc17280eb0092 0x17141768b5519fe 0x67c289882906fe) (w 0x6b40ae81611dd2 0x21cc32088690c1e 0x2d8c0f888150b72 0x1260c58021012e)) (q (w 0x12425486191411 0x2d8c2dc887310d2 0x2c244254161812e 0x23a40db80ab003a) (w 0x58413082651a0e 0x28243d187290b8a 0x2d8c2dc88730c82 0x62c4a282c10042)))) (q (q (q (w 0x21a402484a90a8e 0x16340ba4049812e 0x163422d40ab8a66 0x1d543bc86a712fe) (w 0x7643d187a50cfa 0x102c17689e30c26 0x9242888193148e 0x78c6bd41618b0a)) (q (w 0x25fc379837906f6 0x1a9c251871b1bb6 0x19e43aa86850ef2 0x7643d187a50cfa) (w 0x5d62c285110c26 0x21d40b08815146a 0x190442d84ef09d6 0x25c434802116c6))) (q (q (w 0xb0402488710326 0x184433c85e482c3 0xc0c48f87a50222 0x5d43a888e50602) (w 0x13ac43a858512fe 0x2d8c320885b09de 0x64c04b88690042 0x5840a5804910e2)) (q (w 0x266c24a897482eb 0xbd403988290686 0x2f7443a418b85da 0x52c0ba88150316) (w 0x845b1864102c2 0x5860248871012e 0x352411d8c510a69 0x2a1427789c90d0a)))))) (q (q (q (q (q (w 0x25fc6b5814f10b6 0x1e940ec87550ef2 0x161445a82ff0f46 0x14440b088750ffa) (w 0x21a40108b630c82 0x1244388193012e 0x58607683308093 0x5bc19382750f8d)) (q (w 0x19b440a867918aa 0x2ab417683010316 0x21d409287fd0456 0x1f8c0108b630c82) (w 0x132c2648dd90092 0x21a442d84eb09de 0xf2c23c4175812e 0x5d63708174833f))) (q (q (w 0x29aa0d6c6c11155 0x5d430887a50ef2 0x8432088750b0a 0x25c5b180490fc6) (w 0x1ddc2c28a6a82eb 0x1243f1887502ea 0x8404b8b630c82 0x220428c8aba8043)) (q (w 0x12644a8889111e 0x16fc0f783750ae1 0x3d477883191a66 0x25e0078a4704ca) (w 0x29220bac1430319 0x29320dbc1750c72 0x37044ba818d0662 0x99404b80f50686)))) (q (q (q (w 0x25e00781b7148e 0x360207ac1210229 0x1d5c2384115893e 0x78e08f8c22836f) (w 0x6da0f7c4ed1591 0x145432883a500ae 0x19f45ba870915fe 0x28ba0dbc8ab0cf2)) (q (w 0x1484557416f82de 0x13c422189fd0976 0x1ec08787b483ff 0x6dc279843d0252) (w 0x8f40f7816f03fe 0x43e0088295015e 0x26450b85a70c89 0x29a204cc0150576))) (q (q (w 0x3d5a0b7c85514fa 0x36c25841b782fe 0x1ebc39484c708de 0x3f20f7c7ad0dd6) (w 0x26608180990446 0x232a07ec6450d89 0xf740df81ff8376 0xf740ff420587c2)) (q (w 0x157c2b0824307c2 0x20ea0ffc76913c6 0x242206fc87101be 0x2b741484223898a) (w 0x174c41d84691826 0x17b40978d268633 0xc6429386451782 0x1f8c3d187550daa))))) (q (q (q (q (w 0x237c09288b50b0a 0x11a430787fd05fe 0x846f843198ba6 0x21a4081845d1052) (w 0x14443a82230b0a 0x21d2193c46910f6 0x3c43482230b5e 0x8453b4327864e)) (q (w 0x941e0434f90b6 0x2bc2c785910e1e 0x4415589490e56 0x1f8c54b87c718ce) (w 0x11a446f864109c6 0x2be41d834f10ea 0x1b7416c86910cf1 0x1e8c613843d1b0a))) (q (q (w 0x1ca42c8813b1276 0x252432f83ef0e4a 0x1a2c23488df18ce 0x2bc43d883b0a22) (w 0x21c44348dd90446 0x9242348327002a 0x11a46ec84e6815f 0x7845bb422385fe)) (q (w 0x88c0818829064f 0x2bc3fe84690042 0xd4c057808886a7 0x78436f435390f6) (w 0x23c23988290ec2 0x19042d784970c1a 0x2f542d78870811f 0xa7c41d8815046a)))) (q (q (q (w 0x2de409787fd0fc6 0x20ec1a788710a82 0x3c6ec864105fe 0xc6443a8353011e) (w 0x23e23480af0ffa 0x11a400783f510d1 0x11a40a8886883c3 0xc6646f847082a3)) (q (w 0x5440818bfd1051 0x1f1c47881e110f6 0x11a405787fd011e 0x20a419387fc811f) (w 0x3c081887b00a2 0x1ff2057c4690042 0x8431580510446 0x2be30a80af08d2))) (q (q (w 0x1eb2098c1311029 0x4c415b8d0d14ea 0x21a43e383f50ffa 0x216c23480151bb2) (w 0x5f43fe4131815e 0x189c40a82c30fc6 0x152c098811516ba 0x2bc00a8dd9011e)) (q (w 0x2dec061413188d2 0x15c02d8369047e 0x12bc25882730652 0x1b9c13a8da108da) (w 0x1f8c70f89470dd6 0x29ec27187330e76 0x205446b807f14da 0x216c234801510d2))))))))) (q (q (q (q (q (q (q (q (w 0x38343cf41518f8e 0x54415b80f50ffa 0x359c30387c70512 0x21a4010808f0a96) (w 0x11a405780151bb2 0x2be098887b0c82 0x23c431381cd1c3d 0x92447182350462)) (q (w 0x20541958a910512 0x2bc249898710f6 0x15f207ac08f0a96 0x124c4c3846900a2) (w 0x2a4407a87fd0582 0x146047854b015e 0x1e8c36a815501ad 0xaf43e38869082a))) (q (q (w 0x1f8c54882b70ffa 0x261c30780510772 0x23c05784930a96 0x1f1a028c0af08ba) (w 0x25a45368747122a 0x20543d787ad0e6a 0x216c01080990f56 0x40c43a8585011e)) (q (w 0x183c007887b08d2 0x183c00780fd00a2 0x1f8a04cc051011e 0x1e943bc8a6b08be) (w 0x21d42c2808f0c22 0x2bc43fe40af80a2 0xa6452740d79a5e 0x35c2cf89150f8e)))) (q (q (q (w 0x20542dc88730a26 0x14443a8585011e 0x3764057802110b6 0x15b206bc4690132) (w 0x21d406b89ad03e2 0xb8c43d40d780a2 0x21d4057802101ae 0x21a42348dd900a2)) (q (w 0x196c53640af8132 0x57a06bc7c70042 0x3684029874f03e2 0xf7c30887a30e52) (w 0x35c40a860f056e 0x2bc24989eb093e 0x11a404c8dd9011e 0x35e02888750b0a))) (q (q (w 0x1f1c06b88a90ff9 0x2646ec80af093e 0x21d42c2808f08d2 0x2e433e409980a2) (w 0x194c0b683710962 0x1d7c3ba87550d92 0x76411c823b06fa 0x280c21b87a30f3a)) (q (w 0x8445a82ff1bce 0x14443a85110b0a 0x271461f87e2815f 0x271c24987fd0eaa) (w 0x161404787fd015e 0x1e2057c05110ea 0x25fc493847f0276 0x1a140ec87550e6a))))) (q (q (q (q (w 0x840c587a306fa 0x27ac3e386111406 0xadc4d681151522 0x37642c2808f015e) (w 0x14443a851108d2 0x8a4379407990d2 0x1a942238ae90bba 0x1de4325871f06e2)) (q (w 0x9042518755150a 0x1e941be8383047e 0x18445018de70f46 0x14442c2808f076a) (w 0x205405cc05110ea 0x21c45e08dd900f2 0x11a43078099002a 0x7d440a407980a2))) (q (q (w 0x21d42c287fd015e 0x376402885510fc6 0x5443488710a22 0x11a404780790a8a) (w 0x21c46ec80b88133 0x23c03c8545002a 0x62c79a40af88d2 0x2f0404c80af102a)) (q (w 0x15442a287e3002a 0x23c234860f00f2 0x322028c05110ea 0x1e643a88730aee) (w 0xf601e80db0185 0x23e320812109f9 0x170c7468b071d05 0xeb432084328133)))) (q (q (q (w 0x2be2a286c50926 0x168a05cc3db1a71 0x86c0c740d79272 0x3f62768d4c81eb) (w 0x112201dc03b04e1 0x24bc6ba84af073a 0x26fc3648d2d1e92 0x4862768511123e)) (q (w 0xc2a098cda9077d 0x5460e88b1b096e 0x3741dc87ad0f55 0x183c12482cf1792) (w 0x29c45140dd90f6 0x57e2e08b02814f 0x4061ad810106c5 0x231419480ff06b9))) (q (q (w 0x3fe3cb86630f16 0x5b66398d7f050d 0x7fa0bec54d0509 0xcf20c5c61f048a) (w 0x3c8c02441d98062 0x30f421c8d688093 0x9f459e41e18ae2 0x1e2c4df82e083eb)) (q (w 0x19ea0ffce390bee 0x17dc3c58d6f072e 0x11c40eb80608447 0x35ac51b8c4480c3) (w 0x1e2c4df87930ef2 0xe9c08e816c8463 0x5b61a185b51352 0xa1a138c16105c9)))))) (q (q (q (q (q (w 0x86c39882e502c2 0xc44198421b842e 0x111a139c2e505d6 0x2b7c05584010d56) (w 0x8fc13740ab8a22 0x8c1c6426f9b4a 0xc5c2fc42758a22 0x5860b082ea850b)) (q (w 0x24e4660429980fa 0x2eea170c2b512f6 0xdf433686530476 0x11bc6738471080e) (w 0xc5e7ac89da85c7 0x426084810d08fd 0x1ee094807b013d 0x27e0e885bb00f9))) (q (q (w 0x47449043279146 0x2fcc03b88c08653 0x143219ec2831c72 0xd121a7c43f187a) (w 0x293408e835381da 0x186c723411d9636 0x1374068435f9172 0x228c0e8895e81a3)) (q (w 0xdd611d865286c7 0xdee3c5851113c5 0x2b921bfc06d1df5 0xe36287867706fa) (w 0x19c462d868900c1 0x266c198828080c3 0xe5e15a834300d6 0xc4a1d2c52313b5)))) (q (q (q (w 0x13fc583808b0a06 0xeb60c488a28627 0xee6627806b1755 0x2d6201dc03f0075) (w 0xfe0c982cd1d4e 0x5e409e80031435 0x193c1b389a0827b 0x38b40ab823b1aba)) (q (w 0x31420bcc5110546 0x36a410c43bd999a 0xbf412a43c18506 0xbf61518c7884ab) (w 0x15c4041843900f9 0x2ca43e340839662 0x27ec1e187e308ca 0x1ff4438884b046a))) (q (q (w 0x27742cf43cb95ee 0x226a1eecaf7051e 0xf7443a407180e2 0xbb418e83cb08aa) (w 0x24c31d8573102a 0x69431084fd0c4a 0x114260804b0c7a 0xf763a487ae8797)) (q (w 0x14a40a588311135 0xf744d882bb15ee 0x87c3d78755003a 0x87e3d887790bae) (w 0x129c43d8b630c59 0x11e433581b487bf 0x6e41a0837705d2 0x2bdc2b08b191832))))) (q (q (q (q (w 0xd4443d8183093a 0x11545b1861b008a 0xf743b58873043e 0x12c22a83df0f5a) (w 0x38f460c41b5894e 0x740b280710bfa 0x1082038c2bb10f6 0x157c60c83db06ee)) (q (w 0x1104038818315ee 0x21cc2ea8b631a0e 0x1dac3bc84551c4a 0x12c3d687b107ba) (w 0x3914187804510f6 0xf7a038c6290622 0x129c0da807108aa 0x1c32038c04510ea))) (q (q (w 0x2a1426a41b59362 0x18b4188c7af043f 0x129c0da845516c6 0x1321e5c3cb10f6) (w 0x212026c0450c7a 0x894346835b0542 0xe741de864f065a 0x1ebc39a890308fa)) (q (w 0x13443d8b630c5a 0x8e411d8829102a 0x2bdc30f8237046a 0x21609b886908f6) (w 0x8de4398e990fc5 0x1ff20e3c545038d 0x11411bc875046e 0x1dc481885a8543)))) (q (q (q (w 0x1de4331819487bb 0x10c2ce8755150a 0x24ac3d787b10f6a 0x21d4316865d1832) (w 0x35b41cc4043808a 0x26ec2ce82391276 0x237c41d83c30ea2 0x2d8c2798d151826)) (q (w 0x21cc42585750086 0x21ec43a87fd10e2 0x12c15d819310d2 0x1444254043808a) (w 0x1321efc8790733 0x65a026c63d034a 0x83431741978096 0xaec140831d041b))) (q (q (w 0x30fc0cb80de87df 0x134081887b10d2 0x37e1ef80811362 0x9f459d823302c9) (w 0x12841f780a91cf6 0x12c0228e250576 0x69406f85fd10f6 0x1340818b630086)) (q (w 0x2a61ef80811362 0x112c1f483c913ad 0xc3c7228d0702ca 0x267443843e98c52) (w 0xc7431787af150a 0xaec52f828102d2 0x2044d8804d10f6 0xd2442d43ef87be))))))) (q (q (q (q (q (q (w 0xfac04643f590f6 0xf341f489d70072 0x59472288d30792 0x292c59d82e70466) (w 0xaec43483f5063a 0x17f402580451c4a 0x13402181a501be 0x1dc04089b10206)) (q (w 0x2a431383ef19d2 0x341c0b2408d87be 0x7dc0b240a9861e 0x2a47768629004e) (w 0x23468a8791003a 0x10c0d280df0bfa 0x12c04089b1009a 0xaec71283df008a))) (q (q (w 0x12c11b401d8206 0x23602582a08087 0x9f41d4834f091d 0x3d5c58d8e8b1862) (w 0x234c0b388a303a2 0x1342e740a98b36 0x74474584110436 0x2a402283631146)) (q (w 0x12c022801d0206 0x8dc0cb8493038e 0x2a60258045003a 0x1fdc4238155084d) (w 0x5c410540df8fba 0x1bbc00280bd1156 0x29ac1ff83e50e32 0x2a143f1822b1802)))) (q (q (q (w 0x257c46982e8800b 0x18a42b98486817b 0x1425784c110b6 0x2dc05e81b905ba) (w 0x1f8c211831d0ab6 0x121c3888b74800b 0x2fb4263885b07ca 0x1f8c00284b1096a)) (q (w 0x1bac3bc887101be 0x1ec43da88750846 0x18bc01c87af0f5a 0x12c18e8341067e) (w 0x742ab83b50ab6 0x119c0278365008a 0x18f443d80a916c6 0x63206fc10310d2))) (q (q (w 0x40c139827f039e 0x1cb47074165803a 0x11400e834101be 0x40c0548467009e) (w 0x69401a86f481bf 0x39ac2ff8e0f07a2 0x37c0b282bd0c06 0x155c027837306de)) (q (w 0x2a42338045003a 0x1443a40df8206 0x12c442d8b37073a 0x1cd4375877910e2) (w 0x1ebc3d687b10f6a 0xe443d8b630c5e 0xc741a0833f0686 0x17fc0d284c11c7e))))) (q (q (q (q (w 0x21a423380df0432 0x11400e81030152 0x1dc4818068800b 0x37c0438bf081bf) (w 0xcfc2dd8038810f 0x2cfc4a640df8682 0x14e4672890282e3 0x1a406f85b910f6)) (q (w 0x40c025801d10d2 0x1a605480050a8a 0xaf406f853904fd 0xf9a002c00500d2) (w 0x1a600283410b76 0x1a72043c0870501 0x744348087057a 0x3862043c1030096))) (q (q (w 0x5c472284170836 0x14f41ea8601034a 0x6c0228281050e 0x21c20985bb003a) (w 0x2a403485b910f6 0x21ec1ee80050206 0x40c05488690b72 0x30f430084fc80d3)) (q (w 0x12341b7838718a6 0xb9c0b28e45009e 0x2a40228ce9149a 0x1408a801b00d2) (w 0xa1c081821b003a 0xddc394856e810f 0x10d431983d30f5e 0x2be401c887b16c6)))) (q (q (q (w 0x21c18e83410686 0x119c034804b031a 0x45400d80a90206 0x86a043c01d000a) (w 0x40c04380df867e 0x21ec5b1820c810f 0x456081831d0686 0x7b40278c3d1c1d)) (q (w 0xa1c13f82bd0942 0x37c0c68087022a 0x1a40028045003a 0x1608180a908ce) (w 0x8da034c63d09f9 0x74022804b000a 0x16bc047400587be 0x15cc2448896803b))) (q (q (w 0x25942e84087800a 0xadc2308645171e 0x12047c60f000a 0xbfc3fe40a988aa) (w 0x456010862c81bf 0x2dac3ce893b0152 0x21e43d8087011e 0x257c745829912e9)) (q (w 0x20ca047c0050dfa 0xadc04785951a6a 0x45443d408f800a 0x1e7449d84550153) (w 0x23c002857316d6 0x183c002808f0c86 0x2dac15b80a2811f 0x1eb4542896909aa)))))) (q (q (q (q (q (w 0x225c30780a90f5e 0x21c002808f08aa 0x21e043860f1782 0x1ec4282877914f1) (w 0x11443d862d045e 0x5c438408f90f2 0x234c58d827d04ee 0x2fcc22a808f03c2)) (q (w 0x5a40c4814702fe 0x114434887b000a 0x59a047c08710f2 0x2a67ab85d91d2a) (w 0x3440258045046e 0x23c002808710f2 0x143588070822b 0x2a7405e407190f2))) (q (q (w 0x1bac03881d10796 0x21d43d787ad150a 0xefc3168e8b171e 0xaec5b1850704fe) (w 0x21ec08a84551cd2 0x21e4068804510d2 0x1c60478005010e 0x1c40da89b1046d)) (q (w 0x21c43c804b008a 0x14646fd4071800a 0x21e439887110b6 0x226a047c89b0009) (w 0x31ca038c00500e2 0x170c4d483a71622 0x1a4026822d08aa 0x1361a180050c7a)))) (q (q (q (w 0xd0c0c48a49046d 0x2c9a034c071003a 0x25205ec14702c2 0x370415e8f6108aa) (w 0x741a18005017a 0x3d841a2409580e2 0xbe45938cc901da 0xd0c0348095050e)) (q (w 0x1444d8071003a 0x4561fc8150812b 0x56c0768ea512ea 0x23c58d8a4d03a2) (w 0x1c41a1804d012a 0x2c6c0e88918809b 0x292405e8974811f 0xc6a04ac0710686))) (q (q (w 0x3bc1a2415181f2 0x2540a8899b1ec2 0x344272808f00d2 0x1c400e8343000a) (w 0x76002889b009a 0xaec00286671135 0x1422b8071003a 0x760ad8cb2800b)) (q (w 0xf3a026cc3710f1 0xecc26a84991e16 0x184c2c288750676 0x13469c840f081a) (w 0x1ebc3d68a8512d2 0xd41a3887b0c5e 0xbb469a821d003a 0x1444d84550b46))))) (q (q (q (q (w 0x12c43c8459063a 0x1c631e822c80d3 0x23e0e88ab50821 0x21e40108b1f10f5) (w 0xbb422a831d1556 0x226c2d188d30ae6 0x60c0b480a8812b 0x1154002850905be)) (q (w 0x173c31a87af0dc2 0x12dc43d804516c6 0xc2c10e895f11f2 0x168c22a808f012a) (w 0x115c034889b03a2 0x1400e4069863a 0x1e8a034c0690236 0x3b408a4095843e))) (q (q (w 0x1352054ca4d1636 0x3d5c29c818f1302 0x11e412e825f0c16 0xdb40478033000a) (w 0x2c6c0768345006a 0xf6c25a8741150a 0x21a422a80211a72 0x226c52680b708ae)) (q (w 0xa9c42d40d180d2 0x6741328d970a7e 0x11d430085fd075e 0x1cd40688499093a) (w 0x34e41ed84b50e82 0xd405b8459000a 0x21a452680ed068a 0x115443c802108ae)))) (q (q (q (w 0x1a444d8b1b0612 0x1ae448d8336806b 0x184c0a587a30eaa 0x11d4300819d04ca) (w 0x21e444d8499093a 0x260404a861281a3 0x11e412f8f5701ea 0x107432285b901a2)) (q (w 0x1401a85730b2e 0x293404780ed05da 0x34d422a887908ae 0xd6034889b1636) (w 0x1bac02680b90969 0x21ec31687ad12d2 0xbb408e80350c76 0x226c5268b1b016e))) (q (q (w 0x8422b886900d2 0x115c054845510f2 0x1eb201ac0691136 0x34e415283db17d6) (w 0x1c445c887b17e6 0x293407680b7006a 0x115c434889b1636 0xd6002806908aa)) (q (w 0x18c470f81a91a29 0xa2c24981cd145e 0x1ff404482350656 0xdb4206863d10f6) (w 0x104469c895f0c42 0x11400288150616 0x40c23381d10096 0x31c00e404d806a)))))))) (q (q (q (q (q (q (w 0x234c45c8b1b0b46 0x23ca00ec005009a 0x216c63b847f1596 0x1ebc370873510e2) (w 0x205405f862d0246 0x300a026cb6310f6 0x18f446980050ad6 0x22e407783d880d3)) (q (w 0x1a603481a511a6 0x20543f1851103f9 0x146c3d6862c80e3 0x136297887b009a) (w 0x2d8c31e8aab0c75 0x22601a810309d2 0x18f431182ed00e1 0x11440a8235009a))) (q (q (w 0x1d7c2928daa809b 0x8ac7a183551122 0x1fdc4018f690faa 0x1440a852f009a) (w 0x40c034804b008a 0x1ff2026c089006a 0x95406140718096 0xdac3298699007a)) (q (w 0x12c42578041020a 0x1eb40a086d50dd6 0x16b44208a890f5e 0xf611a828b1386) (w 0x1440a82cf10f6 0x22401a810310d2 0x106026829100e2 0x2054167803d0ff9)))) (q (q (q (w 0x21ec0818869000a 0x10404081a50c7a 0x10604480350096 0x52c1ad85471bad) (w 0xa2c05f82c502d2 0x142416f8235153e 0x1b8436a832b0ffa 0x270c3da86630f5e)) (q (w 0x1f8a026c87b102a 0x13450e835b0456 0x270c43a87b50cc6 0xbb431e887b0656) (w 0x1042608629034a 0x40c00288150112 0x1a40258045006a 0x18ea00ec01d1146))) (q (q (w 0x212a020caab02be 0x7443c8051006a 0x5a44918508803b 0x1b8460982df0c4e) (w 0xcac31787af0eaa 0x205400e80450096 0x212c0288879000a 0x74567403590f6)) (q (w 0x12c43a8755006a 0x212c0288879008a 0x21ec195862f0f5e 0x23201ac005102a) (w 0x212c0288879003a 0x1ff42d5885a809b 0x204097862505da 0x18f404984e9009a))))) (q (q (q (q (w 0x21e402580350142 0x1440a884b00a2 0x13a431d8b62806b 0x1fc1478e63063a) (w 0x216c3e382350a26 0x1440a88730ffa 0xd422a8183003a 0xa92034c01d026e)) (q (w 0x21ec00e8137025a 0x1a4044c0050c7a 0x1a601a818308aa 0x369c046c2d310b5) (w 0x1e8c09187fd0dc2 0x205443c889716d6 0x120a047c01d000a 0x216c29f8391011a))) (q (q (w 0x1e8c39a80210a8e 0x225c5b5808f02d2 0x60c0348879003a 0x11540028815006a) (w 0x12441fe4069806a 0x151c0348d2f1612 0x29b442d4069806a 0x1ddc39a84550042)) (q (w 0x1f1c43a88151dca 0x21d43f1822b07c6 0x14034803510e6 0x12c2d7801d10f2) (w 0x15dc1958b4c811b 0xcec43988750fc6 0x7440a808d10f6 0x12c43c800500d2)))) (q (q (q (w 0x2340348236811b 0x6aa049c01d011f 0x5540028815046a 0x2343fe80690fc6) (w 0x256049804510f2 0x261c43d832b03d5 0x5541468095093a 0x20543fe87e3046a)) (q (w 0x2340348035000a 0x24c02288790a82 0x21e4022808e806b 0xd600e8035112e) (w 0x2fa4028807110f1 0x7401a8af710f6 0x1f1a034c005102a 0x189417687fd08ca))) (q (q (w 0x2054034863d18d6 0xd400e8af7000a 0x14443c80810096 0x1e2038c4551096) (w 0x1c401a801d000a 0x1e4021887880f3 0x3b3a021c01d00e2 0x14239887b00e2)) (q (w 0x11443c8051006a 0x212021c4550086 0xf4260862905da 0x18ac5b182cf1952) (w 0x1eb43d786e110ea 0x11431787b50cc6 0xd400288150656 0x7409b88690086)))))) (w 0x7402288b10ae6 0x3d8096 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,258938084672289295428763177134649706772803397490016277),(2,16711639223),(3,981886984288174235),(4,981891931754954907),(6,13020446875),(7,2089179),(9,59157298673058875914757690298940456978),(10,136904634491092),(11,6789226060328819548254),(14,16712032443),(16,136903559979103),(17,14094924830806597451855),(18,224855228514332),(23,75264487748615771623170200),(24,222656339492894),(26,16711999675),(29,11437260579666835709971),(30,76473745411416959279226967),(31,7261716713797512311146832412336169),(32,1153061708111732923),(33,16711868603),(34,16980582641),(35,64079857656638373778096279),(36,5111781310923889784482182573522986),(37,139104932552885),(38,136903426269352),(39,13020446871),(40,16711131221),(42,3357699267021869670425),(48,56494644202893744638279983109465374738),(49,5679758057313661730065217503830024),(50,139103053717685),(51,32342123319908009335046172),(52,139654688366677),(53,846777347407585433),(57,1121499673590669460),(58,8486488679886760657016),(61,10330428913095131996180),(62,927844889882189994),(64,1121517817478733993),(65,9372008968161745920170),(67,1612417324895879368),(68,77682819084255189018247320),(75,349852647448874169926461204897830551273640),(76,140203236450487),(79,8671010149524055711907),(81,9372081033454043078840),(82,441400596936146966),(83,118209782292633),(85,500955129596013799241455037890353917493285),(87,631424684191179097351509966984),(88,75263491484806059574755481),(90,1121513417351569544),(94,8043636202882110611607),(95,2832533601332347761247504295061487496815108146),(98,9335174015815238623358),(100,8855491124149441855596),(102,25692477869176789232009237),(105,544982288719847449),(106,1044962121841442985),(107,71032214168626262086713493),(110,76775976996923905248026677),(111,12080619581),(112,1441185969377509405),(113,6491123774565774360724352868352029),(114,1878069770197835800),(120,9187446923244703260808),(121,9372081028507381202968),(123,3800470683630535516198),(125,11437819095289929547798),(126,227057674707031),(127,13909115278344661123103),(128,1441184869865881631),(129,136903896236219),(132,188022327336991),(133,1080992564704550952),(135,1416251144686045689676485320926912689272594457),(136,196819494035503),(137,1121523315238174889),(143,75263528355776758612803736),(144,68623971410890367263769360730253762585),(146,68727060471849),(151,1153058409308037273),(152,64685353597632862594818200),(158,492783703919638395138725235423900560850983),(164,9372004438723528147107),(166,881445952768691939758376714258),(173,17114685598),(181,15237474529527617601591),(182,77077913385041060605419703),(183,12544920997089587986505),(185,3800470664387001507881),(186,1035923583082487973),(187,1157565308880224463),(188,7971873446908996493931682478792738),(189,30830043577578349324943378),(190,1121528812661973145),(193,1121523315103834265),(197,1032566818339861018691726958620),(200,1121523864993964185),(202,33618529976616566007642183624421449312265788776466),(204,38388007003780588252258407),(207,70428046532839212619825289),(211,76775976992453846698991769),(214,164382223220766),(215,3813849393540614601613152230429060357838585884),(216,9335133493865227919517),(217,8560118007651766681736),(219,8670811988390464225443),(222,264945465421637342525537853463),(226,66527030599733),(228,9408979017502830321823),(229,52174369245524134358627785199549923346),(230,5050891984594594748645059640877106),(233,1387225245946380440),(235,66526158290973),(236,38084041293694983679098910),(237,1342104578082299938),(238,1053937981793280162),(239,4685981960860928368719),(241,41376562260077937493347080601215369367),(242,11216124833512066236456),(247,1724930340437008413),(248,1148554809680781481),(249,167680623869980),(250,8560329686730864517271),(252,1121523315238051993),(255,7858997589068780863543),(256,8117526769666905809044),(257,6491123774564556857594492190171161),(258,32342123319915156093501458),(260,954852741670437013),(263,131954214576300),(264,12080046131),(266,103366643802266),(268,8486331036854419472534),(272,1153060608600088757),(273,21104030033893782720988294599976140828),(280,113945723119710774787432504),(283,131957100282024),(291,1878102211830980715),(293,1693419983901974565),(295,563016481055899684),(296,6715078764175135678523),(297,572007186294161470),(300,93090424367598141247356948),(309,2988723862498156331038),(310,124834799207891880714362903),(311,107605835413450544845873187),(312,8043636202882311872663),(314,8458710699116307488826641302667292),(317,16913350765),(322,36573806514022313638690871),(332,65894058083342404176658583),(333,959367338091905177),(334,819747501359702073),(339,103371643980144692064665687),(340,36574175498446683272290329),(356,74961259975859206752632996),(364,22971509232241996432949276),(368,626461739957447017302272155812),(369,8053077356890256857830023623884820),(379,229256563482677),(380,1148518522038804630),(381,13135468951292596363309),(382,1387175209240772653),(386,208915598319661),(387,1711436583582212125),(392,210571913511112),(393,9408807862024956977305),(394,196819494297667),(395,107598862499167331550666803),(396,1531340434960982036),(399,77380587570806937269780660),(401,1032549597935337832948313718824),(403,8671010164367529828535),(404,9408893442512773202079),(408,119857237680279),(409,563012083009413161),(410,12544168813477774123045),(411,732933047292525086691809869860),(412,210015244181551),(413,1121528813870030973),(414,9371905357332434174073),(418,981874339568910491),(420,572007186294095894),(421,631424683563845672661119426712),(422,1148557009375445175),(424,131957302050973),(425,981888633555632283),(427,77078356174458872433131726),(431,77682819030223540106731684),(440,13578415989046484197455),(442,1787965339506991138),(445,25300885554),(447,959370086871015577),(450,252565158334463871949644275778),(453,130305551278274),(454,1032566828707278010918005022779),(455,945901042652929911204654710828),(457,1540278906216013846),(458,945901042652929923299752394796),(459,77077064627628293817278617),(460,16711843965),(464,856753038034392526920413143106),(466,544989986441961492),(469,13134590733973237112873),(470,127008022913191),(472,1040435979809530006),(476,76472085190970317695426713),(478,8458019849992731988934586936868894),(479,7896035226495579611288),(480,569516497928940579173858214038),(481,1053958874459897906),(482,1044962121505898662),(483,1053959972763926587),(491,209463878107174),(505,8633932013241286017178),(509,2576101250941131395784070798860322),(513,1720563082667417631),(517,124528546714099962027540578),(532,1044962121438789815),(533,98963630678057),(535,16107839691),(536,1053911040402096184),(541,1153061707843297470),(542,210015244476447),(551,8855491066420986871864),(552,940945655644488539371551129641),(553,563016479579480093),(561,75264524646608067016065083),(571,959370087005331609),(578,4685981951513737166896),(579,4685981960859854495785),(581,13825990807),(582,14966522007),(594,74961518342876125981769876),(604,32342565983224481504968745),(606,111233572125529553647534152),(616,3431499767861028945948),(618,196828018163912),(623,572023679237087288),(625,1148554810351853737),(636,3505286745255513014302),(638,1153061707239088311),(639,968378385771700377),(640,1116976278525124663),(647,15385413319317581897796),(654,1878197864107655203),(669,1752110270291599406),(673,911226631778157721958199050268),(681,72542928694254735662211110),(686,69822882502625414641688712),(689,855784546662342809),(691,1603340848153141321),(700,202317723689005),(701,1121528813870055605),(704,1747465382212231196),(705,14020660539472852377660),(716,12618144953603627343897),(720,1540340482491244631),(721,1058449279075770522),(728,50779053874411676168019993),(729,69824827088921),(739,195720250826797),(740,1603407919570575428),(742,1121523864859762841),(751,12544632748019657965653),(752,1139543211641577660),(753,75264155630660150466117684),(755,1153058409308135593),(757,1148544910854889641),(779,108210667235641126965149743),(783,27985199154),(787,136902687924377),(795,9482774959763290800278),(805,213859441066002),(806,470966083786417821640232645689725715390482),(809,218257487577106),(811,220457182003228),(812,140203907604695),(816,3514709),(817,3547457),(818,12175328522440708546626),(819,9408681751889541669027),(820,1914091971288031279),(822,213310356422684),(823,216059135492124),(824,217708402933788),(825,220457316237342),(826,1080930438203605048),(827,27716444195),(828,213860246470686),(829,2878034374362090684444),(830,217708537167902),(831,129660762420795607546544150),(832,28454961202),(833,508965585724809257),(834,28253634610),(835,14314907603774008893458),(836,3252501),(839,1396218151281295447),(840,69825900961833),(841,77076917053675704140742808),(842,3514649),(843,544997684567212080),(847,3514711),(851,3252517),(852,161082882932754),(854,1121513418694000809),(855,4612231004014105788445),(860,3449129),(861,3481897),(862,108202661276631902542086162),(863,3186987),(871,3416379),(873,3416373),(874,3449141),(875,9187437925391297478809),(877,117110136447129),(880,3449143),(884,196828018049111),(885,3416411),(886,186925366026317),(887,3219787),(888,76473745605119028430807193),(893,486442641530626068),(896,7220805239338911248834310493773852),(897,3252549),(898,338959457099096598894094861594618643013781),(899,89469366124565920641122312),(900,3252551),(903,3481929),(904,3187019),(905,3318097),(907,188022327468054),(912,4169428064409286533161),(913,77380587588830132275151036),(915,66526628192329),(916,3449173),(918,77380440014875341226311833),(919,77380440014865995377582248),(922,3449175),(923,1080963974248136761),(924,11806425146921314607145),(926,169328750534697),(927,93700938534612649689661527),(930,4575211414528438140956),(933,1121523315104096440),(935,828761848514101396),(937,544994935116857380),(938,3449189),(944,1396242340805787816),(945,66527366152230),(948,3383659),(949,3416427),(951,3481963),(953,27984830499),(956,3481969),(960,4612194957624632320041),(963,65289853509026811628535944),(964,1486237360290619461),(967,207266331328604),(973,1711499815500619836),(976,195720318378052),(1027,9298240005715124355196),(1099,15704498285),(1101,1745058),(1102,100066833408057),(1105,1761442),(1106,66527030607922),(1107,68726389317673),(1109,215509513912350),(1110,2877989338365145890834),(1111,1396148323836420134),(1112,1080992565509857332),(1115,210015244214327),(1116,139104127639708),(1118,8560329699376321839267),(1119,16108044397),(1121,195724143591522),(1122,3383607),(1124,3136257270044453732370),(1129,1139541013624758459),(1133,26297272802366881110859801),(1135,14228717637),(1139,59380205125682),(1140,186926976696405),(1141,3481959),(1144,98966247743509),(1147,572013783632502857),(1150,15385048474968186494996),(1151,70124486763725866201800840),(1154,206720401080441),(1157,1157565308880224487),(1158,103366240927781),(1160,199019188805674),(1162,1121523314298626201),(1165,195720318345252),(1167,3383655),(1169,1121523315238314150),(1170,1121496924677259414),(1171,1540287703517159503),(1172,1040449724912951465),(1175,1612345298024849487),(1180,116558635663509),(1181,3383679),(1182,69827109306424),(1184,69827109044280),(1187,3416405),(1188,486445390779555913),(1189,13208985778141923311654),(1193,1040432131384615062),(1195,1053944575775555645),(1196,544986138151518264),(1197,1153058408100339881),(1198,463924643527991346),(1203,1121523864994226360),(1204,3416445),(1206,563016480049299512),(1211,544992186337779753),(1213,1139515171880214682),(1217,68727597834293),(1218,3449209),(1222,139104396091548),(1223,3416421),(1224,18740564065546316900859940),(1227,3137657),(1228,8523817022),(1229,1148521271623344282),(1230,24025817126),(1231,196819494158374),(1232,24025817158),(1236,14967029918),(1237,855786745685713044),(1240,136904701305001),(1241,210015244394575),(1242,208915598811195),(1247,3383639),(1253,9371900821843076685915),(1254,77380440014875341092094105),(1255,1153058408301502617),(1257,66526628192324),(1260,3121273),(1262,1153058408100077721),(1263,66527702040612),(1265,27716763698),(1266,25569280050),(1271,1396233544712765592),(1278,572011035054530615),(1285,1540287703718486089),(1287,486442641530585108),(1288,1603340847549161545),(1291,1153058409308160169),(1292,1531270607113986073),(1297,4612231013362035236920),(1299,693268487515769358554996326420),(1300,195720653922372),(1301,28186763326),(1304,571987942693027878),(1310,195720251088973),(1314,1603350193397932105),(1315,1121499673590669476),(1316,1121500773102297254),(1317,855785096552456355),(1318,1058450378587398298),(1321,25233924121),(1322,1148557009375559900),(1323,1148557009375559868),(1329,62129588174889),(1330,140754467790941),(1333,202317723697193),(1335,544986138151419924),(1336,12483739711),(1337,10920981429183024775176),(1343,196819494035491),(1344,544986138151395353),(1346,3449191),(1350,463924641380319273),(1354,8523817054),(1356,1153061708111732919),(1360,196819762864198),(1362,130303403532450),(1363,563016481123303480),(1371,563016481458847800),(1375,4464494909192990515237),(1378,1053912138705846327),(1381,69825901289551),(1383,1603410122285318257),(1384,196819494297673),(1385,25636626491),(1387,842274297670394025),(1388,572013783833690174),(1391,202318529044560),(1392,8523817015),(1394,15238762559019636187170),(1396,1657386792527724585),(1397,1603343596327903268),(1398,12214247475),(1403,15705358435),(1406,16107151469),(1408,27717001271),(1412,1121513418693976233),(1416,1040435979809480854),(1417,1040435979876753577),(1418,107606351922296704683540516),(1419,1080980467190964308),(1421,1058450378654703779),(1423,4686036004055584063548),(1425,1761493),(1427,855787295844130979),(1430,486447589332951090),(1431,1053958868621434964),(1433,3121495),(1437,1139539911093215405),(1440,563016481123041336),(1442,127558852329543),(1444,207273646833789),(1448,13135225823437870047300),(1449,11806997163447685677088),(1451,210015244501051),(1452,196819762864166),(1455,1144030867007455301),(1457,139652608213087),(1459,126458199302230),(1461,208919289897068),(1462,126458065084500),(1464,56628808687657),(1466,213312839983132),(1472,66527366176821),(1473,1153058407294886041),(1477,27505866598602031528951835),(1478,1153058408234410137),(1479,1153058408100192409),(1480,1148554810352263352),(1481,70125556787483129102762137),(1483,11806488226453155913769),(1484,21542985787),(1486,32039412254177979615510556),(1487,202317723467817),(1491,11806461204855593074729),(1494,1711554783766814749),(1495,34154442070625181694836777),(1496,186923084324941),(1499,1630361895557505066),(1503,128657222557782),(1504,139654890127590),(1505,136355146301539),(1508,139650057699387),(1513,210015244443727),(1515,58830784872498),(1517,1540282755445858323),(1520,1769983380348567580),(1521,28253265955),(1522,1603350193733214249),(1527,963872587053727838),(1528,15772475550),(1529,17047396447),(1531,24026341479),(1532,7969822189045649948808),(1535,881511234947454604767563980841),(1536,196819493920803),(1538,1657386790648651824),(1541,7017946483097062294205434597572642),(1542,226511610380409),(1543,2988723862498156314652),(1544,229255355883570),(1545,1603413424444440776),(1550,1896072074280755273),(1552,11806425148020893351983),(1554,1135009372893061174),(1555,210015244476495),(1560,1148521271623344298),(1561,8855491114253702987860),(1565,66527702081604),(1568,8744810636617775857818),(1569,1342104577746755623),(1570,544997684567212088),(1575,139101912670389),(1576,31133049908326391303356434),(1580,14966595740),(1581,3136257265096450080786),(1587,186931205439580),(1589,1153058408234295449),(1590,26106159122),(1592,544994935116832809),(1594,1878069770264944690),(1597,68727597793340),(1599,202317723697199),(1600,11476992165),(1601,186922681638989),(1603,8120975410),(1605,68727597662268),(1610,104579020214661951943041087),(1611,856739739850376759401481732117),(1612,229256563843149),(1614,9335043405377388781716),(1620,1396163716932083743),(1629,1531292598890307604),(1631,1711436583985127484),(1632,1139513522209980564),(1633,186922681573396),(1635,229254751510547),(1642,210015244001311),(1644,1720444882751512638),(1648,1148536114761744543),(1649,1540281106178498585),(1651,1387139475112828948),(1653,25502392365),(1654,968378385838825631),(1657,2804202359321729925138),(1658,103373488145576027773673492),(1659,1612345298024521769),(1662,210015244443679),(1668,1603343596663513133),(1669,8121049138),(1670,210015244476503),(1671,4169315483214023999516),(1672,1531274456545533981),(1674,1121514518205628585),(1681,1153060608600146101),(1685,1794210),(1688,210015244132399),(1689,1067465274222354596),(1690,112162871140533),(1692,1062978718233223331),(1693,954870333856481429),(1694,1950092727538876464),(1695,199019188805706),(1696,1139515171880214698),(1700,23576045938032805247467550),(1704,29621892593281207156228121),(1706,1711436585126027341),(1707,14646948997100780822546),(1708,195721459228708),(1710,66527030706212),(1712,210023767326779),(1714,66528037658660),(1717,1657386792527847503),(1718,25636626479),(1719,227057674674255),(1720,1657386792527568941),(1721,1711570176929833005),(1724,563016481458552877),(1729,1697925783156621341),(1730,208915598581789),(1736,139650191917159),(1738,25233924137),(1739,94569275646117),(1740,101167216959525),(1741,14021128878653820608619),(1743,9187564043225441697945),(1745,1720571878760570927),(1748,7822248249101296885912),(1749,229254349103172),(1750,959370086870974617),(1751,103912238424172),(1752,1139540462862295221),(1753,195719647174733),(1754,1396185707164639270),(1757,11806479219253901189161),(1759,968374537346662553),(1760,1148520721666203814),(1773,195720318345284),(1781,837768495126945895),(1788,10404224894390134603803),(1793,911158025053292038076533817372),(1794,229256563925051),(1795,66527634612279),(1798,12483723315),(1799,963877533245440151),(1800,9445872505651323117724),(1801,1630362445917511722),(1802,1630362445917511754),(1805,1135028614817333413),(1807,126456052383783),(1815,128655343722617),(1816,16175161502),(1817,1153058407294886057),(1819,68726657876010),(1820,1744982),(1821,1148557009375371451),(1826,139101912670395),(1827,959370086870974621),(1829,846777347407683748),(1830,1139510223138218132),(1834,1153060609002799285),(1836,1053959968133062742),(1838,1153060608667197621),(1839,1148554810352115913),(1842,100065759666233),(1844,1121513418693992617),(1848,1040432681274646678),(1854,25637109887),(1856,1040435979809628329),(1857,1040449724174753942),(1859,16175128734),(1867,196270409736233),(1869,1148557009375371445),(1872,1153060609002479789),(1874,102815747006615),(1878,1139540462862434491),(1880,572019282264178729),(1883,74962256307203669542961260),(1885,7600900822769125843102),(1887,208922913775708),(1889,106663500767381),(1891,233661656743974),(1893,1053968770869780564),(1899,12483289151),(1903,202317723689001),(1908,138554573144173),(1910,1139539913106489500),(1926,918837140468826260),(1932,139650460450984),(1933,824258248618221716),(1934,74962256064002689709572203),(1935,824258248953856148),(1936,121508182917277),(1947,66527702081572),(1951,12483289209),(1955,92369178271801),(1959,91817341935672),(1961,1022568093936507034699261296668),(1963,1058448727910678691),(1967,27717001275)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2441063 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x322038c03510e1 0x1e601a801d000a 0x22c411a8a8d0215 0x205403c8ee90096) (w 0x1c401a8af7000a 0x18f44ad4079803a 0x257401e883f10f6 0x2bdc021857510be)) (q (w 0x8d403c8071006a 0x12c4588005102a 0xf643a801d1dd2 0x29fc042c1ad0381) (w 0xe7c70985791952 0x1ddc36f875f0cd2 0x187c3408bd70eda 0x21cc3fe82350d0a))) (q (q (w 0x1440a82cf0096 0x21d401e803515ee 0x2aa046c01d00e2 0x246c6ed823506e2) (w 0x2a1460e86850ef2 0x2dac3d187a50eaa 0x26fc36d82a6811f 0x840478b090816)) (q (w 0x10c40a808d10f2 0xf401a8af7000a 0x1c400e807910ea 0x364201ec04310b6) (w 0x53203cc071000a 0x1f8c12083790996 0x30442e48a451d7e 0x225c57b898f12d2)))) (q (q (q (w 0x1d7c70f899e811b 0x3c4348873011a 0x1440a839b00f2 0x21e400e8071006a) (w 0x20ea03cc03d008a 0x1403c8d911cbe 0x37a03cc03d00e2 0xcac41d8b1f1612)) (q (w 0x7444b8005102a 0x10c02288790042 0x2ccc153408d807a 0x21ec72f84e316d6) (w 0x225c01a8005011a 0x11443c8021003a 0xf403c817d0086 0x2dac0b5879c811b))) (q (q (w 0x21e4002881509c6 0x2b1443d408f808a 0x1e4046839b011e 0xd457b8005102a) (w 0x11443c889700e2 0x10c42d801d007a 0x212a026c04d007b 0x1c4c2234079807a)) (q (w 0x15e45ac8c430d8e 0x1ddc3af89110baa 0x2cb4342861f0eda 0x1c8c72283f70422) (w 0x1a41ab863d0846 0x2bdc0028815059e 0x21d40258043006a 0x21e4022803d0206))))) (q (q (q (q (w 0x1a600e807900a2 0x1a6034801d10e5 0x8d431e80bf0111 0x1a42b988b10c42) (w 0x114025808100e2 0x13403c805110f2 0x7440a803d0206 0x1601a80050086)) (q (w 0x1b7a00ec14503b9 0x1d8401ac7fd05ee 0x21cc53884b8807b 0x1154425404384d2) (w 0x13643c804b80a2 0x1418f4069808a 0x1f8c5b887fc80e3 0x1e6002882910e2))) (q (q (w 0x21e428889e51369 0x2060028e0d1052 0x18f4022852f0e59 0x23639e87fc8113) (w 0x1441487e3139a 0x23e31e80450a5e 0x237c6ed8a6508d9 0x23c4ee86271096)) (q (w 0x18f44c789470da6 0x24e31384d4811f 0x1d7c04980890ec1 0x14bc002808f0dbe) (w 0x273c01e40898f8e 0x12740028829171e 0x21d201ec0511096 0x7c2a5808f936a)))) (q (q (q (w 0x1ff416180b50c16 0x14414896905ee 0x1f1c028884b093a 0x1cc70d819e8127) (w 0x2d4036829b003e 0x2562e6849d000a 0x374320808110e9 0x2543fe84550042)) (q (w 0xf404986df0ec2 0x127429780051052 0x1f1c43c80511096 0x21c40028dea807b) (w 0x1b6c028884b0306 0x144425817d10ea 0x2c2040c7c710f2 0x118a04ac915012a))) (q (q (w 0x20a46dd88750a82 0x144425849d000a 0x1e0443a40a18fc6 0x28440a82bd1b3e) (w 0x21c404a87fd053e 0x1f8c049803d0dee 0x21e4028884b0102 0xf63e380051052)) (q (w 0x20a45c7863d1791 0x38345d74081800a 0xa7c002882905de 0xf402288750ffa) (w 0x204049ca710fc6 0x20600287c7007a 0x1bc204acb99172d 0x1f1c04086d7122a)))))) (q (q (q (q (q (w 0x49c33f4081807a 0x2e2c6058c51173a 0x914202858900ee 0x5c18a8c01125e) (w 0x1bac242848715b2 0x216c5b18a850d0a 0x69c3d787ad0f66 0xc945698eb10d22)) (q (w 0x18f4288887b1b22 0x1f1c161822b139a 0x11443a87e310e2 0x21a40028829007a) (w 0x5e040884b002a 0x6ec0df84c71ea5 0x157c2b0846d07c2 0x313c3b4866107ee))) (q (q (w 0x1d443ac85750a26 0x304c43988df0e46 0x3c434863d0b72 0x212c43a80051052) (w 0x1f1c00b89150102 0x355a050c03d008a 0x2ec4238867117b6 0x1d5439487350756)) (q (w 0x336427687af03de 0x1d142228c048153 0x1ec43aa87790756 0x11c40738ad30f5e) (w 0x2ae115860f08da 0x2a40558f5f0e49 0xc94124884b11be 0x1f8c43a885b1076)))) (q (q (q (w 0x1f1c00b89150102 0x28443d803d008a 0x123a054c0051052 0x2cc5fc81170a6e) (w 0x28ac37080fb00ee 0x64440a823d0526 0xc94054849701e2 0x245400f80a110f6)) (q (w 0x1441482c3002e 0x3c6200bc7e30f8e 0xf0a00fc017000a 0x2e0c04488710b72) (w 0x1470687c7171a 0x18f400780710ae6 0x5c040803d003e 0x5e00280170126))) (q (q (w 0x8f470681a71029 0x144456987af0d0a 0x31ac438863d10f6 0x1f1c002882903f2) (w 0x18ba00fc017007a 0x22443d83250622 0x189c002882910e2 0x7c01e87c7002e)) (q (w 0x36d4636868680e3 0x14fc40a816913fa 0x2f6c1c880771ce2 0x21a45b182530692) (w 0x1441483250a8e 0x11c407380d510f6 0x1ca4370873508da 0x18f44258547058a))))) (q (q (q (q (w 0x237c00f885b025e 0x5c31380710306 0x21a2040c03d0f8e 0x2043d78cd901aa) (w 0x4bc31e887b064a 0x7c42d80710a8e 0x1f1c01e80170c4e 0x2b4a00bc0051052)) (q (w 0x26c434786e10f5e 0x1441480170136 0x2fba00fc85b10f6 0x5c04d800503e2) (w 0xf643c8021003e 0x30441d83930395 0xb5416b895b037e 0x13ac367869f1096))) (q (q (w 0x1b94177805511b6 0x1ff45f7807f0dbe 0x2054538868f1c1a 0xf431e81f10bce) (w 0x3c43485b910e6 0x26c0028829003e 0x354200fc85b002e 0x29c4438885b0a22)) (q (w 0x5c40a8295047a 0x7c01ec0051052 0x1dc5fb892480ab 0x20ec73481d30692) (w 0x216c00b809b11ee 0x2a1436a805510e2 0x21ec192862f0f5e 0x1c600f80051052)))) (q (q (q (w 0x21a403a8e6909a9 0x2a1402a85f100e2 0x21ec192862f0f5e 0x1c600f80051052) (w 0x20ec5058e050e65 0x144010884b1cd2 0x1d642d80051052 0x385424083e10379)) (q (w 0x1d943b5869f1222 0x21c2b984230ebe 0x88472e887306ae 0x21a4002882910ea) (w 0x20ec1cd863d001e 0x2572040c85b10e2 0x128428880811c1a 0x18f471986091076))) (q (q (w 0xaec038807510f2 0x26c002887500aa 0x216c00f8871002e 0x2d5c60e87ae80ab) (w 0x1ab4320883b10f6 0x216c00f88710c0e 0x8400288290a9a 0x11443c80511096)) (q (w 0xd439f407180aa 0x1441482bb0582 0x11443c801f10b6 0x12c00fc07100aa) (w 0x2054580887a806b 0x11540e986d10576 0x26c1608005003e 0x31418c404b802e))))))) (q (q (q (q (q (q (w 0x1b64330804b0c56 0x115442581d311e2 0x14160803510f2 0xd600f80170136) (w 0x21cc2608a9904a1 0x20a42b985750c42 0x11443a863d000a 0x31441d84551096)) (q (w 0x81470a404b8c56 0x348c3b488730ac2 0x15c02d84c10ea2 0x1bec4a48ddb11e2) (w 0x237c43885110096 0x3144258a171076 0x18ac04d84550c7a 0x14414800f10d2))) (q (q (w 0x12c026801e8097 0x12e01a801f002e 0x319c4ce82450329 0x2a1434287790cc6) (w 0x1ec43da87550e52 0x14444348ad30f5e 0x144148871002a 0x14443c804510ea)) (q (w 0x115468a81131096 0x64c025887b006a 0x49443c4015803e 0xd60878868803f) (w 0x14414833310e5 0xd2c0f1404b90ea 0xbb469e404d924a 0x304c391831d0eb6)))) (q (q (q (w 0x11400785b90876 0x21e431e86090926 0x124c2ab884b00a2 0x182430380170556) (w 0x11443a822b0c7a 0x1f8c425805110f2 0x4c40234055802a 0xf45b887fd0782)) (q (w 0x154250854510e2 0x21e431e86070c12 0x5c04d884b00a2 0x1441480150fc6) (w 0x18f4397803c808f 0x86202ac015008a 0x20ea038c74f0e0a 0x12a03ac49901ee))) (q (q (w 0x1d43048641012e 0x1340b48071030e 0x21e40108173102a 0x14445b887fd00aa) (w 0x543f182ab0136 0x11c0028829002e 0x2052025c85b10e2 0x8dc2ba804d0b62)) (q (w 0x21cc04d80051052 0x5400b885b0b72 0x1360258b9110ea 0x14414873d0bc5) (w 0x1b4c462868f0fc6 0x5a453986b70d6a 0x21d441d8011009a 0x216c0258b910e96))))) (q (q (q (q (w 0x1f8c155809b000a 0x11540238017002a 0x122c4924011808e 0x228c6d485bb1492) (w 0x115446f8a6310e6 0x26c01780150fc6 0x11e2bd8875002e 0x212c46f845d0069)) (q (w 0x20a4192883b0a5e 0x115401ac7e3000a 0xbc43a8047102a 0x5400b809b0af6) (w 0xe62017c01110f6 0x1142a0887912ce 0x5544c8822b10ea 0xbc70687fd05de))) (q (q (w 0x5c00a87e30556 0x20a4008887b064a 0x4a433c402f800a 0xd840708b75084a) (w 0x198c4d08a6b0bb6 0x1ec43da8a850ef2 0x21d41158ad30f5e 0xbc438869100d2)) (q (w 0x5c00a87e30556 0x20a4008887b064a 0xefc761402f800a 0x66c0b48925023e) (w 0xbb40398a470296 0x1cf4347835b0ffa 0x1ae436a86e10cc6 0xaac04d87af0f6a)))) (q (q (q (w 0xbc42d8325002e 0x20a4008887b0456 0x2b4c00a87e3000a 0x4443d80051052) (w 0x1ebc60e883a808f 0x212c4388b570146 0x2f2402880210676 0x11c43a804510f2)) (q (w 0x4443d802f10b6 0x4600a80051052 0x1b8434782b70119 0x543f1809b0daa) (w 0x144148011002e 0x3584414402f90b6 0x16bc03c4047800a 0xbc3d78047002a))) (q (q (w 0xbe02288790042 0x8401782b717dd 0x4400b809b000a 0x212c22a804510f2) (w 0x86022887900a2 0x154a017ce1f1461 0xbc538809b039a 0x20540028829047a)) (q (w 0x5c3f182ab0042 0x248c01a4045802a 0xbc22a804502d2 0x8443a80170556) (w 0x205411e80150fc6 0x144148011056e 0x21cc74b8c12805f 0x8443a87e30b72)))))) (q (q (q (q (q (w 0x21ec00882b7015e 0x26c00a801b005e 0x11ba01ac455002e 0x884312884b0982) (w 0x1c1c1b0863d013a 0x251c35d86f910f2 0x1b8c37082ed05ea 0x1d8402187210dbe)) (q (w 0xbc43d803510e2 0x21d411580170556 0x29c400a87e30042 0x4415b8815047a) (w 0x8da017c0051052 0x25443d863d1532 0x1f8c00288290ffa 0xbc163802110ea))) (q (q (w 0x4400a80170136 0x1f8c0108875003e 0x7e01787fd002a 0x21cc2dc8b7110e1) (w 0x1441487fd0d06 0x5401088750fc6 0x5400288291792 0x1ebc45b887a802b)) (q (w 0x7c42d868f0dc2 0x1441480170136 0x4400a82b7102a 0xf42dc83c68043) (w 0x1441480170136 0x4400a82b7003e 0x18dc0ad40058042 0x5600788688023)))) (q (q (q (w 0x316a00bc00510ed 0x7e236846f00b6 0xa0414382891e9d 0x1af2010c005112a) (w 0xd4c175402f8222 0xcc201acea505ca 0xf61f981d5004e 0x288c0028f1d1111)) (q (w 0x34ec4d540439866 0x201a013c027056a 0x16bc0138ee90086 0xa04144800f10d2) (w 0x242c27e40278686 0xb9407680090652 0x226c006802703aa 0xd0c0078b1107e6))) (q (q (w 0x3b1c3c94027800a 0x160a021caf70bea 0x10c444888107ae 0x63457b8b2705da) (w 0xa241438169004e 0x9e00283430502 0x5a010c0211105 0x1e8c4c280438bea)) (q (w 0xa24010889716d6 0xa041598287030a 0x9c2010c0270686 0x3aea013c3f3007a) (w 0xd40a2811902ee 0x123427e800f017a 0x141a18a4b0572 0x225471b8888807b))))) (q (q (q (q (w 0x10c443c4045800a 0x6e41768045008f 0x292c144800f006a 0xf44cd404b8686) (w 0x31c4400403d8096 0x1e343b585610fce 0x2252025caf70bea 0x16d4774804b0092)) (q (w 0x3ac2e18f0d000a 0x4641988ebb0052 0xd401e81b9028a 0x9c05e8dc10512) (w 0xf600783430042 0xb9c1768289008d 0x9c05e8dc1007a 0x11400783430042))) (q (q (w 0x3c01380350372 0xf417382ed0042 0x85c14c40218686 0x8400780370686) (w 0x340768008804f 0xbe410982e505d6 0x840198027050e 0x1922004c343001e)) (q (w 0x225c5b5400d800a 0x3994280881c8043 0xe6c1424027800a 0x145428b81ae8067) (w 0x12cc0838df8806b 0x155201bc3e5095e 0x142ac403d800a 0x11e0028880808b)))) (q (q (q (w 0x2012024c0050f9d 0x14429404b800a 0x1460028862809b 0x207202ac005111d) (w 0x144444069800a 0x1ce002864680e3 0xb3203ac0050fd5 0x141654079800a)) (q (w 0x21e00282c88103 0x252a044c0051d6d 0x145e1408d800a 0x25600284a48127) (w 0x2c4a002c005007d 0x6142ae81b3041e 0x25e15187fc807f 0xfa04ec4bf10d1))) (q (q (w 0x15201fc0190a92 0xacc47f40a18e6e 0x2a615a83b88147 0x1ea055c3670709) (w 0x3c1cb407b852a 0x2be15182fa801f 0x9b2058c4a702dd 0x131400040b3923e)) (q (w 0x4e20380128003 0x21a201ac5ed0069 0x117443440b588ae 0x2e66958868816f) (w 0x21a205ec3ed10d1 0x33c43440bf89ae 0x31606588688187 0xfc2063c4d910d1)))))))) (q (q (q (q (q (q (q (w 0x129c1a240c9894e 0x1e25380068197 0x662067c4a709c1 0x9e40fa40d18aee) (w 0xae0158c9c81ab 0x3762f984c50f1d 0x37e3c6818b0f15 0xd32070c5190c2d)) (q (w 0x13c14140eb8cb2 0x16bc45f404f877e 0x3ac43c40ed8b72 0x42078c5a9112e) (w 0x3240148133000e 0xb8400581470ae2 0xa041598175031a 0x18e467085630122))) (q (q (w 0x2a6400a85bf02b6 0x18742ef400788aa 0x1c45f40118982 0x3454c40298ae6) (w 0x3b43fe80291dd2 0x170445f402981e2 0x19a014c0f10052 0x29bc25780e100b6)) (q (w 0x212c27484c105da 0xd3452a8a570afe 0x21c443c88731d36 0x1bac00a857319c6) (w 0x26fc3c988eb0f1a 0x17cc3cb86630f16 0xabc3e340678f8e 0x19e44b80670193)))) (q (q (q (w 0xa0c05681a302e9 0x11fc02980771e36 0x1e2c4a389bf08de 0x2e2a056c2b50f1a) (w 0x1bac30f84b10486 0x16dc05685f281c3 0x3e462c84c109d2 0x15cc52a8a57069a)) (q (w 0x19c43c8e9b1096 0x12ba033c85b112e 0x2b637580e107c2 0x98c13382b31901) (w 0xc346a0897b1272 0xba410a801c81c3 0x3b605f802c803b 0xb92078c16d0699))) (q (q (w 0x3b207ac1b91c8a 0x3d45db40ed818e 0x81c04240f587ee 0x1e8c3d7838e810b) (w 0x34c40a783fa81ef 0x14a42e385611a7e 0x1dbc2eb862d116e 0x239c3ba87ad0ea2)) (q (w 0x8d430f89e30d02 0x145c0f382d881f3 0x15c207dc5270a5a 0x19d44394103817a) (w 0xfdc0958d0e820b 0xbb4722835b06ba 0x42e0c483be820f 0x2614342824b0a51))))) (q (q (q (q (w 0xa5c40a410f8eaa 0x26340394113802e 0x45e0bf83be822b 0x46e22a889b0db6) (w 0x80208ec0730c49 0xab43f1411f8712 0xa2408d80170247 0x45c44d41258226)) (q (w 0x45608a8624822f 0x99c131815d0101 0x2541b7838a824f 0x1e2e08006812b) (w 0x205208fc06d023d 0x21cc096c8291c0e 0x4c657b89de825f 0x52c0a18133917a))) (q (q (w 0x15cc00b889b1c8e 0x1894039898d0bd2 0x216a09bc4550c52 0x1fc513414199b2) (w 0x20543e3810503fe 0x17ec3ca86951076 0x1fe04a80531c72 0x21c455083b71889)) (q (w 0x516439883b10ea 0x1146cb814b0265 0x226c36d8e4d1b5a 0x5c092807f00da) (w 0x4dc31485731d36 0x4ce0a2810480ff 0x13a03fc45500fd 0x10a40c480450566)))) (q (q (q (w 0x15cc099889b0016 0x3a6c2fd879311d6 0x4ca0a2c017024a 0x1e4c47581450132) (w 0x15cc03f84770bf6 0x49409b8e9b0c52 0x1cc110407f802e 0x1ba204cc6290b26)) (q (w 0x1b6c0a18045078a 0x23ac44d8e3906be 0x49459185fb0f26 0x18a42c98221002e) (w 0x18a4037809500fe 0x1fe032807f1dda 0x25643d8ae11029 0x50208ac1151b61))) (q (q (w 0x13b464a41379dae 0x178408e41418282 0x516686885a823b 0x17dc3c588c513dd) (w 0x476032811c828f 0x2d120a6c1ff1029 0x152444d814d0302 0x1ec120802e82a3)) (q (w 0x216c3e388710c3e 0x17ec3c687950d2a 0x14c606891f15ee 0x5c40a812502a2) (w 0x10643c3402f80fe 0x11d40a685a50722 0x1fc092808703f6 0x6c00b811d1d36)))))) (q (q (q (q (q (w 0xacc08d401b805e 0x1f8c5358874805f 0x17ec3c9877900f7 0x5c08e8e9b024a) (w 0x18a400d802f0ae6 0x226a00dc06508aa 0x41208dc01b024e 0x1dc24087170156)) (q (w 0x26fc29786391622 0x38e409885fb0f16 0xac55285a507ee 0x49423486250c52) (w 0x22fc03f83b5002e 0x98c15982670296 0x47474d811b0036 0xac2d2401b80ca))) (q (q (w 0x194036811f0c52 0x1fc08e8e9b0036 0x21c2015c0990037 0x52c2dc807f9e6e) (w 0x15cc037802b04ce 0x6c00b86291dda 0x11540a3401b80ca 0x6c1868017024a)) (q (w 0x4ac5ba85d68057 0x21ea032c67906b2 0x17dc3c5893b026e 0xc3400b8125016a) (w 0x18bc43d40998036 0x21ea055c78b1276 0x115404c411b9dae 0x45e15981168133)))) (q (q (q (w 0x47643a8ba70fc5 0x23ac45f84290265 0x192093c5fb0f26 0x1f1c43a8b530c2e) (w 0x21c408489270a22 0x47409385b91c72 0x26fc3318117008a 0x1e2c3cb877911d6)) (q (w 0x5c09285fb0f26 0x26474d801505da 0x1f8a022c01b0056 0x1e5c3318ba7005e) (w 0x26474d802b10ea 0x19600b801b05da 0x19f432983e10ac9 0x4ec118824505a2))) (q (q (w 0x31fc2898d6513c6 0x20a4439885b19c6 0x1e343b587c710ea 0x1e2c4df87930ef2) (w 0x5418688bf0bf6 0x26474d85fb00ca 0x45e00b81250036 0x1bfc3368b7517fd)) (q (w 0x2d4c09586170cf2 0x14443e388750fc6 0xbc0848871124e 0x198c08b85b91c72) (w 0x1944c788eb137e 0x1e343c9878b0f2e 0x11a402283b50bf6 0xfdc1768017024a))))) (q (q (q (q (w 0x26474d8015189e 0xae22a801b0056 0x321c16b80bb0069 0x2054114823d01fe) (w 0x1e34367882910ea 0xd6c3c589bf118a 0xfdc2fd87970cc6 0x26474d830d002a)) (q (w 0x6c1768017189e 0x29c4591885b024a 0x1352022c01b061a 0x21d46b288730b72) (w 0x52c2fd879311d6 0x26474d80450536 0x136c015811f1646 0x49400b801b189e))) (q (q (w 0xae04289108037 0x38c201fc2b9007d 0x25c49e40458186 0x21ec5f9801b002e) (w 0x338c11d88ac80cb 0x342c1bc823118fe 0x21cc08288bf0f8e 0x1e2c4df87930ef2)) (q (w 0x20ec43a80150bea 0x38e444d81350ffa 0x6c04b80651c76 0x205415c86668133) (w 0x21cc5678d0b046a 0x26443a80bb8ffa 0x17d43c6898f1136 0x6c04b80651c76)))) (q (q (q (w 0x16e43744099802e 0x38e42fa879311d6 0x264032801b012e 0x41c3494099802e) (w 0x338c40a81d902fe 0x8c463f87c7046a 0x22fc56780bb1a16 0x54315887510e6)) (q (w 0x1e344c782cf0ffa 0x1e2c4df87930ef2 0x25c2fb87970cc6 0x38e40328e3b1136) (w 0x2ee00b84550036 0x32a428881110779 0x1e3409a881510e2 0x1e2c462879311d6))) (q (q (w 0x25c2dc87fd0bee 0x226c05d80651c72 0x144405940ff8036 0x3fc240881510e2) (w 0x17dc3c589bf0b72 0x2ec71c801b012e 0xf45c940b380ca 0xa04217817f00f2)) (q (w 0xecc1c48d39050e 0x16fc72288d30232 0xd0c6188a4d02b6 0x7440058e3b0036) (w 0x115403285b90166 0x5c05d80991136 0x383468588728017 0x187a01ec01b0016))))))) (q (q (q (q (q (q (w 0x16e401e40799c1a 0x2e04438403d80ca 0x6c01e87fd1052 0xc84610400b8016) (w 0x2e00580168037 0x310201ec23906e9 0xaa032c2091272 0x18b43178d6b021a)) (q (w 0x26627f80e08057 0x1dac3bc893b0055 0x1e4c3c58157029e 0xa8c2fa87530f1a) (w 0x2cbc3fb85130167 0x111c68785dc8177 0x15a475640ff96ea 0xe4061809d017a))) (q (q (w 0x176a04ec5bd0b76 0x150c6878589181e 0x19e45ba85428187 0x4161c08d6f03ae) (w 0x22ba083c30d064d 0x5244514109852e 0x3fa083c30d020e 0x8c413540ff8e36)) (q (w 0x98415f8064821b 0x80a032c30d1982 0xf412688c90d96 0x1741be825919ce) (w 0x1b4c33187cd1432 0x1e5c11d803f128e 0x17dc452881b0f1a 0x144c0c982a3038a)))) (q (q (q (w 0x221c42880891006 0x2ee05d884e8113 0x3594685813b0055 0x2004151810c8223) (w 0x8941148c830222 0x24ec2eb85d519fa 0x1e2c4a3876b0ef2 0x2ec2f9878d0f26)) (q (w 0x22604483b50177 0x21845df80b30ff1 0x21ec04480b390be 0x1dc1d180a48113) (w 0x19f41d88709007a 0x18bc6b68bd3063a 0x76a03bc52f076a 0xf448885d70d86))) (q (q (w 0x1a145f1876b0ef2 0x1dc3d787ad0f62 0x16cc02e8a0f06fa 0x3e4034803f0092) (w 0x1d4028804d00aa 0x154049804b0856 0xb3c044807110f6 0x384c042862e807f)) (q (w 0x1ebc11c815709ee 0x229479b893d0eda 0x200c56582a3021e 0x2ec57b888710fe) (w 0xf2024c87b0166 0x263c30f87a106fa 0x4f45f1876c80bb 0x1743af808d1a92))))) (q (q (q (q (w 0xc433e86ef0d66 0x343467e8d6d1156 0x15407c804703be 0x1c7c25e406980e2) (w 0x1d5402e8779147a 0x1a43d787ad0f62 0x11c025842b03be 0x21ec02a804d00a2)) (q (w 0xfc57b804900e2 0x218201fc2cf076a 0x1dcc01540479cb2 0x1261548a808057) (w 0x1a5c574822902b1 0x19f401e837a8097 0x24ec67e8d6f1ada 0x1e4c47583150f16))) (q (q (w 0xe0c6ed404d8bee 0x22ac33c866f16ea 0x30c2c3854280a3 0xd840f2835c80ab) (w 0x309c6b68d4880bb 0x320c6074069887a 0x1d6289884e80e3 0x1203bc4c71a21)) (q (w 0xcd429540058116 0x212a042c23b18b6 0xc3408a40898016 0x263c01f8c12811b) (w 0xfe04b85f70f1a 0x2c2b98351011a 0x36c445f803e8127 0x29ba049c00b0126)))) (q (q (q (w 0x99c69980530512 0xfc01681fb1c8a 0x1304044800b0ae6 0x391431180a58126) (w 0x1cc04980c7017e 0xd4420f80a48167 0xc3431140938126 0x3f4023803e814b)) (q (w 0x29404b85f70f16 0x21ec039800b0126 0xac439403f8166 0x1e4c3bc878d0ed6) (w 0x21d4057878b1276 0x1ff43c686d3131e 0x25c16785f710f6 0x107c06780b68057))) (q (q (w 0x15cc1a8802b011a 0xaa01fc03f0016 0x1cc01f80a5117e 0x265c73e887a8057) (w 0xae00b802b007f 0x34c06680590025 0x145407387fd05fa 0x330c69185ed0a2e)) (q (w 0x1b4c38784c11422 0x1e4c6d5898f128e 0x4e2f983810f1a 0x36401680bf0139) (w 0x5140828d6f00aa 0x13a41978d6d10b6 0x18bc18e8b3b0c5a 0x24a441d402d9276)))))) (q (q (q (q (q (w 0x4e53580130fc6 0x1243e3808b1d05 0xb408387fd0026 0xc7408d832b102a) (w 0x251c3bc893b0c5e 0x17cc3c687930f16 0x2c425802b00e6 0x3842009c87b10ea)) (q (w 0xb669180c7017e 0xc7419580991029 0x514569862f1052 0x2c2f9878b1276) (w 0x1cc015802d10f6 0x1a402f88fc8057 0xcbc19584f900a2 0x8c316804d1a12))) (q (q (w 0x1dcc28887631282 0x21d443887fd1ada 0x24ec3c988eb1096 0x17d43c6898f0f16) (w 0x21ec009802b012e 0x42009c0170016 0x3140708115056a 0xc7419582e7102a)) (q (w 0x1e2c4a3893b0c5e 0x212c18685f30f1a 0x134c4ac40118016 0xf4171837d00be) (w 0x19cc33e86790e86 0x18bc18e832d01ea 0x251c369876b1276 0x22943c6878b0472)))) (q (q (q (w 0xae04b87fd0086 0x144c425860f0022 0x216c27b84f50016 0x395475080ec8023) (w 0x4c30780110056 0x13d400585131096 0x2662008c85b09ee 0x2dc43980110236)) (q (w 0x1f1c05387e28023 0x3a1a015ca531b2a 0xc744518b110122 0xac3c5893b0c5e) (w 0x216c0098ae1102a 0x12015c01109da 0xc746a482870132 0x39f46b68169027e))) (q (q (w 0x23ac49d8b590c5e 0x1e343c9878b1822 0x21c404a8ae10be6 0x13cc439885b0056) (w 0x2c00884f109da 0x54c2944005952a 0x21ea008c5130afe 0x2e2002c017000a)) (q (w 0x2e2015ce450b46 0x11401580bd1a72 0x4c0028f3f0b26 0x5a015c01710f6) (w 0x3204041402d812a 0x14c1318cc10566 0xc346d884c114de 0xb400980050b26))))) (q (q (q (q (w 0x212c3c5893b1cfa 0xf4a01ec00b0bee 0x29c226885b0b42 0xddc46f854f0032) (w 0x1e343c5850f137e 0x2a443885110be6 0xa243f187c70b4e 0xf4156884b055e)) (q (w 0x2c0098005005a 0xb600b887b0056 0x14ec45581790cd9 0x13c42d388711ada) (w 0x1e4c47586d3131e 0x1dcc3c5893b087a 0x251c5d887fd00ee 0x212c04b85f70f1a))) (q (q (w 0x17dc3c5893b0c5a 0xac0098005012e 0x5c43d800b005a 0x4e223804a800b) (w 0x1ce416b80c102f5 0x1aa200dc23d0036 0x28a40ac824506fa 0x2bda015cd651a16)) (q (w 0x23a2016c5290bd6 0x52c16c8f1f098e 0x8a401587e7005a 0x545d8824914d6) (w 0x1943f1402b8bae 0x331c0d88db119e6 0x11bc40a84c1098e 0x251c5d88cc100a6)))) (q (q (q (w 0xdf46b2814b0a26 0x17cc3c6898f1452 0x1400a88750112 0xb6439812f0016) (w 0x263479080ef0039 0xf672a830d014a 0x1e3430f85af15ed 0x206441685f3047a)) (q (w 0xb431f803d025a 0x3c070402d800a 0x14005830d0686 0x22fc0158874801f) (w 0x263c3c588290cee 0x1e344a387930ef2 0x37a015c84b0be6 0x12c405680db0afe))) (q (q (w 0x251c3758bb108de 0x20a42f985130f1a 0x13041a684e9002a 0x224002863f1caa) (w 0x3c00580050056 0x56a015c873005a 0xac002830d0392 0x1afc63f81c2805b)) (q (w 0x2e2c336857305b6 0x6c17682f10c52 0x1de446286630212 0x144428b85150d9e) (w 0x1e343c9878b0f2e 0xa5c11e85f3190e 0x21d440a882914e2 0x130442584c70986))))))))) (q (q (q (q (q (q (q (q (w 0x16a42ad80150016 0xf601680050056 0x31b417982f10cd9 0x198c084803b0036) (w 0x144428b86cf118a 0x1e2c3cb838306fa 0x274c5378c870f1a 0x29c414b823d0be6)) (q (w 0x5443a88151052 0xf442580050b52 0x6e016802b0016 0x3fa016c5b90009) (w 0x192c11482f10202 0xb6201dc37d18b6 0x14ac2c48071173e 0xf6288803b1bb6))) (q (q (w 0x1c6c5ba801315d5 0xabc1c680610d4a 0x187c122803d0512 0x21c42888ad1125e) (w 0x131c124885b005a 0x1e344a3898f0986 0x19dc3c988eb0ef2 0x198c00788290f16)) (q (w 0x21d400d85f30f2e 0xac2d480150112 0x3d1c01d4013800a 0x1ac30f8e4b048a) (w 0x22e4288814b0702 0x3cdc1b88c3b0c36 0x16e4014800710e2 0x23ac33b86630026)))) (q (q (q (w 0x1e5c43a88290ef2 0x130c3c687930f16 0x348c04485f3098e 0x16a412480150982) (w 0x6c00780050056 0x13bc06d80fe8027 0x1c541f284af0966 0x187c57282450ca6)) (q (w 0xb44388511125e 0x2ec4375855b10b6 0x251c236837d08de 0x20a433b85a910ea) (w 0x3e0028015001e 0x21c479b861b1219 0x2a642dc8029000e 0x1e2c3938249001e))) (q (q (w 0x14c3c988eb0ef2 0x17cc3c6894708de 0x14009802b0036 0x3b2c4bb40078112) (w 0x5a007c84d0fba 0x2bb430f4007800e 0x3341d282568027 0xbf43b985150037)) (q (w 0x1e3436989471762 0x4c014c5ed0bee 0x212c04b85f70f1a 0x1400587fd002a) (w 0x316c18b400b800e 0xa43b98c870476 0x1e344a38077131e 0x263c43a80af0bee))))) (q (q (q (q (w 0x4e2fb878d0da6 0x16bc3fe8015012e 0xa60448005000e 0x3ac57b80f100f1) (w 0x4c00280070b52 0x2c00287fd002a 0x25c01485f70f1a 0x1600b8089000e)) (q (w 0x1e32003c00f101d 0x100c111400b81ca 0x17dc3c589bf1276 0x2e00585f2801f) (w 0x8ec62d8abf1ab9 0x25a41828453190e 0x1e343b985f30f1a 0xc1c04240138bf6))) (q (q (w 0x25a43b9861f060a 0x6a014c98f128e 0x6e28b85150dda 0x17dc3c685ed0051) (w 0xa400d80128053 0x1443c4013860a 0x251c3fe80130037 0x17dc3c686d312d2)) (q (w 0x4e00b80971096 0x2b7a014c09f0171 0x1342015c8ab1366 0x3a42948db303ce) (w 0x6841dd8700805b 0x79c113852d0bba 0x1aec3bc878d131e 0x19e201dc5f50f26)))) (q (q (q (w 0xec3368d6d087a 0x1e2c49d84df0992 0x1e344b4861301d2 0xee55b85850bea) (w 0xae21e866f0055 0x1e4c3bc85851ae1 0x1de4264802b0bea 0x1e2c49d83390f26)) (q (w 0x1e344b4861301d2 0xae55b85850bea 0x19b401ecd6d0a75 0x1e2c07e8e388087) (w 0x21ec00980478bea 0x12e07e88608093 0x4e02480b50025 0x1262c584c9154d))) (q (q (w 0x25a443a85a90041 0x6c00985f50f1a 0x4c4c1801a8027 0xc0c35740138ffa) (w 0x24ec29d866d0043 0x14a2026c5f50f16 0x1462c8861303ce 0xc0c36680e312d9)) (q (w 0x8c6d182750062 0x7cc02e40318a22 0xc466a832f1b06 0x25a402887970cc6) (w 0x1e3464c8511131e 0x24ec3c988eb1b46 0x2f82018c5f50f16 0x143f640558b22)))))) (q (q (q (q (q (w 0x176002884280b3 0x3202fc0050fa1 0x1440f400d800a 0x1960028bc080c3) (w 0x3ca034c0051849 0x1413d406b800a 0x1ce00280b080e3 0x5a002c0050011)) (q (w 0x355433640098026 0xd0467640138b02 0x5c04b800880ef 0x137c024867a8013) (w 0x20e262884a80f3 0x199400040858c22 0x22e5d6800e8113 0x21843e685991035))) (q (q (w 0x2461248008811b 0x20a4055832510f5 0x15445540938bea 0x216c045884a80ab) (w 0x20942b388228117 0x16a45a485f4812f 0x2c3e040938126 0x24e049801a8133)) (q (w 0x17204ec3130011 0xcc40a405d80e6 0x20ec438851110b6 0x1ce04788288067) (w 0x24c2fa878d12d2 0x12c449408f8036 0x3544a9404b8b0a 0x2415985491626)))) (q (q (q (w 0xbe01780088127 0x4a04fcb5f16a1 0x25a009c03d0602 0x25a4309895705ea) (w 0x224a01ec897131e 0x10f403c408d811a 0x1fbc15887d280f3 0x1661568058812f)) (q (w 0x182052c2ad0fb9 0x27640424061852e 0x1f7415887c0810b 0x31ec14b80688153) (w 0x1aa034c0a10b0a 0x36644ef406b855e 0x212050c00918f6 0x21400a40ad912e))) (q (q (w 0x16a403386db015f 0x2401f809d0bd6 0x1cc00d40678036 0x19c2f9878d12d2) (w 0x27636d800880cf 0x1e344a3803d00b9 0x542d4809d0be6 0x17201ec067007e)) (q (w 0x1e344a3896900e6 0x19c01e809d0be6 0x4ba01ec03f002a 0x1a401e803f0b52) (w 0xf601e808f00c2 0x227402c8daf08ed 0xf401f85a900e2 0x5202ec009011e))))) (q (q (q (q (w 0x16a4038805901ba 0xf402e80a5007e 0x2764039405d811e 0x174047805900c3) (w 0x16a4717403d807a 0xabc02f403f807e 0x18201ec03d011e 0x2e201ec03d007e)) (q (w 0x242a780190146 0x2436d884a8033 0x34d42ca8102807f 0x2e402cc1d10b46) (w 0x176004803d008a 0xcac13782d91ab1 0x20544398ceb052e 0x225c75f84cf099a))) (q (q (w 0x263c4b488c500ba 0xfc2f9878d0f16 0x21ec04880190326 0x240ae81b68033) (w 0x212a02fc03d0172 0x20ec43985131422 0x225c2f9878d131e 0x6600c809d00be)) (q (w 0x2e4004804500b1 0x35646d982d8808b 0xa5c195826f0a26 0xc0c180881510e6) (w 0x263c4b488c51d7e 0x17cc63d878d0f16 0x21ec02e8091112e 0xb200cc1930032)))) (q (q (q (w 0x6400d405980ea 0x26c005803e8033 0x2c42540198032 0x6a01fc09b0017) (w 0x366c43940198032 0x1e344c7896900ba 0x25400482b50be6 0x186181827480bf)) (q (w 0xa6c3a781430679 0x19e004806d056a 0x19c44e804710f5 0x17c005805f0032) (w 0x8c07b400b8136 0x20446b783948033 0x132011c93b1032 0x29442688a70d22))) (q (q (w 0x11e26284c90fba 0x136426843d00c1 0xdfa005c00b0035 0x21ca02fc0091b5e) (w 0xbb46d6814b049e 0x1402f889d1682 0x2c2d48897007a 0x5444b80850012)) (q (w 0x2e00d800b0b52 0x22030c2b50011 0x57400440698566 0x1c612d800880db) (w 0x22039c3090011 0x984004408584c6 0x1be0378008811f 0x2204acdbf0011))))))) (q (q (q (q (q (q (w 0x254c004409b9d02 0x21e04380088147 0x22052c2470011 0x24416c40b18ac6) (w 0x18e04880628167 0x2205dc29b0011 0x24407d400988ee 0x2c00a80648123)) (q (w 0x2fe0058064817b 0x2f405f80410159 0x2c006803d08aa 0x2c57e805e8083) (w 0x365c6e080be80bf 0x2ec004807300be 0x1142030c03d00c2 0x21d457e887106e2))) (q (q (w 0x25a401983b50fc6 0x1e4c47587790f1a 0x18404e889d0bee 0x26a2019c00b0082) (w 0x1061a184fd0162 0xce019803f0179 0x254053818902c5 0x10403340618176)) (q (w 0x34004807300c2 0xf4019809d0016 0xc741a180aa8013 0xcc01e809b0be6) (w 0x19e1d6809480c3 0x22fa039c3410161 0xc04007409597e2 0x3a4091884b1ada)))) (q (q (q (w 0x25463d861110b6 0x1e343c589691276 0x34020887b0be6 0x18400480670016) (w 0x2601e803300e6 0x1ec006c00b15f9 0x2c2fa87930ef2 0x2e004805f113a)) (q (w 0xce408983010115 0x1e2c4a389691276 0x2dc2f98c7b0f1a 0x21ec0058009102a) (w 0xfa004c00d002a 0x1e2004c0090016 0x2e2fa878b1276 0x213442b80d1109d))) (q (q (w 0x3e01d87dc801b 0x21ea004c0090035 0xce43881930062 0xfe42e80fd1109) (w 0xce00480c90065 0x21d2020c2af0061 0x161444b80330b52 0x52c176808e80bf)) (q (w 0x17c034807f18f6 0x1444353832280c3 0xc418088210ce2 0x263c4b4803f0c26) (w 0x1e343c584c90996 0x1840138905154e 0x64c00485d3016a 0xc6032845500be))))) (q (q (q (q (w 0x186059813b13c5 0x182033c0510a52 0x1324033405180a2 0x5455380678996) (w 0x338c6bc803480e7 0x2d9c3e4887f102e 0x23144b480730a22 0x132c264878b137e)) (q (w 0x263c00a8027154e 0xbc00489050f1a 0x115402f81930b52 0x25a403340738062) (w 0x2a9c3c6878b131e 0x2bdc0028027120a 0x64c004803d00e6 0xc6018801500be))) (q (q (w 0x10642b80411099 0x32fc02982ed0109 0x25a404c80411976 0x1a42f9878d128e) (w 0x174c01881930012 0x1043e0405380ba 0x14d440b40418012 0x4fc384823f0742)) (q (w 0x1c9c63a851f06fa 0x15c204801f0ce2 0x39465d846d1b0a 0x131465f861103d2) (w 0x25a437588eb0082 0x24143c68793128e 0x242e9805d00a6 0x19423d80310326)))) (q (q (q (w 0x42168036803f 0x147463a87190d36 0x193401286570006 0x11b430880570812) (w 0xfc04c8d850602 0xb3c2628cbb197e 0x25a44a3878b007a 0x1e343c988eb0dd6)) (q (w 0x10402280090be6 0x156c0c9803d0ba6 0x60328031003e 0xc043c584cd00c1) (w 0x113c55387530606 0x174c006806b0bea 0x444b8af70066 0x601881930012))) (q (q (w 0x132c4c7896900a1 0x2adc3a9878d0f16 0x2db452982af0092 0x243e08851162e) (w 0x42d480150326 0xda404440038062 0x195c38c869b192e 0x32ec3088409004a)) (q (w 0xc044a389690dd6 0x322c4e9878d0606 0x131401e82cf0be6 0x542ad8003001b) (w 0x19c75f40038002 0x2b400a401f912e 0x601880010006 0x21ec67e8be504e9)))))) (q (q (q (q (q (w 0x263c265885b0fc6 0xbb40a0887a8007 0xf4001896d10b6 0x24ec3c988eb0dd6) (w 0x3d1c2fa878d0f16 0x2d401f80010012 0x3d1c2fa878b08aa 0x272a001c0090002)) (q (w 0x13442b4025808e 0x2a9c4b681e9001a 0x23ac49d80b7004a 0x17d43c687930f16) (w 0x156c00080091e8e 0x249c02a40318006 0x26fc2948cf719c6 0x1e2c679898f11d6))) (q (q (w 0x16c02b878d0f26 0x17ec288838306fa 0x219c262895914de 0x1fbc44287d3012e) (w 0xce004800110ae 0x211c64c80250241 0x1e2c3e0884d0fba 0xcc2f9800d0f1a)) (q (w 0x24001803100ba 0xc6032855b0002 0x31ec3c6898f0059 0x11a47a385f9154e) (w 0x2bdc44b80010012 0x64438402d8062 0x31ec1808af71096 0x1e4c4758985112e)))) (q (q (q (w 0x3d1c2fc878b1276 0x36cc43d80010012 0x1e344c78aa715ee 0xb40048f470bf2) (w 0x660008031112e 0xc7a38025154d 0x225c00080090032 0x230c04340038062)) (q (w 0xbb44c78af70033 0x17d43c689690c26 0x2401e8005053a 0xc2d488970002) (w 0xb604080a0804b 0xa7455380250105 0xf42d48897000a 0xc00a80010012))) (q (q (w 0x226a018cafd004b 0xce04383431636 0x246c58a83b5066d 0x2418086710e06) (w 0x132c17680330296 0xc455386130992 0x263c4b486bb1e8e 0x11a42f9878d0f26)) (q (w 0xc00a80010012 0x2c5a018c025007a 0x4a40314033801a 0x11441dd88ab0d12) (w 0x2ba4334866f0ce2 0x1f7418083711bb6 0x131442887c1109a 0x2a9c30984c90996))))) (q (q (q (q (w 0x1de447586950066 0x1e4c3ca898f12d2 0xc47a385f50f1a 0x5400080090ab6) (w 0x1a018c0250006 0x1e34262898f0032 0x113c2fa8aa705da 0x225c57b8005053a)) (q (w 0x2401e80250062 0x600180150002 0x4c43d40038b4e 0x24ec75f84cb10e6) (w 0x31ec3c6878b12d2 0x2d400188970be6 0x2cc09c8560800f 0x356428981e71b66))) (q (q (w 0x4e074889710e6 0xc043c58ae10045 0x31ec2f9878d12d2 0x1e242af4019912e) (w 0x1c4405b885b1ade 0x1e840088db30cda 0x21cc43d80130a26 0x3a44c7878b0ed6)) (q (w 0x17cc3c689691d7e 0x46001889718f6 0x1314180804310ad 0x3afc07480110992) (w 0x1e343c589691276 0x225c00385f318f6 0x12c3c540038006 0x2a003c0030be6)))) (q (q (q (w 0x338c701400b9ada 0x2c3e988670462 0x1324309808d0602 0x1de449d89bf0996) (w 0x1e4c3c58aa712d2 0xbc48280270f1a 0x11540018009000e 0xac3eb4011816a)) (q (w 0x234004829d0076 0xa742fa878b137e 0x1f2011c0030012 0x42c2dd8f5700e2) (w 0x2444d81d10312 0xb2012c03d08aa 0x26fc6718d73006a 0x13244b48779118a))) (q (q (w 0x1e343c9878b0996 0x1f4c43388931042 0xa7401185f5154e 0x2d40088007004a) (w 0xc000800908aa 0x2c43a400788d2 0x9628980668047 0x24ec180802310f5)) (q (w 0x2a9c227878b0996 0xc0048f470bea 0x4405a8007112e 0x18bc049809e800f) (w 0x1dc18e80390b76 0xf4034809b15ae 0x1e2c49d878d131e 0x4600080070be6)))))))) (q (q (q (q (q (w 0x215c428802b101d 0x1c2ad80b7001a 0x4400480270006 0x263c3b580128023) (w 0x25a475f80030f36 0x64c00885f30f1a 0xd04707804e8023 0x2403480a30136)) (q (w 0x3d5a009c185007a 0x2bf2011c06d0302 0x8c05c402b8006 0x215a011c03d0002) (w 0x31ec01083010016 0x8c019808d001a 0x1e2c4df893b0ab6 0x17cc0088013004e))) (q (q (w 0x240008003000e 0x8c41808e028017 0x1f4c433889319ea 0x1334048846b0032) (w 0x1e4c3bc898f00b2 0x64c3ca8695137e 0x4c3c58897004e 0x1e6c75f80e90022)) (q (w 0x1e344b480030016 0x2400080070be6 0x7c26280748023 0x64c0058ebf0022) (w 0x1e344b4898f0f16 0xa2005c0070be6 0x457e8c7b05da 0x35c0424011807a)))) (q (q (q (w 0xac63d82ed0172 0xc01e80110102 0x460058009000e 0x2a442b800f10a1) (w 0x1c2ad8011001a 0x1e00580030012 0x21cc3f18edf10e9 0xc00587930ef2)) (q (w 0x19a001c5f3000e 0x29428980810326 0x2a9c4c7896910e6 0x2414013878d0f16) (w 0xf42d48897000a 0x1e00180150012 0x21ca005c3470195 0x25a44c7878b004a))) (q (q (w 0x9c55389050f1a 0x16e444b80050012 0xc00a803d0002 0xb94005889a801b) (w 0x214640801d00de 0x340c98081010e 0x24013844f05da 0x1c2dc8005002a)) (q (w 0x601e80030002 0x542ad8033015d 0x2e00380010006 0x21444278edf0019) (w 0x1e4c5538779098a 0x225c0028905004e 0x5400080070016 0x6c004803d0006))))) (w 0x2e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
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
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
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
  intro h32 h44 h48 h50 h52 h58 h59 h61 h64 h105 h112 h114 h119 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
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
  have u55 := (R u119 Z2806 119)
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
  have good : Claims4 f s2441063 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4058,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1116 7),(R u6 Z1918 6),Z3097⟩,⟨⟨Z490,Z4155,Z490,Z490⟩,(R (R Z1371 u89 89) u123 123),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3388⟩,⟨(R u7 Z694 7),(R u32 Z1496 32),Z2424,Z3633⟩,⟨Z928,(R u50 Z1707 50),Z2761,Z3837⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4076,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u32 Z1168 32),Z1952,(R (R Z3205 u122 122) u125 125)⟩,⟨(R Z551 u44 44),(R u32 Z1387 32),(R Z2271 u112 112),Z3467⟩,⟨(R u71 Z730 71),(R u32 Z1536 32),(R u50 Z2548 50),Z3694⟩,⟨(R Z977 u52 52),(R Z1768 u3 3),(R Z2800 u114 114),Z3875⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4109,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1232 57),Z2011,Z3295⟩,⟨Z599,Z1416,Z2329,Z3519⟩,⟨(R u1 Z808 1),Z1572,Z2678,Z3737⟩,⟨(R Z1025 u5 5),(R (R Z1825 u44 44) u52 52),(R u119 Z2847 119),Z4021⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4128,(R Z442 u2 2),(R Z442 u2 2)⟩,(R (R Z1317 u89 89) u122 122),(R u121 (R u105 Z2106 105) 121),Z3337⟩,⟨(R u6 Z647 6),Z1462,(R Z2377 u112 112),Z3575⟩,⟨Z882,(R (R u32 Z1612 32) u64 64),(R (R Z2722 u55 55) u61 61),Z3787⟩,⟨(R u6 Z1067 6),Z1869,(R u119 Z2887 119),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4062,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1127 7),(R u6 Z1924 6),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z507,Z4159,Z507,Z507⟩,Z1375,(R u105 Z2200 105),Z3415⟩,⟨(R u7 Z703 7),Z1512,(R Z2430 u112 112),Z3645⟩,⟨Z939,Z1730,(R u50 Z2766 50),Z3854⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z4082 u48 48) u112 112),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u32 Z1178 32),(R u7 Z1971 7),(R (R Z3209 u122 122) u125 125)⟩,⟨Z562,Z1391,Z2278,Z3495⟩,⟨(R u32 Z745 32),(R u32 Z1540 32),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3710⟩,⟨Z991,Z1777,(R u119 Z2834 119),Z3880⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4114,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1269,(R (R Z2035 u8 8) u48 48),(R (R Z3316 u96 96) u112 112)⟩,⟨Z610,(R Z1423 u96 96),Z2337,Z3543⟩,⟨(R (R Z840 u89 89) u113 113),Z1578,Z2683,Z3752⟩,⟨Z1039,Z1840,(R u119 Z2854 119),Z4026⟩⟩,⟨⟨⟨Z457,(R (R Z4132 u48 48) u112 112),Z457,Z457⟩,Z1322,Z2117,Z3352⟩,⟨(R u6 Z653 6),(R (R Z1479 u89 89) u125 125),Z2382,Z3589⟩,⟨Z898,(R u1 Z1647 1),(R u119 Z2729 119),Z3801⟩,⟨(R u6 Z1077 6),Z1881,Z2896,Z4044⟩⟩⟩,⟨⟨⟨⟨Z161,Z4067,Z161,Z161⟩,(R u119 (R u71 Z1146 71) 119),(R u70 Z1940 70),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z519,Z4163,Z519,Z519⟩,Z1379,Z2252,Z3433⟩,⟨(R u71 Z714 71),Z1517,(R u57 (R u50 Z2490 50) 57),Z3661⟩,⟨(R Z950 u67 67),Z1746,(R u50 Z2771 50),Z3861⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4087,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R (R Z1210 u72 72) u96 96),(R u71 Z1991 71),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z577,Z1395,(R (R Z2299 u41 41) u61 61),Z3501⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),Z1545,(R (R (R Z2615 u52 52) u55 55) u59 59),Z3716⟩,⟨Z1000,(R Z1795 u67 67),(R u119 Z2838 119),Z3884⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),Z4119,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,Z1277,(R (R Z2061 u72 72) u112 112),Z3320⟩,⟨Z625,Z1439,(R Z2351 u48 48),Z3563⟩,⟨Z856,(R Z1583 u96 96),Z2693,Z3775⟩,⟨Z1048,Z1847,(R u119 Z2858 119),Z4030⟩⟩,⟨⟨⟨(R Z468 u66 66),(R (R Z4141 u48 48) u112 112),(R Z468 u66 66),(R Z468 u66 66)⟩,(R Z1345 u59 59),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3375⟩,⟨(R u70 Z670 70),(R u32 Z1483 32),Z2396,Z3611⟩,⟨Z905,(R u65 Z1679 65),(R (R Z2751 u113 113) u125 125),Z3823⟩,⟨(R u70 Z1093 70),(R Z1900 u69 69),Z3052,Z4048⟩⟩⟩,⟨⟨⟨⟨Z187,Z4072,Z187,Z187⟩,(R u71 Z1153 71),(R u70 Z1947 70),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z526 u67 67),Z4167,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1383,Z2263,Z3445⟩,⟨(R u71 Z723 71),(R Z1531 u96 96),(R u57 Z2499 57),Z3670⟩,⟨Z956,Z1752,Z2787,Z3866⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4103,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u57 Z1225 57),(R u119 (R u71 Z2000 71) 119),(R u119 Z3246 119)⟩,⟨Z584,Z1409,(R u105 Z2309 105),Z3510⟩,⟨(R u1 Z798 1),Z1552,(R u119 Z2627 119),Z3722⟩,⟨Z1004,Z1803,(R u119 Z2843 119),Z4016⟩⟩,⟨⟨⟨Z431,Z4123,Z431,Z431⟩,(R Z1295 u58 58),(R u121 (R u105 Z2098 105) 121),Z3328⟩,⟨Z633,(R Z1453 u61 61),Z2365,Z3569⟩,⟨(R Z866 u2 2),(R u32 Z1595 32),(R Z2699 u114 114),Z3782⟩,⟨Z1057,Z1851,(R (R Z2882 u52 52) u55 55),Z4034⟩⟩,⟨⟨⟨Z478,(R (R Z4145 u48 48) u112 112),Z478,Z478⟩,Z1354,(R Z2169 u122 122),Z3382⟩,⟨(R u70 Z679 70),Z1490,(R Z2404 u48 48),Z3616⟩,⟨(R Z919 u3 3),(R u50 Z1696 50),Z2757,Z3829⟩,⟨(R u70 Z1100 70),(R u6 Z1909 6),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4059,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1118 7),(R u6 Z1920 6),Z3098⟩,⟨⟨Z493,Z4156,Z493,Z493⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2196 u41 41) u59 59),Z3390⟩,⟨(R u7 Z695 7),(R u32 Z1497 32),Z2425,Z3635⟩,⟨Z929,(R u50 Z1710 50),Z2762,Z3839⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4078,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1170,Z1958,(R (R Z3206 u122 122) u125 125)⟩,⟨(R Z552 u44 44),(R u32 Z1388 32),(R Z2272 u112 112),Z3469⟩,⟨(R u71 Z732 71),(R u32 Z1537 32),(R u50 Z2551 50),Z3696⟩,⟨Z980,(R Z1769 u3 3),(R Z2801 u114 114),Z3876⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4111,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 Z1234 57),Z2017,Z3301⟩,⟨(R Z601 u5 5),Z1417,Z2334,Z3521⟩,⟨(R u65 Z821 65),Z1573,Z2679,Z3746⟩,⟨(R Z1027 u5 5),Z1830,(R u119 Z2849 119),Z4022⟩⟩,⟨⟨⟨(R Z446 u2 2),Z4129,(R Z446 u2 2),(R Z446 u2 2)⟩,(R (R Z1318 u89 89) u122 122),(R u121 (R u105 Z2107 105) 121),Z3339⟩,⟨(R u6 Z648 6),Z1468,(R Z2378 u112 112),Z3577⟩,⟨(R (R Z894 u66 66) u114 114),(R (R u32 Z1613 32) u64 64),(R Z2723 u55 55),Z3789⟩,⟨(R u6 Z1069 6),(R Z1874 u5 5),(R u119 Z2888 119),(R (R Z4040 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4063,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1132 u55 55),(R u6 Z1925 6),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z510,Z4160,Z510,Z510⟩,(R u32 Z1376 32),Z2201,Z3417⟩,⟨(R u7 Z704 7),Z1513,(R Z2431 u112 112),Z3653⟩,⟨(R Z945 u67 67),(R (R Z1742 u66 66) u114 114),Z2767,Z3858⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4084,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u32 Z1181 32),(R u7 Z1973 7),Z3211⟩,⟨Z568,(R u32 Z1392 32),Z2280,Z3496⟩,⟨(R u32 Z751 32),(R u32 Z1541 32),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3712⟩,⟨Z992,Z1778,(R u119 Z2835 119),Z3881⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),(R (R Z4115 u48 48) u112 112),(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,Z1271,Z2038,Z3317⟩,⟨Z616,(R Z1426 u96 96),Z2339,Z3547⟩,⟨Z845,Z1579,Z2690,Z3756⟩,⟨Z1041,Z1841,(R u119 Z2855 119),Z4027⟩⟩,⟨⟨⟨Z459,Z4134,Z459,Z459⟩,Z1327,Z2135,Z3353⟩,⟨(R u70 Z664 70),(R (R Z1480 u89 89) u125 125),Z2393,Z3591⟩,⟨Z900,(R u1 Z1659 1),(R u119 Z2730 119),Z3803⟩,⟨(R u70 Z1086 70),Z1884,Z2911,Z4045⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4068,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u71 Z1148 71),(R u70 Z1941 70),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z521 u67 67),Z4164,(R Z521 u67 67),(R Z521 u67 67)⟩,(R u32 Z1380 32),Z2257,Z3434⟩,⟨(R u71 Z717 71),Z1525,(R u57 (R u50 Z2493 50) 57),Z3663⟩,⟨Z951,Z1748,Z2781,Z3862⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4088,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1213 u72 72) u96 96),(R u71 Z1993 71),(R (R (R Z3236 u55 55) u59 59) u64 64)⟩,⟨Z578,Z1403,(R (R Z2301 u41 41) u61 61),Z3505⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),Z1546,(R (R (R Z2616 u52 52) u55 55) u59 59),Z3718⟩,⟨Z1001,(R Z1798 u67 67),(R u119 Z2839 119),Z3885⟩⟩,⟨⟨⟨Z421,Z4120,Z421,Z421⟩,(R Z1291 u58 58),(R (R Z2062 u72 72) u112 112),Z3321⟩,⟨(R Z627 u69 69),Z1449,(R Z2353 u48 48),Z3564⟩,⟨(R u50 Z858 50),(R Z1584 u96 96),(R Z2694 u114 114),Z3776⟩,⟨(R Z1051 u69 69),Z1848,Z2859,Z4031⟩⟩,⟨⟨⟨(R Z469 u66 66),(R (R Z4142 u48 48) u112 112),(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1346 u59 59),(R (R Z2142 u41 41) u58 58),Z3376⟩,⟨(R u70 Z673 70),(R u32 Z1484 32),Z2398,Z3613⟩,⟨Z907,(R u105 (R u65 Z1681 65) 105),Z2753,Z3826⟩,⟨(R u70 Z1095 70),(R Z1901 u69 69),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4049⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4073,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u119 (R u71 Z1155 71) 119),(R u70 Z1949 70),Z3199⟩,⟨Z527,Z1384,Z2264,Z3446⟩,⟨(R u71 Z726 71),(R Z1533 u96 96),(R u57 Z2502 57),Z3689⟩,⟨(R Z973 u52 52),Z1754,Z2788,Z3868⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R Z4105 u48 48) u112 112),(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1226 57),(R u71 Z2002 71),(R (R Z3260 u123 123) u125 125)⟩,⟨Z590,Z1410,(R u105 Z2315 105),Z3512⟩,⟨(R u1 Z800 1),Z1553,Z2630,Z3724⟩,⟨Z1013,Z1812,(R u119 Z2844 119),Z4017⟩⟩,⟨⟨⟨Z434,(R (R Z4124 u48 48) u112 112),Z434,Z434⟩,Z1306,(R u121 (R u105 Z2100 105) 121),Z3331⟩,⟨(R u6 Z638 6),(R Z1454 u61 61),Z2372,Z3570⟩,⟨Z872,(R (R u32 Z1609 32) u64 64),Z2700,Z3783⟩,⟨(R u6 Z1060 6),Z1852,(R (R (R Z2884 u52 52) u55 55) u64 64),Z4036⟩⟩,⟨⟨⟨Z480,(R (R Z4146 u48 48) u112 112),Z480,Z480⟩,Z1356,Z2170,Z3384⟩,⟨Z686,(R u32 Z1492 32),(R Z2406 u48 48),Z3619⟩,⟨(R Z921 u3 3),(R u50 Z1699 50),(R u50 Z2758 50),Z3830⟩,⟨(R u70 Z1102 70),(R u6 Z1912 6),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4060,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1122 7),(R u6 Z1921 6),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R Z495 u3 3),Z4157,(R Z495 u3 3),(R Z495 u3 3)⟩,(R Z1373 u123 123),(R u105 Z2197 105),Z3408⟩,⟨(R u7 Z697 7),Z1499,Z2427,Z3641⟩,⟨Z933,(R Z1715 u2 2),(R u50 Z2764 50),Z3840⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4079,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u32 Z1172 32),(R u7 Z1965 7),(R (R Z3207 u122 122) u125 125)⟩,⟨(R Z553 u44 44),Z1389,(R Z2274 u112 112),Z3488⟩,⟨Z735,(R u32 Z1538 32),(R u50 Z2560 50),Z3707⟩,⟨Z986,(R Z1772 u3 3),(R Z2802 u114 114),Z3877⟩⟩,⟨⟨⟨(R Z391 u41 41),Z4112,(R Z391 u41 41),(R Z391 u41 41)⟩,(R u57 Z1235 57),Z2023,(R (R Z3314 u96 96) u112 112)⟩,⟨(R Z602 u5 5),Z1421,Z2335,Z3522⟩,⟨(R u65 Z824 65),Z1575,Z2681,Z3749⟩,⟨Z1035,Z1835,(R u119 Z2850 119),Z4023⟩⟩,⟨⟨⟨Z450,Z4130,Z450,Z450⟩,(R (R Z1319 u89 89) u122 122),(R u121 (R u105 Z2109 105) 121),Z3341⟩,⟨(R u6 Z650 6),(R (R Z1476 u89 89) u125 125),(R Z2379 u112 112),Z3578⟩,⟨(R (R Z896 u66 66) u114 114),Z1640,(R (R Z2724 u55 55) u61 61),Z3791⟩,⟨(R u6 Z1071 6),(R Z1875 u5 5),(R u119 Z2889 119),Z4042⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4065,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u71 Z1139 71),(R u70 Z1935 70),(R Z3103 u123 123)⟩,⟨⟨Z512,Z4161,Z512,Z512⟩,Z1377,(R u105 Z2209 105),Z3424⟩,⟨(R u7 Z706 7),Z1514,(R Z2432 u112 112),Z3654⟩,⟨(R Z947 u67 67),(R (R Z1743 u66 66) u114 114),Z2768,Z3859⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4085,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R Z1186 u8 8),(R u7 Z1976 7),(R (R (R (R Z3232 u55 55) u59 59) u61 61) u64 64)⟩,⟨Z574,(R u32 Z1393 32),Z2291,Z3498⟩,⟨(R (R Z761 u8 8) u48 48),(R u32 Z1543 32),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3713⟩,⟨Z998,Z1780,(R u119 Z2836 119),Z3882⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4117,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1274,Z2049,Z3318⟩,⟨Z619,(R Z1427 u96 96),Z2346,Z3550⟩,⟨(R u50 Z849 50),(R Z1581 u96 96),Z2691,Z3757⟩,⟨Z1043,Z1843,(R u119 Z2856 119),Z4028⟩⟩,⟨⟨⟨Z463,Z4136,Z463,Z463⟩,Z1336,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3372⟩,⟨(R u70 Z667 70),Z1481,Z2394,Z3593⟩,⟨Z902,(R u65 Z1673 65),Z2736,Z3805⟩,⟨(R u70 Z1089 70),Z1886,(R u57 Z2927 57),Z4046⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R (R Z4069 u48 48) u112 112),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u71 Z1150 71),(R u70 Z1944 70),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z522 u67 67),Z4165,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u32 Z1381 32),Z2258,Z3437⟩,⟨(R u71 Z720 71),Z1526,(R u57 (R u50 Z2496 50) 57),Z3665⟩,⟨Z952,Z1749,Z2782,Z3863⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4089,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1220 57),(R u119 (R u71 Z1994 71) 119),(R (R (R Z3237 u55 55) u59 59) u61 61)⟩,⟨Z579,Z1404,(R (R Z2302 u41 41) u61 61),Z3508⟩,⟨Z792,Z1547,(R (R Z2618 u52 52) u59 59),Z3719⟩,⟨Z1002,Z1799,(R u119 Z2840 119),Z3886⟩⟩,⟨⟨⟨Z424,Z4121,Z424,Z424⟩,(R Z1292 u58 58),(R u121 (R u105 Z2093 105) 121),Z3325⟩,⟨(R Z628 u69 69),(R Z1450 u61 61),Z2361,Z3566⟩,⟨(R u50 Z860 50),(R Z1585 u96 96),(R Z2695 u114 114),Z3778⟩,⟨(R Z1053 u69 69),Z1849,(R (R (R Z2880 u52 52) u55 55) u64 64),Z4032⟩⟩,⟨⟨⟨(R Z472 u66 66),(R (R Z4143 u48 48) u112 112),(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1347 u59 59),(R u105 Z2147 105),Z3378⟩,⟨(R u70 Z676 70),(R u32 Z1485 32),Z2399,Z3614⟩,⟨Z913,(R u105 (R u65 Z1684 65) 105),(R u50 Z2754 50),Z3827⟩,⟨(R u70 Z1097 70),(R Z1904 u69 69),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4051⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4074,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u119 (R u71 Z1156 71) 119),(R u70 Z1950 70),Z3200⟩,⟨Z538,Z1385,Z2265,Z3462⟩,⟨(R u71 Z727 71),Z1534,(R u57 Z2503 57),Z3690⟩,⟨(R Z975 u52 52),Z1760,Z2793,Z3873⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4107,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1229 57),(R u119 (R u71 Z2003 71) 119),Z3291⟩,⟨Z593,Z1411,(R u105 Z2320 105),Z3515⟩,⟨(R u1 Z804 1),Z1560,(R u119 Z2639 119),Z3733⟩,⟨Z1019,(R (R Z1823 u44 44) u52 52),(R u119 Z2845 119),Z4018⟩⟩,⟨⟨⟨Z437,Z4126,Z437,Z437⟩,Z1307,(R u121 (R u105 Z2102 105) 121),Z3333⟩,⟨(R u6 Z642 6),Z1456,Z2374,Z3572⟩,⟨Z873,(R (R u32 Z1610 32) u64 64),Z2707,Z3784⟩,⟨(R u6 Z1063 6),Z1860,(R (R Z2885 u52 52) u64 64),Z4037⟩⟩,⟨⟨⟨Z481,Z4153,Z481,Z481⟩,Z1365,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3385⟩,⟨(R u7 Z688 7),(R u32 Z1493 32),Z2420,Z3620⟩,⟨(R Z924 u3 3),(R u50 Z1701 50),(R u50 Z2759 50),Z3833⟩,⟨(R u70 Z1103 70),(R u6 Z1914 6),Z3095,(R (R Z4055 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4061,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1124 7),(R u6 Z1923 6),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z506,Z4158,Z506,Z506⟩,(R (R Z1374 u89 89) u123 123),(R u105 Z2198 105),Z3412⟩,⟨(R u7 Z701 7),Z1500,(R Z2429 u112 112),Z3642⟩,⟨Z935,Z1720,(R u50 Z2765 50),Z3841⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4080,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1176,(R u7 Z1967 7),(R Z3208 u125 125)⟩,⟨Z557,Z1390,Z2276,Z3491⟩,⟨(R u32 Z742 32),(R u32 Z1539 32),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3708⟩,⟨Z987,Z1773,(R u119 Z2833 119),Z3879⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4113,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1237,(R (R Z2033 u8 8) u48 48),(R (R Z3315 u96 96) u112 112)⟩,⟨Z609,(R Z1422 u96 96),Z2336,Z3524⟩,⟨(R u65 Z830 65),Z1576,Z2682,Z3750⟩,⟨Z1037,Z1839,(R u119 Z2853 119),(R (R Z4024 u48 48) u112 112)⟩⟩,⟨⟨⟨Z453,Z4131,Z453,Z453⟩,(R (R Z1320 u89 89) u122 122),(R u105 Z2112 105),Z3351⟩,⟨(R u6 Z651 6),(R (R Z1477 u89 89) u125 125),(R Z2381 u112 112),Z3579⟩,⟨(R (R Z897 u66 66) u114 114),(R u1 Z1644 1),(R (R Z2726 u55 55) u61 61),Z3792⟩,⟨(R u6 Z1074 6),Z1880,(R u119 Z2890 119),Z4043⟩⟩⟩,⟨⟨⟨⟨Z141,Z4066,Z141,Z141⟩,(R u71 Z1144 71),(R u70 Z1938 70),Z3158⟩,⟨⟨Z516,Z4162,Z516,Z516⟩,Z1378,(R Z2221 u123 123),Z3432⟩,⟨Z709,Z1516,(R Z2433 u112 112),Z3656⟩,⟨(R Z949 u67 67),(R (R Z1744 u66 66) u114 114),(R u50 Z2770 50),Z3860⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4086,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1202,(R u71 Z1988 71),(R (R (R (R Z3233 u55 55) u59 59) u61 61) u64 64)⟩,⟨Z575,(R u32 Z1394 32),(R (R Z2297 u41 41) u61 61),Z3500⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R u32 Z1544 32),Z2594,Z3715⟩,⟨Z999,(R Z1794 u67 67),(R u119 Z2837 119),Z3883⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),Z4118,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,Z1275,(R (R Z2059 u72 72) u112 112),Z3319⟩,⟨Z622,Z1428,Z2348,Z3555⟩,⟨(R u50 Z854 50),(R Z1582 u96 96),Z2692,Z3763⟩,⟨Z1045,Z1846,(R u119 Z2857 119),Z4029⟩⟩,⟨⟨⟨Z466,Z4138,Z466,Z466⟩,(R Z1344 u59 59),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3373⟩,⟨(R u70 Z668 70),(R u32 Z1482 32),Z2395,Z3596⟩,⟨Z903,(R u105 (R u65 Z1675 65) 105),(R u119 Z2742 119),Z3806⟩,⟨(R u70 Z1091 70),Z1892,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),Z4047⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4071,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u119 (R u71 Z1152 71) 119),(R u70 Z1946 70),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R Z524 u67 67),Z4166,(R Z524 u67 67),(R Z524 u67 67)⟩,(R u32 Z1382 32),Z2259,Z3439⟩,⟨(R u71 Z721 71),(R Z1528 u96 96),(R u57 (R u50 Z2497 50) 57),Z3668⟩,⟨Z954,Z1751,Z2783,Z3864⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4102,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1223 57),(R u71 Z1997 71),(R u119 Z3245 119)⟩,⟨Z580,Z1405,(R u105 Z2307 105),Z3509⟩,⟨(R u1 Z795 1),Z1549,(R u119 Z2626 119),Z3721⟩,⟨Z1003,Z1800,(R u119 Z2841 119),Z4015⟩⟩,⟨⟨⟨Z425,Z4122,Z425,Z425⟩,(R Z1293 u58 58),(R u121 (R u105 Z2096 105) 121),Z3327⟩,⟨(R Z631 u69 69),(R Z1451 u61 61),Z2363,Z3568⟩,⟨(R u50 Z863 50),(R u32 Z1589 32),(R Z2696 u114 114),Z3780⟩,⟨(R Z1054 u69 69),Z1850,(R (R (R Z2881 u52 52) u55 55) u64 64),Z4033⟩⟩,⟨⟨⟨Z474,(R (R Z4144 u48 48) u112 112),Z474,Z474⟩,Z1353,(R u105 Z2150 105),Z3380⟩,⟨(R u70 Z677 70),Z1488,Z2401,Z3615⟩,⟨Z916,Z1693,Z2755,Z3828⟩,⟨(R u70 Z1099 70),Z1905,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4052⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4075,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1163,(R u70 Z1951 70),Z3204⟩,⟨(R Z550 u44 44),(R u32 Z1386 32),Z2269,Z3465⟩,⟨(R u71 Z729 71),(R u32 Z1535 32),(R u50 Z2547 50),Z3691⟩,⟨(R Z976 u52 52),Z1763,Z2794,Z3874⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4108,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1231 57),(R u119 (R u71 Z2004 71) 119),Z3292⟩,⟨Z596,Z1415,(R Z2326 u125 125),Z3517⟩,⟨(R u1 Z806 1),Z1571,(R (R Z2644 u113 113) u123 123),Z3735⟩,⟨Z1022,(R (R Z1824 u44 44) u52 52),(R u119 Z2846 119),Z4020⟩⟩,⟨⟨⟨Z440,Z4127,Z440,Z440⟩,Z1312,(R u121 (R u105 Z2104 105) 121),Z3335⟩,⟨(R u6 Z644 6),Z1457,(R Z2376 u112 112),Z3574⟩,⟨Z876,(R (R u32 Z1611 32) u64 64),(R (R Z2721 u55 55) u61 61),Z3786⟩,⟨(R u6 Z1065 6),Z1866,(R u119 Z2886 119),Z4038⟩⟩,⟨⟨⟨Z484,Z4154,Z484,Z484⟩,(R (R Z1370 u89 89) u123 123),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3386⟩,⟨(R u7 Z691 7),(R u32 Z1494 32),Z2422,Z3632⟩,⟨Z926,(R u50 Z1705 50),(R u50 Z2760 50),Z3835⟩,⟨(R u7 Z1113 7),(R u6 Z1915 6),Z3096,Z4057⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
