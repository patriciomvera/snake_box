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
private def s2475943 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3342703) (lf 286739) (lf 286739)) (lf 129205167038635) (lf 129206509461699) (lf 925805)) (node (node (lf 663569) (lf 2031749) (lf 663569) (lf 663569)) (lf 29140480991253) (lf 5839151171) (lf 203416228479026)) (node (node (lf 7969822186296669536392) (lf 17046683665) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4094124085) (lf 121510733373595) (lf 3260687)) (node (node (lf 3422871587) (lf 119860189937736) (lf 3422871587) (lf 3422871587)) (lf 5167980613) (lf 876643) (lf 3350935))) (node (node (node (lf 172037) (lf 3375485) (lf 172037) (lf 172037)) (lf 90673421238059478307651620) (lf 14832738507) (lf 62129856929839)) (node (node (lf 1220629) (lf 13422362631) (lf 1220629) (lf 1220629)) (lf 105015642742935) (lf 14295802005) (lf 25502122044)) (node (node (lf 102265051635858) (lf 98967321215016) (lf 102265051635858) (lf 102265051635858)) (lf 103916399665309) (lf 123709890978005) (lf 3490077)) (node (node (lf 95119098552483) (lf 15034138710) (lf 95119098552483) (lf 95119098552483)) (lf 56630687899719) (lf 195720318058532) (lf 3457353))) (node (node (node (lf 40134926082057) (lf 1089543) (lf 40134926082057) (lf 40134926082057)) (lf 3154468903) (lf 7449731143) (lf 132507192090831)) (node (node (lf 6641530511650192507012) (lf 2031623) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11511025036863824265240) (lf 123709622509781) (lf 140203706269886)) (node (node (lf 12684861595) (lf 116560312827956) (lf 12684861595) (lf 12684861595)) (lf 69823216705567) (lf 69825364418591) (lf 3457321)) (node (node (lf 100616656707747) (lf 17047486590) (lf 100616656707747) (lf 100616656707747)) (lf 8486430125394151096454) (lf 136904835915977) (lf 3490133))) (node (node (node (lf 1417373) (lf 13422862408) (lf 1417373) (lf 1417373)) (lf 131953275011216) (lf 12396576851988690042896) (lf 1657386792661942320)) (node (node (lf 963853893275631750) (lf 14227767313) (lf 963853893275631750) (lf 963853893275631750)) (lf 33539064487979) (lf 136904298930329) (lf 3350935)) (node (node (lf 6375858207) (lf 128655075131446) (lf 6375858207) (lf 6375858207)) (lf 5033730115) (lf 1144036915530088654) (lf 3391797)) (node (lf 101716705222793) (lf 8560226109437932765320) (lf 13355929156955920744490) (lf 3424613)))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (lf 128655344099490) (lf 1053955576194228418) (lf 7584194605)) (node (node (lf 1712273) (lf 1105937) (lf 1712273) (lf 1712273)) (lf 11363446580124630417428) (lf 102157552558725185994768402) (lf 16644735156)) (node (node (lf 32437673631771) (lf 100065759117336) (lf 32437673631771) (lf 32437673631771)) (lf 33539064504349) (lf 999920078253801626) (lf 3227925)) (node (node (lf 11476967587) (lf 131954818023496) (lf 11476967587) (lf 11476967587)) (lf 117111478853827) (lf 6913024067) (lf 3522881))) (node (node (node (lf 1220741) (lf 3473789) (lf 1220741) (lf 1220741)) (lf 15906218155) (lf 14832738501) (lf 69826572574799)) (node (node (lf 46732801122323) (lf 14362001415) (lf 46732801122323) (lf 46732801122323)) (lf 104465886920854) (lf 1540282755446358086) (lf 2089087)) (node (node (lf 1946378261) (lf 116559507521576) (lf 1946378261) (lf 1946378261)) (lf 1564735) (lf 121510733455517) (lf 3277089)) (node (node (lf 810742502000967812) (lf 16644751446) (lf 810742502000967812) (lf 810742502000967812)) (lf 98531217785703672605851654) (lf 1612349146651181094) (lf 3195211))) (node (node (node (lf 7379454313395251101828) (lf 1187973) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449468967) (lf 14966989007) (lf 140203773485287)) (node (node (lf 30238650343447) (lf 10200743953) (lf 30238650343447) (lf 30238650343447)) (lf 101717107875993) (lf 123709622509769) (lf 141303956250849)) (node (node (lf 12684861589) (lf 126455917625396) (lf 12684861589) (lf 12684861589)) (lf 12819316918) (lf 123710025195727) (lf 3195179)) (node (node (lf 819747502366670982) (lf 139653412798566) (lf 819747502366670982) (lf 819747502366670982)) (lf 44535120453701) (lf 136905372803241) (lf 3424599))) (node (node (node (lf 253969) (lf 14362386518) (lf 253969) (lf 253969)) (lf 3557187619) (lf 132505178595529) (lf 132507057856721)) (node (node (lf 18143619768341) (lf 14630469649) (lf 18143619768341) (lf 18143619768341)) (lf 11584834534455803985946) (lf 52233044189259) (lf 3514795)) (node (node (lf 2214846489) (lf 109963645616186) (lf 2214846489) (lf 2214846489)) (lf 5570650179) (lf 141302345474265) (lf 3522869)) (node (lf 8560081976655523119240) (lf 1663051) (lf 130857723322538) (lf 3359079)))) (node (node (node (node (lf 1335431) (lf 3424627) (lf 1335431) (lf 1335431)) (lf 4094009387) (lf 5436448837) (lf 132507057873069)) (node (node (lf 5570207763) (lf 11274616839) (lf 5570207763) (lf 5570207763)) (lf 1499191) (lf 1531274456545771588) (lf 16712016089)) (node (node (lf 50031738740763) (lf 117657945423896) (lf 50031738740763) (lf 50031738740763)) (lf 4094074925) (lf 51133398294605) (lf 3375385)) (node (node (lf 29139809902627) (lf 119860995244116) (lf 29139809902627) (lf 29139809902627)) (lf 954873085387358340) (lf 7315677253) (lf 3424579))) (node (node (node (lf 73735) (lf 3383707) (lf 73735) (lf 73735)) (lf 12684992677) (lf 1695823) (lf 69826438324303)) (node (node (lf 46732801187861) (lf 1835015) (lf 46732801187861) (lf 46732801187861)) (lf 31339772813337) (lf 12617996332616565440534) (lf 210015244501054)) (node (node (lf 4093911069) (lf 126455112319016) (lf 4093911069) (lf 4093911069)) (lf 8523341883) (lf 1008927826794610844) (lf 3309861)) (node (node (lf 56627600613411) (lf 128657491050586) (lf 56627600613411) (lf 56627600613411)) (lf 118211393167559) (lf 130857454854342) (lf 3178833))) (node (node (node (lf 368669) (lf 11275378728) (lf 368669) (lf 368669)) (lf 62125695688745) (lf 16040714443) (lf 1144046262788374758)) (node (node (lf 47832447049751) (lf 12080021521) (lf 47832447049751) (lf 47832447049751)) (lf 136901614280873) (lf 119311441666201) (lf 141303889133792)) (node (node (lf 2214846491) (lf 139650057355316) (lf 2214846491) (lf 2214846491)) (lf 4228259873) (lf 140202833862863) (lf 3457325)) (node (node (lf 26940786663461) (lf 16644964464) (lf 26940786663461) (lf 26940786663461)) (lf 1477224663142137864) (lf 1117024664621465768) (lf 3359067))) (node (node (node (lf 9961593105864873607174) (lf 1835141) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3691405331) (lf 132506252353741) (lf 9445818464107210014896)) (node (node (lf 10330428900450345582600) (lf 15435874321) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 103916399583387) (lf 51133398212635) (lf 3195149)) (node (node (lf 88521156264080) (lf 15033909306) (lf 88521156264080) (lf 88521156264080)) (lf 13624729795) (lf 141302345375905) (lf 3473719)) (node (lf 1400875) (lf 12175256455500821782594) (lf 1941613) (lf 3506535)))) (node (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (lf 7315267629) (lf 7315497029) (lf 1957999)) (node (node (lf 10134659219) (lf 12214255623) (lf 10134659219) (lf 10134659219)) (lf 11437233557518980268054) (lf 1531274456545656852) (lf 141303956185273)) (node (node (lf 102814874558611) (lf 128653061865496) (lf 102814874558611) (lf 102814874558611)) (lf 499741) (lf 6241869853) (lf 3522841)) (node (node (lf 3020234789) (lf 131955623329876) (lf 3020234789) (lf 3020234789)) (lf 47833655337027) (lf 195720318304324) (lf 3227975))) (node (node (node (lf 1122439) (lf 3506559) (lf 1122439) (lf 1122439)) (lf 3288719403) (lf 7449747535) (lf 110620845065368920025317422)) (node (node (lf 99516071190675) (lf 15704342535) (lf 99516071190675) (lf 99516071190675)) (lf 3825639465) (lf 122060287959190) (lf 140754603065566)) (node (node (lf 6241624093) (lf 139649252048936) (lf 6241624093) (lf 6241624093)) (lf 8523341871) (lf 52232909938719) (lf 3309863)) (node (node (lf 56628540137507) (lf 15436873830) (lf 56628540137507) (lf 56628540137507)) (lf 127007486173379) (lf 130857387475110) (lf 3375445))) (node (node (node (lf 1417361) (lf 12214902838) (lf 1417361) (lf 1417361)) (lf 7583703081) (lf 8781650092566125297862) (lf 1974385)) (node (node (lf 118207768879251) (lf 12482723857) (lf 118207768879251) (lf 118207768879251)) (lf 1116994424628740264) (lf 123709622493337) (lf 3219847)) (node (node (lf 4228112411) (lf 117659958689846) (lf 4228112411) (lf 4228112411)) (lf 1441185969377509408) (lf 140202699579599) (lf 3162419)) (node (lf 10920724719606218129416) (lf 128107668906181) (lf 61030211084331) (lf 3342687))) (node (node (node (lf 1187857) (lf 15704563818) (lf 1187857) (lf 1187857)) (lf 1482805) (lf 6107603027) (lf 9445818463007429755056)) (node (node (lf 101715631349897) (lf 16107044881) (lf 101715631349897) (lf 101715631349897)) (lf 855787295844155546) (lf 12765561280206010400794) (lf 3326221)) (node (node (lf 2617548835) (lf 16644522042) (lf 2617548835) (lf 2617548835)) (lf 4899512387) (lf 9445746397716005126304) (lf 3359035)) (node (lf 10994520702001000833058) (lf 120410416455883) (lf 893035) (lf 3441003))))) (node (node (node (node (node (lf 548883) (lf 3375473) (lf 548883) (lf 548883)) (lf 129205167022243) (lf 129207314800843) (lf 7584194637)) (node (node (lf 1187977) (lf 17046683653) (lf 1187977) (lf 1187977)) (lf 33538930286629) (lf 5839151123) (lf 2040021)) (node (node (lf 7969822190145161576584) (lf 17046839422) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4094124077) (lf 122610245001371) (lf 3293455)) (node (node (lf 3422904355) (lf 15034024008) (lf 3422904355) (lf 3422904355)) (lf 5704851525) (lf 811075) (lf 3375425))) (node (node (node (lf 303109) (lf 3391869) (lf 303109) (lf 303109)) (lf 11879686315) (lf 15906480331) (lf 69826572574823)) (node (node (lf 15944596496403) (lf 13422878792) (lf 15944596496403) (lf 15944596496403)) (lf 104465954168998) (lf 990910679573102740) (lf 208914457788476)) (node (node (lf 119857237680274) (lf 100066832859176) (lf 119857237680274) (lf 119857237680274)) (lf 103916332548268) (lf 123709890977997) (lf 3522845)) (node (node (lf 99517145063587) (lf 126458199326806) (lf 99517145063587) (lf 99517145063587)) (lf 56630687883331) (lf 1892455) (lf 3490121))) (node (node (node (lf 110512261243017) (lf 1106053) (lf 110512261243017) (lf 110512261243017)) (lf 4228243499) (lf 7449862223) (lf 140203907735783)) (node (node (lf 7822230220957683957892) (lf 2031751) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 101717107974313) (lf 119311441764553) (lf 141304358969585)) (node (node (lf 14832345243) (lf 117659824472116) (lf 14832345243) (lf 14832345243)) (lf 69823216672815) (lf 12913148743045081579550) (lf 3506473)) (node (node (lf 127004935774371) (lf 128658296356966) (lf 127004935774371) (lf 127004935774371)) (lf 8486466157489772093574) (lf 136904835915945) (lf 3539285))) (node (node (node (lf 1679517) (lf 14227767301) (lf 1679517) (lf 1679517)) (lf 131953274978448) (lf 12396716465226540220432) (lf 1657386792527724592)) (node (node (lf 963870386017198214) (lf 14228267092) (lf 963870386017198214) (lf 963870386017198214)) (lf 34638576115755) (lf 136903761928345) (lf 3416479)) (node (node (lf 86441664369572614550798358) (lf 131953610063926) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 5570601027) (lf 123710025212121) (lf 3424565)) (node (lf 128105521225897) (lf 8560262138234951729288) (lf 13355938164155175485482) (lf 3457381)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (lf 1417261) (lf 1679437) (lf 893005)) (node (node (lf 1543675923) (lf 1187975) (lf 1543675923) (lf 1543675923)) (lf 11363464594523139899412) (lf 1744981) (lf 17249018089)) (node (node (lf 50029859676187) (lf 102264782405656) (lf 50029859676187) (lf 50029859676187)) (lf 4094124085) (lf 120960977551514) (lf 3277077)) (node (node (lf 11476983971) (lf 16644636744) (lf 11476983971) (lf 11476983971)) (lf 117111747289283) (lf 6913024035) (lf 3547567))) (node (node (node (lf 1351813) (lf 3506557) (lf 1351813) (lf 1351813)) (lf 11879686309) (lf 15906480325) (lf 69826572574767)) (node (node (lf 29139004497941) (lf 14362402902) (lf 29139004497941) (lf 29139004497941)) (lf 1515577) (lf 1540282755446358038) (lf 69826438225983)) (node (node (lf 4093878299) (lf 117659019165736) (lf 4093878299) (lf 4093878299)) (lf 4228341815) (lf 123709890928845) (lf 3178789)) (node (node (lf 810742502202318980) (lf 139652339056726) (lf 810742502202318980) (lf 810742502202318980)) (lf 113812943986883) (lf 1612345298024710182) (lf 3244363))) (node (node (node (lf 237585) (lf 10200743941) (lf 237585) (lf 237585)) (lf 7449600047) (lf 16040730831) (lf 131407411994831)) (node (node (lf 47830836387863) (lf 10201735192) (lf 47830836387863) (lf 47830836387863)) (lf 136901614297257) (lf 136904298930391) (lf 141304291852528)) (node (node (lf 14832345237) (lf 128654940913716) (lf 14832345237) (lf 14832345237)) (lf 17047216314) (lf 140202833862875) (lf 3244331)) (node (node (lf 1035920284480454790) (lf 131957099724906) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1477224663142154308) (lf 132506789159081) (lf 3473751))) (node (node (node (lf 385041) (lf 14630469637) (lf 385041) (lf 385041)) (lf 3557187603) (lf 132506252353743) (lf 141303419314385)) (node (node (lf 10330428900450345598996) (lf 14630920282) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11584825526706189451290) (lf 52233044189211) (lf 3547567)) (node (node (lf 2214830105) (lf 116560715481146) (lf 2214830105) (lf 2214830105)) (lf 97322144410151951708749891) (lf 141302345474257) (lf 3359031)) (node (lf 8560118005452542083208) (lf 58829979623499) (lf 1071986469458493610) (lf 3408231)))) (node (node (node (node (lf 1597575) (lf 3473779) (lf 1597575) (lf 1597575)) (lf 7315234859) (lf 6241787981) (lf 131957302051020)) (node (node (lf 1812127763) (lf 11275395112) (lf 1812127763) (lf 1812127763)) (lf 34638307680295) (lf 1531274456545771540) (lf 16712016057)) (node (node (lf 50031738707987) (lf 119856968712216) (lf 50031738707987) (lf 50031738707987)) (lf 4094074909) (lf 6241869909) (lf 3408153)) (node (node (lf 2751766563) (lf 15034122324) (lf 2751766563) (lf 2751766563)) (lf 954875284410613892) (lf 7315677221) (lf 3457347))) (node (node (node (lf 188423) (lf 3408255) (lf 188423) (lf 188423)) (lf 15906218149) (lf 5436465227) (lf 69826438324271)) (node (node (lf 83417800140907063963435012) (lf 1835143) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3825655849) (lf 122610110881943) (lf 141304358887647)) (node (node (lf 6241394717) (lf 128654135607336) (lf 6241394717) (lf 6241394717)) (lf 4228309039) (lf 1826911) (lf 3326245)) (node (node (lf 30239724216359) (lf 131956025983066) (lf 30239724216359) (lf 30239724216359)) (lf 127007486189767) (lf 130857454854310) (lf 3211601))) (node (node (node (lf 630829) (lf 12080021509) (lf 630829) (lf 630829)) (lf 7583703087) (lf 14966972615) (lf 1080995317913796814)) (node (node (lf 84022336846697872777953286) (lf 12080783412) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 136901614280857) (lf 136903762043033) (lf 3162371)) (node (node (lf 4228128799) (lf 102266795671606) (lf 4228128799) (lf 4228128799)) (lf 1441185969646010416) (lf 122610245099727) (lf 3178801)) (node (node (lf 10920724719606218145828) (lf 139654083887216) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 128106595147973) (lf 1117020816129196200) (lf 3391835))) (node (node (node (lf 1695889) (lf 15435874309) (lf 1695889) (lf 1695889)) (lf 3959840803) (lf 132506252353737) (lf 8892402629997261095088)) (node (node (lf 101715631349911) (lf 15436226662) (lf 101715631349911) (lf 101715631349911)) (lf 105015911211163) (lf 52232909905995) (lf 3244301)) (node (node (lf 123156108116112) (lf 126456320278586) (lf 123156108116112) (lf 123156108116112)) (lf 111063963566275) (lf 9445746397716005191888) (lf 3506487)) (node (lf 58827831877675) (lf 12175328513094859710530) (lf 7584194667) (lf 3539303)))) (node (node (node (node (lf 873787397950718084) (lf 3449251) (lf 873787397950718084) (lf 873787397950718084)) (lf 4094009381) (lf 7315628109) (lf 62129856929895)) (node (node (lf 10403094675) (lf 12214919222) (lf 10403094675) (lf 10403094675)) (lf 11437260579666835849238) (lf 14832836821) (lf 1153058409375531192)) (node (node (lf 120407060603027) (lf 131951596797976) (lf 120407060603027) (lf 120407060603027)) (lf 4094074925) (lf 6241820749) (lf 3162395)) (node (node (lf 3557105701) (lf 16644735060) (lf 3557105701) (lf 3557105701)) (lf 56629748359235) (lf 195720318304292) (lf 3342663))) (node (node (node (lf 1237127) (lf 3539327) (lf 1237127) (lf 1237127)) (lf 3288719399) (lf 5302214727) (lf 110621361574202983892762670)) (node (node (lf 117108257235091) (lf 15704580202) (lf 117108257235091) (lf 117108257235091)) (lf 3825639449) (lf 118761685827734) (lf 140754603065534)) (node (node (lf 85837127663781805736280084) (lf 100067638165556) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8523341855) (lf 69825364451407) (lf 3375401)) (node (node (lf 56628540203047) (lf 15705309290) (lf 56628540203047) (lf 56628540203047)) (lf 127008023044291) (lf 136905372803303) (lf 3391829))) (node (node (node (lf 1679505) (lf 12482723845) (lf 1679505) (lf 1679505)) (lf 91882494582086001678942224) (lf 1712209) (lf 1657386792662171728)) (node (node (lf 118209782161559) (lf 12483436602) (lf 118209782161559) (lf 118209782161559)) (lf 1116994424494424216) (lf 119311307448473) (lf 3227907)) (node (node (lf 6375596059) (lf 119858981978166) (lf 6375596059) (lf 6375596059)) (lf 1441184869865881632) (lf 1008928926708973774) (lf 3195187)) (node (lf 101716705222823) (lf 128106595131529) (lf 59930565173291) (lf 3514795))) (node (node (node (lf 139273) (lf 16107044869) (lf 139273) (lf 139273)) (lf 31339638579237) (lf 5704933443) (lf 811091)) (node (node (lf 6789122479188201341064) (lf 16107315312) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103366643761306) (lf 12765570287405265141786) (lf 3162383)) (node (node (lf 2885984291) (lf 139650460008506) (lf 2885984291) (lf 2885984291)) (lf 5167947843) (lf 9445746397715736690848) (lf 3391803)) (node (lf 10994736874783114616866) (lf 129206509478091) (lf 7315742797) (lf 3457387))))) (node (node (node (node (node (lf 548899) (lf 3408241) (lf 548899) (lf 548899)) (lf 102266125508770) (lf 129207314768067) (lf 7584194605)) (node (node (lf 1319057) (lf 17046741118) (lf 1319057) (lf 1319057)) (lf 11363464596172608782372) (lf 6107586627) (lf 2039989)) (node (node (lf 7969822190145161560200) (lf 92369177608216) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 499771) (lf 122060556427466) (lf 3326223)) (node (node (lf 6644129827) (lf 126457259802696) (lf 6644129827) (lf 6644129827)) (lf 5704884293) (lf 811043) (lf 3408193))) (node (node (node (lf 565253) (lf 3416479) (lf 565253) (lf 565253)) (lf 11611234469) (lf 14027432133) (lf 62129856897103)) (node (node (lf 29138736029715) (lf 14227767303) (lf 29138736029715) (lf 29138736029715)) (lf 104465954168982) (lf 1761367) (lf 208914457788476)) (node (node (lf 1286173) (lf 102265856147496) (lf 1286173) (lf 1286173)) (lf 103916332548252) (lf 123709890977949) (lf 3522847)) (node (node (lf 99517413531813) (lf 128657222615126) (lf 99517413531813) (lf 99517413531813)) (lf 56630687948871) (lf 61029808365607) (lf 3539273))) (node (node (node (lf 6198790635083801870468) (lf 1187845) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7449468971) (lf 14027448523) (lf 132507192058063)) (node (node (lf 1237015) (lf 17046683655) (lf 1237015) (lf 1237015)) (lf 101717107974297) (lf 136903762043093) (lf 141304358969569)) (node (node (lf 10805813397) (lf 119858847760436) (lf 10805813397) (lf 10805813397)) (lf 69823216672799) (lf 12913288357382577569822) (lf 3522857)) (node (node (lf 127005875314855) (lf 131956831289446) (lf 127005875314855) (lf 127005875314855)) (lf 8486466157489704943750) (lf 128108608430249) (lf 3359063))) (node (node (node (lf 1679533) (lf 14228168788) (lf 1679533) (lf 1679533)) (lf 3691421747) (lf 114912858317001) (lf 141303419363561)) (node (node (lf 963870385950048390) (lf 14362001425) (lf 963870385950048390) (lf 963870385950048390)) (lf 11584834534455804051498) (lf 1794139) (lf 3449251)) (node (node (lf 1318945) (lf 16644489270) (lf 1318945) (lf 1318945)) (lf 5033746499) (lf 141302345490653) (lf 3473717)) (node (lf 6789194545579406164104) (lf 8560262142083443769480) (lf 130307900137643) (lf 3506533)))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 1597573) (lf 1597573)) (lf 3288703019) (lf 5167996997) (lf 892973)) (node (node (lf 1812111379) (lf 10200743943) (lf 1812111379) (lf 1812111379)) (lf 11363464596172608667668) (lf 51132995624981) (lf 17249018073)) (node (node (lf 50029725442067) (lf 109961363914776) (lf 50029725442067) (lf 50029725442067)) (lf 4094124077) (lf 122060489179290) (lf 3227927)) (node (node (lf 93469629776035) (lf 139651399532616) (lf 93469629776035) (lf 93469629776035)) (lf 117111747322053) (lf 7181459523) (lf 3359043))) (node (node (node (lf 1613957) (lf 3539325) (lf 1613957) (lf 1613957)) (lf 12685025453) (lf 15906611405) (lf 69826438324327)) (node (node (lf 46731190542357) (lf 14630469639) (lf 46731190542357) (lf 46731190542357)) (lf 3825655861) (lf 1540278906820018198) (lf 210015244632158)) (node (node (lf 6241361947) (lf 119858042454056) (lf 6241361947) (lf 6241361947)) (lf 4228341807) (lf 123709890928797) (lf 3195173)) (node (node (lf 1368103) (lf 15034171482) (lf 1368103) (lf 1368103)) (lf 118210990497987) (lf 1612349146650951718) (lf 3293515))) (node (node (node (lf 368657) (lf 10201636888) (lf 368657) (lf 368657)) (lf 1450033) (lf 13893198023) (lf 140203773485263)) (node (node (lf 47832447000599) (lf 11274616849) (lf 47832447000599) (lf 47832447000599)) (lf 136901614297241) (lf 123709622509721) (lf 141304291852512)) (node (node (lf 14832607389) (lf 131953475846196) (lf 14832607389) (lf 14832607389)) (lf 17047216310) (lf 123710025162959) (lf 3260715)) (node (node (lf 1035927981128999046) (lf 16644915306) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 1477220814650114056) (lf 136904835670185) (lf 3490135))) (node (node (node (lf 647185) (lf 14630821978) (lf 647185) (lf 647185)) (lf 3959873587) (lf 123709085556937) (lf 141303419314353)) (node (node (lf 10330428896601853558792) (lf 1835025) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11584834533905444192282) (lf 51133398278219) (lf 3383707)) (node (node (lf 10625473221738958618640) (lf 117660227125306) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 13356277955) (lf 141302345474209) (lf 3408183)) (node (lf 8560118009301034123400) (lf 58829979639883) (lf 129758144315562) (lf 3424615)))) (node (node (node (node (lf 1335443) (lf 3506547) (lf 1335443) (lf 1335443)) (lf 3288703013) (lf 7315529805) (lf 131957302050988)) (node (node (lf 3422773267) (lf 12080021511) (lf 3422773267) (lf 3422773267)) (lf 11437260579666835947558) (lf 1531270608053633044) (lf 16711884985)) (node (node (lf 10404224882845128286226) (lf 15033630744) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 499765) (lf 51133398294557) (lf 3424537)) (node (node (lf 3557072931) (lf 126458065109076) (lf 3557072931) (lf 3557072931)) (lf 954875284611965060) (lf 6644342821) (lf 3195205))) (node (node (node (lf 319495) (lf 3441023) (lf 319495) (lf 319495)) (lf 15906349229) (lf 5436465223) (lf 69826438291535)) (node (node (lf 83418980732527781374738436) (lf 15435874311) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3825655833) (lf 122609976533143) (lf 141304358887615)) (node (node (lf 4093878293) (lf 131952670539816) (lf 4093878293) (lf 4093878293)) (lf 4228309023) (lf 52232909938767) (lf 3211559)) (node (node (lf 56628003282983) (lf 16644784218) (lf 56628003282983) (lf 56628003282983)) (lf 127008023060679) (lf 127558852591782) (lf 3342673))) (node (node (node (lf 9887797121271134814212) (lf 12080685108) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3288703017) (lf 16040714439) (lf 1144046262788374734)) (node (node (lf 84023517438318590189256710) (lf 12214255633) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 136901614182553) (lf 123709622493385) (lf 3187075)) (node (node (lf 6375612447) (lf 109963377180726) (lf 6375612447) (lf 6375612447)) (lf 1441185969646010400) (lf 140202699612375) (lf 3211569)) (node (node (lf 10920724715757726105608) (lf 17047683198) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 128107668906183) (lf 1117024664621220008) (lf 3277149))) (node (node (node (lf 1695879) (lf 15436128358) (lf 1695879) (lf 1695879)) (lf 3959840787) (lf 8855446076609906966672) (lf 9445818464107209818288)) (node (node (lf 101715094462601) (lf 15704342545) (lf 101715094462601) (lf 101715094462601)) (lf 104466222637226) (lf 12765570287955625001034) (lf 3260685)) (node (node (lf 123156108083344) (lf 128655343566906) (lf 123156108083344) (lf 123156108083344)) (lf 1613893) (lf 8302034753247350751392) (lf 3522871)) (node (lf 58827831894059) (lf 12175328519692063703115) (lf 7584194667) (lf 3359083)))) (node (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (lf 7315234853) (lf 14027432139) (lf 69826572574827)) (node (node (lf 10403111059) (lf 12482723847) (lf 10403111059) (lf 10403111059)) (lf 11437260579116744491030) (lf 14564368581) (lf 25502253148)) (node (node (lf 120409073885339) (lf 16644243480) (lf 120409073885339) (lf 120409073885339)) (lf 4094074909) (lf 6241820701) (lf 3195163)) (node (node (lf 3557138469) (lf 139652204838996) (lf 3557138469) (lf 3557138469)) (lf 47834058006599) (lf 195719646969892) (lf 3375433))) (node (node (node (lf 1368199) (lf 57349) (lf 1368199) (lf 1368199)) (lf 4228259887) (lf 6375989323) (lf 132507192090855)) (node (node (lf 99516339658901) (lf 16107044871) (lf 99516339658901) (lf 99516339658901)) (lf 31339638497305) (lf 999917878962077846) (lf 140754602934462)) (node (node (lf 10805813403) (lf 102266661453876) (lf 10805813403) (lf 10805813403)) (lf 69823216705591) (lf 69825364451359) (lf 3408169)) (node (node (lf 88858040197222780681601030) (lf 16107962480) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 127008023109831) (lf 132506789404873) (lf 3424597))) (node (node (node (lf 1286277) (lf 12483338298) (lf 1286277) (lf 1286277)) (lf 132503030833321) (lf 62127843434569) (lf 1657386792662171696)) (node (node (lf 118209782145171) (lf 13422362641) (lf 118209782145171) (lf 118209782145171)) (lf 1531963) (lf 136904298930377) (lf 3293443)) (node (node (lf 4228112407) (lf 15033876534) (lf 4228112407) (lf 4228112407)) (lf 1597507) (lf 1144037465621479630) (lf 3227955)) (node (lf 128104984289447) (lf 8560262142083443769540) (lf 13355938164705535475786) (lf 3375461))) (node (node (node (lf 270353) (lf 16107217008) (lf 270353) (lf 270353)) (lf 33538661834789) (lf 5704933395) (lf 811059)) (node (node (lf 7969714099905612644488) (lf 2031633) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 104466155389082) (lf 122610379350219) (lf 3211535)) (node (node (lf 3422855203) (lf 116561655005256) (lf 3422855203) (lf 3422855203)) (lf 5704818755) (lf 9445746396616225063072) (lf 3440955)) (node (lf 102815948431523) (lf 129207314784459) (lf 7315742765) (lf 3285391))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3441009) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128654404575394) (lf 981897982156300482) (lf 7584194637)) (node (node (lf 1450129) (lf 1187847) (lf 1450129) (lf 1450129)) (lf 11363464596172608782356) (lf 6107586579) (lf 1745077)) (node (node (lf 1269787) (lf 98966247473176) (lf 1269787) (lf 1269787)) (lf 33539064504365) (lf 122060556427418) (lf 3178773)) (node (node (lf 11208532131) (lf 128656283091016) (lf 11208532131) (lf 11208532131)) (lf 97926090784102505085681668) (lf 7181492323) (lf 3440961))) (node (node (node (lf 1122437) (lf 3441021) (lf 1122437) (lf 1122437)) (lf 12684992683) (lf 14832771277) (lf 62129856897071)) (node (node (lf 46730922074131) (lf 14228185172) (lf 46730922074131) (lf 46730922074131)) (lf 101167352037526) (lf 52232641470535) (lf 208914457788476)) (node (node (lf 2214830107) (lf 109962437656616) (lf 2214830107) (lf 2214830107)) (lf 103915929829532) (lf 121510733455565) (lf 3178785)) (node (node (lf 810740302977712260) (lf 131955757547606) (lf 810740302977712260) (lf 810740302977712260)) (lf 98530627489893313900199942) (lf 1612349146651181126) (lf 3162443))) (node (node (node (lf 7379382255801213173892) (lf 1089553) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4228243495) (lf 14027448519) (lf 140203907735759)) (node (node (lf 47830433718291) (lf 17046757502) (lf 47830433718291) (lf 47830433718291)) (lf 136901614297269) (lf 119311441764505) (lf 141304358904033)) (node (node (lf 14832378013) (lf 15033860148) (lf 14832378013) (lf 14832378013)) (lf 140200551866551) (lf 123710025195735) (lf 3162411)) (node (node (lf 127005875298467) (lf 16644882534) (lf 127005875298467) (lf 127005875298467)) (lf 1646665) (lf 136905372803273) (lf 3408215))) (node (node (node (lf 918828892453732484) (lf 14362001413) (lf 918828892453732484) (lf 918828892453732484)) (lf 3959857203) (lf 123709085573321) (lf 141303419347177)) (node (node (lf 1253401) (lf 14362484822) (lf 1253401) (lf 1253401)) (lf 11584834534455804051482) (lf 52233044189267) (lf 3482023)) (node (node (lf 2214846493) (lf 139650191573046) (lf 2214846493) (lf 2214846493)) (lf 5570617411) (lf 141302345490649) (lf 3506485)) (node (lf 8560118009301034123428) (lf 8560262142083443753096) (lf 130857723322570) (lf 3539301)))) (node (node (node (node (lf 1204359) (lf 3391859) (lf 1204359) (lf 1204359)) (lf 3020251173) (lf 6241755211) (lf 132507057873101)) (node (node (lf 3422724115) (lf 10201653272) (lf 3422724115) (lf 3422724115)) (lf 12685090997) (lf 46734814781461) (lf 17249018041)) (node (node (lf 50031738724379) (lf 116558433779736) (lf 50031738724379) (lf 50031738724379)) (lf 4094124061) (lf 1810525) (lf 3277079)) (node (node (lf 1351717) (lf 117661971955796) (lf 1351717) (lf 1351717)) (lf 918844288368394372) (lf 7181459491) (lf 3391811))) (node (node (node (lf 1105927) (lf 3359103) (lf 1105927) (lf 1105927)) (lf 15906250925) (lf 8707854109071898132676) (lf 61030076833839)) (node (node (lf 46732801155093) (lf 14630838362) (lf 46732801155093) (lf 46732801155093)) (lf 31339772813353) (lf 1540282755446259734) (lf 210015244632126)) (node (node (lf 2214830101) (lf 15033761832) (lf 2214830101) (lf 2214830101)) (lf 4228341791) (lf 995415378645057692) (lf 3227941)) (node (node (lf 30239321546787) (lf 126458467762266) (lf 30239321546787) (lf 30239321546787)) (lf 127007083520195) (lf 13208364209366475784230) (lf 3342667))) (node (node (node (lf 630801) (lf 11274616837) (lf 630801) (lf 630801)) (lf 3288719401) (lf 14966972619) (lf 140203773452495)) (node (node (lf 47832446984211) (lf 11275477032) (lf 47832446984211) (lf 47832446984211)) (lf 101716973658265) (lf 136903762043081) (lf 141304291786976)) (node (node (lf 8117414157133615939732) (lf 16644472884) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4228358193) (lf 140202833862871) (lf 3309867)) (node (node (lf 1384489) (lf 139653681234026) (lf 1384489) (lf 1384489)) (lf 1477224663142154248) (lf 1117024664621465800) (lf 3539287))) (node (node (node (lf 385055) (lf 1835013) (lf 385055) (lf 385055)) (lf 3691405347) (lf 132505178579145) (lf 9445818464107210014928)) (node (node (lf 10330428900450345598984) (lf 1835153) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 105016045559963) (lf 51133398278171) (lf 3178765)) (node (node (lf 123705863938201) (lf 119859250413626) (lf 123705863938201) (lf 123705863938201)) (lf 13624713411) (lf 141302345441441) (lf 3424567)) (node (lf 8560118009301034107016) (lf 58829979607107) (lf 130857655943338) (lf 3457383)))) (node (node (node (node (lf 1597587) (lf 3539315) (lf 1597587) (lf 1597587)) (lf 4094042157) (lf 6241755205) (lf 131957301805228)) (node (node (lf 5570256915) (lf 12080701492) (lf 5570256915) (lf 5570256915)) (lf 11437260579666835947542) (lf 12544200348022960848916) (lf 141303956185305)) (node (node (lf 10404368998033204142098) (lf 126454038577176) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 499757) (lf 6241869901) (lf 3490073)) (node (node (lf 29140078370853) (lf 128657088397396) (lf 29140078370853) (lf 29140078370853)) (lf 1630279) (lf 7315431461) (lf 3211591))) (node (node (node (lf 581639) (lf 3473791) (lf 581639) (lf 581639)) (lf 8707709976289488486564) (lf 6376005711) (lf 69826438291503)) (node (node (lf 83418980840616371454885892) (lf 15436144742) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 31339772715033) (lf 122060287959238) (lf 140203773386943)) (node (node (lf 6241361941) (lf 16644374568) (lf 6241361941) (lf 6241361941)) (lf 8523341879) (lf 69825364451415) (lf 3227943)) (node (node (lf 56628540153895) (lf 139652607492186) (lf 56628540153895) (lf 56628540153895)) (lf 118211393151171) (lf 1071984270166769830) (lf 3342675))) (node (node (node (lf 1286289) (lf 12214255621) (lf 1286289) (lf 1286289)) (lf 7583703085) (lf 16040845519) (lf 1144046262788341966)) (node (node (lf 100615582834835) (lf 12215001142) (lf 100615582834835) (lf 100615582834835)) (lf 833265998702641304) (lf 136904298930389) (lf 3195139)) (node (node (lf 2080595991) (lf 116560447045686) (lf 2080595991) (lf 2080595991)) (lf 1441185969645944864) (lf 140202699612367) (lf 3244337)) (node (lf 10920724719606218145800) (lf 128107132035269) (lf 1925227) (lf 3318163))) (node (node (node (lf 13825605766) (lf 15704342533) (lf 13825605766) (lf 13825605766)) (lf 92484965266054652776169490) (lf 5839167571) (lf 9445818464106941382832)) (node (node (lf 88520954912905) (lf 15704662122) (lf 88520954912905) (lf 88520954912905)) (lf 104466222637210) (lf 12765570287955625000986) (lf 3293453)) (node (node (lf 1335331) (lf 131953878499386) (lf 1335331) (lf 1335331)) (lf 46734143692867) (lf 9445746397716005191840) (lf 3178809)) (node (lf 58827831861283) (lf 113813212455107) (lf 62129722712109) (lf 3391851)))) (node (node (node (node (lf 73733) (lf 3219847) (lf 73733) (lf 73733)) (lf 7315365933) (lf 13758980293) (lf 62129856929871)) (node (node (lf 84672462880915) (lf 12483354682) (lf 84672462880915) (lf 84672462880915)) (lf 105015777091751) (lf 14832804037) (lf 25502253116)) (node (node (lf 120409073868947) (lf 139648178307096) (lf 120409073868947) (lf 120409073868947)) (lf 103916399665325) (lf 12839352759550854397980) (lf 3277083)) (node (node (lf 88253503491431971867082756) (lf 119861129461846) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 56630151028807) (lf 1603340847549022244) (lf 3408201))) (node (node (node (lf 1630343) (lf 1105925) (lf 1630343) (lf 1630343)) (lf 7449485359) (lf 6375989319) (lf 140203907735787)) (node (node (lf 117108525703317) (lf 16107233392) (lf 117108525703317) (lf 117108525703317)) (lf 3825541145) (lf 122060220711062) (lf 1153061708313116862)) (node (node (lf 10537361557) (lf 109963242962996) (lf 10537361557) (lf 10537361557)) (lf 69823216705583) (lf 69825364418639) (lf 3424553)) (node (node (lf 88859811084653856798556166) (lf 2031840) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 7896134315035445444742) (lf 132506789404841) (lf 3473749))) (node (node (node (lf 1417349) (lf 13422362629) (lf 1417349) (lf 1417349)) (lf 97318323159184) (lf 62127843418185) (lf 13577312605488510795824)) (node (node (lf 819738705199775878) (lf 13422960712) (lf 819738705199775878) (lf 819738705199775878)) (lf 34638710399027) (lf 123709622395033) (lf 3326211)) (node (node (lf 6375596055) (lf 126456051843126) (lf 6375596055) (lf 6375596055)) (lf 4765294659) (lf 1144037465621446862) (lf 3375413)) (node (lf 128105521160357) (lf 7969930299079227113608) (lf 13355938164705535475754) (lf 3391845))) (node (node (node (lf 401425) (lf 2031621) (lf 401425) (lf 401425)) (lf 33538661834773) (lf 6107619411) (lf 679987)) (node (node (lf 7969822190145161576596) (lf 2031761) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1548349) (lf 122610379350171) (lf 3244303)) (node (node (lf 2886000675) (lf 117661166649416) (lf 2886000675) (lf 2886000675)) (lf 46734412161093) (lf 843875) (lf 3522875)) (node (lf 129204227498147) (lf 120410416439491) (lf 7315742797) (lf 3309935))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12ea4ebc04303d5 0xdbc2f349d981b6 0x2776372882693b7 0x1bf403849df8d3a) (w 0x1b5c40f86fc93c3 0x6ec4f1c00700e2 0xffc1b949e58372 0x260a4f4c3ab13cf)) (q (w 0xed425b49eb8706 0x27be18a869e93db 0xcf435749f18c02 0x27d62ab850493e7) (w 0x20743d849f78806 0x20c43b549f98df6 0x1b4c40e86ee93f7 0x27fe00389fd80aa))) (q (q (w 0x280e0548a018162 0x1a502c4050bd9 0x186c2d446d38da6 0x15436c86f0940f) (w 0x19a504c6fd0de3 0x17a42f782350846 0x1c0ce89fc9417 0x283637687b893fb)) (q (w 0x283e37187bb0925 0x1b6405486d7000d 0x1b8c3b082869423 0x28564f589929427) (w 0x124c506ca0d0f89 0xa5a50bc0af0956 0x66c4974a19819a 0x287637387e29437)))) (q (q (q (w 0x1fba50fc11f0a0d 0x288e3b88a219016 0x289648a80af128d 0x74c3f488310e75) (w 0x28a630d89b8944f 0x1fd2515c6c30d71 0x28be4108a2d9062 0x16042fc89ef0bba)) (q (w 0x16042fc85dc9463 0x70c2e185b49467 0x16042f985de946b 0x28e610185ee946f) (w 0x7e251dc45500ed 0x3a414b4a3d8472 0x1e0c3b7828706aa 0x20d437686e50ebe))) (q (q (w 0x1a51fc265105e 0x1b6636c86d70b06 0x1672520c57f0b35 0x20c43f44a438706) (w 0x99c1858284948b 0x1c7c3fe874c948f 0x292616382a68e9b 0x1e62525c68510a5)) (q (w 0x206c41a47999032 0x169a527c7c9149b 0x29461d284a90886 0x16723d1c6e90f45) (w 0x841444a538fbe 0x1bb43bc4a558046 0x1cda52bc2e50ef3 0x15fc2ce47379032))))) (q (q (q (q (w 0x296e2aa84be94b3 0x20ba52ec60110f5 0x28743b24a5f9062 0x298e41287ba94c3) (w 0x1f04532c7db0ecd 0x1f8c40587be94cf 0x294a535c49514d3 0x1ba43e04a538dc6)) (q (w 0x29be16182a694db 0x141a3b4c6eb0ed1 0xb2c1534a718a42 0x1bb441786ae94e7) (w 0x13042a784b894eb 0x29e629984b894ef 0x1d7a53dc6e30fd5 0x132c4374a7d93f6))) (q (q (w 0x1bb439d81d494ff 0x188c43d4a818ed6 0xa9a541c6c90d5e 0x208c3504a85838a) (w 0x20944114a878dc6 0x154c201850c9513 0x1d7c418880c9517 0x1b9c3a04a8d8d02)) (q (w 0x2a3e18286a08e83 0x1252548c2c70549 0x940108a9388ee 0x1bb4401865c952b) (w 0x20bc3584a97905e 0x18a43564a998dda 0x12a422086ac9537 0x2a6654c875e953b)))) (q (q (q (w 0x1c7254fc6011481 0x45c37e871d903e 0x110c35746fd80e2 0x207438d4aa18d62) (w 0x1dac41887828e37 0x2a9631186ae9547 0x1c5a526ca4d0d5d 0x20943ef47178fb6)) (q (w 0x2a9e2a384b88fbf 0x1ab23b0c8250ec1 0x1d843c24aa98872 0x2ab615d8a4a9557) (w 0x12e425d845300ed 0x29ba557c845107e 0xed42d84a6f838a 0x2ace32786b89563))) (q (q (w 0xd1c17b4ab58ab2 0x2ae60e285b2956f 0x2aee2bf86230b51 0x169a55ec57f0b55) (w 0x2b063118abf8afe 0x1d8a561c9dd0f79 0x8c52c4ac593ba 0x1f742ce4ac7804a)) (q (w 0x1a82564c82f0dda 0x297c3ee4acb958a 0x1cfe40d873e959b 0x1d12567c6350d59) (w 0x180434e47458dd6 0x1ba43b3828c95a3 0x1252569c7c1062a 0x29fc5574ad58cfe)))))) (q (q (q (q (q (w 0x2abe563887294ff 0x219c53fc0c514fd 0x218c5698a9495af 0x214c01180210d06) (w 0x1ab2569cad70d0a 0xc2c1734ad7959a 0x2ab65568ad295b3 0x1b8603886e10e09)) (q (w 0x10dc55447058fb2 0x2b6e300869e9553 0xe842d34add860a 0x21fa570c58715bf) (w 0x16ec5574aad955a 0x2b8e52287dc955f 0x1f12572c4e110dd 0x28342544ae79062))) (q (q (w 0x1f2640d87c895d3 0x1ac2575ca4f0951 0x2b342cf4aed866e 0x2bc641389f095df) (w 0x29765578a5d0b41 0x2972557c63f1455 0x21fa52ec0250046 0x292c43f4ad395a6)) (q (w 0x2bce52f88209497 0x21ec44189f11506 0x21cc43786c90d8a 0xa941538329038a) (w 0xab415c8857109e 0x1a72541c2ab018a 0x2a0c5254af595e6 0x212a525cad310fe)))) (q (q (q (w 0xaac34d8aad15ca 0x29fc54a88669507 0x218c3f186e70f7e 0x292c541868314ba) (w 0x1672525c87f15a6 0x1b9e3df86e70fc6 0x1aba52ec1ad0b65 0x17e443b4a7f866e)) (q (w 0x2ab632285b09507 0x1ab23d0c80b0f41 0x19ec5214ad38c32 0x2bde1d985b095cb) (w 0x1a0257cc4df0af5 0x1fd440685dd09e6 0x13ce35288210dda 0x1fd622884450ced))) (q (q (w 0x239c47784cb0af5 0xe4a57dc0850112 0x13744d04afd8852 0x132c4bf4aff899e) (w 0x2ab257fcaff1306 0x7140f64aad877a 0xc9403083229603 0xdbc20f83928647)) (q (w 0x1e9e40e87a6864b 0x27fa581ca610b35 0x43c08983ef07d6 0x7cc0fb84f709ea) (w 0x16645348490960b 0x277c3f04a698706 0xe0c584c599160f 0x2c3605782869617))))) (q (q (q (q (w 0x124a587c3150d41 0x1a72588c82b14da 0xe842544b138bf2 0x1b4e36a86d2962b) (w 0x1b56371882313dd 0x2bc58bca6b0b31 0x16042fc838308ee 0x234c47388df1196)) (q (w 0x132c26e84e111c6 0x23dc47f86830d0a 0x2c6e1c185989633 0x11dc58ec0af0925) (w 0x2c6658c88ee963f 0x152590c5330af1 0xc041aa46ef8dde 0x2a4e0578a929647))) (q (q (w 0xa5a592c0ab050d 0x3342564b2784ca 0x85610a83529653 0x1b5a504ca0900e1) (w 0x17cc2cc46d7903e 0x29343b74b2b8b02 0x2cbe2fc869e965b 0x1c463b588310e21)) (q (w 0x16042fd83850b31 0x1dae0db85aa8bf7 0x334598c32b052d 0xde41cc83cc9667) (w 0x2cde1c08598966b 0x7ba59cc62d0b51 0x2cee04380830596 0x19724eec9dd0fc1)))) (q (q (q (w 0x27745974b3d83a2 0x1b943f0859a967f 0x18b42d34b41904e 0x1bae37587889687) (w 0x29aa3c4c83b06aa 0x14325a2cb1b0706 0x16042cd4b478812 0x2d2e0e385b49693)) (q (w 0x124a5a6c1c70b71 0x186435c4b4f88ee 0xa9419486b096a3 0x18743564b5391ae) (w 0x2d5e573875e96ab 0x21c04182cb1601 0x2d6e23b849096b3 0x12425aec6190ce5))) (q (q (w 0x96432e4b5f8706 0xa1a5b1c8cf16c3 0x3342554b5796ae 0x2d9e34288fe96cb) (w 0x1aec17e8649040d 0xcac479890311b6 0xa5c0db8329066e 0x12aa5b4c0590532)) (q (w 0x2da43b986e90f9a 0x41415582d5119e 0x99400a8099013a 0x20c44588d701ca) (w 0x238c4738477010a 0x30c0824b69818a 0x21245b480d7059a 0x234c042808300ae))))))) (q (q (q (q (q (q (w 0x2da450b88ca96d3 0x234c06288e708ee 0x143c299856516ce 0x285e47788ff11c6) (w 0xa325b4c19b14b1 0x2db618a8b6b8336 0x2d9446b82cb119e 0x1bb437487c50ece)) (q (w 0x2bc5a787b90f82 0x1a1446982ab08ee 0x2ba65748b4e96df 0x1d9c37487c1169d) (w 0x238c473819b0512 0x28446b88cf04ca 0x232c07e82cd05aa 0xaac34288d316de))) (q (q (w 0x14cc28780850106 0x1ba650b88e711c6 0x1f144178b6516a5 0x2d3c48187b90dda) (w 0x14c429780af0a96 0x16c02b868511a6 0x232c23b85330a1e 0x285c04286e90206)) (q (w 0x23fc47388e30106 0x283424845638ac6 0x11dc1d083830952 0x1f1c412880e8dd3) (w 0x1bb440686808f8b 0x23ba50bc265101b 0x1f6c3b945638ac6 0x6e42d44b538f9a)))) (q (q (q (w 0x151c2974b6f8afe 0x158c02d80570a62 0x1bb44178aec8ac7 0xa145308a4296e3) (w 0x206c3f64b738336 0x1dba5bbc83516eb 0x2de641a876f9036 0x16a253dca7b101d)) (q (w 0x2bc1444b7b836e 0x170426783e496fb 0x2dfe0448083076a 0x2d7e37187bb16bd) (w 0x1fb437288350d59 0x2e0e0cd8a409703 0x169a5c2c2650509 0xa125c3c61b0b0e))) (q (q (w 0xb340814b898336 0x2e2e042808301b6 0x1ab22b1c6830ac5 0x2bcc3504b8d95e6) (w 0x2e4632b85e6971f 0x200a5c9c60111f5 0x2e5e4178b959062 0x1da41424b998cb6)) (q (w 0x2e6e350819b105a 0x23fa5ceca451041 0x208c34e4b9f8d06 0x208434e4ba18dc6) (w 0x2c3a376c7e90dda 0x1a82371c6e31046 0x18043534ba38616 0x2e225d3c50f174b))))) (q (q (q (q (w 0xa12372c6e50ec6 0x158c47f4ba99596 0x2eae51785de8ac7 0x2d1e00b811f168d) (w 0x19d25d6c5f50d39 0x1fbc2d34baf8c32 0x12a43e587ef9016 0x1bfc0384bb18742)) (q (w 0x2ece57586ac8dff 0x2d225dac6230742 0xe8455f4bb78be6 0x2ee619886ae957f) (w 0x1f063e08a65050d 0x179a532c80b1011 0x1040ea4bbb8c32 0x2efe0e185b2977b))) (q (q (w 0x14ba5e0ca210f95 0x14be02b805b173e 0x12625e1c3290d5d 0x18642f44bc58706) (w 0x15fc3008b1a978f 0x2f2632486b89637 0x1dd25e5c6010cb5 0x1dbc14b47758f16)) (q (w 0x14844774bcd904e 0x18043768ac0979f 0x2b0634185308ddb 0x2f4647f805700b6) (w 0x2db40c78b3b119d 0x209c40d8763051a 0xc5405782bb161e 0x232c345868511a6)))) (q (q (q (w 0x132c57d88e31716 0x158c2878bd10a42 0x2bee47388ff0a5e 0x99458782ad1799) (w 0x2db634288d29677 0x1b1448183371676 0x16c28785310af6 0x235c044808500ae)) (q (w 0x23fc25c80c515f6 0xa5a57dc56311ce 0x2bea5c5c3551546 0x2cea57dc52f179e) (w 0x132c2984bd1866e 0x239c02b805b098a 0x20da57dcafb11fe 0x206c38a47ef8fde))) (q (q (w 0x1f6c41c86ac8e2b 0x206c3f048398f9a 0x2f565a0869c97a7 0xcdc46b8b5916c5) (w 0x1874404882f0d5e 0x2084481880b1062 0x14c434e86c51052 0x16c02b850f0916)) (q (w 0x202647b88fb0bea 0x2024417cbcf11c5 0x15ec56048098a5e 0x224042805700b6) (w 0x1b244774ac18ac6 0x202658c8ac11012 0x1f842cc8383105d 0x143c34e88271036)))))) (q (q (q (q (q (w 0x237c2f985810a5e 0x20242dd85c111f6 0x2e84402480991ee 0x277c3de482f8cb6) (w 0xe0c4efc49111ef 0x238c5b1c4771583 0x237c30088ef0a42 0x143c2dd85c111f6)) (q (w 0x19da5ebc52f15f6 0x10142f386170d92 0x1ef25ecc5b1077e 0x180456047bd9036) (w 0x2f6431e88fb1583 0x1cc02d850f078e 0x22404380591116 0x238c23b8bd7094a))) (q (q (w 0x2bec404852f0a42 0xf9c1d7839280b3 0x16446f84dd07ca 0x20c424805b0a42) (w 0x23bc5eb852f0112 0x143c1d086ec80b3 0x23cc48188fb15f6 0x1f842cc480980b2)) (q (w 0xf7c3f0c81b06ea 0x1bb434e8397104e 0x202446f857f0c02 0x1b14364890311f6) (w 0x224041850f0ad2 0x19da376c05911e6 0x10447d88cf0b92 0x169c1e68b1b0c32)))) (q (q (q (w 0x202c3f4879f0fc6 0x1eec3df8831104a 0x15fc1c184910f72 0x237c1d08089010e) (w 0x15ec27084dd1196 0x238c29884770dda 0x21402b805b0a1e 0x16447985630112)) (q (w 0x143c547405995f6 0x1bb612c866280b7 0x1662978bcf00b1 0xaa2297cbc10951) (w 0x31425647bb868e 0x1b9e37384908fc7 0x1c3a404c2670509 0x1c406987010ffa))) (q (q (w 0x1c3e1cb87e281a7 0x12a23f1c6d10d71 0x16623e2c6810f8a 0x1022445c5a715c6) (w 0x29841424bcf86de 0x1bee40e86fa97af 0xe843408a7b0b4d 0x16044e14a7b84ce)) (q (w 0x230c03b4bd98afe 0x66c5eb8b8297b7 0x254a5eec2ad17af 0x1b9a5efc26704ca) (w 0x2f8e0cd8be18706 0x1a025f2c03d00ed 0xcac14a480f901e 0x29a25f3c2b304da))))) (q (q (q (q (w 0xc144ba4a698afe 0x111c22a867297d3 0xcc41a94beb877e 0x29343f64bed84b2) (w 0x19f43f786ae8fdb 0x2fbe5cc89f2949b 0xd145f8c5410d61 0x2fd60e382a897e7)) (q (w 0x2fde136833d05cd 0x18525fcc1c50545 0x282a309c61300ca 0x185617e82f50282) (w 0x197434f8a891009 0x2fee2bf85a89417 0x1a6a5fec47f1321 0x2e543f44bff8b9a))) (q (q (w 0x2e563008a0a8fd3 0x30061ba845b07bd 0xbd2601c5550d81 0x27e40384c058406) (w 0x301e31686ac93f3 0x30262e684cf0d35 0x1a7a605c6490d81 0x1a7a606c8251046)) (q (w 0x3344874c0f95e6 0x304e0c582f49823 0x30a0c4c1890351 0x1a6a60ac09b027e) (w 0x1e5260bc5cd09c6 0x1b5c0034795903e 0x30662fa869e8daf 0x208e412882315b5)))) (q (q (q (w 0x1bde02a87d70ded 0x306e12582490529 0x1af260ec31d0d41 0x14cc35e4c1f8a9e) (w 0x308e2a586bc9843 0x1c2612c3fb0bcd 0x80417a46fb8df6 0x183c3088066984f)) (q (w 0x1fde41287f69853 0x1d8a615c5371321 0x30b614287639036 0x4122f2c5e50a15) (w 0x202c3fd4c2f8086 0x30c61588a188ff7 0x179a619c04307c9 0x196a61ac4030c96))) (q (q (w 0x112c33c4c378792 0x112433b4c398ce2 0x100c2f34c3b88ae 0x30fe5cb86ae987b) (w 0x1412620c3bd0b71 0x1941934c438806 0x311e0a68531188b 0xc92624c22304c1)) (q (w 0x107c5e74325805a 0x30560148c14979f 0x6a20d3c02b034d 0xb41ca41a98056) (w 0xe3e016838e872b 0x72a1c9c02d0725 0x2140b941cb807a 0x6ae01581aa82e7)))))))) (q (q (q (q (q (q (q (w 0x392130c08704c1 0xf40e440e58076 0x73601e81cc8393 0x382071c03b01c5) (w 0xec06f40e18076 0x28ee01f8a3a81bf 0x11a106c20d1479 0xe402240478072)) (q (w 0x5d60428174808b 0x98a0b8c08502e1 0x21c12f4263810e 0x30e01480c284bf) (w 0x11d2060c0290181 0xe402444758112 0xe4601683908093 0xf0a1e0c03f0781))) (q (q (w 0xfc1df43c3807e 0xf1601f83c4877f 0x2d6251ec02d15f9 0x21c6244afd8b86) (w 0x626112818896b3 0x118a059c0210165 0x20423042258102 0xe1e012838688c3)) (q (w 0xe9a1d4c0370751 0xd40de43a7806e 0x6fe01a81be837b 0x2da0cfc023033d) (w 0x8405a40b78042 0x5b603e816c816b 0x35212dc07f04b5 0xb5460b40d58066)))) (q (q (q (w 0x305e30d8ae088c7 0x27925f5c03f17d5 0x15fc44549e5806a 0x28fe1588a3e9117) (w 0x1a36dc6db000d 0x1b7c00346dd8dba 0x1b7e37a8054800f 0x152379c6f300a9)) (q (w 0x1c0403840558df2 0x1c638180708deb 0x4ea37cc7210275 0x1c940b1413b8e46) (w 0x8863a8822082c7 0x9da380c75d04ed 0x1d6c13b47038eb2 0x1c863c6836a84ef))) (q (q (w 0xdaa391c79106d5 0x1e4c1b547258f1e 0x12263db848886d7 0x1a023a8c8130d01) (w 0x205434047599022 0x1a0640b86808eb7 0xdaa110c80b0441 0x1f6c3e6436b9016)) (q (w 0x1be63ed86f88ebb 0x1dfa38cc78b0e31 0x1e2c09d477f8f16 0x58e3c581628277) (w 0x1c823c5c8310fa1 0x20943bd47219062 0x1e3641287d28ef7 0x203a392c8250e49))))) (q (q (q (q (w 0x206c391478f904a 0x1d6640d87588e47 0x1c0a3a3c81d0e8d 0x207c3964703903a) (w 0x1d2640f87488e5b 0x9da3c8c81f0f51 0x20643844277903e 0x1c3640c870c8e13)) (q (w 0x1b6a397c8190e5d 0x206438046db9032 0x1b7e3fe86de8e03 0x1eb237ac7fd0de9) (w 0x1f5c36e47938fae 0x1c63eb80708dbb 0x1a399c7810e65 0x1e0402a40078f02))) (q (q (w 0xee01d801a80ab 0x6a03ac0750035 0xbc00d4781907e 0xe601c801a805f) (w 0x6a01ec03d0035 0x222400d403f807e 0x1eb6457801a8f53 0x6a3dbc89f0035)) (q (w 0x22dc00d47cd9126 0x1f4e447801a8fa3 0x6a3ebc8970035 0x22ec00d47db9146) (w 0x202e463801a8ffb 0x6a407c8c30035 0x226c00d48119166 0x2056453801a9027)))) (q (q (q (w 0x6a40bc8ab0035 0x3c03b401b917e 0x460088076801f 0x1da009c01300ed) (w 0x9c02340779086 0x1160138044808f 0x622024c0270091 0x743c041898056)) (q (w 0xbe420802e8f03 0x1ea201cc0270071 0x212403b47a9908e 0x1eb643687ac80ef) (w 0x1f323dbc85d0f6d 0x21d43e847cd90a2 0x1f4e42687d28fa3 0x1f6a3ebc8550fad))) (q (q (w 0x21e43fe47db90c2 0x202e442880a8ffb 0x2042407c881101d 0x2164409481190e2) (w 0x205643288149027 0x6a40bc869102d 0x664520401b90fa 0x206e55183529033)) (q (w 0xcac15981b7052a 0x8a42f7481d84da 0x10141b9481f8bce 0xcac1598352904b) (w 0x99c15c8b889063 0x210e0cd8a46907f 0x185a424c2cd1275 0x16e2436c5e7103e)))))) (q (q (q (q (q (w 0x48243cc03f007a 0x2b1434f488980c6 0xc2c3008843111f 0xdbc1c5886c9127) (w 0x225e11185e88717 0x256a44dc0dd0549 0x253a44fc913019a 0x228e49b89791126)) (q (w 0x229e15f82b31211 0x229c49182b51209 0x1260418048914f 0x179a455ca291375) (w 0x157a457c6650cce 0xcf435848b380ea 0x18042fc89ca916f 0x22fe2c085989177))) (q (q (w 0x2bb44a948c38ffa 0x28a62fc8598918f 0x22fc4e74b8997b2 0x312e30d85dc9893) (w 0x3124626c5f9139d 0x313e19886b09893 0x161c59c48c7918e 0x242c45b89089673)) (q (w 0xfc01d84ba98a3 0x17bc40f820498a7 0x30a42f34c55889e 0x80c61485e898af) (w 0x316e2fc896098b3 0xd4a30ac2030c29 0xf9262ec32b060a 0xa5262fc44908a6)))) (q (q (q (w 0x14dc4d04c6184da 0x20fa631c9c1135a 0x1c744f0483f8602 0xcc454c883e98cb) (w 0x319e2bf89a29533 0x12423d5c6db0f55 0x1c3cd4c69870a 0x31ae01b843b0752)) (q (w 0x99c3408769107d 0x31be3c7883298db 0x20cc6274c71916e 0x1c3638686fe98e7) (w 0x45263ac5fd0441 0x2c142ef4c6598ca 0x1e3a582c78b145a 0x1d7c41f4c7784ce))) (q (q (w 0x207612c881c98f3 0x4c00780110f59 0xcac4b348eb91d6 0x31f608989fe98f7) (w 0xc0c12a81f318e9 0xcfc5044c758332 0x11541df4c7f8682 0x320e19e82969903)) (q (w 0x1bba642c6eb1075 0x4444f14c878f4e 0x2ce2644c487090a 0x65c1424c8b836e) (w 0xa92183c307032f 0x6c44f14c8d81b6 0x36c25c4c8f836a 0x2822263c4c71923))))) (q (q (q (q (w 0x1b6a649c8f1116a 0x2bc4824c95890e 0x11ec23e86d2992f 0xe0c3de84909933) (w 0x29f653e883e9937 0xa2433d848f0b39 0xc1e1338306993b 0x327e4dc86231379)) (q (w 0x16c2650c61d13e5 0x113c5e74ca38c7a 0x329e0cd85a0994b 0xf2654c04107a1) (w 0x1d62655c013001e 0x11dc2554cad88ee 0x7fe0ff85e8995f 0x1d62555caab050d))) (q (q (w 0x2f122c6c47b0b1a 0x1d340fd4cb1815e 0xe0c2d0474d822e 0x32d605484949967) (w 0x35265bc58d03f5 0x35614b8c1b0e1a 0x1c361c18ae50921 0x2732572c1070a0d)) (q (w 0x1fc0ec4cb98b02 0xe0c24a41d980f6 0x32f630e89cc9977 0x29e265fc4771355) (w 0x20cc14b86b1018a 0x62c1024a798eda 0x26f430e89ba9983 0x2d3c20b84949987)))) (q (q (q (w 0x45c2a180af0906 0x1bbc38e87d902da 0x1bec4f086e10e4e 0x914221812704aa) (w 0x1ac41aa835302b6 0x1e1417382e50d5e 0x1d843bc8a5f14da 0xcc4133875f0ece)) (q (w 0x26ea38ec2b90602 0x1c7441f47278c5a 0x23b443788b109ca 0x1b6238ec9c1125e) (w 0x16f455846d98b0a 0x331e1c183cc998b 0x2532664c0ad01e1 0x252a665c94b0c3a))) (q (q (w 0x1d8c4214ccd8b02 0x14fc5758ace999f 0x334622084a895d7 0x2dca54ec53f1539) (w 0x170434d4cd38afe 0x28843a84cd589c6 0x11f4054849299af 0x336e2698c9099b3)) (q (w 0x1d7a66ec0b10515 0x295e183821314ae 0x1df266fc0a90515 0xc2c12282e5199e) (w 0x1c7c08b4ccf84ce 0x1d9c38b80ec99c3 0x339606d810099c7 0x271a2edc5db03f5))))))) (q (q (q (q (q (q (w 0x277434f4ce78c5a 0x295e1338a5699d3 0x1f32675c011101d 0x1b7c3ea4ced8022) (w 0x1d8c3be4cef8a3e 0x4b409b82e7050e 0x1a7c20d8a5719de 0x33c6133830b1746)) (q (w 0x234667815b0df9 0x1abc3588aa10252 0x1de452f828705ce 0x33c441388210ec6) (w 0x21bc45882670616 0x24bc19882b911da 0x1bf64e0871d09ca 0x2e8a38ecaf30d61))) (q (q (w 0x20b417386b109d6 0x1d7c3b4877914be 0xc2c4d683311086 0xae449786fd04ce) (w 0x1bc237ec9c1125e 0x1f5a667c9e10c16 0x234c00780130022 0x33ce306869e99e3)) (q (w 0x9b46414cf5861a 0x206630688189907 0xd061a0833f13c1 0xc3434f821305c9) (w 0x1bf637e894699ef 0x2c9613383091649 0x1e1267cc41b0de1 0x26c0604cfb8ef6)))) (q (q (q (w 0x1bd439440c1827e 0x33f630e89bc8e53 0xe3a67fc33d1431 0x2ac2680c36d07a6) (w 0x11dc2544d038b82 0x341e1858ada9a0b 0x29e2684cae70f39 0x1fbc5674d0b9512)) (q (w 0xa1a3f7c635073e 0x208c4194ac5958a 0x1b62686c30b1047 0x1ac266fc19b19be) (w 0xa1a411c30b1046 0x6142ed4d0f8ec6 0x5b6394816c830b 0xf2a2edc4790921))) (q (q (w 0x107c1c747299a12 0x6c42d44d0986de 0x6dc6304d118b16 0x8fc12481d69a27) (w 0x180459e8a409a2b 0x182434f4b3d9576 0xc3c3504d17861a 0x169c33d84a89a33)) (q (w 0x347626489ec9a37 0xc26133830919b9 0x44c087851113fd 0x1ed2089c4fb09ea) (w 0x3376230851180aa 0x1aba68fc5870f1d 0xcc2564d218c3a 0x2242bd4d23806e))))) (q (q (q (q (w 0x158c2be4d25810a 0x158e69280850112 0x2caa0ecc19b03b1 0x18ac3574d258706) (w 0x1fc330433f867e 0x28743a84d278102 0x34ae22d857a9a53 0x2cae5958acd16a9)) (q (w 0x270a655c54d1955 0x34b63568b550c46 0x2eda697ca670929 0x11341df4bb78336) (w 0x1c142a14d3186e2 0x1c160578cba8a87 0x32ee3b28a1d176d 0x2c32699c041198d))) (q (q (w 0x94c1a94b0d8576 0x34de536875a9a6b 0x13d269cc77f1059 0x1aba69dc8210f16) (w 0x228a2ecc2e50bb2 0x2842451c9d105ba 0xcfa508c58d0b1e 0x1bc43bf89e11076)) (q (w 0x13ac28b851905ce 0xc2c1338ba31a2e 0x228a69ec53d0a76 0x14fc4d448a38572) (w 0x2954671884a9a7f 0x7e010801f1496 0x1762525c6831331 0x27822ecc77d106a)))) (q (q (q (w 0x1abc550815b048a 0x1de452f82e505ce 0x295c37888430ebe 0x2e8c34f851b0a3a) (w 0x32da52ac30b04ce 0x1bfc03886db0e9e 0x644054815b048a 0xb9417386af1542)) (q (w 0x297c5238287060e 0x209c41087630ef2 0xae4185826714aa 0x23e443d88bd1496) (w 0x12b2183ca990662 0x4b46774a558f92 0x34f4173860714af 0x1dec5d1869f1a2e))) (q (q (w 0x32de18582671512 0x224a66fccdf13c1 0x29d44104ce38572 0x228c671830694eb) (w 0x18a41ce8bb2860f 0x5ec10781fa9147 0x34f615d80b49767 0x291c145808d0252)) (q (w 0x1c4385874f1766 0xb94173815b0dea 0x209c41087630ef2 0x1abc550861d1a0e) (w 0x208c65b8833067e 0x213c466830b04ce 0x1b643ac48239122 0xc24054811708f2)))))) (q (q (q (q (q (w 0x1c7c3a78bb30516 0x56c37a807113c2 0x1d8c3bc82e505ce 0x187468388271042) (w 0x1ac419f86af1542 0xc2c13388231a1a 0xcc4448884f119a 0x13da184c307126a)) (q (w 0x14ec356482388f2 0x343631e85b2996f 0xea6a0c53b159d 0x281a6a1c0110026) (w 0xde44ff4a078b0e 0x166c2ce860b0c1a 0x2ac052867d04d2 0x1d8c5e9828d050a))) (q (q (w 0xa1a6a2c3150576 0x7aa6a3c0a504d6 0xa626a4c1c50596 0x27826a5c297048e) (w 0x1b026a6c43f02c2 0x124a6a7c5590c9e 0xc2c289828714ce 0x2aec3f4865c94cf)) (q (w 0x188c3008247047a 0x4e410b86f09aa3 0x1a7434f8d511a9a 0x287452f88290d5e) (w 0x117c1e485990fba 0x15fc300865b0cba 0x12da1e4c0370c46 0x2f4c58d88e10982)))) (q (q (q (w 0x349c47688e5100e 0x35363788d4c9aa7 0x86c1c081391aa2 0x2b1c34e869f0d5e) (w 0x2a2452f8a410b32 0x201c402880317a6 0xdc311857f0c02 0x1abc1a7869e9aab)) (q (w 0x1f7450e8a5f1052 0x355432e83c9158e 0x14cc6a986230c02 0xf261d083970c46) (w 0x2f4c5328c370b31 0xf243568835106e 0xf26311857f0c02 0x1bdc39889ef033d))) (q (q (w 0x86c0bc84170272 0x2cf434e869f1a4e 0x29042cc8ac71576 0x2f4c5ba8a8914ca) (w 0x180441a8833106e 0x118259ec6230afe 0x118261bc43f0822 0x2874414869d0826)) (q (w 0x1bec3d88c370b32 0x15fc3008d270cb6 0xdc3578d5102c2 0x2cf4356843f0792) (w 0xdc6a64c378c46 0x234416382a29a9b 0x23f4149827d11aa 0xe1c23e82938eb2))))) (q (q (q (q (w 0x5e419487950dae 0xa4a1c3c417035a 0xe1c3cb83a7094e 0x105c09c821b1a9a) (w 0x1a7434f835f035a 0x29042cc8ac71576 0x20145e98b751512 0xf2421f8c37100e)) (q (w 0x1ab42bf8601006e 0x2cf43578d510652 0xd3c32e42938c46 0x2dd454488070d3e) (w 0x1abc14985a70fd6 0x18042bf8623167a 0x1614134878e8527 0xe1e18d8cf286bf))) (q (q (w 0x351c1e4c19513f9 0x129e18a82bb051a 0x1e562c282690eb1 0x14340a6842100cd) (w 0x3c40847978a0e 0x16624fec8ef0022 0xd1c17a4b3d9a52 0x33ce0b8857c986f)) (q (w 0x166c6a6c67d0509 0x33726a8cbd30ec6 0x1a7418c83170826 0x34a45db4cdd8d3e) (w 0x1f7c4024d298b02 0x16646aacb611aa7 0x27ba6abc5810c3a 0x2f3619b8265179a)))) (q (q (q (w 0xc5415c819b1aa1 0x9040bf81f89ab3 0x906182881c82ff 0x356e132831517ad) (w 0x89e17b822705f9 0x1db2509ca130ed9 0x11fc3ac4d5d8f1e 0x35865e985989abf)) (q (w 0x11cc2be4d63904e 0x359e1b683c49acb 0x12526b4c47307c9 0x35ae23b80af0f82) (w 0x35b61d183a513c5 0xa6a6b7c5c707cd 0x1dd40eb80ef06a2 0x1f2c3e787410e32))) (q (q (w 0x3341d080411652 0x2f042d54351836e 0x2d226b8c4ad0f97 0x113c2854b49833a) (w 0x2d945068b1c9ae7 0x2c764068820941b 0x27fa6bac6010035 0x2c46bbc38506fa)) (q (w 0x1f3466988609af3 0x16ec2e485c70fa2 0x35ee006800b0012 0x35f62d580cb191d) (w 0x1f326bfc6490d75 0x14dc5764d818336 0x35443c383529b07 0x2d926c2c19b04b2))))))))) (q (q (q (q (q (q (q (q (w 0x2d5e23b80af16ae 0x1f426c3c3831ad5 0x1d745944d898526 0x9644184d8b8eb6) (w 0x1b9637287869b1b 0xa1a6c7c8270d3d 0xc546b5488f911e 0x160c2c289fe9b23)) (q (w 0x365606f8aa69b27 0x6a6cbc2bb0fa5 0x9c6724d899b12 0x35643e64ce58052) (w 0x1f445b487cc9b33 0x2c00485bb0b92 0x19ec6974b69801a 0x66c1c18a430512))) (q (q (w 0xac13081ee9a5f 0x1b4a6cdc05f004e 0x2eba6cec5830b0a 0x16a42f8824d08b6) (w 0x28842cc81d707a2 0x1dc43ef87410f42 0x15fc0db8c610eda 0x2ebe0e485b483af)) (q (w 0x1cae64c872b033d 0x4040b280c51715 0x2e2e0148027020a 0x298c3c785910921) (w 0x367e31e8cc48b23 0x164654485910d39 0x1a7a6d0c3370529 0x116c3314da3860a)))) (q (q (q (w 0x14fc4514da5849a 0x94c60d865c9147 0x4e409a8b4e9837 0x4cc0978b4e9b4f) (w 0x2d6a6d3cda706aa 0xd4a209c4110826 0x299a098c3590262 0xe845944a67815e)) (q (w 0x299e23c8a669b53 0x1a726d5c36107e1 0x361c4304dad8a36 0x138426e88690fa6) (w 0x3400580090996 0x11cc26483e69b0f 0x1ac26d7c02d004e 0x36c61a2829702be))) (q (q (w 0x1bea6d9c44d0b71 0x7242dc4db58c62 0x3b438882989b6f 0x171c2e08d888e23) (w 0x3626006800b0012 0x2e9443e85c71b5d 0x2c0048bc50fb6 0x1d8c5368827001a)) (q (w 0xab405782870ece 0x36be18a885904ca 0x36bc2898d950f59 0x24265868310ca) (w 0x3656073800d0016 0x59444286c50aed 0x2c7c07583370a1e 0x27ec5368717052e))))) (q (q (q (q (w 0xa1c299875f0ece 0xc540578d8716ae 0x994156868310ca 0x21646ca8869019a) (w 0x2bc3e08b1e81d7 0x2d5e4138b0e8f83 0x21c26cac2870ec6 0x2c004880f01d6)) (q (w 0x2a842a140eb801a 0xdf436d4daf8d62 0xb401484a29b73 0x2407281009b77) (w 0x36026dec029004e 0x2204565828505aa 0xab4006800b0012 0x143c18a885904ca))) (q (q (w 0x21342528dbd1b76 0x3ac42684d901d6 0x129400480e49597 0x1dc32682069b03) (w 0xab41958b229b77 0x14fc1ce84a89647 0xcd40688296873b 0x203a6dfc265055a)) (q (w 0x3706006800b0012 0xd4a6e1c20705f5 0x1dbc3c38dc5862a 0xccc12781b3052a) (w 0x1f3442c8265055a 0x12942708dbd05aa 0x24075884d1b82 0x2c3a0d9c00d0016)))) (q (q (q (w 0x371e28985370e3a 0xa546e4c1d11b89 0x1d8c3b786eb050a 0x99415688351076) (w 0x18e26e5c315066e 0x1e142c68a8913e2 0x1b5c0b283550f0e 0xa5c6c080cf01fa)) (q (w 0xab40148027003a 0x2784357831504ca 0x2a845f980710ffe 0x211c42083371b96) (w 0x1f3442c81b7035e 0x21342528dbd05aa 0x34005800901d6 0x1d8466f878e835f))) (q (q (w 0x210418a801d0eda 0x6bc14a458d908e 0x372c5508bf30b1a 0x216413282ad066e) (w 0x1f34565886508ee 0x12942708dbd05aa 0x24075884d1b82 0x6be0d9800d0016)) (q (w 0x3f20d9c3150dc9 0xd540b2858d81ca 0xab401480270366 0xb543e6885904ca) (w 0x213425284e11b7a 0x34005800901d6 0x48a0d9c3151b82 0x1edc35e82f70a96)))))) (q (q (q (q (q (w 0x2c00483290656 0x6cc42c805d001a 0x9e402f805d064e 0x37040d788850d8a) (w 0x8fc0aa8a08835f 0x2a8410e841b0266 0x37141aa86b10d5e 0x20d44f78b0f050a)) (q (w 0x1dbc54487610f0e 0x211c420801d0eda 0x22c06a41b3862a 0xa1c3578aa11b62) (w 0x1e1c3c1876314be 0x31407e816506aa 0x9c19b81b3052e 0xab442388410052))) (q (q (w 0x205c266885904ca 0xc54075884d035e 0x356004800b001a 0xd5428986e30f09) (w 0x2a9c0b288650f5a 0x2c00480fd14ee 0x13340148027001a 0x1b1440741b3862a)) (q (w 0x3cc59d850f0aee 0x22142a781b3018a 0x205c2668b8b01aa 0xc54075884d035e) (w 0xab4004800b001a 0x1b02075c85904ca 0xcac3db82f51b76 0x3400580090652)))) (q (q (q (w 0x153c075885900be 0x3400581af102e 0xc9c06a88850012 0x35602f805d04f2) (w 0x21c2075c43f0b4d 0x83c4ff40d581aa 0xc4410a8284835f 0x65e18881968367)) (q (w 0x35606a868510a9 0x85623c85130925 0x1da371c5130d41 0xdf424846e58aa2) (w 0x116c0b28b208fff 0x32a40778caf0a1e 0x1e8438b875d16b6 0x1db43b8877314c6))) (q (q (w 0x22c4ff48598082 0xf3421a82249597 0x1e3a1e8c3d11643 0x203a5c5c27108fa) (w 0x34005800901aa 0x2fce11d835281ab 0x337e0c081790509 0x21a25f9c24717e5)) (q (w 0x1e126c0c0c5095a 0x36ee34f8db19512 0xc545054dbd86a6 0xd1c3604dcd84b2) (w 0x36c2668aa69b9f 0x1b0433286bc9ba3 0x54c0aa86b09ba7 0x19342ab86c09bab))))) (q (q (q (q (w 0x141422b85e69baf 0x376e23b84ac9bb3 0x205c06d84cd0975 0x2c00483970742) (w 0x35226eec0d5001a 0x9c0158d498b86 0x2c6c4304ddf81aa 0x1f7c2e485cd0036)) (q (w 0x240058ddf0fa2 0x30846574de1801a 0x1a1415c87d69843 0x378e0058009001a) (w 0x1a143eb80db1b2d 0xa940058009001a 0x366a6f2c0d50556 0x37944348c210d86))) (q (q (w 0xaac06a82a5018a 0x1f6c26e83e29843 0x12b443883970742 0x9c006800b0012) (w 0x179a6f2c477005a 0x1eb46f3c4030c82 0x17c42fc85130ffa 0x1f5c03b89ef161e)) (q (w 0x2c004800d0d0a 0x22041558de11b36 0x1dc15c87cc80ef 0x3444086850fae) (w 0x5ca03bc00b0012 0xa8407d810109c2 0x11dc1d08d708f5b 0x31406d81ad10d2)))) (q (q (q (w 0x15fc06a82a50546 0x7ac2e482609b37 0x17c013802b03ca 0xa4013802b8f5a) (w 0x1f6a02fc0d500ba 0x30846cd81e58b9a 0x21346ef87d100be 0x1f5c15c82bb10a2)) (q (w 0x3415588810d0a 0x1dc3e3800b0012 0x2aec2e4887c80bf 0x21446ef87d11bca) (w 0x36c0d688690572 0x35415282a3018a 0x3415586850fae 0x21423d6c00b0012))) (q (q (w 0xa401382b90056 0x1a143eb80d500ba 0x2c004800d0556 0x1762698ce48057) (w 0x1f1c440802b0f59 0x17c44280770fd6 0x220434287d71b2e 0x17e006800b0012)) (q (w 0x22043428d970fad 0x1de0058009001a 0x218202ec05d01a9 0x377c2e687d11b36) (w 0x378c44288511842 0x3400580090f5a 0x220403b802b0556 0x17c41387c916ea))))))) (q (q (q (q (q (q (w 0x2054341880e8057 0x2c004802b00bf 0x14dc358402b801a 0x1eb619d8a0880ef) (w 0x1af255dc6831b81 0x1b9606a83470dca 0x2f4c3e88b1b03c9 0x27c442888271bbe)) (q (w 0x1a6c6bd801b1126 0x1b9442e82671b0e 0x1a143eb83150d8a 0x7960058009001a) (w 0x209c372cddf1b31 0xa4c30089f110ea 0x2176006800b0012 0x1740808ddd1b01))) (q (q (w 0x29b424a80af109a 0x1f9433f87d115ce 0x2da46bd85bb0fba 0x9c34d885d10fa) (w 0x1a143eb83150052 0xe0c0058009001a 0xe6411283ca8053 0x147402a84a70f6a)) (q (w 0x2c3c4f883870a36 0x1e843b48827073a 0x1efc3e187bd15ce 0x21a405784950f72) (w 0x1384265867f0fa6 0x741c180291b0e 0x1f5c18a88471082 0x2c004800d0d0a)))) (q (q (q (w 0x219443881e5110a 0x1a6a014c02b1576 0xa43ed84dd1b12 0x2214006800b0012) (w 0x2aec432887103ca 0x217400d40298056 0x79444280290d92 0x1f5c55d88650056)) (q (w 0x2c004800d0d0a 0x2aa4112402990e2 0x796235866e80bb 0x7aa112c5370955) (w 0x11cc4384399835a 0x24014880e894f 0x1b4a014c00d0016 0x210400e826b04d2))) (q (q (w 0xde42c1859c9083 0x219631686ae90bb 0x66c697867d1485 0x89623f822490d3) (w 0x6a442c1210a0d 0x14fc56748938526 0xdf442086ee9577 0x2da6163880e9083)) (q (w 0x3086180826717ad 0x35ba42acb6910a9 0x1f6c43e8b6988e6 0x28745c18a430c02) (w 0x1a5418a828d0eca 0x9c006800b0012 0x33960cd857f005a 0x203a699c3a11a65))))) (q (q (q (q (w 0x14e46574d7b859a 0x44419781629b03 0x58e0658d808223 0x1f5c3e980af19c9) (w 0x35444082c7059a 0x243e680290056 0x2402f800d0016 0x17e438800d0016)) (q (w 0xa32672c3c1097d 0x203a188c311033a 0x2402f8d818596 0xa406a800d0016) (w 0x3546c0802880bf 0x3606006800b0012 0xe14420485190a2 0x19fc18984951083))) (q (q (w 0x298c3b08289051a 0xf8a6c3c847003a 0xb401383b5099e 0x186452e4d898b82) (w 0xac12c866103a6 0x29760cd805f10ea 0x116c52e84a710f9 0x1cf4016802707ce)) (q (w 0x1f6c2e08d87100a 0x34004800b0706 0x9e407381cf05b6 0x66c02f88750052) (w 0x129e057802b10a2 0x1f6c25384dd10e1 0x3400580090706 0x9e407381cf05b6)))) (q (q (q (w 0x2182253c8510052 0x1d946c48a1d1a5e 0x19fc23b8289102e 0x66c006800b0012) (w 0xe0c535886890c3 0x2184253849494d7 0x9e407381cf05b6 0x21d405788510052)) (q (w 0x1672253c02b00be 0xa3433e83131082 0x1f0c50e87690512 0x21440cd84a70f7e) (w 0x2bc0158847003a 0x11cc52e801a803b 0x13742e083e708b6 0x218453588710fb6))) (q (q (w 0x1d046c087cd05b6 0x74188876514ca 0x9c006800b0012 0x21d4014802b005a) (w 0x2bc13c80e700be 0x9e34182da803b 0x9c015c5bf1571 0x17e443e87fd0c7a)) (q (w 0x3400580090c02 0x1b94440402781aa 0x9c006800b0012 0xa402f887504f2) (w 0xb441389ee805b 0x17c43a8029004e 0x7440a80e704f2 0x76004800d0016)))))) (q (q (q (q (q (w 0x9e30683170d3d 0xa406a801d10a9 0x76006800b0012 0xb60208b211951) (w 0x35ec426405f8f66 0x2c0048029003a 0x1a6a004c0d5001a 0x29aa005c2cb0b92)) (q (w 0x7623b800d815e 0x99c40987bb0f6d 0x2401e803b04ca 0x6640c989fe8053) (w 0x12b421f84aa81ab 0xe141be83c88513 0xc4e18a86a685b7 0x186431188790fa1))) (q (q (w 0x129e32485b88793 0x3f21e4c0090791 0x14dc35640fd89b6 0x2106215838e8dcb) (w 0xbe2423c2af1ab5 0x19a17cc14d0286 0x2461440678012 0x21460048878909b)) (q (w 0x314a01fc009007d 0x2401e48558012 0x1d60048074807b 0x315a01dc0090075) (w 0x2445948618012 0x1856004861490e3 0x350a43ac00918b1 0x2465548798012)))) (q (q (q (w 0x26004879690fb 0x25b23cbc2571411 0x245a440c9a31a26 0xa5414b81b7019a) (w 0xab414a48b39102 0x3c3e94a5d84ca 0x1f4e46580110026 0x3532590cd730a0d)) (q (w 0x8c2d04c298b26 0x8fc4f04c53804a 0x315e3578aa11baa 0x4400780131025) (w 0x182c59b4c5991ae 0x11cc26a8572966f 0x1d8c6a6859c9953 0x4b46324cab97a6))) (q (q (w 0x13ee27d84f502b2 0x19a632c4851929 0x346a64ac42d029a 0x35f2689ca4515ce) (w 0x18d433d84810906 0x2b9c68984a9095e 0x1b844004d13948a 0xc7c19080669a37)) (q (w 0x34be10185ec8643 0x9b44188cfb05c9 0x72c15348318656 0x350e2f985dc99f7) (w 0x2c0e0cd8b03107d 0xf9a6adc29311f5 0x3926b3c3e51ace 0x35ce08281030132))))) (q (q (q (q (w 0x35ee23f8c6f00ed 0x35f63c7876d1431 0x27ba6c0c4cb0ac5 0x142a6c3ca1d1052) (w 0xa4c4814d89823e 0x36c41aa4d978d8a 0x287441489f09b33 0x37065ba85a69b37)) (q (w 0x277a6eec5130d39 0x180458449df8bea 0x37862898bac9bbf 0x144c477854b11d5) (w 0x17e42cd4de380e6 0x37a608f82fa9bcb 0xd4a6f5c16906a9 0x2bc56a4ded8432))) (q (q (w 0x37be1f4850495ab 0x2d126f8c2bd1ad5 0x10142824df3815e 0x37de19b8a189beb) (w 0x37e621b84430cb5 0x237a6fdc31706a5 0x365c4798b7f1582 0x11e46c086c911f6)) (q (w 0x15d42a388eb0a26 0x239c57d88ff0996 0x239e044808500e6 0x2a765738a5f1539) (w 0x12aa57dc44319a1 0xa325bfc0cb0a82 0x1f642a24cd1815e 0xd0c35745458dc2)))) (q (q (q (w 0x1b246ad47d98c56 0x356e47f86c51206 0x27bc6c0cd59104d 0x365c3648b929b2f) (w 0x2bf44678b6719e2 0x23fc0398d5b11e6 0x9945098df696cf 0x2e4e15a80af062a)) (q (w 0x240c5b388d716da 0x239c46588ff0d8a 0x2bf453588ce96cf 0xaec0578b9311ae) (w 0x23cc039868519e2 0x11dc46f8533176a 0x16426e85791196 0x2d9c2b18089010a))) (q (q (w 0x23fa57ec8ff11ce 0x328c58c4b6d80b2 0x237c58a88f30b76 0x12a41cb88ff09ba) (w 0x158c23b88350f92 0x15e42998afd11f6 0x2240428b6716da 0x344c3ce4b1991ce)) (q (w 0x233c4798d330742 0x13742e485bb11be 0x232c4438079108a 0x186433b88ff11ce) (w 0x15e42998b190d5a 0x21457e88fb16da 0x2d9c2b18089010e 0x21e23b8b5e80f3)))))))) (q (q (q (q (q (q (q (w 0x234c46d83471521 0x209a422cb0f151e 0x235c06288451936 0x21c3e38b650956) (w 0x15e446f85331bc6 0x224042805909ba 0x158c47384771196 0x23fc03c890316ce)) (q (w 0x158c27088fe80f3 0x17c42f3408780f2 0x158e27a869d07d2 0x182630482570cb9) (w 0x23fa3cbc2530f2d 0x30a043c0870d8a 0x15c08281030132 0x2bb202bc0850106))) (q (q (w 0x235c46780839b96 0x33c402b82cd05aa 0x15d4299868500e6 0x224042805909c2) (w 0x21c48180790916 0xdfc248405791fe 0x147435040598a36 0x1f1a03cc31900e7)) (q (w 0x57425540859742 0x14dc58a40878d62 0x48c17b408988fe 0xdfe13282868133) (w 0x21164198a8913e1 0x238a443c4e90bb9 0xf0202bc057173e 0x30fc5b043c186e2)))) (q (q (q (w 0x1fb42d448cb8c3a 0x233e19b857f036e 0x382302c6050ddd 0xcec35848d3859a) (w 0x236e2e085b091af 0x23ba46fc36d0725 0x2e3c357405780ae 0x239e1328c3091c7)) (q (w 0x1f1a477ca810531 0x346c31d48f38f1e 0x23ee13282988c77 0x96a47fc5cd07cd) (w 0x8f61aa835b047a 0x17a2481c1c10545 0x11dc5604a818406 0x2bf618a888e9523))) (q (q (w 0x1a7a58cc33714b9 0x28fc5764b5f8616 0x2d9e1828d8c947f 0x2db605782b1050d) (w 0xa8a5cfc30b111d 0x9ac05a4ba1868e 0x2d6a5dac285051a 0xab45c24c3194c6)) (q (w 0x318261fc315170b 0x1c643e14c61867a 0x2f9602b8be48e33 0x326e49b81c5138d) (w 0x3c009801110a1 0x2740704d1b80ae 0x2bde57b8d1a9ab7 0x24a44b58ce31331))))) (q (q (q (q (w 0x4c3e84d8d8d06 0x378e02b8011001e 0x37f61f1844707cd 0xf026ffc09d01bd) (w 0x84c0c243c1889a 0x84e2c38b42830b 0x31aa5a1c45718a9 0xae40cb4c5586ca)) (q (w 0x308615c8c20832f 0x324a635c5811a85 0xab45e64c9390e6 0x299e1338a66979b) (w 0x1bf2647c035191d 0x9e41844d438d52 0x35b601b8d6c8613 0xb6a1a8c2b306a1))) (q (q (w 0x8c06a42db8046 0x361615c8d8481ab 0x44a585c57f1615 0x17f45a4411388f2) (w 0x2e262eb8b889693 0x355a6fbc2b51bed 0x73c1834d578be6 0x269431f89a6860f)) (q (w 0x2f5a700c5f90c02 0x24ac18a86010572 0x1a541534e03934e 0x4c007885510f2) (w 0x381602b8be50022 0x12da703c6c50d71 0x132c2a786b91476 0x179c45d4e0980ae)))) (q (q (q (w 0x1b147044e0b8be2 0xf9421283929c13 0x284c50c43e387c6 0x38362e683dc9427) (w 0x1564707c3b1096d 0x1ca63948b149c23 0x1564709c64d0d71 0x5260a483269c2b)) (q (w 0x14140a184290a61 0x11d270bc3250a1a 0x14c220ec445083a 0x14342828143084e) (w 0x654500441d883a 0x2eec4c3442788f6 0x209c5ba8b870b4e 0x377a5ddc93f0626))) (q (q (w 0x2eec4c9857f0706 0x26f44dc86010afe 0xe5c34186851777 0x38641d888789c33) (w 0x50c2878531085a 0x1a0c2868505013a 0x26b270cc0570972 0x377a70dc9930a26)) (q (w 0x15fc2cc4e1d8afe 0x252c59d89609c3f 0x1b042f383291c0a 0x15fc2d38b870c32) (w 0x386c34289bd1372 0x38160628b750d06 0xe5c5dd83b10972 0x1a0c70d869d104e)))))) (q (q (q (q (q (w 0x21e25ddc6851c32 0x24fa43cc057001e 0x25344a089491636 0x249c1c189289c43) (w 0x16642d581ad03ce 0x38844dc8b830afe 0x38442f7818916b2 0x2eec309887908aa)) (q (w 0x1a744138bd316ea 0x1a3c34583970d0a 0x1a0c70c8e1b0972 0x12e42f88e0483cf) (w 0x1804587894c96b3 0x113443c4bbb8d3a 0x384625c84b71c0b 0x79c705845516b1))) (q (q (w 0x1a145dd88271c22 0x1a0c70d84b7072e 0x15c51d86b883cf 0x2eee04e812096b3) (w 0x3862705c60112ed 0x12e45ac81e71c0a 0x18429841e7896e 0x38460a181209c0b)) (q (w 0x248a70cc50d0a0a 0x2492711c2ad0572 0x2c7434e4e258336 0x2cc61568b309c4f) (w 0x1022714c9ed03cd 0x9b449d4e2b8842 0x13741ee4e2d927a 0x11dc5344e2f8b8e)))) (q (q (q (w 0x38ce1d0888a9c63 0x17e44454e358706 0x19044a4894b0742 0x28a271bc6190c8a) (w 0x1a146784a298b02 0x2f9271dc4571c73 0x17044a285b30a92 0x349434e893f0a26)) (q (w 0x20d44198bd31512 0x14cc341894116aa 0x33c271ec6850c02 0x39063428e3f8a92) (w 0x102c3c887ff07e5 0xfa40ac886d13c2 0x13d427b824b0c52 0x297c3c586b10d5a))) (q (q (w 0x1a7441388210f7a 0x252c72089450a26 0x22544a686011c7a 0x1a0c4a0847711a2) (w 0x38f63428e3b0a66 0x16ec2d8845319e1 0x38f671d86851c7a 0x24fc1c183a10e51)) (q (w 0x1ca623b845b08e6 0x368a720c62d119d 0x2bcc6274e439512 0x38ba723cda31c8b) (w 0x1a7449f88270fc2 0x15244a285130dd2 0x2534394857f08a6 0x17c467885330526))))) (q (q (q (q (w 0x1a0c4a087290cde 0x2524149894d0d92 0x14cc71d86851c7a 0x144c71f89448e53) (w 0x1ca42e3893f0dd2 0x38f44a48293129a 0x14cc34286831282 0x25442a88cf08e53)) (q (w 0x222a394c6850e52 0x38ee1d087e18c5a 0x1abc0c182e303f1 0x1ffc36b42e38bbe) (w 0x225413a82731c7b 0x2d3a71fc47710a6 0x1a0c3428941011e 0x9dc0be859a9c93))) (q (q (w 0x1ef471f8bd31c92 0x11dc7138b13104e 0x1a0c4a085810bf2 0x9bc71e4e3f8d0a) (w 0x214c44a8e3f04e2 0x1a0c4a084771c4e 0x209c3de85810bf2 0x12c271ec6851626)) (q (w 0x5762a086b102ba 0x1f240ae8e3d13c1 0x234444a8b13104e 0x18cc341894108ee) (w 0x16ec2d883970c62 0x18b44a4861d129a 0x1a1439486b912a2 0x11bc26e85729c7b)))) (q (q (q (w 0x11341b88409077e 0x143c28989450a0a 0x25242dd85b11c7a 0x250430e862d129a) (w 0x25444a584a50d06 0x38fe34287290d72 0xfe403a81fd00cd 0x47c17a8cf107fe)) (q (w 0xbfc16f893d023a 0x1fec3ac8829165e 0x1abc51983290ff2 0x160435c895108ee) (w 0x251428283e90a0e 0x1a1434189410a26 0x38fc02b850f0e52 0x38f671e82df8bae))) (q (q (w 0x148c171820b00cd 0x278428287490a4a 0x15041f48243128a 0x28cc2ef853f0a6e) (w 0x1fec71e86ad0d5e 0xb7c5898e271052 0x250423b88d1112a 0x1ca435c89510d06)) (q (w 0x15c34285f90b02 0x1bbc3a381f885bf 0x9140c182e10422 0x14141f485e11466) (w 0x146c289851d128a 0x1fdc34e8b2f0a1e 0x20d441987591512 0x214c2c085f905be))))))) (q (q (q (q (q (q (w 0x1a0c4a0847711a2 0x7ea108c6850e52 0x100c67842df8306 0x33741a7865e85c7) (w 0x250c3578b550a7e 0x3494597893f1a06 0x2f4c4148837100a 0x25043fc87fb0fee)) (q (w 0x17e446888530d06 0x25122f0c6850c3a 0x250428785130a0a 0x24ea71ec6850d06) (w 0x2d8449083371572 0x1a1430e85f90d5e 0x8444a34e3f8d16 0x24fc68189431c7e))) (q (q (w 0x299452f8a1d1a4a 0x38f458988291042 0x18742f08a3307d2 0x178634286831282) (w 0x38fe35c86c5128d 0x178634285e112a2 0x16cc2d8845317c9 0x25142a389429c93)) (q (w 0x377c4a385130e52 0x160434189410706 0x1ca44a34e4b8d0a 0x392c49f8d031286) (w 0x250a2f0c5e10d0a 0x251c3428e090e52 0x252414989511c97 0x254471f85e10d0a)))) (q (q (q (w 0x1a142f089490526 0x38a62678e288bc3 0x377a71fc685128d 0x112c71e83dd06ea) (w 0x17042c0865508a2 0x19643288e3f09ba 0x1952726c5d70bc2 0x178432c8e4d08aa)) (q (w 0xfa45194e4d8bae 0x377c5168e3d1c9f 0x24fc1c18d250fba 0x160434189411c9a) (w 0x39362f086190d0a 0x1a1471e845119e1 0xdd470689209ca3 0x2fec6ef865d03a2))) (q (q (w 0x112c3278949153e 0x24fc26e8e3908aa 0x2f4c5ba8a651a4a 0x394458988271052) (w 0x1a0c4a08e3f1c9a 0x186434285f90b02 0x1a147254e0d8bc2 0x383422b86551c1a)) (q (w 0x17862eb86590bc2 0x33c2706cb8d1625 0x1a1439489430a9a 0x222a394c685128e) (w 0x132c25b4e4d8706 0x394e3de85da9ca3 0x25342dd8aad19e1 0x368a72ac6850bc2))))) (q (q (q (q (w 0x24f472bcbb915e6 0x84471b8cf09cb3 0x25041c18e551286 0x17844a686c90d06) (w 0x1a1449f89470d0a 0xfa471e869c9c6f 0x287451688291466 0x252431685990fba)) (q (w 0x250449f83831c6e 0x25442fc85810d06 0x33c271bc7290d0a 0x395626784b70762) (w 0x396e71b87290d0a 0x1abc0b883371091 0x51c589882114be 0x15cc2bd86190a1e))) (q (q (w 0x11cc26e82110d36 0x38dc2e387290d92 0x396c4a185e1129a 0x1a144a3868512a2) (w 0x212626783c08423 0x844515864719e1 0x392c34285e1129a 0x452108c6850422)) (q (w 0x2dc441045e1812a 0x38de111825e96e3 0x25244a882931299 0x2dc65b8869c9c97) (w 0x15ca72dc64d19e1 0x251272ec6910d16 0x25042898e3d05c6 0x1ca4108894b0d06)))) (q (q (q (w 0x2b0272fc68505c7 0x39861c18ddf0cf6 0x1a141088e5b1295 0x1a144a387291c0e) (w 0x186422d865a9c0f 0x20a453285b107ba 0x17041ba86010d3a 0x396e34282931292)) (q (w 0x124472d83b31c71 0x381c4a882931292 0x250441387bd08ee 0x1a744a384dd0d06) (w 0x2a4449f86850c02 0xb8c34286831282 0x39844a042e38d0a 0x251a703c6850d06))) (q (q (w 0x1a1417189430996 0x397c703893e9cb7 0x250c3948e5b13da 0x251a703c68505c6) (w 0x252414989511c12 0x1a1417189431c0e 0x1a741e08e3c85c7 0x28742658829096e)) (q (w 0x15fc3948599128e 0x24fc34189410706 0x33c2703c6851292 0xf042f38e5b8c82) (w 0xb8c4a684cb096e 0x1a14108894b0e52 0x1a1470385f1128e 0x397e36489469c0f)))))) (q (q (q (q (q (w 0x381a730c2d5185d 0x381e34287291caa 0x144c71e84031289 0x8444a586831282) (w 0x251271ec7290d0a 0x38c429b85f1187a 0x25043208e3d0dd2 0x253455789510d06)) (q (w 0x8444a5872905c6 0x1a1470389431292 0x11261ec68519e2 0x19ba0f0c05703c2) (w 0x15ec0a3884d1cb6 0x171c26e84730ae6 0x251c3648c3d127e 0x253439482111296))) (q (q (w 0x1ca602b868505c6 0x30f62f8845b0cdd 0x252c651844719e1 0x253439485bb0422) (w 0x2d6a703c68505c6 0x24fa72ac8270f7a 0xecc71e894316c6 0x19bc2f88cf1155a)) (q (w 0x328c34189411c0e 0x16ec108894b0c7a 0x1a14171894d0e52 0x1a14171894d1cbe) (w 0xb8e32386b88423 0xd4a394c211129d 0x252a5b1c31704ae 0x47417d4e078c5a)))) (q (q (q (w 0x278429e851e9c7b 0x86c36f86f10faa 0x18cc2cd8b370272 0x160459785f91626) (w 0x6420082068a3f 0x11341b884068fab 0x305c5e084ae9cb7 0x4c3db44af8742)) (q (w 0x2f0602b8011001e 0x142a102c2050bd9 0x2ddc5fd4e5f8a4e 0x14ac29680669cc7) (w 0xd3c142452b80ae 0x1d143b4829503a6 0x16743ee87e713f6 0xabc0db857f0336))) (q (q (w 0x39960a18bba869f 0x399e2868a5b0a0a 0x28ec2d94e6988a2 0x33b2735c0570b6a) (w 0x112676c0570026 0x17041f083dd09c6 0x36c46d14e6d80ae 0xc8602b83209cdf)) (q (w 0xaa2738c33713a5 0x17e45854e7397ca 0x1bc413481969617 0x155c5ed41978dae) (w 0x4c6754bdb80ae 0xaec6a34ceb80ae 0x12dc22a88789ceb 0x29dc2a784c10d82))))) (q (q (q (q (w 0x37962c08de49cef 0x3ce15180f30551 0x15c294852700cd 0x4401f85b68a53) (w 0x15c5f2800f0026 0x39ee1d985b69cf3 0xbdc100811d00cd 0x19a73ec05705ea)) (q (w 0x15c51d406780ae 0x11e02b80469477 0x2132022c0570089 0x15c009484d80ae) (w 0x3e02b800e8027 0x2182008c0570021 0x15c30a486180ae 0x21d602b88748c2b))) (q (q (w 0x2243ec05710f9 0x15c64a400980ae 0x3256320800e80af 0x37b273fc1fd05e9) (w 0x17e45d54ded843e 0xd32740c581165e 0xcdc4ac4e83838e 0x3a1e1f58a089d0b)) (q (w 0x29722bbc66b0aed 0xb842ef4e898656 0x20d441987f70eb2 0x16cc64085b485c3) (w 0x18b45c08b389903 0xc3c18689fe9703 0xbb4174827304ea 0x4dc20d8aca861b)))) (q (q (q (w 0x27bc0d9828719be 0x1bac14a8297161e 0x20ec3b1876f1512 0x99435788351066) (w 0x112565c315055a 0x330266fc2cd0596 0x33e2745c5ef103e 0x2c3c10c8c570266)) (q (w 0x20d46e2835513de 0x86618a8787104e 0xcdc2d285891595 0x4741fe80668b4b) (w 0x8da565c5070a0a 0x13e262bc66d0cce 0x191c43c4cf98a26 0x18cc6da4e8d8d76))) (q (q (w 0x3a3e23b87c49b6b 0x4f40b9856f0d71 0x21e207dc10101f6 0x111c1df456f8c9e) (w 0xb9c2878ae49d23 0x1b4435e4e93951e 0x116421283729d2b 0x4440b43f787ee)) (q (w 0xfa74bc013001e 0x3a661dd83bd001e 0x2fe274dc2591415 0x10141024e9d8586) (w 0x3a8639786f29d3f 0x19dc337822f04bd 0x3a9632588789d47 0x3322753c0dd097d)))))))))) (q (q (q (w 0x4c4054cc982d6 0x19140084ea9801e 0x2f942da4eab8b72 0x3abe18a83549d5b) (w 0xfa089c3770225 0x2bc44743778776 0x3ace20285e69d63 0x171473dc64f1cf5)) (q (w 0x3ade1858c189d6b 0x36c2668b590979 0x3aee69c82e69d73 0x16e275ec30b16be) (w 0x17cc6aa4ebf8542 0x2bc4844ec1976e 0x43e0878c7c9d87 0x203263ec0a10209))) (q (q (w 0x9d436d4ec584ea 0x2be62398af89d8f 0x142a764c64110f1 0x1242765cb21179e) (w 0x290c66c8499084e 0x12660088ea8884f 0x18bc2d44cd98a9a 0x1faa766c1b51d53)) (q (w 0xae40ea4ecf8fee 0x1e8c3ad41d58336 0xf2e1d084770796 0x392768c513135d) (w 0xc8471e4ed3813a 0x19c1fe88609c7b 0x3b5e21685e69dab 0x14ac9e50529)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15089733908562725355524),(4,999919526484476058),(5,9445854494552153841833),(6,25692699261632521009700889),(7,1687699),(8,1687715),(9,1687747),(13,1080970574069645424),(14,26297272851904277854363673),(15,684577933243072517),(19,3113005),(20,9408713264989821378611),(21,1085498367583641769),(22,831994842449396930543895257113),(23,106663500726279),(28,106663500726409),(29,106663500767378),(30,106663836401810),(31,109414427410578),(34,11275534473),(35,13423018121),(36,13423149193),(42,15089778950057228369924),(43,130306960498860),(44,1531270608053706825),(45,25503178811),(46,14094825751615399141452),(47,970644126849359521332597170201),(51,13691617436),(56,14942214005766452543494),(57,208912914022429),(58,113812473921682),(59,1720444882751512638),(60,25502064669),(65,572008833413980201),(66,23019225180),(67,115465033918152339079446559),(68,12618144960200965808201),(76,8043636203433208545426),(89,10182836931263069331474),(90,10182981046451145187346),(91,10182981059645553156114),(96,98966449619093),(97,954862087519248530),(105,1582161660512826952449269436645382),(106,188186834760201105790816354310),(111,100065759912082),(112,117657945956498),(113,117659959230615),(114,117659959222418),(117,13208364209366475989071),(121,855784545655726233),(125,5172603775492047887690510321746056),(126,64382716206256697879199880),(135,15121510078609214046209153087049875460),(136,130869688371029469389119510),(137,31606021166182012653198222890172974050588663791620),(152,1441185969377509405),(157,130869614444426742494085140),(164,103915929829525),(174,115465033918148490453106719),(177,12617982821817884336153),(182,193132549993065123368197554182),(184,10805805208),(185,15033704604),(186,15033704600),(191,1342104577746755623),(194,1342132618984276011),(196,12080996517),(203,534975057619179537808024170889405196713988),(207,10773132750418941878306),(211,98967322140834),(212,98967590576290),(213,98967590600869),(215,12629004705464568999712994250933190660),(217,96725429042773705840017453),(222,10846928735012546469922),(223,10847144907794660253730),(228,100066833784994),(229,126455112851618),(230,126456052383911),(234,1333094629511577608),(235,348489188809682956153051139841527734673416),(236,1333096279584350225),(240,101716705083529),(242,77380144857966264442429647),(243,631424684523288057319761051863),(255,1071986469458256035),(258,8707921659766498492578),(262,1342104578082299938),(264,2039860),(265,1612358492768493638),(266,186923084324884),(268,1039908018682140691248810344452),(272,128452353101016640017219620),(274,1540300897656692758),(275,104466155413658),(286,792373507637275007030577659936),(288,508963386701570089),(301,11216124826914795126824),(303,11879678120),(304,16107577516),(305,16107577512),(315,118779101842672837326028818),(324,1540278906820091926),(329,8523751527),(330,3456755715068729765043245875887660757487321092),(365,210470662604424519479910858758),(367,10994736877532027912235),(368,948295319537619351837998555195),(369,1153061708514443471),(380,995399983804268701),(387,8855247873136459685929),(388,1080956278068961333),(390,52173740461114651251205836322795208708),(392,1387139475112828948),(393,208914457788469),(400,112162871140533),(401,12685099188),(402,14228742341),(415,1720444884227678255),(416,118479416146543790858043398),(423,3800335554198955769897),(424,31133049957880832020783129),(431,229253677752355),(437,128451984265228652957433923),(443,1040449724778561682),(447,11363464596172743024660),(451,25501802541),(453,8855509141298811019459),(455,112163609419970),(456,116561655931074),(457,116561924366530),(458,116561924391109),(460,8560118005452407636007),(462,12618144951404268740681),(467,12027664488512367419458),(468,12027736546106405347394),(479,963883583378350274),(480,126457461932231),(481,1035945575865450695),(482,1035945575865442498),(484,7158066364011812626543),(485,255045269985485213823152980018),(488,101561870416186148748034056),(497,70125667485961969869537416),(507,8781650092016235233475),(521,1531271707766693965),(526,8855446083757605028049),(531,32522202690702315815118458071993455016525422444548),(560,1513254010252525640),(561,1153058407294771353),(570,1080987069898670284),(580,123313754401981196552126482),(588,17047339134),(595,1148547113099509926),(599,34156102471267492534231062),(611,999917329071923353),(633,2231332483792551053195901590274098),(637,3858156880637391879129872562009310750438457350),(648,12433447803443052937220),(655,4237626170915059858763186629700718309612240900),(660,121510733455532),(661,123709890928812),(663,1616843949111656518),(673,235235811468354868127023104006),(674,311989605208896916046913601542),(689,940939010721994251028346396754),(695,140203773452439),(699,596757527166580597898155270304),(710,534854781217969164310497345672),(712,1878051627853299762),(722,2576121065234798348200332058738692),(748,1039908020416364322709259640882),(749,1531274456948449348),(752,10404224894390134603803),(754,8744815157811736830106),(765,195720251088973),(770,117269973957713831009583108),(772,202317723713581),(777,16108069098),(778,1071985916682657955),(797,2555858464789129534723152861593606),(832,237501088940082),(873,14351864145614343290884),(874,27985281077),(875,14499438098204019703812),(876,1769969080590188548),(877,14647012050793696116740),(878,14942159955973048942596),(879,14794631044877875544068),(880,15089787958356128956422),(881,208913316880444),(882,1720444884026613847),(883,3615976216347537866788),(884,3800452668132514504777),(885,3547457),(886,1657386792527724585),(887,14315015698961427202052),(888,14499483139698522718212),(889,14610163604140780027908),(890,14794640053176776130566),(891,14942204997467551956996),(892,129660688624812113319378964),(893,14351918195407746891782),(894,1144037462735388731),(895,14610172612439680614406),(896,119988027662287466500734994),(897,117570176023058208151322642),(898,12544168821175697711129),(900,3252501),(902,13135613054937746448420),(903,1540340484101824594),(904,138665908974827849842021269512),(906,3449113),(907,3514649),(908,2793753),(909,3186971),(910,209465488687166),(912,124825206806384765433315395),(913,127243058445614023782727747),(914,126034132625999394608021571),(915,1053965466630742119),(916,1474612),(917,1724210330074572507794143667339268),(918,3219749),(919,3252517),(921,3350821),(923,3252519),(927,3449129),(928,3481897),(930,3547433),(931,3186987),(932,3219755),(934,17614096474918247351157474233877225490),(936,233103042428978),(940,231453774987314),(941,235302065684530),(942,3514711),(944,3416373),(945,3449141),(948,3547445),(949,13208332681418425950249),(951,3449143),(954,3547447),(956,3383611),(957,3416379),(959,3547451),(960,106663500726277),(964,1724912746170351648),(965,3383643),(966,3416411),(967,229254751731762),(968,3219787),(969,3318091),(970,231452701007907),(971,2292105426830165765949484571869188),(972,3252551),(976,3481929),(977,3514697),(979,3187019),(980,106663500726289),(981,12212041833064035303428),(982,21103076649220552562976365720838914052),(987,873800593164091450),(989,1148520721598955670),(990,3449173),(992,227807264501303328064137478169),(994,3615985224646304251954),(996,3449175),(997,1544791303614152742),(998,873790697559441448),(1000,1035934577795940454),(1001,13825671192),(1002,932356736383549611),(1003,873797294629208116),(1004,1720444884227645487),(1005,900826588974825544),(1007,3416421),(1008,4685959442312766996548),(1009,9408956502256828285150),(1012,3023207),(1014,197370860912702),(1015,4685936919366223913033),(1018,9445818460806728736944),(1019,3416427),(1021,3481963),(1022,1053948976305422442),(1023,1531274456545771587),(1028,11363464597822077575204),(1029,1144020968852832382),(1030,227055728476210),(1031,136352462291090),(1032,123158322757778),(1033,873798394140835894),(1034,954869784503271508),(1035,963876983758012502),(1036,195719982325801),(1037,1400653572999675952),(1038,4169428064409286533161),(1039,130857655943341),(1041,12765570287955625025562),(1042,1058466322244468931),(1047,508967238280904784),(1048,2213875031462952386601),(1052,188574767890526),(1055,169328750534697),(1056,130305551278274),(1057,1387141124581662761),(1058,25703620661),(1059,486445388296265769),(1060,9187514495933093601479),(1062,132507057873052),(1064,1071983717927633042),(1066,972895730032459922),(1068,423353804309270153937199632748207908528150),(1070,195717969240100),(1072,1085498367852232860),(1074,1720444883825385534),(1076,107597534220988089853354004),(1078,1080994768224878794),(1080,76775054691294352141205650),(1082,8892402629444485013660),(1084,1687703),(1086,1013432526134632610),(1088,6288116494234483031871838868660265),(1090,8191345281054069194898),(1091,896301837887633380293108015195),(1092,112712425365650),(1093,495455339551440964),(1095,3984766966688788135956),(1097,8855310942778535436391),(1099,1071986469458288813),(1101,968378385838825619),(1103,8043600154838470156311),(1105,4685981949314378358857),(1107,100066833662009),(1109,1053968771675201647),(1111,1157557611157856458),(1113,51512250320768887432064321741725777961),(1115,1720444882952609847),(1117,16108044397),(1119,195720318378052),(1121,107603031895715890569510980),(1123,1720477324451766366),(1125,4685981960860928032809),(1127,572017632728244265),(1129,9187442420744721719442),(1131,210015244501023),(1133,1121527164602753222),(1135,116561924382917),(1137,572017631990104124),(1139,11437373172956055117849),(1141,14631419994),(1143,138665908974841367788668502024),(1145,188572821504050),(1147,22885007452),(1149,11437233557519181594646),(1151,75263602201309745218134152),(1153,855785096552456355),(1259,70125113957521374682841241),(1260,972895730301067417),(1261,1071986469458452675),(1262,3121509),(1263,4169446096401727111236),(1264,14462598659850004201478),(1265,1582191371073917402547305542893572),(1266,2089281327771555914135819929124868),(1267,986402131136774339),(1268,986402131338100931),(1269,123158724780101),(1270,1040453574210543817),(1271,25502253109),(1272,25502294069),(1273,1720444884026351671),(1274,1148538865957069002),(1275,1148547112361484495),(1276,12433456811741953523718),(1277,3383607),(1278,15034073282),(1279,1541626551262151142884897198227460),(1280,115708633757849303062952939926953771712516),(1281,14124589081768713752801872549542674436),(1282,1062978719374139562),(1283,1612350796187099174),(1284,1582216129875072045039775274549252),(1285,508967238280642608),(1286,232760535889618948029510230041),(1287,1878051627853299732),(1288,69958594530104525375331509517569540100),(1289,1764723158218520291320311362822164),(1290,123159531028549),(1291,1860040527677153333),(1292,93694961032856553415655449),(1293,123156577034277),(1294,3481957),(1295,999920078253678739),(1296,3481959),(1297,2941239),(1298,1008905282778734613),(1299,13245014472893621649444),(1300,23891632196),(1301,1148554810352320734),(1302,3383659),(1303,3121515),(1304,60480320782389),(1305,199018987479114),(1306,1121523314097201315),(1307,1630365194897940522),(1308,1071985917487964323),(1309,1958087),(1310,121510263562434),(1311,38386863039906499629850649),(1312,195720318345252),(1313,1603335349118509092),(1314,3383655),(1315,1387141124581662756),(1316,1121496924677259414),(1317,136905304703060),(1318,4685968447310783823923),(1319,3137879),(1320,108211478892380371997573199),(1321,229254751617060),(1322,1896063277382287382),(1323,230284051237417362433620705284),(1324,195719982514212),(1325,1148538315932745878),(1326,1396149973036736550),(1327,3383679),(1328,2924853),(1329,3416405),(1330,3481969),(1331,3357690259822816436249),(1332,3984960641266122113097),(1333,25692699261632521009700884),(1334,3514709),(1335,1040432131384615062),(1336,1013431976647631002),(1337,1121496923871953046),(1338,209465488818238),(1339,1148541614467752086),(1340,1030031402612367521627907743794),(1341,272377942098592433878585532469),(1342,170978017976361),(1343,210015244632119),(1344,1071986469458370723),(1345,15704367109),(1346,1040432681274646678),(1347,27985150012),(1348,3416445),(1349,1058466323385409690),(1350,169881123831858),(1351,25502122043),(1352,508957341266911305),(1353,12544177830023884349465),(1354,186922815889413),(1355,1724940787072729136),(1356,572008833682415657),(1357,1720444884227965007),(1358,1860056470931521615),(1359,195720653889572),(1360,210015244378174),(1361,2629943),(1362,1720444884228038718),(1363,1013430327178879126),(1364,210015244394575),(1365,11843079942089057124372),(1366,1085495069049020623),(1367,1148554810352296158),(1368,1071984270166909129),(1369,1153061707843354831),(1370,1153061707843297487),(1371,1148521271623344282),(1372,1071984270166646953),(1373,1720444883556819023),(1374,196819494158374),(1375,1612349146651091017),(1376,508957341132669001),(1377,3121493),(1378,14056689230934203318292),(1379,23891599365),(1380,210563053944868),(1381,8670969634721742938284),(1382,3137893),(1383,1720444883556876367),(1384,25502294108),(1385,210022760964190),(1386,12544168813477774123033),(1387,196271349284958),(1388,11584834533905645584410),(1389,25502294076),(1390,25502294075),(1391,13208364209366475923529),(1392,13208364211565834723401),(1393,2941285),(1394,122060556427291),(1395,3383639),(1396,28413151353713250492006420),(1397,4685936913318104653894),(1398,210015244501047),(1399,1724938037488025636),(1400,28186648629),(1401,3137917),(1402,25703579740),(1403,130857454854345),(1404,77380144799411770624311449),(1405,1540292101295194191),(1406,486419549638770708),(1407,136903760986184),(1408,70126220762173494508462216),(1409,486442639785631785),(1410,37726237701609613682603340368872850858710633857028),(1411,23958749276),(1412,59380205322308),(1413,481941791152185417),(1414,11363577188362316300313),(1415,25502122037),(1416,1715922041267961876),(1417,25502244956),(1418,12618036868861838114889),(1419,3984938119419493122068),(1420,1396185707164639270),(1421,1603343596663775305),(1422,209463542431794),(1423,12544200349122673680409),(1424,120960977592474),(1425,1441184320042999840),(1426,11363460092572981239833),(1427,11437260579666835972118),(1428,12617964804669589348377),(1429,572019282264440900),(1430,170982581846078),(1431,25502244924),(1432,11437247068318063804438),(1433,93694961019345754533543961),(1434,1477228511432826888),(1435,195719647043657),(1436,1612358492768493606),(1437,414365254269968406),(1438,486442641329258546),(1439,23958741052),(1440,209464213651492),(1441,1058468521871622306),(1442,3984938119419493163028),(1443,70730351788226115544768659),(1444,195720250826797),(1445,1044962120432017571),(1446,1071983718196240547),(1447,1531274456680013844),(1448,140754602934383),(1449,2810167),(1450,1720444884228071518),(1451,28186476597),(1452,140754602934471),(1453,1531274456680013892),(1454,8892393620597372223599),(1455,208914457518133),(1456,1657386792662171689),(1457,1441214007326736429),(1458,12617996332616565317657),(1459,1441214007125401641),(1460,75264524615082871033987208),(1461,11363464596172608708628),(1462,93090424327065194845323289),(1463,1612349146650828835),(1464,572016532612939831),(1465,242661940067096226279310377001),(1466,3449191),(1467,3137895),(1468,3137847),(1469,13208364209366475661353),(1470,93090424309049696622772249),(1471,12618144951404268347417),(1472,572015983461122086),(1473,1603340847884443689),(1474,1387141674270367780),(1475,1612350796187099206),(1476,195728505659460),(1477,1878054926387961875),(1478,209465488818270),(1479,25703448636),(1480,76775645045663053291045066),(1481,4685864854622742945817),(1482,62129789435952),(1483,3137905),(1484,1724940787072729168),(1485,3394471156330082484265),(1486,3121511),(1487,3984762463089160765460),(1488,1148520721666203814),(1489,208913383776309),(1490,208914793332796),(1491,208922041262140),(1492,3394471156330082484260),(1493,14056914439506498437162),(1494,208914793455708),(1495,8560329690579020873890),(1496,33249260510085932840009801),(1497,1342130966160039973),(1498,6247665526216056093914274134720536),(1499,1603343596931948585),(1500,210015244632123),(1501,102265051635863),(1502,89463204128341442194341913),(1503,1071984270166532259),(1504,13825949754),(1505,210019539738734),(1506,1531274456545697812),(1507,129758144053359),(1508,1153061708111864030),(1509,202317723713616),(1510,572016529995374614),(1511,128656686538949),(1512,572007733902352406),(1513,3449189),(1514,59380205322276),(1515,32644797429120939409686569),(1516,15705358435),(1517,140204377366747),(1518,32644797429120389653872681),(1519,102266795630643),(1520,3615976216347537907748),(1521,29622077164319030540410921),(1522,1687719),(1523,1396148323769196582),(1524,128655343566909),(1525,596758434119163686108693807280),(1526,96718751551104803404185641),(1527,38387564232380472663433271),(1528,1720444882482872351),(1529,1441184869865873447),(1530,1040435979809480854),(1531,11585127268431583174682),(1532,1040435979876753577),(1533,196819964190758),(1534,981901272838471763),(1535,9445854480807251869865),(1536,7969898772228406386757),(1537,1148548761561784510),(1538,1058450378654703779),(1539,1720444883825385566),(1540,9445854480257496055977),(1541,1148547113099706558),(1542,27985281084),(1543,25703579708),(1544,7822104082230603603991),(1545,855787295844130979),(1546,116560313409685),(1547,13208377722364716834889),(1548,208914793455676),(1549,911217564834510596294926811183),(1550,208913383727133),(1551,1153061707440644286),(1552,486445388564701225),(1553,1153061707440677054),(1554,1071986469458534605),(1555,1058450378654703789),(1556,11363685296194319745077),(1557,8043735249083731468372),(1558,15532428756830967447588),(1559,65289410679062857581273236),(1560,1878051627987542084),(1561,70125667467947571359850649),(1562,1062978720179642575),(1563,1148521271623344298),(1564,9445818463007429746864),(1565,9445818460807802511536),(1566,9445818464106940571729),(1567,169328482099236),(1568,1071983719337287846),(1569,1058467972988494031),(1570,112712626897052),(1571,1008927826794487988),(1572,1603421121025130564),(1573,109411956125732189210689610),(1574,139653681234029),(1575,210015244501051),(1576,115459278781731209726378008),(1577,23891640325),(1578,30830375736082308503060484),(1579,77682376290325531360313508),(1580,13825916982),(1581,128655075156022),(1582,1441184320110125104),(1583,8560293671679284551816),(1584,11437553315291949621286),(1585,1144037465285902431),(1586,14647124667723489001476),(1587,126458199302230),(1588,1531274456545771597),(1589,1630365194897940554),(1590,441397847418904617),(1591,210563054059570),(1592,38387010757986372278476850),(1593,228706942173243),(1594,1914088669464338473),(1595,1878054926186668085),(1596,226503355179049),(1597,1144014369366466619),(1598,7969822190145161461781),(1599,21103076649220553042591711637287256068),(1600,8560329699376322068646),(1601,11437553315291949621270),(1602,3137857),(1603,12212086874558538317828),(1604,15121652085187000624538223610226065412),(1605,13208440772759499759657),(1606,968378385838825625),(1607,2089281327771039405301756061679620),(1608,999917878961954969),(1609,569483248557709473859642834972),(1610,132507192090771),(1611,6198790602642570936341),(1612,14351949740946371952644),(1613,1116993324109840424),(1614,881506398395621404264207106084),(1615,1080990369439539311),(1616,14093884491596361588791),(1617,1085496718383702214),(1618,128657827389637),(1619,1603340845535633449),(1620,77380144799411771899814089),(1621,15532464787827211018276),(1622,1896069325031907378),(1623,1540282755446382614),(1624,12544200348022356746265),(1625,1603340846676647972),(1626,12544168821175362166803),(1627,1720444884026613839),(1628,16644915299),(1629,1391674414445535273),(1630,1117021358972084335),(1631,1144031961552691283),(1632,102266125508775),(1633,1080992568462794863),(1634,1085498367583903945),(1635,1477227411921223688),(1636,10330559518033947336712),(1637,8855491096657959706676),(1638,128654940856372),(1639,2210975779348430969703239660912644),(1640,93090424327065744601022489),(1641,255041340459950029028301619241),(1642,9445854489053589078169),(1643,197368914526258),(1644,1144038015377268862),(1645,1121518367435841689),(1646,114851937724944148462698500),(1647,136901614297225),(1648,14757800599428658323474),(1649,62126366826537),(1650,69521425950597087592202390),(1651,1117019159948812395),(1652,23958749244),(1653,16644685970),(1654,113260973146152),(1655,230284051237417362433687814148),(1656,13825900596),(1657,77379554481080115716653208),(1658,25501851693),(1659,14020939660391073857581),(1660,12765556773307848146970),(1661,8486331036854419472534),(1662,1080987064394965099),(1663,767561210961707746907247755289),(1664,128106796474565),(1665,1121527164602867913),(1666,1540282755446382662),(1667,208914793062453),(1668,13624737989),(1669,943375599862390902384969048114),(1670,1085496718383702182),(1671,15532428756830967447572),(1672,1612349146650714147),(1673,562167573737144375381204210022444532023300),(1674,10920972421984172711944),(1675,208914793062445),(1676,208913383776285),(1677,15973802190),(1678,1040455223880638665),(1679,1878059875398467634),(1680,1720444884228071486),(1681,188022327492615),(1682,1603343596932210761),(1683,202317723713553),(1684,4169446090902021226537),(1685,9445746397715736297553),(1686,14094366441079263076446),(1687,1062978718233223331),(1688,117661368910023),(1689,99135717629538678218235929),(1690,11806425148020893351983),(1691,187473309876274),(1692,3121467),(1693,14056842373115293614154),(1694,83418980863148113956872210),(1695,1117010363855659087),(1696,1720444883556851791),(1697,1008905283852820539),(1698,1042367577930015173592267931652),(1699,11363464596172608577555),(1700,9187518980837935972488),(1701,11437233557518980341782),(1702,11363640238757300838436),(1703,1148544913002586302),(1704,15532644931812305838116),(1705,3023205),(1706,1607847196761096233),(1707,572019282264227881),(1708,231454445838377),(1709,117658147291287),(1710,170980635459634),(1711,1896069325300359218),(1712,231454446207044),(1713,209464213651524),(1714,77380144799410672119652512),(1715,574473699433001613256558190728),(1716,72846340934460285912662152),(1717,215427259018350419494434127897),(1718,2089303612203088261587729672962052),(1719,75264524574546076341141640),(1720,31133455808773400576704534),(1721,65289890294415920855195784),(1722,1080970574069645421),(1723,1724175665335251888982071854546948),(1724,14124447072712326717601454937149063172),(1725,4685914397519326462002),(1726,242662544862056434120058617881),(1727,1153061708111863998),(1728,209464213282857),(1729,1720444882751512631),(1730,4169450583507002105897),(1731,23958749237),(1732,990912328102273171),(1733,29621892683360896285032473),(1734,9187559514883781984309),(1735,28186607676),(1736,26297272829386279717584921),(1737,245135098992517561557031370756),(1738,3394471156330082484244),(1739,7248191529),(1740,1715905546915610656),(1741,23958790197),(1742,1751954682080706564),(1743,1085496718316462281),(1744,11437553313642615029798),(1745,25502253115),(1746,1657439573716639852),(1747,102770500975310554949681181),(1748,103366957998188231062380569),(1749,12175256455500821782597),(1750,208914457731149),(1751,7748194932568920649095976520384518),(1752,3121473),(1753,1071983718800384166),(1754,117572721930475793989894150),(1755,8781690619463535493282),(1756,119989023854011543407607812),(1757,21542830140),(1758,486422848643465264),(1759,1396163716932083743),(1760,1896075923175522374),(1761,8633923006041897058458),(1762,1441185969377550384),(1763,4685882870122777395253),(1764,96716353217666192903561253),(1765,1724948479962685481),(1766,508967238280585257),(1767,1148548761762881719),(1768,1013430327111508121),(1769,1148550411768807614),(1770,210015244001311),(1771,1148547112294277310),(1772,8707921669664318021834),(1773,1540278907021344790),(1774,208914457780309),(1775,62128984391748),(1776,1711429987989151829),(1777,15436726374),(1778,23891632164),(1779,1085497268340744399),(1780,986391685037899923),(1781,11806195463340117188633),(1782,1441211808303480877),(1783,122060556427339),(1784,215427259018350417844965285913),(1785,32644613074284487991795737),(1786,1058467972988494019),(1787,11437553330685045260313),(1788,1657386792527847503),(1789,1441185969377509421),(1790,8560262141533687939208),(1791,100065961246871),(1792,1148549310981185622),(1793,72543445140002666189332530),(1794,1008927826794610861),(1795,8633886944255435137076),(1796,140204444491991),(1797,131953878474810),(1798,572017632996999260),(1799,999917878962151625),(1800,121508518387858),(1801,1153061708111790287),(1802,1153061708111732943),(1803,1008928377020252357),(1804,999919527357005970),(1805,123159933780061),(1806,62129319936068),(1807,195720318345284),(1808,107603253418801853084631092),(1809,100066832883765),(1810,837761893560393765),(1811,486442642000461874),(1812,77078208559968388015382729),(1813,1053963822665654466),(1814,837769598329061427),(1815,75264524615078472987492548),(1816,3984960641266256355401),(1817,4058770141606545268804),(1818,4058770141606545367113),(1819,11879669928),(1820,16711794740),(1821,38387379751426188376612932),(1822,8080592741425252483229),(1823,16711942196),(1824,572015983460802601),(1825,27985281083),(1826,209465488687163),(1827,69826236891195),(1828,130857454854367),(1829,1144046262183952436),(1830,4058770141606411051078),(1831,199025228628075),(1832,1121520017173307590),(1833,1896066026765459524),(1834,1715922041402204228),(1835,69826371223611),(1836,6862999513179251114036),(1837,119860459299015),(1838,9187528011130492125392),(1839,986405430141468826),(1840,75263602169766953224446100),(1841,210563859537958),(1842,121508518387863),(1843,77077212341207866380173498),(1844,631421661544606689548570247354),(1845,15571148966),(1846,75264155603631956639121576),(1847,21542830139),(1848,1144046254264148023),(1849,113262449844374),(1850,1387141674135920659),(1851,1148541614467752126),(1852,130857454854350),(1853,9408884439712907468966),(1854,8670956115124821655739),(1855,855787295844180131),(1856,60480320667690),(1857,1144041311764275363),(1858,963870384338944063),(1859,145655974592827369775372087065332959723524),(1860,1396148323769294886),(1861,1071985917487956135),(1862,1153061708514181271),(1863,3615985224646505578546),(1864,963885232645791938),(1865,940929338725069448447871377458),(1866,9408956502255888744638),(1867,14362984534),(1868,127008023044258),(1869,508967238280642601),(1870,1040435979809628329),(1871,71335294313373298058428578),(1872,10810134324956612395012),(1873,9445818464106941382824),(1874,131407411994775),(1875,999917328065290387),(1876,13208350698567593484326),(1877,1085494517078212771),(1878,127558852657350),(1879,1441185969377550368),(1880,32644133346334285865828377),(1881,1071986469458632899),(1882,9408879922918737649830),(1883,1711429987988889653),(1884,77380661308245835431469209),(1885,14056698240332883968026),(1886,3984775975537310318618),(1887,8781690619464139595927),(1888,508967238213476393),(1889,6715299436706505596949),(1890,1860040527677186067),(1891,119988322832710093093519364),(1892,132507192090775),(1893,1053963273782206618),(1894,13208350698567593484329),(1895,2974055),(1896,1035947767908507733),(1897,117659959255191),(1898,8892402629446632571036),(1899,1071985918763180234)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475943,get4 s2475943 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475943 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x117c09c821719dd 0x197432d869f0d3a 0x3b6634586ca842f 0xb640f181df046d) (w 0x39403381710202 0xf6c179811d0aea 0x135425b86870942 0x1114192838f1642)) (q (w 0x1b4428283f9089a 0x155c1a38019002a 0x247447389a883bf 0x1b520f1c76d12ca) (w 0x114435c4edb9176 0x77c2ab8edd8a0a 0x77c1778b2083bf 0x3b7e192850483bf))) (q (q (w 0x77e0ef86830aae 0x632770cbb71251 0x61c2dc4ee39d06 0x7041a64ee39dc6) (w 0x68c3444ee5831a 0xbcc77185d11dca 0x3b8e282850b08ae 0x26e2772c8bb0b41)) (q (w 0xf4c7714ee78526 0x77c00c83250722 0x273469089d49dc7 0x3b94774c7dd14be) (w 0x70c0c6818f13a2 0x1662772c5cf0baa 0x16043588eeb959a 0x1972776c9d31396)))) (q (q (q (w 0x1ac441b8a65197a 0x8dc1268ee91892 0x63c77485a0997b 0x22ec2998329197a) (w 0xca429988bb1dda 0x1414772838d00ce 0x77c19483751a5e 0x2c84177811d05e6)) (q (w 0x286c2d04cbd9dc6 0x27441948ee90e52 0x286e2e286871176 0x68411b81dd0319) (w 0x100c1ba8a1b0ba2 0xfe41c7811d00ce 0xbcc1778cbd0032 0x7760ef8ee31642))) (q (q (w 0xf640ee8ed90ae5 0xfe42818445071e 0x77c00c8b21197a 0x34bc328845883bb) (w 0x32f669689c09437 0x84476d89bd1066 0x286c2a48d2f0a66 0xe4421283d30b82)) (q (w 0x77c00c8393064a 0xe844c441df83ba 0x9941a74a1b938a 0x269c50d87e0869f) (w 0x22ec4e989c51396 0x34b60db8b808fc3 0x7760ee868303bd 0x77e12f86cd0ce9))))) (q (q (q (q (w 0x3b665e98b891399 0x155c4ea86b1106a 0x34bc19485050a66 0xdd419283910b7a) (w 0xe42771c1dd0032 0x77400c8ee30b8e 0x63c52981e29dc7 0x1284394818d01fa)) (q (w 0xca41ba81730d0e 0x39400c838f05e6 0x15ca529c015068e 0x2f640e68a530d8e) (w 0xf6c2de85cb096e 0x1134222838f07b2 0x155c4fa89f707f2 0x2c8408e8019068e))) (q (q (w 0x294e67389cc839b 0x271c4328acd1711 0x27541948ce7939a 0x100c1c785bd06ea) (w 0x73400c850507f2 0x2732772c1dd1dc6 0xdd46978a299452 0xca4358883517a6)) (q (w 0x7740e689d50a66 0x7367718ee5089e 0x2e244a5819b1265 0x3b965ec81dd8b3a) (w 0x1a0c0e64ee997a6 0x155c28441cd9dc6 0x18c090834b1dc7 0x6400a8393064a)))) (q (q (q (w 0x11dc4b54eed839a 0x11dc4d34eef92da 0x161c2d44ef19332 0x40c0a280c29de7) (w 0x305c49f41038202 0x5164a489431296 0x2b6277ac019071d 0x1a0c4df4ef784ce)) (q (w 0x3bd41ec85751df3 0xfe42228121027a 0x542ab85051642 0x25e2590ceed039a) (w 0x4fc0904eed8dfa 0x3bd61498976827f 0x3bee37e897b12e6 0x7360e68b210695))) (q (q (w 0x1f7452f86b113a9 0x3bf667389d49643 0x281a183c307129d 0x31240db87dd148a) (w 0x27244e789d312ce 0x355c4e64eff9272 0x3c064ea89d1126e 0x8da257c0cd095d)) (q (w 0x31344234f038342 0x25444b389391392 0x274c6cd8c48908f 0x7340084d9b92a2) (w 0xf5c2128394839b 0xe5400b88889e0b 0xa4c4e84f078722 0x368a784c9c713aa)))))) (q (q (q (q (q (w 0x22ec34f4f0b93ba 0x3c3e4148da29e1b 0x166459e8a1d1dde 0xb242dc85d09e23) (w 0x26e04d813e9e27 0x26fa09fc4771a51 0x22241c94f158a92 0x27f278bc013001e)) (q (w 0x3b8c28480130a96 0xd2c19289f51e2e 0x28a65908a289e33 0x26343ee8a45182d) (w 0x274c62489ab1392 0x2c9c4b24b21939e 0xab44b24f1b8ede 0x3c7e0db8a069e3b))) (q (q (w 0x173400d8ced1bc6 0x291467585c70b82 0x1ff42fc88c30fba 0x3164009800f0722) (w 0xc941ba834713ea 0x3c8e0078cea9e43 0x19d2792cedf1e2a 0x115c3458f2784be)) (q (w 0xe5400980650a0a 0x3c142e385c90722 0x33ea794cf25064a 0x142c08f86930076) (w 0x366c41986b099f7 0xdd434282111db6 0x3c9476f85330652 0x3c00d4d9b9e42)))) (q (q (q (w 0x36de2e18db69db7 0x3c640e68f291b35 0x3b7e42a88709b37 0x8da78cc2b90039) (w 0xc8c11b4f21834e 0x19b633685cb034e 0x5c407d829f1e25 0xd2404d87e30aea)) (q (w 0x1a1c34186b90cda 0xf6c04e811b00ce 0xe3c03a820907b2 0x11441b78445089a) (w 0x7342828bcf083e 0x361207dcd9b1d96 0xa456c429f862a 0x1f743bc86870e52))) (q (q (w 0x1ff42fc85810b32 0x155c009800f1782 0xdd4765810701f6 0xd2c6cd81cd0652) (w 0x19b61db803e81f7 0x12dc43c8ad981ba 0x3c42a4f138972 0x38ea792c5530026)) (q (w 0x262c4d489c70bf2 0x381c4a44e3b939a 0x274475b894e9c0f 0x24f275bc979139a) (w 0xdbc03a4e259c4a 0xdd45144f29979e 0xd1c34185330652 0x152c00988109453))))) (q (q (q (q (w 0x28a41a6850513ea 0x3b2c08f8f290a0a 0x3ee6cd80fb039a 0x265448784af1331) (w 0x265c4c7895712fa 0x273c2fa89d2895f 0x257478f892e9453 0x366e4de89b91376)) (q (w 0x22064ac88811255 0x2b6625c8ad9096d 0x24da665cccb12a1 0xc1e4bc89d5060e) (w 0x37fa32ac6551a35 0x3c7e25f84b709a6 0x3622795c2671d79 0x1412796c00f089e))) (q (q (w 0x142a794ca1f1e52 0x1412797c3251e2e 0x3cbe1928f2f1686 0x27f20f1c7df03c5) (w 0x1a0c6754f318026 0x3cbc799c9f7001e 0x3cbe1a581cd01f6 0x195a621cc43001d)) (q (w 0x1d440785c70b82 0x115c00983911e6b 0x362428285e70d6e 0x3cbc07d81cd064a) (w 0x3f40f185989e6f 0x1a1c34184a10e52 0x15cc00d81730c02 0xdd42f486b50c7e)))) (q (q (q (w 0xec25e80390652 0xfc2538de30afe 0xd1c6fa8075007a 0xf5c565820100c2) (w 0x3ec7978a1f07b2 0x3cd42f440fd839a 0x14141008d0901fa 0x7346fa8a1f1596)) (q (w 0x3f679b8f2f01f6 0x258c49a8dcb1299 0x20cc544869f0c02 0x152c4ed89fc83c7) (w 0x3f407d86b70aae 0x142c17985ec8d6f 0xa4c6f14f359a12 0x203c2e385c10036))) (q (q (w 0x3cd41c480751016 0x3f479680fb039a 0x3ee35b8f371e5e 0x2c2207ec5570025) (w 0x14320e6c8bb17b2 0x28f400b86b79c22 0x384607d8b09864a 0x7362e385c10399)) (q (w 0xdd470880131e2a 0x10a41ca8a3d0a1e 0x2d6c4d44e1181f6 0x3cbe3f28a6d1336) (w 0x2e2279acddf13a1 0x3cde2fc8f0f143a 0x384607d849f1c21 0x2c2279cc6fd12e1))))))) (q (q (q (q (q (q (w 0x4a584c0fb093e 0x3cee51e80191686 0x14841a5855713f9 0x384407d8b091e76) (w 0x3cee22b801293fb 0x384458489fd13b6 0x2744760894e93fb 0x5144a64b09926e)) (q (w 0x38464328994828b 0x3cf64a68bad1295 0x38464cb8e111339 0x1ada79fc52500cd) (w 0x253a7a0c017080a 0x195a7a1c9791746 0x13f627e85e708ae 0x195a7a2c2f30a19))) (q (q (w 0x8042f485ed0806 0x3d1e51e80fa8caf 0x3d1a7a4c555096d 0x3d227a3c0fb093e) (w 0x3c927a5c55516b2 0x172c1c74f258022 0x155c32384589e9b 0x3c540094f4f8026)) (q (w 0x4a7a9cf471ea3 0x281477e4f5588b2 0xdd47a9850d05e6 0xdb47828f4f0652) (w 0x16f44fe8f4706de 0x3d3e07d8429072a 0x3ea7a9c2010bd9 0x16627a7cf4f093e)))) (q (q (q (w 0x3cd2797c8bb1e5e 0x143279ac9cd0b02 0x17b44ed82f31e76 0x3d3c79a49db86de) (w 0x276c07d850f06ea 0xe3a79dc9fd1e8e 0x127c1c94f4f8b8e 0x152422c4f578852)) (q (w 0xdd40e683949eb3 0x3cec07d84290a1e 0x127c4fe8f4713b6 0x18b44e540fb81f6) (w 0x18744e141cd938a 0x4820e6c1cd0c46 0x397c2ab89db801e 0xe3c1c886c100c6))) (q (q (w 0x27f62de86431a12 0x10a472f89f513b5 0x34241c7839100c6 0x287478789789e77) (w 0x26ec2fc8b891e1f 0x28f419285050a96 0x3c3a7a3c3750d0e 0xdd44e68ee50bf2)) (q (w 0x27f479d85cb1e8e 0x21e415449fd81f6 0x28f279dcbe51e1f 0x1b1c2b98f478a42) (w 0xcc44ba4f5b8a96 0x3d7e43289ba9ebb 0x34241c784290a09 0x3bb63438eec9ec3))))) (q (q (q (q (w 0x3d8470b85cb13fa 0x3d962608aa69ec7 0x253c2c085f91605 0x2c0e4bc89cd126e) (w 0x540d3820918ad 0x4f419180670242 0x172c65485750d0e 0x107c222832507b2)) (q (w 0x14142838f61179e 0x15ca0d3cf631e8e 0x276a7b1c3d907ae 0x3bb42df8e3b0aa6) (w 0xe444ea80631cbe 0x38ee1ba8d09071e 0x12ec2af845703bd 0x142c03180651776))) (q (q (w 0x3bb451e8393064a 0xf641e983d70b96 0x38ee0d389fd1c76 0x15245e789db0a15) (w 0x22dc56688be9ddb 0x25e44e689650bf2 0x18c77648b793aa 0x69c71d8f47071e)) (q (w 0x2e243168ad6959b 0x275429989cd138e 0x69c56685bd06ea 0x21e415241a793fa) (w 0x35fc68488ae93fb 0x2f7c7164acd8b7a 0x18fc68485e695af 0x3cc0ba4e2d834e)))) (q (q (q (w 0x3ce030814f1982 0x3b540ff81cb1e1d 0x1a1c250832301e6 0x22bc2f483250a06) (w 0x27dc31f8dd30d76 0xf641eb8f5b0b96 0x3ec0d38acd1c5a 0x2c8c78d878681e7)) (q (w 0x25944a7832b0566 0x4040628979126e 0x5d616c816502ea 0x3b5404f81ff101d) (w 0x5d46b9814f01c6 0x1a1c250832305b2 0x179c6e983250a06 0x3d6c2e583db0c7e))) (q (q (w 0xf641e98f4907ae 0x3cc07d81a71c5a 0x18f42f340e39eae 0x3c8a079cd090ba6) (w 0x5d62f3814f8806 0xaa416cc8cf18b1 0x3b2424c8ced1bc6 0x186464a864117ca)) (q (w 0x3ec07985bd02ea 0x812071c0e3034e 0x107c2858121002a 0x38c7a6806300ca) (w 0xbaa071cf57034e 0xcdc4a940f38616 0x69e2288bce82eb 0x1ab21e9c4771679)))))) (q (q (q (q (q (w 0xf6e4ea81cd1dd6 0x258a250cf1d129d 0xb2467948af8526 0x14cc45b8bf90d96) (w 0x173c68483750a0a 0x22de2a384b68b9f 0x69e36081a70a09 0x391c4b84acd97b6)) (q (w 0x276a6b9c9d51176 0x142c2998d730a92 0xe4c19280630a0a 0x38ee3658f629c5b) (w 0x1952775c5d51e72 0x1a1c7758f390a92 0x174407d8acd1c5a 0x3b644134e2d81c6))) (q (q (w 0x3d5c5664ed99d6e 0xc943438ed8959b 0xdd47b085050b8a 0x14cc6b94ed99eae) (w 0x173a6b9cacd1db2 0x173e1c78063084a 0x173c2e28bd907b5 0x2f3c2858f17093a)) (q (w 0x3b642998d730a92 0xdd47ab8e2d159a 0xf6e07188bb01f6 0xc9403280110409) (w 0xc1a102cc350726 0x81407d86871816 0x12761ed80e30ba2 0x30d46bf86b31a35)))) (q (q (q (w 0x173c34383068b9f 0x174410280fb093a 0x276a183c3db01c6 0x34241c78e5f00c6) (w 0x12762e28c35040a 0x173e07180fb1d29 0x1ace4bb8ba31299 0x632566c0e31e11)) (q (w 0x173c56641a18342 0x2f6c1ed8307093a 0x4444984988b9f 0x3c22449c00f1bc6) (w 0xf6c183849d0b9e 0x4f44ed430781c6 0x141c1ec83d70aea 0x3d1c2a589f71ec2))) (q (q (w 0x3d1c71d8f6087af 0x38c1ed830707ae 0xc2434387d68b9f 0x3c0088bc10932) (w 0x15240718205093a 0xf6c18383d70b9e 0xf6c18383d71e12 0x9b44b240e381c6)) (q (w 0xc1e1958956840b 0x257a1ebcea1033d 0x27821edc955162a 0x90c0fd4197832e) (w 0x2ca2175c2eb05ce 0x127648d89631436 0x173e4d18b65122d 0x276e4dc8adf1305))))) (q (q (q (q (w 0x141c2858557179d 0x100c2a48504959b 0x2f04627849896cb 0x37662018dd89ae7) (w 0x2672716cbb912e1 0x28a46d14cbf997e 0xcc44b94a2992f6 0x31ee63d897a9c77)) (q (w 0x253272fc09d0075 0x197274ac9770612 0x151c2824ea18bea 0xc1418a893c9db3) (w 0xc14587893c9dd7 0x6dc5f34eed8d42 0x2a3c5798bb897cf 0x39167228a8e9e1f))) (q (q (w 0x2e52611c6c51845 0x24bc455830504b2 0x338c4a34f17937a 0x3082671c9bd125e) (w 0x24a44a08c218c02 0x25c43428ce29e37 0xe442e385cd1846 0x2522671c0fb01c6)) (q (w 0x338a7a6c931107e 0xe42671c0e30d06 0x3d8e2e08f5b8d06 0x3d9e34c82cd19e5) (w 0x274c49c824112cd 0x2e42120c97b1392 0x188c7604b919bb2 0x25ec4bb893d12ea)))) (q (q (q (w 0x24ea7b4c92512e6 0x25344a48921103a 0x9047b48309060a 0x207634280e28483) (w 0x3d9c1528bbb0a15 0x338c07d8b910482 0x18c1928f05147a 0x17342e383d90726)) (q (w 0x207407183910b82 0x17342e0881d1df6 0x338c07183910b8e 0x24e461089508483) (w 0x38c3418240903b 0x90603a889281c7 0x2e464e08ee70fc1 0x258a5ddc63f1da9))) (q (q (w 0xcdc4b24c218c3a 0x2562773cce719c7 0x268c49589a51c82 0x3d9e008880e9c83) (w 0xc946c485050a92 0x2e227b4c9bf01c6 0x16044dd4b3f967e 0x28f43428f689ed7)) (q (w 0x3db60ef85d49ed3 0xbf27b4c6871ed1 0xc5460c4f6f8406 0x3dce3fb85de9ee3) (w 0x3dd64d28a931231 0x258a7bbc33712bd 0x1d432a4f799ce2 0x273418a8b3e9ef7)))))))) (q (q (q (q (q (q (q (w 0x17041c84f7d929e 0x17d45d58c189eff 0x258c5db89229757 0x7f40c64f8184ca) (w 0x1ff4595880a9f07 0x155c7b34b2b8036 0x14cc5954f85834e 0x3c02595c3751e52)) (q (w 0x2e347864f0186ea 0x114c22b85b89f0f 0x3e2e0e180111f13 0x3e365aa861d152d) (w 0x3c042e28f8b1ec1 0x3b2c08f8f851656 0x3db2595c0e301f6 0x442a48645084a))) (q (q (w 0x2f6c407838f00ca 0x3d8468485bf1b12 0xe3e0718b2b0b7a 0x203a212ca1f101d) (w 0x38c2128b2b9e5a 0x3b2e6c4880e884b 0xe3c61a80110849 0x109619b8960871f)) (q (w 0x141c20f811d00cd 0x3294765441f8a0a 0x2732780c0e31e52 0x155c0084f6d967e) (w 0x3c0407d81a71f0b 0x3e2e0e686ac834f 0x27344e3862d1461 0x14141f489d5129e)))) (q (q (q (w 0x69e1c781a71ed2 0x69c7808f150021 0xe3e59f89ce834f 0x1a7c780c5f91375) (w 0x100c50f8f669e2b 0x3e3e0d380e30a0a 0xbc628582f10bd9 0xbc42818f6f1655)) (q (w 0x140e28182f69657 0x3e3c07180fb1d96 0x3b5456984989d97 0x30147654bbb9776) (w 0x2cac0d380e301f6 0x69c07180fb1f1e 0x1940318bba834f 0x1d47b085331e9e))) (q (q (w 0x66c52c87dd14be 0x1f441ba8f690fae 0x36242e487cd0b76 0x69c07185c71a12) (w 0x2cae07d80e3180a 0x140c6c48f630481 0x3ec0718c05034e 0x3cb440845039656)) (q (w 0x30140d385031846 0x2b2a281c0fb01c6 0x38c07d8503184e 0x2cae2e38f5a8a07) (w 0x69c5ddc6830649 0xbc628180e305e2 0x1f3467d8d2d1025 0x36243fe880b0fa2))))) (q (q (q (q (w 0x85a281c5bb0b92 0x1f6c2458829100a 0x17047bf8a1d0fbe 0x18742fa82411186) (w 0x1e043d4801b1016 0x36241ba84e50ffa 0x297c65e4217994a 0x17344de81dd0fba)) (q (w 0x15242dc8b9117b2 0x4422984570aa6 0xdd459582171826 0x186444541dd8a66) (w 0x1f4435d85f90742 0x171c2dd86c30fb6 0x17d46c388c28fa3 0x1f5c40b87d10036))) (q (q (w 0x155c2aa80110ffa 0xdd46528d8903ba 0x3ca473f841e83bb 0x38c7b480fb03ba) (w 0x85a0eec2f1034e 0x85e65285330a06 0x3c342fa89dd1185 0x155440b87d10036)) (q (w 0x36241ba87fd042e 0x31147a74217994a 0x774652850b023a 0xbc40718f69034e) (w 0xe3c0e68f86883f 0x3d8c2998375083e 0x69c0ee82f105fe 0x69c07d82171f0a)))) (q (q (q (w 0x38c0ee82f105fe 0x7745dd850483bb 0x376400941a7834e 0x85e576896083bb) (w 0x115c33a42f194be 0x4c12f841f8892 0x1f4623b8b148a07 0x69a3ebc5490025)) (q (w 0x2d547bc480b9ea2 0x8da40bc6b1042e 0xc545b9488b85fe 0x25040cd89289187) (w 0x25ec182838e9657 0x15de2bb8574871f 0x69c1b7880b0a09 0x1ab431682169017))) (q (q (w 0x2eee3eb81a6842f 0x202a613cf070a15 0x1a2c2814ca58d06 0x154c00945038b92) (w 0x19428181a6997b 0x202c2e38ca5072a 0x265c00e89188a07 0x261c49989a51296)) (q (w 0x22fc6538932803b 0x329445f894a994b 0x20d467dcbd3194b 0x2f642cc4d2d9176) (w 0x3e2c41a8bd31176 0xdd46db8eff06ea 0x209a6c4c36d0032 0x170c5c84cfb99f6)))))) (q (q (q (q (q (w 0x17040244b918b9a 0x30c07081cb020a 0x1a4c34282a50546 0x6400b8d890d22) (w 0x142c08e868302e6 0xdbc00984570aa6 0x4c2a98b910a66 0xa4c7bb40c386ea)) (q (w 0x3ec06140e19ef2 0x69c28181dd1016 0x30e0d380fd1776 0x358207ec6851e71) (w 0x1a2c2be4b9197b2 0xf642858121027a 0xdbc00b8f05184e 0x1a1477d4bbb8d06))) (q (q (w 0x2eec61385cd0b82 0x69c1b7880b0d06 0xe525ddc0c30a06 0x4840318c278d06) (w 0x3c5c4b84acd959a 0x308c56685cd0b82 0x5c07d80c31776 0x140c0d381dd1016)) (q (w 0x30e0d3836f0a0a 0xe4c27f82270a51 0x30c07d80e30852 0x140e24f80c2834f) (w 0x202e2fc8d81165d 0x253c4bc830b1ed9 0x69e3eb81a6959b 0x2f9c4aa4bbb937e)))) (q (q (q (w 0x35864b48927130a 0x30c21485c7184d 0x1a0c5dd4c279776 0x81c17c80fc9b03) (w 0x17342e0806109fa 0xe4c1ca85310032 0x10a407d81a71b02 0x69e6138bbb0186)) (q (w 0x10a46c080130725 0x69e0d385570186 0x24a44cb8ec11281 0x2eee2e3839489fb) (w 0x12f2613c5c10729 0x11626c0c03f0076 0x19ae32386bf0cd6 0x261a35fc46b1eb1))) (q (q (w 0x362677985ad0742 0x255a35fc6bf0025 0x3d226dbc929036e 0x3bca60fcc1f0ad2) (w 0x268c4d28959036e 0xcc463d4dd99256 0x3b2e18a894e9cff 0x5c477382c50545)) (q (w 0x72c35f86650af6 0x3ec1ba89d51efa 0x641ec8f051a02 0x385c29280671ea6) (w 0x172c1928393034e 0x140c0618429072a 0x143400b81211e12 0x69c70b8525064a))))) (q (q (q (q (w 0x30c21485030726 0x1996335801287b3 0x3d4c3328bd91e5d 0x19c192850f06ea) (w 0x34041ec8c1f0a4a 0x140c1c981a71c2e 0x48407d80c30852 0x69c70b850d0a4a)) (q (w 0x10a41c98017064a 0x3d521ecc5030186 0x14940338f530ca2 0xc9468081a71c2e) (w 0xf645dd83931e0a 0x199628180c30852 0x385c28685250241 0xe4c00b8325034e))) (q (q (w 0x199428180c30852 0x19946118e168ccb 0x140c0d380fb07b2 0x19c7a98f3481f7) (w 0xe542de8e170a4a 0x69c2878375064a 0x140c061842901f6 0x140e29089be87b3)) (q (w 0x38c00b836f0d6d 0x38e0d380c307b2 0x3ec071849f184d 0x2732061c0c30852) (w 0x4a071c9c70426 0x47c0fe803f076e 0x8c419340fb8a1a 0x22e443b8218834f)))) (q (q (q (w 0x1b6c3a5436f91ea 0x19960328e0487b3 0x1d2335c3ff0025 0x21e467246b787fe) (w 0x148c79f46bf8026 0x27a64f480749777 0x3062004c00905ed 0x89c0044c279512)) (q (w 0x53421085308013 0xbdc28685291776 0x339608f8a1f044e 0x1774680c50f1bdd) (w 0x38163c9874e9bdf 0xb8a57acaf50d5d 0x1adc4fa4ed58aae 0x3b9e7968a1e8d6f))) (q (q (w 0xbd2671cce313a9 0x7343574efb8452 0x3de43118f769dff 0xbea782c6b10d5a) (w 0x1e441a045e58bca 0x3c1e0b58a088683 0xb920aac15501dd 0x55278bc30b04ce)) (q (w 0x7c45e3415582be 0x1df441a82e50d5e 0x3ca608d8506978f 0x1432796c5f1178d) (w 0xf5425c4f2f8286 0x1c24443d5897e 0x16262c485a68913 0x3a6a79ac0d70075))))))) (q (q (q (q (q (q (w 0x1fec41b4e9b860a 0x55c04989e49e7f 0x24e1368ef71662 0x279606e83ad007d) (w 0xb8641982e1184d 0x2c4c2878e4f0a09 0xf7c07b84a2984f 0x199c09e80c302e2)) (q (w 0x13542908ca90aee 0x309a727ca7108e6 0x3792613c7f71512 0x14846544f4f8336) (w 0x178c2fe817e9ea3 0x9dc00183f10bba 0x178e132878e84ef 0x9da2fec13d02e1))) (q (q (w 0x36aa13bc7910e92 0x4e421d8c87990e 0x2cbc51984170436 0x2f4c7068de51712) (w 0x20cc3fb8a89106a 0x10f46d541398d5a 0xe1430585988437 0x1eb603c87ac9eab)) (q (w 0x37ea039c31d00e5 0xd42d5425584aa 0x148c2174dfb806e 0x3d8630783fd1eb7) (w 0x39f27b1c41b0b31 0x18dc5fd4f698642 0x446c041b5836a 0x12e41d883ad01ba)))) (q (q (q (w 0x3dbe2648d81896e 0x3d827bfcf550de1 0x34627c2c60f0186 0x10d42d34d198a3a) (w 0x33b60078cec886b 0x4425180bb007d 0x4f40618e4f02e2 0x15dc5b28df50cce)) (q (w 0x13542908a711952 0x32a62948aca8aef 0xbec40785011a5d 0x2eec1008a051bd2) (w 0x14142018cea9f0f 0x33ae1908f87143e 0x1b5c6b6837d0e45 0x1e4413a827307ea))) (q (q (w 0x150423b89e1101a 0x2f9c4b28f6f1352 0x18dc5e9876f1eaa 0x3c3c41388210886) (w 0x230443f84e50d42 0x14cc2eb857f11fa 0xb9a7c3c979060a 0x27840ad82e905be)) (q (w 0x206437b86f10e9e 0x9a7c7c7df0ef6 0x25927c8c81913ba 0x15045f389a91ede) (w 0x18dc7c789e10eda 0x230443f8aa10d5e 0xcc429985d711fa 0x3dbc69f4f93860a))))) (q (q (q (q (w 0x2f9c0da89651f1e 0x20d4419876f16ea 0x147428d86f11f26 0x25e419883051f0e) (w 0x23f4460887f19d6 0x26fc2998f910bae 0x3e144df4d3f9336 0x3c8a237cd3f08de)) (q (w 0x11cc7c28ceb0a92 0xe8c3914ceb937e 0x9d413986db06fa 0x1c8e2bf84770f1e) (w 0x169a69fc5471edd 0x1c8c1fa843b0c6a 0x1ebc4b28d3f1352 0x15437989bf17ce))) (q (q (w 0x20cc28e876f16ea 0x313c722860b106a 0x11bc67589791c8e 0x230443f84e51f22) (w 0x175c2bf893711fa 0x11be4e385d31336 0x1c8e31a83a50b4d 0x862237c68708dd)) (q (w 0x338c5c28ceb8ec6 0x23f4460887f12ca 0x3e1619c87ac9edf 0x3e5e4138f958432) (w 0xdf413580b1032d 0x32ac3ac828d036a 0x15fc7cb876316ea 0x1a820cbcf910336)))) (q (q (q (w 0x3e6628d8f5513ba 0x14fc2a08477032e 0xae47b78d3f1352 0x23f4460887f1d96) (w 0x266c4a7819b0afe 0x28020cbc9bf126e 0x1d64146837d04d6 0x28063b18cab0f2a)) (q (w 0x280441a8acf1f2d 0x26a423b8f990afe 0x15fc47e88c110fe 0x34fc4df4a019336) (w 0xae47c88f6f1402 0x66c4e385d31d96 0x3a69fc937129e 0x34fa545c11f1516))) (q (q (w 0x11bc4e385d3032e 0x14cc2bb89be832f 0x14845b28f229a7f 0x36042a98f229f33) (w 0x3d142f544c38986 0x360679184030c82 0x3ace30a8eb3101d 0x339475986411e45)) (q (w 0x88c0ef4d819b02 0x1904234841f0bd6 0x36042af86cd0806 0x3dbc4bc8f990986) (w 0x34fc76582b91532 0x24dc4a7819b032e 0x38a0cbc5d308de 0x309c25b87eb072e)))))) (q (q (q (q (q (w 0x271c4e6862d0992 0x344413b89e083bf 0x1d643fb8b391d9a 0xe1441a883316ea) (w 0x23f44608efd10ca 0x271c4e6862d0afe 0xc645e98f7e84ef 0x17e42ef8e810ff2)) (q (w 0x60c68f87ea883f 0x1d2420f81f91a22 0x11dc13b833913c2 0x230443f853f0a82) (w 0x233c7c8857f11fa 0x9de4e389cd0c5a 0x9dc4d481df137d 0x77e29984e505ba))) (q (q (w 0x77c13bcd871705 0x271c3168e5712f2 0x24dc2e989cd0bf2 0x2ddc07141df9336) (w 0x23f443f81390d5a 0x4e64e389cd0c5a 0x38c4df83971c9d 0x271c3168c270fd6)) (q (w 0x139409c8533139a 0x65c20fc13903be 0x2b2a0cbc5d309ca 0x11be4df84699776) (w 0xc842f244c38a66 0x3b2c15c8a008bcb 0x17944a7819b1f22 0x4745dd84690a8e)))) (q (q (q (w 0x26fc4e389370986 0x1a1c13b894e8987 0x1844426860f0986 0x65c2f88937138e) (w 0x9de2e984e5083e 0x146c52f86f11f25 0x3e446d18f871042 0x26fc4bc88fd10fe)) (q (w 0x15dc37e441f9336 0x24dc299841f0d0e 0x2134723812512f2 0x65c2f889c70ba6) (w 0x26fa13bc27712f2 0x4e429981df1ea2 0x199c2e984e504ee 0x69411b4197832e))) (q (q (w 0x77e18f825d0402 0x19a13bc4711ec1 0x474286441f9c7a 0x15de6f380128987) (w 0x3a2e9c15b0a85 0x310c09045e596ca 0x486030852114e2 0x42366c0191d3d)) (q (w 0xe1c3774a019bce 0x1bd40958ce09533 0x1aac31b82ed05ca 0x1cac0bc817b17f6) (w 0x141a095c67f08fa 0x4f65dd8579027a 0x2612176c0750811 0x18c447888b50a3e))))) (q (q (q (q (w 0x17e46138c530c5a 0x2a243ef848b0a66 0x1c8421e83f48a3f 0x203413586d30736) (w 0x6543778c990f4e 0x1c861c1857f00e6 0x19c5008f29101d 0x18440ef427784ee)) (q (w 0x65c299846f03bf 0x287c500880e88df 0x109a2bbc5770a1e 0x209c5e987bd166e) (w 0x21fc1058577161e 0x271c2bf88fd1182 0x65c2e5898b0706 0x2132213c469129e))) (q (q (w 0x199c3348611027a 0x11bc4df8427027b 0x2ee2213c99b0a66 0x1cc430c819f1592) (w 0x182c37b817703fe 0x17946d18079101e 0x21fc0e7805b1bea 0x262c4cd838311fa)) (q (w 0x82c13c89790b96 0xc340ad812a80b7 0x5ec5fd86ab0886 0x4ae395847b02f2) (w 0x1d6428e827307ad 0x2cdc521812b0922 0x2f4c3de8b750ef2 0x139402d88271042)))) (q (q (q (w 0x230443f8533039e 0xe0c4e3857f11fa 0x65c2e5898b1336 0x26fc105827912f2) (w 0x2eec13b412b884e 0x4ac0ffc6cd0186 0x4f421389bf0a66 0x45a095c533137e)) (q (w 0x1df4175815b196a 0x6543dc8c990eb2 0x15fc46084e50e42 0x99c18583830bae) (w 0x21fc37787470e36 0xa2a13bc8fd00e6 0x1f9c4068769091a 0x146c13b859d0fba))) (q (q (w 0xc2c1c1857f0d42 0x2f1213bc97904ce 0x1b6c379851d0162 0x290c23e847b032a) (w 0x2f4c3de8759166e 0x99c2bf8277104e 0x21fc46088fd12f2 0xe1c3068d6284ef)) (q (w 0x109c095894f04ee 0x172c4c5899b0706 0x4ae4e3857f032e 0x3602090c121137d) (w 0x9de2998ca90c22 0x1412090c5330241 0x9dc0908529029e 0x2ce2090c5330256))))))))) (q (q (q (q (q (q (q (q (w 0x1f742a18a45048e 0x2e24719843f02c2 0x23041c18e4d19ce 0x273431685f911fa) (w 0x2f4c59b412b938e 0x177c18e87f90dde 0x53e2fc817f1d02 0x9de5a489dd070d)) (q (w 0x1c437d874f029d 0x1abc21f824702c2 0x1fac41980e31672 0x230443f82dd0a3e) (w 0x18b42bf898b11fa 0x53e4e68277138e 0x1abc21f834107e1 0x1fec52f80e30bba))) (q (q (w 0x209c414882116ea 0x2b345af838106f2 0x1a1c4a7814f12f2 0x17e4316812b1336) (w 0x262c2bf8121139a 0x139446088fd138e 0x162071c1970b96 0x1eb2090cb370cf6)) (q (w 0x21fc35686b10c6e 0x11a2095c8fd1182 0x1f444d489bf0a8e 0x87409588350f92) (w 0x2a245218f550b32 0x15fc3f783830fbe 0x4ae0ef85cb1316 0x3acc3e88a8b1351)))) (q (q (q (w 0x18641948f690c1e 0x1f1c41986ad0d62 0x4ae2e5898b0256 0x26fc2a3805b03fd) (w 0x20d43e487d11352 0x2a242cc85f1189e 0x172c4c583830fbe 0x31cc4cd857f12f2)) (q (w 0x16e4cd812b12f2 0x9ac36d839b0e49 0x1e9c64c83f50f1e 0x1cc0ca86ef0de6) (w 0x2a245218f55070e 0x4ae1c1857f0fbe 0x2a2c2a3813d1d65 0x266c4c587d11352))) (q (q (w 0x25e209ec9bf0652 0x1ac430c813d189e 0x4ac3e388330d5a 0x15fc3f7805b129e) (w 0x23f44e3898b1336 0x172c272887f1182 0x16e2eb80e3032e 0x1ec47283a1079d)) (q (w 0xf0425b412b8102 0x26fc7cc805a827b 0x16e27280e30272 0x38e4b88267128d) (w 0x4e64b682671285 0x1f7c3b08c9d0f1d 0x65e23b8956829f 0x1faa0efc2671019))))) (q (q (q (q (w 0x66c1578c8b029e 0x2e120a7c2650afe 0x27520ffc59d14c2 0x3b14369405b80b6) (w 0xa4c4d342479932 0xc36149899884ef 0x63202dc05b1e11 0x240c12042038406)) (q (w 0x207c65443419136 0xe6e23a83de8703 0xb3c05e816f185d 0x99c5e340bd89be) (w 0x254a1e7c3310602 0x25da213cbb914fe 0x47c03a443f879e 0x147e1008de888df))) (q (q (w 0x25322bbc67f16f9 0x2c9416d443f887e 0x290416d85988bcb 0x39d42f246678afe) (w 0x19a63c488648bcb 0x1972366c0a905b5 0x29943138bfb0476 0x3c40a423b9442)) (q (w 0x1ae2390c0110026 0x3c046d147258aaa 0x9b4173472b92e2 0x155476a86be8e63) (w 0x263c55f897c8f13 0x11dc0ef47ad932a 0x29864be897f127e 0x29fe1ea8ed510f1)))) (q (q (q (w 0x1e22564c9ef128d 0x39ca3c4c55514fe 0x282253fc3471d1a 0x4ac46e4acd81a2) (w 0x3b54791412b91e2 0x2ce65f38964964b 0x26fc592c6c71649 0x21346f34b7780b6)) (q (w 0x9b41858bdc96fb 0xe06201838097bb 0x100c5be8f2f13ed 0x30be6e0882697f7) (w 0x1f6a27fc4ff044d 0x4c30c87fd15c2 0x3a5c0078de30022 0x1432621ced50d72))) (q (q (w 0xc143984c8b8842 0x1daa398c97312be 0xe8464ccbe71446 0x2ce659c89c6993b) (w 0x3b5a654c42d0a09 0x446ba4cb587fa 0x100c4364ce1801e 0x34fe6f7869c99cf)) (q (w 0x312a6bac403103d 0xec47a44c4b8b0e 0x37061f48c4a9b03 0x15d26f7c4551cd1) (w 0x133406f4e3382de 0x11441b980749c7b 0x105c7b14e4f88aa 0x8e40a8874c882f)))))) (q (q (q (q (q (w 0x246211cc35306aa 0x24d23a6c9a51432 0x1022734c96317ce 0x189c5ca4e7388a2) (w 0x32b44d4462784a6 0x368c1958eba995b 0x3c8a746c26d060a 0x339c7914e9f93ee)) (q (w 0x2ddc02d8e9f196a 0x4241358ebc996b 0x1b84003819f065e 0x36ac3d7873300aa) (w 0x312c20883610866 0x1fec0fb8a9f0cb6 0x189c12b8bd314ca 0x209c4148f6d1756))) (q (q (w 0x21fc6d18305172a 0x186c2bf88fd1182 0x4264e685f3138e 0x422399ca2d1005) (w 0x27442e881cf196a 0x200e5bb897909ca 0x3c8a366c0b10d99 0x424401805b0c9a)) (q (w 0x73c4bc89d109ca 0x143202dcb770ba2 0x194a084c5051cca 0x9b41e946539bde) (w 0x26144af85f90706 0x1ae21e9c9951346 0x17e472646538ca6 0x1f6c3fe88150742)))) (q (q (q (w 0x255c64e89289007 0xf4c4e14a2d92fa 0x38d21e9cbd912e6 0x28b4136895518b6) (w 0x3a5c0078802945b 0x171c00880131bc6 0x1ae430c8ed50f12 0x16c341805b0d86)) (q (w 0x200e5178da28f13 0x2dde29183f90a09 0x32764cb862d1339 0x32d64c3862d1319) (w 0x3122703ce0712a1 0x20dc3578e110706 0x2b7c3f58a210fbe 0x18b44d24c4997b2))) (q (q (w 0xf040844e119356 0x132c5538e65896e 0x25042fc8bdc9d3f 0x25ac4cb89571252) (w 0x3ace1c18ee497bb 0x32d475dc5f91cad 0x3af64c3898d12d2 0x265c4ce8c9d1d75)) (q (w 0x84c1c74ebb92d6 0x2e243ee8a450742 0x384472b42138706 0x17e410989ab12da) (w 0xe3e5c88d8e8427 0x3ba470382b91f2d 0x2bac1c7860b0d0a 0x3e4423b83a11892))))) (q (q (q (q (w 0x24cc4d28be91eba 0x273c43b88b911ea 0x3af475d83830426 0x17242e38e9f0427) (w 0x3cda1c7c05b0f12 0x270c4ca89850706 0x16c2e3838f12e6 0x75a1c7c05b0d06)) (q (w 0x75e020833d056e 0x17e43168e5712e1 0x381e1c789bb071e 0x2702613cc270fd5) (w 0x26e41c787891c0e 0x18d4504438f871e 0x37ec3b585a711aa 0x381e73284b88f13))) (q (q (w 0xe3c55785c901f9 0x239450440fd80b6 0x6d43c483a1073e 0x3e3a3c4c57f1bf6) (w 0x1e45268b150c6e 0x2a243c7875d166e 0x15fc3f587f10fbe 0xe845758331060a)) (q (w 0x3846342805a949b 0xf2732c6850df9 0xe0c0eb4ebb830e 0x20343ee8a429d7b) (w 0x2422762c2670336 0x5743c44c999932 0x229c7c88b371b4e 0x297c5228ae70dd6)))) (q (q (q (w 0x1e9442b87df14c6 0x34cc0eb879f0f3a 0xe84198857f1932 0x9b46c547898706) (w 0xae41988cea8f4b 0x22944948941107e 0x2f1a64cc86311c2 0x1fac2f88abf0d56)) (q (w 0x31dc7478b3d0eb2 0xe0c2bf821104ce 0xc145e3c4770742 0xae41338b729b17) (w 0x362c747c92b1286 0x172464c83050afe 0x298463c893e9b17 0x17242e38d8b124e))) (q (q (w 0x146c7cb4c798afe 0xc543738aeb1956 0xe841c18f910572 0x22744b4893d1c4a) (w 0x25b4492896b1dde 0x384463c885b11b2 0x3f474f85c90afe 0x3f602d85c7071e)) (q (w 0x3f25bccb790535 0x270407ec05b0d06 0x31e602d838f155e 0x32fc3428ec512a1) (w 0x24e44ce8c791d3e 0x25ec2e3898d0b92 0xe3c55780fd0afe 0x3f602d868300b6))))))) (q (q (q (q (q (q (w 0xadc06688591165 0x25cc13689a3122e 0x3d3415c8cea90b3 0x21cc49889731c76) (w 0x22ce4a488f1116a 0x384402d89c90b92 0x3f402d838f155e 0xe3e7858b1a81fb)) (q (w 0x263263ccef512f5 0x1804149899d071e 0x1eb45ce8da2871f 0x25a2675c60112d6) (w 0x2c826c5c96d1c6a 0x2c864ce898d0706 0xc344c483830fc1 0x26323f0cb210526))) (q (q (w 0x3b364ce8ec58706 0x3b5e4de82931381 0x1a5c3298e150d7d 0x4476d46979c0e) (w 0x73430d89ce9c2b 0xfc03a839a9db7 0x263454889aa8737 0x185a774c99d1dcb)) (q (w 0x2a9465f442d885a 0x388413387591de2 0x209c4108bd314be 0x32fa552cc791dda) (w 0x2622710cef10526 0x3bd64d389991c62 0x207277ece9513a5 0x207677e8c790526)))) (q (q (q (w 0x105428e851100b9 0x2a941e588330c1a 0xcc41338c77167a 0x26244a6857f0706) (w 0x21ec47c89991de2 0xe3c63c89a713a6 0xe0c59e405d98f2 0x18044ce898d197e)) (q (w 0x20721c7c57f0526 0x393220ace1101fa 0xa4c18689891436 0x2f1c4c4451184ee) (w 0xe3c4d389d31332 0xe3e108830b04ce 0x393250dc7e118f2 0x274c4cc8989039a))) (q (q (w 0x2674726898c954b 0x2a9655282931db6 0x17343488e071435 0x105607e805b082a) (w 0x20845e98b1b14c1 0x18042bf8da3104e 0x264c4de89711437 0x266478d896a978f)) (q (w 0x11dc07187589dfb 0x380a78dc57f1e17 0x3c6c701c94304ce 0x18042e68da3104e) (w 0x173477e89bd12e2 0x1a5c02d4bc7978e 0x12dc1d888788d2f 0x1a5c1ea84cf1e37))))) (q (q (q (q (w 0x33ac4cc43d580b6 0x262453d894c8d2f 0x15fc4bb89a71de2 0x180450d8d8a94f7) (w 0x1a5e30c869714f6 0x3bc449a8c6d1299 0x248250dc57f12ee 0x2a7c2d4826703a2)) (q (w 0x209c5e98b750eb2 0x18042bf8da31416 0x7467018477060a 0x744492829f1279) (w 0x186477e8a1b0c02 0x1ae434b85cd1437 0x2f1c61186c50652 0x16c70880fd07aa))) (q (q (w 0xca450d43d5882a 0xcac04944158d72 0x12260ca84888127 0xf5602d868307a9) (w 0x286e43c800f0205 0x220240dc81b14b9 0x26e2440cdd91446 0x2a46c94a2387aa)) (q (w 0x2a4402c84950a3a 0x268c2cc819d08ee 0x261474f83831966 0x2f4c3de83090b9a) (w 0x16c3008b5f104e 0x271447888b510e6 0x27241ea897301fa 0x38444a48a2307aa)))) (q (q (q (w 0x3a6a53dc3d5132a 0x288c36286b90c32 0x29ec02d89731262 0xf5407e89c50c02) (w 0x193459f89c281fb 0x17344c283831bc6 0x288c36286b901fa 0xc2c53d805b132a)) (q (w 0xf544b98e111292 0x3f4341805a81fb 0x3f62f988ca80b7 0x260a1eac5f316c1) (w 0x32fc5f148cb9a4a 0x288e4a8898d1272 0x124253dc57f18d9 0x2d844904bc79a6e))) (q (q (w 0x24ac76089a498db 0x29f47344d379286 0x24d44bb89c5129a 0x362e77a89c494fb) (w 0x25044a18e31127d 0xe0c5e34d939292 0x26ec0a7895c9bb3 0x264c4e08947125e)) (q (w 0x37662bf8dd8829f 0xf2c2cc86191879 0x1d4450e8383157e 0x29e21e5c4770afe) (w 0x9d46dc4c3d855a 0x1d6437f849104e6 0x18d431b85410f7a 0x2a3c7878e45104e)))))) (q (q (q (q (q (w 0x37da701c4770afe 0x3846136878f0eda 0x9c31b8541199d 0x2aec62789ef00f2) (w 0x1d6441988271c5a 0x1a144a380e318ee 0x22c443789a108ee 0x15fc4b8899311da)) (q (w 0x2cfa55dc9b91382 0x343c10c4c778706 0x343e15d80af199f 0x31410c876f1661) (w 0x134c4ae84b9055a 0x38c687891519b6 0xcc455d8685128e 0x264c4b889c1060a))) (q (q (w 0x2aee43788b111da 0xf9a734c7590431 0x138c0218e17083a 0x3bd602d84d31c0e) (w 0xc2c15880af1589 0x25344b1891b0d66 0x3b5c4dc46b395ae 0x18c21088849daf)) (q (w 0x3c0098e191ce6 0x2abc36188859daa 0x1afa739cabb1456 0x35745f34f29899e) (w 0x2c744f84be784da 0x251c2bf84771abb 0x26e44de80e31342 0x1222797ce731326)))) (q (q (q (w 0x351c54f859906c6 0x2f4c3b187590576 0x99c77a8827121e 0xc14300857f13e2) (w 0x22944a089991dfa 0x39cc272896b10c6 0x3ac2244cf2f094a 0x245418286010576)) (q (w 0x25c44de80e3128e 0x38a470384d30912 0x26e47978abb1ce6 0x223c2478dde8913) (w 0x1acc41386010eb2 0x2b5c2bf83051746 0x12263428488891f 0x1ace67b8a5705cd))) (q (q (w 0x2a243bd8b37151e 0xad450c876d0fbe 0x263c2bf830504da 0x243c183895712fa) (w 0x295e4ca886311c2 0xf2a55dc3491845 0x2444198821916ea 0x247c44688c9121a)) (q (w 0x22a419882189a8f 0x29841e58cbf11ca 0x1d7c3b18a21101a 0x351c05782870eca) (w 0x7e182857f003e 0x28aa530c4771c21 0x22163648aaf110a 0x351455e818f0731))))) (q (q (q (q (w 0xcc410c839996ea 0x267415d83a11932 0x2294487897d131e 0x351e023886311c2) (w 0xf2a00fc267003d 0x2434488847719ae 0x7c15d8cd78afe 0x343a6a3c2671a8e)) (q (w 0x265448b89c91c76 0x351c43988b511e2 0x8441828267110a 0x138426584dd0d0a) (w 0x351e02d86c90d36 0x247c4b383a10f49 0x1e9665f898d1356 0x335a6a3cd470911))) (q (q (w 0x24aa66bc90904da 0x384657f89591d7a 0x3e5a006c2bd0019 0x182c3068e7395d6) (w 0xaec4bd8b170f7a 0x84444280af1526 0x242c44e88d910b6 0x25b41d0857f09c2)) (q (w 0x13744b483830996 0x25ac77786c90d36 0x1a6c2658d4712e6 0x351e24486c900b6) (w 0x265a52bc4e514ad 0x2f5c4ce85f9155e 0x250464c892904ce 0x138452b82c70596)))) (q (q (q (w 0x265415584dd0996 0x2a1c3b64eb1860a 0x2672543c90f1432 0xb5464c8bdd155e) (w 0x2a1a5eec96b05a6 0x295c23985730a1e 0x255c183826d17ba 0x3ac418282ab0d92)) (q (w 0xc1e4ca898f12d6 0xb2c64c88851339 0xc1e4b58307058e 0xb2c3b78b3112ad) (w 0x26741988c990432 0x1a141088e0904ce 0x3ac418384b9018a 0x2384431896b0556))) (q (q (w 0xf2c4aa4307914a 0x1e3c3b687eb1432 0x28b252bc4770afe 0x186452b8ad705a2) (w 0x308c5578a2b0652 0x28b62bf82ab0d92 0xb444aa87891245 0xcc452b8ad704da)) (q (w 0x11dc51687898f4a 0x138466b857f0556 0x16a2516c6c909ba 0x27ec3bc89430126) (w 0xb441b3839f148a 0x22047268b3d0fba 0x269430c8e011712 0x15fc1558aaf1456)))))))) (q (q (q (q (q (q (w 0x9b41c188e510ce 0x250a049c9590656 0x1e947088d0f05a2 0xc14136832b0126) (w 0x23944548aff12b2 0x138466b8a2d10ce 0xc1c364805b09ba 0xd9e2bf84891a8e)) (q (w 0x15ec2b9814702e1 0xe7e3648473028f 0x2aec1cf878919ad 0x15fc15586c900b6) (w 0xdb47a3478988ee 0x3e46b787a587ca 0x1b242398af90ae6 0x22041e58d609103))) (q (q (w 0x2b5c3c7876d0fd6 0x11dc3c482d305aa 0x15fc18386c900b6 0x250c168892a8797) (w 0x24c4d58d0f03ae 0x24441cf897f0706 0x22a447288670d92 0x2564136832b060a)) (q (w 0x2204747897e8127 0xc1404982d305aa 0x16c2bf83670796 0x24e2448d47060e) (w 0x252416888591261 0x261448b83831ad6 0x268c15584dd09c2 0x2724796869e83af)))) (q (q (q (w 0x2a243c78bd9155e 0xd9e182876d0ede 0x22cc4e48aaf07a5 0x245c16982d51102) (w 0x11dc0eb83671432 0x268c182832b04da 0x1b2402d809312be 0x12246a383070556)) (q (w 0x298c549893c8127 0x2ca449287c705a2 0x75e1c183a106a2 0xd464b484dd073d) (w 0x25b44b9890b03ae 0x2494461896883af 0xb54440893d15ae 0x15fc0eb84e105a6))) (q (q (w 0x24c4b98eef12a6 0x351c18382ab00b6 0xa468f40938912 0x4c678800f0fd6) (w 0x3b540088c43003a 0x344a0ebc6c9155e 0x6d428e851b1f1e 0x2934701879f0f3a)) (q (w 0xe841988aeb1a66 0x24fc4a889210bae 0x214c44a88d1120e 0x11dc0eb801f0426) (w 0xc1c15586c900b6 0x13741638305059a 0x351c04982cb0912 0x75c7478afe83af))))) (q (q (q (q (w 0xc141658489060e 0x15fc6a38093058e 0x22141cf801e83af 0x1b2402d81d70422) (w 0xb3424483070556 0x7e6a38093058e 0x26141ba84dd16d1 0x11dc133800d1be2)) (q (w 0x268c4a48931122e 0x12241838305003e 0x337c16682cb058e 0xd4200fcd470126) (w 0x24f4492890b001a 0xb2c166801f1dde 0x351c1838093058e 0x22040a3401f8912))) (q (q (w 0x7c2658e9f08e6 0x351c24486c900b6 0x242c0068968803f 0x116c1ee4093924a) (w 0x169c32d8375072e 0x2dd453284dd0b32 0x209c4148ceb17a6 0x1b1435c869f0c32)) (q (w 0x15fc300899d060a 0x25ac4ca8999061a 0x75e00f848900b6 0x246c4b18b931299) (w 0x209c6d1860113a6 0x84e23b8ad70eb2 0x16c34d86c50d0a 0x122426e81d7003e)))) (q (q (q (w 0x141c5d3891a860f 0xb9c1438107015e 0x84c61183290422 0x20343be88270ebe) (w 0x11dc1828ad70eb2 0x75c00f84890d0a 0x15fc18382ab0afe 0x1d8c2f28d508427)) (q (w 0x1a7c78888270422 0x1804182826d056a 0x239445489591222 0x75c00f8213134e) (w 0x105461142138afe 0x1a6c34282cb103a 0xc1e00f848900b6 0x17c4300843f13a5))) (q (q (w 0x1d644138f0d1b46 0x1a14108830504ce 0xb2c163881c86a3 0x1b147108350858f) (w 0x84c1b3c30706a3 0x122426e801f0afe 0x9b415a8b328427 0x1a141658f4c8797)) (q (w 0x99c68743d38d36 0x10fe1088415860a 0xf4c36289c91c76 0x1d8c3b783cb12be) (w 0x1804182869f104e 0x23c44e289a3122e 0x16c1098873116a 0x122426e81d7003e)))))) (q (q (q (q (q (w 0x1ae430c81d08427 0xb541698a7d103a 0x75c00f805b0d36 0x746109848909ba) (w 0x15ae2b587a507cd 0x122400f835103a1 0x7c2bf83670afe 0x141a0e8c48909ba)) (q (w 0xb54021869b0ad6 0x3a345b381071262 0x20b437584dd12be 0x2b921a8c6011b46) (w 0x38ec02182e70ad6 0x8444e48f4d04ce 0xd441e986c50d0a 0x209c41087630ef2))) (q (q (w 0x271430083051b46 0x16c26e821303a2 0x1ae20e8c01f0912 0x1a1402e86850d2e) (w 0xe3c3f0405d803e 0x7c244805d0d8a 0x2340d7405d83a2 0xc141958e8d05ca)) (q (w 0x6be6d188210ef2 0x13844a48a93122d 0x324a109c3d30d0a 0x391c1728541041e) (w 0x27244518e3b067e 0x6bc4af82130d8a 0x125433e85830b0a 0x297c3bc8cb30b32)))) (q (q (q (w 0x20845e987bd0ec6 0x368c28e851b104e 0xc1423b83831522 0x27144d189850c02) (w 0x17443988b511e2 0x7c244805b03a2 0xc1c1a4405d83ae 0x186471a896909ba)) (q (w 0x25b461186c50d72 0x1744b98e0b18f2 0x1760eb801f0912 0x9b418582b11ad5) (w 0x746186899c835f 0x37fc283850f091e 0xaac163881d08c6 0x1a6c34282111c12))) (q (q (w 0x132c25c801f00b6 0x141a0ebc05d0912 0x1b1444942138bfa 0xeb41d8801f03ae) (w 0x75e02e84891ca2 0x8444af8ad71661 0xb1e26583d30d0a 0x1cc419f8aa10ba5)) (q (w 0x271447888b51e0a 0x10fa183c9c91c76 0x245c47888b510e6 0x272471d830719b6) (w 0x297c3bc82c70d8a 0x209c41087630ede 0x27144ca86011b46 0x7c02d84e503ae))))) (q (q (q (q (w 0x132c25c80c5094a 0x122474f805d0912 0x1b145ac41d780ba 0xc1e4b98c79058f) (w 0xc1a163c2c71ca1 0x17400f8e5103ae 0x22041cf401f8912 0x17636484dd0d36)) (q (w 0x2c720ebc3490d81 0xad448343078b0e 0xcc420a4351855a 0xe3e16a869a86cf) (w 0xe7e2bc85fd0a11 0x39821e9c4e1071d 0x20cc357441589c6 0x2bc1588a12887f))) (q (q (w 0x123e76a8f288913 0x26e22b5cc11131d 0x11dc4d0414f829e 0x279425b45d39326) (w 0x255a2f2c4cf0972 0xf2e4c7890f0796 0x12fa2e7c5cf12bd 0x26e234bc4b91092)) (q (w 0x2c7477647318afe 0x1e9604682ea8f13 0x18be31781bb1de5 0x1f8603e807f06b5) (w 0x36aa02bc23500ad 0x153c66c481d881a 0x86e206821a9093 0x39fa163c547058d)))) (q (w 0x11cc717485385ba 0x22062a78eb890b3 0x22da442cf411be9 0x99c07948a38982) (w 0x1e7 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,15089733908562725355524),(4,999919526551707802),(5,9445854494552153841833),(6,3136315827835799674905),(7,1687699),(8,1687715),(9,1687747),(13,1080970574069645424),(14,4746613749671752969906445811007544),(15,9187514498682141180090),(19,3113005),(20,9408713264989821378611),(21,1085498367583641769),(22,831994842449396930543895257113),(23,106663500726279),(28,106663500726409),(29,106663500767378),(30,106663836401810),(31,109414427410578),(34,11275534473),(35,13423018121),(36,13423149193),(42,15089778950057228369924),(43,15906611389),(44,1531270608053706825),(45,1049465171914481850),(46,75264524646613017637380297),(47,970644126849359521332597170201),(51,13691617436),(56,14942214005766452543494),(57,208912913965085),(58,113812473921682),(59,1720444882751512638),(60,25502064669),(65,572008833413980201),(66,23019225180),(67,115465033918152339079446559),(68,12618144960200965808201),(73,495232236963554792860790767669),(76,8043636203433208545426),(77,12483518613),(89,10182836931263069331474),(90,10182981046451145187346),(91,10182981059645553156114),(94,8301940156211544694937),(96,98966449619093),(97,129758010237125),(105,1582161660512826952449269436645382),(106,188186834760201105790816354310),(111,100065759912082),(112,9372026979811073187903),(113,123157786034227),(114,117659959222418),(117,13208364209366475989071),(121,1414162722144469018),(125,549711574064342531236320092331),(126,572019282264178729),(129,534854176828936405283429826696),(132,999919527357005975),(135,15121510078609214046209153087049875460),(136,130869688371029469389119510),(137,31606021166182012653198222890172974050588663791620),(144,1603468390025502793),(149,1477307135977652241),(152,1441185969377509405),(156,963872586918969395),(157,130869614444426742494085140),(158,8486502191785355862216),(159,34156102399204948412088361),(162,886437612311621326649788104756),(163,9445746397715736690840),(164,103915929829525),(167,628944270603931832238847983784),(170,10330604554030355259400),(174,115465033918148490453106719),(177,12617982821817884336153),(182,193132549993065123368197554182),(184,10805805208),(185,15033704604),(186,837769594772381754),(191,1342104577746755623),(194,1342132618984276011),(196,12080996517),(203,954863182399823926),(207,10773132750418941878306),(208,779216205366214819),(211,103915929772188),(212,98967590576290),(213,98967590600869),(215,26297272829387929119268889),(217,96725429042773705840017453),(218,1612358492499599401),(222,10846928735012546469922),(223,10847144907794660253730),(228,100066833784994),(229,126455112851618),(230,1080992568865448047),(232,1144046260975362132),(234,1333094629511577608),(235,1148548761762873526),(236,1333096279584350225),(238,1062978719441445059),(239,1860040527677186101),(240,101716705083529),(241,115763502485010223566151740),(242,77380144857966264442429647),(243,631424684523288057319761051863),(255,3615868116210773565476),(257,1058448727910678691),(258,136351656140851),(262,1342104578082299938),(264,2039860),(265,999920078253465752),(266,186923084324884),(267,14094366414690983927902),(268,1039908018682140691248810344452),(269,1486240109874995269),(272,128452353101016640017219620),(274,1540300897656692758),(275,104466155413658),(284,3568263526443546791099684667418792828747341842),(285,1914091971288031279),(286,792373507637275007030577659936),(288,9372026979811878781074),(291,8377598313280522735265044985069572),(298,1441185969377484841),(301,11216124826914795126824),(303,11879678120),(304,16107577516),(305,16107577512),(315,1080981566836760662),(324,1540278906820091926),(329,8523751527),(330,3456755715068729765043245875887660757487321092),(335,508966135681949737),(355,1148554809278423255),(364,7600878283326887878697),(365,210470662604424519479910858758),(367,10994736877532027912235),(368,948296226305775547653221400635),(369,1153061708514443471),(373,6369414459848786694579663816376346),(374,8633995072433504403602),(376,15238064547260976152670),(380,995399983804268701),(387,1715930288813129778),(388,1080956278068961333),(390,1080980467325132884),(392,1387139475112828948),(393,208914457788469),(400,112162871140533),(401,12685099188),(402,14228742341),(415,1720444884227678255),(416,5152326320067548871810219723120809),(423,463908148705927209),(424,98966247514167),(431,229253677752355),(435,314462461829107905917286924292),(437,128451984265228652957433923),(439,126945844707777990367838261),(443,1040449724778561682),(447,11363464596172743024660),(448,71939757236704607479652539),(451,25501802541),(453,8855509141298811019459),(455,9445854489604351402137),(456,116561655931074),(457,116561924366530),(458,116561924391109),(460,38458348969188317341403284571224584993843634552836),(461,39881383668150453765847730658735177864),(462,12618144951404268740681),(463,633893310382813304694974791832),(467,12027664488512367419458),(468,12027736546106405347394),(479,963883583378350274),(480,126457461932231),(481,1035945575865450695),(482,1035945575865442498),(484,7158066364011812626543),(485,93699647181460495489728571),(487,15496328000629222367285),(488,101561870416186148748034056),(489,9445854489604955381913),(490,1657386792662163497),(491,1541591888941272553707278082113540),(492,11031450212346624000004),(493,846820507485345285507434299446),(497,70125667485961969869537416),(507,8781650092016235233475),(521,1531271707766693965),(522,9187383865151929393300),(523,195719647174733),(526,8855446083757605028049),(527,8080592741425252499626),(530,1053942376886517823),(531,1720477324451766382),(534,131957301944492),(538,13208364209366475874383),(543,228706942304318),(560,1513254010252525640),(561,1153058407294771353),(564,8670983146620136677548),(567,8080606256072827879579),(570,1080987069898670284),(580,215427258796989490060163694617),(583,5192928283219387810074863796429015),(588,17047339134),(590,6937178365188342412731275467743314),(592,136351657132089),(595,1148547113099509926),(599,39881586526911834102938031823738617940),(609,999919527357014173),(611,999917329071923353),(633,2231332483792551053195901590274098),(637,3858156880637391879129872562009310750438457350),(638,70729982677683359057821780),(639,8228243272801384358061),(641,136354274697429),(648,4868347821979825846333459447775335),(655,8670956106328527184019),(660,121510733455532),(661,123709890928812),(663,1616843949111656518),(673,235235811468354868127023104006),(674,311989605208896916046913601542),(689,940939010721994251028346396754),(693,7896161310237211942935),(695,140203773452439),(699,93090424430648536030543897),(708,1612349146650951747),(710,534854781217969164310497345672),(712,1878051627853299762),(722,2576121065234798348200332058738692),(743,846820508001854151458145681490),(745,123159665344595),(748,1039908020416364322709259640882),(749,1531274456948449348),(752,10404224894390134603803),(753,1878054926186635317),(754,9187478466035623321762),(765,195720251088973),(766,10805797016),(770,117269973957713831009583108),(772,202317723713581),(777,16108069098),(778,1071985916682657955),(787,62129319673903),(791,1612347497383387183),(797,2555858464789129534723152861593606),(809,5192928280499046461524916219601082),(810,1144046262452805838),(811,628946084214071732561113473197),(818,123160135106733),(819,7220805245081456353340006162628614),(820,38387342839901100647579680),(821,14698504387),(822,968387732694122642),(832,237501088940082),(843,9187514498681872670870),(857,4237568997827772171462770621338113009332125700),(859,9408830389920308936850),(863,1035949974515990728),(870,25692219556204164505796614),(873,14351864145614343290884),(874,27985281077),(875,14499438098204019703812),(876,1769969080590188548),(877,14647012050793696116740),(878,14942159955973048942596),(879,14794631044877875544068),(880,15089787958356128956422),(881,208913316880444),(882,1720444884026613847),(883,3615976216347537866788),(884,3800452668132514504777),(885,3547457),(886,1657386792527724585),(887,14315015698961427202052),(888,14499483139698522718212),(889,14610163604140780027908),(890,14794640053176776130566),(891,14942204997467551956996),(892,129660688624812113319378964),(893,14351918195407746891782),(894,1144037462735388731),(895,14610172612439680614406),(896,119988027662287466500734994),(897,117570176023058208151322642),(898,12544168821175697711129),(900,3252501),(902,13135613054937746448420),(903,1540340484101824594),(904,138665908974827849842021269512),(906,3449113),(907,3514649),(908,2793753),(909,3186971),(910,209465488687166),(912,14228766804),(913,13208440770560141221967),(914,1153061708313092311),(915,1053965466630742119),(916,1474612),(917,208922914586810),(918,3219749),(919,3252517),(920,15436873827),(921,3023211),(923,3252519),(927,3449129),(928,3481897),(930,3547433),(931,3186987),(932,3219755),(934,6288126397753543026389018359554098),(936,233103042428978),(940,231453774987314),(941,235302065684530),(942,3514711),(944,3416373),(945,3449141),(948,3547445),(949,13208332681418425950249),(951,3449143),(954,3547447),(956,3383611),(957,3416379),(959,3547451),(960,106663500726277),(964,6862999497235124338738),(965,3383643),(966,3416411),(967,229254751731762),(968,3219787),(969,3318091),(970,231452701007907),(971,2292105426830165765949484571869188),(972,3252551),(976,3481929),(977,3514697),(978,52178243255081260601996605983754985491),(979,3187019),(980,106663500726289),(981,12212041833064035303428),(982,108207347321670099442450516),(987,873800593164091450),(989,1148520721598955670),(990,3449173),(992,227807264501303328064137478169),(994,3615985224646304251954),(996,3449175),(997,1544791303614152742),(998,873790697559441448),(1000,12618036868861838139465),(1001,13825671192),(1002,932356736383549611),(1003,123710025195715),(1004,1720444884227645487),(1005,900826588974825544),(1007,3416421),(1008,175925887434769),(1009,9408956502256828285150),(1012,3023207),(1014,197370860912702),(1015,4685936919366223913033),(1018,9445818460806728736944),(1019,3416427),(1021,3481963),(1022,1053948976305422442),(1023,1531274456545771587),(1025,24361402427),(1028,11363464597822077575204),(1029,58827899052073),(1030,227055728476210),(1031,136352462291090),(1032,123158322757778),(1033,873798394140835894),(1034,954869784503271508),(1035,115461787800179096280883294),(1036,195719982325801),(1037,18740564065547416613814310),(1038,1486237360290619461),(1039,130857655943341),(1041,12765570287955625025562),(1042,1058466322244468931),(1047,508967238280904784),(1048,2213875031462952386601),(1052,188574767890526),(1055,169328750534697),(1056,130305551278274),(1057,1387141124581662761),(1058,25703620661),(1059,76775423657683430598312062),(1060,123710025162878),(1062,132507057873052),(1064,1071983717927633042),(1065,139650191056955),(1066,972895730032459922),(1068,9187564039926101622980),(1070,195717969240100),(1072,1085498367852232860),(1074,1720444883825385534),(1076,107597534220988089853354004),(1078,1080994768224878794),(1080,76775054691294352141205650),(1082,8892402629444485013660),(1084,1687703),(1086,1013432526134632610),(1088,9445881507353757933721),(1090,1058467972921188538),(1091,896301837887633380293108015195),(1092,112712425365650),(1093,8707655931444491223101),(1095,3984766966688788135956),(1097,1144046262184165570),(1099,1071986469458288813),(1101,968378385838825619),(1103,8043600154838470156311),(1105,1013430327111753926),(1107,100066833662009),(1109,1053968771675201647),(1111,1080963974650716214),(1115,1013430327178879174),(1117,16108044397),(1119,195720318378052),(1123,1720477324451766366),(1125,13135090696756478697557),(1127,572017632728244265),(1129,9187442420744721719442),(1131,210015244501023),(1133,1121527164602753222),(1135,116561924382917),(1137,572017631990104124),(1139,11437373172956055117849),(1141,14631419994),(1143,138665908974841367788668502024),(1145,188572821504050),(1147,22885007452),(1149,11437233557519181594646),(1151,75263602201309745218134152),(1153,855785096552456355),(1259,70125113957521374682841241),(1260,972895730301067417),(1261,108207347366699492606492759),(1262,3121509),(1263,4169446096401727111236),(1264,14462598659850004201478),(1265,1582191371073917402547305542893572),(1267,986402131136774339),(1268,8080606259921722556562),(1269,123158724780101),(1270,1040453574210543817),(1271,25502253109),(1272,25502294069),(1273,1720444884026351671),(1274,1148538865957069002),(1275,1148547112361484495),(1276,12433456811741953523718),(1277,3383607),(1278,113262449852599),(1279,1541626551262151142884897198227460),(1280,1085497268340744355),(1281,14124589081768713752801872549542674436),(1282,1062978719374139562),(1283,1612350796187099174),(1284,1582216129875072045039775274549252),(1285,508967238280642608),(1286,232760535889618948029510230041),(1287,1878051627853299732),(1288,69958594530104525375331509517569540100),(1290,123159531028549),(1291,1860040527677153333),(1293,65289816606519918672945288),(1294,3481957),(1295,999920078253678739),(1296,3481959),(1297,42207329826773290011733107440286924885),(1298,1008905282778734613),(1299,13245014472893621649444),(1300,14020669542281711665278),(1301,1148554810352320734),(1303,3121515),(1304,60480320782389),(1305,199018987479114),(1306,1121523314097201315),(1307,1630365194897940522),(1308,1071985917487964323),(1309,1958087),(1310,121510263562434),(1311,38386863039906499629850649),(1312,195720318345252),(1313,1603335349118509092),(1314,3383655),(1315,1387141124581662756),(1316,1121496924677259414),(1317,136905304703060),(1319,3137879),(1320,108211478892380371997573199),(1321,1117021365884412015),(1322,1896063277382287382),(1324,195719982514212),(1325,1148538315932745878),(1326,1396149973036736550),(1327,3383679),(1328,38387010726462824154325017),(1329,3416405),(1330,3481969),(1331,3357690259822816436249),(1332,3984960641266122113097),(1333,25692699261632521009700884),(1334,3514709),(1335,1040432131384615062),(1336,1013431976647631002),(1337,1121496923871953046),(1338,209465488818238),(1339,1148541614467752086),(1340,1030031402612367521627907743794),(1341,463915845555757097),(1343,9445881516149247008951),(1344,1071986469458370723),(1345,15704367109),(1346,1040432681274646678),(1348,3416445),(1349,1058466323385245843),(1350,169881123831858),(1351,25502122043),(1352,508957341266911305),(1353,12544177830023884349465),(1354,186922815889413),(1355,1724940787072729136),(1356,117279824370417759823200260),(1357,1720444884227965007),(1358,1860056470931521615),(1359,195720653889572),(1360,210015244378174),(1361,2629943),(1362,5152326321277028174817345934254150),(1363,1013430327178879126),(1364,210015244394575),(1365,11843079942089057124372),(1366,1085495069049020623),(1367,1148554810352296158),(1368,1071984270166909129),(1369,1153061707843354831),(1370,1153061707843297487),(1371,1148521271623344282),(1372,1071984270166646953),(1374,196819494158374),(1375,1612349146651091017),(1376,508957341132669001),(1377,3121493),(1378,14056689230934203318292),(1379,23891599365),(1380,208922243137644),(1381,8670969634721742938284),(1382,118431225203044805401133884715480045895684),(1383,1720444883556876367),(1384,25502294108),(1385,210022760964190),(1386,12544168813477774123033),(1387,102266796671027),(1388,8191327264457945964706),(1389,25502294076),(1390,25502294075),(1391,13208364209366475923529),(1392,13208364211565834723401),(1393,2941285),(1394,122060556427291),(1395,3383639),(1396,28413151353713250492006420),(1397,4685936913318104653894),(1398,210015244501047),(1399,1724938037488025636),(1400,28186648629),(1401,3137917),(1402,572017633064091710),(1403,130857454854345),(1405,1540292101295194191),(1406,486419549638770708),(1408,70126220762173494508462216),(1409,1117021362932056232),(1410,37726237701609613682603340368872850858710633857028),(1411,23958749276),(1412,9150666023437828210795),(1413,481941791152185417),(1414,11363577188362316300313),(1415,25502122037),(1416,1715922041267961876),(1417,25502244956),(1418,12618036868861838114889),(1419,3984938119419493122068),(1420,1396185707164639270),(1421,1603343596663775305),(1422,209463542431794),(1423,12544200349122673680409),(1424,628946084140262229471575736446),(1425,1441184320042999840),(1426,1148554260596400347),(1427,11437260579666835972118),(1428,12617964804669589348377),(1429,954862088324022309),(1430,170982581846078),(1431,25502244924),(1432,11437247068318063804438),(1434,1477228511432826888),(1435,195719647043657),(1436,11438098344863561375785),(1437,414365254269968406),(1438,486442641329258546),(1439,126451018399804),(1440,209464213651492),(1441,1058468521871622306),(1442,3984938119419493163028),(1443,70730351788226115544768659),(1444,195720250826797),(1445,1044962120432017571),(1446,1071983718196240547),(1447,1531274456680013844),(1448,140754602934383),(1449,2810167),(1450,1720444884228071518),(1451,28186476597),(1453,1531274456680013892),(1454,8892393620597372223599),(1455,208914457518133),(1456,1657386792662171689),(1457,1441214007326736429),(1458,1058469622255935695),(1459,1441214007125401641),(1461,11363464596172608708628),(1462,93090424327065194845323289),(1463,1612349146650828835),(1464,572016532612939831),(1465,242661940067096226279310377001),(1466,3449191),(1467,1013431976647581901),(1468,14130485214428430385174),(1469,13208364209366475661353),(1470,1085496717511090332),(1471,12618144951404268347417),(1472,572015983461122086),(1473,1603340847884443689),(1474,1387141674270367780),(1475,1612350796187099206),(1477,1878054926387961875),(1478,209465488818270),(1479,25703448636),(1480,1896144101419352132),(1481,4685864854622742945817),(1482,62129789435952),(1483,3137905),(1484,1724940787072729168),(1485,3394471156330082484265),(1486,3121511),(1487,3984762463089160765460),(1488,1148520721666203814),(1489,208913383776309),(1490,208914793332796),(1492,3394471156330082484260),(1493,4169459615447818666026),(1494,208914793455708),(1495,8560329690579020873890),(1496,33249260510085932840009801),(1497,1342130966160039973),(1498,6247665526216056093914274134720536),(1499,1603343596931948585),(1500,210015244632123),(1501,123709890977964),(1502,89463204128341442194341913),(1503,1071984270166532259),(1504,13825949754),(1505,210019539738734),(1506,1531274456545697812),(1507,3615976216347537866802),(1508,1153061708111864030),(1509,202317723713616),(1510,572016529995374614),(1511,128656686538949),(1512,572007733902352406),(1513,3449189),(1514,59380205322276),(1515,32644797429120939409686569),(1516,15705358435),(1517,140204377366747),(1519,102266795630643),(1520,3615976216347537907748),(1521,29622077164319030540410921),(1522,1687719),(1523,3800470677031586553897),(1524,128655343566909),(1525,596758434119163686108693807280),(1526,96718751551104803404185641),(1527,38387564232380472663433271),(1528,1720444882482872351),(1529,1441184869865873447),(1530,1040435979809480854),(1531,11585127268431583174682),(1532,1040435979876753577),(1533,9408924974309583839439),(1534,981901272838471763),(1535,9445854480807251869865),(1536,7969898772228406386757),(1537,1148548761561784510),(1538,1058450378654703779),(1539,1720444883825385566),(1540,9445854480257496055977),(1541,1148547113099706558),(1542,27985281084),(1543,25703579708),(1545,855787295844130979),(1546,116560313409685),(1547,13208377722364716834889),(1548,208914793455676),(1549,911217564834510596294926811183),(1550,208913383727133),(1551,77077323030681707787894974),(1552,8855256880339204530230),(1553,1148554809278423230),(1554,1071986469458534605),(1555,1616914326714433643),(1556,11363685296194319745077),(1557,8043735249083731468372),(1558,15532428756830967447588),(1559,1715931938080702534),(1560,1878051627987542084),(1561,70125667467947571359850649),(1562,1062978720179642575),(1563,1148521271623344298),(1564,9445818463007429746864),(1565,9445818460807802511536),(1566,1030031402612367521627840618546),(1567,169328482099236),(1568,1071983719337287846),(1570,112712626897052),(1571,1008927826794487988),(1572,5152311464786966388432274710929470),(1573,13355951675504417628234),(1574,139653681234029),(1575,210015244501051),(1576,115459278781731209726378008),(1577,23891640325),(1578,30830375736082308503060484),(1579,77682376290325531360313508),(1580,13825916982),(1581,128655075156022),(1582,1441184320110125104),(1583,8560293671679284551816),(1584,11437553315291949621286),(1585,1144037465285902431),(1586,14647124667723489001476),(1587,126458199302230),(1588,1531274456545771597),(1589,1630365194897940554),(1590,111227816989079286699622452),(1591,210563054059570),(1592,38387010757986372278476850),(1593,228706942173243),(1594,1914088669464338473),(1595,1035886743872151612),(1596,1144046259230531642),(1597,1144016572148334655),(1598,7969822190145161461781),(1599,21103076649220553042591711637287256068),(1600,8560329699376322068646),(1601,11437553315291949621270),(1602,3137857),(1603,1825610005947136752539713054834692),(1604,15121652085187000624538223610226065412),(1605,999920628009640090),(1606,968378385838825625),(1607,2089281327771039405301756061679620),(1608,999917878961954969),(1609,569483248557709473859642834972),(1610,132507192090771),(1611,6198790602642570936341),(1613,1116993324109840424),(1614,9371999948312939389012),(1615,1080990369439539311),(1616,14093884491596361588791),(1617,1085496718383702214),(1618,13135135721761327120452),(1619,1603340845535633449),(1620,1067475172176011466),(1621,15532464787827211018276),(1622,15533275520425351880754),(1623,1540282755446382614),(1624,12544200348022356746265),(1625,1603340846676647972),(1626,9371999941715869622344),(1627,1720444884026613839),(1628,16644915299),(1629,1391674414445535273),(1630,122610245099715),(1631,1144031967324389459),(1632,102266125508775),(1633,1080992568462794863),(1634,1085498367583903945),(1635,1477227411921223688),(1636,10330559518033947336712),(1637,9372026982009962094644),(1638,128654940856372),(1639,21102752091050697517214522398642061316),(1640,93090424327065744601022489),(1641,255041340459950029028301619241),(1642,9445854489053589078169),(1645,1121518367435841689),(1646,114851937724944148462698500),(1647,136901614297225),(1648,131955221348461),(1649,139654621216831),(1650,999919526551707795),(1651,8855509141299213754572),(1652,23958749244),(1654,13825802280),(1655,230284051237417362433687814148),(1656,13825900596),(1657,77379554481080115716653208),(1658,25501851693),(1659,14020939660391073857581),(1660,12765556773307848146970),(1661,14057472925446804701252),(1662,1080987064394965099),(1663,767561210961707746907247755289),(1664,122060488286283),(1665,1121527164602867913),(1666,1540282755446382662),(1667,208914793062453),(1668,13624737989),(1669,943375599862390902384969048114),(1670,1085496718383702182),(1671,21103218591424550588595411662971912196),(1672,1612349146650714147),(1674,10920972421984172711944),(1675,208914793062445),(1676,208912914014237),(1677,15973802190),(1678,1040455223880638665),(1680,1720444884228071486),(1681,188022327492615),(1682,1603343596932210761),(1683,202317723713553),(1684,4169446090902021226537),(1685,9445746397715736297553),(1686,14131286953027026878532),(1687,1062978718233223331),(1688,117661368910023),(1690,11806425148020893351983),(1691,70730056464659653896028246),(1692,3121467),(1693,14056842373115293614154),(1694,83418980863148113956872210),(1695,940943845834904850389468536930),(1696,1720444883556851791),(1697,1008905283852820539),(1698,1042367577930015173592267931652),(1700,9187518980837935972488),(1701,11437233557518980341782),(1702,11363640238757300838436),(1703,1148544913002586302),(1704,15532644931812305838116),(1705,3023205),(1706,1607847196761096233),(1707,572019282264227881),(1708,231454445838377),(1709,117658147291287),(1710,508960639465988146),(1711,1896069325300359218),(1713,209464213651524),(1714,77380144799410672119652512),(1715,574473699433001613256558190728),(1716,72846340934460285912662152),(1717,215427259018350419494434127897),(1718,2089303612203088261587729672962052),(1719,75264524574546076341141640),(1720,31133455808773400576704534),(1721,1720514709458206814),(1722,1071985918628978861),(1723,1724175665335251888982071854546948),(1724,14124447072712326717601454937149063172),(1725,4685914397519326462002),(1726,242662544862056434120058617881),(1727,1153061708111863998),(1728,9408825884671951364297),(1729,1720444882751512631),(1730,4169450583507002105897),(1731,23958749237),(1732,108207494832516212732911654),(1733,594280739987771709756495724636),(1734,9187559514883781984309),(1735,28186607676),(1736,26297272829386279717584921),(1737,569517103424944615256062918708),(1738,3394471156330082484244),(1739,7248191529),(1740,1715905546915610656),(1741,108207716346633463396745384),(1742,1751954682080706564),(1743,1085496718316462281),(1744,11437553313642615029798),(1745,25502253115),(1746,1657439573716639852),(1747,102770500975310554949681181),(1748,103366957998188231062380569),(1750,208914457731149),(1751,7748194932568920649095976520384518),(1752,3121473),(1753,1071983718800384166),(1754,117572721930475793989894150),(1755,7822239234750920949799),(1756,119989023854011543407607812),(1757,21542830140),(1758,486422848643465264),(1759,1396163716932083743),(1760,13356357002219727183975),(1761,8633923006041897058458),(1762,1441185969377550384),(1763,4685882870122777395253),(1764,96716353217666192903561253),(1765,1724948479962685481),(1766,508967238280585257),(1767,1148548761762881719),(1768,1013430327111508121),(1769,1148550411768807614),(1770,210015244001311),(1771,1148547112294277310),(1772,3800443657084633423922),(1773,1540278907021344790),(1774,208914457780309),(1775,62128984391748),(1776,1711429987989151829),(1777,15436726374),(1778,23891632164),(1779,1085497268340744399),(1780,986391685037899923),(1781,11806195463340117188633),(1782,1441211808303480877),(1783,77077839544019371282784442),(1785,32644613074284487991795737),(1786,1058467972988494019),(1787,11437553330685045260313),(1788,1657386792527847503),(1789,196819494387719),(1790,8560262141533687939208),(1791,100065961246871),(1794,2711851),(1795,69521425968616984666505402),(1796,140204444491991),(1797,131953878474810),(1798,572017632996999260),(1799,999917878962151625),(1801,1153061708111790287),(1802,131955221348464),(1803,1008928377020252357),(1804,999919527357005970),(1805,123159933780061),(1806,62129319936068),(1807,195720318345284),(1809,100066832883765),(1810,837768498012176421),(1811,486442642000461874),(1812,77078208559968388015382729),(1813,1053963822665654466),(1814,1720498215441129582),(1816,3984960641266256355401),(1817,68010268698602297355378841),(1818,4058770141606545367113),(1819,11879669928),(1820,16711794740),(1822,8302012232498152661138),(1823,16711942196),(1824,70730646913600100204798038),(1825,27985281083),(1826,69825297350715),(1827,69826236891195),(1828,130857454854367),(1829,1144046262183952436),(1831,1076474123549687954),(1832,1121520017173307590),(1833,1896066026765459524),(1834,1715922041402204228),(1835,69826371223611),(1836,6862999513179251114036),(1837,119860459299015),(1838,9187528011130492125392),(1839,106663500800151),(1841,210563859537958),(1842,1144051209583525947),(1843,77077212341207866380173498),(1844,21103482312267604205329930272825720836),(1845,15571148966),(1846,75264155603631956639121576),(1847,21542830139),(1848,1144046254264148023),(1849,314292913909490487685160007540318757520879837260070916),(1850,1387141674135920659),(1851,1148541614467752126),(1852,130857454854350),(1853,9408884439712907468966),(1854,8670956115124821655739),(1856,60480320667690),(1857,1144041311764275363),(1858,963870384338944063),(1859,145655974592827369775372087065332959723524),(1860,1396148323769294886),(1861,1071985917487956135),(1862,59377587773466),(1864,963885232645791938),(1865,940929338725069448447871377458),(1866,8855274923878597517424),(1867,14362984534),(1868,127008023044258),(1869,508967238280634409),(1870,1040435979809628329),(1872,1657386792662163504),(1873,9445818464106941382824),(1874,131407411994775),(1875,999917328065290387),(1876,13208350698567593484326),(1877,1085494517078212771),(1878,127558852657350),(1879,1441185969377550368),(1881,107603032057855374235705417),(1882,9408879922918737649830),(1883,14020642520683947442356),(1885,106663836426386),(1887,8781690619464139595927),(1888,508967238213476393),(1889,6715299436706505596949),(1890,1144024264971296837),(1891,119988322832710093093519364),(1892,132507192090775),(1893,16644472893),(1894,1144030867007455301),(1895,2974055),(1896,1035947767908507733),(1897,117659959255191),(1898,1153061708514418895),(1899,139654084739296),(1900,1013430877136019658),(1901,76775645036653097404719207),(1902,9445881505704826331343),(1903,76775054691295451652833426),(1904,107602220121856116385284149),(1905,9408830389920309264538),(1906,76774685652781702572638293),(1907,120960977428627),(1908,76774685706865580903899228),(1909,12483723325),(1910,208919693000796),(1911,963886880972759098),(1912,1080981572541087827),(1915,1414164371814653978),(1916,1835221),(1917,1067457577909444781),(1919,14094393464882962882622),(1920,15705309293),(1921,71333560125763489681973411),(1923,12961514535936590303655315639092953092),(1924,139654621692134),(1925,127247707493553235831742549),(1926,208923317321788),(1927,69826371092539),(1929,999917878961954978),(1930,208922914586684),(1931,1414164371814653994),(1932,3210116314929519992857),(1933,999917878962102423),(1934,136351656124469),(1935,9187478466035421986971),(1936,584364524697841972512619298978),(1937,2031822),(1938,1004423127924138190),(1939,77380144857966262831382696),(1940,9187514498682006986958),(1941,486422848576331802),(1944,1835214),(1945,1148547112361484501),(1946,873798943896707223),(1948,1144037463138140328),(1949,13825982647),(1950,14020606488584768946228),(1951,3137899),(1953,1711504210326356060),(1957,1153061707037999319),(1959,195720250826793),(1960,77380144799411771832705225),(1961,1062978718233223341),(1962,195719647109197),(1963,14832672962),(1964,71939388288306286689861830),(1965,71334925378498971968291012),(1967,14094366437780728111166),(1970,1013430327111753878),(1971,136353267859602),(1973,15705309283),(1976,208914793455669),(1977,15385080012813586153514),(1978,841869956770397111708994273333),(1979,1035927978377003071),(1980,1144046258962169919),(1981,76775645036653652596768914),(1982,1117021365884846148),(1984,107603253202604875472871475),(1985,842268249215500451),(1986,63140905876276551261260658836693368836),(1988,127008559980710),(1989,14094393464882962882654),(1990,4685981960860928294960),(1992,6912581673),(1994,4683673741992369317230432826359476866879897604),(1995,571695479645807662086129040510033537843204)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475943 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cc2459c5a31db5 0x99c5cf48c384ca 0x284e1a38e7693cb 0x38a250cc5551ccd) (w 0x155c5fd4a2d9c12 0x295e0098ce0949b 0x79a53ecd8d0421 0x4c44941e79c12)) (q (w 0xe961d28aea9127 0x206a1cdc0390735 0xd42d2481b855a 0x205e35488168b4b) (w 0xa52543c08119b9 0xa5614b80d1019e 0x1b1435c85511a35 0x2ad468d4abb8c92))) (q (q (w 0x19644594ab58c92 0x2bae23c8cf89167 0xb82244c2650911 0xc5468742e18bea) (w 0x2bfe23b8e7295f3 0x2782598c01f137d 0x313c31b8541074a 0x1bc459289d51772)) (q (w 0x230447e887f0c1a 0x20d459889c713a2 0x2a3c20d80790eb2 0x99c40688210d3e) (w 0xc044cd89a908ee 0x20844f8801f12f2 0x99c4d48477101a 0x2cc600f899b12f2)))) (q (q (q (w 0x2cce26f84731865 0x10de22184370cbd 0x7c4e3857f1661 0x2cc62ab8f308cbf) (w 0x1d6441a8c4f1381 0x2cc44c989a108ee 0x197c4b8853304ce 0x2da630d899696b3)) (q (w 0x1f6a5c4c2bb1211 0x1f6e00780130022 0x247a5cfc48d050d 0x23dc58f4ba7963e) (w 0x2d663988b5891ef 0x20cc544877b0d65 0xcc47238c4f0836 0x218c4ce83011c8a))) (q (q (w 0x35ca359c26711c2 0x11dc133878f1066 0x2fee586891e97bb 0xa2c379817b0db5) (w 0x11ec2468cf705ca 0x1d64544877b08fa 0x313c41a88330ec6 0xcc4180851b0a3a)) (q (w 0x26ac43388a91c8a 0x13943598bdd11ca 0x152c2a4853304ce 0x359223dc65f16b2) (w 0x11ec5e046b389ba 0x11ee32f8b590a92 0x36825eec5c9071d 0x293c3e845a58b4a))))) (q (q (q (q (w 0x15242bf8de29823 0x11ee32f8b5908f6 0x1ef4249465f9c7e 0x197e32f89be96b3) (w 0x1ac2619c26d18e1 0x15fc6194c439f0a 0x1b0c76a8f309867 0x208478089ee98e3)) (q (w 0x257264ccbd9101a 0x268423b8c9904ca 0xcdc6244c999326 0x26544ab8c9d12fa) (w 0xc544054c49931e 0x389a405c9bb125e 0x2df464c4cd784ca 0x197c1a68009023a))) (q (q (w 0x32667988c710422 0x130e20184c316f9 0x27a448a82d51205 0x3d7c1948ce51016) (w 0x20843de8a5f163e 0x264c70b8b0f104e 0x28c2405c2110cbe 0x26ec282862d07d2)) (q (w 0x27ac248462d8a1e 0x2c3c40588270f7a 0x8444c984770c5a 0x130c4e08c991372) (w 0x26846388f310cbe 0x301c5798b2e9017 0x27ae4dc83151376 0xbdc194871d13dd)))) (q (q (q (w 0x4742f8850b188e 0x197c4f58b7d1bce 0x3cc44e0844f0a66 0x142e1088c711016) (w 0x99419b82ad1cd1 0xca430c86148e3b 0x1bfa405c6b10d5a 0x35b436d85a70c4a)) (q (w 0x36fc3ac84810906 0x120e5ba876f04ca 0x281c43c8dd7132d 0xb2c5d082a5035a) (w 0x6542418957068e 0x2dd46ac8a9f1252 0x189c4f8882717a6 0x15fc45288e110c6))) (q (q (w 0x10b24f5c601062a 0x27ac4cc442d8cca 0x142c32f898f132a 0x2df61328b1c93d7) (w 0x11dc4de895d13e2 0xb2c4fe4c718afe 0x27c44138d59125e 0x31c41a389bd0c02)) (q (w 0x26e44f5850b0cbe 0xf744ed4c999342 0x11545ba868d0d16 0x373c41386bd0c32) (w 0x15fc63889f1068e 0x10744d089b9137a 0x326432f85571c2e 0x142c76b850b13d6)))))) (q (q (q (q (q (w 0x35545c1441d928e 0x36dc1328da08a17 0x197e49482b912ae 0x1d621ecc3d903f1) (w 0x169438e49db84ca 0x35b22d2c265055a 0xe8c2c449eb8666 0x31c611382068b13)) (q (w 0x2f9443c87bb18b1 0x1fa63f48b608f77 0x265220ec6850839 0x11dc57441d183a2) (w 0x326607e892e95d3 0x24a266cc9bd1376 0x26644ce899701fa 0x338613886da99bb))) (q (q (w 0x36e2675c3471205 0x1d64248827104de 0xf41534cf78f7a 0x2f941534cf98076) (w 0x344e11a83269a1f 0x347e25b83c10a09 0x14320d5c2310355 0x2bc38842319bfe)) (q (w 0x2c9e1568b268e23 0x25844b18ec11245 0x22cc7604d339276 0x27244e98939139e) (w 0xab415989209a8f 0x27141ea89309aab 0x35962a98f249ac3 0x252c4e5850b1265)))) (q (q (q (w 0x13f44cc4d739386 0x35866b089c289fb 0x12cc6c6cbe514e5 0x232c4de44b38aa6) (w 0x3022465c9bb1326 0x38ac2834dab8596 0xad44ab4db78a1a 0xcdc14b4db9921e)) (q (w 0x379e1328af89baf 0x257448a8947066e 0x264c43788b111da 0x12e41e082309be3) (w 0x3ddc3584e01896e 0x18b45854217842e 0x264c4c189471376 0x2c2e26186be8c5b))) (q (q (w 0x19b2259c4b31ac9 0x7042868be5023e 0x12cc53984bf0d2e 0x12cc585862c8cdb) (w 0x26e420e8ed70d0a 0x2c2c2a98f308c5b 0x2e7c3504697883a 0x29e454487610f1e)) (q (w 0x99418a8337055a 0x380e5ec895d173f 0xcdc13282ad1a15 0x265c4ab8315165e) (w 0x37c426982111c06 0x18b476b841d0d2e 0x1a5e78f850c8c5b 0x18b64e086850c59))))) (q (q (q (q (w 0x133c2598f1b0cd9 0x10c2a98a1a8967 0x19b47078a1a8cdb 0x133c34282d50086) (w 0x383c43c84b88cdb 0x12cc3368df09437 0x12ce20e862d0d0a 0x286a316c5f91295)) (q (w 0x12cc4e0466d899e 0x24bc04189468967 0x994669408392ba 0x249c467895499a7) (w 0x19e26f8c985196a 0x1a5467c4e0384be 0x359465e8011001e 0x32f620e8b0b0aa6))) (q (q (w 0x24bc4dd85f91705 0x3c544138bd31372 0x3b5c65e8211062a 0x20c24c4cbd8966) (w 0x2c2c041c5330aa6 0x10743428cbd029e 0x420a7c4b31dae 0x359426785e51c1e)) (q (w 0x17960a7841d099e 0x20c20e866d029d 0x107425986850bca 0x53e1a589fc8107) (w 0x20c00f85530596 0xb3468744b3883a 0x12cc79c45e581b6 0x17a2259c6850106)))) (q (q (q (w 0x3c5c40881f1192a 0x25c450081dd10a6 0x27bc77685f10a1e 0x27020eeca890ef6) (w 0x774419866d918e 0x208452f866c83bb 0x84476b81dd0e56 0x7c29986850966)) (q (w 0xec25f40838106 0x23d450441dd807e 0x2652259c8771172 0x18430b466d993a) (w 0x114434b461780c6 0x204659d89408d2f 0xd1c51d86971e51 0x79c34687250d7a))) (q (q (w 0x123c7a541e78aaa 0x155400f81e70d86 0x3652041c41d0106 0x257a0f3c265055a) (w 0xd5220ec967115e 0x27bc0a2448f9baa 0x20d44198b751512 0x26320a2c1cd0d5e)) (q (w 0x1a5e4e489ab1c6a 0x21b44128e4f0785 0x10146fa8523072a 0xe0c5c843c38482) (w 0x2d9400883c28e4b 0xa4c48d4825943e 0x9945b64877922e 0x9de13b89a2915f))))))) (q (q (q (q (q (q (w 0x2eec28f8c050785 0x186457a86968787 0x74432b8ce70be2 0x3b3c2ee451f8652) (w 0x65e0cb89588d2f 0x261a500c75f1709 0x1f244cb89c30fa2 0x2c2e2fa8f8c9413)) (q (w 0x31643e98b9319e1 0x2cee74b87210932 0x6a2109c2130af1 0xb646f14b6d8466) (w 0x15c77d42d999da 0x11ac61c85731776 0x88c11682f480af 0x3c64678422384be))) (q (q (w 0x33b474b87db0e42 0x20d4621422d8fa6 0x146c3e387c91512 0x15fc37487d10fde) (w 0x3e443c0802f0f52 0x1f6c3908de30932 0x3c67680111d2e 0x97e29985490fae)) (q (w 0x15ca3e8c31511c5 0x334a109c21309c2 0x254449c83151aaa 0x27244ce898d12ce) (w 0x30162fc84249723 0x3622621ca231339 0x25fc65a8987184e 0x2f4c7594c27930a)))) (q (q (q (w 0x265464e87ac992b 0x1a844138b75192a 0x303c35847ad984e 0x265432f8940981f) (w 0x3ddc6028e34984f 0x325441a86af1c82 0x2cfc5048834980b 0x31241c18e41042e)) (q (w 0x31dc4e742179be2 0x85e10b899d131a 0x3d62504c4e10bf9 0xeae23383ab0cd6) (w 0x2532637c26518dd 0x299434f831518da 0x1abc41988371512 0x142e2858938906f))) (q (q (w 0x31b645d81cd106d 0x3cf263bcf75132d 0x3bfc4198a89161e 0x32f618a8488993b) (w 0x37a2669c5870bbd 0x118c59d42298452 0x9dc47b88769a1f 0x32760708c9c91ef)) (q (w 0x22ec64e8aa51391 0x3b2442685ea954b 0xf0c68985ec993b 0x148c287851f0806) (w 0x224c5dd82010a4a 0xf0e0418685104a 0xffc1fb839506e5 0xb2c79d89030482))))) (q (q (q (q (w 0x3254288898487ef 0xa921ffc1cd1176 0xffc16583f70e1e 0x339420e88270f92) (w 0x11dc194833713de 0x2c8445d8277028a 0x1a1410883c30ca2 0x234c151414583a2)) (q (w 0xfde2a488928787 0x3d4a0a2c083028a 0x148c5dd8e7d1a26 0x4744498b650806) (w 0x20c34283ff8012 0x272470e89d28a23 0xf941ba804311ee 0x274a28fc5cd07ba))) (q (q (w 0x147c41b89c90a16 0x195c30c8a3b0be2 0x143c2918bbb10da 0x224c2338b650806) (w 0x1a1410885110652 0x20c0a284dd03a2 0x10c16a81028a17 0x1942918aca8a23)) (q (w 0x17b61a683fe8a3f 0x3cec48183ab0481 0x28c46b946578596 0x73445d850507d2) (w 0x23dc16689fc8e1f 0x1a14108870f0a1e 0x16bc6b0470f9176 0xa8c5ba8a65035a)))) (q (q (q (w 0x1a7416688271052 0x1c3c6a345af91ee 0x39741ee470f8422 0x13747ac83250a02) (w 0x143c2d7450188ce 0x14041cb844d0a0a 0x195c6a381cd0e1e 0x744108800919ca)) (q (w 0x22ec5ec8651028a 0xf722d7c0830a16 0x141c2868f57089a 0x14140d08bba8caf) (w 0x1404120844d0382 0x173432b811f05e6 0x20c449846709ba 0x6846368d468343))) (q (q (w 0x16bc19488930756 0x51434282110106 0x3bfa0a2c50b0ca2 0x11dc3ac80e1106a) (w 0x274a070cbd904ee 0x9940708cbf1aba 0x142c5ec8145083a 0x20ca070c1d10422)) (q (w 0xfdc07041458daa 0xb3411640e18106 0xe4c6c682a710b2 0x4c43c8be5078a) (w 0x2cea0d0c6850106 0x17241e942418986 0xb645c843ab8d92 0x186442c82410756)))))) (q (q (q (q (q (w 0x28142f48325078a 0x11a410086111ea6 0x20c261851f0342 0x36320d0c0e10d0a) (w 0x9743fa424190f2 0xb66283850d1776 0xe5412e8e4f0ced 0x29cc2918bbb0382)) (q (w 0x47c2fe8d5b0af2 0x174120846b05b2 0x38436485c90756 0x354410c42d98106) (w 0x66c15c85f90652 0x1e0401787a90552 0x3c67683150ffa 0x21e4008849917ca))) (q (q (w 0x8440d082d90026 0x1762e3805c805f 0x1b24349869500ad 0x84418a87ac80af) (w 0x11ac36482130a1e 0xa8c0d686850342 0xbc16c822300ae 0x15e04180e100ba)) (q (w 0x2d5a1e2ccb51309 0xfde3e883c5192a 0x141472e84511d45 0x1f42261c46b0d92) (w 0x143c62183f70cda 0xbc02b83290986 0x2f64342821105b2 0x20c070805d0342)))) (q (q (q (w 0x7bc1198c38805f 0x15ec5dd869504ba 0x17f459d846b0426 0x172436486850012) (w 0xeac023834d0756 0xbc04180e100ba 0x2cfc355836e80af 0x301418a8e23042e)) (q (w 0x37c46248c950706 0x1740178057108e 0x1a1410880830342 0x90412f402f81c2) (w 0x15e041802f0a92 0x11cc34d8cdf1acd 0x1b2402b84dd0b8e 0x20c017854901c2))) (q (q (w 0x1a141d58b3a80af 0x20c017854901c2 0x20c017825f00ae 0x1acc27f8bba80bb) (w 0xd3468782d701f2 0x171c239869b1ace 0x152402b805d09ba 0x20c07086c9005e)) (q (w 0xedc1a0402f8d0a 0x249a02bc2cb0482 0x2f4c02b8eb31ab2 0xbfc45d86a3104e) (w 0x1a1410882f507fe 0x347c5dd80fb0a1e 0x151c72883c10996 0x22ec0c78bd480af))))) (q (q (q (q (w 0x2b6440f818d17b2 0x15c4498a3b0542 0x3ec28784b903a2 0xf042658d1f1776) (w 0x20c01785471ca2 0x26141e285a680af 0x209c5e98b751d66 0x1afa02ecbd90d42)) (q (w 0x15c364857b08d6 0x347c2928cdb02e2 0x20c01785470996 0x3862f68aa480af) (w 0x174413876f184d 0x327418a88470d42 0x15c70080e10756 0x143c2928bbb01f6))) (q (q (w 0x1a141088d1f0782 0x39441cb84cb0972 0x286c01780830a8e 0xbc04184cb0a8e) (w 0x11ec2a3801e805f 0xbe0418211005e 0xc5412c81b71035 0x3c6f18ced0036)) (q (w 0x33c400887bb0026 0x32f43e940578652 0x33c439087bb1d2e 0x3b0c146405d8652) (w 0x93411b818f170a 0xd445c440e186a6 0x255c2b5881081f7 0xbcc17780e082e3)))) (q (q (q (w 0x3ec0b8850d0652 0x209c41687630dd6 0x2eec6c983150626 0x22ec309839f0a1e) (w 0x17432684510896 0xd1c2a586b90652 0x6c3008e3481c3 0x4c0078de31d2e)) (q (w 0x5c63ed80110e42 0x22ec5ec8b410d4d 0x2d845d689328343 0x3c0a109c807104e) (w 0x3abc1ab8e23049a 0x393c189882d0dd6 0xbbc0b28315072a 0x148c5dd811f05e6))) (q (q (w 0x1414286857b0a1e 0x112c27088bb0c26 0x5c4070864d08a2 0x308c1a38329058e) (w 0x1b1435c8619003e 0x1a1410880830a96 0x144402e40e1805e 0x15e43c800f00ae)) (q (w 0x63c0b8c3150341 0x17f42888263046e 0x47c1798ed305de 0x184c286850f1776) (w 0x193422885730af6 0x38426e805708ce 0x1b1435c8347058e 0x20c2a5801f1846)))))))) (q (q (q (q (q (q (q (w 0x15e01786850422 0xeac2fc8bd719d9 0x1743fe8265055a 0x1eec009800f1bc6) (w 0x3b5455783150022 0x7c108868500ae 0xb1c362854b1846 0x16d200fc083005e)) (q (w 0x16c2017c5b308aa 0x24ba02ec451089a 0x26f44d08947027e 0x38627e88a7003a) (w 0x7209fccfd1381 0x38409f801d914e 0x4fe66189c081c3 0xfa0d0c61d132d))) (q (q (w 0x3e0400e42178022 0x185403a423381c2 0x93650f864b1bea 0x97e0e383c317e9) (w 0x254449c800d123d 0x1412163c99d131a 0x34b435742d78cd6 0x260c27e8383066e)) (q (w 0x32cc4c342d992ba 0x16042ca89970683 0x209c67d8bd30eb2 0xb64665826513de) (w 0x7c51a825f12ba 0x33721b7c9c11176 0xb644c186ab0706 0x71c52f8cfb102e)))) (q (q (q (w 0x3c547c188210386 0x7f417a82ff034e 0x10bc284811d00ce 0x1d41b78e91089a) (w 0x22ec16b8391143e 0x3cc412689c10c26 0x10b461a41a7803e 0x384024858c85b3)) (q (w 0x19fc51a825f0d22 0x69c03a844d00ba 0x7c12682d70a0a 0x5cc3428c1519ca) (w 0x3867988009023a 0x12408282a30465 0x2f4c2e186910d26 0x81c0c58827005e))) (q (q (w 0x311c45d82f50d3a 0x38428782d90cca 0x2408e8c1502e6 0x3cc400f82110d0a) (w 0x24cc12c881a8013 0x3864a589cb084a 0x26ec19b8c991379 0x97c51a89c112ba)) (q (w 0xecc50f82d700ea 0x242e08af70c96 0x27a20b9cf31003e 0x28f473641a79c2e) (w 0x33940d38019146a 0xecc57b844b02e6 0x3cc400f80090b82 0x5ce00881dc8013))))) (q (q (q (q (w 0x69e32a8a1f1bea 0x114478f8b4d03b9 0x141c0d383bd05ae 0x5ca0d3ca1f0a0a) (w 0xbe20b9cce50026 0xdcc2108531040e 0x7763328f7b06ee 0x2d2a0b9c1730011)) (q (w 0x77426980df0d22 0xef461a84b7097e 0x33942168e1702e6 0x2600f8009034e) (w 0x385c06fc3b913cd 0x69e00f8f7b02e7 0x16d20eec3b31cd9 0x4c01ec03d007e))) (q (q (w 0x339400f85bb0467 0x1a14689424d8022 0x4742dd822317d6 0x70c0c58c1305fa) (w 0x2bdc2d883b900ea 0x16ec1268645005e 0x97e0048ce5003e 0x16ec12f8aad0499)) (q (w 0x1aba004c01f0012 0x1604126c5dd1e7e 0x258212fc61d0be6 0x308469940e181c2) (w 0x2f9451d85b28547 0xb6600f82d79d5a 0xbe63328c471b85 0x14121b7cc8b168d)))) (q (q (q (w 0xe7e61a8403085a 0x69c08f82f9143d 0x7c7988685073e 0x11442268b4c834f) (w 0xe7e3258a3885f3 0x170c1cf8cd91381 0xd340e382f9005e 0x3cc40048329003e)) (q (w 0x100c1cf41a7834e 0x81c0a68de8873f 0xb5a0a6c6650a62 0x69c00f83b78b76) (w 0x14341dc846e8787 0xf0c322805d0b62 0xf1600f81a70b76 0xba1fbc0631889))) (q (q (w 0x241e283c31d06 0x2600f81a70b76 0x69e08f836f143d 0x274c49c86011b09) (w 0x2144202886c86df 0x295c6e6801a8787 0x1864678801319da 0x147c342800f0786)) (q (w 0x7c16c85c30012 0x78e0f186ae8787 0x78c4a8436f86de 0x441e141e386de) (w 0x261c694892686df 0x11dc6998a9104ca 0x13f40f18f791a6e 0xf1635588168787)))))) (q (q (q (q (q (w 0x19521ffcf791dd2 0x273a1b7c01f06de 0x10860f18a33084a 0xd02212c3771ca1) (w 0x259a1a0ccdd1bca 0x2974151442f987e 0x3b1465240e181c2 0x3860f18ccb01c2)) (q (w 0xa8e10086110bd1 0x8ca234c63d08d2 0x16ec0048469034e 0x69e008801f06de) (w 0x192c6ba8bbb0a09 0x226403842338806 0x26aa1b7c3370676 0xdba234c99d174e))) (q (q (w 0x1d3c3c983f1009e 0x11a4471824303f2 0x1604740859f032a 0x1ef43fd8c771466) (w 0x1a84413882917a6 0xdbe45d81c50086 0x2f4c2cf82810eb1 0xf9418a836e88df)) (q (w 0xdd4108839509ba 0x16c430c820b0a1e 0x22ec67d869c86df 0x16c41ba844b06de) (w 0x10941ae83b906e6 0x148c5dd811f00ea 0x174282850d0a1e 0x10c416e84e5005e)))) (q (q (q (w 0x7c0d386850466 0x66c493436f8012 0x2f4c65283410706 0x337445d869d104e) (w 0x287c194850f0683 0x17042e1821119ca 0x30c06f8f7b003e 0x24119836f0c26)) (q (w 0xdbe00f81a70d0a 0x33720eec46703b9 0x297c1ff80e181c2 0x209c4108bd30ede) (w 0xdce45d83c30d3a 0xdca1cac3bd1ca1 0x3d5c60981dd05fe 0x71c282834d0a1e))) (q (q (w 0xbc02e81ad0386 0x84434280190466 0x240d3839506de 0x222c1b941dd803e) (w 0x184c0d681c7030e 0xbd4194834086e7 0x7f41b9818d0356 0x1a14119850f1776)) (q (w 0x241ca836f0422 0x7742e182630b82 0x39720d5c1a7003e 0x7740d58505088a) (w 0x24320d5c1a70012 0x7761c1897f163e 0x32920d0c1a11331 0x7765e987bd03ba))))) (q (q (q (q (w 0x246c49a800d1311 0x2632006c9991de2 0x34dc5488d33066e 0xffc0f184fd1ef2) (w 0x78e34f882114be 0x146c6298c871949 0x13f42108d270a3a 0x1fec532882717a6)) (q (w 0x32920fec69f1052 0x78c0fe83c51d9a 0xc9c10580e11ef2 0x297c413876f17a6) (w 0xbfc45d869f1042 0x62c60982fd023a 0x2532070c4e5035a 0x2824284400d801a))) (q (q (w 0x8bc5dd85790ae6 0x11ac02e86770cde 0x6ac2dd86c90c8a 0x26004801f034e) (w 0x199462382071bd1 0x30c06f88711dce 0x69e2a985490c26 0x10ac77380df1dbd)) (q (w 0x69c61a886d085a 0x16c422785490d22 0x1a14004845308ae 0xd3407041a7803e) (w 0x1a140d3839f038e 0x170c2a98f890862 0x115c22985b10b82 0xf2070c01f0012)))) (q (q (q (w 0x243eb81a7801e 0xbf20d5c01f01c2 0x38432a41e398e2 0x2a2c1bb41fd803e) (w 0x7c0fe855f1d5a 0x6ae0d580e10012 0x6c30c8a571b99 0x4c6788d1b19da)) (q (w 0x3840d585c3001e 0x384008801f0d0a 0x114c22b85b081c3 0x69c2dd80130357) (w 0x2407085bb0356 0x16ec0d58011003e 0x26004801f01c2 0x1ab2070ccbf058d))) (q (q (w 0x1dbc59341a7971e 0x1b1455982d683fb 0x8ce004801f0a96 0x1f6c5b08d531a49) (w 0x8cc2e185c119da 0x3c3fe801b0bea 0x186400887210026 0x1b142a586b91566)) (q (w 0x8ce004801f1576 0xc9e32783b90b61 0x2400f803d0026 0x2f4c0ee8ee0807b) (w 0x3400e869d104e 0x1a3c28281030a1e 0x22ec02482110d1a 0x2bdc1cf805d1566))))))) (q (q (q (q (q (q (w 0xef4072802f0386 0x7c004864f0b62 0x260a006c03d0022 0x1a14006401d9582) (w 0x100c1fc814c801b 0x47c50f800f0a1a 0x5cc03a403d802a 0x8cc01e8f31003e)) (q (w 0x443458ab2829b 0x7c01e800d029a 0x3cc2006c2330012 0x2400685570466) (w 0x5342ab87ba801b 0xf6004800d0522 0x2e842d986990d75 0xd1c5fa81c70ade))) (q (q (w 0x2400f800d007a 0xf63218e78801b 0x342dd86c31daa 0x3ab2006c009003e) (w 0x261a0a6c05d06e2 0x5ce30e89a51522 0x25ac4a98b931215 0x71473541c7927a)) (q (w 0x8ce1df8eac83bb 0x14321a0c64b19cd 0xf21b7c1ab00ba 0x155c559403d8b76) (w 0xa5c5518eae86e7 0xe7e30089bc86ef 0xf0e1828c0d0ed9 0xe21e2c23b0905)))) (q (q (q (w 0xe021ffc00f0026 0x35c2210c5570c9a 0x2b12212c3351ada 0xc541898265055a) (w 0x11ee18a81e68627 0xaa2261c2b91209 0xbe417644fd9ab6 0x3c82176ce190cd6)) (q (w 0x190c51542098412 0x75e32781d689ff 0x253a280ccbb107d 0x142e5e9859b0336) (w 0x2732288c68317b5 0x193c791451f8bf2 0x14c628886830fc6 0x1414335805d0465))) (q (q (w 0x193c3dd42338a42 0x14c22bcc2911b9e 0x8a2119c5110466 0x72412e8673046a) (w 0x1434222844d0b6e 0x209a114c075023e 0x147c2c08b130a16 0x70c11ac9cd126e)) (q (w 0x14a411485b30d0e 0x1412114ce790a1e 0x39e4193822900ba 0x14442bc82330c86) (w 0x152c59842298d06 0x111635b8f228467 0x440e1864f1b65 0x141450f8445888a))))) (q (q (q (q (w 0x17541198ef90a42 0x346a119c2290d06 0x142e2ab82330c86 0x3aac0338ebb18ad) (w 0x346c428844d07f2 0x47417782f30cd6 0xbbe2828507143e 0x8d206fc0df0025)) (q (w 0xbbc28785bf0d0e 0x8a46e986b90d06 0x8a611986430a16 0x346a119c5571a35) (w 0x8a432482330702 0x8d63438b028453 0xd240e28db31a35 0x31aa177c5050d82))) (q (q (w 0x27344e889791006 0xfa445d82ef0c32 0x175428882290a0a 0xbbe34185030d06) (w 0xbbc2df86830469 0x17416b42358452 0x1a0c36842ef8a0a 0x11342db43818d72)) (q (w 0x1b041a481c51cf2 0x3be429082ee8a07 0x8ca11ac2350a22 0xe02119c2350c92) (w 0x2f9425342ef8c92 0xbbc526850b877e 0x8d41148233110a 0x27dc6fa850a8453)))) (q (q (q (w 0x8d411485210a96 0x8ce6ff84be8453 0x2741de83bb042d 0x15547b28a711146) (w 0xbb204ec2291df2 0x15541de81d71d4e 0x85e3248d1a83af 0x186c2fa8697182d)) (q (w 0x2c944e842298b0e 0x27344e389a90452 0xfa404e86831316 0x144477c85210a0a) (w 0x148428283c11146 0x276288809d1df2 0x8d668b8db116c5 0x3caa176c1ad1579))) (q (q (w 0x1484799450b8c02 0x27677c809d0a53 0xf7a1f0c04507c1 0xffe51d801107fe) (w 0x14c62ee8a2f1e19 0x36da1cdc0130735 0x346a2aac44d06e2 0xffe1fc846d07fe)) (q (w 0xecc2ba80f707bd 0x37c1ff840908ce 0x128c34380c10a0a 0x29c404e84d50a42) (w 0x186c29840f78a96 0x27344e889c71d96 0x1a0c45d80f717b2 0x152c282868707d2)))))) (q (q (q (q (q (w 0x3df207bcef90a42 0x2f3c061868700ba 0x141430980f706ea 0x1a0c77c85210a96) (w 0x30c4fb8f308187 0x1084008839a81ef 0x38621cdc0c3013a 0x15fc61743df8806)) (q (w 0x1f8c30c89c71e86 0xf7c23a83dd072e 0x143c04e839b00b6 0x3dc177849b0a4e) (w 0x3de34180c30a22 0x3dc1c0864d001d 0x3de34380c30a22 0x14447b3842107bd))) (q (q (w 0x3dc1c480c30d06 0x10c6b342ef813a 0x127c4fb800e8703 0x14a407b80c305de) (w 0x76446640c38186 0x155428640f791a2 0xbbe0e28e7a83b3 0x3be42a586c71ea1)) (q (w 0x265204ec09d0186 0x263c4cc897d182e 0xdf406a8de48187 0xf7e6d1896a8737) (w 0x25a21ffc03301a5 0xcac4ae44219a4a 0x17e4746446d92e2 0x3a4a23ac95d1376)))) (q (q (q (w 0x126e544877b060a 0x11d6083847512e1 0xba24fc3831315 0x193c79845118386) (w 0x108621089748a4f 0x1bec36980cf0511 0x14a60e28eb48513 0xdc0198ddb1151)) (q (w 0x2d843998a368a63 0x15562f9862103ea 0x197432d84130f2d 0x1972209cd27152a) (w 0x27d22abc2570bee 0x3c67c45038a06 0xa240678d4a8af3 0xa2637986ef0db6))) (q (q (w 0x300a2c6c18b0391 0x28622d7cdef0692 0x75e1de81d707f2 0x1b022dac75d0959) (w 0x27400f8b310a4e 0x22242044527937e 0x98c1044409801e 0x7c2e185028413)) (q (w 0x822281c09d001a 0x19c28186850646 0x102403a83f90236 0x27400685070a0a) (w 0x102470c411b8c26 0x72104c00f1b6e 0x1b0c4de89a108ee 0x7604e8993137e))))) (q (q (q (q (w 0x141408d82f90021 0x385c06f801d0a1e 0x1ad4361801f1662 0x26fc00685270692) (w 0x170457b401d813a 0x27400f86b5003a 0x3cc200ec527137e 0x27400f8b311566)) (q (w 0x75c68d40df937e 0x149c06f86b5003a 0x2744df800d003e 0x37e2e181dc803b) (w 0xd0208dc371077d 0x85c2018c351952 0x2cc400f801d09fe 0x3dc200ec09d137e))) (q (q (w 0x2c244e64217904e 0x296c71e84b685f3 0x12da191c01d0a96 0x152c28381d90ad2) (w 0x340462541d9803a 0x152c54487f7175a 0xdba1a0c5f5003a 0x307c76c4371823e)) (q (w 0xd1c6e7845108aa 0x11141798ee287f3 0x1b040e181a3031a 0x1adc327801d0a96) (w 0x181c6d6418d9dce 0x3c00887fc8813 0xd1c19144458026 0xfe2281c3bd1a9e)))) (q (q (q (w 0x381a1fcc01d0a96 0x149e00e854b1b02 0x1af22f6c50f1db9 0x152c69f45f3868e) (w 0x133411845f7803a 0x4c104423194b6 0x24f2104c01d0a96 0x262a303c90b115e)) (q (w 0x6344a746519a4a 0x2a4459e850f04ca 0x171424f898b0b02 0x273436389d10bea) (w 0x2744cd89a908ee 0x3c8c32786c10692 0x6364b2801d0a96 0x95414b8c1b1599))) (q (q (w 0x201c3b6851d0a36 0x1d643c78e270f0e 0x1bb232ac2b308ee 0x160432a465788b6) (w 0x266c47e88c110fe 0x27442fa809d0862 0x1b0419489cd0d8e 0x24dc2a58f230c9e)) (q (w 0x198a32ac01d12ca 0xf1c3ef8a87100a 0x17d41be85d5117e 0x1e418b86f30db6) (w 0x230443f8c190812 0x266c4e6843111fa 0x24dc12c8f23013a 0x197600e86c713a2))))))))) (q (q (q (q (q (q (q (q (w 0x17d42fd839b117d 0x2f4c37581310737 0x9bc32e8827105a 0xacc12c865504e2) (w 0x23f4460818d126e 0x26a436389d1139a 0x1b04194809d1336 0x742a58f230c9e)) (q (w 0xdc4407418d92ca 0x152c32786c10692 0xdc67918327003a 0x3d6c20f8321046d) (w 0x9944a786130722 0x111c0c3818b0caa 0x2bdc2d9805d04c6 0xc9c1b885110b62))) (q (q (w 0x2741a48965031a 0x193c36089a90d8e 0x61e00e854b1e46 0x5b20c6c5290ca1) (w 0x27e20a8c151024e 0xe6c2fd846102ce 0x7d40a841679a4a 0x59a0b6c2e705ca)) (q (w 0x209c5e986ed0aaa 0x17d46d1882914ca 0xd5c15f816d04ea 0x63449b825906a6) (w 0x20b45e987790dd6 0xc146d188271042 0xca40c3834712f2 0x23042a5864f0d82)))) (q (q (q (w 0x3c8c218899b11fa 0x1b1c4e885f5013a 0x17da0b3c9cd003a 0x17d43ac87f9104e) (w 0x5b630d858708ee 0x201c669820d1d41 0x2e1c3f58b750fee 0x1b4c1d1861b0bea)) (q (w 0x1e418b86ef0e8e 0x23040c3cc190812 0x5b4136826f04e2 0x27444d48167138e) (w 0x266c4e6801d0d8e 0x63643f88fd013a 0x387c2c487ab1039 0x18bc30483d883eb))) (q (q (w 0x29944138b750b12 0x186c41487fb19a6 0x7d462542378bea 0x20a45e98b750ff6) (w 0x13940c68263904e 0x186c2fa84311182 0x271c0b6826f04e2 0x1b1c4e889a902ce)) (q (w 0x266c4e68f23003a 0x1ada0c6c87f013a 0x25e41618ee719d6 0x2eb46d1894f0a1e) (w 0x27442fa8f231ee2 0xc8600e89cd0d8e 0x182440e8e0503f1 0xb745328e1f0476))))) (q (q (q (q (w 0x312c5e9843109ca 0x1fec6698183104e 0x6344b283211052 0x271c0b685f50c36) (w 0x1b1c4e889a902ce 0x266c4e68f23003a 0x9d40fa4371813a 0x334c0c1837112f2)) (q (w 0x2f4c5ba87fb1896 0x139419088271052 0x186c2fa84311182 0x26a40b389c702da) (w 0x3c8c00e86c713a2 0x21fc04e899b139a 0x334a0c1c18d12ca 0xbfc3fb8c3703e2))) (q (q (w 0x3a6c505880512f2 0x60c49b825916c2 0x271c30d818d12ca 0x1b1c4e885f502ce) (w 0x2e1a0b3c9cd003a 0xe5c4e383410fd6 0x16bc08f83230a06 0x1b1c4e88f230a96)) (q (w 0x59c0ec89cd003a 0x1fec6e08ed88307 0x271c29388290ad2 0xfe44bc81d71b46) (w 0x27442fa81670306 0x3c8c4e6801d0d8e 0x230443f818682cf 0xb744d489c711fa)))) (q (q (q (w 0x59c4e6899b06e6 0x230411b809d1e46 0x5b4137827105ba 0x59c1b989a9138e) (w 0x2744cd89cd1e46 0x17b4713418390fe 0x152c0c1897904da 0x17d44e38587003a)) (q (w 0x3c8c0b38373139a 0x2744cd89a908ee 0x9cc131418392ca 0x25e40b68da304ea) (w 0x13944d481830be6 0x230443f801d0a96 0x271c30d84311336 0x59c2fa809d06e6))) (q (q (w 0x8c20b6c9cd1e46 0x3d2c22884550be6 0x19640b686b90ca6 0x59c1b9801d0a96) (w 0x3b544e8416d9e46 0x59e0b38f2302da 0x339a0b6c0131c29 0x225c33841838d8e)) (q (w 0xad448e41878c22 0x2ddc0c186b8831b 0x152c0b38f230c9a 0x2aec1044167803a) (w 0x27400f8373001a 0x760b3801d0d8a 0x16da04ec49f1335 0x27944a74167835a)))))) (q (q (q (q (q (w 0x1dbc10c418392f2 0xaec19b8df703af 0xc5428987c083b3 0x37246d041f58576) (w 0x1d8c3b786eb050a 0xcdc5878219105a 0x2a9c4e04209862a 0x1d7c4fd88c3018a)) (q (w 0x244bd8301161a 0x259c132891f133a 0x144c0f3423192a2 0x247c05789b7062a) (w 0x2674165896705aa 0x26aa11bc2d112a2 0x25ec18084890462 0x259c4ce82d5123e))) (q (q (w 0x2463d82d112a2 0x2632118c2cb046e 0x8e40b28d25082a 0x2e1478b8b23032a) (w 0x1d8c3bc86eb123e 0x2bc05480b117a6 0x20844168e8d0142 0x27c430089e5104e)) (q (w 0x31ec4e982ad046a 0x259c18589c10d92 0x244bd821103ba 0x1a6c4ce84e5003e) (w 0x11e44db41dd8462 0x6dc5138b7a846b 0x4d44ff42378566 0x115c2bd4239811e)))) (q (q (q (w 0x319467742638896 0x9f418e878f0de6 0x16045898b2f082e 0x37940ca8b491512) (w 0x7040f542858fbe 0xec07281a38346 0x9de13b89aa81cb 0x4407283b107c5)) (q (w 0x11dc4cf40e58032 0x281c4e6431d88f2 0x12da190c9d1138e 0x742af43238ab2) (w 0xc1d443418ab6 0x11dc65784a901a6 0x3c1a069c6e10f36 0xdc61a98355049e))) (q (q (w 0x1e3a1b9c315199d 0x15345f243918b1e 0x286a1cdcc91054e 0x267428984691092) (w 0x270426e8009136e 0x2674586826712f6 0xea63b187bd01ce 0xf660cd86011aa1)) (q (w 0x1ef448f8ad517f5 0x353452143e38ec6 0xeac49c82b90336 0x26743b18bd307c6) (w 0xf8e18a83c71d9a 0x160c0ce8a030929 0x16642d0867b0b0a 0x220c4e981210c02))))) (q (q (q (q (w 0x1ef45e98901118a 0xf8c1e38ecd133a 0x180c30243e39382 0xf8e1f189d487f3) (w 0x10261808aab1645 0x2bb419b81fd1069 0x89c0a482f6882f 0x89e13284088293)) (q (w 0x2ff2204c71901e1 0x1914751441f863a 0x114619b895a888f 0x26c2234c89f133d) (w 0x214c0ba44898bf2 0xc744c7417598f6 0x3a44223431d883e 0xd3417a43bf877e))) (q (q (w 0x32fc00e831c883f 0x140e1b68bae888f 0x26da288cc310f8d 0x344ad4527801a) (w 0xd9c05781c7042a 0x2264484893b12ae 0xa7a0e3c8d510ae 0x35446c7429f8c02)) (q (w 0x1a744ee8ca68a53 0x208c21e83f28a97 0xe001808d15d6 0x1e3a2aac08f0b21) (w 0x1554059827f1b3a 0x106437786df0e16 0x1a74248821f026a 0x2a2453184790dc6)))) (q (q (q (w 0x359c62f8146826b 0x9fe7378c5c843f 0x6ae25b81ab1d59 0x133c2aac3b50b82) (w 0x12d625a8eac8ab7 0xea2afcac3161d 0xfa01dc0d90022 0x10c16780d901ca)) (q (w 0x171c6b440d989a2 0x15a623f8d2881cb 0xcdc156826506e5 0x4c00885788b13) (w 0x3c1668cf88af3 0x1eda2c7c0130022 0x1b0c53f88eb14ce 0x4c008800f003a))) (q (q (w 0x33c42c787d30576 0x164643c8be51492 0x3cc4072c4dd01c9 0x8b22f6c7db0b5f) (w 0xfc01c84a50b5e 0x163c43c8be51492 0x4c00785790596 0x132c798422d8022)) (q (w 0x33c453587da8b5f 0x33b443c8be51492 0x3c40a88eb08f2 0x12da2fbc0110026) (w 0x17dc07284cf0aba 0x8b474b83b7003e 0x2bc15d803f0072 0x2924678858f0fa6))))))) (q (q (q (q (q (q (w 0x15e4165887917ca 0x4c00788150b22 0x2f1a116c6830022 0x1a1467882650a26) (w 0x11e416b8de30afe 0x8b462c82d911d6 0x4c00788150706 0xd3c71c42d98022)) (q (w 0x20541c1822d18b2 0x16ec6f185c919da 0x4c008800f05b2 0x2ca413288f2845b) (w 0x17b4341822c85b3 0x4c007803f0072 0x4442a422d8022 0xd3e2d78013001e))) (q (q (w 0x129c47585690889 0x8b400d8be5003a 0x4c008800f007e 0xede132834f1d2e) (w 0x15a64178c011bbd 0x15e611285371071 0x29243db850119e1 0x6c43c88130f76)) (q (w 0x2f942538445045a 0x4c008800f007e 0xfc1db8210807f 0x9c41998424807f) (w 0xa6414d817d0cfa 0xacc3a1877303a6 0x9bc4f543b7836e 0xa6614c829b04e2)))) (q (q (q (w 0xd6433081651a55 0x1af435c83290c32 0x1dc43b78a650f0e 0x12ac29985390532) (w 0x1e041db875d095a 0x11fc79886c50f52 0x3a5c12c801d11d6 0x4c116801b069e)) (q (w 0x6dc1598011001e 0x74a14cc03f1bc6 0x6dc3b887410336 0xd6629785ac83a7) (w 0x35b42c58191046d 0x1af430c853306b2 0x297419483330d76 0x3443428cf103a6))) (q (q (w 0xacc0db8299019e 0x3cc436287a90f02 0x96400e88eb08fe 0xfc6f1834f1d2e) (w 0x3c009822d0036 0x29ec67841918022 0x204c3dd8a490f6e 0x2f9401f8de30322)) (q (w 0x44007801310f2 0x3a5c00e88eb08fe 0x7d440a403f869e 0x4c008800f0d06) (w 0x23ac0c8c34f1d2e 0x440078029003a 0x1a0c08141d38026 0x9e40e987d305aa))))) (q (q (q (q (w 0x44007803910f2 0xfc3e682110026 0xfe0098011001e 0x1f4c10880290321) (w 0x74475803f09c2 0x3cc40098011001e 0x3a5c59688e68053 0xa424c8337069e)) (q (w 0x1a0c2708102807f 0xf2401f87d305aa 0x8b400d803910f2 0x3cc4008800f0026) (w 0x316413c80290932 0xcdc14f40398482 0x33b401484990036 0x44009822d0072))) (q (q (w 0xca46e2403f801e 0x96441d86eb0552 0x40e40982b90036 0xf240818bc30551) (w 0xe4676803f1026 0x8b400d887917ca 0x1264008800f0026 0xf92007c2110052)) (q (w 0x3c8a009c4730b96 0x5ac11e401b801e 0x98201cc7530053 0x18dc2d4403f845e) (w 0x9ac36d8c8f0dfe 0xa6a081c67d04d2 0x17fc34e41918192 0x34944b041d38a36)))) (q (q (q (w 0x8b602188fe83eb 0x1af2117c3831219 0x8de1a486bb08ae 0x24b214ccb691331) (w 0x118c46e429f907e 0xd2646488cd11fa 0xd3e00d85511c25 0x92e356824b0d61)) (q (w 0xcc01a88fb1131 0xede2ac801a86b3 0x362177c2ef0035 0x293c11240d9875a) (w 0x11e471343c980ee 0x137c021801287cb 0x10961628c8c8027 0x12fa222c1a713a9))) (q (q (w 0x191400d450190fa 0x266c28989b48a5f 0x163e269869a8b17 0x254416382bd0aed) (w 0x15de4ce8939123e 0x16460e285bf1a19 0x16a630784710cdd 0x274203ac0750035)) (q (w 0x192c00d45ad8c3a 0x247c30e89188b5f 0x12ec25a84b68bdb 0x17de25b854d096b) (w 0x3c3c4bc45ff8776 0x2b0c10a460393aa 0x262304cddd0c0b 0x1004436806307ee)))))) (q (q (q (q (q (w 0xa9406b801b00ea 0x1ab440583290c32 0x1a0c342801f0d62 0x245204cc6c91f16) (w 0x35e4a389a1141a 0x1d645218281092d 0x2612140cbd30f7a 0x3342307c9890526)) (q (w 0x31bc5764613862a 0x17bc21184068c8b 0x192c62044078bd2 0x19461f1898c8847) (w 0xdee36b837b0de1 0x194e44f8bcd12b5 0x144c5448adb1365 0x195635788e31066))) (q (q (w 0x10d631284350cb5 0x6a312cd3b0d39 0x22c05b46418c82 0x320205bc0ef01e2) (w 0x16fc73540ef8032 0x16d43ad40f1838a 0x196e22b83408b6b 0x243a32ec5510035)) (q (w 0x290c4b4422f845e 0x19b614989308cd7 0x86a345c5f91265 0x1d3c3c980710a7a) (w 0x12d2038c43d03f2 0x14dc4d7443d88ae 0x8d44ce44b59346 0x25ec1338950846b)))) (q (q (q (w 0x59e1cb81668d1b 0x181e4a9860712d5 0x25ba04fc09f00e9 0x11e4489468f8662) (w 0x1c144824691921e 0xe843e58b148d27 0x1a5e133875a8d2b 0x8dc5a184531699)) (q (w 0x8de3248bc90682 0x6a1a0c3ed1d0d 0x156417146998c9a 0xd4407d893a8d47) (w 0xaec15f892086a3 0x1a9c26189068d4f 0x145450787128987 0x24c4b546ab9992))) (q (q (w 0x1ad605786048127 0x181458746b7961e 0x152a35fce1b0c0b 0xf64413454b8c02) (w 0x1b5615c89f1062a 0x82613282b90411 0x152e28983830a95 0x1c164c683e315e1)) (q (w 0x2542387cab30035 0x242a389cccb1cb2 0x1c8648f85ed1cae 0x26744b581a11cad) (w 0x1c86390891a8e67 0x1c4c05782bb15f9 0x22ec390873315ae 0x7c00e800901be))))) (q (q (q (q (w 0x3c2c4d047138d0a 0x209c4dd85811326 0x76c33b47218e56 0x11cc34d852f0b66) (w 0x2439084dd0d92 0x1c4c00f85c3003a 0x17644b641db8d0a 0x2e4c57e8763134a)) (q (w 0x176618a80af161a 0x17e41c1847708dd 0x244410c83730b02 0x23244258919121a) (w 0x316c57e4373911a 0x3ec1b980af0bb2 0x7644ab40fb95ae 0x22944c7890f03b3))) (q (q (w 0x2b5c07d886311c2 0x26ac0d7896681f7 0x3ec4bd891f1d9a 0x298449d40fb82ea) (w 0x24f44838ccd1286 0x250207dc0fb12a2 0x26744c7890f03b2 0x3ec43188e1114a)) (q (w 0x8ac0d440fb95ae 0x7146a48b0101de 0x76c02380fb0596 0x7c2e1801d0012) (w 0x2ab400d40ef8d0a 0x1c4c2e1801f01f7 0x27ca077c01f01de 0x25c44de89bb05c2)))) (q (q (q (w 0x264c4d08477027e 0x163c4e08f6b12ba 0x6a600e80090d9e 0x22ec1088145084d) (w 0x240d484e103ba 0xb5400f85c3003a 0x14bc00f80df01de 0x3fa0a2c01f0c32)) (q (w 0x1414084809b0ada 0xf4c2a4805d06de 0x26e2e182d509c2 0x6c04d847506dd) (w 0x2400f85c301de 0x170c0a28ab9003a 0x3be341809b803e 0x1682084c52f0b6d))) (q (q (w 0x1c9c4e0414599d2 0x6be4ed89628353 0x17920ecc18f1a91 0x76e26989d9077a) (w 0xdbe10c83151859 0x30a45cf43738336 0x2a24341869f1332 0x86418a8a790ec6)) (q (w 0x22f443d8e71055a 0x9944e984d311f2 0x1a140ed8963129a 0xf4c70489bc87a7) (w 0xc541328b9a87a7 0x37c7a7893488eb 0x27bc4138bd3035e 0x272c45d894d0b02)))))))) (q (q (q (q (q (q (w 0x11fc4de8abb0d0a 0x744d983d3134e 0x66c4068a00835f 0xdcc49a456d84ca) (w 0x25342e18265055a 0x22f443d86850d36 0x6bc73889d311f2 0x13844de458f92c6)) (q (w 0x9941b9458f8b1e 0xb4c49a894d06e7 0x39c42c782ab05aa 0x23e445e887b12c6) (w 0x3e522c7c1af13a6 0x329c305860d0572 0x2b9c50e8827073a 0x22f43dc87bf0f7a))) (q (q (w 0x253406f89351de2 0x33544c483830d0a 0x274c3418999059a 0x23e41e989a7035e) (w 0x3a521cec58f10f6 0x124428989b30012 0xe0c34280df073a 0x33544cc8ef11312)) (q (w 0xf4c2c782cd0d06 0x5b21cec1af13a6 0x2474a80ef16ca 0x274c28986cf1366) (w 0x122c13c839d035e 0x269c23b84910a1e 0x2a74069449187a6 0xce441388210f92)))) (q (q (q (w 0x371c37183370676 0x34e18a84770a6e 0x258c2b88c7d0b11 0xb5406f822d0086) (w 0x34c4d980091d2a 0xe0c4c484e30d9e 0x21ec245849106ea 0x168c07388f9117a)) (q (w 0x6bc4e983d3134e 0x8445258279073a 0x25dc1e788ba81a7 0x17c437189b30012) (w 0x274c4a689ef062a 0x1a144cc8827035e 0x2606987bd0d06 0x34e4bb83090421))) (q (q (w 0x271453d847914f9 0x274c00e89b30012 0x84449a897701a6 0x4a41b089fe81a7) (w 0x15a0d7c4f709ea 0x35e4146439d8d06 0x1d8c3ca8cab04d6 0x1b8c28988271752)) (q (w 0x15445f243cf88f2 0x2e841a386c50d7a 0x15c1e789b287a7 0x274c7c88683061a) (w 0xae40cd89bd07a6 0xb34342894d062a 0x271447c88bd10f6 0x34e06989350012))))) (q (q (q (q (w 0x844186c2b306e5 0x258c47c88bd10f6 0x34c7bc89d3126a 0x75e0eb8a5c86e7) (w 0x8441e7c2b308e9 0x34e49a80d312c6 0x34c23ac5131495 0x34e1b9801d1366)) (q (w 0x2423a839d1365 0xe76004839c86e7 0x31940b287570479 0x6543ac86eb082a) (w 0x209c41680a1033a 0xab458781e71752 0x22f443d831504ca 0xe744d980d3039e))) (q (q (w 0xdcc00489c50afe 0x32444d341e78422 0x31e404c85330a6e 0x1d6452f89d304ce) (w 0x26f441388210d8a 0x15fc4d984790dc6 0x8444cc8057062a 0x118c0f389630d06)) (q (w 0x244e280d305aa 0x21042f3409989c6 0xe6a069cd090716 0x9f437141e781b6) (w 0x376414086e7104e 0x27141b9c57f0706 0x144c23c80991312 0x1a0c02b89b31332)))) (q (q (q (w 0x15e342894d0012 0x26600d864b15ed 0x94619f8251152d 0xcfe44d890300e9) (w 0x3a121c5ced11329 0x197435e439b8a6e 0x1b141a7439d8d8a 0x2c54066890c882b)) (q (w 0xf6e2e783db0956 0x258c7388de71331 0x274c02b894d1236 0x11d643d88bd11f2) (w 0x2562248c0571235 0x134425e41c7838e 0x1b8c48944ab8762 0x5409144bd921e))) (q (q (w 0x5e00b8122802b 0x1d208fc11f00e9 0x2ec03a40b98172 0x37606e80748177) (w 0x77203ac11900e9 0xaec3094119803a 0x7761368cfe8247 0x89a281c0190a05)) (q (w 0x168c59f4227855a 0x8e601082388aa3 0xf6a21ac57f0869 0x9941bb43db894a) (w 0x15c605686aa86ef 0xdc20ebc2ad03ad 0x840d74371857e 0x163e2bf8694835f)))))) (q (q (q (q (q (w 0x17da2dbc4cd1921 0x34e478b45cf8992 0x6541bd45d996be 0xdee36c859b0b32) (w 0x852309c739037d 0x157209aca63026a 0x7c25d8c9108a6 0x1a0c0ed84d301b6)) (q (w 0x25cc06f8924842b 0x8444bb8c790daa 0xae46a6866a8abb 0x1a6c4928e250b8e) (w 0x1d8c2ae86c90756 0x3bac587882717a6 0x25c44a982cd09c2 0x1a0c4b582110d0a))) (q (q (w 0x157e2af8b1e8cd7 0x25ac108866b1216 0xecc5e0466b8d06 0x1a0c022809301ca) (w 0x138434d46778422 0x1b242dd8677059a 0x25bc00f80df12e2 0x254c341896b0a26)) (q (w 0x3bbc4a9866b0aba 0x2ffa2aec4a50d06 0x24944b482cb09ba 0x19ae4bb86d51522) (w 0x197451586471781 0x1b144b785130cd6 0x8444b5855d003a 0x15764b889530d06)))) (q (q (q (w 0x19ae31583390d5d 0x1bea33bc33b17e1 0x2d6a355c443047e 0x25aa389c7e514da) (w 0xb2c30347218d06 0x137434d84630d06 0x2d5a393c5cd0d8a 0x25b42ae82650eb2)) (q (w 0x84428989711c12 0x25bc23c89730afe 0x1572395c96b003e 0x236444e82110e3a) (w 0x1b2434d473390b6 0x15fc399896c8e73 0x7c4b5896f08f2 0x1cce395897b12e6))) (q (q (w 0xb344a981e712e1 0x1cce39984d312a6 0x2274342871d1279 0x25cc2bf885b11b2) (w 0x25ac4b784790e66 0x1cae00f872b12f6 0x144c77686b51279 0x25bc4b5890b0d0a)) (q (w 0x1ad6341872b003e 0x75a395c6851279 0x216c46c889d02ea 0x275a399c97b12a6) (w 0x1abc6e5892505aa 0x63c48585b30c32 0x75c1b78af9035a 0x254c0ba8ad7055a))))) (q (q (q (w 0x1ad442d88d9113a 0x25bc00e897b127a 0x15744b647418a26 0x1d1e1488dd10e87) (w 0x2a6a3adc3b5116d 0xa442ae47818a7e 0x25bc3ad896d0e82 0x1d0635a84dd0a26)) (q (w 0x24f44858b930ab9 0x1abc64281b28f27 0x36fc30c835d0512 0x1dbc3e485b31902) (w 0xdbc0d681790ec6 0x2b5c39982ad0432 0x1e4c3a3895302ea 0x146c4b7801d12f6))) (w 0x236444e85130a3a 0x129449e86b510b6 0xbcc74108ee 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,7018530795329335148238718489501715),(3,15089733908562725355524),(4,1121528264113987696),(5,9445854494552153841833),(6,136903896236219),(7,2040014),(8,1687715),(9,8892344063958369771673),(10,119857707450523),(11,119859854934171),(13,206),(14,2089179),(15,136904634491092),(19,3113005),(20,6491123774564556857594492190171161),(21,1085498367583641769),(22,831994842449396930543895257113),(23,127558852665510),(28,7870367241694127578591702049595417),(29,968387182602690711),(30,1148554810352263374),(31,16108069041),(34,11275534473),(35,13423018121),(36,13423149193),(42,15089778950057228369924),(43,136905305038960),(44,1531270608053706825),(45,1049465171914481850),(46,127558852665547),(47,970644126849359521332597170201),(51,13691617436),(56,172879228499638258845803380607088704225286),(57,208912913965085),(58,873801142919995547),(59,1720444882751512638),(60,25502064669),(65,1121522766086627540),(66,23019225180),(67,115465033918152339079446559),(68,12618144960200965808201),(73,524947029810927451741702537269),(76,129208187412681),(77,1121524964774281385),(78,136353670561861),(79,873787398487720084),(89,10182836931263069331474),(90,10182981046451145187346),(91,5679758057313661730065217503830024),(92,873797844385079445),(93,959373384130699413),(94,8301940156211544694937),(96,98966449619093),(97,886437612163975315366561538132),(105,8855509141298811044037),(106,188186834760201105790816354310),(107,4543789643962058433967509891334199),(108,4706051406344565178882789412642967),(110,968380584794800279),(111,136904701305001),(112,628938225310642868455247904894),(113,123157786034227),(114,9187564039926101622920),(117,13208364209366475989071),(119,136904902926505),(120,132506654793897),(121,1414162722144469018),(123,1333164457022914577),(125,132506722296023),(126,572019282264178729),(129,3992006271094770016178314993566865554625576964),(132,1085495069048881318),(135,15121510078609214046209153087049875460),(136,130869688371029469389119510),(137,31606021166182012653198222890172974050588663791620),(140,75264192546667947235811454),(141,963883583579685063),(143,986394983572717723),(144,1603468390025502793),(145,1387155418031357977),(149,1477307135977652241),(152,1441185969377509405),(154,1032469801415548526315566055428),(156,963872586918969395),(157,130869614444426742494085140),(158,8486502191785355862216),(159,1144046262452748399),(162,59378191794212),(163,9445746397715736690840),(164,855786745618448533),(166,127558852632771),(167,1144027567533523127),(168,23575750731573682906464262),(170,10330604554030355259400),(174,115465033918148490453106719),(177,12617982821817884336153),(179,1071984270165729319),(182,16107815024),(184,8855491124143401115684),(185,579420623296177000079990423637),(186,139650460467263),(188,5050894463496434704827795850829882),(191,1342104577746755623),(193,9150422829053923229716),(194,1342132618984276011),(195,9445818464107142906029),(196,12080996517),(198,136349642858551),(200,93694038668630719277031449),(203,963886880704323638),(207,10773132750418941878306),(208,8855491114250145751124),(209,70124486763725866201800840),(211,572017632124567612),(212,1144042963245850727),(213,1044962121640239302),(215,31606021167544139204145519899826778643484100395014),(218,1612358492499599401),(222,10846928735012546469922),(223,10847144907794660253730),(227,6896635824066485652142977327292470),(228,100066833784994),(229,126455112851618),(230,1080992568865448047),(232,1144046262184214612),(233,208914390622285),(234,1333094629511577608),(235,314455510358071176356681531396),(236,9187518980837935743013),(237,1121523315238166681),(238,93696436884974090198638617),(239,1860040527677186101),(240,101716705083529),(241,1053946778960019610),(242,77380144857966264442429647),(243,8302007728898659770521),(250,107603031841645752912257078),(254,1896049531674861590),(255,3615868116210773565476),(257,1058448727910678691),(258,136351656140851),(260,314464577301718287724759269380),(262,1342104578082299938),(264,2039860),(265,126945844892429426602377308),(266,9372067508911399690393),(267,230905026011189),(268,1039908018682140691248810344452),(269,1486240109874995269),(271,42540001953665783239045755561426747528),(272,128452353101016640017219620),(273,104466155446440),(274,1540300897656692758),(275,265742618141655060),(276,4169446102449175216201),(278,75263602201309745218134169),(279,954873082366435352),(280,76775976996971740111642750),(281,8191322751510791807128),(282,1144034166347645011),(283,77380661353286780111732922),(284,1541626556400713137611967782060038),(285,1914091971288031279),(286,792373507637275007030577659936),(288,136903023583401),(291,8377598313280522735265044985069572),(293,210015244501039),(294,38387453542908282603651134),(296,38387564232380471254048809),(298,1441185969377484841),(301,11216124826914795126824),(303,572019282264277054),(304,16107577516),(305,9445809449759787311264),(315,1144046262184230998),(319,486421199107579952),(320,1042375135155454510495603130421),(322,126034464676388372138213380),(329,8523751527),(330,421967250557172199599835668075929242042372),(332,8855491114249071943764),(335,11364176226488867577909),(337,1085498367852109997),(355,628937620404921124780940181586),(363,15571149006),(364,29621892683360896285057049),(365,210470662604424519479910858758),(367,10994736877532027912235),(368,115758816687716191296962619),(369,1153061708514443471),(373,6369414459848786694579663816376346),(374,196823789396038),(375,9408884439712504668329),(376,15238064547260976152670),(380,9150666053125447942254),(387,1715930288813129778),(388,1080956278068961333),(390,314455510358071178005948973060),(392,1387139475112828948),(393,486439340982312980),(398,119861130461267),(400,13208985781440727531558),(401,1148536666665377990),(402,14228742341),(403,1148545463832142019),(415,7932973754488771240105),(416,17780270328602092265278209970992627716),(420,1152961089709998097),(423,140754603040993),(424,100067638968377),(428,1396215943801511943),(431,229253677752355),(435,314462461829107905917286924292),(437,128451984265228652957433923),(439,2576019541155550585671783714701316),(440,3568225412492302653364547103683238041672007684),(441,31133234465860564644601909),(443,2287648496959243943958),(445,65305546098163960627262069445190795268),(447,11363464596172743024660),(448,4706088545755149215797724698714265),(451,25501802541),(453,1035947775290556509),(455,9445854489604351402137),(456,1878059873988919331),(457,116561924366530),(458,9187519003931237343439),(460,38458348969188317341403284571224584993843634552836),(461,7896026188505233973311),(462,140204444491966),(463,16107962477),(466,572013783364026447),(467,12027664488512367419458),(468,8539523391940764817452158882848793),(469,1121528813467279513),(475,17114587351),(479,5192893615759984079113828429217960),(480,126457461932231),(481,20871741499),(482,38825831702291975976494805207440129520393466724356),(484,572007186294095894),(485,93699647181460495489728571),(487,50581226299433),(488,101561870416186148748034056),(489,9408960997606695567543),(490,1657386792662163497),(491,1541591888941272553707278082113540),(492,15532667449810442690601),(493,846820507485345317393741307986),(495,1711484419116466260),(496,70125372288515545213763736),(497,15533302540925483425845),(498,3984938123268387938354),(507,13758865588),(508,14315182367881767813124),(511,193134968324319696343904960528),(515,8781708644858772078762),(516,12580931677442910879752),(521,500952138589626941808174621418806397075462),(522,140204444573921),(523,572008833413980182),(526,1144046262183968822),(527,1144017671995965610),(528,107603031922750680258486330),(529,1058472920455176358),(530,968378385771700377),(531,1720477324451766382),(534,1080994217731006676),(535,11364338363774450180132),(538,13578415989046484197455),(539,13577312604388126744624),(542,72241878051678418387001542),(543,228706942304318),(546,9372062942631488618556),(547,117661972283475),(552,981884782848458815),(560,1513254010252525640),(561,1153058407294771353),(564,8043744286523381202967),(566,123157786050623),(567,127243427452557489923858453),(570,76775977105058130967298160),(573,50581226299412),(577,4694460689036342772768895390291027060418723844),(580,128657491075162),(583,115464222261395501860978719),(584,136905304703000),(588,17047339134),(589,15385584476991726772274),(590,6937178365188342412731275467743314),(591,136352864313413),(592,136351657132089),(595,1148547113099509926),(597,8191322756459869184150),(599,39881586526911834102938031823738617940),(601,579387977797812130688010534940),(602,8486484176281428344927),(606,14020507397296459579416),(609,98967322034233),(611,999917329071923353),(633,2231332483792551053195901590274098),(637,3858156880637391879129872562009310750438457350),(638,7896062248093343768728),(639,1148554810352263390),(640,8302003215952042541206),(641,8560329690030137589928),(645,508940846713184282),(648,1544785255562125380),(655,16644915309),(659,9372067502312450408538),(660,486421748863377444),(661,123709890928812),(663,16175194343),(664,188030850342919),(673,235235811468354868127023104006),(674,311989605208896916046913601542),(677,4169374034958592942121),(680,58830784856124),(682,1121523315305537737),(683,1657386792662163501),(685,136904701567177),(686,1121498567635583030),(687,414379000178581529),(689,940939010721994251028346396754),(692,4381498186131399628722547152666716),(693,7896161310237211942935),(694,3615931166605556752425),(695,140203773452439),(696,27506198712051302064660488),(699,6247611095545119411700534336274468),(700,572017631923200022),(708,38385424153314360788303876),(709,136354073313373),(710,100067035119783),(711,3800452665383399792678),(712,1085496718316200105),(722,6287861445034861686845379528671236),(724,77380144857965714686615757),(726,1117024657506951275),(727,16040943847),(730,3615953696699328118806),(731,1013431976378949785),(743,8560329705424642711750),(745,123159665344595),(748,486422848576331818),(749,1531274456948449348),(752,10404224894390134603803),(753,1878054926186635317),(754,1121514518541164697),(758,9371999915327724838936),(761,1153061707239088311),(763,8560329705424709935302),(765,195720251088973),(766,10805797016),(767,8560329705424709935299),(769,1144050657277100124),(770,414381199201837076),(771,762635144131242374202502119482),(772,59379735502868),(775,1080990367828926536),(777,14905428604010761609250),(778,1071985916682657955),(779,16108069021),(786,3984920108869878431818),(787,62129319673903),(790,128654940938292),(791,1612347497383387183),(797,2555858464789129534723152861593606),(800,16175194347),(802,4685914399168258302005),(808,15533302540930449915957),(809,539796868861600480423515447349),(810,72543592529311519367217212),(811,1657439569421631529),(813,131406673731798),(814,17114603743),(815,767586904140746863177292742709),(818,123160135106733),(819,7220805245081456353340006162628614),(820,38387342839901100647579680),(821,210015244656687),(822,1035920281795698728),(827,210015244443679),(832,237501088940082),(837,128654135631912),(838,1144016572014116915),(839,981886981871714367),(840,981901277200539672),(841,841850007206675450817648435240),(842,31133455840301347552960550),(843,1927594522087743541),(844,17114718443),(849,1153061708514386127),(851,98967321255961),(853,117572131562575955409108998),(857,77380440019376194557911200),(858,136904634220602),(859,414381199201837081),(863,67707889633648525634347028),(870,25692219556204164505796614),(873,14351864145614343290884),(874,7583735849),(875,14499438098204019703812),(876,1769969080590188548),(877,14647012050793696116740),(878,14942159955973048942596),(879,14794631044877875544068),(880,15089787958356128956422),(881,208913316880444),(882,1720444884026613847),(883,3615976216347537866788),(884,3800452668132514504777),(885,3547457),(886,1657386792527724585),(887,14315015698961427202052),(888,14499483139698522718212),(889,14610163604140780027908),(890,14794640053176776130566),(891,14942204997467551956996),(892,129660688624812113319378964),(893,14351918195407746891782),(894,1144037462735388731),(895,14610172612439680614406),(896,119988027662287466500734994),(897,117570176023058208151322642),(898,9371900862525074186293),(900,3252501),(902,13135613054937746448420),(903,140754603008222),(904,1724143482219477548400143193260040),(905,1607835650345312324),(906,3449113),(907,3514649),(908,2793753),(909,3186971),(910,314466391686580903445161623556),(912,136901680595002),(913,13208440770560141221967),(914,15533212478827332804681),(915,51180450468730341340656264290031337530),(916,1474612),(917,136901680382004),(918,3219749),(919,3252517),(920,15436873827),(921,9371783759034594009126),(923,3252519),(924,9187564043776003080376),(927,3449129),(929,1121513967442149430),(930,3547433),(932,3219755),(934,6288126397753543026389018359554098),(936,233103042428978),(940,231453774987314),(941,8523409192380991725769),(942,3514711),(944,3416373),(945,3449141),(948,3547445),(949,13208332681418425950249),(951,3449143),(954,3547447),(956,3383611),(957,3416379),(959,3547451),(960,1720444884227907663),(964,6862999497235124338738),(965,3383643),(966,3416411),(967,229254751731762),(968,3219787),(970,231452701007907),(971,2292105426830165765949484571869188),(972,3252551),(976,3481929),(977,3514697),(978,52178243255081260601996605983754985491),(979,3187019),(990,3449173),(994,3615985224646304251954),(996,3449175),(1002,932356736383549611),(1004,1720444884227645487),(1007,3416421),(1008,175925887434769),(1012,1616854396015837225),(1014,197370860912702),(1015,4685936919366223913033),(1019,3416427),(1021,3481963),(1023,1531274456545771587),(1028,11363464597822077575204),(1029,14094370921041806483550),(1030,227055728476210),(1036,195719982325801),(1038,1486237360290619461),(1039,130857655943341),(1041,12765570287955625025562),(1048,2213875031462952386601),(1055,169328750534697),(1057,1387141124581662761),(1058,25703620661),(1060,123710025162878),(1062,132507057873052),(1068,9187564039926101622980),(1070,195717969240100),(1072,1085498367852232860),(1074,1720444883825385534),(1076,107597534220988089853354004),(1078,1080994768224878794),(1082,8892402629444485013660),(1083,1080990364607701016),(1088,9445881507353757933721),(1091,896301837887633380293108015195),(1095,3984766966688788135956),(1109,1053968771675201647),(1111,11363577188362450542617),(1113,1144042955796766823),(1117,16108044397),(1119,195720318378052),(1123,1720477324451766366),(1125,13135162773049664241864),(1127,572017632728244265),(1131,210015244501023),(1133,1121527164602753222),(1135,116561924382917),(1143,138665908974841367788668502024),(1149,11437233557519181594646),(1260,972895730301067417),(1261,1896069324696117301),(1263,4169446096401727111236),(1264,14462598659850004201478),(1265,1582191371073917402547305542893572),(1266,486421199107563540),(1270,1040453574210543817),(1271,25502253109),(1272,25502294069),(1288,69958594530104525375331509517569540100),(1289,9408852905719825391799),(1290,123159531028549),(1291,1860040527677153333),(1294,3481957),(1296,3481959),(1297,42207329826773290011733107440286924885),(1298,1008905282778734613),(1300,14020669542281711665278),(1302,9408961005855381840073),(1304,60480320782389),(1307,1630365194897940522),(1308,1071985917487964323),(1310,121510263562434),(1311,38386863039906499629850649),(1312,195720318345252),(1313,1603335349118509092),(1314,3383655),(1315,1387141124581662756),(1317,136905304703060),(1319,3137879),(1320,108211478892380371997573199),(1321,1117021365884412015),(1322,1896063277382287382),(1324,195719982514212),(1327,3383679),(1328,38387010726462824154325017),(1329,3416405),(1330,3481969),(1331,3357690259822816436249),(1332,3984960641266122113097),(1333,25692699261632521009700884),(1334,3514709),(1335,1040432131384615062),(1338,209465488818238),(1339,1148541614467752086),(1340,1030031402612367521627907743794),(1343,9445881516149247008951),(1344,1071986469458370723),(1345,15704367109),(1346,1040432681274646678),(1348,3416445),(1350,169881123831858),(1351,25502122043),(1352,508957341266911305),(1353,12544177830023884349465),(1354,186922815889413),(1356,117279824370417759823200260),(1358,1860056470931521615),(1359,195720653889572),(1360,210015244378174),(1363,1013430327178879126),(1364,210015244394575),(1367,1148554810352296158),(1368,1071984270166909129),(1370,1153061708111864023),(1371,1148521271623344282),(1372,1071984270166646953),(1373,1148554809949610209),(1374,196819494158374),(1375,1612349146651091017),(1376,508957341132669001),(1377,3121493),(1379,23891599365),(1380,208922243137644),(1383,1720444883556876367),(1384,25502294108),(1385,210022760964190),(1390,25502294075),(1391,13208364209366475923529),(1392,13208364211565834723401),(1393,2941285),(1394,122060556427291),(1395,3383639),(1396,3468402264857574424596),(1397,1558295504554115098),(1398,210015244501047),(1399,1724938037488025636),(1401,3137917),(1402,572017633064091710),(1403,130857454854345),(1404,2576076488210746442580325522522116),(1405,1540292101295194191),(1407,38365834217467100547490026638572390745130544447492),(1408,70126220762173494508462216),(1410,37726237701609613682603340368872850858710633857028),(1411,23958749276),(1413,572019282264440880),(1414,11363577188362316300313),(1415,25502122037),(1416,1715922041267961876),(1417,25502244956),(1418,12618036868861838114889),(1419,3984938119419493122068),(1420,1396185707164639270),(1421,1603343596663775305),(1422,209463542431794),(1423,12544200349122673680409),(1425,1441184320042999840),(1427,1396149973036736534),(1428,12617964804669589348377),(1429,954862088324022309),(1431,25502244924),(1433,72846340934452039373889689),(1434,1477228511432826888),(1435,195719647043657),(1436,11438098344863561375785),(1438,486442641329258546),(1442,3984938119419493163028),(1446,1071983718196240547),(1447,1531274456680013844),(1448,140754602934383),(1449,2810167),(1450,1720444884228071518),(1452,1896066026362781716),(1453,1531274456680013892),(1454,8892393620597372223599),(1455,208914457518133),(1456,1657386792662171689),(1457,1441214007326736429),(1459,1441214007125401641),(1461,11363464596172608708628),(1462,130304208838818),(1463,1612349146650828835),(1464,572016532612939831),(1465,242661940067096226279310377001),(1466,3449191),(1468,14130485214428430385174),(1470,1715925339601297461),(1471,12618144951404268347417),(1472,572015983461122086),(1473,1603340847884443689),(1475,1612350796187099206),(1477,1878054926387961875),(1478,209465488818270),(1482,62129789435952),(1483,3137905),(1484,1724940787072729168),(1486,3121511),(1487,65289926931152704991846453),(1488,1148520721666203814),(1489,208913383776309),(1490,208914793332796),(1492,3394471156330082484260),(1493,4169459615447818666026),(1494,208914793455708),(1496,33249260510085932840009801),(1497,1342130966160039973),(1498,6247665526216056093914274134720536),(1499,1603343596931948585),(1500,210015244632123),(1502,89463204128341442194341913),(1503,1071984270166532259),(1506,1531274456545697812),(1509,202317723713616),(1510,572016529995374614),(1512,572007733902352406),(1513,3449189),(1516,15705358435),(1518,9445854494552153727129),(1519,102266795630643),(1520,3615976216347537907748),(1521,29622077164319030540410921),(1523,3800470677031586553897),(1524,128655343566909),(1526,96718751551104803404185641),(1527,38387564232380472663433271),(1529,1441184869865873447),(1531,11585127268431583174682),(1532,1040435979876753577),(1539,1720444883825385566),(1540,9445854480257496055977),(1541,1148547113099706558),(1543,572016532612694076),(1544,14130669882906021371977),(1545,855787295844130979),(1547,13208377722364716834889),(1549,911217564834510596294926811183),(1550,208913383727133),(1554,1071986469458534605),(1556,11363685296194319745077),(1557,8043735249083731468372),(1561,4685936917166395187255),(1565,9445818460807802511536),(1566,1030031402612367521627840618546),(1567,169328482099236),(1573,13355951675504417628234),(1574,139653681234029),(1575,210015244501051),(1576,115459278781731209726378008),(1577,23891640325),(1578,30830375736082308503060484),(1581,128655075156022),(1583,8560293671679284551816),(1584,11437553315291949621286),(1585,1144037465285902431),(1586,14647124667723489001476),(1587,126458199302230),(1588,1531274456545771597),(1589,1630365194897940554),(1593,228706942173243),(1594,1914088669464338473),(1599,21103076649220553042591711637287256068),(1601,11437553315291949621270),(1602,3137857),(1604,15121652085187000624538223610226065412),(1608,999917878961954969),(1609,569483248557709473859642834972),(1611,6198790602642570936341),(1613,1116993324109840424),(1615,1080990369439539311),(1616,14093884491596361588791),(1617,1085496718383702214),(1619,1603340845535633449),(1621,15532464787827211018276),(1622,15533275520425351880754),(1624,12544200348022356746265),(1625,1603340846676647972),(1627,1720444884026613839),(1628,16644915299),(1632,102266125508775),(1634,1085498367583903945),(1635,1477227411921223688),(1636,10330559518033947336712),(1637,9372026982009962094644),(1641,13355938164705535516714),(1643,3984938123267783712821),(1648,119988322814695694584037380),(1649,139654621216831),(1652,23958749244),(1655,230284051237417362433687814148),(1657,77379554481080115716653208),(1658,25501851693),(1659,8539877397150623004739092028112900),(1665,1121527164602867913),(1666,1540282755446382662),(1667,208914793062453),(1668,13624737989),(1669,943375599862390902384969048114),(1670,1085496718383702182),(1672,1612349146650714147),(1673,130304812941468),(1674,10920972421984172711944),(1676,208912914014237),(1678,1040455223880638665),(1680,1720444884228071486),(1681,188022327492615),(1682,1603343596932210761),(1687,1062978718233223331),(1688,117661368910023),(1690,11806425148020893351983),(1694,83418980863148113956872210),(1696,1720444883556851791),(1697,1008905283852820539),(1698,1042367577930015173592267931652),(1704,15532644931812305838116),(1707,572019282264227881),(1709,117658147291287),(1710,508960639465988146),(1711,1896069325300359218),(1713,209464213651524),(1715,574473699433001613256558190728),(1717,215427259018350419494434127897),(1718,2089303612203088261587729672962052),(1719,75264524574546076341141640),(1720,31133455808773400576704534),(1723,1724175665335251888982071854546948),(1725,4685914397519326462002),(1726,242662544862056434120058617881),(1727,1153061708111863998),(1729,1720444882751512631),(1731,23958749237),(1733,594280739987771709756495724636),(1736,26297272829386279717584921),(1738,3394471156330082484244),(1739,7248191529),(1740,1715905546915610656),(1741,108207716346633463396745384),(1742,1751954682080706564),(1743,1085496718316462281),(1745,25502253115),(1746,1657439573716639852),(1747,102770500975310554949681181),(1748,103366957998188231062380569),(1749,9445854480257496047785),(1751,7748194932568920649095976520384518),(1754,117572721930475793989894150),(1756,954863186761908281),(1757,21542830140),(1758,486422848643465264),(1759,1396163716932083743),(1762,1441185969377550384),(1763,4685882870122777395253),(1766,508967238280585257),(1767,1148548761762881719),(1771,11437553313642615029782),(1772,3800443657084633423922),(1774,208914457780309),(1775,62128984391748),(1776,1711429987989151829),(1778,23891632164),(1781,11806195463340117188633),(1782,1441211808303480877),(1785,32644613074284487991795737),(1788,1657386792527847503),(1789,196819494387719),(1790,8560262141533687939208),(1793,77380144848956864553386152),(1796,140204444491991),(1797,131953878474810),(1798,572017632996999260),(1799,999917878962151625),(1805,123159933780061),(1807,195720318345284),(1810,837768498012176421),(1811,486442642000461874),(1814,1720498215441129582),(1816,3984960641266256355401),(1817,68010268698602297355378841),(1818,4058770141606545367113),(1819,11879669928),(1823,16711942196),(1825,27985281083),(1826,69825297350715),(1827,69826236891195),(1828,130857454854367),(1829,1144046262183952436),(1832,1121520017173307590),(1833,1896066026765459524),(1834,1715922041402204228),(1835,69826371223611),(1837,119860459299015),(1839,106663500800151),(1841,210563859537958),(1842,1144051209583525947),(1850,1387141674135920659),(1856,60480320667690),(1860,1396148323769294886),(1861,1071985917487956135),(1862,59377587773466),(1866,8855274923878597517424),(1868,127008023044258),(1869,508967238280634409),(1870,1040435979809628329),(1872,1657386792662163504),(1873,9445818464106941382824),(1874,131407411994775),(1876,13208350698567593484326),(1879,1441185969377550368),(1883,14020642520683947442356),(1887,8781690619464139595927),(1891,119988322832710093093519364),(1893,16644472893),(1894,1144030867007455301),(1899,139654084739296),(1906,76774685652781702572638293),(1909,12483723325),(1911,963886880972759098),(1912,1080981572541087827),(1915,1414164371814653978),(1920,15705309293),(1924,139654621692134),(1926,208923317321788),(1929,999917878961954978),(1931,1414164371814653994),(1934,136351656124469),(1939,77380144857966262831382696),(1946,873798943896707223),(1959,195720250826793),(1962,195719647109197),(1963,14832672962),(1976,208914793455669),(1977,15385080012813586153514),(1979,1035927978377003071),(1982,1117021365884846148),(1986,63140905876276551261260658836693368836),(1992,6912581673),(1995,571695479645807662086129040510033537843204)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475943 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x862008c01101b9 0x254c0ba82ad03fa 0x2a9c1ca80c50022 0x25ec289896f0a8e) (w 0x25b42658e090bfe 0x216c46c889d02f2 0x37649e89710d6a 0x24940bcc6d51279)) (q (w 0x3742dd89770b86 0x1c6407640dd8d6a 0x31e06380a7092a 0x376390868501b9) (w 0x236444e8d4512d1 0x181a076c82710b6 0x24c775812303b2 0x3bbc58f87c30ed2))) (q (q (w 0x1a14265893d12da 0x1ad4485804712e2 0x24e341896b01ba 0x24e04984e112e1) (w 0x24e04984dd12e1 0x24f405780dd08f5 0x6ce341896b0d0a 0x38942ad80ed161d)) (q (w 0x254c2ae82cb12da 0x1b2449e869b0366 0x16ec06e89710d0a 0x1d0a049c0930d6a) (w 0x3b635a895303b6 0xf3c49283ab12e1 0x24c48580ed01ba 0x5d453c40938e56)))) (q (q (q (w 0x10844b88abb12f6 0x25ac35a84d30ab6 0x99414889770d06 0x1cca076c2ad0126) (w 0x1c9c60d8735037e 0x11bc4b889690db2 0x3b44b68eef1522 0x2f4c3b1876f14ca)) (q (w 0x249405486cd032a 0x2ea441388291512 0xab44f886d50626 0x236444e8e0b1dd6) (w 0x37435a85a310b6 0x24c4bb868312d6 0x84413282790522 0x3740d9890a81bb))) (q (q (w 0x2494342817881bb 0x24c4bb86b501be 0x8da049c0dd12a6 0x2bc35f40dd956a) (w 0x5e6299857a81db 0x27b20d9c3b50b9d 0x6fe55883b5087a 0x1b8a0ecc60d0de5)) (q (w 0x9f434f41fd862a 0x1f7c544878f153e 0x14f446b42378afe 0x34340c38cc084fb) (w 0x24c4bc42898c7a 0x2b3c31a80ea879f 0xfe40ce85a081d7 0xef425b44218dde))))) (q (q (q (q (w 0x37744d8443d8982 0x5c72f455d932e 0x17e448c4017802a 0x17fe108851e8b9f) (w 0x265a303c5f9130d 0x144c5f146b58bf2 0x1b3600f8489063a 0x21a38cc5f91349)) (q (w 0xef401d40878a82 0x9bc1c8403b8776 0x4d628981348723 0xf21ddc6c91e01) (w 0x190c27f866f0892 0x270a01ec5bb0d86 0x154c00d44498bf2 0x19be18a81a689ff))) (q (q (w 0x6a390c52f1175 0xf428f47278a9a 0x79201ec8bb0be2 0x1c842f88f010d92) (w 0x2ba20f2c8bb0b76 0x79400d47218a26 0x114c226850483cb 0x7960f2851e8e57)) (q (w 0x1b1c399c65d0d71 0x1d0634186b48e6b 0x1d0e1328a8d115d 0x3072224c1e50891) (w 0x2ec08047478a32 0x1e6e0cd88ee8f27 0x1a2c5ec86cd0d69 0x1b36252868303ca)))) (q (q (q (w 0x299c04983d31899 0xaec1cc86b515fe 0x173c02384890d06 0x2a0c30583ab01de) (w 0x172422483a1078e 0x183436682cb1176 0x3c042fc88f51172 0x178c31643998422)) (q (w 0x2ca43e383d38d0a 0x2f6445d83ab0b9e 0x316c22483a103ca 0x178e780847f0732) (w 0x1faa366c6850c59 0x178c345876b07a6 0xe840f28bd908fe 0xe661cc8c5b0892))) (q (q (w 0x7941e9c683003d 0xe661cc84890bc7 0x1ad405785130c09 0x178c24485cf0d06) (w 0x1792302c6850c5a 0x181464889d908a6 0x3c02302c3990e32 0xe661cc87190996)) (q (w 0x18c238842919e5 0xe661cc860480c7 0x66c34583ab1e01 0x316c5ec88bb03fe) (w 0x7fe18a81e50732 0x1b340ff83830e81 0x1b0c351800e83ff 0x10a66cc86a0801f)))))) (q (q (q (q (q (w 0x7945ec87430e81 0x316c31683150b9e 0x11c423c874088e3 0x12241cc81ff0d0a) (w 0xe6628f81ff8bc6 0x169a238c33b091d 0x402247c5ab0492 0xf9c1b680b91e6a)) (q (w 0x68c23984df1666 0x1adc2ff41a38086 0x122c00f84890a26 0x87a2f1c51f03ca) (w 0x137433c869b03c2 0x147a10fc5c708e6 0x178e2f186b50d06 0xb3418a856d18b5))) (q (q (w 0x1ad410884790d16 0x1a0c2448bdd0d36 0x171c5ec801d0d86 0x173c27181e51176) (w 0x147c1cc86070bc6 0xeee1dd869a8bff 0x22ec2e38c5b059a 0x173c1cc860709c6)) (q (w 0xeea302c51f0bc6 0x181438e862d05a6 0x1ad400f848908f2 0x22ec2e38bd91506) (w 0x22e41cc860709c6 0x178c2e785f911ea 0x17fc62681e50a3e 0x24fa0f2c51f0d06)))) (q (q (q (w 0x1b92169c9271b2e 0x170c55c4399972e 0x3bac2618bec8777 0x1aa4725892103b6) (w 0x20b437582dd129a 0x173c5b3893a8b9f 0x20b4375894d1242 0x25343008da3129e)) (q (w 0x178e62a84b08b9f 0x17fe362865d0e1d 0x38c20ffc1ff14d1 0x2642302c1e50a26) (w 0x1a92303c913015e 0x112622483831caa 0x261c48c8da912c1 0x269c55f89c48c5b))) (q (q (w 0x267c57089b08cf3 0x2b04345c38b0a26 0x269a33cc4af0cf2 0xf6c4cf89a51bc2) (w 0x1fac3f88a890eba 0x7fc4d146a3895e 0x19e6351867883ff 0x17d41ed85130109)) (q (w 0x261c4bf89891302 0x35da042c4af0cf2 0x1ef43758da716c6 0x209c416827104de) (w 0xad434e89df1c4e 0x25542fa85130b0e 0x22844c08985121a 0x744c3885f11ba))))) (q (q (q (q (w 0x1aa426b844709c2 0xe7420a83470652 0xf6e26e85ff0996 0x29943758da70825) (w 0x20b429c82b50f7a 0x245c4af88271052 0x305c5d688b5135e 0x19f43a644138bea)) (q (w 0x1f3c15a8adf0eea 0x270c48c862d12c2 0x10c41ed868b0826 0xca41a38619010a) (w 0x135c27086a9088e 0x1ae43238415003a 0xe7400d86c50cba 0xf6e26e85ff0996))) (q (q (w 0x7fa061c0c3132d 0x30c1ed897f0d16 0x1aa426b8447003a 0x1ae432384150c32) (w 0x132c00d86c50cba 0x26220ffc4dd0bfe 0x7fc4d389c5157e 0x18642ff84dd0996)) (q (w 0x1b1432e86b90c8e 0x12744d341ff8036 0x270c1c58bac87b7 0x11a42748bac8827) (w 0x11a61ed83a1095a 0x11a44be8de11301 0x1fdc31685f51896 0x104e54483db0826)))) (q (q (q (w 0x267c4c78de11349 0x2a243ae83db0826 0x2140ff87eb0fe2 0x111c26e84e1003a) (w 0x17fc35484cb09ae 0x191c30c8415068e 0x6c362865d0d72 0x18142a24085873a)) (q (w 0x2afc14c812b091e 0x2f641d084ad02be 0x3b1a0afc4471a46 0x389c37f83a303ee) (w 0x144c5c3861b1d02 0x26044c386270a72 0x262442f88dd12fa 0x111c00e8d2302be))) (q (q (w 0x57e1828bd90d52 0x26144ca838b0891 0x1f1c3f5830502be 0x57e45d801d0f3e) (w 0x7fe45d8e430125 0x261c289861b1609 0xe0c4508981130a 0x1ef454a812b0b32)) (q (w 0x368c413882117a6 0x2c544c440c38186 0x1fac0af80c3138a 0x22ec0ff879f0f8e) (w 0x111c00e8bd905c6 0x137421880930d52 0xd3c04284cb09ae 0x30e00d865d0d8a))))))) (q (q (q (q (q (q (w 0x13c40f981f70225 0xb94249849509d6 0x1de43c58a6d1dee 0xc04586875f0ece) (w 0x23944a18139015e 0x269434288a910ce 0x263c2708911069e 0x13744bf801d133e)) (q (w 0xca404280930186 0x135c3548447073a 0x2162ff86c50996 0x1af2061c6c50e65) (w 0x11cc0b641138d8a 0x143c2b989f108ce 0x3bac40688210d4a 0x2143628bd903ca))) (q (q (w 0x382434184470d0a 0x84404982670d52 0x193c00d412b882a 0x4ae061812b0273) (w 0xf120afcdcd1255 0xd244278891032a 0x84c41489311246 0x2f644f88dcd02e2)) (q (w 0x118c02b815f03ca 0x15cc0a3850f01ce 0x6c0f284670c8e 0x4ac2ff8415068e) (w 0x21436281130422 0xf1c70480c30c32 0x191c00d41138cba 0x257a0afc0c30257)))) (q (q (q (w 0x24c13d8347153e 0x1bac13382651d5e 0x209c4168e2717a6 0x143c6c5832913e2) (w 0x2f640f281650ae6 0x6c32682630896 0x21436286bd02be 0x111c10881130186)) (q (w 0x19743548e090d06 0x27ba042c0c30272 0x30e13283371a16 0x173a089c6d51271) (w 0x1804061415f8612 0x144c6ef416d855a 0x44e08989d282e3 0x7fe14986d51261))) (q (q (w 0x24a109c5131581 0x19ca13dc6fd001a 0x1a0c00642999c6e 0xc062e28ab885c7) (w 0xd2629a85390dfd 0xd3e05a80010f49 0xe2e5d68b9d170d 0x5221cec0851379)) (q (w 0x36d465b40c18182 0x2c021e2c27d0df6 0x18f42f443db8b8a 0x142a144c2890827) (w 0x13fc2838211020e 0x37c4ae833d137a 0x3404989c10106 0x3ea20ac50f1c36))))) (q (q (q (q (w 0x386c04184150b86 0x131470d868504f6 0xe0c45f427b8996 0x257c7bb830c882b) (w 0x112645a88f110e6 0x84205fc0bf0945 0x27242e1844b8226 0x22aa234c9d31166)) (q (w 0x12be4e4849d810a 0x13162e081cd0c36 0x734262849d139d 0xe744e944c58b82) (w 0x1704278c1cd073b 0x127445944c5898a 0x12740e684ae893b 0x1c5405b449d89e2))) (q (q (w 0x386c50a8dde816f 0x12be26285810d0e 0x24bc278c6d5128d 0x170c4de84af09ff) (w 0x842257c9bb093a 0x14d6499850b8daa 0x187422545459396 0x12bc04285c30a8a)) (q (w 0x2dc41a4573893a 0x1c2c4f083c502d2 0x145c36f86f10dde 0x1a740138ddd0a32) (w 0x124447c887b117a 0x1be205bc08513a6 0x14640b5810d0146 0x1bfc37786db0632)))) (q (q (q (w 0xf140c9819906f2 0x379445f8b3704fa 0x20844158bd314be 0x18cc31880b7104e) (w 0x274c15f80411b2e 0x12444c489351366 0x15cc45e887b11f2 0x170c2a285811176)) (q (w 0x12742578085098a 0x273c342815e8147 0x66425940b7803a 0x2fa472381450a82) (w 0x26940b9851b0a3a 0x341c18093016e 0x18ac31486830342 0x272c4c38933139e))) (q (q (w 0x7445d84c50b86 0x8e205bc49d0146 0x16459a869f19ea 0x9cc53687a31052) (w 0x22fc59e87e5143a 0x6847788383162e 0x187447c88bd0b02 0x10445d8683094a)) (q (w 0x262424e85c3126a 0x2dc30e8491098a 0x4341718976821b 0x43605b861d0146) (w 0x39440d08397198d 0x124402086830a8e 0x170c49a84c51312 0x187408689a7093a)))))) (q (q (q (q (q (w 0x1e8c4de80a3016e 0x43605b861d0fca 0x43445f83831495 0x22ec262861d1312) (w 0x28c00e8469016e 0x2de06581108147 0x32e4d9861d1361 0x43619d81691d5d)) (q (w 0x2d62088c0e91d5d 0x2c3c6ca88270cfe 0x57e05783150576 0x1a0c0d086a90bda) (w 0x24ca0b9c6a91996 0x22ec07789e5057a 0x144c4d8800d0126 0x17b466580af02e6))) (q (q (w 0x1a0c0d0861d0d52 0x293c5bf41738d0a 0x14dc17842398cee 0x3bc2ae80cb1042) (w 0x7344d280df1176 0x6a15ec48b0c3a 0x134c0d582f1877a 0x5cc0e680a3057a)) (q (w 0x682051c61d0a6a 0x1b8a051c0a30d06 0x32c23c85131622 0xd9c18a8977001a) (w 0x2bc47c887b117a 0x124435486851996 0x28e34181a10146 0x3dc44dd40cb873a)))) (q (q (q (w 0x232c70d8b0682e7 0xef416b41a19176 0x2140d041cd8b62 0x18646818683003a) (w 0xf8c10b41a1893a 0x8440d089cf131a 0x32c05186191a06 0x1ae20d0c49d0d06)) (q (w 0x2b044c742179c92 0x144468242bd92fe 0x32c34284f085af 0x16045be439d925e) (w 0x84406f817312ba 0x744d6847f1376 0xe7424e80cb027e 0x44a09fc1a11342))) (q (q (w 0x2144b3808501be 0x28a42898526873b 0x12741ce8210878b 0x1d621cec13f0146) (w 0x2314223899d1422 0x36fc4f086831106 0xab4413888f0ede 0x23147b8831504ca)) (q (w 0x2144d585f51202 0x188430f839d0422 0x21406581a1139e 0x2542065c0a3027e) (w 0xf1434e413f8d0a 0x273c4e985f50916 0x684341899c8343 0xe764ed89668343))))) (q (q (q (q (w 0x254400f875b0ca1 0xf8c4a843c58996 0x247c18a83a888d3 0x335c4b3449d92a2) (w 0x2edc49c823103ce 0x132c4e985f50b02 0x144c234898d093a 0x26741e289b7046a)) (q (w 0x25440d0882717a6 0x1a0c4e089cf0d0a 0x2e1c1cb8568878b 0x16041ce80df1392) (w 0x46402189b70a26 0x17d45ba80cb0b9a 0x111c4ce89cf13a6 0x247c4e084dd078a))) (q (q (w 0x1a144a883150752 0x44c34181a1104e 0xf8c4c6868512a2 0x25440d088270d06) (w 0x29d47b841a18d0a 0x1a0c1c9439d866e 0x3941f3836d00c6 0x1b242e384dd008a)) (q (w 0x114c00d406388e6 0x35bc07c88590af6 0x11cc26e869b00c6 0x3a8a1c9c5c70d92) (w 0x12ec2bd856104c6 0x7c07280f501f2 0x2147ab850306da 0x1a6c03182cd08e6)))) (q (q (q (w 0x1a0c26e85c70d92 0x237c07240f58726 0x1a6c07a86b301f2 0x18c26e85c70d92) (w 0x380a031c3930d06 0xe4c03180650856 0x18e2e386c908e6 0x69a032c3990cc1)) (q (w 0x44a072c5130a6e 0x112a07ac21100c6 0x1a1407040f98cb2 0x44e07a84e10996) (w 0x79a131ca1712cd 0x29643ee8263059a 0x3b34163819b0afe 0x272408980f51272))) (q (q (w 0x1a144a8801f046a 0x26742bf8a228727 0x26dc28986850726 0x267407a89c9003e) (w 0x329c09081d88727 0x161450e8a6d0db6 0x2dcc3b287670b06 0x259c1328315187e)) (q (w 0x29ac16680a90162 0x220c462844701c2 0x1a144ce898d1202 0x1a6c15580f51d9a) (w 0xe4c108819b0b76 0x3e44e986c90226 0x212425c40e19272 0x17dc33d82c70076)))))))) (q (q (q (q (q (q (q (w 0x15dc0ed842e83b3 0x76452187e70ed2 0x1a14108819b01c2 0x267408983930b76) (w 0x274c07a898d1272 0x3864e0868301f2 0x3d6049830b1b29 0x264a07cc2990bd1)) (q (w 0x30ac4c740d781ae 0x7661cd84508227 0xa6628985371c89 0x1b62163caf31bb9) (w 0xe4e6ef8497011a 0xe4c206837d07e5 0x18a40ac89e10f22 0x1ef435686b10496))) (q (q (w 0x1a744108a5f104e 0x12d21c9c4f70c02 0xc6421443998526 0x2c1c7aa439b82d6) (w 0xce43f643c58c16 0x1aba0dac1b50c6e 0x20320ecc6ad03b2 0x10362c283e384e6)) (q (w 0x7407080df003d 0x14844e0442b8d06 0x3d2225c01d085f 0x267448f80af0562) (w 0x744a8800d0d1a 0x3d427089c081eb 0x172422586850232 0x10ac4b380e10a1e)))) (q (q (q (w 0x132c77240f5803a 0x274c28789c109ba 0x170c08c899d01ea 0x10bc00e80e1003e) (w 0x89c46a40f5803a 0xa2c0cd88cd01be 0x7c03e830b04ce 0x2b7400442278916)) (q (w 0x20fc46640098756 0x23243b08a890012 0x23f400f8227015e 0x1d8428988ed11d2) (w 0x265448ba30916 0x23f2113c4ef0f1d 0x2600488e10d06 0x2404215c08511d9))) (q (q (w 0x26645868490885f 0x1d84185868313e2 0x12f2225ca8904ce 0xc2c14f89ad0756) (w 0x7a14fc7611512 0x2c34371829f0826 0x2a2418582670916 0x89c4c8429f8ec2)) (q (w 0x1a0c4ca801f0afe 0x112c0f2829f0826 0x17c478b8ef703e2 0x99c4f78331161e) (w 0x2e8a113c77b1512 0x325c595429f9c36 0xa1c52382791086 0x45a143c30b04ce))))) (q (q (q (q (w 0x341c4e9444b80de 0x328c395849888a7 0x38407785c301ea 0x741e98453003a) (w 0xa7a07ac2271512 0xa7e07a8a89010a 0x114e2e482310d35 0xa7c4db86e31339)) (q (w 0x3d41138a890616 0x26fc14fc68301eb 0x230443f89e288d3 0x1b1c31f87328933) (w 0x2d7c0f28469093b 0x18044e844699512 0x2a24234829f16be 0x12be5d98f1688d3))) (q (q (w 0x3c5c77b844b0309 0x2a43c7811702b2 0x2d7c3bd8267091a 0x2a24039830b0d42) (w 0x1d3c1a782eb0a26 0x1b7c37b871f0e16 0x1dec133838706be 0x2d7c20d80210012)) (q (w 0x2a2418586a1026e 0x175c3b0830b0516 0x99c5448b5f03ca 0x23046ce8a9880e7) (w 0x243c78073014a 0x2d7c20d8021053e 0xa2c54486a1026e 0x1ce3b082670616)))) (q (q (q (w 0x2438583870dbd 0xc2c3508b5f0836 0x12340488d3d1512 0x4dc010880900e6) (w 0xc2c1458a890d42 0x12ba039c76104ce 0x25c08b806f02b2 0x1dec1338b2f05d6)) (q (w 0x1bdc3a786df0e3e 0x1a8420d80090046 0x2a245af821d0616 0x164c3c784ef00e6) (w 0x3c5c77b817b025a 0x1cc3bd82670662 0x2a245af830b0d42 0x1be1ba84a28013))) (q (q (w 0x11a414f800913a9 0x1ce264875a8013 0x25e00f85c30231 0xb2c48f82d912cd) (w 0x38c208bc0e105aa 0x26dc4e985130c02 0x2634341899d003e 0xbb40f541199392)) (q (w 0x1b9c3dc818f148a 0x254428981171526 0x1724342891f008e 0x3841d081190756) (w 0x2634766899d1382 0x8d44db89c90afe 0x114a08bc683003e 0x4664e080e10d92)))))) (q (q (q (q (q (w 0x254448f86011be5 0x263407082d105aa 0x98a096c683133a 0x37cc3ee891f03ce) (w 0x4b410886011636 0x26ac265811913a6 0x7c2bf8235022e 0x26744c689c11392)) (q (w 0x1a0c38241178d06 0x26aa096c68512a2 0x259c13282b11b22 0x3c448f89510996) (w 0x274c1d586850232 0x3b344ce89c1025a 0x45e07081170d06 0x4642e680990341))) (q (q (w 0x45c26e868301c2 0x36940f7412d9382 0x2a7c1ba818f045a 0x180409689c91c3e) (w 0x2f4c4e985cd0462 0x247c021882914ca 0x26dc37188270752 0x137408c899d012e)) (q (w 0x1a0c4e0813f062a 0xe9a04bc11701c2 0x34440d88abd0882 0x16e475282a681c3) (w 0x4660d68d0c822f 0x23a2096cdbb0fc1 0x1cfc07b4137801a 0xae418a87e10f0e)))) (q (q (q (w 0x3de10881cf04f2 0x19209fc3150fc1 0x196311807f0102 0x383a03fc0f711f9) (w 0x1d403340818a9a 0x3de095873480eb 0x23f20acc643042d 0x32c41084185885e)) (q (w 0x2bc158840911fa 0x4b203dc07b00fa 0x23e43008315055a 0x23f403f88cd0756) (w 0x232403d88dc825b 0x37c46a812d0366 0x170c476868511a2 0x1ee47e807f119a))) (q (q (w 0x5d4096c2ad06ed 0x23a4553800d018a 0x1f4245807b0a26 0x235434288d10d52) (w 0x233447684cb01be 0x1ee0c288fd00fe 0x1ec0d0c68311c1 0x1a0c09b407b91fa)) (q (w 0x89c52f88d900ee 0xab475787850f06 0x239447e807d066e 0x235203dc18500f6) (w 0x233447e807b01be 0x1a14468407b80fe 0x23e203dc8fd00f6 0x1a6c2e4807d8526))))) (q (q (q (q (w 0x23b404284cb1202 0x1ec649807f119a 0x134036804b009e 0x4de47e806900d6) (w 0x214364807d1201 0x12c027807b1926 0x1a4035804d00da 0x4de476813711fa)) (q (w 0x1e1c3b18b0d0341 0x23241558315027e 0xb2c46a826505aa 0x23f409b82d111a2) (w 0x324a09bc07f119a 0x12c027807b00ca 0x1a4035804d00da 0x19647c813711ca))) (q (q (w 0x1f209fc42b11f9 0x4fc48088ed0756 0x23f403f88cd1192 0x12c027807b1926) (w 0x1a4035804d00da 0x33419b83c8827f 0x239447e80851202 0x1f209fc13f026e)) (q (w 0x2354165869b0d92 0x324c03f88cd027e 0x1b4025804f00f6 0x2404034806b009a) (w 0x19203ec8fd010a 0x23f403f88cd0b92 0x23f4042890100fa 0x237428986e880cb)))) (q (q (q (w 0x19426b84dd11c2 0x23f404289010a6e 0x1ec649813711ca 0x134036804b009e) (w 0x12e476806900d6 0x23a447e807b07a5 0x146c634404b8096 0x13e32481cc809b)) (q (w 0x842032c0851229 0x12b43e7877511f6 0x3342d88397035a 0x13c04289a100ca) (w 0x11fc2e186490b66 0x170c02782b51342 0xeec4ae8065010a 0x744d680850c92))) (q (q (w 0x1b0c10b4065810a 0x2a2418a8ba480d3 0xa72035c4a90f8e 0x27c06284ad16a6) (w 0x17bc17983130142 0xca400d805d064e 0x257460582650c02 0x16c41cb806b0a66)) (q (w 0x386c32485b3035a 0xaf43548447003a 0x1aa4223801d1c36 0x13c04282110132) (w 0x1a0c1dd85b30386 0x170c32480690922 0x2572027c06501ce 0x21414f876d1d12))))))) (q (q (q (q (q (q (w 0x2db42f440658126 0x19410840698312 0xeec2d981ad009e 0x262027c5c30c92) (w 0x3421340658b86 0x1b6422806b83b2 0x108203dc9f10421 0xe0c54886fb0a3a)) (q (w 0x255c4aa815d00b2 0x226442b8959032e 0x18ac3148b190096 0x1dbc3e48a5f00d6) (w 0x209c4108bd30f7a 0x25c23a8e9900f6 0xe5c34186850422 0x24c1718e1a80b3))) (q (q (w 0x844544829f161e 0x2c644ae407b8d06 0x25c108807b0eda 0x6b40e180590756) (w 0x170c03285af0b66 0x11d202cc0df009e 0x2be4484406580da 0xf2c630835910ae)) (q (w 0x2f7c025829f0eda 0x71a036c09302ea 0x209c3de876f1632 0x18642d981ad13e2) (w 0x19604b847500ca 0x256c05785370e41 0x1ee4ac890912ae 0x1d843c78c290d3d)))) (q (q (q (w 0xc5458c876d1512 0xc7403d826506a2 0x34340d6806d05c6 0x1641a882f100ca) (w 0x84404b85c3072e 0x13c34180df0d0a 0x1642d785b080b3 0x396c43640598b86)) (q (w 0x1b658983f280cb 0xd843c885f907e5 0x1f61378ce080f7 0xcc01b857f1ae1) (w 0x1fe456847f006a 0x14c204fc1d51121 0x1a0c4524137894a 0x23042d183d2827f))) (q (q (w 0x214458407f80fe 0x5d636488b082bb 0x23140ba82931179 0x22920aec8c102ba) (w 0x23020bac683198e 0xdc0ba41858422 0xd620bac8c10062 0x22820c4c2ab0596)) (q (w 0x22a40c48c0902ea 0x1e8c460815d00fe 0x37ec3f987750fe2 0x1d140c2809f030a) (w 0xd40188dfb0fe6 0x1a1444a407f8afe 0x2f3444a409f8daa 0xcc06f86851132))))) (q (q (q (q (w 0x22420aec07f116a 0x22f4300815d013e 0x22c404286c9118a 0x5762e1838e813f) (w 0x57444882af0f35 0x1a1444c889504ca 0xc401981db09a6 0x1fc45a809f006a)) (q (w 0x5760578868813f 0xd4445282650e21 0x37c44a86831132 0xd401880330d0a) (w 0x27c446807f116a 0x1f7c0ae813e82eb 0xc444a81d50e7a 0x22d42ad88a1006a))) (q (q (w 0x5d444882bf00fe 0x27e342809f111a 0xf343ce8ae7026d 0x229401880370706) (w 0xc6341809f1152 0x18c4f786011179 0x22c434280df112a 0x1fc45a80311142)) (q (w 0x14c467740319042 0x4cc6f6841b0eba 0xab409687730a6e 0x2c6420b8b0f13de) (w 0x208401a8033107a 0x12c19b88a90f06 0x27c04288c50422 0xc645880311132)))) (q (q (q (w 0xc457385311149 0x6aa018c683013e 0xce2e283b509a2 0x230201ac52f15ed) (w 0x2d541c940318062 0x1a744108a5f0f16 0x144c23c86010c4a 0x26201bc04b0062)) (q (w 0x30cc4b2407f8b8a 0x27e4ea8979138e 0x2592096c20512f1 0x271c4bc893717ce) (w 0x4de26f83e08267 0x4ce4e3857f0265 0x4fe4a484491261 0x217c493820912a9))) (q (q (w 0x5760258031127e 0x1bba0bac3ab00c5 0x12c37841858096 0x65e02586f28313) (w 0x1bda02ac04b00a9 0x12c36f41a18096 0xc402586f48357 0xc402586e08363)) (q (w 0x12c01886fa8367 0xc402586fe8387 0xc402589e0838f 0x75601886d2839b) (w 0x32220ecc0310db5 0x1b5a0edc0310096 0xc400342058062 0x82601886dc800f)))))) (q (q (q (q (q (w 0x85e025803118fd 0x35b2116c0310db1 0x12c6a242318096 0x12c16d42358062) (w 0x12c06a42638062 0xc463240d58062 0xc402584fa853b 0xc40258db4855f)) (q (w 0xad60188d9c8563 0x86602580310431 0x43e018804b021d 0xaf6018804b1f09) (w 0xb4602580310a85 0xb66018804b1f2d 0xb6e02580310ccd 0xd9a123c031048d))) (q (q (w 0x1e5a175c0310096 0x1692176c0310096 0x1c72178c0310096 0x33da179c04b0062) (w 0x12c24143138062 0x12c1ff43278062 0xa560258294869f 0x5421a8c04b07ad)) (q (w 0xa120a8c0310096 0xdc2142c04b0062 0x16221acc0310096 0x35da1afc0310096) (w 0x18ea1b0c0310096 0x40a1b3c04b0062 0xfe2081c04b0062 0x12c03843718096)))) (q (q (q (w 0xc41b740718062 0x12c0eb436f8096 0xc418641d78062 0x12c0d7430d8096) (w 0xc435541af8062 0xc41bd43778096 0xc41a0437b8096 0x12c6d743418096)) (q (w 0x12c09a43878062 0x12c1a441358062 0x12c24c43498062 0xc6018807c8097) (w 0x9dc29b83991365 0xe3e0e1818480fb 0x290c2cc821d06a1 0x15ac1e4421d8706))) (q (q (w 0xe5e0ea81848727 0xab410c876f05e1 0xe9e096880c8733 0x1a721d4c5ad1399) (w 0x32c1d443b583ca 0xeee30c85e90753 0x2ada0a8c15106a9 0xd2a1e5c34709fa)) (q (w 0x1cdc0de43cd8d32 0xf3435e41bd838e 0xf5e2f983cd8d72 0xd1c35d845714fd) (w 0xd7c341860687c3 0x398c35743f990d6 0x57e0af821087ff 0x16422880cb15e9))))) (q (q (q (q (w 0xa4c30089af01be 0xeac4d98085012e 0x57e4d6815f1226 0x2642204c0851359) (w 0x256a0afc15f0d06 0xaec16c441786be 0x2a4c1d2860d0f7a 0x146c4358383168a)) (q (w 0x1a144a280af0afe 0xa4c4d983ab1226 0x57c70d8085012e 0xb66341899108ee) (w 0x1a6c2f882cb0ca5 0xb644c084dd043e 0x25141d585a3094a 0x26cc36485c90d0a))) (q (q (w 0x386c04280970526 0x105a16cc68302be 0x267c13d869b0596 0x244c4a280af05b2) (w 0x172436483ab0d0a 0x264443582931366 0x57c70d8085012e 0xfe44ad427b8d06)) (q (w 0xeac042809701be 0x2514341815f1c36 0xb6613d89af0d0a 0x16422880cb0ca9) (w 0x25c4c8831501be 0x21416c827b135e 0x57e341815f1c36 0x57e0af86851289)))) (q (q (q (w 0x3d3a13dc6290399 0x26c40af892d1b0e 0x36f216cc2110912 0x26ca1fcc60104b2) (w 0x25140af892d0daa 0x18f433844178d0a 0xa8c793441b8b76 0x17c4320801b08d6)) (q (w 0x1a144a282d91b2e 0x105c364815f125a 0x18ac12842d9935a 0x99c15c836e84a3) (w 0x1a3c34289450336 0x25c0af892d10d6 0x2a3a0afc2d90126 0x10240af42d99caa))) (q (q (w 0x68e2e581a282bf 0xe361c6846507cd 0x7ae0f5822b03d9 0x7ac0e08f350f25) (w 0xe340338dfd0712 0xa9a0f6c0430592 0x1ba115c2c91e6a 0x186427942a78142)) (q (w 0x1ae470d80e303ca 0x26b429986830d0a 0x28521c4c9bb003a 0x171c4dd85510d06) (w 0xe361828533155e 0x24bc12c8b511729 0x14cc2dd85c3137a 0x5cc1eb846c8813))))))))) (q (q (q (q (q (q (q (q (w 0x13ac410877f05ce 0x26f43c4880d0d02 0x1a141c6894701c6 0x11fc20489b90e62) (w 0x2684299801d02be 0x3992071c093060a 0x38c631805b0b86 0x24ba02dc5330126)) (q (w 0x366a071c5c30a16 0xe364de892f0fd2 0xe8411484e90715 0x17d41c685cd1306) (w 0x186400d864d1376 0x740af86b90be6 0x26f407189b90a66 0x26f40718ed71342))) (q (q (w 0x8a61718c6281c7 0x8a4095c12b0d71 0x16e299805b01c6 0x38e71382651c7d) (w 0x11fc34185871c36 0x19344dd89a11372 0x1ae42f9895d0036 0x14cc631815f0e1e)) (q (w 0x842114c39f05c6 0x33041dd438b9dee 0xe2a1c6c42d0cca 0x1aa4631853315ca) (w 0x20843bc8331071a 0x16c2d986831b46 0x24c72b8619193e 0x25a1c5c229073e)))) (q (q (q (w 0x8a4299838b079a 0x824309438d9376 0xeee299870e873f 0xe221c5c38b012d) (w 0xe2c1dd89b90b0e 0x24c182838d0bae 0x4ac63142298452 0x3ba1c4c2290a66)) (q (w 0x365a1c4c3890bae 0x175c342894703ca 0x390a1c4c389125e 0x3184209876d0be2) (w 0x34340c381ad1982 0x251c15683d305ba 0x318c02d895d0d0a 0xe244dd8aaf012e))) (q (q (w 0xf4a02dc2290a66 0x318c34286fd0b22 0x20ca0c3c533155e 0x9b430c8e2d0936) (w 0xcc40c3895d00b6 0x2abc631809705ba 0xe244dd82290a66 0x16c171809280b7)) (q (w 0xe244dd8aaf18c6 0x3ba02dc5330452 0x1b3c34180830b22 0x350a041c01d00b6) (w 0x25c17180930d0a 0x20e0418187803a 0x2c640d68d0d01dd 0x1a144a3829f0eda))))) (q (q (q (q (w 0x25740c385c907a6 0x25c17180930106 0x20e02d801d0d9e 0x3be05480b1072d) (w 0x57c274858109e5 0x20c63186c30196 0x99463589bb00b6 0xc540b988290ff6)) (q (w 0x32c4de89470bea 0x257402789bb0d86 0x16c0418c6301be 0x8c42d541738d0a) (w 0xc9c3ac81bd04d6 0x26845ba847f0a72 0x2a7c5638df9032a 0x20a43138bd314ca))) (q (q (w 0x18044f88315104e 0x15fc34289bd128e 0x57c02d8c630d86 0x5cc4dc81cf0106) (w 0x61e0a0801682e7 0x2a243fb88870d39 0x17d45b08581100a 0x24bc0af80cb1376)) (q (w 0x318c36189bd02e6 0x251a114c05b0106 0x26f4136c6d50d0e 0x24bc02d8c630d86) (w 0x20c70d829f82e6 0xa7e041829e85c7 0x91418b81990441 0x1ec43d981c30312)))) (q (q (q (w 0xa7c4c98a9108c2 0x10dc5b08bd318a6 0x20a453286ed04b2 0x5cc49782e30d3a) (w 0x318c36189bd0c02 0x20c0af853900b6 0x26e403288da8443 0x117c20889831c3e)) (q (w 0x1bb41148bd30816 0x20a45328b610c32 0x26f430082e30d3a 0x16c0418c630d86) (w 0x732032c173125e 0x91416f829f8e92 0x373c04982e905ce 0xd5c159812712ba))) (q (q (w 0x88402883190262 0x1de42eb853900ca 0x10dc41686eb1042 0x1864360832904b2) (w 0x1a744148a6516c2 0x26f4300815f05c6 0x5cc497805b0d86 0x20c63182290a66)) (q (w 0x2b444de40659342 0x20c02d8c630d86 0x386a032c065104e 0x24bc4de806504da) (w 0x20c63186c302e6 0x186c5d5405b80b6 0x27344e889c70b0e 0x20e2dd815880cb)))))) (q (q (q (q (q (w 0x101a093c3e10255 0x16c41d983af0b1a 0x4ae00e86490b66 0x1ed2039c073003d) (w 0x16404d413180aa 0x5ce0e082028137 0x70613e824b0399 0xe5a04dc09b003d)) (q (w 0x7ce1f783eb03e6 0x84a101c693124d 0x13c4dc421388f2 0x232c36a8b1b125e) (w 0x88632c89830916 0x88446580591dad 0x27c4497882717a6 0x196424589470daa))) (q (q (w 0x268402d86e88443 0x2bec1a782248453 0xcec19b83390f8e 0x371c09a81a70152) (w 0x122c0af8e1b0d7e 0x31ca112c31510de 0x34049826d81ea 0x268402d85d3044a)) (q (w 0xb7e34289470916 0x2e7c1b785930185 0x21bc19b8265055a 0x2572061c685128e) (w 0xb7c26980c3042a 0x26e2061c0e7012e 0x1b0c4c182290106 0x30c007801d1c36)))) (q (q (q (w 0x122c3428221137a 0x74076815e801f 0x1afc0af40838916 0xbac04940c38916) (w 0x20c04b80c3001a 0x251c0078915144a 0x3e437848b0d0a 0x1a14049826d128d)) (q (w 0x16c00e800d012e 0x3b411240838916 0x16c4d08685128e 0x20c0af848b0ba6) (w 0x270436181588187 0x30e00785c70186 0xa9479a835d03b1 0xb3430a81c704d6))) (q (q (w 0x6a431a87950eb2 0xcec19c882712ba 0x19140d380930652 0x391418a8dc7161e) (w 0x57c2e9805b10de 0x2684245801f1c36 0x26e42bf82110d52 0x157c48a40ed8186)) (q (w 0x186433741599342 0x16c108815901da 0x30c245801f1c36 0x49c34b809281db) (w 0x35c58f895d14da 0x268424585d3122a 0x35e4dc857f0d86 0xb3418a856d12b9))))) (q (q (q (q (w 0x138c231869b125e 0x1a14108857f01ae 0x386c07689c10d86 0x174c061801f1372) (w 0x3c2e3848b00b6 0x24bc3618bdc8187 0x21bc179856d1382 0x1a6a06bc3150afe)) (q (w 0x257416682150d86 0x6fc4dc821101ae 0xe206bc5c7099e 0x66c131803983aa) (w 0x125c091831106fa 0x9ac3de87630dd6 0x3654413882d04d2 0x21bc18a82bb161e))) (q (q (w 0x245470d82110cb2 0x57c23c80d7144a 0x171c26781bf003e 0x1a1400780c30916) (w 0x35e0cd81228187 0x20e007855b0105 0x4aa076c55b001d 0x1604071404f809e)) (q (w 0x3c4ae804f1376 0x11e406189bd0c02 0x122c0418e1b02be 0x1a1417784fe809f) (w 0x30c4de800f009e 0x13c01b8096809f 0x26f443780ed00b6 0x13e041815f0186)))) (q (q (q (w 0x10d427b810b038d 0x2f4c3c581d905b6 0x9ac1be87eb100a 0x209c410862704d2) (w 0xc547138ddf046e 0x1804437805b13e2 0x11e406189bd0afe 0x16c1db8a2c80b7)) (q (w 0x16e061800f128e 0x57c2458e1b0d0a 0x13c00f89b91dae 0x3b5a027c0c30916) (w 0x26e470d80c300b6 0x13c2e0801f02be 0x3e342848b001e 0xed2027c313038d))) (q (q (w 0x45202dc0cb171a 0x2432041c08d0252 0x49a046c93f015e 0x2b0c0fe40c38d86) (w 0x3b61ec890481c7 0x6c1de8ebf097d 0x125a085c1390d82 0x24d2093c0250042)) (q (w 0x7fc02b891b01ae 0x392c58788270ec6 0x57c2898085012e 0x122c0078685001a) (w 0x35e00784dd0aaa 0x4a613283371879 0x20409482410839 0x156c7258b0f1512))))))) (q (q (q (q (q (q (w 0x1374042809701ae 0x1a14006815f0a26 0x18a06bc48b001e 0xe2095c6c91b56) (w 0x125c188826306fa 0x1e5405781231cea 0x1bac09481271212 0x20b454487bd0ec6)) (q (w 0x11e45878315104e 0x25c03181cf0a26 0xaac10881750cb2 0x4ac26e85c70d36) (w 0xe600786c9010a 0x122c006815f01ae 0x30ec0f08c5e81af 0x1582093c473028e))) (q (q (w 0x1a6c093800d010a 0x13740ba86c90b8e 0x5d423986c9028e 0x3b4248412789ba) (w 0x48c0cd892a81db 0x1ef43b180ed163e 0x3b65878315104e 0x16a01bc537006d)) (q (w 0x21404b85370132 0x49c006815f0a26 0x1704245800f01ae 0x4e636a892a8133) (w 0x49c02b80990422 0x266007848b01ae 0x344a09cc1391285 0x41c2f382f70c2e)))) (q (q (q (w 0x13dc194861907d2 0x1dc372805b09ea 0x297c3c581390a6e 0x144c23c8ad11042) (w 0x25c245800d02be 0x253209cc00f010a 0x4e4076c4c301da 0x340af85130132)) (q (w 0x122c06b81270d0a 0x15c0764099801e 0x144c04c8e4b03fe 0x49c342800d02be) (w 0x21404b848b01ae 0x157c48d4099801e 0x3b64d3894d00ae 0x2bb443b80df1211))) (q (q (w 0x21404b8537163e 0x25620a3c513001e 0x9dc48880df115e 0x3c0428315028e) (w 0x32c035414782be 0x32e04b80df00b2 0x1a42f3803f03dd 0x202c27a83e915a6)) (q (w 0x10c065807d00b6 0x1e2c108814705aa 0x20843de876314be 0x17340768ad1104e) (w 0x144c23c80970132 0x49c342800d02be 0x122c007808501ae 0x24c1848096807f))))) (q (q (q (q (w 0x946b5886680b7 0x1a613382eb0576 0x32c00f807d189d 0x24c07a805b1066) (w 0x3c042803f012e 0x314203ec2110916 0xcc06f8533161a 0x99c04280971a3a)) (q (w 0x79c20e40338126 0x2c3443b812905aa 0x209c3b18a890066 0x25c371882114be) (w 0x21426e86851dd6 0x122c03e807302be 0x24c1088267001e 0x25c1088309007e))) (q (q (w 0x3c042803f0126 0x1cc01c815e8067 0xe6245800f0066 0x57c6e380691221) (w 0x18c19880390136 0xcc0ba82110616 0x25c245803f0126 0x7f2019c00f010a)) (q (w 0x7f40af4039904e 0x1a60cd870c807f 0x66c03481231219 0x2f4c3de87630406) (w 0xa1a01fc03f104e 0x3404987630d4e 0xa22034c2110916 0x17c40f286c90b76)))) (q (q (q (w 0x25c6838b5f1d2a 0x7c108800f010a 0x1ce245800d0126 0x1a60398069104d) (w 0x1834305858501dd 0x329c521885d0516 0x2434482822f0336 0x2f4c3b180691096)) (q (w 0x99c1858073104e 0xcc245800d0126 0x144c01f40698422 0xcc034815f08f2) (w 0xa0401c403f8422 0x18343058185056a 0x26c0af851308f2 0x2c4010848b007e))) (q (q (w 0x2341c182110152 0x16448b40218066 0x11bc2c0857f1232 0xe0c0108ddd104e) (w 0x844019808d015e 0xfc04d815f08f2 0x38c24b40218916 0x11e41088033045e)) (q (w 0xfc04d815f0a26 0x84201cc0210916 0x122c04d815f03fa 0x125c2cb812280d3) (w 0x1a441387bd0ec6 0x57c28984790422 0xe4304848b0136 0xfc04d815f0042)))))) (q (q (q (q (q (w 0x4a40fa40218916 0x261c1ce89548073 0x37c05180cb0072 0x1384108803300b2) (w 0x297c4138bd31512 0x15c3008ddd1042 0x26c0af80210756 0x3c04280970916)) (q (w 0x79c094895e8073 0xe0c548828118ce 0x209c54480390c1e 0x144c14986011bba) (w 0xb540af805708f2 0x21404b809b0756 0x138410880330916 0x57a01cc00f0042))) (q (q (w 0x7c336860f0a96 0x122c0078085012e 0x15c01c82110066 0x4e402d403f8042) (w 0xe40078211010a 0xe5202bc02100ae 0xfc02b801b0a9a 0x16ec07d403f801e)) (q (w 0xdcc0ae4057807e 0x16e2898479027e 0x25c25c854d0bca 0xe42708211010a) (w 0x57c00780210066 0x1a62458057003e 0x57c03480db00b5 0x21404b8057003e)))) (q (q (q (w 0xe401082110916 0x209a02bc00f0066 0x7941da82d30e4a 0x17a471b867480d3) (w 0x4140a5857c80e7 0x11ac039884d02de 0xb34034801b0c82 0x7c0af851300b6)) (q (w 0x13841088085012e 0xe4024803f0d92 0x122c00780330042 0x72400c83be8093) (w 0x57a00cc5b30b62 0x3d46ee8093001a 0x1ac0f288331512 0x84404b86190c7a))) (q (q (w 0x16ec34d82cd0916 0xfc36484e10092 0x3c04280570042 0x16ec34d82cd0032) (w 0xfc36480570092 0x3c01084e10072 0x22c14b400f8066 0x15040cc838e8033)) (q (w 0xb1c03b4021828a 0x3e342800e8067 0x61201cc05d0235 0x6540ea87530052) (w 0x8d459b8379033a 0x15fc41686eb0b32 0x39d415d8bd31706 0xa618a88270ec6))))) (q (q (q (q (w 0x255c17881290639 0x25f426e869b0596 0xeac2e4890f0052 0x2e0c0e889290d92) (w 0x265400f88630526 0x2a240428097001e 0xa6413876f17a6 0xfe2658089131d)) (q (w 0x25a014c029161d 0x255a01fc085007e 0x5d410f812b0252 0x1b24042809709ba) (w 0xeac08886908093 0x2f4423d8337055a 0x218c4ab865f05e2 0x1bac413876f001e))) (q (q (w 0x21404b8b0f105a 0x2ea442e810280af 0x2c4948b2b0572 0x1244be803f00ae) (w 0xa42f881d10d92 0x2dd452f827d1a82 0x20845448bd30f92 0x218c13c8b0f104e)) (q (w 0x265400f8991062a 0xa60428097001e 0xfe13e8d410385 0x20d43b182351769) (w 0x6ac0c2870b007e 0xae40da8f9112fa 0x9e44948b2b00c6 0x25c4ca831510c6)))) (q (q (q (w 0x264401485170a32 0x3c04281d1003e 0x9240c081bc8093 0xe842c78bb10f8a) (w 0xc740898239074a 0x1374265897d131e 0x21404b82910016 0x243c0e786c90afe)) (q (w 0x139c51f400b8756 0x2c4ab82f3066e 0x15fc02483ab121e 0x264418a886303a2) (w 0x25c0078995003e 0x75a005c029010a 0xcec334401f866e 0x1d8c10c402982d2))) (q (q (w 0x15e341800a8093 0x3c02dc6831325 0xd4c0a9835a80bb 0x2a243c6856280d3) (w 0x1e2c0d7828c80d7 0x9a413587631956 0x1a0c007895680e7 0x2af424781bc80fb)) (q (w 0x2a241da40898afe 0x23631e86728117 0xdf42ca80311019 0x2663a9825a8063) (w 0x1b4204dc18705e9 0xcd40e640a38cba 0x2be39385b68153 0x2c62cd82830d3d)))))))) (q (q (q (q (q (q (w 0x35e5a68ebf0a01 0x1d2071c60b0311 0x80400d83fb0faa 0x3ae07582d080eb) (w 0x368a076c18705f9 0x57c4da40ef83ca 0x3ee0a0801481eb 0x762081c3bd0211)) (q (w 0x1564255410584d6 0x62084c01b01b6 0x182c0c24019811e 0xfbc1f583968223) (w 0x48e04b89d48237 0x1a144a080df00ad 0x4ae6a081c0824f 0x4e600781271325))) (q (q (w 0x264a09fcc2500cd 0x15c4c94141810a 0x1ce20a3c211001e 0x16ec166899309c2) (w 0x106a0a5c00f1332 0x17c40f283290446 0x25f411a85290432 0x218c4c986c900c6)) (q (w 0x1b544cc82b9062a 0x243c04b800f1252 0x1b544cc80c30296 0x3c59589290422) (w 0x18e0a386850272 0x30e0c580ed1825 0x17ba031c68300c5 0x2502076c58d1cb6)))) (q (q (q (w 0x168c005c00b0d0a 0x4e602e800f0d06 0x16a42d880ed0b65 0x3b631e86c90b76) (w 0x2654076850b1331 0x24a4031800d0272 0x3b602e800f0d06 0x4e62708393131d)) (q (w 0x1a0c005805901d9 0x4e2005c05d001e 0x25c19b800f0996 0xa140944059810a) (w 0x303a02ec06300fa 0x79418a805d0226 0x3d402c86851282 0x2c4cb8863001a))) (q (q (w 0x18c03e8097066e 0x1a0c00781411326 0x3614f81f88017 0x99c15c8b2b06dd) (w 0x218c49486851282 0x25c00786830662 0x1660058093010a 0x320c1af80e91645)) (q (w 0xeac03e8db9121e 0x3c3418863024e 0x89c3c2876d00b2 0x2c0498085012e) (w 0x320c074835e80bb 0x37c03e40638576 0xcc415d835500c6 0x89c3c2876d060a))))) (q (q (q (q (w 0x2c0498085012e 0x1f40b680ca80c7 0x18c48784e101be 0x89c419805d1332) (w 0x24c042809700ae 0x3c34188630016 0x3c02d821100b2 0x15fc58e8adc8017)) (q (w 0x15e00e80f4801f 0x42a02cc00918e5 0x2c4df405b876e 0x18e0d9880080bb) (w 0x2c6bf80a31815 0x1aec05186c080fb 0x1d42f340858016 0x3ec17e40758bd2))) (q (q (w 0x18400b409385ea 0xbe200bc1e3040e 0x3dc02e40618016 0x78c00b809a812f) (w 0x2c74089cc802f 0x28e0058f7c8137 0x32e0058b750641 0x32c4138ecb1e19)) (q (w 0x6b40e580970586 0x2c1a382a50552 0x32c0c580928197 0x32e1a382a9003a) (w 0x19741db865b0109 0x1b4206fc347012e 0x162c04540e98016 0x1845b08687100a)))) (q (q (q (w 0x274406f8dcf0c32 0x24dc28f801d012e 0xd1c15480cb038a 0x79456440618016) (w 0x162c04e8dde8117 0xc8c36884c913a2 0x6c5ec85f308aa 0x2141e5856f076e)) (q (w 0x25c34382c5051e 0x18400b80c31742 0x30e005801d068e 0x21476586191755) (w 0x273465c800b13a2 0x5c04981f1012e 0x30c00e834700c2 0x6344b240178016))) (q (q (w 0x2c4b2401d8016 0x10c26f8d6680c3 0x172c1c040938b96 0x32e2c1810e8187) (w 0x37e005849d137d 0x4ca01cc0390b61 0x56c2f040ed8016 0x174207dc4f509f2)) (q (w 0x2c2ea410b8016 0x49e00589c68227 0x266a094c00b1239 0x2c4d441338016) (w 0x506005898a8273 0x27420a3c00b0d11 0x2c4e6414b8016 0x566005887e82a7)))))) (q (q (q (w 0x1b2a0aec00b126d 0x2c64d415f8016 0x5be0058eb682db 0x3c720bac00b1e11) (w 0x2c76541818016 0x62e0058ce2830f 0x2ce20c6c00b1959 0x2c24f41a78016)) (q (w 0x276005809c8353 0x11120c1c00b0305 0x2c30141af8016 0x7060058cb8837f) (w 0x12a04fc00b013d 0x2c096404b8016 0x1960058064825b 0x12820e1c00b074d))) (w 0x2c52941cb8016 0xf6c0f582608017 0x1d1838a 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,7018530795329335148238718489501715),(3,1842008533760098308),(4,27984879669),(5,128658296529007),(6,23576193511987594215571486),(7,508963388245106738),(8,968387182602936471),(9,8892344063958369771673),(10,119857707450523),(11,140203437547703),(12,11437260579666835709971),(13,206),(14,12215058489),(15,571987392802897924),(16,1416244337875551627626746202322609863431258116),(19,3113005),(20,38387342839900000867311641),(21,1085498367583641769),(22,831994842449396930543895257113),(23,127558852665510),(24,1022658461473636684649176801284),(25,4685959433515600355390),(26,132506722296009),(27,4685981951513737207812),(28,8781695141207252492488),(29,1040449724778487959),(30,140203437908077),(31,14353287334229588009006),(34,11275534473),(35,13423018121),(36,11400659828793797943300),(37,2877989338365145890834),(38,186922681647181),(39,69952611182129015603058513928238907396),(42,1842014031989407748),(43,2089050),(44,69825297080373),(45,140203236450487),(46,224),(47,970644126849359521332597170201),(48,1490998),(49,201765618565150),(50,1080992568864899114),(51,13691617436),(52,1441184869865881631),(53,126039298403401772863021138),(54,114860128128852471673610306),(55,990910679572709445),(56,2576101250941131395784070798860322),(57,38460367064114337539039892151986990158688184270884),(58,8781713157802972954779),(59,1720444882751512638),(60,25502064669),(61,14499631777181145325637),(62,1148549862147285182),(63,129208120058025),(64,1013428677844263113),(65,1270046982769172501),(66,140203840618686),(67,14094852773211485650975),(68,886396200846194710691126198302),(69,208922914586804),(70,72846488553457669969150128),(73,4888630234908097343746165603377305),(75,2089201),(76,14315177831297999798312),(77,128650242916394),(78,14228717637),(79,9371981919625543401554),(81,128658296963140),(84,1765453939111026734),(87,123709488029849),(88,14021128836866808160309),(89,10182836931263069331474),(90,10182981046451145187346),(91,1072084487135599528868707557401),(92,873797844385079445),(93,959373384130699413),(94,8301940156211544694937),(95,8117540287062857719961),(96,855786745618432149),(97,4888630232188014249613249960288409),(99,215427259534895282353441234952),(101,245139633645072363017155600388),(105,8855509141298811044037),(106,2804202359321729925138),(107,589329282467926971640475738279),(108,4706051406344565178882789412642967),(110,9445881512852390150330),(111,17114734827),(112,886463599383047497444481114147),(113,1769974579893338116),(114,4685968440714855096380),(116,17248944352),(117,63477898215835743663499956665440387102),(118,1035930181091786834),(119,25503285307),(120,132506654793897),(121,1414162722144469018),(122,1785946),(123,17114734817),(124,72846562344939213769277608),(125,7018411948854286449054533475000348),(126,572019282264178729),(129,8892375605649576943782),(130,14647012061241271402500),(132,1148536115969843353),(133,131957033582760),(134,11806488195116671688729),(135,225328059175747842285173432324),(136,1747456581756485636),(137,131957033337000),(139,8671010155021412524198),(140,1085496718383702055),(141,264946674236677399775751061508),(143,986394983572717723),(144,1603468390025502793),(145,2080894),(147,1884262),(148,1245208),(149,14463967798671845343323),(150,12483739699),(152,1517754858818732036),(153,1736788),(154,1878051078097010692),(155,574472188312593557670917079208),(156,1753174),(157,130869614444426742494085140),(158,8486502191785355862216),(159,8781713157804315213980),(160,1638472),(162,59378191794212),(163,1736884),(164,855786745618448533),(165,1966192),(166,127558852632771),(167,1144027567533523127),(168,792305201483792373111385710616),(169,1917034),(170,10330604554030355259400),(172,5),(174,1376296),(175,17249059056),(177,12617982821817884336153),(179,1071984270165729319),(182,100616521957416),(183,1711499815501119668),(184,508960640070230084),(185,8670811988390464225443),(186,17047617766),(188,9445746394416664543327),(191,1342104577746755623),(192,12214280245),(193,837768493985628180),(194,1747438439814627332),(195,1474621),(196,1769956437951479812),(197,17047142463),(198,1896133097444515890),(200,93694038668630719277031449),(203,1783467236833591300),(207,10773132750418941878306),(208,1823999633479925764),(209,596755108429326495972593049753),(211,1396242340536344617),(212,13422469189),(213,1805985234970443780),(215,1143974784800620604),(216,220457316237342),(217,224855362748446),(218,69825900961833),(222,23576045938032805247467550),(223,139650459877468),(224,1917027),(225,1860088912900014162),(227,217708537167902),(228,100066833784994),(229,12215287865),(230,215509513912350),(232,594281345077821267189978964104),(233,208914390622285),(234,1751936541212688388),(236,1787965338231652356),(237,225330175238654026754770034692),(238,93696436884974090198638617),(239,1860040527677186101),(242,1917037),(243,8302007728898659770521),(246,4706053882527096574484179785580697),(249,2170443155347414701820859834843140),(258,1769950939722170372),(260,1823994135250616324),(262,1342104578082299938),(265,62128514572361),(267,314460346836157933512206548996),(268,15495837013157318402052),(269,1486240109874995269),(270,59152633699042693170467129635004186628),(277,7158160952250988773529),(278,216060678782980),(280,255041944849009797557095907332),(281,8191322751510791807128),(284,572004986935042073),(285,1914091971288031279),(286,792373507637275007030577659936),(291,1022656044101626310457158811652),(293,210015244501039),(294,38387453542908282603651134),(296,4685981960857706684457),(298,1441185969377484841),(301,11216124826914795126824),(303,572019282264277054),(317,14462819373070820950046),(319,486421199107579952),(322,1878059874123161604),(329,8523751527),(330,51509674140279809521464314950674956292),(332,572007186294284347),(334,1787979085415464964),(337,1085498367852109997),(339,990910679572062229),(343,57491017589530227767376192838092308498),(344,1751970081485447198),(346,213861655527428),(350,940872816387959588486860079108),(355,210563725221973),(360,3505286745255513014302),(363,3468402264857574424644),(364,414379000178704443),(368,115758816687716191296962619),(374,34155032438489284604035076),(375,9408884439712504668329),(377,4685914392569376579588),(384,1071983718397567145),(387,1715930288813129778),(390,4685752248139249950724),(393,1042465502581863159758189944836),(402,14228742341),(415,7932973754488771240105),(416,264946674236686412472698241028),(420,1783477685348655150),(423,23576045938027306682605586),(424,188182603630526434778720468996),(428,53170702047531346281834648604441255940),(431,571987392802750468),(432,25692219515670119061798916),(435,38085258972482823352860702),(437,128451984265228652957433923),(439,38385682421260335827943428),(440,1747458785141817348),(443,1751961284318208030),(445,973128469260990032959909281796),(447,11363464596172743024660),(451,115457101651563058035015710),(455,23576857594774246886965252),(456,1878059873988960291),(460,38387195171372918460817412),(461,414365254336880665),(463,252559716987521837669936152580),(466,572013783364026447),(468,131957099847791),(474,25503285340),(475,17114587351),(480,126457461932231),(481,20871741499),(482,53882244472909),(484,572007186294095894),(485,77076917053675704140742808),(487,1523770),(488,101561870416186148748034056),(490,1657386792662163497),(495,1711484419116466260),(497,1860040527677186083),(498,3984938123268387938354),(507,13758865588),(508,508940846780317737),(511,572017632728301606),(518,227054654545955),(522,1603340848153141321),(527,1144017671995965610),(529,1058472920455176358),(530,968378385771700377),(531,1720477324451766382),(532,414365254605537312),(538,13578415989046484197455),(542,8523409194030192042191),(543,228706942304318),(560,1513254010252525640),(568,14094753694017871347743),(583,1612345298024710191),(595,1148547113099509926),(611,999917329071923353),(660,486421748863377444),(661,123709890928812),(663,16175194343),(683,1657386792662163501),(696,27506198712051302064660488),(700,572017631923200022),(710,100067035119783),(712,1085496718316200105),(730,3615953696699328118806),(731,1013431976378949785),(748,486422848576331818),(749,1531274456948449348),(753,465523227511552004791115300514372415275012),(765,195720251088973),(766,10805797016),(779,16108069021),(786,3984920108869878431818),(787,62129319673903),(791,1612347497383387183),(800,16175194347),(811,1657439569421631529),(814,17114603743),(821,210015244656687),(827,210015244443679),(842,31133455840301347552960550),(844,17114718443),(874,7583735849),(881,208913316880444),(882,1720444884026613847),(884,3800452668132514504777),(885,3547457),(886,1657386792527724585),(896,119988027662287466500734994),(897,117570176023058208151322642),(900,3252501),(905,1607835650345312324),(907,3514649),(909,3186971),(913,13208440770560141221967),(915,15101321431),(916,1474612),(918,3219749),(919,3252517),(921,140754603065569),(930,3547433),(931,208913316618269),(932,3219755),(936,233103042428978),(940,231453774987314),(945,3449141),(951,3449143),(956,3383611),(957,3416379),(960,1720444884227907663),(965,3383643),(966,3416411),(968,3219787),(970,231452701007907),(972,3252551),(976,3481929),(977,3514697),(979,3187019),(990,3449173),(994,3615985224646304251954),(996,3449175),(1004,1720444884227645487),(1007,3416421),(1015,4685936919366223913033),(1019,3416427),(1021,3481963),(1023,1531274456545771587),(1030,227055728476210),(1036,195719982325801),(1038,1486237360290619461),(1039,130857655943341),(1041,12765570287955625025562),(1048,2213875031462952386601),(1062,132507057873052),(1072,1085498367852232860),(1074,1720444883825385534),(1078,1080994768224878794),(1082,8892402629444485013660),(1088,9445881507353757933721),(1095,3984766966688788135956),(1117,16108044397),(1123,1720477324451766366),(1127,572017632728244265),(1271,25502253109),(1272,25502294069),(1289,9408852905719825391799),(1294,3481957),(1296,3481959),(1304,60480320782389),(1307,1630365194897940522),(1308,1071985917487964323),(1310,121510263562434),(1312,195720318345252),(1313,1603335349118509092),(1320,108211478892380371997573199),(1322,1896063277382287382),(1327,3383679),(1328,38387010726462824154325017),(1329,3416405),(1330,3481969),(1332,3984960641266122113097),(1335,1040432131384615062),(1339,1148541614467752086),(1344,1071986469458370723),(1346,1040432681274646678),(1348,3416445),(1351,25502122043),(1352,508957341266911305),(1358,1860056470931521615),(1360,210015244378174),(1364,210015244394575),(1374,196819494158374),(1375,1612349146651091017),(1376,508957341132669001),(1390,25502294075),(1393,2941285),(1395,3383639),(1397,1558295504554115098),(1398,210015244501047),(1399,1724938037488025636),(1402,572017633064091710),(1413,572019282264440880),(1422,209463542431794),(1427,1396149973036736534),(1435,195719647043657),(1438,486442641329258546),(1442,3984938119419493163028),(1446,1071983718196240547),(1447,1531274456680013844),(1450,1720444884228071518),(1453,1531274456680013892),(1454,8892393620597372223599),(1459,1441214007125401641),(1461,11363464596172608708628),(1463,1612349146650828835),(1464,572016532612939831),(1466,3449191),(1468,14130485214428430385174),(1471,12618144951404268347417),(1472,572015983461122086),(1477,1878054926387961875),(1482,62129789435952),(1484,1724940787072729168),(1488,1148520721666203814),(1492,3394471156330082484260),(1496,33249260510085932840009801),(1500,210015244632123),(1502,89463204128341442194341913),(1503,1071984270166532259),(1506,1531274456545697812),(1509,202317723713616),(1513,3449189),(1516,15705358435),(1520,3615976216347537907748),(1527,38387564232380472663433271),(1529,1441184869865873447),(1531,11585127268431583174682),(1532,1040435979876753577),(1539,1720444883825385566),(1543,572016532612694076),(1544,14130669882906021371977),(1567,169328482099236),(1575,210015244501051),(1577,23891640325),(1583,8560293671679284551816),(1589,1630365194897940554),(1594,1914088669464338473),(1602,3137857),(1616,14093884491596361588791),(1625,1603340846676647972),(1632,102266125508775),(1634,1085498367583903945),(1636,10330559518033947336712),(1641,13355938164705535516714),(1652,23958749244),(1658,25501851693),(1666,1540282755446382662),(1668,13624737989),(1670,1085496718383702182),(1674,10920972421984172711944),(1676,208912914014237),(1678,1040455223880638665),(1680,1720444884228071486),(1682,1603343596932210761),(1687,1062978718233223331),(1688,117661368910023),(1690,11806425148020893351983),(1696,1720444883556851791),(1704,15532644931812305838116),(1707,572019282264227881),(1709,117658147291287),(1710,508960639465988146),(1711,1896069325300359218),(1713,209464213651524),(1725,4685914397519326462002),(1726,242662544862056434120058617881),(1729,1720444882751512631),(1739,7248191529),(1743,1085496718316462281),(1745,25502253115),(1747,102770500975310554949681181),(1762,1441185969377550384),(1771,11437553313642615029782),(1772,3800443657084633423922),(1774,208914457780309),(1775,62128984391748),(1778,23891632164),(1781,11806195463340117188633),(1788,1657386792527847503),(1798,572017632996999260),(1817,68010268698602297355378841),(1818,4058770141606545367113),(1826,69825297350715),(1827,69826236891195),(1833,1896066026765459524),(1835,69826371223611),(1850,1387141674135920659),(1861,1071985917487956135),(1862,59377587773466),(1868,127008023044258),(1869,508967238280634409),(1870,1040435979809628329),(1872,1657386792662163504),(1876,13208350698567593484326),(1879,1441185969377550368),(1926,208923317321788),(1929,999917878961954978),(1977,15385080012813586153514),(1992,6912581673)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2475943 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3d20ebc50d01e9 0x141407a41e18a12 0x10c2e281d083c7 0x36e06d8a8483a3) (w 0x36a040c4c90101 0x13340f340db8592 0x7ae2e282ee83cf 0xd82011c02306a1)) (q (w 0xb140d14025804a 0x4de09b83dc8347 0x31a03dc41900f5 0xaec08640c788fa) (w 0x2de29c80b6821b 0xa0f6c4db03d9 0x314c1bd40038a26 0x7d623c857083df))) (q (q (w 0xe62070c00501c1 0xff407a41fd866e 0x80e20280f483ff 0x3d2103c55301e9) (w 0x148407a42118806 0x87e29180f4842b 0x3d2110c52501e9 0x152407a42238a8e)) (q (w 0x47608e80f4844b 0x3d208fc11f01e9 0x139400a40f58a0e 0x89e2a6843c802b) (w 0x2da03aca8100e9 0x19fc07d40b782d2 0x8a610a81e281f7 0x123c0de8001069d)))) (q (q (q (w 0x20400d40018b56 0x16fc0e281028103 0x184159815c8207 0x11e458e86e2845f) (w 0x144c23c806a846b 0x161c5f98ea880d7 0x906113801a846f 0x92606f86010295)) (q (w 0xf206ec0e901b9 0xdf416b403d8492 0xac0ae40e98746 0xae39481810572) (w 0x1ca403081cb06fd 0x98615886ae8493 0x182131c3e903c5 0x9b613283cf002e))) (q (q (w 0x131a006c2430019 0x41c07a4243876e 0x87c110806684ef 0x8861f18246843f) (w 0x752123c11f01e9 0x7fc0f1427d8746 0x84411281e283ff 0x78a141c21f0503)) (q (w 0xa1e01c881f043e 0x19e033811d01e9 0x2c2144c2110bcd 0x1e02058c7df1512) (w 0xa3622e86291732 0x33e06880cf0095 0xa22068c27717ed 0x18ac13d42778c96))))) (q (q (q (q (w 0x18dc0dd83fe84f7 0x80c2f341bb8686 0xa2443a811e8513 0x144c1f2411f823a) (w 0x2743898414851f 0x7940a981410266 0x4cc5348140852f 0x17740f985de853f)) (q (w 0x7ce2eb81e502b2 0xbb2054c3330151 0x2afc09342a582d6 0x5a415242a98016) (w 0xb42152c35306aa 0x3451b42ad847e 0x74616481d08567 0x2e8208fc641023d))) (q (q (w 0xaac0e582b902da 0x2fcc1cf42cb8e52 0xb4e1968d34859b 0xaca082c2690209) (w 0x348430e8df902c2 0x2dfc09442b396aa 0x18e031863885ab 0xdc423082ed0cc5)) (q (w 0xef406b842285af 0xb5a06bc01b0c96 0x3443242d78f62 0xb6e3938d1c801b) (w 0x572134c2690379 0x60415c812903a2 0x11dc16a41818576 0x33a16ac1330272)))) (q (q (q (w 0x1d646eb85850b06 0xb7e3b7812d00c2 0x12da171c2230971 0x10ec27a42e78446) (w 0x2bc09442e98a76 0x88c2db42eb8576 0xbbe2fe80f485db 0x43c28a83491045)) (q (w 0x7661be802503b2 0x208a178c18b0d5d 0x298c3c684930106 0x1a416b408388f2) (w 0x940ea82570606 0x8b42cc406986fa 0x95e1118d1c845b 0x48c0ac818b0619))) (q (q (w 0xbbc2ba42d780c2 0xbbe11184c908e6 0x47608e884d023d 0x47e18d819d0a51) (w 0x4a217ac51b0789 0x99c13642f98576 0xbf6674859e84db 0x73413d8aa91795)) (q (w 0xc6c0ce8d5084f7 0x19ac238827a8607 0x704136880c8613 0x11cc2de80f88617) (w 0x2ec25140f98c7a 0x21c12580628177 0x11fc29b86e5153a 0x16e2043cae714be)))))) (q (q (q (q (q (w 0xb241e5424b9a62 0x78a186c1c51742 0x38a09ec223027a 0x5fc7b940e38c1a) (w 0x5fe6038b811066 0xde414e81050eb1 0x166c2cc8197032a 0x301a082cbd3166e)) (q (w 0x56c27a407180e2 0x66c0ce80988623 0xdbc2388377047e 0x20cc3588dc50d5e) (w 0x99c00483310f0a 0x8fe26082e28133 0x2a2434f87470221 0x1d5c12d8dc50f0a))) (q (q (w 0x8fc242829d03aa 0x1dbc0ce8b27018a 0x8641b781b90122 0x6ec00f835f03fa) (w 0x1840c582d704ca 0xf02048c12302b2 0xb9c2db81e305de 0x44626082150446)) (q (w 0x6c25b844d1471 0x130432087271e26 0x20cc1f6800c8373 0xa4518809b032a) (w 0x2c08f8529050a 0x4a40dc81e502a6 0x444093848b015e 0x56432c8099079e)))) (q (q (q (w 0x196402e81470122 0x49c3948123030e 0xa6140801a801b 0x1fac419823700e1) (w 0x28c404d81950f0a 0x28c08f8529050a 0x122c0f281530016 0x61c3948159028e)) (q (w 0x8540144071824e 0x28e31b82688123 0xe845d886950f8a 0xe9409481410472) (w 0x2082088c4d909aa 0x1a845d4882700e6 0x7b462f8e3280e7 0x11cc2e580430186))) (q (q (w 0x4fe151813e8187 0x179c09f8d09017d 0x2fe0a386410036 0x47c0928105104d) (w 0x2fc2f8884d13de 0x49c2bf80c30282 0x2641e780710122 0x56439481870cb2)) (q (w 0x8f2082c14700ba 0x1d540958165190a 0x49422780e30aea 0x190400d813f0bce) (w 0x17c430681cf0cb2 0x16620dcc09108e6 0xca45e980c100de 0x1be4f78c0f104e))))) (q (q (q (q (w 0x1f1434a82390145 0x5041d087ef1762 0x414094806f0372 0x14dc14881270afe) (w 0xf3c038809108fe 0x1ca40c386590132 0x4e40a3805d02b2 0xabc358406f839e)) (q (w 0x297c3c583e904d6 0x18d431b85eb0eb2 0x80441388210c32 0x14ac35081af0c22) (w 0x28e1e781230a1e 0x15fc0e7811100dd 0x11fc29b8291024e 0x196404c80710122))) (q (q (w 0x1740ac8729030e 0x732037c139028e 0x1c8c13580b5021a 0x2dd43ac86eb16d6) (w 0x1c2441a883b0ec6 0x146407181970256 0x6d47c8860b00e6 0x1bc0ae819b1b2e)) (q (w 0x24429b847f0146 0x15fc02e81470916 0x1c40068139024e 0x1ca40c386590132) (w 0xa52037c12302b2 0x12043b78b750e46 0x62c13281fd0432 0x3409c806f00c2)))) (q (q (q (w 0x1ca40ac81270afe 0x1be078800d8246 0x5245b583290091 0x1cec5de40498142) (w 0x128c26c80870252 0x5042dc81ad0092 0x3e46988d090a56 0x2442f382a300ea)) (q (w 0x17c40f285f90c7a 0x1bc0ae819b1b2e 0x1740a382410272 0x61c32c8099079e) (w 0x168c0ac87290246 0x46400f4049801a 0xd8c166406f82b2 0x166414282f30f0a))) (q (q (w 0x1bc0f281530382 0x1dbc2df81950032 0x8640ae836f17a6 0xb5c132801f06be) (w 0x168c02480610316 0x5640a3848b001a 0x360c381230e52 0xcc42ec8d2103f5)) (q (w 0xee408b401f8cd6 0x126164822b0036 0x8b41bc807f0281 0x1240948e75040a) (w 0x209c3b18bd302b2 0x5740b9829302da 0xacc0a9818f0daa 0x1d2400f83cf0ff6))))))) (q (q (q (q (q (q (w 0x1bac4148a650612 0x27c44108a5f105a 0x47c0c38529032a 0x7e394814b0c02) (w 0x64757812f03dd 0x7c030818b0492 0x299452f86eb0612 0x20b45e987630ede)) (q (w 0x47c41388291042 0x52c0ba860113e2 0x48c3948187001a 0x12fa00cc097001b) (w 0x78c1e082030022 0x24a00fc2230502 0x143c131404988e6 0x2a243fb869d0bba))) (q (q (w 0x1c616386ac80df 0x72c02e82eb0e51 0x14b406140738032 0x136402485cb03da) (w 0x80c0bb80ba8127 0x85411480891a12 0x1fac29985410a7e 0x99c00480591af6)) (q (w 0x2662bf84d90662 0xcec3ca81bd1579 0x303c41387eb0672 0x2fc2f889ef0162) (w 0x11fc29b80a30fde 0xa4404c83cf0122 0x15fc26c81870246 0x51c04981410742)))) (q (q (q (w 0x17439482b902ba 0x1cc09c80190396 0xa143f54091824e 0x50404881530552) (w 0x72c0a3848b0126 0x4e4091815900ba 0x6415c815d00e6 0x1ca400c82f90e52)) (q (w 0x90c6af813880e7 0x9b415d88270252 0x72c0a38bd90116 0x1ca406f80570032) (w 0x20844f7408b80e6 0x220409c847f03be 0xf3c15d85870252 0x1b1c093815303ca))) (q (q (w 0x37c39480170116 0x640e5807300ae 0x1cc297802a80e7 0x80410f40198032) (w 0xa2c15385a08057 0x1ce105819d0a56 0x88c10f81ff00cd 0x22e00c817480cf)) (q (w 0xca4152840b10d9 0x6c3608431089a 0x130425b80190d32 0x1fec0f940918a9e) (w 0x7dc41480a50156 0x5bc0c185870c36 0x24445d815300ca 0x131c00481290f0a))))) (q (q (q (q (w 0x174509854f079e 0x564045872900ae 0x49c00c814b030e 0xaec121812880cb) (w 0x51c045872900ca 0x1ca4133800e80cb 0x15c09c847f079e 0x52c09380650116)) (q (w 0xc1c0b740918032 0x640a9826d002e 0x4e423f81270e52 0x196045805700ca) (w 0x2161a386990109 0x22c03280910032 0x18bc5b781f880cb 0x24630d85f519a6))) (q (q (w 0x121421a82050151 0x29945938195090e 0x1dbc5ba8d510eb2 0x27c406288271052) (w 0x17453b857f0c02 0x61c0ac81cb00ae 0x99409380190296 0x22c394806500c2)) (q (w 0x11fc2bf8d5c8127 0x52c02b80930272 0x18413281270032 0x51c045872900ca) (w 0x36354800c80cb 0x34091805b00c9 0x3cc06587588117 0x7c418683cf04ce)))) (q (q (q (w 0x21b42f7840b07ee 0x129c1808d310606 0x11fc18587950c92 0x15c0ac808b0272) (w 0x574300800d0246 0x1942d186d502da 0x27c44108779104e 0x22e00c814b0e52)) (q (w 0x24e2b385650945 0x1740a3824100c9 0x10c412980ce8133 0xca400d8353164e) (w 0x160c39980930d82 0x1d64324807f01a6 0x26409c847f0616 0x1dbc3758c3f032a))) (q (q (w 0x208441680a10ec6 0x27c4447815d104e 0x51c02e86010daa 0x15c00c814b030e) (w 0x994032800d0246 0x36394808b00c2 0x17430c824b0451 0x2ee40a380770a66)) (q (w 0x604091833100b2 0x4e42d1816d0032 0x19415d812901b6 0x3415c815d0396) (w 0x2639480091066 0x102c0f8810f01e5 0x129c698886d0bde 0x1e5418585830c92)))))) (q (q (q (q (q (w 0x168c0b681590eb2 0x20843bc813908fe 0x2f4c0c384d900e6 0x99c4f888270ec6) (w 0x52c300805d028e 0x72c15d812901b6 0x2402b82b902ba 0x194394800d0302)) (q (w 0xea2004c3cf0032 0x297c10a86af0502 0x303c410805d0a6e 0x6c0a3860113e2) (w 0xb2c5fc81230652 0x4a406d81390012 0x72c15c82bb02ba 0x61c0a5800d0556))) (q (q (w 0x6403285a30e52 0x22006c2790013 0x110c15640198d0e 0x196108845880b3) (w 0xb8c1d883ad0021 0x37aa008c4c905ce 0x16f401a4073865e 0x17a46608d0c806b)) (q (w 0x22e046825d0c7a 0x3a62046c51307bd 0x16fc31e85b1177e 0x18f42df82868127) (w 0x2865448d188133 0x982046c08d0d39 0xe1a051c185042e 0x29602081551a2a)))) (q (q (q (w 0x75c0f1814310c1 0x2ae112801a8153 0x2a2000ca210001 0x207a058c2250422) (w 0x78a05ac64b0422 0xac17d40bb8446 0x17c407c81e48057 0x4740158028817f)) (q (w 0x30610f80288057 0x22061c2cf0011 0xb0c00440cb858a 0x36e0d2800881a7) (w 0x2ca06fc31f0011 0x3416040b3801a 0x3e6006819e81e7 0x1c02082c00d0e05))) (q (q (w 0x3a74004410d801a 0x4465378008821f 0x8a05ec0bd0011 0x3640044023801a) (w 0x45e212800881b3 0x2205cc0b90011 0x3410e40098346 0x46669780b8801b)) (q (w 0x1ac2042c085002d 0x91a08ec53d068a 0x2ec0a6852f177e 0x177208fc5bf0446) (w 0x37c015412f903a 0x2d400d402b8182 0x19dc158406780ce 0x37e30c81668183))))) (q (q (q (q (w 0x48c0a9800b1c19 0x4cc6ec81408287 0x7940058e56828f 0x28f40f141498246) (w 0x10c1f3836d064a 0x53623985cb0026 0x20cc287877b01a1 0xf3c18288c71c8a)) (q (w 0x133409e40d180c2 0x1de40ad8bf6827b 0x2a3c31a882105a2 0x34409e850f037e) (w 0x8d4111814d0376 0x2bc2668061025a 0x49c2bf8123094a 0x4cc02e83cf060a))) (q (q (w 0x3044627413d8032 0x34571808882ab 0x16d2006c1590afe 0x62bf87510002) (w 0x22400680a10fd5 0x5542a0800104e6 0x5041d082f5074a 0x73c2bf82910012)) (q (w 0x732000c47701ce 0xb9421380e3048a 0x1df441a8da300f2 0x63441085410a7e) (w 0x409681c3013e 0x15fc09e813908ee 0xf3c1988305024e 0x64099805d0246)))) (q (q (q (w 0x1ffc025400182b2 0x18d431b853d0f7a 0x9cc0df8e45104e 0x144c23c86e304ea) (w 0xf3c182857f046a 0x7a006c1330246 0xd2c19f40898022 0x6fc30886190512)) (q (w 0x524044850f043e 0x49c006805d079e 0x9f2044c0d30032 0x614682827504e6) (w 0x182c28e87c9031a 0x391c72288350c1a 0x49c2bf8123189e 0x2d7204fc1590272))) (q (q (w 0x87c0df861104ba 0x172c01480a18a1e 0x143c16c40d388e6 0x4e4069809d0052) (w 0x1741e781490112 0x49c00c800d0266 0xbbc2e580a08113 0xf0411940a188e6)) (q (w 0x2ee11180bb01ea 0x10a431a816905a1 0x2ec28781bf01a7 0x88c06880a10376) (w 0x48c1988305094a 0x64094800d00ba 0x1841e78149024e 0x360008089003a)))))))) (q (q (q (q (q (q (q (w 0x1840068a610271 0x4cc00081290112 0x49c2bf81230032 0x5445fb4001879e) (w 0x1dbc31a877b0f0e 0x8bc0d388cf0eda 0x6d4198830500c2 0x732006c12702ba)) (q (w 0x27c044c5410a7e 0x6d47c8851d0312 0x15fc09182f50272 0xdaa04fc159024e) (w 0x8c402583f506fa 0x63420687af04ea 0x209c41488210366 0x391454786350a82))) (q (q (w 0x5242eb809f037e 0x48c17a81b5079e 0x4e423b81270afe 0x4cc14c809f82b2) (w 0x3405781390032 0x1741e7812301ce 0x368a006c00102ba 0x34c72240a19ac6)) (q (w 0x4400f850f037e 0x48c0da8331060a 0x342528129057e 0x52402e800102ba) (w 0xd62008c127079e 0x20b431a853d0dd6 0x144c37181bf1c8a 0x6409982f50022)))) (q (q (q (w 0xf3c19883050afe 0x49c000815d1f22 0x56400681290246 0x1cc27783868023) (w 0x1e1c41a8a8f17ee 0x1db43b78a890ef6 0x4403081a701da 0xf3c1988305094a)) (q (w 0xafc0918127036a 0x40ae800d0252 0x27c00c81328023 0x7e008800102ba) (w 0x2dc0c487230399 0x20ec305851916ea 0x1dc7238e45106a 0x4409c801f0a6e))) (q (q (w 0x3e440da800d0252 0xf3c198800102ba 0x564093857f0246 0x219403788328003) (w 0x54c0f2800b001b 0x4609382230056 0x1e401180250b39 0x1d645448b8b04de)) (q (w 0x20cc306860b17a6 0x15fc5768b71106a 0x11e40578061039e 0x40200fc1330a26) (w 0xeb442683250232 0x10c05e83e701b2 0x133423985cb0026 0x290a009c0c30032))))) (q (q (q (q (w 0x8d45e9826f01f2 0x38c03c8319104e 0x3772021c1590c1a 0x73439780431ac6) (w 0x50404e81bb038e 0x2192021c1330afe 0x4c09a81531066 0x7c29e853b0086)) (q (w 0x4cc030818b0022 0x48c0e78019015e 0x39c00081270afe 0x42009c15900ba) (w 0x15fc09182ed0316 0x7e02e8001024e 0x10e576806b1065 0x62403c8313104d))) (q (q (w 0x10c29e81c7039a 0x144c23c857f05ea 0x1864005863502b2 0x7c0578061119e) (w 0x3e440da80190266 0x48c02e801302ba 0x3ac6034013824e 0xce403787eb1066)) (q (w 0x54c0f2800b0676 0x48c111802b0022 0x129400081270afe 0x1e4011401180ba) (w 0x182c3de817d104e 0x51c2ed8be10c1a 0x15fc0a0809d053e 0x204099851308f2)))) (q (q (q (w 0x9c08d401f839e 0x1d64544839104e2 0x20d4419851909da 0x49c00c801e8087) (w 0x13d200fc01100ba 0x1e2c056849700f6 0x209c41080e30f7a 0x144c23c82bd039a)) (q (w 0x169a035c1590676 0x20cc5ba878d05d2 0x1ee6a08635106a 0x2f1404a80e10219) (w 0xc640b580ad0276 0x1e643de8b750eb2 0x71c413882d0312 0x15fc19d82bd039a))) (q (q (w 0x1b204fc1591f22 0x3ec04a810d000a 0x1d64544878d1046 0xfc29e88351066) (w 0x65c0e6871b0f4e 0x27c1cd8189030a 0xbd415f81b51f22 0x15fc23c851300f6)) (q (w 0x3245bc406d82b2 0x6240c281cd007e 0x1b419b81b70736 0x11e428982f500f6) (w 0x6d415f80190266 0x4400f815d1f22 0x48c25280130252 0x416e81270afe)))))) (q (q (q (q (q (w 0xac02e401182b2 0x137c112814c8027 0x38d40a0805d0092 0x4e409981230016) (w 0x6400981e50022 0x3200fc1270002 0xbf2006c3390156 0x83c2ee8c070436)) (q (w 0x208404d87fb14be 0x15fc01383171052 0x62201fc1e502a6 0x1b60ac851b0a3a) (w 0x1ef43fd812f16b5 0x1b41da88271052 0x54c2bf8791007e 0x4cc23b83a503ca))) (q (q (w 0xfc00681cc807f 0x7c0948239074a 0x4e409984770afe 0x54c0f2800b00ba) (w 0x4400c80010026 0x5fa006c1270246 0x1b40d0874f0112 0x73200fc1590a3a)) (q (w 0x50c2a0853f007e 0x3e440da82f5003e 0x794005800d02ba 0x64099801302a6) (w 0xb74093857f0246 0x2e00881390002 0x12405e884d027d 0x5040a1805d0002)))) (q (q (q (w 0x6409985130dd2 0x48c0058537024e 0x1aa006c0110272 0xfcc03b86250c1a) (w 0x1ebc04182f51066 0x3a40d881b30e3e 0x18dc00681290472 0x49c2bf86190c6a)) (q (w 0x175c23f800105ba 0x6409985130286 0x4e4091800b0a6e 0x241a6400d8022) (w 0x25417b811505aa 0x1e3438f8823020e 0x182c0d587c9031a 0xc5c18c88351066))) (q (q (w 0x394372807105fe 0x416e857f001a 0x17409386e90282 0x2c29b81330a26) (w 0x6400881390246 0x14086400982b2 0x208c27a809507e6 0x209c410818d0f16)) (q (w 0x4ac0e382bd0f22 0x49c576867700ee 0x144c09c853708fe 0xe8c258400582b2) (w 0x7343d7815707e6 0x208c27a80e300aa 0x2a243c68ddd00f2 0x1441a88330f92))))) (q (q (q (q (w 0x3e440da82f500f6 0x50c2eb800902ba 0x14dc00c81330a26 0x4409c800b08fe) (w 0x49c2bf800105ba 0x604b81590246 0x484016400581e2 0x1f7c53187a10f62)) (q (w 0x35f43b68771056a 0xf3c096833d03ba 0x10406384770cb2 0x640998061056e) (w 0xec171400982b2 0x17400084cd05ce 0x3601a80008017 0xf3c0968b1d01dd))) (q (q (w 0x1b40e640118382 0x2a8433b82550c66 0x1f9c52f86eb05e2 0x62c09c81230fba) (w 0x48c06082f08027 0x4dc1d9801a803f 0x1504027403b86ea 0x2dc441386330c62)) (q (w 0x4cc23b83b515ea 0xfe0ac81c102a6 0x18f401580b1029d 0x12600080cb00ae) (w 0x20a438580270355 0x147450e808f0166 0x105459e82f5168a 0x54c0f281c1052e)))) (q (q (q (w 0x11dc073805d0092 0x4cc0068141013a 0x56400581390032 0x405580988093) (w 0x2e2c0598494809f 0x7c41a88330f7a 0x11dc0cb81850e12 0x1ae0ac80610266)) (q (w 0x9c400f87070165 0x1ef43ac8a5f092a 0x1ac01388271042 0x70401f851b0a3a) (w 0x11dc091815303ca 0x1ae0c580610266 0x1dec16f88331541 0x20c4172824f0efa))) (q (q (w 0xf3c182812d00c2 0x14fc122806280e3 0x3a347238e5702b6 0x1c40f885e90be2) (w 0x13c1e7815d045e 0x1ac2eb863d0056 0x27402480610316 0x2c09c8477001a)) (q (w 0x42d1865901ce 0x15c09180190266 0x84400d400b80ba 0x126000863d0152) (w 0x18e00081030035 0x332401680270261 0x287438b87a31052 0x10420a82f50fca))))))) (q (q (q (q (q (q (w 0x704031815d057e 0x1964024815303ca 0x88c00581290266 0x412b809d0282) (w 0xb60ac801900ba 0x162031c0930001 0x9fc7238e5702b6 0x16602b81231d1a)) (q (w 0x297c1c381ad0321 0x208431981e90ede 0x2bd406d825d104e 0x47c287821f076a) (w 0x54c0f28059079e 0x4a409185bf00c6 0x412b8047094a 0x15c0c5806100ba))) (q (q (w 0x11e005802d003a 0x2bb2024c2230091 0x1c5c3a282f1014a 0x1f743f287e714be) (w 0x1240a981e5082a 0x62c00e804702ba 0x95c0a0802d00c2 0x15c0918133094a)) (q (w 0x4005812900ba 0x9dc00d402d8032 0x48406a40478002 0x209c2c18bd30f7a) (w 0x368c0508145024a 0x31c02385f1109a 0x50404e83050082 0x4cc0158035079e)))) (q (q (q (w 0xafc09c80190002 0x174016800502ba 0x28a01ac00b0252 0x297c3758da7009a) (w 0x20b431887bd18ea 0x395c41388291042 0x4cc23b80ef0662 0x11e0ac81e502a6)) (q (w 0x74c15e84310035 0x4cc01a8153004e 0x56400c80570246 0x7340cc806c8093) (w 0x1ef454e859f16b6 0x124413882117a6 0x4e423b82390672 0x15c09180190266))) (q (q (w 0xb4002815d0252 0xd40e081e50016 0x23c0c981048093 0x1ef43ac859f092a) (w 0xac4357883517a6 0x74c0c240598266 0x18e0ac802700f2 0x369c02682550309)) (q (w 0x209c41687bd0dd6 0xa44024805900c6 0x11c0e081e502a6 0x140ae82bf006a) (w 0x4a409984770472 0x48c005802d0272 0xec0ac801900ae 0x17400284730b7a))))) (q (q (q (q (w 0x1b43d9403b8002 0x1e8c41483d1004e 0x105428d87e5143a 0x50404e82970082) (w 0xd40a981e50076 0x4cc32c800502ba 0x4e400c800b0252 0xac0454005805a)) (q (w 0x16f42f881e5017e 0xd602e84730002 0x7a01dc3c303b9 0x18c011802515de) (w 0xbc2011c133004e 0x297c14d84ad01be 0x209c410876f0f92 0x960c580610246))) (q (q (w 0x20d4126836514a9 0x18c00f82b103aa 0x35f4138826f004a 0xf3c01581530382) (w 0x1742de80350076 0x409984770472 0x15c0c581230032 0x1403080cd003a)) (q (w 0xb409c800b0252 0x240ae401f82b2 0x15c091802b009e 0x8a004c1410272) (w 0x40e785bf004a 0x8e00c813308ee 0x8c0ae80130829 0x146c28e827104de)))) (q (q (q (w 0x7940e0803f1afa 0x50404e800902a6 0x62c00e80cd003e 0x4e423b800500c2) (w 0x1740058129005a 0x6409980570246 0x2d6c04387b8800b 0x2742ed40098272)) (q (w 0x4e06b81168017 0x1efc07187a100bd 0xafc02085db03ea 0x1428986590252) (w 0x56400c860b0266 0x740098008803b 0x57405f8141013a 0xf42c8805d0246))) (q (q (w 0x168c32c81e50bf2 0x4cc00285130002 0x394c41340098032 0x27409985130d3a) (w 0x640028009001a 0x1d41a682f68013 0x2a3c35083cf05fe 0x2742ed87bd104e)) (q (w 0x17c40f2863d1b3e 0x6409980050a26 0x2a006c0010012 0x209c30c8cc50f7a) (w 0x4006869d15ea 0x6409980050a26 0x6004818b0246 0xf2441980cd0269)))))) (q (q (q (q (q (w 0x62c00081391b06 0x1400c81330246 0x3dc0ac800900c2 0x160a5800180ba) (w 0x1ddc02880f300d1 0x884375843103b2 0x9d41398a650f16 0x6c313837d070a)) (q (w 0x3c4148821105a 0x23409983050142 0x39c0428019079e 0x49c2bf86010522) (w 0x4e423f81cf078e 0x5d402b805d0102 0x26000800502b2 0x29440be80a70095))) (q (q (w 0x8ec5208b4f02c6 0x2f4c3de87c916ea 0x377c413882906fa 0x4cc289828f0d3a) (w 0x11fc00481290032 0x180402e80810272 0x5d402b81270afe 0xf9a004c001000a)) (q (w 0x20a41ba8a650cae 0x4cc289869d1bbe 0x42426480450032 0x15c093857f0c02) (w 0x57402e810b02ea 0x2e00080050012 0x104400c81d90265 0x29943c588190dda)))) (q (q (q (w 0x189c13a827317a6 0x3c41388291042 0xf3c56e83050142 0x49c2bf8601010a) (w 0x4e423f800902ba 0x5640ba80570016 0x5c2004c001000a 0x2e0028133013a)) (q (w 0x15c004800d8032 0x4093857f02ea 0xb940bd81da8013 0x29943bc8a41086a) (w 0x20843138bd316ea 0x3a3400788271052 0x4b456e83050656 0x240308127079e))) (q (q (w 0x5640ba80570c02 0x2baa007c001000a 0x4e28984790622 0xfcc30d85570121) (w 0x1ebc21a804b0026 0x1fec11d878b0e9e 0x8240038b7514ca 0xe1441388291042)) (q (w 0x1a74138826f06fa 0x4cc289828f1bbe 0x15c00782dd0032 0x49c0ba86010afe) (w 0x564002800900c2 0x262d180078002 0x1a007c6010009 0x2d4141401d80fe))))) (q (q (q (q (w 0x7e02e801b000e 0x4e2011cac10281 0xca409984230066 0x43c0e280190036) (w 0x4e2012c007001e 0x1846c1805d05b6 0x37744108a5f004a 0x7c00780190266)) (q (w 0xa013c0070246 0x1e4411680f900a6 0x9ec24b85850e5a 0x50404e8cb30016) (w 0x1e2c3ec811d004e 0x2f4c3de8a6514be 0x377441388291042 0x6409984790a26))) (q (q (w 0x175c00f802500c2 0x564091800f039e 0x740114003800a 0x6409984790a26) (w 0xe002800300ae 0x17472384df02f1 0xd5c094845b02ca 0x299437582bf0dda)) (q (w 0x964414882d07f2 0x57c1988add060a 0x48c300800302ba 0x2e0008005079e) (w 0x4a200ec0370271 0xaac11782bf03ce 0x574198830507f2 0x1402e8003079e)))) (q (q (q (w 0xc140108e46803f 0xa34128851b0a3a 0x57400f81391522 0x2741e781230c02) (w 0x4cc00581410006 0x2e00281590032 0xecc325846700c9 0x174003801b0156)) (q (w 0x7c00e8122803f 0x140ac80190266 0x76003805d05b6 0x4cc548850f0051) (w 0x17403381390032 0x1400e81410016 0x84c099400b800e 0x2c00e81410032))) (q (q (w 0x374003400b800a 0x3fa00ec00b0002 0x2d340b282a10172 0x11642008357094e) (w 0x197400d83290766 0x96426f80cb00fa 0x1c324800302ba 0xd9a00fc0050002)) (q (w 0x4a415f807305a6 0x116c21c8061003e 0x299437586ed16ce 0xc1474d8829105a) (w 0x5742eb801d15ba 0x2c35486010006 0x760028009079e 0x18402d80391d15))))))))) (q (q (q (q (q (w 0x2b7441686eb16ce 0xf3c00e81130b66 0x2c324800302ba 0x760008005000e) (w 0x4003807d0015 0xbec30b8014803f 0x15c2c681c90bd2 0x8bc1fc82ff0c92)) (q (w 0x7c194801d068e 0x4005800302ba 0x44a00ac005000e 0x54253802f0766) (w 0x4001800b0036 0x2e0a98003800e 0x355c0d4825700b9 0x1c002800b0246))) (q (q (w 0x81c037843e802b 0x574087801b0652 0x70409183a9002a 0x1c00580190266) (w 0x560008003001e 0x356c69281d10281 0x20d41f481e117a6 0x2bd4690825f0a1e)) (q (w 0x43c00d8329044a 0x6402e81330222 0x1c00a81230752 0x3c002800b0002) (w 0x14fc1c7401d8006 0xce40b083170632 0x3f417a8b951616 0x4e400e815d04b2)))) (q (q (q (w 0xea400c8133002a 0x140ac81c10246 0x5600180010016 0x1c00d822700b9) (w 0x1fdc1a08c6a8037 0xce419d83170632 0xf5407e8b95100a 0x48c1d4815d04b2)) (q (w 0x40ac800b000a 0x15e409c401d8006 0x31409183a90036 0x1c00a801d0222) (w 0x17200dc0010006 0x2f4c69281410102 0xcc4138139003f 0xca400d81331bba))) (q (q (w 0x48c00a801d021e 0x3c00380050016 0xfc42198bee802b 0x33d418780550f5e) (w 0x2a241b4840f1e1a 0x20cc1708af504be 0x48c1d48ca1067a 0x40e0801500c2)) (q (w 0x56400780050016 0x7c420f401b8006 0x1fdc7868a3705fe 0xf3c17888331512) (w 0x5409183a90036 0xc000800b000a 0x2bd4021825e8037 0xea40e0818b05e2))))) (q (q (q (q (w 0x6c00a80610246 0x3c00281590016 0x15c000c0010006 0xed400f8826802b) (w 0x1400c81330a26 0x6e00a800b0006 0x7ac0ec819902b9 0x5f41e7812d04ea)) (q (w 0x40038159002a 0xd242f18012803b 0xc413880cf038e 0x4e400e801700c2) (w 0x187c147817d0036 0x1e2c3e484790c42 0x17ec69281411042 0xed44138bd31bca))) (q (q (w 0x7042898ddf06fa 0x56400480190266 0x3c0018001002a 0x42004c00b000a) (w 0xf3c74d815d03d6 0x6c09c847f0012 0x1400080070006 0x1d2a003c015001e)) (q (w 0x5c10680610062 0x28dc0bd800705ba 0x29943fd8de51d42 0x209c414882117a6) (w 0x4cc28983b51bbe 0x11fc00481c10032 0x40ac801b0272 0x5400580050006)))) (w 0x40e0800c8003 0x150006 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2475943 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3825,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1039,Z1890,(R u62 (R u50 Z2764 50) 62)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3934 u60 60),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1277,(R u57 Z2078 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z577,Z4013,Z577,Z577⟩,(R u32 Z1482 32),Z2311,Z3386⟩,⟨⟨(R u1 Z806 1),Z4104,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u50 Z1705 50),(R u57 (R u50 Z2493 50) 57),Z3613⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3873,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1079,(R u70 Z1940 70),Z2810⟩,⟨⟨Z421,Z3955,Z421,Z421⟩,Z1365,(R u122 Z2163 122),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R (R Z627 u69 69) u79 79),Z4032,(R (R Z627 u69 69) u79 79),(R (R Z627 u69 69) u79 79)⟩,Z1513,Z2356,Z3456⟩,⟨⟨Z872,(R Z4124 u48 48),Z872,Z872⟩,Z1754,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3656⟩⟩,⟨⟨⟨Z161,Z3897,Z161,Z161⟩,(R u7 Z1122 7),(R u7 Z1977 7),Z2835⟩,⟨⟨Z468,(R Z3973 u60 60),Z468,Z468⟩,(R Z1399 u60 60),Z2250,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u70 Z667 70),Z4052,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1550,Z2401,Z3512⟩,⟨⟨Z926,(R Z4146 u48 48),Z926,Z926⟩,Z1795,Z2681,Z3713⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3916,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1213 u87 87) u96 96),(R Z2033 u48 48),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z522 u79 79),Z3993,(R Z522 u79 79),(R Z522 u79 79)⟩,Z1433,Z2268,Z3328⟩,⟨⟨(R u7 Z706 7),Z4072,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u1 Z1647 1),(R Z2434 u79 79),Z3564⟩,⟨Z994,Z1848,(R Z2725 u61 61),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1056 u69 69) u87 87),(R Z1901 u69 69),(R u62 Z2768 62)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3941,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1293 u58 58),Z2086,(R (R u122 (R Z2998 u114 114) 122) u126 126)⟩,⟨⟨Z583,Z4017,Z583,Z583⟩,Z1487,(R Z2326 u125 125),Z3415⟩,⟨⟨(R u65 Z824 65),Z4109,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1721,(R u57 Z2502 57),Z3619⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3877,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1093 70),(R u70 Z1949 70),Z2814⟩,⟨⟨Z431,Z3959,Z431,Z431⟩,(R (R Z1374 u89 89) u123 123),(R (R Z2191 u44 44) u59 59),Z3211⟩,⟨⟨(R u6 Z638 6),Z4037,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1534,Z2362,Z3472⟩,⟨⟨(R Z896 u114 114),(R Z4129 u60 60),(R Z896 u114 114),(R Z896 u114 114)⟩,Z1769,(R (R Z2616 u52 52) u59 59),Z3663⟩⟩,⟨⟨⟨Z190,Z3902,Z190,Z190⟩,(R u7 Z1129 7),(R u71 Z1993 71),Z2843⟩,⟨⟨Z480,Z3979,Z480,Z480⟩,Z1409,Z2254,Z3307⟩,⟨⟨(R u70 Z676 70),Z4057,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R (R Z1581 u79 79) u87 87) u96 96),Z2410,Z3519⟩,⟨⟨(R Z945 u87 87),Z4157,(R Z945 u87 87),(R Z945 u87 87)⟩,Z1800,Z2691,Z3719⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3920,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u57 Z1225 57),Z2043,Z2897⟩,⟨⟨Z528,Z3997,Z528,Z528⟩,(R Z1452 u61 61),Z2278,Z3337⟩,⟨⟨(R u32 Z745 32),Z4078,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u1 Z1658 1),Z2473,Z3570⟩,⟨Z1000,Z1852,(R (R Z2748 u113 113) u125 125),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3837,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1065 6),(R u6 Z1918 6),Z2783⟩,⟨⟨(R u1 Z377 1),Z3945,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1322,(R (R Z2138 u44 44) u58 58),(R u122 Z3092 122)⟩,⟨⟨Z596,Z4022,Z596,Z596⟩,(R u32 Z1492 32),Z2334,Z3432⟩,⟨⟨Z847,Z4114,Z847,Z847⟩,(R Z1743 u114 114),(R u50 Z2547 50),Z3625⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3881,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1100 70),Z1958,Z2820⟩,⟨⟨Z440,(R Z3963 u48 48),Z440,Z440⟩,Z1378,(R Z2196 u59 59),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z647 6),Z4042,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1538 32),(R Z2381 u126 126),Z3495⟩,⟨⟨Z902,Z4135,Z902,Z902⟩,Z1777,(R (R Z2641 u113 113) u123 123),Z3689⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3906,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1170,(R u71 Z2000 71),(R Z2854 u87 87)⟩,⟨⟨Z493,Z3983,Z493,Z493⟩,Z1416,Z2258,(R (R Z3316 u96 96) u126 126)⟩,⟨⟨(R u7 Z688 7),Z4062,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1595 32),Z2416,Z3531⟩,⟨⟨Z952,(R Z4162 u60 60),Z952,Z952⟩,(R (R Z1825 u44 44) u52 52),(R Z2695 u114 114),Z3733⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3924 u48 48),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u57 Z1232 57),Z2051,Z2907⟩,⟨⟨(R Z553 u44 44),Z4003,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1462,Z2285,Z3373⟩,⟨⟨(R (R Z786 u79 79) u96 96),(R Z4082 u48 48),(R (R Z786 u79 79) u96 96),(R (R Z786 u79 79) u96 96)⟩,(R u65 Z1679 65),Z2481,Z3577⟩,⟨Z1004,(R Z1874 u5 5),Z2753,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1073 6),(R u6 Z1924 6),Z2806⟩,⟨⟨(R u65 Z396 65),Z3949,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1346 u59 59),(R (R Z2143 u44 44) u58 58),Z3096⟩,⟨⟨Z612,Z4027,Z612,Z612⟩,(R u62 (R u32 Z1497 32) 62),(R u62 Z2339 62),Z3439⟩,⟨⟨(R u50 Z858 50),Z4119,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1748,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3885,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1113 7),(R u7 Z1968 7),Z2829⟩,⟨⟨Z450,Z3969,Z450,Z450⟩,(R u32 Z1386 32),(R (R Z2219 u105 105) u123 123),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u6 Z653 6),Z4047,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1543 32),Z2395,Z3505⟩,⟨⟨Z913,(R Z4141 u48 48),Z913,Z913⟩,Z1784,(R (R Z2646 u113 113) u123 123),Z3707⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3910,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u32 Z1181 32),Z2005,Z2859⟩,⟨⟨Z504,Z3987,Z504,Z504⟩,(R Z1423 u96 96),Z2262,Z3320⟩,⟨⟨(R u7 Z700 7),Z4067,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R u32 Z1612 32) u64 64),Z2425,Z3553⟩,⟨(R Z977 u52 52),Z1839,Z2704,Z3757⟩⟩,⟨⟨⟨Z315,Z3930,Z315,Z315⟩,Z1269,(R u57 Z2070 57),Z2911⟩,⟨⟨Z570,Z4007,Z570,Z570⟩,(R Z1478 u125 125),(R Z2301 u61 61),Z3380⟩,⟨⟨(R u1 Z795 1),(R Z4087 u60 60),(R u1 Z795 1),(R u1 Z795 1)⟩,(R u50 Z1696 50),Z2485,Z3589⟩,⟨(R Z1025 u5 5),Z1880,(R u62 (R u50 Z2758 50) 62),Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3826,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1048,Z1892,(R u50 Z2765 50)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3937,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1280,(R u57 Z2080 57),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z578,Z4014,Z578,Z578⟩,(R u32 Z1483 32),Z2317,Z3388⟩,⟨⟨(R u1 Z809 1),(R Z4105 u48 48),(R u1 Z809 1),(R u1 Z809 1)⟩,(R u50 Z1707 50),(R u57 (R u50 Z2496 50) 57),Z3614⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3874,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1086 70),(R u70 Z1941 70),Z2811⟩,⟨⟨Z422,Z3956,Z422,Z422⟩,(R (R Z1370 u89 89) u123 123),(R Z2165 u105 105),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨(R (R Z628 u69 69) u79 79),Z4033,(R (R Z628 u69 69) u79 79),(R (R Z628 u69 69) u79 79)⟩,(R (R Z1529 u96 96) u126 126),Z2357,Z3458⟩,⟨⟨Z873,Z4126,Z873,Z873⟩,Z1760,Z2594,Z3658⟩⟩,⟨⟨⟨Z187,Z3898,Z187,Z187⟩,(R u7 Z1124 7),(R u7 Z1978 7),Z2837⟩,⟨⟨Z472,(R Z3974 u60 60),Z472,Z472⟩,Z1403,Z2251,Z3295⟩,⟨⟨(R u70 Z668 70),Z4053,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1552,(R Z2404 u48 48),Z3514⟩,⟨⟨Z928,Z4153,Z928,Z928⟩,Z1797,Z2682,Z3715⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3917,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z1214 u87 87) u96 96),(R Z2035 u48 48),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R Z525 u79 79),Z3994,(R Z525 u79 79),(R Z525 u79 79)⟩,Z1439,Z2269,Z3331⟩,⟨⟨Z709,Z4073,Z709,Z709⟩,(R u1 Z1649 1),Z2462,Z3566⟩,⟨Z995,Z1849,(R Z2726 u61 61),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1057,Z1905,(R u62 (R u50 Z2770 50) 62)⟩,⟨⟨(R u1 Z370 1),Z3942,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1294 u58 58),Z2117,(R u122 Z3089 122)⟩,⟨⟨Z584,Z4018,Z584,Z584⟩,(R u62 Z1488 62),(R (R Z2327 u105 105) u125 125),Z3417⟩,⟨⟨(R u65 Z830 65),(R Z4110 u60 60),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1724,(R u57 Z2503 57),Z3620⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3878,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1095 70),(R u70 Z1950 70),Z2815⟩,⟨⟨Z433,Z3960,Z433,Z433⟩,Z1375,(R (R Z2193 u44 44) u59 59),Z3231⟩,⟨⟨(R u6 Z641 6),Z4038,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1535 32),Z2366,Z3488⟩,⟨⟨(R Z897 u114 114),Z4131,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1773,(R (R Z2618 u52 52) u59 59),Z3665⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3903,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1130 7),(R u71 Z1994 71),Z2844⟩,⟨⟨Z481,Z3980,Z481,Z481⟩,Z1410,Z2255,(R (R Z3312 u96 96) u126 126)⟩,⟨⟨(R u70 Z677 70),Z4058,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R (R Z1584 u79 79) u87 87) u96 96),Z2411,Z3521⟩,⟨⟨(R Z947 u87 87),Z4158,(R Z947 u87 87),(R Z947 u87 87)⟩,(R (R Z1820 u44 44) u52 52),Z2692,Z3721⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3921,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u57 Z1226 57),Z2045,Z2902⟩,⟨⟨(R Z550 u44 44),Z3998,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1453 u61 61),Z2280,Z3339⟩,⟨⟨(R u32 Z751 32),Z4079,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1661,Z2475,Z3572⟩,⟨Z1001,Z1860,(R Z2750 u125 125),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3839,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1067 6),(R u6 Z1920 6),(R (R Z2800 u114 114) u126 126)⟩,⟨⟨(R u1 Z379 1),Z3946,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1333,(R (R Z2140 u44 44) u58 58),(R u122 Z3093 122)⟩,⟨⟨Z599,Z4023,Z599,Z599⟩,(R u32 Z1493 32),(R u62 Z2335 62),Z3433⟩,⟨⟨(R u50 Z849 50),(R Z4115 u48 48),(R u50 Z849 50),(R u50 Z849 50)⟩,(R Z1744 u114 114),(R u50 Z2548 50),Z3627⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3882,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1102 70),(R u7 Z1962 7),Z2821⟩,⟨⟨Z442,(R Z3964 u48 48),Z442,Z442⟩,(R u32 Z1380 32),Z2203,Z3245⟩,⟨⟨(R u6 Z648 6),Z4043,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 Z1539 32),Z2382,Z3496⟩,⟨⟨Z903,Z4136,Z903,Z903⟩,Z1778,(R (R Z2642 u113 113) u123 123),Z3690⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3907,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u32 Z1172 32),(R u71 Z2002 71),(R Z2855 u87 87)⟩,⟨⟨Z495,Z3984,Z495,Z495⟩,Z1417,Z2259,Z3317⟩,⟨⟨(R u7 Z694 7),Z4063,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R u32 Z1609 32) u64 64),Z2419,Z3545⟩,⟨⟨(R Z973 u52 52),Z4164,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1828,(R Z2697 u114 114),Z3735⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3927,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u57 Z1234 57),Z2054,Z2908⟩,⟨⟨Z559,Z4004,Z559,Z559⟩,Z1468,Z2287,Z3375⟩,⟨⟨(R (R Z789 u79 79) u96 96),Z4084,(R (R Z789 u79 79) u96 96),(R (R Z789 u79 79) u96 96)⟩,(R (R Z1687 u105 105) u113 113),Z2482,Z3578⟩,⟨Z1013,(R Z1875 u5 5),(R u50 Z2754 50),Z3792⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3861,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1074 6),(R u6 Z1925 6),Z2807⟩,⟨⟨(R u65 Z399 65),Z3950,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1347 u59 59),(R u122 Z2155 122),(R Z3103 u123 123)⟩,⟨⟨Z613,Z4028,Z613,Z613⟩,(R u62 Z1499 62),(R u62 Z2346 62),Z3441⟩,⟨⟨(R u50 Z860 50),(R Z4120 u60 60),(R u50 Z860 50),(R u50 Z860 50)⟩,Z1749,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3886,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1116 7),(R u7 Z1971 7),Z2832⟩,⟨⟨Z451,Z3970,Z451,Z451⟩,(R u32 Z1387 32),(R (R Z2220 u105 105) u123 123),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z656,Z4048,Z656,Z656⟩,(R u32 Z1544 32),Z2396,Z3508⟩,⟨⟨Z916,(R Z4142 u48 48),Z916,Z916⟩,Z1786,Z2678,Z3708⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3911,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1186,Z2011,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z510,Z3988,Z510,Z510⟩,(R Z1427 u96 96),Z2264,Z3321⟩,⟨⟨(R u7 Z701 7),Z4068,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R u32 Z1613 32) u64 64),(R Z2430 u79 79),Z3555⟩,⟨Z982,Z1841,Z2707,Z3763⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3931,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1271,(R u57 Z2072 57),(R u57 Z2926 57)⟩,⟨⟨Z574,Z4008,Z574,Z574⟩,(R (R Z1479 u89 89) u125 125),(R Z2302 u61 61),Z3382⟩,⟨⟨(R u1 Z798 1),Z4089,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u50 Z1699 50),Z2486,Z3591⟩,⟨(R Z1027 u5 5),Z1881,(R u50 Z2759 50),Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3827,(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R Z1051 u69 69) u87 87),Z1895,(R u50 Z2766 50)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3938,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1291 u58 58),(R u57 Z2081 57),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z579,Z4015,Z579,Z579⟩,(R u62 (R u32 Z1485 32) 62),(R (R Z2323 u105 105) u125 125),Z3390⟩,⟨⟨(R u1 Z811 1),Z4107,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u50 Z1710 50),(R u57 (R u50 Z2497 50) 57),Z3615⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3875,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1089 70),(R u70 Z1944 70),Z2812⟩,⟨⟨Z424,Z3957,Z424,Z424⟩,(R (R Z1371 u89 89) u123 123),Z2170,(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩,⟨⟨Z633,Z4034,Z633,Z633⟩,(R (R Z1530 u96 96) u126 126),Z2359,Z3467⟩,⟨⟨Z882,Z4127,Z882,Z882⟩,Z1763,Z2607,Z3660⟩⟩,⟨⟨⟨Z188,Z3900,Z188,Z188⟩,(R u7 Z1126 7),(R u71 Z1988 71),Z2838⟩,⟨⟨Z474,Z3977,Z474,Z474⟩,Z1404,Z2252,Z3296⟩,⟨⟨(R u70 Z670 70),Z4054,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1553,(R Z2406 u48 48),Z3515⟩,⟨⟨Z933,Z4154,Z933,Z933⟩,Z1798,Z2683,Z3716⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3918,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1220 57),Z2038,Z2890⟩,⟨⟨(R Z526 u79 79),Z3995,(R Z526 u79 79),(R Z526 u79 79)⟩,(R Z1450 u61 61),Z2276,Z3333⟩,⟨⟨Z739,(R Z4074 u60 60),Z739,Z739⟩,(R u1 Z1653 1),Z2464,Z3568⟩,⟨Z998,Z1850,Z2736,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1060 6),(R u6 Z1912 6),(R u62 (R u50 Z2771 50) 62)⟩,⟨⟨(R u1 Z373 1),Z3943,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1295 u58 58),Z2124,(R u122 Z3090 122)⟩,⟨⟨Z587,Z4020,Z587,Z587⟩,(R u62 Z1490 62),(R (R Z2328 u105 105) u125 125),Z3425⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4112,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1730,(R u57 Z2505 57),Z3621⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3879,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1097 70),(R u70 Z1951 70),Z2817⟩,⟨⟨Z434,Z3961,Z434,Z434⟩,(R u32 Z1376 32),(R (R Z2194 u44 44) u59 59),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z642 6),Z4039,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u32 Z1536 32),Z2368,Z3489⟩,⟨⟨Z898,(R Z4132 u48 48),Z898,Z898⟩,Z1774,(R (R Z2619 u52 52) u59 59),Z3668⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3904,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1163,(R u71 Z1997 71),Z2846⟩,⟨⟨Z484,Z3981,Z484,Z484⟩,Z1411,Z2256,(R (R Z3313 u96 96) u126 126)⟩,⟨⟨(R u70 Z679 70),Z4059,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R (R Z1585 u79 79) u87 87) u96 96),Z2413,Z3522⟩,⟨⟨(R Z949 u87 87),(R Z4159 u60 60),(R Z949 u87 87),(R Z949 u87 87)⟩,(R (R Z1823 u44 44) u52 52),Z2693,Z3722⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3922,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u57 Z1229 57),Z2048,Z2903⟩,⟨⟨(R Z551 u44 44),(R Z3999 u48 48),(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1454 u61 61),Z2281,Z3341⟩,⟨⟨(R Z761 u48 48),Z4080,(R Z761 u48 48),(R Z761 u48 48)⟩,(R u65 Z1670 65),Z2477,Z3574⟩,⟨Z1002,Z1866,(R (R Z2751 u113 113) u125 125),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3840,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1069 6),(R u6 Z1921 6),(R (R Z2801 u114 114) u126 126)⟩,⟨⟨(R u1 Z385 1),Z3947,(R u1 Z385 1),(R u1 Z385 1)⟩,(R Z1344 u59 59),(R (R Z2141 u44 44) u58 58),(R u122 Z3094 122)⟩,⟨⟨(R Z601 u5 5),(R Z4024 u48 48),(R Z601 u5 5),(R Z601 u5 5)⟩,(R u62 (R u32 Z1494 32) 62),Z2336,Z3434⟩,⟨⟨(R u50 Z854 50),Z4117,(R u50 Z854 50),(R u50 Z854 50)⟩,(R Z1745 u114 114),(R u50 Z2551 50),Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3883,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1103 70),(R u7 Z1965 7),Z2823⟩,⟨⟨Z443,Z3967,Z443,Z443⟩,(R u32 Z1381 32),Z2214,Z3246⟩,⟨⟨(R u6 Z650 6),Z4044,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1540 32),Z2393,Z3500⟩,⟨⟨Z905,(R Z4137 u60 60),Z905,Z905⟩,Z1780,(R (R Z2644 u113 113) u123 123),Z3696⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3908,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u32 Z1174 32),(R u71 Z2003 71),(R Z2856 u87 87)⟩,⟨⟨Z496,Z3985,Z496,Z496⟩,Z1421,Z2260,Z3318⟩,⟨⟨(R u7 Z695 7),Z4065,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R u32 Z1610 32) u64 64),Z2420,Z3546⟩,⟨⟨(R Z975 u52 52),(R Z4166 u60 60),(R Z975 u52 52),(R Z975 u52 52)⟩,Z1833,(R Z2699 u114 114),Z3746⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3928,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u57 Z1235 57),Z2061,Z2909⟩,⟨⟨Z561,Z4005,Z561,Z561⟩,(R (R Z1476 u89 89) u125 125),(R Z2297 u61 61),Z3376⟩,⟨⟨(R (R Z790 u79 79) u96 96),Z4085,(R (R Z790 u79 79) u96 96),(R (R Z790 u79 79) u96 96)⟩,Z1693,Z2483,Z3579⟩,⟨Z1019,(R Z1876 u5 5),(R u62 Z2755 62),Z3801⟩⟩⟩,⟨⟨⟨⟨Z35,Z3866,Z35,Z35⟩,(R u6 Z1076 6),(R u70 Z1935 70),Z2808⟩,⟨⟨(R u65 Z405 65),Z3951,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1348 u59 59),(R u122 Z2157 122),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z616,(R Z4029 u60 60),Z616,Z616⟩,(R u62 Z1500 62),(R u62 Z2348 62),Z3443⟩,⟨⟨(R u50 Z863 50),Z4122,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1751,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3652⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3895,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1118 7),(R u7 Z1973 7),Z2833⟩,⟨⟨Z459,Z3971,Z459,Z459⟩,Z1389,(R Z2221 u123 123),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u70 Z661 70),Z4049,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1547,Z2398,Z3509⟩,⟨⟨Z919,(R Z4143 u48 48),Z919,Z919⟩,Z1789,Z2679,Z3710⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3912,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1202,Z2017,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z516,Z3991,Z516,Z516⟩,Z1428,Z2266,Z3325⟩,⟨⟨(R u7 Z703 7),(R Z4069 u48 48),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1640,(R Z2432 u79 79),Z3557⟩,⟨Z984,Z1846,(R Z2721 u61 61),Z3775⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3932,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1274,(R u57 Z2074 57),(R u57 Z2927 57)⟩,⟨⟨Z575,(R Z4009 u60 60),Z575,Z575⟩,(R (R Z1480 u89 89) u125 125),Z2304,Z3384⟩,⟨⟨(R u1 Z800 1),Z4102,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u50 Z1701 50),Z2487,Z3593⟩,⟨Z1035,Z1886,(R u50 Z2760 50),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3828,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1053 u69 69) u87 87),(R Z1900 u69 69),(R u62 Z2767 62)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3940,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1292 u58 58),(R u57 Z2083 57),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z580,Z4016,Z580,Z580⟩,Z1486,(R (R Z2325 u105 105) u125 125),Z3412⟩,⟨⟨(R u65 Z821 65),Z4108,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1715,(R u57 Z2499 57),Z3616⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3876,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1091 70),(R u70 Z1946 70),Z2813⟩,⟨⟨Z425,Z3958,Z425,Z425⟩,(R (R Z1372 u89 89) u123 123),Z2181,(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨(R u6 Z635 6),Z4036,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1533 u96 96) u126 126),Z2360,Z3469⟩,⟨⟨(R Z895 u114 114),Z4128,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1768,(R (R Z2615 u52 52) u59 59),Z3661⟩⟩,⟨⟨⟨Z189,Z3901,Z189,Z189⟩,(R u7 Z1127 7),(R u71 Z1991 71),Z2840⟩,⟨⟨Z478,Z3978,Z478,Z478⟩,Z1405,Z2253,Z3298⟩,⟨⟨(R u70 Z674 70),(R Z4055 u48 48),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1573,Z2409,Z3517⟩,⟨⟨Z939,(R Z4155 u60 60),Z939,Z939⟩,Z1799,Z2690,Z3718⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3919,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u57 Z1223 57),Z2042,Z2896⟩,⟨⟨Z527,Z3996,Z527,Z527⟩,(R Z1451 u61 61),Z2277,Z3335⟩,⟨⟨(R u32 Z742 32),Z4076,(R u32 Z742 32),(R u32 Z742 32)⟩,(R u1 Z1655 1),Z2467,Z3569⟩,⟨Z999,Z1851,(R (R Z2747 u113 113) u125 125),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3835,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1063 6),(R u6 Z1914 6),Z2782⟩,⟨⟨(R u1 Z376 1),Z3944,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u122 Z1308 122),Z2126,(R u122 Z3091 122)⟩,⟨⟨Z590,Z4021,Z590,Z590⟩,(R u62 Z1491 62),Z2329,Z3427⟩,⟨⟨Z845,Z4113,Z845,Z845⟩,(R Z1742 u114 114),(R u57 Z2506 57),Z3623⟩⟩,⟨⟨⟨Z88,Z3880,Z88,Z88⟩,(R u70 Z1099 70),Z1952,Z2819⟩,⟨⟨Z437,Z3962,Z437,Z437⟩,Z1377,(R (R Z2195 u44 44) u59 59),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z644 6),(R Z4040 u48 48),(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1537 32),(R Z2380 u126 126),Z3491⟩,⟨⟨Z900,Z4134,Z900,Z900⟩,Z1775,(R Z2620 u59 59),Z3670⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3905,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u32 Z1168 32),(R u71 Z1999 71),Z2849⟩,⟨⟨Z490,Z3982,Z490,Z490⟩,Z1415,Z2257,(R (R Z3314 u96 96) u126 126)⟩,⟨⟨Z682,(R Z4060 u60 60),Z682,Z682⟩,(R u32 Z1589 32),Z2414,Z3524⟩,⟨⟨Z951,Z4161,Z951,Z951⟩,(R (R Z1824 u44 44) u52 52),(R Z2694 u114 114),Z3724⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3923 u48 48),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u57 Z1231 57),Z2049,Z2906⟩,⟨⟨(R Z552 u44 44),(R Z4000 u48 48),(R Z552 u44 44),(R Z552 u44 44)⟩,Z1457,Z2283,Z3372⟩,⟨⟨Z778,Z4081,Z778,Z778⟩,(R u65 Z1673 65),Z2480,Z3575⟩,⟨Z1003,Z1869,(R (R Z2752 u113 113) u125 125),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3841,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1071 6),(R u6 Z1923 6),(R (R Z2805 u114 114) u126 126)⟩,⟨⟨(R u1 Z386 1),Z3948,(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1345 u59 59),(R Z2142 u58 58),Z3095⟩,⟨⟨(R Z602 u5 5),Z4026,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u62 (R u32 Z1496 32) 62),(R u62 Z2337 62),Z3437⟩,⟨⟨Z856,Z4118,Z856,Z856⟩,Z1746,(R u50 Z2560 50),Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3884,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1105,(R u7 Z1967 7),Z2824⟩,⟨⟨Z446,Z3968,Z446,Z446⟩,Z1383,(R (R Z2217 u105 105) u123 123),Z3257⟩,⟨⟨(R u6 Z651 6),(R Z4045 u60 60),(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1541 32),Z2394,Z3501⟩,⟨⟨Z907,Z4139,Z907,Z907⟩,Z1783,(R Z2645 u123 123),Z3706⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3909,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u32 Z1178 32),(R u71 Z2004 71),(R Z2857 u87 87)⟩,⟨⟨Z503,Z3986,Z503,Z503⟩,(R Z1422 u96 96),Z2261,Z3319⟩,⟨⟨(R u7 Z697 7),Z4066,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R u32 Z1611 32) u64 64),Z2422,Z3547⟩,⟨(R Z976 u52 52),Z1837,Z2700,Z3756⟩⟩,⟨⟨⟨(R (R (R u71 (R Z314 u69 69) 71) u79 79) u87 87),Z3929,(R (R (R u71 (R Z314 u69 69) 71) u79 79) u87 87),(R (R (R u71 (R Z314 u69 69) 71) u79 79) u87 87)⟩,Z1237,(R u57 Z2067 57),Z2910⟩,⟨⟨Z564,Z4006,Z564,Z564⟩,(R (R Z1477 u89 89) u125 125),(R Z2299 u61 61),Z3378⟩,⟨⟨Z792,Z4086,Z792,Z792⟩,Z1695,Z2484,Z3581⟩,⟨Z1022,Z1879,Z2757,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3868,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1077 6),(R u70 Z1938 70),Z2809⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3952,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1353,(R u122 Z2160 122),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z625,Z4031,Z625,Z625⟩,Z1512,(R Z2351 u48 48),Z3446⟩,⟨⟨Z866,Z4123,Z866,Z866⟩,Z1752,(R (R u50 Z2566 50) u58 58),Z3653⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3896,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1120 7),(R u7 Z1976 7),Z2834⟩,⟨⟨Z460,Z3972,Z460,Z460⟩,(R u32 Z1392 32),(R (R Z2222 u105 105) u123 123),(R Z3261 u125 125)⟩,⟨⟨(R u70 Z664 70),Z4051,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1549,Z2399,Z3510⟩,⟨⟨Z921,(R (R Z4144 u48 48) u60 60),Z921,Z921⟩,Z1794,Z2680,Z3712⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3915,(R u70 Z275 70),(R u70 Z275 70)⟩,(R (R Z1210 u87 87) u96 96),Z2023,(R Z2883 u64 64)⟩,⟨⟨(R Z521 u79 79),Z3992,(R Z521 u79 79),(R Z521 u79 79)⟩,Z1429,Z2267,Z3327⟩,⟨⟨(R u7 Z704 7),Z4071,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u1 Z1644 1),(R Z2433 u79 79),Z3563⟩,⟨Z992,Z1847,(R Z2722 u61 61),Z3776⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3933 u60 60),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1275,(R u57 Z2076 57),(R u57 Z2928 57)⟩,⟨⟨Z576,(R Z4010 u60 60),Z576,Z576⟩,Z1481,Z2306,Z3385⟩,⟨⟨(R u1 Z804 1),Z4103,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1704,(R u57 (R u50 Z2490 50) 57),Z3596⟩,⟨Z1037,Z1889,(R u62 Z2761 62),Z3824⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
