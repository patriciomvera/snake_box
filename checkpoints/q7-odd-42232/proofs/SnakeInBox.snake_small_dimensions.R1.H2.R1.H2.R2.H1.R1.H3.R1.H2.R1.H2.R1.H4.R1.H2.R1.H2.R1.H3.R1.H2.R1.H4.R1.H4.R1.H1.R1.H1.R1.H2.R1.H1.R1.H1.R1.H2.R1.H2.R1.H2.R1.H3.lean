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
private def s2475784 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 15435874311) (lf 286739) (lf 286739)) (lf 12684992677) (lf 132506252353737) (lf 16644735156)) (node (node (lf 46730922074131) (lf 15033876534) (lf 46730922074131) (lf 46730922074131)) (lf 3825655861) (lf 52232909905947) (lf 3178773)) (node (lf 1286173) (lf 8523341879) (lf 6913024067) (lf 3424579)) (node (lf 1368103) (lf 1477220814650114056) (lf 7584194605) (lf 3473779))) (node (node (node (lf 1122437) (lf 15704342545) (lf 1122437) (lf 1122437)) (lf 62125695688745) (lf 46734814781461) (lf 2089087)) (node (node (lf 1237015) (lf 116561655005256) (lf 1237015) (lf 1237015)) (lf 101716973658265) (lf 51133398294557) (lf 3178789)) (node (lf 10805813397) (lf 1441184869865881632) (lf 1612349146651181094) (lf 3211601)) (node (lf 1384489) (lf 58829979607107) (lf 62129856897071) (lf 3408255))) (node (node (node (lf 630801) (lf 16644243480) (lf 630801) (lf 630801)) (lf 3691405331) (lf 122610110881991) (lf 141304291852528)) (node (node (lf 13745439023113) (lf 139652204838996) (lf 13745439023113) (lf 13745439023113)) (lf 103916399583387) (lf 52232909938767) (lf 3309867)) (node (lf 1318945) (lf 5704818755) (lf 136905372803273) (lf 3391835)) (node (lf 8560118009301034123400) (lf 6241755205) (lf 139654084813034) (lf 12482723845))) (node (node (node (lf 663569) (lf 102266661453876) (lf 663569) (lf 663569)) (lf 1499191) (lf 123709622493385) (lf 3547567)) (node (node (lf 7969822190145161560200) (lf 16107962480) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4094074909) (lf 141302345490649) (lf 3424567)) (node (lf 11476983971) (lf 56630151028807) (lf 130857723322570) (lf 3539303)) (node (lf 4094009387) (lf 6376005711) (lf 132507057856721) (lf 16107044869)))) (node (node (node (node (lf 1204357) (lf 17046683655) (lf 1204357) (lf 1204357)) (lf 3288719403) (lf 5839167571) (lf 16712016089)) (node (node (lf 29139004497941) (lf 16644489270) (lf 29139004497941) (lf 29139004497941)) (lf 3825655833) (lf 12765561280206010400794) (lf 3375385)) (node (lf 6241361947) (lf 69823216672815) (lf 7315677253) (lf 3227975)) (node (lf 56628003282983) (lf 114912455614601) (lf 132507057873069) (lf 3449251))) (node (node (node (lf 73735) (lf 92369177608216) (lf 73735) (lf 73735)) (lf 7583703081) (lf 12544200348022960848916) (lf 210015244501054)) (node (node (lf 10256632912558071889926) (lf 126457259802696) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 1116994424628740248) (lf 6241820701) (lf 3211559)) (node (lf 14832607389) (lf 5570601027) (lf 131407143297191) (lf 3391829)) (node (lf 10920724719606218145800) (lf 120410282221763) (lf 61030076833871) (lf 3539327))) (node (node (node (lf 1286277) (lf 102265856147496) (lf 1286277) (lf 1286277)) (lf 1482805) (lf 118761685827734) (lf 3162371)) (node (node (lf 10330428900450345598984) (lf 128657222615126) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 103366643761306) (lf 1576312102422495310) (lf 3309873)) (node (lf 15100813469) (lf 5704884293) (lf 1117024664621465768) (lf 3514795)) (node (lf 10994520702001000833058) (lf 13758980293) (lf 62129856946257) (lf 14227767301))) (node (node (node (lf 5570207763) (lf 119858847760436) (lf 5570207763) (lf 5570207763)) (lf 11437260579666835947558) (lf 136904298930377) (lf 3195149)) (node (node (lf 50031738724379) (lf 131956831289446) (lf 50031738724379) (lf 50031738724379)) (lf 4094074925) (lf 141302345375905) (lf 3359035)) (node (lf 2751766563) (lf 98530627489893313900199942) (lf 130857655943338) (lf 3457387)) (node (lf 7315267629) (lf 7449731147) (lf 9445818464107210014896) (lf 17046683653)))) (node (node (node (node (lf 1597587) (lf 12214255633) (lf 1597587) (lf 1597587)) (lf 3154468903) (lf 6107619411) (lf 141303956185273)) (node (node (lf 83417800140907063963435012) (lf 117660227125306) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 31339638497305) (lf 122610245001371) (lf 3162395)) (node (lf 4093878293) (lf 17114325175) (lf 195720318304324) (lf 3424585)) (node (lf 88858040197222780681601030) (lf 8560262142083443769540) (lf 131957301805228) (lf 3391869))) (node (node (node (lf 40134926082057) (lf 109961363914776) (lf 40134926082057) (lf 40134926082057)) (lf 16107577516) (lf 14295802005) (lf 140754603065534)) (node (node (lf 14429659287) (lf 139651399532616) (lf 14429659287) (lf 14429659287)) (lf 33539064487979) (lf 123709890977949) (lf 3408169)) (node (lf 1826977) (lf 97322144410151951708749891) (lf 1071984270166769830) (lf 3539285)) (node (lf 128104984289447) (lf 119860459299010) (lf 69826438291535) (lf 10200743941))) (node (node (node (lf 1679533) (lf 119858042454056) (lf 1679533) (lf 1679533)) (lf 33538930286629) (lf 136903762043093) (lf 3227907)) (node (node (lf 119307817394325) (lf 15034171482) (lf 119307817394325) (lf 119307817394325)) (lf 4094124077) (lf 140202833862871) (lf 3375413)) (node (lf 1335331) (lf 918844288368394372) (lf 61030211084331) (lf 3457381)) (node (lf 129205167022243) (lf 14832771277) (lf 13577312605488510795824) (lf 14630469637))) (node (node (node (lf 5570256915) (lf 131953475846196) (lf 5570256915) (lf 5570256915)) (lf 11437260579116744491030) (lf 1794139) (lf 3326221)) (node (node (lf 10537361555) (lf 16644915306) (lf 10537361555) (lf 10537361555)) (lf 103916332548268) (lf 9445746397716005126304) (lf 3350935)) (node (lf 3557105701) (lf 127008023060679) (lf 893035) (lf 3375473)) (node (lf 90673421238059478307651620) (lf 1712209) (lf 9445818463007429755056) (lf 12080021511)))) (node (node (node (node (lf 73733) (lf 14362001425) (lf 73733) (lf 73733)) (lf 7449468967) (lf 6107586579) (lf 25502253116)) (node (node (lf 99516339658901) (lf 128655343566906) (lf 99516339658901) (lf 99516339658901)) (lf 136901614297269) (lf 120960977551514) (lf 3522845)) (node (lf 10805813403) (lf 1441185969646010416) (lf 195720318058532) (lf 3162443)) (node (lf 127005875314855) (lf 8560262142083443753096) (lf 62129856929871) (lf 3506557))) (node (node (node (lf 109961364447364) (lf 15033630744) (lf 109961364447364) (lf 109961364447364)) (lf 3557187619) (lf 1540282755446358086) (lf 141304358969585)) (node (node (lf 118209782145171) (lf 126458065109076) (lf 118209782145171) (lf 118209782145171)) (lf 11584834534455804051482) (lf 123709890928797) (lf 3162411)) (node (lf 1564823) (lf 111063963566275) (lf 132506789404841) (lf 3473751)) (node (lf 6789194545579406164104) (lf 6241755211) (lf 140203907735787) (lf 12080021509))) (node (node (node (lf 1216014783430656006) (lf 131952670539816) (lf 1216014783430656006) (lf 1216014783430656006)) (lf 11363464594523139899412) (lf 123709622509721) (lf 3416479)) (node (node (lf 7969714099905612644488) (lf 16644784218) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4094124085) (lf 14967070935) (lf 3506485)) (node (lf 2886000675) (lf 1630279) (lf 13355938164155175485482) (lf 3408231)) (node (lf 128655344099490) (lf 15906611405) (lf 132507192074449) (lf 15435874309))) (node (node (node (lf 84672462880915) (lf 109963377180726) (lf 84672462880915) (lf 84672462880915)) (lf 101167352037526) (lf 51133398278219) (lf 3260687)) (node (node (lf 12550627475) (lf 17047683198) (lf 12550627475) (lf 12550627475)) (lf 4228341815) (lf 876643) (lf 3522881)) (node (lf 99517145063587) (lf 126458200121538) (lf 925805) (lf 3482023)) (node (lf 15906218155) (lf 12396716465226540220432) (lf 203416228479026) (lf 14227767303))))) (node (node (node (node (node (lf 548883) (lf 15704342535) (lf 548883) (lf 548883)) (lf 15906218149) (lf 123159329734856) (lf 17249018089)) (node (node (lf 29139004465171) (lf 126456051843126) (lf 29139004465171) (lf 29139004465171)) (lf 31339772813353) (lf 52232909840411) (lf 3227925)) (node (lf 2214830107) (lf 8523341871) (lf 6913024035) (lf 3457347)) (node (lf 30239321546787) (lf 1477224663142154248) (lf 893005) (lf 3506547))) (node (node (node (lf 1220741) (lf 16107044881) (lf 1220741) (lf 1220741)) (lf 7583703087) (lf 1531274456545771588) (lf 69826438225983)) (node (node (lf 47830433718291) (lf 117661166649416) (lf 47830433718291) (lf 47830433718291)) (lf 136901614280873) (lf 6241869901) (lf 3195173)) (node (lf 14832378013) (lf 1597507) (lf 1612345298024710182) (lf 3342673)) (node (lf 26940786663461) (lf 12175256455500821782594) (lf 69826572574799) (lf 3441023))) (node (node (node (lf 368669) (lf 139648178307096) (lf 368669) (lf 368669)) (lf 3959840803) (lf 122609976533143) (lf 141304291852512)) (node (node (lf 18143619768329) (lf 119861129461846) (lf 18143619768329) (lf 18143619768329)) (lf 104466222637226) (lf 69825364451415) (lf 3457325)) (node (lf 2214830105) (lf 46734412161093) (lf 136905372803241) (lf 3277149)) (node (lf 8560118009301034107016) (lf 7315497029) (lf 139654084813030) (lf 12483338298))) (node (node (node (lf 1543675923) (lf 109963242962996) (lf 1543675923) (lf 1543675923)) (lf 34638441930775) (lf 136904298930389) (lf 3383707)) (node (node (lf 1269787) (lf 2031840) (lf 1269787) (lf 1269787)) (lf 499765) (lf 141302345474265) (lf 3473719)) (node (lf 93469629776035) (lf 56630687899719) (lf 130857723322538) (lf 3359083)) (node (lf 7315234859) (lf 7449747535) (lf 141303419314385) (lf 16107217008)))) (node (node (node (node (lf 1335429) (lf 10200743953) (lf 1335429) (lf 1335429)) (lf 3288719399) (lf 6107603027) (lf 16712016057)) (node (node (lf 46731190542357) (lf 139650191573046) (lf 46731190542357) (lf 46731190542357)) (lf 31339772715033) (lf 12765570287405265141786) (lf 3408153)) (node (lf 2214830101) (lf 12819325111) (lf 7315677221) (lf 3342663)) (node (lf 56628540153895) (lf 128107668906183) (lf 131957302051020) (lf 3187075))) (node (node (node (lf 188423) (lf 98966247473176) (lf 188423) (lf 188423)) (lf 91882494582086001678942224) (lf 1531274456545656852) (lf 1720444884026638398)) (node (node (lf 10268893331) (lf 128656283091016) (lf 10268893331) (lf 10268893331)) (lf 1116994424494424216) (lf 12839352759550854397980) (lf 3227943)) (node (lf 1319067) (lf 5033746499) (lf 130857454854342) (lf 3424597)) (node (lf 10920724719606218129416) (lf 129206375243971) (lf 61030076833839) (lf 57349))) (node (node (node (lf 1417349) (lf 109962437656616) (lf 1417349) (lf 1417349)) (lf 33538661834789) (lf 122060220711062) (lf 3187075)) (node (node (lf 10330428900450345582600) (lf 131955757547606) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 104466155389082) (lf 123710025195735) (lf 3162419)) (node (lf 15100813465) (lf 97926090784102505085681668) (lf 1117020816129196200) (lf 3375461)) (node (lf 10994736874783114616866) (lf 14832738507) (lf 62129856946225) (lf 14228168788))) (node (node (node (lf 1812127763) (lf 15033860148) (lf 1812127763) (lf 1812127763)) (lf 11437260579666835947542) (lf 123709622395033) (lf 3244301)) (node (node (lf 50031738707987) (lf 16644882534) (lf 50031738707987) (lf 50031738707987)) (lf 4094074909) (lf 9445746397716005191888) (lf 3391803)) (node (lf 3557072931) (lf 98531217785703672605851654) (lf 1941613) (lf 3285391)) (node (lf 4094009381) (lf 6375989319) (lf 8892402629997261095088) (lf 17046741118)))) (node (node (node (node (lf 1597603) (lf 12482723857) (lf 1597603) (lf 1597603)) (lf 4228243499) (lf 5839151171) (lf 141303956054201)) (node (node (lf 83418980732527781374738436) (lf 119859250413626) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3825541145) (lf 122060556427466) (lf 3195163)) (node (lf 6241361941) (lf 139650796044470) (lf 195720318304292) (lf 3457353)) (node (lf 88859811084653856798556166) (lf 8560226109437932765320) (lf 1957999) (lf 3416479))) (node (node (node (lf 79790579942186610048679940) (lf 116558433779736) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16107577512) (lf 990910679573102740) (lf 140754602934462)) (node (node (lf 118209782161559) (lf 117661971955796) (lf 118209782161559) (lf 118209782161559)) (lf 34638576115755) (lf 121510733455565) (lf 3424553)) (node (lf 1269911) (lf 13356277955) (lf 130857387475110) (lf 3359063)) (node (lf 128105521160359) (lf 128656552321218) (lf 69826438291503) (lf 10201636888))) (node (node (node (lf 112161730035844) (lf 15033761832) (lf 112161730035844) (lf 112161730035844)) (lf 11363464596172608782372) (lf 119311441764505) (lf 3293443)) (node (node (lf 101715094446217) (lf 126458467762266) (lf 101715094446217) (lf 101715094446217)) (lf 499771) (lf 15101321431) (lf 3391797)) (node (lf 2617548835) (lf 954873085387358340) (lf 13355938164705535475786) (lf 3506533)) (node (lf 102266125508770) (lf 15906513101) (lf 1657386792661942320) (lf 14630821978))) (node (node (node (lf 82814444134824463330082835) (lf 16644472884) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 105015642742935) (lf 52233044189267) (lf 3162383)) (node (node (lf 12550643867) (lf 139653681234026) (lf 12550643867) (lf 12550643867)) (lf 103916332548252) (lf 9445746397715736690848) (lf 3375425)) (node (lf 3557138469) (lf 127008023044291) (lf 7315742797) (lf 3408241)) (node (lf 11879686315) (lf 62127843434569) (lf 811091) (lf 12214255623)))) (node (node (node (node (lf 172037) (lf 14630469649) (lf 172037) (lf 172037)) (lf 7449600047) (lf 102157552558725185994768402) (lf 25502122044)) (node (node (lf 6641530511650192507012) (lf 131953878499386) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 101717107875993) (lf 122060489179290) (lf 3178785)) (node (lf 10537361557) (lf 1441185969646010400) (lf 1892455) (lf 3195211)) (node (lf 127005875298467) (lf 1663051) (lf 62129856929839) (lf 3539325))) (node (node (node (lf 109962438189188) (lf 126454038577176) (lf 109962438189188) (lf 109962438189188)) (lf 3557187603) (lf 1540282755446358038) (lf 141304358969569)) (node (node (lf 14429905047) (lf 128657088397396) (lf 14429905047) (lf 14429905047)) (lf 11584834534455803985946) (lf 995415378645057692) (lf 3195179)) (node (lf 1826967) (lf 1613893) (lf 136904835915977) (lf 3490135)) (node (lf 8560118009301034123428) (lf 5436448837) (lf 140203907735783) (lf 12080685108))) (node (node (node (lf 139273) (lf 16644374568) (lf 139273) (lf 139273)) (lf 11363464596172608667668) (lf 136903762043081) (lf 3449251)) (node (node (lf 7969822190145161576596) (lf 139652607492186) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4094124077) (lf 17114587355) (lf 3522869)) (node (lf 3422871587) (lf 47833655337027) (lf 131407546245323) (lf 3424615)) (node (lf 1417261) (lf 8707854109071898132676) (lf 141303419363537) (lf 15436128358))) (node (node (node (lf 1220629) (lf 116560447045686) (lf 1220629) (lf 1220629)) (lf 855785096552431766) (lf 51133398278171) (lf 3293455)) (node (lf 14698111123) (lf 4228341807) (lf 811075) (lf 3547567)) (node (lf 99517413531813) (lf 1646665) (lf 7584194637) (lf 3359091)) (node (lf 11879686309) (lf 123709085556937) (lf 2040021) (lf 14362001415))))) (node (node (node (node (node (lf 548899) (lf 16107044871) (lf 548899) (lf 548899)) (lf 15906349229) (lf 131955422757064) (lf 17249018073)) (node (node (lf 46731190509587) (lf 128655075131446) (lf 46731190509587) (lf 46731190509587)) (lf 31339772813337) (lf 12765570287955625001034) (lf 3277077)) (node (lf 1946378261) (lf 69823216705591) (lf 7181459523) (lf 3195205)) (node (lf 56627600613411) (lf 1477224663142137864) (lf 892973) (lf 3539315))) (node (node (node (lf 1351813) (lf 2031633) (lf 1351813) (lf 1351813)) (lf 3288703017) (lf 1531274456545771540) (lf 210015244632158)) (node (node (lf 47832447000599) (lf 119860189937736) (lf 47832447000599) (lf 47832447000599)) (lf 136901614280857) (lf 6241869853) (lf 3227941)) (node (lf 12684861589) (lf 4765294659) (lf 131407277777095) (lf 3342675)) (node (lf 10920724719606218145828) (lf 12175328513094859710530) (lf 69826572574767) (lf 3473791))) (node (node (node (lf 630829) (lf 98967321215016) (lf 630829) (lf 630829)) (lf 3959840787) (lf 122060287959238) (lf 141304291786976)) (node (node (lf 10330428900450345598996) (lf 15034138710) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 104466222637210) (lf 69825364451407) (lf 3178801)) (node (lf 1297054836503805968) (lf 5167980613) (lf 132506789159081) (lf 3318163)) (node (lf 1400875) (lf 7315628109) (lf 139654017663206) (lf 13422362629))) (node (node (node (lf 1812111379) (lf 116560312827956) (lf 1812111379) (lf 1812111379)) (lf 34638307680295) (lf 123709622493337) (lf 3227913)) (node (node (lf 32437539397651) (lf 17047486590) (lf 32437539397651) (lf 32437539397651)) (lf 499757) (lf 123709890961569) (lf 3506487)) (node (lf 1351717) (lf 56630687883331) (lf 1071986469458493610) (lf 3391851)) (node (lf 3288703013) (lf 5302214727) (lf 141303419117745) (lf 2031621)))) (node (node (node (node (lf 1597573) (lf 11274616849) (lf 1597573) (lf 1597573)) (lf 4228259887) (lf 5704933443) (lf 16711884985)) (node (node (lf 46732801155093) (lf 109963645616186) (lf 46732801155093) (lf 46732801155093)) (lf 3825639465) (lf 122610379350219) (lf 3490073)) (node (lf 4093911069) (lf 140200551866551) (lf 6644342821) (lf 3375433)) (node (lf 56628540137507) (lf 128107132035269) (lf 131957302050988) (lf 3219847))) (node (node (node (lf 319495) (lf 100065759117336) (lf 319495) (lf 319495)) (lf 132503030833321) (lf 14832836821) (lf 141304358887615)) (node (node (lf 100615582834835) (lf 131954818023496) (lf 100615582834835) (lf 100615582834835)) (lf 1531963) (lf 123709890978005) (lf 3309863)) (node (lf 1319063) (lf 5570617411) (lf 130857454854310) (lf 3473749)) (node (lf 97318121824421) (lf 129207314784459) (lf 69826438324303) (lf 1089543))) (node (node (node (lf 1417373) (lf 116559507521576) (lf 1417373) (lf 1417373)) (lf 33538661834773) (lf 123709622509781) (lf 3195139)) (node (node (lf 101715094462613) (lf 16644751446) (lf 101715094462613) (lf 101715094462613)) (lf 1548349) (lf 140202833862875) (lf 3195187)) (node (lf 123705863938201) (lf 117111478853827) (lf 1117024664621220008) (lf 3391845)) (node (lf 129204227498147) (lf 15906480331) (lf 1657386792662171728) (lf 14362001413))) (node (node (node (lf 3422740499) (lf 126455917625396) (lf 3422740499) (lf 3422740499)) (lf 11437233557518980268054) (lf 136904298930329) (lf 3260685)) (node (node (lf 1270046982634954770) (lf 139653412798566) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 103916399665325) (lf 8302034753247350751392) (lf 3440955)) (node (lf 29140078370853) (lf 118210990497987) (lf 7584194667) (lf 3309935)) (node (lf 7315234853) (lf 7449731143) (lf 9445818464107209818288) (lf 10200743943)))) (node (node (node (node (lf 106663500726404) (lf 13422362641) (lf 106663500726404) (lf 106663500726404)) (lf 7449468971) (lf 5839151123) (lf 1153058409375531192)) (node (node (lf 99516071190675) (lf 15033909306) (lf 99516071190675) (lf 99516071190675)) (lf 101717107974313) (lf 122060556427418) (lf 3277083)) (node (lf 6241624093) (lf 4228358193) (lf 195719646969892) (lf 3490121)) (node (lf 100616656707747) (lf 8560262138234951729288) (lf 62129856929895) (lf 3441021))) (node (node (node (lf 110512261243017) (lf 117657945423896) (lf 110512261243017) (lf 110512261243017)) (lf 3691421747) (lf 1761367) (lf 1153061708313116862)) (node (node (lf 12282159251) (lf 119860995244116) (lf 12282159251) (lf 12282159251)) (lf 34638576115739) (lf 121510733455517) (lf 3457321)) (node (lf 1564827) (lf 13624713411) (lf 136905372803303) (lf 3408215)) (node (lf 101716705222821) (lf 1679437) (lf 110620845065368920025317422) (lf 11274616837))) (node (node (node (lf 385041) (lf 126455112319016) (lf 385041) (lf 385041)) (lf 11363464596172608782356) (lf 123709622509769) (lf 3326211)) (node (node (lf 101715631349897) (lf 128657491050586) (lf 101715631349897) (lf 101715631349897)) (lf 33539064504365) (lf 17114603743) (lf 3424565)) (node (lf 2885984291) (lf 954875284410613892) (lf 13355938164705535475754) (lf 3539301)) (node (lf 128654404575394) (lf 14832738501) (lf 1657386792527724592) (lf 1835013))) (node (node (node (lf 10403094675) (lf 139650057355316) (lf 10403094675) (lf 10403094675)) (lf 104465954168998) (lf 52233044189259) (lf 3211535)) (node (node (lf 14698127515) (lf 16644964464) (lf 14698127515) (lf 14698127515)) (lf 103915929829532) (lf 9445746396616225063072) (lf 3408193)) (node (lf 88253503491431971867082756) (lf 117661167575234) (lf 7315742765) (lf 3441009)) (node (lf 11611234469) (lf 62127843418185) (lf 811059) (lf 12482723847)))) (node (node (node (node (lf 303109) (lf 1835025) (lf 303109) (lf 303109)) (lf 1450033) (lf 1744981) (lf 208914457788476)) (node (node (lf 7822230220957683957892) (lf 16644522042) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 136901614297257) (lf 1810525) (lf 3211553)) (node (lf 12684861595) (lf 1441185969645944864) (lf 61029808365607) (lf 3342667)) (node (lf 100066833784994) (lf 58829979623499) (lf 69826572574823) (lf 3359103))) (node (node (node (lf 237585) (lf 128653061865496) (lf 237585) (lf 237585)) (lf 3959873587) (lf 1540278906820018198) (lf 141304358904033)) (node (node (lf 1253401) (lf 131955623329876) (lf 1253401) (lf 1253401)) (lf 11584825526706189451290) (lf 1008927826794610844) (lf 3244331)) (node (lf 1827007) (lf 4899512387) (lf 136904835915945) (lf 3539287)) (node (lf 8560081976655523119240) (lf 6241787981) (lf 140203773485287) (lf 12214255621))) (node (node (node (lf 270353) (lf 139649252048936) (lf 270353) (lf 270353)) (lf 12685090997) (lf 119311441666201) (lf 3482023)) (node (node (lf 7969822186296669536392) (lf 15436873830) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4094124061) (lf 17114587351) (lf 3359031)) (node (lf 3422904355) (lf 56629748359235) (lf 130307900137643) (lf 3457383)) (node (lf 3288703019) (lf 5436465227) (lf 141303419363505) (lf 15704342533))) (node (node (node (lf 15944596496403) (lf 117659958689846) (lf 15944596496403) (lf 15944596496403)) (lf 104465886920854) (lf 51133398212635) (lf 3326223)) (node (lf 14698373275) (lf 8523341883) (lf 811043) (lf 3359043)) (node (lf 810740302977712260) (lf 44535120453701) (lf 7584194605) (lf 3391859)) (node (lf 12685025453) (lf 132505178579145) (lf 2039989) (lf 14630469639))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 2031623) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8707709976289488486564) (lf 131956429430988) (lf 17249018041)) (node (node (lf 46732801122323) (lf 131953610063926) (lf 46732801122323) (lf 46732801122323)) (lf 3825655849) (lf 12765570287955625000986) (lf 3277079)) (node (lf 4093878299) (lf 69823216705583) (lf 7181459491) (lf 3211591)) (node (lf 30239724216359) (lf 128106595147973) (lf 132507057873101) (lf 3252619))) (node (node (node (lf 1613957) (lf 17046683665) (lf 1613957) (lf 1613957)) (lf 7583703085) (lf 1531270608053633044) (lf 210015244632126)) (node (node (lf 47832446984211) (lf 15034024008) (lf 47832446984211) (lf 47832446984211)) (lf 136901614182553) (lf 6241820749) (lf 3309861)) (node (lf 14832345237) (lf 5033730115) (lf 131407277777063) (lf 3375445)) (node (lf 10920724715757726105608) (lf 12175328519692063703115) (lf 69826438324327) (lf 3506559))) (node (node (node (lf 9887797121271134814212) (lf 100066832859176) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 92484965266054652776169490) (lf 122060287959190) (lf 141303889133792)) (node (node (lf 10330428896601853558792) (lf 126458199326806) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 855787295844155546) (lf 69825364418639) (lf 3244337)) (node (lf 10805813401) (lf 5704851525) (lf 136904835670185) (lf 3342687)) (node (lf 58827831877675) (lf 14027432139) (lf 1974385) (lf 13422862408))) (node (node (node (lf 3422724115) (lf 117659824472116) (lf 3422724115) (lf 3422724115)) (lf 93694038668630720082395158) (lf 119311307448473) (lf 3178765)) (node (node (lf 50029725442067) (lf 128658296356966) (lf 50029725442067) (lf 50029725442067)) (lf 499741) (lf 141302345474257) (lf 3522871)) (node (lf 29139809902627) (lf 56630687948871) (lf 129758144315562) (lf 3441003)) (node (lf 4094042157) (lf 6375989323) (lf 9445818464107210014928) (lf 2031749)))) (node (node (node (node (lf 1335443) (lf 12080021521) (lf 1335443) (lf 1335443)) (lf 7449485359) (lf 5704933395) (lf 141303956185305)) (node (node (lf 46732801187861) (lf 116560715481146) (lf 46732801187861) (lf 46732801187861)) (lf 3825639449) (lf 121510733373595) (lf 3522841)) (node (lf 6241394717) (lf 17114325179) (lf 7315431461) (lf 3408201)) (node (lf 56628540203047) (lf 128107668906181) (lf 130307833036972) (lf 3375485))) (node (node (node (lf 581639) (lf 102264782405656) (lf 581639) (lf 581639)) (lf 11879678120) (lf 14832804037) (lf 140754603065566)) (node (node (lf 12282175639) (lf 16644636744) (lf 12282175639) (lf 12282175639)) (lf 34638710399027) (lf 123709890977997) (lf 3375401)) (node (lf 1564833) (lf 5570650179) (lf 127558852591782) (lf 3490133)) (node (lf 101716705222823) (lf 129207314768067) (lf 69826438324271) (lf 1089553))) (node (node (node (lf 1679517) (lf 117659019165736) (lf 1679517) (lf 1679517)) (lf 29140480991253) (lf 119311441764553) (lf 3219847)) (node (node (lf 101715094462601) (lf 139652339056726) (lf 101715094462601) (lf 101715094462601)) (lf 4094124085) (lf 15101321435) (lf 3227955)) (node (lf 123156108116120) (lf 117111747322053) (lf 1925227) (lf 3424613)) (node (lf 129205167038635) (lf 14027432133) (lf 1657386792662171696) (lf 14362386518))) (node (node (node (lf 3422773267) (lf 128654940913716) (lf 3422773267) (lf 3422773267)) (lf 11437260579666835849238) (lf 136903761928345) (lf 3293453)) (node (node (lf 1270064574820999186) (lf 131957099724906) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 103916399665309) (lf 9445746397716005191840) (lf 3522875)) (node (lf 3020234789) (lf 127007083520195) (lf 7584194667) (lf 3342703)) (node (lf 7315365933) (lf 7449862223) (lf 9445818464106941382832) (lf 11274616839)))) (node (node (node (node (lf 1089541) (lf 14227767313) (lf 1089541) (lf 1089541)) (lf 4228243495) (lf 6107586627) (lf 25502253148)) (node (node (lf 117108257235091) (lf 126456320278586) (lf 117108257235091) (lf 117108257235091)) (lf 101717107974297) (lf 999920078253801626) (lf 3490077)) (node (lf 85837127663781805736280084) (lf 4228259873) (lf 1603340847549022244) (lf 3539273)) (node (lf 127004935774371) (lf 8560262142083443769480) (lf 69826572574827) (lf 3473789))) (node (node (node (lf 92369178402948) (lf 119856968712216) (lf 92369178402948) (lf 92369178402948)) (lf 3959857203) (lf 52232641470535) (lf 140203706269886)) (node (node (lf 14429642899) (lf 15034122324) (lf 14429642899) (lf 14429642899)) (lf 11584834534455804051498) (lf 123709890928845) (lf 3522857)) (node (lf 1826971) (lf 13624729795) (lf 132506789404873) (lf 3424599)) (node (lf 101716705222793) (lf 5167996997) (lf 132507192090855) (lf 11275378728))) (node (node (node (lf 647185) (lf 128654135607336) (lf 647185) (lf 647185)) (lf 11363446580124630417428) (lf 136904298930391) (lf 3350935)) (node (node (lf 6789122479188201341064) (lf 131956025983066) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33539064504349) (lf 140202699612375) (lf 3473717)) (node (lf 3422855203) (lf 954875284611965060) (lf 13355929156955920744490) (lf 3359079)) (node (lf 128655344107691) (lf 15906480325) (lf 141303419363561) (lf 1835141))) (node (node (node (lf 10403111059) (lf 102266795671606) (lf 10403111059) (lf 10403111059)) (lf 104465954168982) (lf 52233044189211) (lf 3244303)) (node (node (lf 120409073885339) (lf 139654083887216) (lf 120409073885339) (lf 120409073885339)) (lf 1564735) (lf 843875) (lf 3440961)) (node (lf 95119098552483) (lf 126457260597442) (lf 7315742797) (lf 3457393)) (node (lf 12684992683) (lf 12396576851988690042896) (lf 679987) (lf 13422362631)))) (node (node (node (node (lf 565253) (lf 15435874321) (lf 565253) (lf 565253)) (lf 3288719401) (lf 51132995624981) (lf 208914457788476)) (node (node (lf 7822230220957885309060) (lf 139650460008506) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 136901614297241) (lf 6241869909) (lf 3277089)) (node (lf 14832345243) (lf 1441185969377509408) (lf 1612349146651181126) (lf 3178833)) (node (lf 126455112851618) (lf 58829979639883) (lf 62129856897103) (lf 3383707))) (node (node (node (lf 368657) (lf 131951596797976) (lf 368657) (lf 368657)) (lf 3691405347) (lf 1540282755446259734) (lf 141303956250849)) (node (node (lf 18143619768341) (lf 16644735060) (lf 18143619768341) (lf 18143619768341)) (lf 11584834533905444192282) (lf 1826911) (lf 3260715)) (node (lf 999903581619568790) (lf 5167947843) (lf 128108608430249) (lf 3359067)) (node (lf 8560118005452542083208) (lf 7315529805) (lf 131957436268774) (lf 12214902838))) (node (node (node (lf 401425) (lf 100067638165556) (lf 401425) (lf 401425)) (lf 846777897163456660) (lf 136903762043033) (lf 3514795)) (node (node (lf 7969822190145161576584) (lf 15705309290) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4094074925) (lf 123710025179345) (lf 3408183)) (node (lf 11476967587) (lf 47834058006599) (lf 131407411765419) (lf 3506535)) (node (lf 3020251173) (lf 5436465223) (lf 141303419347177) (lf 15704563818))) (node (node (node (lf 29138736029715) (lf 119858981978166) (lf 29138736029715) (lf 29138736029715)) (lf 1515577) (lf 52232909905995) (lf 3522835)) (node (lf 120409073868947) (lf 4228309039) (lf 7181492323) (lf 3391811)) (node (lf 810742502000967812) (lf 1477224663142154308) (lf 7584194637) (lf 3424627)) (node (lf 15906250925) (lf 132506252353741) (lf 1745077) (lf 1835015))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x112247dc035037d 0x65c29748fd8166 0x240632d879491ff 0x19d402c49038c2e) (w 0x19343c68674920b 0x63c483c00700b2 0xd1c4534909831a 0x24361b884449217)) (q (w 0x15e4487c2e30c31 0x244e18286269223 0x2456339878b0e3d 0x199a48bc79f0db9) (w 0x246602386490f16 0x2476047891b800e 0xebc2b3491f810e 0x192632480069243))) (q (q (w 0x19a2491c5950a41 0x19d4334c0470c9e 0x8141e68052924b 0x2462493c5630ad2) (w 0x1c9a48cc00702e6 0x1ca421249298cc6 0x1934003492b8cb2 0x952496c64f010e)) (q (w 0x22da497c6590da6 0x24a4399490b9216 0x24c6052826a9253 0x1442499c65d0ea1) (w 0x3fc24a49358682 0xc3c26e8636926f 0x24ee3bc875c9273 0x234435493d8dc6)))) (q (q (q (w 0x29c484493f9072 0x250e2ca88dc9283 0x1d8a4a2c6390c5d 0x25263c789478f3e) (w 0x13e42b8890f0aa6 0x13e42b885529297 0x253e2db8568929b 0x254627c856d0aa9)) (q (w 0x9aa4a9c2090391 0x1b8412a831b017e 0x198c32d86d10de6 0x255611a879d0f46) (w 0x193c32684fb000d 0x255e27b85128c9f 0x1d5a4acc3470a29 0xb64129495b8f3e))) (q (q (w 0x1dac35f495d846e 0x17f43dc46bf8d2a 0x2586205842692bf 0x104426083670871) (w 0x1c263c3870892c7 0x1e8a4b2c3710a5d 0x25a639b89678f12 0xd9c21c83ef0a3d)) (q (w 0x1c5632f871492d7 0x6c12b496d8702 0x198c374496f803a 0x1aaa4b8c2b70dd3) (w 0x13dc28a46ab8f0e 0x25d61b0851e92e7 0x1f824bbc4d70895 0x1e7c3ce49798af2))))) (q (q (q (q (w 0x25f649986d692f7 0x1b62394c7930e51 0x2606397897f8e92 0x260e3a887790e59) (w 0x197c3974985884e 0x262614a8278930f 0x125236dc6610db5 0x1e74313498b895a)) (q (w 0x1364225498d8cc6 0x26462688446931f 0x10042794993889a 0x265e25f8446932b) (w 0x1b424ccc6590eb1 0x115c3ea499b922e 0x198c35781a6933b 0x16743f0499f8dba))) (q (q (w 0x25824d0c63f0c4e 0x9e24b0c01f0036 0x17ec3e449a38332 0x19643c8861a934b) (w 0x26a63c98790934f 0x18c24d5c3730895 0x1e7c3bd49ad8b76 0x1ad24d7c5f90da2)) (q (w 0xb4c30d46b58cba 0x26ce14c82769363 0x18624dac409084d 0x1e5431383190b96) (w 0x196432d879d0dea 0x6c4da45cb8cc6 0x172c36a49b7803e 0xb8c12d86d10da6)))) (q (q (q (w 0x173a2e5c01d0036 0x26e63ce86630ee2 0x197c39789b71349 0x1e7431449a58db2) (w 0x168c31249bb8cc6 0x10e41f68624937b 0x26ee4dd86d0937f 0x1a4a4e0c57912ad)) (q (w 0x3bc33a86938f1a 0xfbc313467580b2 0x1e2c34849c38c52 0x1b743cf86f28d23) (w 0x271e2ce8626938b 0x1e9a4b3c9670c4d 0x1d2434647a792da 0x1d363c9874c8d1b))) (q (q (w 0x132c223496d8e1e 0x25864b087d11393 0x18924e5c7930da5 0x272c37a43e387c6) (w 0x273e147895e939b 0x111c4e8c13d04ed 0x26260cc898893a7 0xb124eac3710a55)) (q (w 0x66429649d7861a 0x13dc2ce852093b3 0x277627b852293b7 0x1caa4efc4f70a3d) (w 0x240436a49e19202 0x7c00e897293c7 0x198c3a5851493cb 0x278c30d49e78f3a)))))) (q (q (q (q (q (w 0x27ae4bd874a93d3 0x1892359c7890d65 0x198435b49ed8b62 0x27be2bc86168d6f) (w 0x27c618082770f79 0xb8c32f86d904b5 0x25843dc865f8e5e 0x7400d87d50bfa)) (q (w 0x2843e685fb0f92 0x27ce2fb842692c3 0x25863e6899d12c1 0x1ee44d9813d088d) (w 0x2674144828f0f7a 0x27d64f287d8933b 0x1f34050899d12c1 0x1f2432f89b692c3))) (q (q (w 0x1ee400e801b0bf6 0xae232fc9610bfa 0x273c32f496185b2 0x16432b867c8cbf) (w 0xf8a33ec7470caf 0x15e430c43e387c2 0x147a4e7c2d3133b 0x27e627f89f786c6)) (q (w 0x27d232fc65f0fc9 0x256c3a549f58a6a 0x27f623687d493f7 0x10e2399c79f0e65) (w 0x1e2439b49ff9252 0x28064b484388e6f 0xc62501c3010c51 0x1fa417182290602)))) (q (q (q (w 0x1f5431f863b0fc2 0x95c36986590dea 0xa9c3de87b5046a 0x1ee400e801b053e) (w 0x1b4e32f87b10bfa 0x2442502c9eb0a2d 0xbdc4f84a078f2a 0x18ec3f087e90b96)) (q (w 0x28436987d50c7e 0x172e3f285fd0f72 0x1f544c88a030fd1 0x198c3ce8447097e) (w 0x1ef411a82570da2 0x28400e801b053e 0x1ec422f85fd0f72 0x25e428c46d38cbe))) (q (q (w 0x19743a8897993ea 0x8d412b89f18dae 0x1b4c4e986150f7a 0x7c00e801b08be) (w 0x1ee432f87b10142 0x16e44a246d38bfa 0x6c4d2825693eb 0xa7c3de8235003a)) (q (w 0x28264fe8614934b 0x6c17189f104b5 0x2694504801f003a 0x7c00e8978934b) (w 0x1b4c4d287cc92f3 0x197c3d885fd0f72 0x1f922e5c7e50b96 0x25ec3c746d392be))))) (q (q (q (q (w 0x1fa448889a112bf 0x1f5431f863b0fc2 0x9e417b81990fb2 0xa343de87b504ee) (w 0x268613f80a10502 0x18a44d2c95f0c2d 0x1f944d086d293e3 0x27f43d846d38b96)) (q (w 0x268613f86150cbe 0x12fc3f482630c51 0x274c22389910f7a 0x25e43a586630f3a) (w 0x1ec44fe827f0faa 0x98e05089a10cbe 0x1cb413189b70f99 0x25e43e487510cba))) (q (q (w 0x172c36989a10bf6 0x1d4428a42638fca 0x14b22e5c72d0cba 0xc04313465d8302) (w 0x1d462b887dc8da7 0x1892389c7790e25 0xdc422449798b26 0x26862f989589323)) (q (w 0x17e24dbc46b09e5 0x1d8c3bd855308fe 0x11fe30e878f0cc6 0x23123b1c3d506a9) (w 0x228a4e9c45b08d2 0x274e4e988a708ae 0xbc24fec1990381 0xd52178c2f3009a)))) (q (q (q (w 0x1c62179c3350792 0x25f428947198f16 0x19ec3a2876c9413 0x108a505c0590b6a) (w 0x28361a385111306 0x1444507c9030e9d 0x284e04682549423 0x109250ac2e30c35)) (q (w 0x185a50bc799130e 0xd8c21c4a198ae2 0x192632586489437 0x192e32c8791121d) (w 0x144232cc9850a21 0x2342124a1d868e 0x13c2510c409143f 0x199c0234a23897e))) (q (q (w 0x2896167831a8ccf 0x9524dac08d1369 0x8d41354a278112 0x28ae052843c9453) (w 0x1620f2c1e50631 0x1e343264925924a 0x13e42b685108c9b 0x28be11e85f8945b)) (q (w 0x1a22518c5710c31 0x1442344c6dd0f3e 0x15ce27c85730692 0x9aa36ec18b0a45) (w 0x28d60528a3385f2 0x28de19e835b0701 0x148251cc3450a21 0x24043a74a3b8b4e))))))) (q (q (q (q (q (q (w 0x28f60d185ce9203 0x147a51fc9011461 0x1d2c2894a418b4e 0x198633086f89487) (w 0x1be650e83471309 0x144a522c3b30935 0x66c2974a4789f2 0x292e20484249493)) (q (w 0x1892526c5930c5d 0x1ccc3684a4f8b2e 0x294e204842294a3 0x173a52ac5930bd5) (w 0x294412a4a578452 0x2966052843a94a3 0x96a52dc17112e5 0x27fc5254a5d82e2))) (q (q (w 0x10e4494842293ff 0x297e2048363068e 0x298639a87930ef9 0x1dec2fc4a2f945e) (w 0x298e11a877b8cc6 0x299627b818d0a41 0x198e331879d1405 0x5c4129897d12b1)) (q (w 0x29a63c4875a94cf 0x1e243704a6b8f46 0x26664cc877c8dc3 0x1c9a536c08d04ad) (w 0x5c44ab4a6f92b6 0x29ce11a825294e3 0x189253ac17104a5 0x29e630b8a7792be)))) (q (q (q (w 0x158253dc95f0c35 0x1e7c3b84a7d8b86 0x17343cec79d14ff 0x1e6c36d82529503) (w 0x1e3a541c61b02e2 0xb6430d4a8592b6 0x2a262bc861e950f 0x1b5453a4a8b893a)) (q (w 0x1e5430d465b8cb6 0x2a3e4f48252951b 0x2912548c9490aa9 0x185a549c01101fe) (w 0x164c2f64a958ade 0x1de43ae851e952f 0xd8c21c87390ebb 0x19de33b80589533))) (q (q (w 0x2a6e135894104d1 0x291a54eca010c49 0xd8c4ef4a9f8ada 0x2a8e17e86269543) (w 0x1cbe397897f04a9 0x10e23bbc7790eed 0x164c313497f86b2 0x2a9e01881a6954b)) (q (w 0x1ce2554c1970a59 0xd1c2154aab9276 0x2abe2c98562955b 0x287627b85791439) (w 0x1732558c5bd0c5d 0x1dc5224ab38af2 0x1bec3734a458022 0x1e54370826a8dcf))))) (q (q (q (q (w 0x2ade227890c956b 0x2ad2388c7890e21 0x2ae611a8a150502 0x1d743d24abb8602) (w 0x2af6144826a8ebb 0x1caa3a7c7890e9d 0x240e1a384231206 0x1caa55fc63b1561)) (q (w 0x15e4481472b8f12 0x2b0624e89b09207 0x1872561c2290ba9 0x172c2114ac58f2a) (w 0x2b1e11b82528b97 0x2a433c876b0d0d 0x191c31740a980b2 0x17e453084388d0f))) (q (q (w 0x147c4fd851094c3 0x2b2e19a83b29593 0x19ca566c97d04a5 0x266428f46738f16) (w 0x266611b83630bf2 0x2b3e27b84f911cd 0x2b360b88acd14e1 0x8d443b4ad18502)) (q (w 0xc443194ad3846e 0x2b5e1a385ca95ab 0x25b41c04ad982e2 0x1df63be85f892db) (w 0x2b6e11e82f904d1 0x13dc5064add850e 0xf4e1e98402941b 0xc6256fc2d31131)))) (q (q (q (w 0x1d6a570c22905fa 0x1d74313475b92ce 0x244a571c5f512cf 0x66c13e4ae59502) (w 0x8f418282b895cf 0x2bae0cc827495d3 0x162e2c580510b19 0xb2c161811d124d)) (q (w 0x18644d487728b1b 0x13dc2904aed8b9e 0x2bc620888b495df 0x2bb23abca7f0ead) (w 0x7141654a7f8af2 0x2bd62b788ba95e7 0x16257bc1d10585 0x169c3124915922a))) (q (q (w 0x151c22d861495f3 0x14bc0c0826c95f7 0x2bfe2de863695fb 0x2c063c987910c31) (w 0x6ea581c95f0c31 0x6ee13681650302 0x37a582c0a51065 0x2452583c03508de)) (q (w 0x5fa48ac3f70b4a 0x46c04e4b0982be 0x11bc30a4b0b80ea 0x1e343824b0d8a8e) (w 0x193632680068e0b 0x2672587c56f0c31 0x14423c8c7930f22 0x104421c4b118be6)))))) (q (q (q (q (q (w 0x1d143374b138986 0x44c12a466f808e 0x86c10c8268962b 0x2c66175861a962f) (w 0x18ca58dc4d10c65 0x13343194b1d897e 0x19ce3398058963f 0x14a590c1cf0585)) (q (w 0xb12591c5870b12 0x1e4c3b24b25826e 0x2c9e26188b48ecb 0x94c36ac7890da9) (w 0x15762ae84989653 0x1da2595c03501c1 0xd41cb47698ef2 0x2cbe1be85cc965b))) (q (q (w 0xbd2598c79d0c4d 0x4a425e8b3380a2 0x2cde0f98230966b 0x2b2a179c02705e5) (w 0x8c5854acb8792 0x5f6012817c9617 0xd5a0bfc02502fd 0x9c1a84357804e)) (q (w 0xd56013835486a3 0x254a04fc023013d 0x8c04e41dd83ba 0x26e011809a813b) (w 0x1d8a1a9c02706a5 0x7d45844763804e 0x24600d809092a7 0xca1fcc06107f1)))) (q (q (q (w 0x1841fb40338032 0xd2e00f834a87ef 0xda21b5c02f06d5 0xb40c84369805e) (w 0x64e01681928323 0x24a0bac01d02e9 0x1740a240938036 0x8ae02f822a828b)) (q (w 0x2c32583c2a7160d 0x16544fc4b09854e 0x24260168908961b 0x2b224a0c02b1281) (w 0xa144aa4ac989ee 0x1946328800692ab 0x1a329c653000d 0x19b402340078caa))) (q (q (w 0x19ae33580468cab 0x162023c671008d 0x19ec02c466d8cf2 0x1ce33f807280b3) (w 0x45a338c697022d 0x1b0c0f841178d32 0x19e6367824683e3 0x91a33dc6cb048d)) (q (w 0x1bf419842478d9a 0x1a5e38083308cff 0xcc234cc6ff0661 0x1c9420d43318e06) (w 0x1b0e3c085f88837 0x17e2365c77f0bf1 0x1e142fc46cd8f06 0x7c63bc81f08bf3))))) (q (q (q (q (w 0x1cea198c7790661 0x1d2433846cf8e92 0x1a3e37d868e8ce3 0x1ca377c6fb0ddd) (w 0x1bec08b40738df6 0x1bee3cf873e822f 0x1baa33fc79f0cfd 0x1e4c3a046eb8f26)) (q (w 0x1a663c986988dfb 0x1a5a37fc7930ef9 0x1e2436546978f12 0x1ae63c586b88d97) (w 0x1a8a33dc78b0cf5 0x1e3435d46a38f1a 0x1c063c6871a8d77 0x1992123c78d048d))) (q (q (w 0x1e1c34146658f0e 0x1a963c386a48d07 0x19e2328c7870ca1 0x1dac32a46798f0e) (w 0x19b63b5866c8cab 0x162329c7450ca5 0x1bc400340598e8a 0x11e3788046800f)) (q (w 0xce02d80290065 0xda01cc0210071 0x8401d40378042 0x1bc601289528077) (w 0x52381c0210029 0x1f0c00a471b8fa6 0x1cee3db80148e4b 0x5239fc7db0029)))) (q (q (q (w 0x1eec00a47418f66 0x1d263e380148e8b 0x523b5c7df0029 0x1f2c00a47798fce) (w 0x1dfe3e780148efb 0x255a3c0c7e30029 0x271418c478382de 0xa1c0c582690f0b)) (q (w 0x15a23c3c23d05f2 0xce23c4c56103f2 0xa1c18c478b875e 0xa3453a478d85f2) (w 0x5c44ae4793846e 0x15843c485908f3f 0x1f7e4f186188fa7 0x254e16c85790f3e))) (q (q (w 0x9da53ac1f30ac5 0x29443f4b398172 0x254c4394b3b906e 0x20b259ec85b113a) (w 0x20a259fc293050e 0x2cfe59f88470512 0x15824a1c94311bd 0x18a25a0c5d70bbe)) (q (w 0x15c44774b43860a 0x13e42884b458af2 0x2d265018876968f 0x2d2e56785710a21) (w 0x154a5a6cb4711e5 0x15c44794b4f8b2a 0x18a25a6cb4d16a3 0x2d265a48b5385fa)))))))) (q (q (q (q (q (q (q (w 0x20b251dc4ff1475 0x15825aac82f1686 0x15c44424b579646 0x2d6e0e8858c96b3) (w 0x2d7617c82d30631 0x23125afc23d04d1 0x2d8647288d10986 0x24123c9c2cf0f25)) (q (w 0x26ec3c94b638d26 0x13dc46349bb85fa 0x2d9e1a4842296cb 0x8dc2fc86db0f25) (w 0x2dae37f87a096d3 0x1e845a94b6d9686 0x2dc62ba81f096df 0x1bfa5b1cb6301d9))) (q (q (w 0x1b443c94b73846e 0x1e1e114878696eb 0x13e444b85bd1131 0xbe44454b7789ee) (w 0x2dee075891a96f3 0xb4411281c716e1 0x8f45b541c782de 0x2dc6183892485a3)) (q (w 0x1ea25bec30504d5 0xfc41bf4b7f8cc2 0x2e0e38c86669703 0x94a5c2c18b1475) (w 0xb5616a816d82da 0x241a5c3c0b304ed 0x111a5c4c189030a 0x114e2298b8b8166)))) (q (q (q (w 0x2e3640f88011249 0x20a25c7c4190ca1 0x103c3244b91811a 0x266c3c94b93881a) (w 0xb5611b82d49337 0x2e5646e859d11c1 0x14aa5cbc5971225 0xd1c4314b998b6e)) (q (w 0x5c428c4b9b8846 0x2e7e0188384973b 0x10ea5d0c4090d95 0x7342b14ba38812) (w 0x27364e68254974b 0x141620685050d95 0x72a5d3c08d1559 0x146235fc0ef0d7e))) (q (q (w 0x21c2134ba9868e 0x2eb628281ca9757 0x26861a389a10845 0x23c25d7c0e30929) (w 0x17c0d54bb189f2 0xd1c21341ab80b6 0x117622e89909767 0x233a4c8c77b1485)) (q (w 0x2844cb4a438812 0x1b7c3d0826b0c52 0x2ed60b081d2932f 0x2ede470859711bd) (w 0x105452583c1084d 0x51407784c9011a 0x1a6c33386930e8e 0x89433989050cae))))) (q (q (q (q (w 0xc6410a83ef0206 0xadc31386290636 0x25ec4c386f50572 0x1b4436c89cb0dd2) (w 0xa3416782fd046e 0x1a6e2d388de8d27 0x1ffc23886930f25 0x2394429881d0faa)) (q (w 0x193e27e864e8d27 0xe023a3c53713a9 0x22c0654bb9868e 0x21bc2cb88709777) (w 0x2efe27c886e977b 0x27b25e0c6d50f3d 0x10e25e1c4c71402 0x131c4df4bc587da))) (q (q (w 0x2f1e27b8a66937f 0x2f26237853b0c29 0x10925e5c93b0d85 0x2e2a5e6c40f010e) (w 0x23c12c4bcf88be 0x78c4b886d097a3 0x21c12c497185aa 0xadc5e086ec97a7)) (q (w 0x2f0611b82d9042a 0x31a5eac69501dd 0x3725ebc6d90d1a 0x169c4754bd98166) (w 0x2f76480861897b7 0x1d0a4b8c23712e1 0x1bb25efc4ab0caa 0x44c15c82550daa)))) (q (q (q (w 0xf144b88bdf0212 0x8dc16c8a870c32 0x1945e0867497c3 0xae431389c3020a) (w 0x1b54374897b04aa 0xb645f087950f1e 0x20743ea87ff046e 0x11c442982fd051a)) (q (w 0x18a233ac8e50d26 0x11dc543469392be 0x25ec3cd82b90c52 0x1e7c36886db0dd2) (w 0x8dc16c88d105fa 0x214c14688530cea 0x160c334467591ca 0xf1c2014bc1920a))) (q (q (w 0x2f8e2c2861897c3 0x8f45be4be585b6 0x1e0e2c2878296fb 0xada5f3c3071209) (w 0x78e16d861903c6 0x289a33ac67510d5 0x19a2513c23705ae 0xb5c58a4be9878a)) (q (w 0x1bac37a4b15846e 0x46c03a809a97d7 0x26e336869e80eb 0x24c208dc1370931) (w 0x46c249469f860a 0xccc1c3835097db 0x2fbe27b86ca870f 0x27525f8c45b1219)))))) (q (q (q (q (q (w 0x102421c4bf38a76 0x2fde16c899c97eb 0x265a5fcc7330e19 0x104c21c4bfb9352) (w 0xd843ae89ec97fb 0x278c12a475d8b62 0x278e4f18a8697ff 0xb643c8c7910f41)) (q (w 0x300e4d486de9803 0x2f4e0b88bd30c9d 0x1e4616c87910c51 0x512602c6d504a9) (w 0xd6c5fe409b8136 0x301e205842297fb 0xd425fccbf906fd 0x1482604c3350792))) (q (q (w 0x2d7a281c503030a 0x8640d44c0b8316 0x28f44ab4c0d841e 0x186251ec9db0af2) (w 0x186a2c0c2db0b02 0x17cc21c4c0f85ba 0x11544864c118a3e 0x8dc16b8bd09827)) (q (w 0x3056023872297a3 0x13fc37f4c1787ee 0x306e2cb86269833 0x3076017802b0879) (w 0x28b20d5c1710355 0x16943134c1f868e 0x17c2e94c21860e 0x24cc3614c2380c2)))) (q (q (q (w 0x309e27c86ca984b 0x2a7a614c981084d 0xcdc1ba4a9f82e2 0x132633e84c89857) (w 0x2ee233ec08d1765 0xa3c5094bb38062 0x30b611183189427 0x1e6a617c9870d99)) (q (w 0x1bec2424c318dde 0x15443134c338f1e 0xab459e4551856e 0x141c4964b3d91ea) (w 0x1ea4610492d8a0a 0xae433486ef120a 0x160423b84a3094a 0x131416c8237150e))) (q (q (w 0x2cf61468b3c986b 0x1ec261bc4c71199 0x64131896f17ae 0x17ec45e40198036) (w 0x1bb43d1855084c7 0x270c10a89048aa3 0x1ba44bd82b70c4e 0x25c4334879f0da2)) (q (w 0x2a1c30c84a70952 0x2eb24b7c2d9046e 0x19dc02c86510d82 0x270c0b38087042a) (w 0x95416a82b70c4e 0x1b54374897b12ba 0x8dc4b787950f1e 0x2014131828d05b2))))) (q (q (q (q (w 0x59e17e88230fc2 0x2f7a16ac7370879 0xae42bf896f8212 0x2a1c30c8581186a) (w 0xb6411b89a90dd6 0x2eb65e9890492e3 0x1e3a5e9c28d12a5 0x2f4c0b3498d931a)) (q (w 0xd7c54e4167967a 0x77c0e54a9d8b46 0xa3c0494b3d82aa 0x9640328105186b) (w 0x1a143608b3d12ba 0xadc15c866d00b2 0x1e543c786d50dd2 0x189c4e1859717ee))) (q (q (w 0x1e444b887a11842 0x1ed440682d9046e 0x193c36547918fde 0x2f4404380ef0816) (w 0x1a543608b3d04b2 0xae43368059120a 0x1e3c36a86e9056e 0x270c2cb8bf70f2a)) (q (w 0x1e446008c210c4e 0x1ed440682d9046e 0x59c42c82fd0fde 0x1ed620584868f23) (w 0x14b24b8c4c50c49 0x13144f64bd18b6e 0x248e27f89229803 0x160c2c2833d1235)))) (q (q (q (w 0x17d411c85130a2a 0x96c129808900fe 0xb8c14786d50e9e 0x1fc11d82549873) (w 0x66414e81be9877 0x9ac10b826c987b 0x31061f58904987f 0x127c12a89810849)) (q (w 0x1d5c2e7498185b2 0x15e410b820d13b6 0x79c33447578b3a 0x18643ab8c41022a) (w 0x25ec3cb86270c2e 0xdf4288874b1266 0x15e42e685cf07ea 0x79e017859d09ee))) (q (q (w 0x287440b844d0889 0x207440c87750e9e 0x19a4620437d9846 0xd1408a87571883) (w 0x185c30c862703d6 0x25ec4ab851113ca 0x1dcc3b8874f1352 0x167427b85790eea)) (q (w 0xc5430c4771805e 0x24cc4bd87970c4e 0x173c0f389e50e96 0xdf42ce85790ee2) (w 0xd8c1ac859d097e 0x1ddc597851083cf 0x18943d187a50e9e 0x167427b857903ce))))))) (q (q (q (q (q (q (w 0x1a9c487817483cf 0x54c1e081150cde 0x185c30c8c2303d6 0x14444f289db147a) (w 0x29a44d4877712ae 0x1e8c3d087a50e9e 0xdf62ce84f70af2 0x1dc61f583bb07ed)) (q (w 0x1e5c30b83bd07ed 0x1c7c3b885111266 0x15e461185cd0ce6 0xbc313875709ee) (w 0xdf431283eb03ce 0xbc62047718b3a 0x2cbe14c8274947b 0x9941258811101e))) (q (q (w 0x103c132c6cb104a 0xbdc382864d0696 0xd2e1e0818102a6 0x1c1c1b4843704c9) (w 0x4540f58a3d0696 0x186419281810782 0x14444f289db0c2e 0x1d3c53489a912ae)) (q (w 0xfac3b887750ee6 0x13dc2bc802f03ce 0x189c3ab82f70c4a 0x173a0f3c59d06fa) (w 0x26a43ba8619062a 0x79c28f875914d2 0x13dc2ce837d0c4e 0x8e437f41e78af2)))) (q (q (q (w 0xba45f1426589fa 0xd2e0b58918864b 0xb8c147825b1876 0x13f411c86ca86fb) (w 0x4a41e58052886f 0x1442382c4950936 0x4c427a4707984a 0x94a3b8c4eb0eaf)) (q (w 0x1b5428989198bea 0xef460b4a3d8e9e 0x186430b82e705ca 0x295c3a68772877b) (w 0x13e42cb851117c7 0x8d455a890e982f 0x5c451e4ab58602 0x722611c2e3051a))) (q (q (w 0x13b20acc21102b2 0xb4c3c342118256 0x8d41718acc984b 0xb140fb82ca9883) (w 0x24be49786de9887 0x187a622c6ff0dbd 0x10443654c47893a 0x312e3a785109893)) (q (w 0x100427a4c4d8f2a 0x31461998378989f 0x109a629c401072d 0x3156204808d0e5e) (w 0x241a62bc0f70931 0xe6262cc36506ce 0xc5c1374c5b8a82 0x1a3c37381a90192))))) (q (q (q (q (w 0x28ac39c873d0d6a 0x62c05283630062 0x31765558522862f 0x1342c74c5f887a) (w 0x5cc523458f809e 0x1614172861e948f 0x29644948a1e98c3 0x287e3bd878e9253)) (q (w 0x318e1a483411235 0x2f1c3e34c65811e 0x150c2a0873f0e76 0x3400580090a6a) (w 0x31a65c4852298cf 0x1cea635c5bd0c61 0x130c5014c6d82e2 0x28f437b831898df))) (q (q (w 0x2962638c1710452 0x2946204808d14a2 0x1cfa639c34718a9 0x1b3c5154c7583ce) (w 0x8a43c64c778d9a 0x196e32d86f698f3 0x18625ebcbd704ad 0x1f7c12a4c7b8f2a)) (q (w 0x31f61718c548fbf 0x31fe27d84fd1235 0x1254640c1331391 0xa3c3a04c838996) (w 0x31d663a8780990b 0x2f66011802117b1 0x1cea643cc230e75 0x14d42a1873f14b6)))) (q (q (q (w 0x296e006800b0012 0x256412b85f31851 0x70a614c171068e 0x12c01080250462) (w 0x13ec27e86489913 0x8741f88a969917 0x6a41c285210ad6 0x1ad4389893b0a22)) (q (w 0x2d7c36f86e30e9a 0x14ba0d4c4f70316 0x1a840ba4a97833a 0x142421146a19726) (w 0x1d1a284c7290dfe 0x142430b4c8d8b6e 0xc0413445099352 0x32461698618991f))) (q (q (w 0x175610e83f10ba9 0x173a54ec4c71539 0x292a649c223162e 0x292a64ac1150222) (w 0x325418d810f0216 0xc7c0868318992f 0xc7e0468980821b 0xb2a4c0c3631455)) (q (w 0x3f424a4c998abe 0x327626d84929937 0x326607e8c990935 0xe8a18fc40b063d) (w 0x1b2c5624c9f864e 0x328e25386169943 0x1f3c3a08c730f8d 0x2422b846d08d2)))))) (q (q (q (q (q (w 0xe62639c00d0016 0x9c010840108aa 0x329e2d68672994b 0x9b2654c19d0a65) (w 0x31d2344c0c70d12 0x2c00485410a76 0x15046524c75801a 0x2ab43a48a890fc6)) (q (w 0x1e54006800b0012 0x95436c86d5130e 0x1efc11a8281011a 0x320c38d4ca585c6) (w 0x1f2c652849d093e 0x2c00484570bf6 0x18ec277471b801a 0xc0424e81410fd6))) (q (q (w 0x1a341358a21018a 0x1b4436c8917130e 0x31cc5288255097e 0x17ec3e582e3011a) (w 0x1f3c05282350502 0x2882062c7bf0e36 0x285238dc08d0e5e 0x95436a872f8f2a)) (q (w 0x31606287d694a3 0x1de2641c2f50589 0x340058009018a 0x32964e184c8818b) (w 0xd043284cab8c52 0x9c0118432995b 0x37409680e0995f 0x31b2658c0230042)))) (q (q (q (w 0x1f9c4f48253054e 0xa04006800b0012 0x127417187bf046a 0x3143d98cb1195e) (w 0x27a606287b308ca 0x4e417c82c50e49 0x24050813304d6 0x8d4140800d0016)) (q (w 0xbe45124c6d8f7e 0xd7c21c4a258502 0x18f4317435f898e 0x2c0048778995f) (w 0xb8c18c4cb3801a 0x9a437086f7196b 0xa0417f821f030e 0xa9c39d87bf046a))) (q (q (w 0x1ecc659846d1962 0x340058009018a 0x130c3498a14830f 0x68c65a4693893e) (w 0x19841298269196f 0x1e8c3d486d50dc2 0xb8c18082350502 0x26a448885b49973)) (q (w 0xc6c37b86f50a0a 0x29c06c864d0282 0x8400b826b18da 0xb8c11a82810046) (w 0x1643b689050c4e 0x1eb41808cb91386 0x1efc0c581830f5e 0x1ecc65882a70e76))))) (q (q (q (q (w 0x340058009018a 0x272c5d686fe8307 0x1eb417180170dbe 0x60c13445058f5e) (w 0xbd465c89c30a0a 0x92402580490602 0x10243df82350502 0xa9c39d89e90f96)) (q (w 0x1ecc659846d1962 0x340058009018a 0xb8c32d4183830e 0x2ae424e84ee830f) (w 0x50406c80a10276 0x8c01081870636 0x1cec3df82350502 0x1ecc2368cb1054e))) (q (q (w 0x340058009018a 0x32cc0c187eb0c76 0x2c94319418785c6 0x2417b82f90e4a) (w 0x61c3df800d0016 0x924025804905ea 0x32cc0c187eb0c76 0x60e35581928093)) (q (w 0x840a580b101b1 0x3143d984590046 0x3400580490efe 0xfac28f40498012) (w 0x12602487d6818b 0x94a0c3c1df1235 0x5b20f2c2df03ca 0x17f43dd416d85be)))) (q (q (q (w 0x127c21240498092 0x127c30d45058816 0x1c961a084228cb7 0x12741f881411445) (w 0x294c5cf80c91746 0x1ca4389868d0d9e 0xc436f86e30dca 0x1db60528ba28193)) (q (w 0xfe23dfc0631235 0xe144f4c38107be 0x90420786fe870b 0x2402487789447) (w 0xc62024c00d0016 0x54c1294ab98416 0x85c55c4bad82b6 0x31b60cf827c9573))) (q (q (w 0x32c6050843d0f9d 0x186465dc9a90de9 0x18da65fc319197b 0x11644e44cc1861a) (w 0x175c3194cc38166 0x102421e4cc58c6e 0x2cc22c8448998f 0x241ac83630efe)) (q (w 0x3326024800d0016 0x9461ec53d1879 0x1f1a665c0490042 0x150c2a38781143a) (w 0x2c665873f0e9a 0x2e8a666c00d0012 0x2cc6424b1d963a 0x2400685fd0e8a))))))))) (q (q (q (q (q (q (q (q (w 0x12413f82770016 0x2c7431c8c88999f 0x9dc0508ccf0f9e 0xe5258ec27f0092) (w 0xd641b1874908d2 0x2c004843d0fae 0x10240138021001a 0xa3c05787b29913)) (q (w 0x342fe87450092 0x9fc13b800b0012 0x35a667c0490fce 0x6fc139c273025e) (w 0xa3c3db87b3199a 0x840128ccf051a 0x17f43a280490046 0x24006827f0fce))) (q (q (w 0xd8c62f4ccd8016 0x2cc0c087cf0812 0x12413b82750142 0x150c1184ccf89ee) (w 0x8401281b9037e 0xc4402440258096 0x6e62a387488097 0x1cfc0258b1d199e)) (q (w 0xa3c3db87b31996 0x1f9c2fe8745051a 0x2c004800d04fe 0x1f8a025cccd0e6a) (w 0x1cfc64489db0a86 0x1f3c14687b71996 0x9d405080b30302 0x17f43a2804904ee)))) (q (q (q (w 0x2c004800d04fe 0x1edc139802493b7 0x1240118021051a 0x3413f85fd0e8a) (w 0x2f62012c00b0012 0x944ed427388be 0x33343ac87350fce 0x1d14642804b0fd6)) (q (w 0x2c00487e70bfa 0x9cc0244025801a 0x1df42fd87788097 0x2c004802504e7) (w 0x130c3144025801a 0x2c762fd8cb293b7 0xc345ecc4d50c65 0x28740dc4c858092))) (q (q (w 0x1e54665874f0e7e 0x1e044a989110f6e 0x8dc639861518ce 0xb8c31d8c850f86) (w 0x2400685fd0e8a 0x332c64341b98016 0x24443ed87950f87 0x2c00481e70af2)) (q (w 0x33246584c85801a 0x2343d9804b01ba 0x1cfc3998987084e 0x14d43a587530bee) (w 0x32143f18a5b18ce 0xb8c01180210c2a 0x2400685fd0e8a 0xdfa011c3470016))))) (q (q (q (q (w 0x1c8c1ad804b87f2 0x129c254804706fa 0xd7c50a8911064a 0x1ccc38986db0f2a) (w 0x1c9c39687310e56 0x1d043e7808d084e 0x31cc23684570bee 0x1eb400b83470046)) (q (w 0x17f43a282e30f5e 0x1fac0058009001a 0x2c743e587d70372 0x31d430a4023804a) (w 0x24011874908d2 0x6e43f5800d0016 0x9458e87cb0fae 0x18fc64287808047))) (q (q (w 0x940dc87eb0046 0x17f43a28b1d0f96 0x1f5c0058009001a 0x6e61f183f88047) (w 0x70a1adc4c30875 0x6040df437d8bca 0x1cfe20087d68bcb 0x2c00480230ef1)) (q (w 0x8e43244023801a 0x1eb63d680170476 0x1f2e19e84fb0a29 0x25623e7c5a70c4d) (w 0x1fae0b88c290bea 0x27b21adc41106b5 0x22412d4a5b898e 0x2ec13e408985d6)))) (q (q (q (w 0xd043d68666963b 0x319e14c87788f5b 0x31ce16782371599 0x1eea63ac4e30929) (w 0x100462d47bb98ce 0x15e43a487e318cf 0x1b5c4998a7112b2 0x2430682e304b6)) (q (w 0x9c010800d0016 0x2eca642c17109ee 0xa7c3bc4bb386c6 0x1d040468c84990f) (w 0x1f9c14c829f0e8a 0x1cec01180250092 0x9cc006800b0012 0x1f5c006800b0012))) (q (q (w 0x1d0626c844684e7 0x1d1616f817304b5 0x9cc642c29d0ef1 0x124006800b0012) (w 0x321401142738046 0x3400580090092 0x1eb23dbc7b7190b 0xb8421387ad8692)) (q (w 0x272c12b825b0bee 0x32263d780170e52 0x841b8845b0729 0x1972658c53b004e) (w 0x8a42e981a50b26 0x5c413987db004a 0x69439f87e2834b 0x9c010839907e2)))))) (q (q (q (q (q (w 0x14ec64487730d62 0x2400583470e92 0x2f40d082ab001a 0x9cc3ed80230492) (w 0x23401287b702e2 0x197423487d68cbb 0x2c00483470e92 0x2f40d082ab001a)) (q (w 0x19763db80230492 0x32c44998c290f8d 0x102412b877f0dae 0x3400580090bee) (w 0x26143f5473f82e2 0x1974213477f868e 0x2f40d082ab0e7e 0x2343db80230492))) (q (q (w 0x197601282730fb6 0x17d417087ad0a29 0x24cc36d825704b6 0x5c432e872d0e62) (w 0x943d780170f6e 0x6943c04017811a 0x14ec1cc83f10802 0x1dfc3eb874908d2)) (q (w 0x321439d82ab0e7e 0x1d1436b87770d6a 0x340058009002e 0x8c01280270042) (w 0x92405e82730fb6 0x17ec1554017811a 0x9629c89d88043 0x1f8c3b585b70042)))) (q (q (q (w 0x2c00485790ae2 0x1f9a010c049001a 0x3400580090f86 0x9cc3ed82490042) (w 0x1e5448740278046 0x1f6c0118021004e 0x1df405e824904e6 0x24006800b002e)) (q (w 0x16141728618802f 0x12400b87ba8043 0x3400580090046 0xc44f48b9e802f) (w 0x1eca0d2c721004f 0x240118017190e 0x26024800d0016 0x1852005c9e312b9))) (q (q (w 0x9da006c29d0a86 0x2343bf40178176 0x10f41f5843a8047 0xd241a0834a8093) (w 0x9ce171861e84af 0x74a155c5bd0a65 0x130c31241d383ea 0xb861418c4083eb)) (q (w 0xb1e094811f058d 0x14a30fc009124d 0x2459140538012 0x1636004858c8cbb) (w 0x2d5a00ac0090029 0x245ad46b58012 0x2600487048e77 0x1c164638c0b1121))))) (q (q (q (q (w 0x217c438878710c1 0x20ea39fc84510da 0x9a4135818b014a 0xa0413447498e0a) (w 0x24623bec2350ed7 0x66c00a47818a16 0x1eb6296852b06de 0x1ebe00f801d0a31)) (q (w 0x189c4e1820f1209 0x1ede2c18a388f67 0x1eee200846109d5 0x1d3c36a89190a29) (w 0x12140848b628f87 0x90c37f448b8916 0x1a54328864f01da 0x86c3368677120a))) (q (q (w 0x18a41f48065020a 0x1f1e37e84850f6a 0x14a3ebc417171d 0x30423edc3d90252) (w 0x31a23f1c95b0e66 0x16c42f98413082a 0x256c39987e30872 0x15fc16e86668fc7)) (q (w 0x14a3f3c6170c36 0x159a177c2ed05de 0x2fac15b492783a2 0x1e3617c823d0f1a) (w 0x22624c2c19f04f1 0x278e43b889f170a 0x1e4a4f4c56d0aa5 0xe62504c1711412)))) (q (q (q (w 0x14aa51cc39718a2 0x2dac4ed4b238b26 0x1b7c4984b578822 0x1d3439a4b5b8dfe) (w 0xd8c1a384390a22 0x24cc3cb890e96c7 0x2e3e07f8498970b 0x147a5cfccbb0635)) (q (w 0x127c30b4beb94d2 0x28462bc8a109817 0xb22608c5710a25 0x6cc13b4c2981fe) (w 0x7a418c41b384fa 0x27ce04689f29883 0x1be2634c29118a9 0xebc2494c85811a))) (q (q (w 0x32261808930990f 0x32c61f083ef0b99 0x26fa659c2e50631 0x2f124dfc73312f6) (w 0x23412d4bc587de 0x169418486269993 0x243c61187949997 0x8d44978c889847)) (q (w 0x3336144808d05c6 0x1582552c2f71549 0x121430b839b0ad6 0x129c1a18422999f) (w 0x3346254861a8687 0x130c50d4cd385ce 0x8d412a4cd58822 0x1e844d4891099af))))))) (q (q (q (q (q (q (w 0x336e23a855299b3 0x295a66ec33706ed 0x1482598c5971662 0xc0427b818b0eb6) (w 0x15f62be866699bf 0x314662d8c51072d 0xd52670c53b0a55 0x29ec3134ce38666)) (q (w 0x108a673c2cd19cb 0x267c1364b119622 0x33a637f8734933f 0x144a675c01306e9) (w 0x9b2676c4fd02a6 0x151c1cc426d846a 0xc84106822a99df 0x15e4170420d8636))) (q (q (w 0x1ca43a68b1099e3 0x33ce20489029623 0x1df267ac2e30fbd 0xb6430c4cf78602) (w 0x23fe1ba88fe99f3 0x31e24aac9551405 0xa1412a4c7985a6 0xb643ef4cfb811a)) (q (w 0x2cc14b827899fb 0x3406186827499ff 0x94c12d823b0125 0x34163948a529a07) (w 0xb8c539c28114e5 0x2d7e1828b5e9a0f 0x23aa347c68f0e61 0x22f2684c85b0332)))) (q (q (q (w 0x17ec426888f17a6 0x57e0af81d29a17 0x5b20e9c4ff1481 0xa34639416d851a) (w 0x27a627c89e89483 0x2ad25c6c7d91719 0x8dc18f4ab58502 0x2e260168b88863f)) (q (w 0x1e42639c6210ce9 0xbc62c47918492 0xc5e143831698b3 0x31c212bc01d04ad) (w 0x15d45234c71851a 0x2d2e2a78b4a948f 0x305a644c2891911 0x6840b34c178ada))) (q (q (w 0x23242dc88ca82cf 0x2202686c5710af2 0x343e46284470176 0x2b32688c0bb088d) (w 0x213c1718579051a 0x18ec3174d139196 0x134409c84469a2b 0x345e31d8b1b08ae)) (q (w 0x29be28f8a6f14a5 0x286a497c92f1261 0x5840cf4bf997f2 0xbd268cc29d0596) (w 0x34760e78d1b824a 0x124c08f83d50979 0x101a68fc2f30936 0xf4425e4d21878e))))) (q (q (q (q (w 0x348424d8493023e 0x10340b5891c9a47 0x349e099849a9a4b 0x127c4684d29888e) (w 0x277c46e4d2b916e 0x34b627b851093bf 0x185c3ca8a6913bd 0x21b450e88629a5f)) (q (w 0x21c2698c87110ca 0x34ce30b8579142a 0x277a69ac1390c6d 0x11141ac8d350b26) (w 0x34cc3ca8a69088e 0x277e2fd85fd1a56 0x29ca699c1390c65 0x1b5417182810376))) (q (q (w 0x15e444d41bb8dc2 0x2a1c0dd87949a6f 0x6ee69b8ad31a1e 0x34bc0dd857910e1) (w 0x12f4165804d0462 0x12541d6855f093a 0x2c409985bf006e 0x17f42c9862d0176)) (q (w 0x181c0508359086a 0x348c6948cdd0732 0x34cc4ef8d1f0c06 0x6ee2fd8445088e) (w 0x34d24efc04d0979 0x1cfa0ddc4470376 0x211a39fc86105a6 0x2122687c281051a)))) (q (q (q (w 0x33c443b4d2982e2 0x33c644d8849112e 0x28ca697ca1f0c2d 0x24340dd4d398502) (w 0x34f61e583b29a77 0x34fe430823d10bd 0x3506033820b18b1 0xe6c23e849b10d1)) (q (w 0x1bb44a6861d0572 0x1dec36587690f1e 0x217c11e82d30d86 0xc3c09a831110c2) (w 0x16ec567886f0ae2 0x164c17b85fd13ea 0x1504234839088fb 0x35162048a0c9a87))) (q (q (w 0xd1c6a3c3631591 0x7cc0db822e9a93 0x15ac43785f10ace 0xcec17985111696) (w 0x100430a8391072e 0xd8c43184690a82 0x1d3c534851f06b2 0x21c4312863f0f46)) (q (w 0x13dc2c985fb03ce 0x21d26a5c5fd10da 0x17f46a58d4d89aa 0x16dc4384d4b897e) (w 0x185c50c857910de 0x127c26788689a9f 0x1e844d48d4f1aa3 0x352c26a88750c4a)))))) (q (q (q (q (q (w 0x17ec2fe88650b26 0x354430b4d4b897e 0x219452787a11352 0x17f42bc84bf0bf6) (w 0x1c0439283a49a9f 0xe6c3e98905076a 0x1894242821b0b46 0x1cac4bd86fb0c52)) (q (w 0x127c30b87950f1e 0x353c43784cf10d2 0x203c3f888710af2 0x12fc2fd88650812) (w 0x282a6a7c5fd1a96 0x1894242821b07d2 0xfa64bd86fb0c52 0x158c16281f31769))) (q (q (w 0x196c2b582cd0bd2 0x153c1f4878f0c2e 0x10e21f4c49f0b8e 0x21bc50c87950e6e) (w 0x127c09e813707d2 0x102440787f110d2 0x17f425f85fb10ca 0x14b42958359099e)) (q (w 0x146c6a7863f0a6a 0xd8c5fc43e99a96 0xfc42008863068e 0x2d8c4314a0b8812) (w 0x17bc2f685410ad6 0x337a5b1c4f70812 0x26a46484bf98b4e 0x35464af8b529a9f)))) (q (q (q (w 0x35564308d539922 0x1f6c15a82c510c1 0x1bec27a8629090e 0x218c3c7846912f6) (w 0x127c52f86171a5e 0x4c4267813710d2 0x7fc2b584f70812 0x21c431f8a0b16c6)) (q (w 0x352c1f4886d03ce 0x17f42fd8865097e 0x219450585e7027a 0x79c438863f0bf6) (w 0x352c2fe83e910da 0x12743ab42b5897e 0x18242a0886314be 0x21c431f8a0b056a))) (q (q (w 0x21941f4886d03ce 0xad625f85fd0bf6 0x35321f4c39b0ad1 0x2b2215ac5fd056a) (w 0xacc0e447578b4e 0xace2aa862702ba 0x90c505c7250c99 0x10243dc87f1048a)) (q (w 0x21940338a4a96c7 0x144a6a5c5fb0bfa 0x1d3c6a5824702ae 0x28643ca872b16c6) (w 0x13e42b884091a5e 0x2d8e2fe85fb10ca 0x2d8c120823f1415 0x102469787b90fe2))))) (q (q (q (q (w 0x13e42b885fb10ca 0x17f450c87950e56 0x16bc40787f1120a 0xad431788750b5a) (w 0x11a42754a0b8bfa 0xcdc1d9837507fa 0x127424f88690926 0x21b429a852b1416)) (q (w 0x21942cb85a710e2 0x21d443784350bf6 0x2d8e2fe82b50c5e 0xabc6a5c0fd10c1) (w 0x1da436587971462 0x1024313894d0ece 0x125427c862f10ea 0x127c43484930736))) (q (q (w 0xad42fe85fb10ca 0x2d8e2a78b63093a 0x76c0294a0b9416 0x1aec25884af0566) (w 0x84c43489050926 0x155426384c30736 0x282c3128627129a 0x286469787970ed2)) (q (w 0x102440787f116c6 0x18bc43a85fb10ca 0x17f42b884f9056a 0x199c35c81c88567) (w 0x8540ae82b103c2 0x124c1cd8557129a 0x129c24f84a910d2 0x1d9430b8a31093a)))) (q (q (q (w 0x1e8c3d086cb1352 0x1ee427c85710566 0x17ec4328409101e 0x72a0f0c5fd056a) (w 0x24d443242b382ba 0x155e3a785fb0bfa 0x131c1de83150ba1 0x2fcc4338627149e)) (q (w 0x1dcc60f8a3110c6 0x1d943a787970f4a 0x17ec43287670ed2 0x165c2b8880f0f72) (w 0x124c43443158bfa 0x17ec432849d093e 0x276442f43bd8bfa 0x189c52b88450602))) (q (q (w 0x180c2fe85970ae2 0x24d40f0886a926b 0x307c4318bf310ce 0x1e3c3bb897b1266) (w 0xe6c1de8a190f2e 0x21942cb8315129a 0x21aa18ac5fd0bf6 0x282e31789358c76)) (q (w 0x17f418a8b6390ea 0x21a42658866862b 0x2844435849f056a 0x13e42fd8865068e) (w 0xad44354d4d8bfa 0x35344318bf310ce 0x219a18ac3150bfa 0x21ac2fe8d17056a)))))))) (q (q (q (q (q (q (q (w 0x21b40f388751a9b 0x21d450583150bfa 0x17f418a886d03ce 0x282e22d8d3a862b) (w 0x170269dc5fd10d5 0x355e2a783150b8e 0x12526acc39b1299 0x127c4348d5b826a)) (q (w 0x17f42fd8865093a 0xc441878d3e9abb 0x10246ae8d2f0bfa 0x345c31d88670c66) (w 0x17ec4328d3b1aae 0x355e2fe857109f2 0x17046ab85fd1a99 0xc562a785c7062a))) (q (q (w 0x17f415a84d310cd 0x355e53b8a18856b 0xad62fe82b510d5 0x1112564c3471591) (w 0x3ec03c4d5f88ae 0x358e0cb81be9ac3 0x21a46b2c72b180d 0xecc50c849b0f2a)) (q (w 0x13cc27783ff093a 0x1114099812d06e6 0xad42a78457088e 0x18fc2fd8865068e) (w 0x359e2fe831510e2 0x35a624f84c31aad 0x12744a689491431 0x35ae24d84950736)))) (q (q (q (w 0x2a8c6b6c95f1921 0x3f46b8c8611adf 0x164c6b488691ad6 0x15c46b3886703c2) (w 0x17ec43282b510ea 0x17f418a88710c7e 0x359e2fe886310d6 0x25341cd83bd0c2d)) (q (w 0x1d2c49989470f2e 0x359c43685a70a22 0x17ec4328863068e 0x17f443a857109f2) (w 0x18fc4ca4947856a 0x116c223812d10d6 0xad42fe831510e2 0x4ac6b54995928e))) (q (q (w 0x13cc2c98d6910d2 0x18fc200846903c2 0x251c15a85fb10ca 0x2654433831510e2) (w 0x17f443585fd10ea 0x126c22d8cdc83c3 0x219c43484470896 0x4e409a84090816)) (q (w 0x251431985bb08fa 0x78431c85fb10ca 0x35342fe831510e2 0x3b20f0c5fd03c2) (w 0x198c3c7431580de 0x198e0f9822e88fb 0x21c24a3c13b13a1 0x2656436887503ce))))) (q (q (q (q (w 0x29e223ec47d0c2d 0x32446a549d19aba 0x1e8443489a9092a 0x11f4501849d093e) (w 0x17f415a85fb10ca 0x3ec573801494f3 0x12541d781331a97 0x127424f83bd10d2)) (q (w 0x78443785fb10ca 0x2baa6a6c2b50bfa 0x295c4228d67853a 0x353430b87970eee) (w 0x17f40f3886d0af2 0xad453c885f13a2 0x27462fe85930af2 0x219c5778aab1745))) (q (q (w 0x9d40dd80a10302 0x18ec303860504ee 0x17ec43283110c66 0x6ee2fe886d056a) (w 0x17f44e8893510e9 0x17341ef8908926b 0x1ddc2078aef0a3e 0x1e5c697834114d2)) (q (w 0x27bc11e8a110f2a 0x18cc6ae830f10c2 0x13dc0dd885f126a 0x274443a85bd10da) (w 0x1ee42fd88650b26 0xad40f0886f101e 0x6ee2fe85790b8e 0xad443681e716c5)))) (q (q (q (w 0x27460dd89358bfa 0x7844378abf10d5 0x29e64e885fd056a 0x15e44f882b51ab9) (w 0x17f453c887505ee 0x182430184ea93e3 0xdd422b8c8094f3 0x12542028a790a56)) (q (w 0x125407e8d5494f3 0x219424e849f10d2 0x18dc43a85790bf6 0x17f40dd82b513e2) (w 0x2aae055801493e3 0xd1c50885f31205 0x27c45f98863157f 0x17f42fd886513a2))) (q (q (w 0x25fc2954b638376 0x102467988630a76 0x1e5439b8b6310ce 0x6ec4e889f10c2e) (w 0x17f42bc85fb10ca 0xd2448a8ac28377 0x1ec17b84290c4e 0x1fc407d8079027e)) (q (w 0xad440785fb10ca 0x1e5c3bb87950e56 0x15e430b878f12f6 0x17f4422886b0296) (w 0xe2430384f2922b 0x13404e80d901b6 0x15a42b183ad0b22 0x2c1c48a801502c2)))))) (q (q (q (q (q (w 0xad40f0886f0bf6 0xdbc296837b0b8e 0x21b429d852b0296 0xe262fe886b03ce) (w 0x2456182823d04e1 0x34bc2e78ced1a81 0x21b427b8aef0a3e 0x203c3dc85930b7a)) (q (w 0x219420481e110de 0x1e54534874f0bf6 0x15e430b87970eee 0x21ac15a8d150bfa) (w 0xfc42e6497f8bfa 0x1ddc29583910b26 0xcec2bc86170f2e 0x17f40f3886d0a76))) (q (q (w 0x2184182885e93a3 0x189c17b8c9904fa 0x78443785930a52 0x20aa4f8c2b50bfa) (w 0x2844f880a50712 0xd6421e878f12f6 0x131c261886913a2 0x79c43687370846)) (q (w 0x1024212897f10ea 0x17ec43287950e56 0x15e430b886b08d2 0x1eb21c4c5fd0376) (w 0x27c41c4885f1ac2 0x27441ac843d0142 0x130c43688690a76 0x11a44bf887503ce)))) (q (q (q (w 0x108c212807b10d6 0x1e3c395873712f6 0x6ec2bc86170f2a 0x17ec2fe88650812) (w 0x17ec4328cf310c6 0x357431943898bfa 0x17f443582b50c76 0x217c6b689128f5b)) (q (w 0x21842c98d5d1a9a 0x21a424e849501fa 0xad42fd8865093e 0x25fe2fe87ad10ea) (w 0x90c12285570ca1 0x308415c86770bea 0x1e543c7897b0dd2 0x1fc464882fd05a6))) (q (q (w 0x2184071880f0f72 0x125407e81bb098e 0xad424e849f10d2 0x1eb443a85fb10ca) (w 0x6ee2fe85790712 0x21a41d683af14f1 0x127424f83bd10d6 0x78443785fb10ca)) (q (w 0x21921c4c2b50bfa 0x155e2fe85fb157e 0x171c5f988630712 0x24d42fe81bb10ce) (w 0x1eb622b886a8713 0x24d62fe81bb10ce 0x24344bf855710c5 0x219c2bc82b5126a))))) (q (q (q (q (w 0xe261c485fd0376 0x79c43a8d1710d5 0x6ec433838910da 0x33741de41bb8bfa) (w 0x115c3cb84450c2e 0xad4288886b1266 0x17ec432834709ee 0xe262fe886d10c6)) (q (w 0x4b438a8b8109e5 0x15842c9851f0ebe 0x111c222835919ba 0x21c427b863f08ae) (w 0x78443782b50376 0x218c2fd8865068e 0x179a2abc5fd10da 0x155c435490d97c2))) (q (q (w 0xe262fe83890ad6 0xc1411e86ff132d 0xb140a888611726 0x199c004885f002a) (w 0x3d405d80b70272 0x7cc1d880530202 0x181c2f385e907fa 0x17ec43287f104fe)) (q (w 0x21d427b880f0f72 0x6ec438854113ea 0x116c222836d088e 0x158c2c28583056a) (w 0x17f40f0886f0ad6 0x1e8c3708abc8aaf 0x2184182823d1226 0x4e4415885f0596)))) (q (q (q (w 0x157c05880bb0266 0x21c44fa88750b26 0x17f40f0886f0376 0xad422d84470142) (w 0x25fe31f886a926b 0x150449a85570c2a 0x116c2fe81bb10e2 0x218416889128aaf)) (q (w 0x5443481d10816 0x4cc05b885f0936 0x15842b385930176 0x17ec432856b0aae) (w 0x21c44fa887509ee 0x17f40f0886f0376 0x116c222836d088e 0x86433b42d1856a))) (q (q (w 0x194413886271386 0x103c20686e112f6 0x185c69787950f1e 0x127c24a88688aaf) (w 0xc1411e8557093a 0x5440e888610aaf 0x4cc05b885f002a 0x17ec43287f10176)) (q (w 0x21d427b880f0f72 0x21bc0dd887113ea 0x111c05085fd03c2 0xa9c5954935856a) (w 0x27c6258886a93a3 0x5442ab4a79892a 0x217c165801510c2 0x2ec09980b70272))))))) (q (q (q (q (q (q (w 0x2841b682d1126a 0xe2422d8447088a 0x1ee42fd88650fe2 0x21d443684f7101e) (w 0xad40dd887113ea 0xb462fe81e110de 0x55c10c806d120d 0x19fc291851f087a)) (q (w 0x1c9c4ad87330ef6 0x102427b8a530b96 0xc1c2d9896680db 0x199c07e867310c2) (w 0x1b424e84a9092a 0x203c3dc87f10736 0x219c2048bc309ee 0x21d42fd886505a2))) (q (q (w 0xad40dd887113ea 0x160c43681e110de 0x29ba183c5fd0b0a 0x13dc2b083bd0b26) (w 0xd1c0f0886f056a 0x21b41b185fb10ca 0xe262fe82d110ce 0xc1c036849f10d1)) (q (w 0x1fc42b583890736 0x2f0c1a3880f0f72 0x17ec432840906c6 0x27d443a82d110ce) (w 0x21bc15a81bb10e2 0x1b62fe886d03c2 0x195c38a87230095 0x14442d984a70ea6)))) (q (q (q (w 0x2f0c0368ac91a8a 0x203c3f8834706c6 0x27d443a886d09ee 0x21bc15a81bb10e2) (w 0x17ec432840903c2 0x12e2fe82d110ce 0x3144036c1b7006d 0x19742f8814b036f)) (q (w 0x185427584f30246 0x218c2a084690802 0x21bc435863f0096 0x6ec43882b503c2) (w 0xb12025c2d10bfa 0xabc434886101fa 0x186c1a087c7059a 0x1fc42848a531496))) (q (q (w 0x26a4394880f0f72 0x18a417b86250e6a 0x102421c87370f46 0x2e641ac85fb10ca) (w 0x27d443a804b0a6a 0x21bc15a81bb10e2 0x2d22157c5fd03c2 0x21a424a80fd1a9a)) (q (w 0xbdc157849d093e 0x10e439b87a30c52 0x12c29a8b9906b2 0x21d42fd88650812) (w 0xad40dd887113ea 0xabe2fe81e110de 0x21145a180310f4d 0x5439d819710c2))))) (q (q (q (q (w 0x2dc09c882b10be 0x21d422380b10176 0xd6429682b513ea 0xd1c29a8b9906e6) (w 0x12c2db874710c6 0x6ec43881e110de 0xabc43385fb10ca 0xfc42f342d18bfa)) (q (w 0x1eb416843078ad6 0xabe2fe82af10ce 0xb14168c13900f1 0x3f424a8009024e) (w 0x2ed41d8801500a6 0xcdc1e3816103e6 0xad42b085630bd2 0x21bc5cc85b70a5a))) (q (q (w 0x21c4025853503c2 0x19721c4c5fd0376 0x21c40f0886f13e2 0x12521e3c5fd0376) (w 0xec41e3855781ea 0x14d45cc82b5066e 0x21c42c3865d0096 0x17f40f0886f0376)) (q (w 0x219c3a38b9a878f 0x126c43484c30816 0x2ed43ca80f30e56 0xf1c1de894f0c2e) (w 0xe242b585890cba 0x27d443a85fb10ca 0x21bc2db852d056a 0x21c4025853503c2)))) (q (q (q (w 0xe2615785fd0376 0x21ac22b814909e5 0x29e20a4c4c310ce 0x21d40a4886901ea) (w 0x197415782b513ea 0x16dc29a83890bce 0x21c40f0886f0096 0x294a025c5fd0376)) (q (w 0x520a4c7950e56 0x25fc02540b7816e 0x12e2fe81bb10e2 0x89c18c41bb90e6) (w 0x169c43741e185ca 0x4540f58924855f 0x28642d785130f6e 0xad627c8a310ae2))) (q (q (w 0x9f21c4c13d1ab5 0x14fc4b243bd8172 0x2140728072878f 0x14b2039c6690c9a) (w 0x12c42ab40858a7a 0x155e1d680e580a6 0x12623d3c3370761 0x29ac57747ad8966)) (q (w 0x12dc25c80528f8f 0x12e609e8b24896f 0xda49ac13904f1 0x14ec1c9839108de) (w 0x259665d8c90929f 0x13bc27983d10809 0x259e18088f687a3 0x1934334823902d9)))))) (q (q (q (q (q (w 0x25fe1478c3a82db 0x30424f8c0bb1325 0x12cc0294a6f89f2 0x3dc02944b5896a) (w 0x29e616182c5039e 0x2a4255ec1ef1881 0x2afe27c8a310ae2 0x2492592c30110f9)) (q (w 0x178c2774b63873a 0x2e0617c877c8bc7 0x1d9436582b10aa9 0x14ba158c7a30f42) (w 0xf143df4b9b86ea 0x79412a8bad0226 0x9a41358a15121e 0x1b5437089a90cc2))) (q (q (w 0x189c3d187a10f52 0x1ea61718281046a 0x1efe14f829d006d 0x1b8436585011535) (w 0x1ecc0878be89537 0xc6c4878a1503d2 0x1bdc3ca87a3196a 0x14043d441e985c6)) (q (w 0x14a280c3010a3a 0x125424980f7075a 0x1ea624f84888a3b 0x29823d9c5af194d) (w 0x133c2ab4bad8812 0x6fc0fd82308aaf 0x2eba5f4c1c117c3 0x30464d882b9093a)))) (q (q (q (w 0x2bb2620c6470c65 0xa545754c518452 0x2ec294844a9903 0x1a943354c9989ba) (w 0x179c0ff822e994f 0x50c5dd4d418bde 0xa6c01d80d89777 0x3556171831a9a9b)) (q (w 0x5258ec3111639 0x2343ef4d5d86e6 0x35a61d785609ac3 0xc446b5c0af04f5) (w 0xb645874d6d8536 0x35d61888b1a9ae7 0x33e46bbcc310571 0x7dc0ea4d7985b2))) (q (q (w 0x7de09b82cb0972 0x2f8e54f856d17c5 0x35ee18884d50c6d 0x2dea6bec2f30725) (w 0x5ec12f40e981d2 0x38603d80e084bf 0x358a4dbc401136d 0x102c4614b7b82f2)) (q (w 0x12626b1ca530846 0x34942114d7f9596 0x10ae4ac8bcd0856 0x2f361e783d509e9) (w 0x624692c5ab0a41 0x360e3b287589b03 0x69e0b8828d034d 0x10241bf87150d99))))) (q (w 0x127c4694d8586c6 0x362609982ca9b0f 0xeb435a4d8b8272 0xf642b04d8d80a6) (w 0x9a648482689b1f 0x364647483631159 0x23a447788cb0eae 0x3abcb4511ee)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15089733908562725355524),(4,999919526484476058),(5,414363605069635620),(6,9445854494552153841833),(10,13020446866),(11,118210252177591),(12,684577933243072517),(16,3113005),(17,25692699261632521009700889),(18,1085498367583641769),(19,831994842449396930543895257113),(25,145138219417609),(27,11275534473),(28,13423018121),(29,13423149193),(35,15089778950057228369924),(36,1540278906820091926),(37,2039860),(41,13691617436),(44,1824000733125672966),(54,101716705083529),(57,324044966071572089839918787096436322206920767369691140),(58,98966449619093),(66,1121527164602491046),(68,11363446580123690835993),(72,10182836931263069331474),(73,10182981046451145187346),(77,23575750731574232662278150),(78,954862087519248530),(79,954862087519273109),(84,193134968324292674196049362950),(91,118210520432791),(98,13208364209366475989071),(100,423353804309270153937199632748207908528150),(112,7969822190145161461781),(114,1013431976647557292),(116,15121510078609214046209153087049875460),(134,1441185969377509405),(139,130869614444426742494085140),(141,122610312241354),(162,158331889221656),(164,1715922041402204228),(172,1342104577746755623),(175,12483649701),(179,8855247873136459685929),(182,534975057619179537808024170889405196713988),(186,10773132750418941878306),(190,98967322140834),(191,98967590576290),(193,14647174186978827886626),(195,12629004705464568999712994250933190660),(200,10846928735012546469922),(201,10847144907794660253730),(210,970644126849359521332597170201),(211,1333094629511577608),(212,348489188809682956153051139841527734673416),(213,1333096279584350225),(217,1049443179064270998),(219,338961285152716275955341551984706929959064),(220,14094825751615399141452),(221,1474612),(227,1914088669464338473),(233,1612358492768493638),(238,1342104578082299938),(240,1441214007326736429),(241,14020939660391073857581),(242,96725429042773705840017453),(243,8523751527),(244,1039908018682140691248810344452),(248,128452353101016640017219620),(250,1720444884026613847),(251,1053964921103409314),(262,792373507637275007030577659936),(264,8302034753247350751387),(277,11216124826914795126824),(291,118779101842672837326028818),(299,210470662604424519479910858758),(303,6936804533563641110676),(305,136905304703060),(306,229253677752355),(308,421967250374600801396880600083942158237700),(310,11437233557519181594646),(313,208914457788469),(341,1148547113099509926),(343,8633886944255435137076),(344,948295319537619351837998555195),(345,10994736877532027912235),(346,63145550652072725575537209046776987652),(355,995399983804268701),(360,105013696430227),(362,1896063277382287382),(368,486445388296265769),(375,112162871140533),(376,12685099188),(377,14228742341),(387,9445818464106940571729),(394,1270046984178466843),(395,31133049957880832020783129),(399,3357690259822816436249),(402,25501802541),(408,128451984265228652957433923),(417,1531270608053706825),(421,1541626553982344917482255098626052),(424,112163609419970),(425,116561655931074),(426,116561924366530),(427,116561924391109),(429,1540300897656692758),(431,12618144951404268740681),(436,12027664488512367419458),(437,12027736546106405347394),(446,636374026533547846395690778760),(450,101561870416186148748034056),(451,128106796474565),(452,14765744319),(478,968378385771577491),(483,1040449724912836774),(488,77380107905923624212168864),(489,130307161989320),(497,210015244394575),(500,130857655681099),(507,1513254010252525640),(508,1513271052884099148),(525,123313754401981196552126482),(533,32522202690702315815118458071993455016525422444548),(539,231452701007907),(553,999917329071923353),(558,1040449724912705686),(574,572016532612939831),(575,2231332483792551053195901590274098),(581,470966416093431625870345749205055105531910),(602,121510733455532),(603,123709890928812),(604,14966816955),(612,28715309017133162613047302),(640,2576121065234798348200332058738692),(641,1612349146650714147),(642,186923084324884),(644,1878051627853299762),(654,8670969634721742938284),(680,1039908020416364322709259640882),(683,1058469622188695724),(686,8744815157811736830106),(697,195720251088973),(702,117269973957713831009583108),(704,208914793062445),(709,16108069098),(710,1071985916682657962),(711,15906717853),(741,3615976216347537866788),(746,1657439573716639852),(753,596757527166580597898155270304),(754,8560118005452407636007),(764,237501088940082),(783,1071985916615409820),(804,14351864145614343290884),(805,27985281077),(806,14499438098204019703812),(807,1769969080590188548),(808,14647012050793696116740),(809,14942159955973048942596),(810,14794631044877875544068),(811,1842015131635154950),(812,3984938119419493122068),(813,208913316880444),(814,132507057873052),(815,1677910021),(816,3547457),(817,11879669928),(818,3252489),(819,14315015698961427202052),(820,14499483139698522718212),(821,14610163604140780027908),(822,1805986334616190982),(823,14942204997467551956996),(824,129660688624812113319378964),(825,1751943139087745030),(826,1144037462735388731),(827,1783468336479338502),(828,119988027662287466500734994),(829,117570176023058208151322642),(830,12544168821175697711129),(831,124825206806384765433315395),(833,3252501),(835,9408956502256828285150),(836,138665908974827849842021269512),(838,3514649),(839,2793753),(840,3186971),(841,4685882870122777395253),(843,127243058445614023782727747),(844,126034132625999394608021571),(845,1053965466630742119),(847,767561210961707746907247755289),(848,1724210330074572507794143667339268),(849,3219749),(850,3252517),(853,3252519),(857,3449129),(858,1085498367852232860),(859,3547433),(860,3186987),(861,3219755),(863,2150158261098418866108089982214162),(865,233103042428978),(869,231453774987314),(870,235302065684530),(871,3514711),(873,210015244632119),(874,3449141),(877,3547445),(878,13208332681418425950249),(880,3449143),(883,3547447),(884,3383611),(885,3416379),(887,3547451),(888,12080996517),(892,3984938119419493163028),(893,3383643),(894,3416411),(895,229254751731762),(896,3219787),(897,106663500726409),(898,6288116494234483031871838868660265),(899,486442641329258546),(900,3252551),(904,3449161),(905,3481929),(906,3514697),(908,3187019),(909,227807264501303328064137478169),(914,1531274456545771587),(916,3416405),(917,3449173),(919,28186476597),(921,3383639),(923,3449175),(925,1071985916682657955),(927,72544035516921255206125620),(928,120411020517526),(930,1387139475112828948),(931,1085498367583903945),(932,51512250320768887432064321741725777961),(934,3416421),(935,3449189),(936,15704367109),(939,628946084140262229470769709124),(941,197370860912702),(942,4685936919366223913033),(945,121510263562434),(946,3416427),(948,3481963),(949,11437260579116945915942),(950,12617996332616766644249),(952,1153045214430691536),(955,3481969),(956,136352462291090),(957,227055728476210),(958,1396149973036736550),(959,25692699261632521009700884),(960,11363685296194319745077),(961,195719982325801),(962,1400653572999675952),(963,4169428064409286533161),(964,130857655943341),(965,1058466322244468931),(966,2213875031462952386601),(968,1080956278068961333),(969,169328750534697),(974,3137905),(975,1387141124581662761),(979,119860459299015),(980,12765556773307848146970),(982,986405430141468826),(983,23891640325),(985,14352138907528783331334),(986,12765570287955625025562),(987,195719647043657),(989,77380144799411771899814089),(991,136901614297225),(993,15532464787827211018276),(995,210563859537958),(997,195717969240100),(999,1720444883825385534),(1001,1080994768224878794),(1003,14647124667723489001476),(1005,130306960498860),(1007,3984766966688788135956),(1009,68623971403460006760400904543151374340),(1011,960756322607697007355940175876),(1013,107597534220988089853354004),(1149,70125113957521374682841241),(1150,972895730301067417),(1151,70126220897290830386372771),(1152,3121509),(1153,508957341132669001),(1154,1765453937969856518),(1155,193138595101796551330933817348),(1156,255039224581488759048977383428),(1157,123159531028549),(1158,633898146676459638312316526792),(1159,25502253109),(1160,25502294069),(1161,1720444884026351671),(1162,11437553315291882373142),(1163,3383607),(1164,11363640238757300838436),(1165,1541626551262151142884897198227460),(1166,115708633757849303062952939926953771712516),(1167,14124589081768713752801872549542674436),(1168,1062978719374139562),(1169,1612350796187099174),(1170,193141617416390629397702426628),(1171,1062978718233223331),(1172,232760535889618948029510230041),(1173,1878051627853299732),(1174,69958594530104525375331509517569540100),(1175,1764723158218520291320311362822164),(1176,93694961032856553415655449),(1177,3481957),(1178,105015709982886),(1179,999920078253678739),(1180,140203706212539),(1181,3481959),(1182,2941239),(1183,1008905282778734613),(1184,2089303614319446410256819423412228),(1185,1053968771675201647),(1186,1148554810352320734),(1187,14966784183),(1188,3121515),(1189,60480320782389),(1190,199018987479114),(1191,75264155603631956639121576),(1192,1630365194897940522),(1193,508939197244416041),(1194,38386863039906499629850649),(1195,195720318345252),(1196,1603335349118509092),(1197,3383655),(1198,1387141124581662756),(1199,3137917),(1200,11584834533905645584410),(1201,1540287703517159503),(1202,21542830139),(1203,1144046254264148023),(1204,3137879),(1205,108211478892380371997573199),(1206,1607825203843858440),(1207,230284051237417362433620705284),(1208,1720444884026613839),(1209,195719982514212),(1210,13208364209366475857993),(1211,1148538315932745878),(1212,210022760964190),(1213,3383679),(1214,2924853),(1215,1387141674135920659),(1216,103366957998188231062380569),(1217,2924885),(1218,8486331036854419472534),(1219,3514709),(1220,1040432131384615062),(1221,1013431976647631002),(1222,209465488818238),(1223,120410953269398),(1224,486442641329111076),(1225,1148541614467752086),(1226,1144046262183952436),(1227,1030031402612367521627907743794),(1228,272377942098592433878585532469),(1229,170978017976361),(1230,25502294076),(1231,138665908974841367788668502024),(1232,13135613054937746448420),(1233,1040432681274646678),(1234,25703579740),(1235,27985150012),(1236,3416445),(1237,1040453574143271062),(1238,1153061708514517182),(1239,169881123831858),(1240,25502122043),(1241,1121500773102297238),(1242,12544177830023884349465),(1243,77380144799411770624311449),(1244,1724940787072729136),(1245,572008833682415657),(1246,1720444884227965007),(1247,1860056470931521615),(1248,195720653889572),(1249,210015244378174),(1250,2629943),(1251,1720444884228038718),(1252,1013430327178879126),(1253,3416373),(1254,11843079942089057124372),(1255,25502294075),(1256,75263602169766953224446100),(1257,136903760986184),(1258,1071984270166909129),(1259,1148521271623344282),(1260,1071984270166646953),(1261,1720444882751512638),(1262,196819494158374),(1263,1008927826794610861),(1264,3121493),(1265,886441843551791801869598670889),(1266,23891599365),(1267,210563053944868),(1268,1630365194897940554),(1269,3137893),(1270,1720444883556876367),(1271,25502294108),(1272,1148541614467752119),(1273,12544168813477774123033),(1274,1148554810352296158),(1275,13208364209366475923529),(1276,13208364211565834723401),(1277,2941285),(1278,70126220762173494508462216),(1279,28413151353713250492006420),(1280,1724930340168548422),(1281,210015244501047),(1282,1724938037488025636),(1283,28186648629),(1284,486442639785631785),(1285,77078208559968388015382729),(1286,3984960641266122113097),(1287,23958749276),(1288,62128984391748),(1289,11363577188362316300313),(1290,25502122037),(1291,1715922041267961876),(1292,25502244956),(1293,12618036868861838114889),(1294,1603343596663775305),(1295,209463542431794),(1296,12544200349122673680409),(1297,1878054926387961875),(1298,1441184320042999840),(1299,11363460092572981239833),(1300,11437260579666835972118),(1301,12617964804669589348377),(1302,195720653922372),(1303,1544788553761251383),(1304,25502244924),(1305,11437247068867953836054),(1306,93694961019345754533543961),(1307,1477228511432826888),(1308,70126184012817579743191176),(1309,1612358492768493606),(1310,15532644931812305838116),(1311,23958741052),(1312,486445388564701225),(1313,1144031961552691283),(1314,8634076146023561093267),(1315,195720250826797),(1316,1044962120432017571),(1317,1531274456680013844),(1318,140754602934383),(1319,1720444884228071518),(1320,3394471156330082484244),(1321,1531274456680013892),(1322,8892393620597372223599),(1323,1657386792662171689),(1324,12617996332616565317657),(1325,1720444883556819023),(1326,11363464596172608708628),(1327,3800452668132514504777),(1328,3615985224646304251954),(1329,1860040527677153333),(1330,1612349146650828835),(1331,242661940067096226279310377001),(1332,3449191),(1333,3137895),(1334,93090424309049696622772249),(1335,23891632164),(1336,1603340847884443689),(1337,1387141674270367780),(1338,1071986469458288813),(1339,209465488818270),(1340,8670956115124821655739),(1341,25703448636),(1342,9372026983113165684938),(1343,62129789435952),(1344,1724940787072729168),(1345,3394471156330082484265),(1346,3121511),(1347,208913383776309),(1348,208914793332796),(1349,208922041262140),(1350,28186476604),(1351,3394471156330082484260),(1352,14056914439506498437162),(1353,8634076146023561388179),(1354,208914793455708),(1355,8560329690579020873890),(1356,33249260510085932840009801),(1357,4694447075082885402826061706540818800977166340),(1358,4685981949314378358857),(1359,1603343596931948585),(1360,1612349146651091017),(1361,210015244632123),(1362,210022761488511),(1363,89463204128341442194341913),(1364,1071984270166532259),(1365,106663500783767),(1366,1531274456545697812),(1367,129758144053359),(1368,1153061708111864030),(1369,202317723713616),(1370,572016529995374614),(1371,1040453574143418569),(1372,1441184869865873447),(1373,572007733902352406),(1374,1441211808303480877),(1375,60480320667690),(1376,25503178811),(1377,1657386792527724585),(1378,230904690343996),(1379,11363464597822077575204),(1380,4058770141606411051078),(1381,15705137349),(1382,32644797429120939409686569),(1383,15705358435),(1384,32644797429120389653872681),(1385,102266795630643),(1386,140754602934455),(1387,3615976216347537907748),(1388,29622077164319030540410921),(1389,1396148323836420134),(1390,1396148323769196582),(1391,128655343566909),(1392,96718751551104803404185641),(1393,4685968447310783823923),(1394,38387564232380472663433271),(1395,1040435979809480854),(1396,11585127268431583174682),(1397,1040435979876753577),(1398,508967238280642608),(1399,196819964190758),(1400,981901272838471763),(1401,104466155257899),(1402,1053958868621434964),(1403,1058450378654703779),(1404,1720444883825385566),(1405,9445854480257496055977),(1406,767592950577760924499639156758),(1407,1148547113099706558),(1408,27985281084),(1409,25703579708),(1410,7822104082230603603991),(1411,9187383865151929393302),(1412,1153058407294771353),(1413,116560313409685),(1414,13208377722364716834889),(1415,208914793455676),(1416,1878060424416108612),(1417,1540300897656692806),(1418,11363613216609780801565),(1419,11437481256048577101871),(1420,208913383727133),(1421,1153061707440644286),(1422,140202162446502),(1423,1153061707440677054),(1424,1058450378654703789),(1425,127558852591727),(1426,963870384338944063),(1427,8043735249083731468372),(1428,15532428756830967447588),(1429,65289410679062857581273236),(1430,70125667467947571359850649),(1431,1121500773102297254),(1432,4685981960860928032809),(1433,112712626897052),(1434,1008927826794487988),(1435,16107577515),(1436,968378385838825619),(1437,8043600154838470156311),(1438,1342130966160039973),(1439,100066833662009),(1440,1157557611157856458),(1441,1720444882952609847),(1442,16108044397),(1443,195720318378052),(1444,1720477324451766366),(1445,195728505659460),(1446,1603421121025130564),(1447,109411956125732189210689610),(1448,139653681234029),(1449,210015244501051),(1450,115459278781731209726378008),(1451,4685914397519326462002),(1452,128655075156022),(1453,242662544862056434120058617881),(1454,1441184320110125104),(1455,11437553315291949621286),(1456,1144037465285902431),(1457,17780270336038497287032724371525386244),(1458,126458199302230),(1459,1531274456545771597),(1460,441397847418904617),(1461,210563054059570),(1462,38387010757986372278476850),(1463,228706942173243),(1464,21103076649220553042591711637287256068),(1465,1878054926186668085),(1466,226503355179049),(1467,1148549309102055482),(1468,1144014369366466619),(1469,70126220762172394527023240),(1470,11437553315291949621270),(1471,3137857),(1472,1396148323769294886),(1473,12212086874558538317828),(1474,23958749237),(1475,968378385838825625),(1476,255039224581425708654194196484),(1477,999917878961954969),(1478,69516998114954769758257180),(1479,990912328102273171),(1480,6198790602642570936341),(1481,14351949740946371952644),(1482,1080990369439539311),(1483,14093884491596361588791),(1484,1085496718383702214),(1485,8560329699376322068646),(1486,1603340845535633449),(1487,1715905546915610656),(1488,1896069325031907378),(1489,1540282755446382614),(1490,1071986469458256035),(1491,12544200348022356746265),(1492,1603340846676647972),(1493,12544168821175362166803),(1494,3615985224646505578546),(1495,122060556427291),(1496,16644915299),(1497,99135717629538678218235929),(1498,102266125508775),(1499,1080992568462794863),(1500,1477227411921223688),(1501,10330559518033947336712),(1502,8855491096657959706676),(1503,128654940856372),(1504,269894504314994013756035481604),(1505,4685936913318104653894),(1506,1540292101295194191),(1507,255041340459950029028301619241),(1508,9445854489053589078169),(1509,197368914526258),(1510,9445746394416463519904),(1511,1121518367435841689),(1512,1085496718383702182),(1513,62126366826537),(1514,1801489330850717714),(1515,138665304511909035328179175432),(1516,140754602959038),(1517,1117019159948812395),(1518,23958749244),(1519,230284051237417362433687814148),(1520,72544109294887601272307848),(1521,508967238213476393),(1522,25501851693),(1523,118479416146543790858043398),(1524,8855482091660547244168),(1525,1896075923175522374),(1526,14765744330),(1527,231454110531634),(1528,1121523315708190921),(1529,1121527164602867913),(1530,1540282755446382662),(1531,208914793062453),(1532,572015983460802601),(1533,943375599862390902384969048114),(1534,1540282755446284355),(1535,14056689230934203318292),(1536,1720444883556851791),(1537,3121463),(1538,15532428756830967447572),(1539,1531274456948449348),(1540,13624737989),(1541,208914457780309),(1542,10920972421984172711944),(1543,208913383776285),(1544,940929338725069448447871377458),(1545,1040455223880638665),(1546,12433447803443052937220),(1547,572019282264227881),(1548,1878059875398467634),(1549,1720444884228071486),(1550,188022327492615),(1551,1603343596932210761),(1552,1720444884227678255),(1553,7248191529),(1554,508963386701570089),(1555,231454378967090),(1556,986391685037899923),(1557,117661368910023),(1558,11806425148020893351983),(1559,187473309876274),(1560,3121467),(1561,14056842373115293614154),(1562,83418980863148113956872210),(1563,1117010363855659087),(1564,1042367577930015173592267931652),(1565,11363464596172608577555),(1566,9187518980837935972488),(1567,11437233557518980341782),(1568,9408956502255888744638),(1569,104466155413658),(1570,170980635459634),(1571,208922041221180),(1572,1896069325300359218),(1573,231454446207044),(1574,209464213651524),(1575,77380144799410672119652512),(1576,508967238280642601),(1577,72846340934460285912662152),(1578,215427259018350419494434127897),(1579,990912328102273181),(1580,255041944849009797556290584580),(1581,75264524574546076341141640),(1582,1544791303614152742),(1583,31133455808773400576704534),(1584,25502122029),(1585,1724175665335251888982071854546948),(1586,14124447072712326717601454937149063172),(1587,75264524615082871033987208),(1588,215427259018350417844965285913),(1589,1153061708111863998),(1590,8486358058452183695510),(1591,1720444882751512631),(1592,4169450583507002105897),(1593,1008905283852820539),(1594,9482639885863357194394),(1595,29621892683360896285032473),(1596,1441214007125401641),(1597,28186607676),(1598,26297272829386279717584921),(1599,245135098992517561557031370756),(1600,1040435979809628329),(1601,7010605020107538399386),(1602,32644613074284487991795737),(1603,1058467972988494019),(1604,11437553330685045260313),(1605,1751954682080706564),(1606,1085496718316462281),(1607,11437553313642615029798),(1608,25502253115),(1609,911217564834510596294926811183),(1610,1531271707766530077),(1611,102770500975310554949681181),(1612,9408915964910835785895),(1613,122060556427451),(1614,140202498285770),(1615,12175256455500821782597),(1616,3984938123267783753778),(1617,208914457731149),(1618,7748194934080225605662040888836102),(1619,10810134324956612395012),(1620,8781690619463535493282),(1621,945824576729604571422848581638),(1622,119989023854011543407607812),(1623,1148550412104376542),(1624,1657386792527847503),(1625,1441185969377509421),(1626,1441185969377550384),(1627,96716353217666192903561253),(1628,1724948479962685481),(1629,3121473),(1630,21542830140),(1631,486422848643465264),(1632,1148548761762881719),(1633,1013430327111508121),(1634,1148550411768807614),(1635,1540278907021344790),(1636,93090424327065744601022489),(1637,1720444884227645487),(1638,4685864854622742945817),(1639,940939010721994251028346396754),(1640,208912914022429),(1641,25502064669),(1642,12618144960200965808201),(1643,11363464596172743024660),(1644,25703620661),(1645,896301837887633380293108015195),(1646,126457461932231),(1647,572017632728244265),(1648,1121527164602753222),(1649,116561924382917),(1650,572017631990104124),(1651,851250155944116286),(1652,188572821504050),(1653,117661167575203),(1654,195720317820963),(1655,75263602201309745218134152),(1656,72544035516921254399918133),(1657,508957341266911305),(1658,486419549638770708),(1659,1396185707164639270),(1660,208914457518133),(1661,93090424327065194845323289),(1662,3984762463089160765460),(1663,968374537346662553),(1664,1148520721666203814),(1665,6247665526216056093914274134720536),(1666,1878051627987542084),(1667,169328482099236),(1668,1116993324109840424),(1669,9187559514883781984309),(1670,1148549310981185622),(1671,100066832883765),(1672,122060287959223),(1673,72543445140002666189332530),(1674,1148554810150887646),(1675,140204444491991),(1676,616563659809352240934365225114),(1677,103915929829525),(1678,8670820997789480476821),(1679,1008928377020252357),(1680,131956429430987),(1681,8855446083757605028049),(1682,13208350698567593484326),(1683,122060489179287),(1684,837761893560393765),(1685,123159933780061),(1686,195720318345284),(1687,486442642000461874),(1688,107603253418801853084631092),(1689,140754602934423),(1690,140203706269847),(1691,131953878474810),(1692,11437247068318063804438),(1693,16711942196),(1694,128657693171906),(1695,837769598329061427),(1696,9445818464106941382824),(1697,75264524615078472987492548),(1698,3984960641266256355401),(1699,4058770141606545268804),(1700,4058770141606545367113),(1701,69823546630451913219596438),(1702,534850550088384564190698979476),(1703,27985281083),(1704,209465488687163),(1705,69826236891195),(1706,1441185969377550368),(1707,572017632996999260),(1708,199025228628075),(1709,122060556427455),(1710,1040449724778561682),(1711,1121520017173307590),(1712,32644133346334285865828377),(1713,12544767872495180750916),(1714,1896066026765459524),(1715,1121523313560445097),(1716,1071986469458632899),(1717,855785096552431769),(1718,1148518521636176025),(1719,69826371223611),(1720,6862999513179251114036),(1721,1711429987988889653),(1722,1153061707440644279),(1723,14056698240332883968026),(1724,3984775975537310318618),(1725,140203706294455),(1726,70125519893996081396629640),(1727,1053963273782206618),(1728,13208350698567593484329),(1729,2974055),(1730,255045269985485213823152980018),(1731,1035947767908507733),(1732,104466155389079),(1733,12550750359),(1734,8892402629446632571036),(1735,1071985918763180234),(1736,8855473093253559672903)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475784,get4 s2475784 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475784 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x190e11786430bd9 0x364e3a78b4b11e1 0x2d2a5edcbdb11e1 0x23c447587cf13d6) (w 0x21bc0b8885693d7 0x365656785151696 0x10244474d978e9e 0x10244654d999122)) (q (w 0x13fc2904d9b917a 0x37c090809c9b3b 0x8dc4b0409d81ba 0x36862fd88e29b3f) (w 0x226a6d1c6751139 0x227c44b8da583ce 0x27ac47c4da78cea 0x59e0b388729b53))) (q (q (w 0xb82220c44106e9 0x222c42e88ed16a2 0xf3c1ab42e190ea 0x79c47a43cf871a) (w 0x32426d5c8eb11f2 0x2d1430c4dad9202 0x36c63cb8c909b5f 0x144438389331b32)) (q (w 0x1d2c4ad8b0c9b67 0x2d3446788ed1162 0x22226dac8f311ee 0x14f46544db78502) (w 0x5f60be82069953 0x17b26dcc2e318e1 0x21b226fc4df09c2 0x35cc43942af855e)))) (q (q (q (w 0x138644e88f111ea 0x20ba2f6cd2910c1 0x1c144274d29862e 0x2ef443a470590fa) (w 0x23e40b3885a977b 0x278c4244167913a 0x8dc6bc49e3912e 0x35e656584929ae7)) (q (w 0xbcc6ddc1350935 0x36fe11e87069b7b 0x23326dec13d1b79 0x1d4c4c388bf14a6) (w 0x370e50888f49b83 0x371609a8acb0935 0x15c46d889331695 0xe242178dbc9b8f))) (q (q (w 0x372603c80149b7b 0x22526e5c139026a 0x13dc6e14dcd8cea 0x2f8c4394dcf91d6) (w 0x22e26e8c85b11ea 0x2a544374dd38f9e 0x374c4604dd590e2 0x12c40294dd39176)) (q (w 0x36ee1d78dba9baf 0x376644e8a8710e5 0x158a246c48d14f9 0x37126edc1cf0b86) (w 0x15141a84dc5827a 0x377e0e785669bbb 0x370e47884f91b85 0x37044788a2d11e9))))) (q (q (q (q (w 0xf542178354945b 0x23a42d388ee9b83 0x16742cb88e69bc3 0x286456f4de19bc2) (w 0x136c31b4de38c36 0xf5464e4de58b76 0x227264ecc0906a2 0x2d2c6f3c9331b62)) (q (w 0x124c26688df0ae2 0xcec2ff876305e6 0x36542b88de69bd3 0x15146f4833b11e2) (w 0x32766de8de5193a 0x22626f2c4ad0ec5 0xbf46d44de785fa 0xf542494de9913a))) (q (q (w 0x368a6f5cc0906a2 0x151464e8ded8bfe 0x27226f7cdeb1a3e 0x15c45044df1889a) (w 0x23c442d887309f2 0x37946bc4a09913a 0x2d645a34def9bde 0xe342754df3910a)) (q (w 0x240450c4df5871e 0x1eb26fbc8f3169a 0xd441a987ad826e 0xbcc08d4df99812) (w 0x37e42a28ded0ec6 0x37bc2678def193a 0x34fe5698d3e993b 0x37b66de84db1989)))) (q (q (q (w 0x15826f7cba50029 0x37e6604854b0b6e 0x3d407d8def00a5 0x1e46f786429bf7) (w 0x37ec24a813b099e 0x3732321cbed075a 0x133c6d14def9bea 0x10c432185d71bde)) (q (w 0xe345f682f30bfe 0x190e6f68c9d1bf2 0x15141e4811b1bd5 0x46e6e086431bba) (w 0x21da1e4c2d90579 0x133447146438602 0x368e2048706993b 0x21ca6eeccf910d5))) (q (q (w 0x79c4434ded9b6e 0x37f626584449bdf 0x22526bcc4db1af1 0x37fe47c8b451aa6) (w 0x37d2700c2f317d9 0x4dc2a68dcd0c82 0x35e470085ff1afe 0x364c3ca454d8236)) (q (w 0x37046bc44e189c2 0xbcc2ff84e09af3 0xcec6f584930a7e 0x240467c44e19b82) (w 0x138425f8dfe9b27 0x153427084cf1af2 0x3802270c11b1b82 0x2bfc0b3454d8ec6)))))) (q (q (q (q (q (w 0x15242a68dbd0bfe 0x59a270c4e10236 0x153427084db0bfe 0x1eb46f541678236) (w 0x14fc2a68c0906a2 0x46c6de8c4086a3 0x153607d801489c3 0x1eb644d8a8710e1)) (q (w 0x58a6bcc11b1b55 0x13846bc4df582ee 0x36ac26d816706a2 0x46e08d816706a2) (w 0x12541c7838d0421 0x46c6f284cf1bd6 0x59e11e86fe8237 0x21ea108c23d1111))) (q (q (w 0xbe4443435185f2 0x13866538174871b 0x329e43c8a1b1105 0x72a0b6c16d1209) (w 0xaf615e82b90426 0x20fc4438d911455 0x231c52c883a9af3 0x175c2ec84f094b3)) (q (w 0x133c24a8dfb0256 0x37ae55188949b23 0x3242521ca431181 0xbf444b4dff8ade) (w 0x2de65bc889e9c03 0x380e44d879110e1 0x9f2702c56f0b9d 0x124a066c275019a)))) (q (q (q (w 0x26c444d4e078996 0x186c30b8adf0ade 0xb4c17188609c13 0xb4c50a88609c17) (w 0x62c56e4e0d8c36 0x26c44af8aa295bb 0x35466a889b09c1f 0x21aa58fc63b163d)) (q (w 0x2f4e470885317a6 0x2194520c5791481 0x17f45e94e11909a 0x15042a38b1f112a) (w 0x2f4e6de811b06a6 0x384e42a879310d9 0x2f4e08d85fb17a5 0x1dc2678ccf110c1))) (q (q (w 0x30944454e158c22 0x227c47688f710ba 0x22642ce8be2984b 0x225c44f889b10c2) (w 0x1e1c42f4be39092 0xb4c438886d108a 0x1e1e6128be30f22 0x25ec6f9891313c5)) (q (w 0x1e543c7874f14d2 0x2f8e2fe811a93c7 0x385413b81330931 0x2f4c6de8a7d0f0e) (w 0xe3c17983cf0ec6 0xd4c29d85470a82 0x2f8c6d38be30236 0xd4c2a085470a76))))) (q (q (q (q (w 0x21d21a9cbd30236 0xd4a3c3c85d1482 0x222208dc11b0bf6 0x2fe443e43538602) (w 0x2906463884f1192 0x237a51fca3f1695 0x7441654bd389f2 0x2fe61718b0e97c7)) (q (w 0x221a612c3011105 0x2a445874da792ce 0x165c4dc4a918ade 0x3f46bf4df3949e) (w 0x24dc3bc4d7f8236 0x4ec21880789c2b 0x1de407f8b8f05e6 0x37e2218c11b1c2a))) (q (q (w 0xb2a6fcc5370a72 0x10c40e88e1581fa 0x10c608d8dbd1afe 0x23c26bfc3011109) (w 0x28fc4794e17947e 0x386e2b888de9c33 0x2b2c5f64e1d8c32 0x126416085669c3f)) (q (w 0x388624882c48583 0x1246493849117c5 0x2bdc7108b8f0029 0x14725c7cdbd0236) (w 0x46c6de8b8f1642 0x10c42fd82f29643 0x387c590811b0582 0x10c650188848583)))) (q (q (q (w 0x102450d4b2192f6 0xb0419a8bec971f 0x10c45278da68583 0xb8c5334e1f8c52) (w 0x21940b8884c9c43 0x227c1698e189c47 0x178e2f184ec9c33 0x10c631285a70861)) (q (w 0x38966d381e71849 0x312a6e6c5fd1b99 0x17ec1ab4c4b959e 0x38a621782c09c4f) (w 0x21cc44e82d91c2d 0x38b626788e29c57 0x212c4548add10f1 0x15047134e2f911a))) (q (q (w 0x389e71682c107aa 0x3732718c5fb1c59 0x13424681d5058e 0x12f400985470a76) (w 0x133c718835506ae 0x38b416083d51b7a 0x2a163c4db1c4e 0x21c441f81710522)) (q (w 0xd5a005c8591136 0x14ec1ab448d8a82 0x21340c5887a9c4f 0x21f40c58d9c9c5b) (w 0x38c642788c71192 0x21ca719c2fd16f1 0x3f424d4e3585c6 0x38a417982c71c6f))))))) (q (q (q (q (q (q (w 0x37a66f48df69c73 0x13cc6f48b4114f9 0x127419d8e390256 0x126c1ab838f079e) (w 0x38a41638d1f05e6 0x373a5a0c2c107aa 0x2d0409584f30c7a 0x127419d8d1f0936)) (q (w 0xe3c1e782f3058e 0x38a416083d506ae 0x37844f18de29683 0x13cc3088df704f6) (w 0x4cc0958a7d033e 0x36f419d8d1f0936 0xf3c17982c7093a 0x12341aa8013071e))) (q (q (w 0xf541ab8b410a8e 0x123671c8e290582 0x2d042468b1f1a3d 0x123671482c71b7a) (w 0x12c40298ddf1b85 0xbcc1ab85371a3e 0x1234163849d0676 0x278e71482c107aa)) (q (w 0xcec1ab85371459 0x29f625688e2945b 0x4cc4c7849d145a 0xf541c383350936) (w 0xe3c32084f2870f 0x29f41e783571a3e 0x126c09583871bf2 0xf544f1811b066a)))) (q (q (q (w 0x46e24682c70582 0xb0424e833b1b85 0xb1c08d8aff198a 0x389a08dcdbd091a) (w 0xf54246811b085e 0x74c478411b8582 0x1f740f442c191d6 0x1af2163c8211006)) (q (w 0x1444ef43358ca2 0xe1e66e844a86af 0xb121c7c4af1bad 0x26a458740098012) (w 0x266218008879f 0xe3c09483cb0979 0x310c162849b096a 0x14a4efc0ff126e))) (q (q (w 0x125424980f70752 0x26964d2862693c7 0x23e2516c4b50929 0x3784313435386a6) (w 0x369c2ce8c249683 0xb226dec6290c4a 0x1c045f3455d8aba 0x370e0a1892497cf)) (q (w 0xe041c183bb07f1 0xb6411b82b69baf 0x189c0e28aae9bd3 0x37de37687a3056e) (w 0x37e632b87231bad 0x111a713c56b1bed 0x106a1c5c44b0716 0x2b400a4007800e))))) (q (q (q (q (w 0x106e1698c50815b 0x314625484a70ccd 0x1252714c7690f49 0x1ac4844e39899e) (w 0x1ae11e8d9f1a72 0xac63d082b1079d 0x286424e8d590925 0x12b409585e2879f)) (q (w 0xf3a2f1c98b08c2 0x29ba1e7c7651352 0x12b43dd4d5982e2 0x15642ba81589c77) (w 0x91c00183a30aa6 0x156611a86fe848f 0x91e38086bb048d 0x4541f28b83193d))) (q (q (w 0x28c44a683c103d6 0x1d3c6ab8a6f1696 0x1e843b289a90f46 0xf9c64f41158c4a) (w 0xd242c185108aeb 0x38f666989249707 0x32ca668c2eb19a1 0xb42914225844a)) (q (w 0x12bc1ed4cb3805e 0x14a1edc587075a 0xf142884e3f839e 0x390e1778a789c83) (w 0x6260c485b315dd 0x391622a80bb1391 0xf6a723cb830cd1 0x303a724c5870236)))) (q (q (q (w 0xf7c28f4c0f8952 0x392e1228c5887bf 0xb243bc848f124d 0xe3c0e789211852) (w 0x393e07e82c89c9b 0x24dc643877903a2 0x1a5a726c2ef1c9a 0xe9c3268c590682)) (q (w 0x1dec38082450486 0x39144668409120a 0x1b845c18add1112 0x1e3c1f785b30e9e) (w 0x11c430d8e0f0f2a 0x13dc41288070fca 0x394644e82d30a9e 0x394e3a687831249))) (q (q (w 0x39563c189010041 0x270c31385b31209 0x395e17e8825100e 0x22247298e45186d) (w 0x1b845348add0312 0x19a472b87a30f42 0x227472884a9094e 0x209440387e51c9a)) (q (w 0x22fc47184bf1caa 0xff472488e2986f 0x4f472643fd986e 0x238c2008e491c86) (w 0xd041b28696986f 0x1bfc12282430ca2 0x147a34bc4f70812 0x1a5c1d383e50b62)))))) (q (q (q (q (q (w 0x1c744448e45119a 0x11c33588e315ba 0x1e8425486e114d2 0x2d4c6a885830f46) (w 0xff461b889d1aa6 0x201c3f284711caa 0x153c27b885b104a 0x60413a43fd917e)) (q (w 0xff42a5469795de 0xd9c28f43fd91d6 0x17fc1fe4c378b62 0x393636a81e887fb) (w 0x1f94444835314e6 0x38f272cc825100e 0x39760f48e5b8606 0x23c0b64e5f8f2a))) (q (q (w 0x96c0c483410476 0x1b5453487c30d96 0x39540b884f71cbe 0x2e0c480861a82db) (w 0x10240b68e61894e 0x396472288cd098e 0x201c3f28e35051a 0x21cc0b884f7104a)) (q (w 0x5b6471885b117e 0x96c1a0823b1239 0x1b543e184370d96 0x1e8c4f68e5e923b) (w 0x102473084f7123a 0x209440387e5119a 0x238a48ec8bf09ee 0x395472c891d1c8a)))) (q (q (q (w 0x23ac2a58e35051a 0x391642d887302e2 0x3912730c4d913bd 0xff4475854b02da) (w 0x391605d838a82db 0x398e25f85e311c5 0x35a639d8d690ef1 0xc2c07e8c431459)) (q (w 0x4ec2488c6c9ccb 0x396444e8e65027a 0x398c71a828d1376 0x216c439817102da) (w 0xb020b6c54b07fa 0xf3c222875906b2 0x23ac47885a708aa 0x140c123890487fb))) (q (q (w 0x1b2c3b28a3b1b02 0xd243d187a114d2 0x20944038da90f9e 0x23ac47885a709ee) (w 0xb9c3a78e46848f 0x15c42aa8abf0ece 0x57460c87588923 0x1aec24881c90a06)) (q (w 0x10241238303120a 0x209440387e5098e 0x169c66f8e5509ee 0x238a123c8eb11e2) (w 0xab412388cd07fa 0x29c2123c4bf08e2 0x227412383fd970a 0x15c447585a71ade))))) (q (q (q (q (w 0x22fc42d854b11e2 0x189453582c0848f 0x169c41287e5022a 0x398c08ac8eb11e2) (w 0x124608a824708e2 0x5b62a5847102da 0x238c4ddc38f0a39 0x1572636c4bf14d7)) (q (w 0xa3448e455d85de 0x21cc0b88e551c6a 0xe3c4dd84cb0aba 0x23ac42d8c6d01ee) (w 0xff4439455d91c6 0x19742c3855d0bfe 0x15ac42d88eb0b12 0x152c238849102da))) (q (q (w 0x25ec3348e5687fb 0x3244728878f094e 0x227441287e51caa 0x19d2248c8bf11c6) (w 0x12fc24885ff0bc6 0x354c080889d10b6 0x15ac475854b0cba 0xff61fe889d02da)) (q (w 0x12fc1238e3b11c5 0x152c23883fd022a 0x81a0b6c16d0bbe 0xbb411681cf02f6) (w 0xf6e1ff83da848f 0x277a1fec3af1c6d 0x26c444b42d185a2 0x152e24e8e0c8923)))) (q (q (q (w 0x81a2aec0fb0929 0x3642103c177039a 0x178e02884ad190e 0x2f5248ec3250ccd) (w 0xafc15b866d020e 0x55457786230b66 0x17dc20786a102a6 0x13c408c8494820f)) (q (w 0xad44544119871e 0x169c2d6881f1002 0x12fc2b883cf0f5e 0xe9a15ac9a90e9a) (w 0x19241ae867f07ce 0x2e4c38c877b0476 0x13dc668816b0cce 0xf6c07243cf868e))) (q (q (w 0x91e2c4824681cb 0xf6e0b684bf14d6 0x3f4278812f1885 0x1de45d285d70bb2) (w 0xff424e893711c6 0x1cac3db842a8baf 0x175c50a87950e9e 0x209440387e503b6)) (q (w 0x22bc1a388eb09ee 0x26ec439816d0a8a 0x162408c865c8857 0x10ac08cc5df0bc2) (w 0x22fc25f83db11c6 0x5d44f38aa287b7 0x5445d286a70b26 0x334c3bc85830cde)))))))) (q (q (q (q (q (q (q (w 0x2b04643855d1922 0xd1c41287e50342 0x22742a288af117e 0x41a215c1db0492) (w 0x1a840a98aef07de 0x12a412184e0820f 0x256408384230d96 0x1cac53486e90f6e)) (q (w 0x10ac3ca878f0e9e 0x1f9425f81a108e2 0x23ac27b8825100e 0x151445788bf068e) (w 0x76c124889d02da 0x46c072410787b6 0x238c25f810701cb 0x41e25f88e30232))) (q (q (w 0x1bb415e8bab01dd 0x5ac3938b930d96 0x13dc4038471079e 0x8dc16c83470a9e) (w 0x1f9433386b90d22 0x96208dc82519a2 0x1d543bd86db083e 0x129c08d85150e96)) (q (w 0xb641a384f70c36 0x2ab208dc89d046e 0x194433584a9011e 0x2564207840d02d6) (w 0x1d3c39586cb0f6e 0x8dc27b811b0f2a 0x1f944038825113a 0xc942c28c4c8237)))) (q (q (q (w 0xf6c08388730236 0x151445788bf068e 0x41e47584f702da 0x12fc2c485e311c5) (w 0xeb407a80528237 0x46c25a8a2d0926 0x28ea083c4bf020e 0x1d2c264895b042e)) (q (w 0x27ac5a58d4707d6 0x209440383471592 0x23ac47885a70ae2 0x199c3a787b68237) (w 0x2afc2aa82eb0ece 0xc920acc57102b2 0x5621e7ca471202 0x85c02c86730d82))) (q (q (w 0xb0451d862707d6 0xab415a87590f42 0x22bc41288070fca 0xf3c47585a709ee) (w 0x2f9c1d1415991e2 0xb042a9862707d6 0x1e3c534876912f6 0xd1419e87950f2e)) (q (w 0x56444e8e2b19f2 0x46c45f85ff10e6 0x41c47885710b4e 0x209447588af09ee) (w 0x5b42a28471100e 0x46e1ff8e48820f 0x5663db85f30685 0x1f9431285b31c79))))) (q (q (q (q (w 0x26ea10bc825100e 0xa8442042b58996 0x233415a88e28583 0x85c3d18737171e) (w 0x25645c1851103da 0x1d741a3874d1352 0x91c2a288af09ee 0x2e3c73088cc842f)) (q (w 0xbdc72185871ad2 0x1e8431286290b26 0x151445782170e6a 0x132c21580e4842f) (w 0x1cdc5c788cd11c6 0x14442b58b530f46 0x22bc1a3874d1352 0x22fc27b889d0a8a))) (q (q (w 0x22fc10b889d16de 0x19441ae869881cb 0x2e4c1d386ff0476 0x5ac333866b0e32) (w 0x25645c1832519a2 0xd1c27b874d1352 0x132c08c8d68842f 0x22bc5c788cd1cc2)) (q (w 0x46647182f7117e 0x164c08c8b531139 0x1cd43d086250c52 0x1d740728873042e) (w 0x23ac45788bf09ee 0x11c43f28807104a 0x153c083816d0a8a 0x29e468e858c81cb)))) (q (q (q (w 0x315c32e41198866 0xe0a10bc48d1812 0x18402d881906c6 0xad666e8444848f) (w 0x12b4265844d1c0e 0x14c11684de8707 0x12ac2b581011cca 0x26a43db8a15121e)) (q (w 0xf3e20e84710e9a 0x17dc10685850fbd 0x286c21f80c30182 0x1bd438787351bae) (w 0x1d0c39186c9079e 0xa3c336865700b2 0x11944208e3506a6 0x164c2d982f70232))) (q (q (w 0x6842e386250c52 0x13dc3ae8825100e 0x30e4398363095a 0x2504444830b0365) (w 0x27745fe843f0142 0x30c3d1873714d2 0x20943f282170bfe 0x46c08384f70eba)) (q (w 0xe0c4668363095a 0x151445788eb01ca 0xbdc13d40c382da 0x2c54084827f12c2) (w 0x2844a08bdf1112 0x10fc4398dd90bee 0x2f942ff8a1b17fa 0x1bac3db89dd0302)))))) (q (q (q (q (q (w 0x1b5439b8a691352 0x2d4c3d187a10e9e 0x23341b180c3113a 0x39420e84710706) (w 0x13dc3ae88250fca 0x1514457810711d6 0x41c08a88e302da 0x8dc43540c388e2)) (q (w 0x102443d40e5912a 0x154c6c189f8820f 0x124c1c1839b119a 0x22bc25688eb09ee) (w 0x46611b877a822b 0x46e28a897d14e5 0x232a061c0c311f1 0x79c45e416d83ce))) (q (q (w 0x30e0618daa8367 0x2caa10bc1d102c5 0x11ac1508099029a 0xb3c11b8df68707) (w 0x1b4c43b43cf85fa 0xf3c44d43db9546 0x10363d1862a87d7 0x29b2215c1cf1851)) (q (w 0xfac438443f8bee 0x25fc513825687d7 0x12ae0438256891b 0x1684577820b0b9d) (w 0x356a105c93b0eee 0x16e431744b589b6 0xe1e1c5838689bf 0x157644a8e1b1921)))) (q (q (q (w 0x4e409a83870935 0x173e58d838789ae 0x2a822ebc23d0571 0xe1c66245e1949a) (w 0x2a8445045e389ae 0x462315c8b91166 0x228445188630812 0x1a66487886a8cff)) (q (w 0x91e40f82471029 0x452350cadd1111 0x137c4788571149a 0x238c31e84cd1c76) (w 0x137c47841158186 0x8f436587951462 0x137e16983111112 0x45445f8409198a))) (q (q (w 0x133431e85cf119a 0x23ac27b80c311c6 0xb645684115913a 0xc3c08a45cf847a) (w 0x2fac3ca41158186 0x30c08a8cc48d4f 0x126a08ac0c3193a 0x4bc27846b98796)) (q (w 0xb4c2eb44f18bb2 0x522ebc8971106 0x1b72364c30f13be 0xd8c369cadd127a) (w 0x1a8635088ea8e33 0x81a3a1c1350c6d 0xbc40bb81630362 0x155c07d85ff002a))))) (q (q (q (q (w 0x321c4c5855b0abe 0x363a0d8c4ad0926 0x12746ad4207875a 0x4bc09c80de8ab7) (w 0x1d9e27f8b4e8abf 0x291424d83cb0929 0x155c249407780ee 0xf047204557871e)) (q (w 0xc6410486be8ef3 0x221c56e88588413 0x88c2d08a7e8d7f 0x16865d088cc8447) (w 0x2cf419480710669 0xae415b86cb02aa 0x1f94444823d05f2 0x35ec3434335900e))) (q (q (w 0x324417c8d7692c3 0x22244bec23d05a6 0x1254071896113cf 0x82c169833493d7) (w 0x25843a786e91382 0x373c3ca87970f1e 0x23ac27b849d0c2e 0x23d42bc889d0a9e)) (q (w 0x15e444e80c313d6 0x1b2a4f5c11511ea 0x1c724fcc9610422 0xeec1ee8c9f0cae) (w 0x1ddc3b485cd0ece 0xb4c3cb8e170446 0x165441288071922 0x1d9e478856d11d6)))) (q (q (q (w 0x227423888f513d6 0x23c25549eb822a 0x180414a86968957 0xc444758a690b26) (w 0x18cc32381b10186 0x270428883350622 0x1e3c111874f0dd2 0x15e464882d30f2a)) (q (w 0x4542a4889d11ea 0x30c2a788eb09ee 0x23d4238876713d6 0x368a061c115113a) (w 0x220c2b88347047a 0x45645c88c71152 0x63c4a080731209 0x147c2908a6506ce))) (q (q (w 0x1c1c49d83490682 0x13dc20486c30bf2 0x1c644264073847a 0x38ba0d8c8a110f6) (w 0x17e449d86e713ee 0x6c46cc43358d86 0x1d6219ac3350812 0x38c468683471622)) (q (w 0x1a5e2c988a31166 0x2b3c44b811511cd 0x21e45ac8d48822b 0x21da0d8c1b1047a) (w 0x6c4424888d1a52 0x1a5c08a83350bee 0x127409784f308da 0x2b3c2a1854109e2))))))) (q (q (q (q (q (q (w 0xc442ec85930c72 0x18e431785e30c66 0x13c606185fb0186 0x2b3c19a81b11129) (w 0xc442c988c5022a 0x18cc2f185430a82 0x13c406186390c5e 0x13c64a48c90866b)) (q (w 0xcd606185fb0669 0x176645d85a71181 0x178e45585a71161 0x2d32157c2af10e9) (w 0x1e943138dd3068e 0x27dc3ac893b0e9a 0x169c4644697959e 0x33746934719919e))) (q (q (w 0x115c4e48767888a 0x21942b885ce8f4b 0x223c45d887b109a 0x27ae1a38d949283) (w 0x178c4fbc5711add 0x289e45588b1111a 0x22ec46085d913ed 0x74c70c49f7911e)) (q (w 0x2d2c3a5895b06c6 0x1c646b741d3868e 0x15c40e988cf1122 0x1c666258c7a83a7) (w 0x365c157828d1cbd 0x2f0c38c85830bfa 0x395420483630d2e 0x215c4648adf1bce)))) (q (q (q (w 0x23cc3ee88031042 0x289c4fb834703a6 0xcd42a185410f4a 0xd1c6e341d38186) (w 0x225c47388b91152 0x17ec061854103a6 0xa2c0d441d38186 0x22520d4c031060a)) (q (w 0x74c2b885a71ade 0xcd447281d311be 0x74e0e988dd03a6 0x147c40885b11249) (w 0x111a157ccb30dba 0x150c6e643358ece 0x169e06181d313ea 0xd8c1b088191249))) (q (q (w 0x13dc6598189055e 0x2b8c2d98e52855f 0x26a437f87b719a6 0xbf427b87590e9a) (w 0x30a38cc3631786 0x17f433a47678bfa 0x289e1a381a893ef 0x5c43bd874b12b1)) (q (w 0x1b4c4164a3b846e 0x1edc64b82ae8da7 0x256c3308b3f1caa 0x1c5c3de874d0e52) (w 0x2ecc0d4870f0e1a 0xd8c17e84f70da6 0x8f463b42af868e 0xa3417e8e4c8da7))))) (q (q (q (q (w 0x1fe442688650f26 0x37da38bc7c9102e 0x1d642b58aa10c46 0x2dcc5d687070d96) (w 0xd1c27b804b046e 0xb4c522c40906c6 0xa3411b8a6694cb 0x2994535c84f10ce)) (q (w 0x150c38b82d309ee 0x19fc5ba886294cb 0x150c2a08a651096 0x129c72f4a6589ee) (w 0xb8c2e58bc30f86 0xd8c1a38e55051a 0x1fd444688610bda 0x2244424888f1b32))) (q (q (w 0x1d9c53287c11026 0x169c3d2854309ee 0x17ec061854103a6 0x27d447285a78186) (w 0x21d2532c0c303a6 0x1e9452185fd1476 0x150c42e88c114ca 0x13dc44f85411162)) (q (w 0x30c0e989f50b4e 0x1d222d3c0c30bf6 0x20ec14580a50192 0x32644b823d118e) (w 0x124652989e10921 0x3804709828d1c99 0x20043ec8855112e 0x150c3a4c86d103e)))) (q (q (q (w 0x27d43b380c311da 0x74e2d380c303a6 0x227a2d3cdad1439 0x106c4264a3b9b4a) (w 0x29b61a38dbe94cb 0x79c46085a71161 0x2a1464845a78af2 0x18ae2bc888f0c56)) (q (w 0x2232113c22714fd 0x36d253cc8911a92 0x2b0646088b1068e 0x6cc45683470ead) (w 0x22c23abcac103ce 0x2392560c8c1068e 0x18ca568c8e103ce 0xe1e19a860f070e))) (q (q (w 0x2b8e6f0859511e5 0x2c464588cf3119d 0x290a58ac3d90b21 0x8dc3658d9b138e) (w 0x1e3c3a7897b1a62 0x271e51d8e0d0f2a 0x2cae6cd81e71485 0x1e1a59ece0311ed)) (q (w 0x1e1e59e8a3b03ce 0x6e24a9c28312a5 0x16141df84a9182a 0x1c1c4e38d850f42) (w 0xd1c17e823716e6 0x366c456887109ee 0x23dc3f08823117a 0x28ec2d38a3b1196)))))) (q (q (q (q (q (w 0x290c1a387068373 0x79c2bc88c11162 0x1e3c30e43bf89ee 0x1d9c0e987868b4f) (w 0x22f452288ac938f 0x8dc1df88cb11ee 0x28ec1dfc04b05b2 0x151c30483350eae)) (q (w 0x271e0e980c3138e 0x1e3c3a78a1d0cfd 0x15e427b8c910f2a 0x22dc4708895148b) (w 0x22f4708888e967b 0x102407286ca967f 0x344a5a7c4f7169b 0x2d3c5bac867046e))) (q (q (w 0x15e42a38c910f2a 0x2cfc4708895169f 0x2b5259ecb3d0a8e 0x391406183350c1e) (w 0x2e8631588bc9727 0x366c456899910e1 0x266627b889b1196 0x26642bc8a4514f1)) (q (w 0x21c253cc5931742 0x226c6cd885916d2 0x68c4224ba189ee 0x1b2c4e08521046e) (w 0x2bb43ca874f14d2 0xb4c2bc84f71922 0x21820d1cb750812 0x15e40d188491b72)))) (q (q (q (w 0x2bb62c98b3f1742 0xbdc3178a790a8e 0x2e4c59e8b1f0c76 0x271c061876703a6) (w 0x2dd62c98d14967b 0xd2a4ccc99911c2 0x194082833d068a 0x1e546d98a3d19fa)) (q (w 0x2284488828112fa 0x205c3fc886510f6 0xb4c2bc8d3f0f92 0x351a1a2c4f7148a) (w 0x22341a3889516ea 0x15e41a28891111e 0x30c3b381d31332 0x21ea1a2cb3d138e))) (q (q (w 0x223c432884d0b9e 0x173e31d8b4e8697 0x266631782f715d9 0x15e41a585cf0c66) (w 0x30c2a38cf11742 0x2cf44e381d3068a 0xe1c06143458ece 0x29c469c88468697)) (q (w 0x32443ca874f0dc2 0x34fc67888e10af2 0x284699863b0e7e 0xd141a585470716) (w 0x74c06189c7167a 0xbe403543458ece 0x1e0b5800680d7 0xd1606185fb0689))))) (q (q (q (q (w 0x29921c3c7850ef9 0x24f4382438b95ea 0xd1446e45cf9c62 0x12a40438c7e8e0b) (w 0x10246798343084e 0x2ea4463851102e6 0x151c45487a5068e 0x1e543a7872b0f22)) (q (w 0x1f64061857919f2 0x74c474881f1002 0xd144768345112e 0x22e43b3886d0e0a) (w 0x164c20d473f868a 0x2154382863b0c5e 0x15e439f80c3112e 0x1e161a281d311d2))) (q (q (w 0xa042368c551075 0xc44097888307a2 0xd2c1a388c70c76 0x2c7c3c285471152) (w 0x30c45c81d30e0a 0x21b416c82370e7e 0x74e1a288970ece 0x30e0e985fb0185)) (q (w 0x295a0e9c56d1661 0x307c45343458ada 0x21745218ad88697 0x2da2382c8751162) (w 0x30bc211473f89ee 0x1e1605c89848ecf 0x1afa49eca571089 0x226c47488711336)))) (q (q (q (w 0xd1c3b346bf90b2 0x164c183498589ee 0xd1c5508d850a22 0x102427b86c31266) (w 0x266e1408996860f 0x108c12182451959 0x16cc39586cb0cee 0x26c470787950b62)) (q (w 0x32224e3c40909ee 0x291611e86ff0dbe 0x334c01085b31781 0x1e546f58a5b121e) (w 0x3945b986cb0f42 0x231420485fd10d6 0x22dc40e87ff0faa 0x237447284f7112a))) (q (q (w 0x29961a38a3e94b7 0x234576cc0503d1 0x1b8469c4af5851e 0x28459ec1e91663) (w 0x117c44084470502 0x39457a8839179e 0xbf452d85fd10d6 0x22dc44a88e505a6)) (q (w 0x296e3ea87ff103a 0xe625a7c6cb03d1 0x11bc01a8d1f1a46 0x2da6061845f066a) (w 0xb64142808d17fd 0x21c4443883f0f5a 0x2b4446e47ad9a7e 0x2dce4a688ba95a3))))))))) (q (q (q (q (q (q (q (q (w 0x2dcc204894d1191 0x1e543cb86cb0ed2 0xcdc4bb855d16e7 0x34fc1cd83cb0766) (w 0x4e4188849b092a 0x18e431985fd026a 0x25142c989f5159e 0xe6c24d4b7594b6)) (q (w 0x2dce69f8b73026a 0x2e4e11e8c4515b9 0x10245d0ca1f1221 0x394462886b09ee) (w 0x2dd445b88dd11c2 0x14441948006974b 0x1b2c1478c3b1382 0x1e54419874f0daa))) (q (q (w 0x13dc488823716d2 0x22f459f82d30af2 0x223c3e487f910ca 0x2e9421a8b7508e2) (w 0x15e41478d60800f 0x394435883905a6 0x117c003889511c2 0x296c5ba8a0b066a)) (q (w 0x2842003c8dd174a 0x15e436587df0842 0xb4c54387ad0f2a 0x1a19acd3f09ee) (w 0x5944ac40078bfa 0x78c4b782b88843 0x26a437587b71362 0xa2449886df0e9a)))) (q (q (q (w 0x22cc27b82d3047a 0x20cc1a8887b1142 0x1eb645c87c9102e 0x12c5b9855b150d) (w 0x2c7c4fa89450b26 0x156e31f861508ae 0xbf40f48a69060d 0x1fb44058831106a)) (q (w 0xbf40f4496f9086 0xc1c52188190ff6 0x1b5449d877b0cfe 0x23412a86d70da2) (w 0xb4c27b801912de 0x1fcc17e8af48033 0x222c41687bd1022 0x19fe16980190502))) (q (q (w 0x219c4b7c4091489 0x19fc43a885f1056 0x115c2348d3f0ab6 0x13dc31f861508da) (w 0x204104455b8bfa 0x175c0f182b709fa 0x1bdc25484271462 0x1ca44d486eb0dfe)) (q (w 0xd1c36f86e10922 0xa2411e84091262 0x231c45482d305f2 0x1eb42ad883b1106) (w 0x1854234845708da 0x11c400380c30c7e 0x12461888b1e83c7 0x30e44ee81650bc9))))) (q (q (q (q (w 0xbf40f4855b94d2 0x230414783630e2e 0x1fe441988a11166 0x175e01c87c9102e) (w 0xc1a00cc2370031 0x20d420485e59796 0xa3c33fc4f71062 0x175e11b85d70032)) (q (w 0x20ec4768e0115e9 0x1f64400881f1172 0xb4c11b84910bae 0x115c23485fd0096) (w 0x30c31f861508da 0x222c1b186d28baf 0x290c45888cf1086 0x1c2eb81e28da7))) (q (q (w 0x20b411e867e83c7 0x21f4513884e8baf 0xa44011467f93a6 0x1d3421081be8047) (w 0x317c39a88490302 0x13dc0528a2b062e 0x2f0c72f442186c6 0x1cac2c185851417)) (q (w 0x26d4147889f0cb2 0x21dc0258491011a 0x204c3e080390842 0x13dc236882f0fea) (w 0xd1c22b889106c6 0x18fc30a8469111a 0x78c44b888f1b32 0x18fc061861508ae)))) (q (q (q (w 0x11c43d641e3800e 0x15c44fa88ba8843 0x213411b8acd1182 0xa6414e88650e2e) (w 0x11a422b846d0842 0x1eb616988b904fe 0x20cc49889a70dbd 0x25044fa88c0934f)) (q (w 0x223c15282a70e2e 0x13ac24e89a69283 0x8f44a084210802 0x9fc31f887b06a2) (w 0x22cc44787ad05a6 0x124446043519172 0xd4414c829d0e2e 0x34e443d4351911e))) (q (q (w 0x1c5c0f4829d0dc2 0x345c11b88c105fa 0x111c05085fd0096 0x223c13f87ad06a2) (w 0xd463fc88170f92 0x1d64498830710f1 0x102427b86ff0dbe 0x34fc15181b08843)) (q (w 0x251417b85930842 0x9fc31f8b1f13ea 0xabc42341b189ee 0x34fc11e82a310f2) (w 0xabe36982fd0842 0x175c27b827f0362 0x6c631f846908da 0x1ba4433806b0a41)))))) (q (q (q (q (q (w 0xcb41b0895b122e 0x2b24383874b0546 0x164c6868b4b0b9e 0x9fc4fa89451192) (w 0xd1c40c87cd09ee 0x1ae43e82f9047a 0x19fc57a82a310cd 0x8f417c806b0da6)) (q (w 0x1fec4e9887d05a6 0x175c0d887cd1032 0x18fc061846908da 0x13dc00381e306a2) (w 0x100438d85d68363 0x4bc27784f3093a 0x17f402582d31a7e 0x1712196c63f163e))) (q (q (w 0x6dc2f885ef0b12 0x18fc20084eb071e 0x6dc15785d6836f 0x9fc31f80c3065a) (w 0xccc6f242af89ee 0x35462d832d872e 0x18fc20089b709d6 0x10841838e2e8843)) (q (w 0x34fc37f86df0eb2 0x102415782a5054e 0x13dc1a8863f0186 0x13cc0978b1e855f) (w 0x18fc183c401036e 0x219c151884e8b8b 0x1ac4678af50352 0x20d42e288a3068e)))) (q (q (q (w 0x20643e6863f0186 0x8f417c82d30ff6 0x29ac451406b90fa 0x1ac15282a70842) (w 0x13dc0d882af05a6 0x1c0f183510186 0xa8c064885480d7 0x20ec1a38c5510da)) (q (w 0x9fc234846d1152 0x389c30c40c9918e 0x1bfc56789f511da 0xb4c36f86e11352) (w 0x23b44fa81148353 0xa9415384210e92 0x3240d489311076 0xb4c17c823d0812))) (q (q (w 0x30c0358883118e 0x78c1a8827f0c7e 0x26d4430406b800e 0x212439a82a30e52) (w 0xd1c1b183171456 0x223423483068193 0x18fc061882f0192 0x2232064c891112e)) (q (w 0x218469f88491c42 0x11b415282a70842 0x366443b84f70192 0x9fc061806b112e) (w 0x1ae00381e306a2 0x62425484a71ca5 0x2ecc38c89c70e1e 0x21d442283631786))))) (q (q (q (q (w 0x1fc4407882b10c6 0x102424880190f72 0xd4413f863f0186 0x1c2348299053e) (w 0x3260f1806b053a 0xd440648a6b13a5 0xa64169829d000e 0x32627b81e300d6)) (q (w 0x12c24881b70031 0x9fc31f80c30192 0xa6414f800706a2 0x319a00cc1e300d6) (w 0x31a4454833b08d2 0x20ec20482370046 0x64463886d10aa 0xa64003835105a6))) (q (q (w 0x1ac3df829f053a 0x12440db401983c6 0x20bc011888d08d2 0x646cc88611092) (w 0x1ac14c829d053e 0x1c0f183510186 0x100409684f28033 0x6422b84470f4a)) (q (w 0x223200cc0070c7e 0x1ae424882f0046 0xcec1ac83f10721 0x11a4288851f0b9a) (w 0x18ac3a78a690eee 0x18642c987950f2e 0x2304169863b0c5e 0x22f40d984f70af2)))) (q (q (q (w 0x1c061888f1172 0x333443840c98032 0x15e447b883f110e 0x34fc36587951922) (w 0x18ec2fe81158812 0x32400c80c30c2a 0x20fa0d4c00708d2 0x38c04684951516)) (q (w 0xbdc02582b904aa 0x1e543688115163e 0x34fc365877b0dda 0x1c2fe840905a6) (w 0x9fc27b80c90032 0x28f208ac4f70352 0x1e5402586d5091a 0x8f414486191b66))) (q (q (w 0x21f441a857905a6 0x45446588190ff6 0x45627b80c90032 0xa743c38999163d) (w 0x1c06186150bfa 0xfac47b41a98032 0x36bc648856b0af2 0xb4c11b86cb0f2a)) (q (w 0x1e1a0d8c5fd0096 0x6c20f1c29d0532 0x6a40d8c63b1656 0x6427b81150533) (w 0x28d208ac00708d2 0x384a157c23d0512 0xc1e30a85fd053a 0xc5e169823715e9))))))) (q (q (q (q (q (q (w 0x23b470083518096 0xabc44183070c76 0x18643ca86d50dc2 0x231c41d857905a6) (w 0x1f64400881f11d2 0x32400c80c3022a 0x68a08ac00708d2 0x1afc3c3862f0b26)) (q (w 0x30c30a82a7054a 0x1c23480c90032 0xcb41cc41a3822a 0x6c40d1432d89ce) (w 0xa6427b80070032 0x1c234801909ee 0x185419684948347 0x38c42a82a7006a))) (q (q (w 0x11a4441897d18f2 0x15e4648879b0cc2 0xae41968bae8363 0x384c11b8e01006a) (w 0x18ec2fe804b11da 0x1b5437481b1060e 0xb4c64887950f1e 0x4540d188e90af2)) (q (w 0x6400380c308d2 0x17f453c862e822b 0x68e00c85fd0372 0x68c31d83bf0ead) (w 0x68e08a8019000e 0x25f415b8065030d 0x1e3c37482d305f2 0x26d441d41879922)))) (q (q (q (w 0xc1c2fe846d10da 0xadc0ef8b8c8363 0x23b454e8e011842 0x61c44181b10c76) (w 0x109c2fa84fb09fa 0x25ec3748ba90a22 0x1e3c3a7872b0daa 0x324425484a70f2a)) (q (w 0xb4c204834719e6 0x23a446388a90af2 0x68c3ec8801103e 0x6400380c3022a) (w 0xa9c41741158192 0x33c469f82e30e36 0x9fc2fe804b093a 0x28ec31d861509de))) (q (q (w 0x11a40d4812f112e 0x18bc2c98d49111a 0x28ec4488b1f0c76 0x30c08a88971a6e) (w 0x3260648019000e 0x8f416c828518a9 0x61e0d988c0822b 0x4cc24a849d066a)) (q (w 0x9fc0f187871612 0x18542fe804b1a2e 0x115c22380190186 0x2cf20d1c0c9000e) (w 0x12c0d4c23d0502 0x20144118887071a 0x21d20d8c8f70fc2 0x17f411e87951662))))) (q (q (q (q (w 0x79c2bc888b1922 0x68c31d80bb0362 0x115c22380a10032 0x34e20d1c0c9000e) (w 0x17f402588831a7e 0x32920d8c457060e 0x207c4008dbd1842 0x6e64768e0111d2)) (q (w 0x207c40087d906a1 0x38040dc8bcf1076 0x25ec0d8863b11da 0x1e543c786d50dc2) (w 0x23a445c85791922 0x6406184710346 0x115c22380a1086a 0x1c3d280c9000e))) (q (q (w 0x18ec69941a38192 0x6e644b8a3b0363 0x6c622b81b1088d 0x115c22381a30371) (w 0x1e00380c90032 0x11a430a8421036d 0x13dc2f240198c7e 0x48c09f40c98812)) (q (w 0xa04144882a8347 0x6e617e8316836f 0x18520f1c2a70c29 0x78a14cc46d054a) (w 0x11bc4e8430788da 0x234142892e862f 0xcd658288b2865b 0xd4612a81190da1)))) (q (q (q (w 0x23121c6c4030be1 0x21ea1dfc8b70812 0xfae4598833055e 0x1bfa210ca591105) (w 0x13dc46e448d959e 0x139e50f8e0c8923 0x36722e2c0650579 0xc822d5c5ab031e)) (q (w 0x1f6a2e7c05d00be 0xedc64f45d7840a 0x15d61db85748bcb 0x38ca0d8c4cb0361) (w 0x10046a1462b855a 0x1afe2268dfc8cff 0x2b8a1e4c2370791 0x8d469c46d38a36))) (q (q (w 0x1c6611b8cfc8e2f 0x360238dcd4d01b5 0x342c025474989fe 0xd9e1b38bc28eaf) (w 0x14021c3c281070d 0x3fc1684501805a 0x1e1e3108e1e85a3 0x9a20d4c3010351)) (q (w 0x18c2134c26b014e 0x18ec3d2c62f027a 0x18ba3dcc5bd0f5b 0x1b4a3dfc5bd09ba) (w 0x102c3d446d38b8e 0x7de09e81f68f53 0xcb2007c00f0f09 0x16043f3432d846a)))))) (q (q (q (q (q (w 0xac62b782b08f0b 0x282a3edc2e315e9 0x1c47147e78812 0x18f426f8634908f) (w 0xd9c48244df8b72 0x137c47c8aa30b66 0x15c42c288f10cd2 0x23d440388250fca)) (q (w 0x1b2c3d1884711d6 0x18644d883c519a6 0x102411b877b0f1e 0x227416788bf119a) (w 0x1dec3c78911000e 0x227411b88cd0812 0x2cb226fc007117e 0x174231ac46b0802))) (q (q (w 0x137a1f0c3ef07c2 0x137e00388eb09ee 0x1b2c3d18b5311c9 0x136c45b88c50812) (w 0x137c44a84bf046e 0x211e147882c8ba3 0x2c1a497c41f04a9 0x2d0a4a0c13b0262)) (q (w 0x2884421499992be 0x17bc1e985e8934f 0x174624885d087a7 0x313a4e3ca131085) (w 0x133c2e849d188d2 0x150c0f144df89be 0x14062808c8e8ba3 0x1b724e9c4df1a75)))) (q (q (q (w 0x1cac2124a0b8eb2 0x274e4e988e2944f 0x28d627b823d16d9 0x52522c30f0c65) (w 0x75252cc3af03a2 0x296652c83b30026 0x12f4164812705a2 0x126c1e58b3506ae)) (q (w 0x1a5a1e5c0fd092a 0x21ec2ec88a10602 0x274a2ecc8b31172 0x1e452c46978796) (w 0x126417a804f024a 0x4f459a82cb1886 0x1a5c25c81370276 0xa045a7412593a6))) (q (q (w 0x1cea24cc2350602 0x18a431282f70b26 0x9dc68c827c8d2f 0x310c68d807893a7) (w 0x167c33b4a598972 0x105462c86510a3e 0x29a411a86cb0826 0x296e1ab8b14882b)) (q (w 0x1b22535c235143d 0x3f45f184db07fa 0x8d464746c9861e 0x2134146887b1c5a) (w 0x2a2e11a86ca94f3 0x126254ec4db1489 0x140611a82810a02 0x4920eacc4303a9))))) (q (q (q (q (w 0x61c45c41258bfa 0x2540558078830f 0x2ae20489fe80f3 0x32b24ffc2410ca1) (w 0x1b2c2118241047e 0x81417a4ac98e56 0xbd60468688840b 0x2112344c2811451)) (q (w 0x2382514c281050e 0xd2e46f88b70696 0x1252566c29d15f5 0x21aa571c49b1a7a) (w 0x2bd647088df17f2 0x2c16419828910f5 0x1f6a58ac30104d5 0x5940de4b2b846a))) (q (q (w 0x10c46128628965b 0x17f426c83ca8863 0x24bc30d4b31824a 0x265c4d489cb0dfe) (w 0x8d417183010502 0x2cf62b8886e925f 0x2f1a1e5c5fd0795 0x337c43c4b3f846a)) (q (w 0x178e45485e31096 0x214a5a5c22f0be1 0x2b7644a888115ba 0x49459884d9000d) (w 0x200c4108924824b 0x1342c847dd8fba 0xe3c71c4b31809e 0x2d3e07e830b1886)))) (q (q (q (w 0x3f44ef8be30029 0xa0452849df87fa 0x37bc4414b69846a 0x175c1644b6d9116) (w 0x20fa5b9cddb039e 0x33ea5bac83b03ce 0x5b44634ba5846a 0x2eae6c1855282db)) (q (w 0x29ca083c10710f9 0x2e3c4554bad8da2 0x2e3e39b88bb11ce 0x278a5d9c56f1be5) (w 0x80c0bf49e3871e 0x7cc0fe82c28407 0xb8c6724bc1845e 0xb8c5148b3e9787))) (q (q (w 0x22c4445887510ba 0x35fa514c8ed1182 0x1d3c4f54b3f8ae2 0x2c0e581862893d7) (w 0x29046128b3f1a91 0x2f1e4f587a30c4e 0x10c451f8b8f0f45 0x178c2ec83471482)) (q (w 0x22c453288f28863 0x277a218c4311182 0x8d45b54a41899e 0x210c171832c94cb) (w 0x2304467888b10ea 0x326c5b9855696d7 0x4925b9c4cf01fa 0x2dcc0924b4f969e)))))))) (q (q (q (q (q (q (w 0x2e3e07e800896e7 0x147602884af0a39 0x1b2c71287a31681 0x2d06567816d0812) (w 0x2d045218ba111ed 0x2b3c5a78b6d046a 0x2d060c3804b16e6 0x3392325c64b0f41)) (q (w 0x158c5b582cd0b26 0x73c2c4849d0592 0x277c2ab849505ee 0x150c183455781fa) (w 0x127467343078c7e 0x277c24a82c905ee 0x155c1838a2901fa 0xbcc1bc85930cfe))) (q (q (w 0x16246ef89210ac6 0x4945a789bb039e 0x622abcb410bfa 0x7e472740198a82) (w 0x2f0c2c985e9040a 0x1274258838f045a 0x2e3c17b8b6b1936 0x17f40258543060e)) (q (w 0x2d3c0928b410c7e 0x28fc31182c683f3 0x2f1c1718d0f0862 0x178c2ec89eb068e) (w 0x645a781f905c2 0x17f402581250aae 0x6609284cf1682 0x111c07e81390011)))) (q (q (q (w 0x6409284570996 0x137c26580068033 0x66092804b0032 0x215a0fcc1b7108d) (w 0x1dd43ca8a57152a 0x1c1878b1e858f 0x1e00c8125099a 0x6629681611c29)) (q (w 0x22ea170cbb711c9 0x1704295438f8b2e 0x217401188428863 0x155e46088b110ea) (w 0x189a2ecc3371c6d 0x13e42f1c5531c52 0x2a4a2b6c5970ada 0x13c599467f8d72))) (q (q (w 0x1e844d48e1c8d73 0x3fc33f89368eeb 0x211e1858a408cff 0x15e43be8c0304e5) (w 0x60467288f71116 0x15e463849218096 0x24de67288f710ba 0x24842978375160e)) (q (w 0xb3430f804b0b26 0x4bc215849d013e 0xe2416882f70272 0x73c1fe8a41002a) (w 0x17f44dd804d108e 0x2722215c0070796 0x4e404f842b08be 0xff4520801505a2))))) (q (q (q (q (w 0xf2c4dd85fd009a 0x180c23684f28857 0x54168812f013e 0x1342fe83fd1482) (w 0xf2c28e84051376 0xb46003842b0a76 0x164c0b18197126d 0x1274166861f0402)) (q (w 0xbdc07e84950592 0x26ec026804b13be 0xb440e883cb000e 0xb4609783d08403) (w 0x10c433f85d90029 0x2e3a1fec201000e 0x180c30483d1025e 0xff4003853b0796))) (q (q (w 0x10166ae8d5e87fb 0x2b8a215cd071115 0x4c100851d81fa 0x16242b1420187fa) (w 0x16dc4dd83fd839e 0xc1c6728b6a8bb3 0x14bc17b830b033a 0x38dc07e83370012)) (q (w 0x7f42eb85e90b26 0x10142fe863f059a 0x326c24e801513c6 0x14d41e585d90cfe) (w 0x2daa004c0070402 0xc2c0ce83071786 0x3f4162804b05ee 0x17f4295852f0b26)))) (q (q (q (w 0x19fc64d849d080a 0x80429a83cb0bb2 0x38dc19b8009000e 0x8042ec867f002a) (w 0x1472004c3cb000e 0x8042ec80090026 0x233a004c3cb000e 0x1b2a0fec8c1134e)) (q (w 0x8063a78517049e 0x22c21c7c38f1179 0x230447b88f3183e 0x1e3c3a7897b0f0e) (w 0x133c00443cb8f2a 0x7560ea82ca8a3b 0x175e00480fd027a 0x1e3c4bd862511c9))) (q (q (w 0x2fb424e88e113de 0x29622ecc4bf075e 0x1762301c13b027a 0x2fb452d85610b26) (w 0x3f43018015075e 0x175c28e85fd0012 0xf2c5a2890e8a3b 0x211418081d28797)) (q (w 0x21c443a886f10be 0x170400c43cb8796 0x170607e813d17c6 0x4f44a38be30795) (w 0x14f429d860b01fa 0x1c2fe851d0b82 0x12e21e5c009097e 0x541d78bed166a)))))) (q (q (q (q (q (w 0x363407b84cf0c06 0x17f42eb85b707fa 0x147600380090796 0x23ca2e0c7750c49) (w 0x7142c985c1157e 0xb2c5f18019059a 0x133c07e813d0972 0x1c1e585350a3a)) (q (w 0x155a004c009097e 0x29ec31240199486 0x147637086888797 0x2426d830f171d) (w 0x232467988aa8b83 0x333441745d78b2e 0x1766430888f10ee 0xa74301c93515d5))) (q (q (w 0x384c44b460b8332 0x1dd656e88dc8cff 0x1e1e13589c51aa9 0xaba423c57911c1) (w 0x225441c8af51806 0x1b7a437c8c51102 0xabc490c2d31602 0x231444088951072)) (q (w 0x8d41408bfe926f 0x2da24a3c2e304e6 0xa3441449a785c6 0x2716099827c9377) (w 0x237c49e8a9f10a5 0x5f60ec817c927b 0x1dcc4d482731ba9 0x766163874f127a)))) (q (q (q (w 0x237a139c5bb1289 0xb1e3cb8769129a 0xcdc654493d9bc6 0x4d4571849b0026) (w 0xcdc29549458c6e 0x18dc09a8ae30936 0x278e0998ae293bf 0x2a724f5c57111e1)) (q (w 0x262a514c5fb0c8e 0x136c5148a4181fa 0x16ec18786369453 0x368252cc4db1452) (w 0x2bfa53dc4db1482 0x17ec64e4a93861e 0x2a7e6ee8894952b 0x2274444895310e5))) (q (q (w 0x17fc504495390b6 0x2b763a184949413 0x1d946d7894d15bd 0x13c44f4494d9352) (w 0x164c47888f5113a 0x124c1cd8b4515ba 0x29f42fd8a9514b2 0x17ec50444f18bf6)) (q (w 0x13c652c84f10a72 0x191a47fc8ff0029 0x2272504c62f0bf6 0xcdc297819913ce) (w 0x295c42d48ff91fe 0x3ec47f88f513cf 0x164c5a2894d0ee6 0x356c31986370c7a))))) (q (q (q (q (w 0x262c24980e30736 0x29642fd8da1095a 0x2822278c4f1152a 0x7340ce48ff8b7a) (w 0x4d41888563145a 0xaac29585390bbe 0x18bc6dd88ff06ea 0x13c42de84db15fe)) (q (w 0x262c09a8afe8bbf 0x13c627885df099a 0x262a2efc1330895 0x368426b8df10266) (w 0x3ec57144d789e2 0x8b40bd81c289e3 0xabc160885a82f7 0x1d0a160c8890d42))) (q (q (w 0x2eac58647438b7e 0x282627f85950ade 0x13bc15784651081 0xae4376812b0dc2) (w 0x2224169823d05f2 0x18f45208ad5113a 0x23ac4668a0911ea 0x135c2fd88af11e2)) (q (w 0x124c1cd898b01c6 0x1afc26d8da1095a 0x3684256849319ba 0x9da35fc4db09ae) (w 0x32ec0f04a09852e 0x6044ee41e18b02 0xddc0998976945b 0x37ea520cc87092a)))) (q (q (w 0x12541d680f50cba 0x1afa52ccc870926 0x15e46b94a7d8d92 0x22742bc897c95bb) (w 0x262c07188f514fa 0x368454a89611112 0x24ec5504af58bf6 0x2bd42bc85931b62)) (w 0x22bc47588f5113a 0x17ec26b8a41119a 0x368435f8a7d095a 0x4d7952a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,136904634491092),(4,1144051209248342203),(5,72542412176413472540459100),(6,9445854494552153841833),(7,8486470648993630453907),(10,13020446866),(11,118210252177591),(12,628938225310642868455247904894),(16,3113005),(17,3136315827835799674905),(18,1085498367583641769),(19,831994842449396930543895257113),(25,145138219417609),(27,11275534473),(28,13423018121),(29,13423149193),(35,15089778950057228369924),(36,1540278906820091926),(37,2039860),(41,13691617436),(44,1824000733125672966),(53,495232236963554792860790767669),(54,101716705083529),(57,149742188112459636722977368833428652343300),(58,98966449619093),(59,1053964373293457555),(60,99516138332307),(66,1121527164602491046),(68,11363446580123690835993),(72,10182836931263069331474),(73,10182981046451145187346),(77,23575750731574232662278150),(78,534854176828936405283429826696),(79,954862087519273109),(84,193134968324292674196049362950),(85,3468402264857574424596),(86,873798943896707223),(91,118210520432791),(97,1049465171914481850),(98,13208364209366475989071),(100,633898146454499650953439420466),(102,855784545655660693),(112,7969822190145161461781),(114,123157786034227),(116,15121510078609214046209153087049875460),(131,963886880704323638),(134,1441185969377509405),(138,26297272829387929119268889),(139,130869614444426742494085140),(140,1860040527677186101),(141,3615868116210773565476),(146,1121522766086627540),(162,158331889221656),(164,1715922041402204228),(172,1603468390025502793),(175,12483649701),(179,1878054926186668087),(182,1080990368768450646),(186,10773132750418941878306),(189,72846340749793457857699976),(190,4787228079226556299447896819171490),(191,98967590576290),(193,14647174186978827886626),(195,1144046262184214612),(196,1612358492499599401),(200,10846928735012546469922),(201,10847144907794660253730),(209,8191349768708831789206),(210,970644126849359521332597170201),(211,1333094629511577608),(212,314454603663706456588707479556),(213,1333096279584350225),(216,1148554809278423255),(217,1080980467325132884),(219,98966247514167),(220,314462461829107905917286924292),(221,1474612),(227,1914088669464338473),(233,572019282264178729),(234,1053946778960019610),(236,4868357728521273942668629508980828),(238,1342104578082299938),(240,508940846713208877),(241,9445854489604351402137),(242,96725429042773705840017453),(243,8523751527),(244,1039908018682140691248810344452),(248,128452353101016640017219620),(250,1720444884026613847),(251,128657827258530),(252,819754098428944437),(254,841876001399765426124029132853),(256,127243427452557489923858453),(257,130304208838818),(258,130304812941468),(259,1071985918763294925),(260,3568263526443546791099684667418792828747341842),(261,1914091971288031279),(262,792373507637275007030577659936),(264,136351656140851),(267,1058448727910678691),(273,62129319673903),(274,1441185969377484841),(275,62129789435949),(277,11216124826914795126824),(291,1477307135977652241),(299,210470662604424519479910858758),(303,6936804533563641110676),(305,136905304703060),(306,229253677752355),(308,421967250557172199599835668075929242042372),(310,11437233557519181594646),(313,1148554810352263390),(332,9445854489604955480217),(341,1148547113099509926),(343,1396163717200535577),(344,115758816687716191296962619),(345,10994736877532027912235),(346,8486502191785355862216),(350,6369414459848786694579663816376346),(352,767597786244087417351451631675),(355,1716000115921895498),(360,77380107905923624212168895),(362,1896063277382287382),(368,1144046262452748399),(375,112162871140533),(376,12685099188),(377,14228742341),(378,1724143482219477548400143193260040),(387,1121528813467279513),(394,1270046984178466843),(395,9187383865151929393300),(399,3357690259822816436249),(402,25501802541),(406,26297272802366881110859801),(408,128451984265228652957433923),(410,7896161310237211942935),(417,1531270608053706825),(418,1657386792662163497),(421,13135162773049664241864),(424,242661032893111665791353634836),(425,139654621216831),(426,116561924366530),(427,123160135106733),(429,1540300897656692758),(431,12618144951404268740681),(435,572013783364026447),(436,12027664488512367419458),(437,12027736546106405347394),(446,636374026533547846395690778760),(449,8301940156211544694937),(450,101561870416186148748034056),(451,2287666511357753557030),(452,14765744319),(453,70729982623609926758072379),(454,633898146602654643219580125360),(455,8855491114250145751124),(478,968378385771577491),(479,123159665344595),(483,1040449724912836774),(484,1414162722144469018),(485,572017632124567612),(487,15496328000629222367285),(488,77380107905923624212168864),(489,77380144857964064882098352),(493,1720477324451766382),(495,13208364209366475874383),(496,13577312604388126744624),(497,210015244394575),(500,130857655681099),(501,93699647181460495489728571),(507,1513254010252525640),(508,1513271052884099148),(510,1085498367852109997),(514,75264155680204696317083794),(518,1891581669866717246),(522,4694460689036342772768895390291027060418723844),(525,508967238280634409),(528,846820508001854151458145681490),(533,11364338363774450180132),(536,9372026982013452738758),(539,231452701007907),(543,93090424430648536030543897),(544,1004422027338637506),(553,999917329071923353),(558,1040449724912705686),(574,572016532612939831),(575,2231332483792551053195901590274098),(581,470966416093431625870345749205055105531910),(582,1878129702909657138),(584,15436873827),(588,314466391686580903445161623556),(597,25692219556204164505796614),(602,140202498285759),(603,123709890928812),(604,14966816955),(612,28715309017133162613047302),(619,1148549861073395912),(623,8486488679886760656949),(624,1541591888941272553707278082113540),(627,6862999497235124338738),(632,1053964373293809811),(640,6287861445034861686845379528671236),(641,1612349146650714147),(642,186923084324884),(644,1878051627853299762),(654,1896049531674861590),(677,208922041860276),(678,120409543688347),(680,1039908020416364322709259640882),(683,628937620404921124780940181586),(684,1878054926186635317),(685,38458348969188317341403284571224584993843634552836),(686,208922914586810),(687,972882535221764232),(694,572019282264277054),(697,195720251088973),(698,1486240109874995269),(702,117269973957713831009583108),(704,208914793062445),(709,16108069098),(710,1071985916682657962),(711,15906717853),(720,15533275520425351880754),(723,226506643832892),(725,1612347497383387183),(736,136903896236219),(738,52178243255081260601996605983754985491),(741,3615976216347537866788),(743,175925887434769),(744,9445854494552153727129),(746,1657439573716639852),(747,579420623296177000079990423637),(748,524942798423038891148463235130),(751,122060220711067),(752,108208306737015008109715529),(753,38387453542908282603651134),(754,1486237360290619461),(758,837768498012176421),(764,237501088940082),(769,1040432681274646694),(773,136904701305001),(783,1071985916615409820),(789,139650191056955),(794,72846340934452039373889689),(801,837769594772381754),(804,14351864145614343290884),(805,25703579701),(806,14499438098204019703812),(807,1769969080590188548),(808,14647012050793696116740),(809,14942159955973048942596),(810,14794631044877875544068),(811,1842015131635154950),(812,3984938119419493122068),(813,208913316880444),(814,132507057873052),(815,1677910021),(816,3547457),(817,11879669928),(818,3252489),(819,14315015698961427202052),(820,14499483139698522718212),(821,14610163604140780027908),(822,1805986334616190982),(823,14942204997467551956996),(824,129660688624812113319378964),(825,1751943139087745030),(826,1144037462735388731),(827,1783468336479338502),(828,119988027662287466500734994),(829,117570176023058208151322642),(830,12544168821175697711129),(831,11364230279586041364582),(833,3252501),(835,9408956502256828285150),(836,1396149973036736534),(838,3514649),(839,2793753),(840,3186971),(841,4685882870122777395253),(843,14094370921041806483550),(844,208922243137644),(845,1053965466630742119),(847,767561210961707746907247755289),(848,11438098344863561375785),(849,3219749),(850,3252517),(851,1715931938080702534),(853,3252519),(857,3449129),(858,1085498367852232860),(859,3547433),(860,13758865588),(861,3219755),(863,1148546562538512584),(865,233103042428978),(868,140203504918715),(869,231453774987314),(870,235302065684530),(871,3514711),(873,1144042955796766823),(874,3449141),(877,3547445),(878,13208332681418425950249),(880,3449143),(883,3547447),(884,3383611),(885,3416379),(887,3547451),(888,12080996517),(892,3984938119419493163028),(893,3383643),(894,3416411),(895,229254751731762),(896,3219787),(897,106663500726409),(898,42207329826773290011733107440286924885),(899,486442641329258546),(900,3252551),(904,3449161),(905,3481929),(906,3514697),(907,1396148323769294870),(908,486421199107563540),(909,65289373781066162262687892),(914,1531274456545771587),(916,3416405),(917,3449173),(919,28186476597),(921,3383639),(923,3449175),(925,1071985916682657955),(927,463915845555757097),(928,120411020517526),(929,9408920470160737550491),(930,1387139475112828948),(931,1085498367583903945),(932,1612347497383321641),(934,3416421),(935,3449189),(936,15704367109),(939,1121528261094211668),(941,197370860912702),(942,4685936919366223913033),(945,121510263562434),(946,3416427),(947,3615976216347537866802),(948,3481963),(949,11437260579116945915942),(950,12617996332616766644249),(952,1153045214430691536),(954,11438017276772003266728),(955,3481969),(956,195719647174733),(957,227055728476210),(958,1396149973036736550),(959,25692699261632521009700884),(960,11363685296194319745077),(961,195719982325801),(962,117279824537072388593025028),(963,18740416487090127596945430),(964,130857655943341),(965,1058466322244468931),(966,2213875031462952386601),(968,1080956278068961333),(969,169328750534697),(974,3137905),(975,1387141124581662761),(978,17181958382),(979,119860459299015),(980,1558295504554115098),(982,140204444598497),(983,23891640325),(985,14352138907528783331334),(986,12765570287955625025562),(987,195719647043657),(988,1148554809949610209),(989,77380144799411771899814089),(991,1153061708111864023),(993,15532464787827211018276),(995,210563859537958),(997,195717969240100),(999,1720444883825385534),(1001,1080994768224878794),(1003,14647124667723489001476),(1005,2576076488210746442580325522522116),(1006,70726071508521988609376284),(1007,3984766966688788135956),(1009,68623971403460006760400904543151374340),(1011,38365834217467100547490026638572390745130544447492),(1013,107597534220988089853354004),(1059,16107962477),(1079,594281949282535205367233020056),(1149,70125113957521374682841241),(1150,972895730301067417),(1151,77077876496060911531573461),(1152,3121509),(1153,508957341132669001),(1154,1765453937969856518),(1155,193138595101796551330933817348),(1156,255039224581488759048977383428),(1157,123159531028549),(1158,633898146676459638312316526792),(1159,25502253109),(1160,25502294069),(1161,1720444884026351671),(1162,11437553315291882373142),(1163,3383607),(1164,11363640238757300838436),(1165,1541626551262151142884897198227460),(1166,117279824370417759823200260),(1167,14124589081768713752801872549542674436),(1168,20871741499),(1169,1612350796187099174),(1170,193141617416390629397702426628),(1171,1062978718233223331),(1172,232760535889618948029510230041),(1173,1878051627853299732),(1174,69958594530104525375331509517569540100),(1175,65289926931152704991846453),(1176,93694961032856553415655449),(1177,3481957),(1178,105015709982886),(1179,8265105217608932851820),(1180,140203706212539),(1181,3481959),(1182,8634085135074565259338),(1183,1008905282778734613),(1184,1121518916252016793),(1185,1053968771675201647),(1186,5172631015010460470246102477267126),(1187,486439340982312980),(1188,3121515),(1189,60480320782389),(1190,15385665550039678566474),(1191,75264155603631956639121576),(1192,1630365194897940522),(1193,9150422830158267613297),(1194,38386863039906499629850649),(1195,195720318345252),(1196,1603335349118509092),(1197,3383655),(1198,1387141124581662756),(1199,3137917),(1200,9408956502256828268727),(1201,1540287703517159503),(1202,21542830139),(1203,1144046254264148023),(1204,3137879),(1205,108211478892380371997573199),(1206,1607825203843858440),(1207,38387010726462824154325017),(1208,1720444884026613839),(1209,195719982514212),(1210,13208364209366475857993),(1211,1148538315932745878),(1212,210022760964190),(1213,3383679),(1214,59377587773466),(1215,1387141674135920659),(1216,103366957998188231062380569),(1217,2924885),(1218,3800443657084633423922),(1219,3514709),(1220,1040432131384615062),(1221,1013431976647631002),(1222,209465488818238),(1223,120410953269398),(1224,486442641329111076),(1225,1148541614467752086),(1226,1144046262183952436),(1227,1030031402612367521627907743794),(1228,1715941283325239351),(1229,1030031402612367521627840618546),(1230,25502294076),(1231,138665908974841367788668502024),(1232,13135613054937746448420),(1233,1040432681274646678),(1234,572017633064091710),(1235,50581226299412),(1236,3416445),(1237,1040453574143271062),(1238,1153061708514517182),(1239,169881123831858),(1240,25502122043),(1241,1121500773102297238),(1242,12544177830023884349465),(1243,77380144799411770624311449),(1244,1724940787072729136),(1245,756688304107593752),(1246,1720444884227965007),(1247,1860056470931521615),(1248,195720653889572),(1249,210015244378174),(1250,104465886920859),(1251,762647836597717476984477884466),(1252,1013430327178879126),(1253,3416373),(1254,11843079942089057124372),(1255,25502294075),(1256,77380440019376194557911200),(1257,75264118629071318338977942),(1258,1071984270166909129),(1259,1148521271623344282),(1260,1071984270166646953),(1261,1720444882751512638),(1262,196819494158374),(1263,77077802704581567291572443),(1264,3121493),(1265,1053964373293809815),(1266,23891599365),(1267,13577920623324378808428),(1268,1630365194897940554),(1269,16644915309),(1270,1720444883556876367),(1271,25502294108),(1272,1148541614467752119),(1273,12544168813477774123033),(1274,1148554810352296158),(1275,1144051209583525947),(1276,8539525867519645117663144443527227),(1277,2941285),(1278,70126220762173494508462216),(1279,119988322814695694584037380),(1280,1724930340168548422),(1281,210015244501047),(1282,1724938037488025636),(1283,28186648629),(1284,855784546662293654),(1285,15348154993968733937705),(1286,3984960641266122113097),(1287,23958749276),(1288,62128984391748),(1289,11363577188362316300313),(1290,25502122037),(1291,1715922041267961876),(1292,25502244956),(1293,12618036868861838114889),(1294,1603343596663775305),(1295,209463542431794),(1296,12544200349122673680409),(1297,1878054926387961875),(1298,1441184320042999840),(1299,1896066026362781716),(1300,1148549861073395899),(1301,12617964804669589348377),(1302,196823789396038),(1303,1544788553761251383),(1304,25502244924),(1305,11437247068867953836054),(1306,4685936917166395187255),(1307,1477228511432826888),(1308,70126184012817579743191176),(1309,1144046259230531642),(1310,15532644931812305838116),(1311,126451018399804),(1313,1144031967324389459),(1314,140754602934459),(1315,195720250826797),(1316,1044962120432017571),(1317,1531274456680013844),(1318,140754602934383),(1319,1720444884228071518),(1320,3394471156330082484244),(1321,1531274456680013892),(1322,8892393620597372223599),(1323,1657386792662171689),(1324,8892402629446834290907),(1325,1080994217731006676),(1326,11363464596172608708628),(1327,3800452668132514504777),(1328,3615985224646304251954),(1329,1860040527677153333),(1330,1724932538856038453),(1331,242661940067096226279310377001),(1332,3449191),(1333,1715925339601297461),(1334,32644613074284487991844919),(1335,23891632164),(1336,1603340847884443689),(1337,1387141674270367780),(1338,1071986469458288813),(1339,209465488818270),(1340,767586904140746863177292742709),(1341,140202431127739),(1343,62129789435952),(1344,1724940787072729168),(1345,3394471156330082484265),(1346,3121511),(1347,208913383776309),(1348,208914793332796),(1349,1896069324696117301),(1350,28186476604),(1351,3394471156330082484260),(1352,4169459615447818666026),(1353,1148547113099706555),(1354,140202699612373),(1355,8560329690579020873890),(1356,33249260510085932840009801),(1357,4694447075082885402826061706540818800977166340),(1358,140754602909883),(1359,1711491016186822764),(1360,1612349146651091017),(1361,210015244632123),(1362,210022761488511),(1363,89463204128341442194341913),(1364,1071984270166532259),(1365,106663500783767),(1366,1531274456545697812),(1367,129758144053359),(1368,1153061708111864030),(1369,202317723713616),(1370,572016529995374614),(1371,1040453574143418569),(1372,1441184869865873447),(1373,572007733902352406),(1374,1441211808303480877),(1375,60480320667690),(1376,1144030867007455301),(1377,1657386792527724585),(1378,230904690343996),(1379,11363464597822077575204),(1380,8539877397150623004739092028112900),(1381,15705137349),(1382,9445854480257496047785),(1383,15705358435),(1384,139654084739296),(1385,102266795630643),(1386,140754602934455),(1387,3615976216347537907748),(1388,29622077164319030540410921),(1389,1396148323836420134),(1390,508940846713184282),(1391,128655343566909),(1392,96718751551104803404185641),(1393,1053964373293809818),(1394,38387564232380472663433271),(1395,1040435979809480854),(1396,11585127268431583174682),(1397,1040435979876753577),(1398,21102752091050697517214522398642061316),(1399,196819964190758),(1400,981901272838471763),(1401,104466155257899),(1403,1058450378654703779),(1404,1720444883825385566),(1405,9445854480257496055977),(1406,767592950577760924499639156758),(1407,1148547113099706558),(1409,572016532612694076),(1410,954863186761908281),(1411,9187383865151929393302),(1412,1153058407294771353),(1413,116560313409685),(1415,208914793455676),(1416,76774685652781702572638293),(1417,1540300897656692806),(1418,11437553313642615029782),(1419,11437481256048577101871),(1420,208913383727133),(1421,1153061707440644286),(1422,140202162446502),(1423,1148554809278423230),(1424,15238064547260976152670),(1425,127558852591727),(1426,963870384338944063),(1427,8043735249083731468372),(1428,15532428756830967447588),(1429,2576076488210820243067419242840068),(1430,8560081976655522889765),(1431,1121500773102297254),(1432,16108069021),(1435,16107577515),(1436,968378385838825619),(1437,8043600154838470156311),(1438,128654940938292),(1439,1053942376886542399),(1441,1720444882952609847),(1442,16108044397),(1443,195720318378052),(1444,1720477324451766366),(1445,77380144848956864553386152),(1446,127247707493553235831742549),(1448,139653681234029),(1449,210015244501051),(1450,115459278781731209726378008),(1451,4685914397519326462002),(1452,128655075156022),(1453,242662544862056434120058617881),(1454,1441184320110125104),(1455,11437553315291949621286),(1456,1144037465285902431),(1457,17780270336038497287032724371525386244),(1458,126458199302230),(1459,1531274456545771597),(1460,414364154758340628),(1462,1144046262183968822),(1463,228706942173243),(1464,21103076649220553042591711637287256068),(1466,1080990364607701016),(1467,1148549309102055482),(1468,1144016572148334655),(1469,70126220762172394527023240),(1470,11437553315291949621270),(1471,3137857),(1472,1396148323769294886),(1473,195719647109197),(1474,23958749237),(1475,968378385838825625),(1476,255039224581425708654194196484),(1477,999917878961954969),(1478,69516998114954769758257180),(1480,6198790602642570936341),(1481,3800470677031586553897),(1482,1080990369439539311),(1483,14093884491596361588791),(1484,1085496718383702214),(1485,8560329699376322068646),(1486,1603340845535633449),(1487,1715905546915610656),(1488,508960639465988146),(1489,1540282755446382614),(1490,11363577188362450542617),(1491,12544200348022356746265),(1492,1603340846676647972),(1494,1855516035516899364),(1495,122060556427291),(1496,16644915299),(1497,572019282264440880),(1498,102266125508775),(1500,1477227411921223688),(1501,10330559518033947336712),(1502,9372026982009962094644),(1503,128654940856372),(1504,104466155446440),(1506,1540292101295194191),(1508,9445854489053589078169),(1510,9445746394416463519904),(1512,1085496718383702182),(1513,15705309283),(1515,138665304511909035328179175432),(1516,140754602959038),(1517,1117021365884412015),(1518,23958749244),(1519,230284051237417362433687814148),(1520,72544109294887601272307848),(1521,1058450378587398298),(1522,25501851693),(1524,8855482091660547244168),(1526,14765744330),(1527,231454110531634),(1528,1121523315708190921),(1529,1121527164602867913),(1530,1540282755446382662),(1531,208914793062453),(1532,208914793455669),(1533,943375599862390902384969048114),(1536,1720444883556851791),(1539,1531274456948449348),(1540,13624737989),(1541,208914457780309),(1542,10920972421984172711944),(1543,208912914014237),(1544,940929338725069448447871377458),(1545,1040455223880638665),(1547,572019282264227881),(1548,1878059875398467634),(1549,1720444884228071486),(1550,188022327492615),(1551,1603343596932210761),(1552,1720444884227678255),(1553,7248191529),(1554,1035927978377003071),(1555,231454378967090),(1557,117661368910023),(1558,11806425148020893351983),(1560,3121467),(1561,14056842373115293614154),(1562,83418980863148113956872210),(1563,13208440770560141221967),(1564,1042367577930015173592267931652),(1566,9187518980837935972488),(1567,11437233557518980341782),(1568,9408956502255888744638),(1569,104466155413658),(1571,208922041221180),(1572,1896069325300359218),(1574,209464213651524),(1576,14315092282696154611716),(1577,72846340934460285912662152),(1578,215427259018350419494434127897),(1580,255041944849009797556290584580),(1581,75264524574546076341141640),(1582,1544791303614152742),(1583,31133455808773400576704534),(1584,25502122029),(1585,1724175665335251888982071854546948),(1586,14124447072712326717601454937149063172),(1589,1153061708111863998),(1591,1720444882751512631),(1593,1008905283852820539),(1594,9482639885863357194394),(1596,1441214007125401641),(1597,28186607676),(1598,26297272829386279717584921),(1600,1040435979809628329),(1601,7010605020107538399386),(1602,32644613074284487991795737),(1603,1058467972988494019),(1604,11437553330685045260313),(1605,1751954682080706564),(1606,1085496718316462281),(1607,11437553313642615029798),(1608,25502253115),(1609,911217564834510596294926811183),(1610,1531271707766530077),(1611,102770500975310554949681181),(1612,9408915964910835785895),(1613,122060556427451),(1616,3984938123267783753778),(1617,208914457731149),(1619,846820507485345285507434299446),(1620,75264413970655471931408546),(1621,945824576729604571422848581638),(1623,1148550412104376542),(1624,1657386792527847503),(1625,196819494387719),(1626,1441185969377550384),(1627,96716353217666192903561253),(1628,1724948479962685481),(1629,3121473),(1630,21542830140),(1631,486422848643465264),(1632,1148548761762881719),(1633,1013430327111508121),(1635,1540278907021344790),(1636,93090424327065744601022489),(1637,1720444884227645487),(1638,4685864854622742945817),(1639,940939010721994251028346396754),(1640,208912913965085),(1641,25502064669),(1642,12618144960200965808201),(1643,11363464596172743024660),(1644,25703620661),(1645,896301837887633380293108015195),(1646,126457461932231),(1647,572017632728244265),(1648,1121527164602753222),(1649,116561924382917),(1650,572017631990104124),(1652,188572821504050),(1653,117661167575203),(1654,195720317820963),(1655,75263602201309745218134152),(1657,508957341266911305),(1658,486419549638770708),(1659,1396185707164639270),(1660,208914457518133),(1663,968374537346662553),(1664,1148520721666203814),(1665,6247665526216056093914274134720536),(1666,1878051627987542084),(1667,169328482099236),(1668,1116993324109840424),(1672,122060287959223),(1675,140204444491991),(1677,103915929829525),(1679,1008928377020252357),(1680,131956429430987),(1681,8855446083757605028049),(1682,13208350698567593484326),(1683,122060489179287),(1685,123159933780061),(1686,195720318345284),(1687,486442642000461874),(1689,140754602934423),(1690,140203706269847),(1691,131953878474810),(1693,16711942196),(1695,102266796671027),(1696,9445818464106941382824),(1698,3984960641266256355401),(1701,69823546630451913219596438),(1703,27985281083),(1704,69825297350715),(1705,69826236891195),(1706,1441185969377550368),(1707,572017632996999260),(1708,195720250826793),(1710,1040449724778561682),(1711,1121520017173307590),(1713,12544767872495180750916),(1714,1896066026765459524),(1715,1121523313560445097),(1717,855785096552431769),(1718,1148518521636176025),(1719,69826371223611),(1720,6862999513179251114036),(1722,1153061707440644279),(1724,6937178365188342412731275467743314),(1725,140203706294455),(1726,70125519893996081396629640),(1731,1035947767908507733),(1732,104466155389079),(1733,12550750359),(1737,196270073798709),(1740,963886880972759098),(1741,1080981572541087827),(1743,1414164371814653978),(1744,1835221),(1745,3984938120519206076466),(1747,1144046258962169919),(1749,139654621692134),(1751,208923317321788),(1752,28455043131),(1755,136351656124469),(1757,1058467972921188543),(1760,14832672962),(1761,1582216129875072058548924889219076),(1762,128657558905023),(1764,873787398487720084),(1765,106665447014548),(1768,9150666023437828210795),(1772,1711504210326356060),(1776,1080992568865448047),(1780,1414164371814653994),(1781,1720498215441129582),(1782,136351657132089),(1786,779216205366214819),(1788,6652907672143294846633570084126726),(1790,1013430327178879174),(1791,208914793455675),(1793,8855274923878597517424),(1794,1657386792662163504),(1796,1711499815501119580),(1797,12483723325),(1798,208919693000796),(1799,69826371092539),(1805,15705309293),(1809,954862088324022309),(1818,16644472893),(1821,77380144799411771832705225),(1823,1058458075168858268),(1829,2089303612203567953503636953366532),(1834,6912581673),(1837,63140905876276551261260658836693368836),(1838,4683673741992369317230432826359476866879897604),(1839,571695479645807662086129040510033537843204)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475784 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x135c2dc8a95195d 0xe4a26bcda10d7e 0x29062a486bf806e 0x25262a989491b5d) (w 0x2b8a1d4c3a90029 0x34c1ca4a7d866e 0x33606682770a4e 0x21cc71a8db70fbd)) (q (w 0xecc1b780cd1a7e 0x4d4276863707f6 0x29ec099814b0e86 0x10cc2ff807b00ea) (w 0x135c5a2898b08c2 0x133425684930bf6 0x13342498acb1b42 0xe42066cda1095a))) (q (q (w 0x23fc22380c306f2 0x321c23386c90266 0x12542498d21019a 0x136c64d43b389ae) (w 0x2bbc5428cf887f7 0x21cc44e88eb0af2 0x164c0b1818111ea 0x14c31b8177039a)) (q (w 0x290438180f5026a 0x23fc06183790726 0x34841d68c8707f6 0x113c2fd80cd0926) (w 0x12541d980750866 0x125407d84d709b6 0x23d21d9c5ff09b6 0x13dc35343fb92a6)))) (q (q (q (w 0x1a1c2c988eb1bb2 0x30c203839106b2 0x12cc24e84d71452 0x136c1d988ff085a) (w 0xece2ff85fb019a 0x22744758d931a59 0x101e47a857910e6 0x136c21783891881)) (q (w 0x28e21d9c3b30bf6 0x9dc1fd442d806a 0xde41ca803501a6 0x4cc57f89930186) (w 0x10cc03a86c9026a 0x12b464385fb08c2 0xecc266898b09ae 0x2bfc20340d3819a))) (q (q (w 0x34c19d86c90712 0xecc26684ad0bf6 0x2032066c5ff019a 0x126a069c80f0356) (w 0xb0444e41ab94fa 0x133431e8e3a8583 0x33626b80cd1b42 0x35f21bcc02b0151)) (q (w 0x307c44643899a42 0x225417c8880872b 0x237c2b8897c8767 0xb4c60843fb9102) (w 0x2252203c9a90dd6 0x10be07183fb87f6 0xd1c457444f95c6 0xe561ca889888cf))))) (q (q (q (q (w 0x19cc32480a70091 0xac66387fa8093 0x2bc50444b3805e 0x3f418782c489af) (w 0x1240538c3e8a4f 0x12633586670ca2 0x672343c31115fd 0x31443c246a782c2)) (q (w 0x27a444345818b02 0xef46ae4703910a 0x2ec64c897715ce 0x4d40d58976877b) (w 0x326458e47858272 0x254e367843c91ff 0x242c20484f90ecd 0x220411e88c511be))) (q (q (w 0x226c481888c9317 0x8cc0be4a099b32 0x1c4a289de82fb 0x8ce31b8311019a) (w 0x28224a2c8e309b6 0x262e2e088b71316 0x277e06688e30c72 0x277c24e842f0929)) (q (w 0x238c06685c109b6 0xa740ec800a885f 0x2cbc099827b053e 0x1c26d85290356) (w 0x164c06685c1168a 0x182c0be400b91c6 0x5419c83a900a6 0x3d44d98ae705e2)))) (q (q (q (w 0x5f62c5813301f6 0x5f424d839b1279 0x238c2e080070016 0x33426d8d1f0b26) (w 0x2fb4615817c8017 0x10bc005849d092a 0x170400384db1a3e 0x18b44718639019a)) (q (w 0x11bc49b400b928a 0x18e45a2836f0722 0x1704003844f0a76 0x3346918d1f0016) (w 0x5f6471863909b6 0x7661b7860b129d 0x7644f18d4b15c5 0xbc658580da83b3))) (q (q (w 0x347c69181d902f9 0x18e4066800709b6 0x2514316800b11c6 0x18cc188898a8017) (w 0x136c005862f0b76 0x5f606688e3000e 0x4d40be849d0929 0x5f626d800b0c66)) (q (w 0x253c01a85fd10dd 0x371469181ab0726 0xc4431785bb026a 0x170426d800b0c66) (w 0x334003817d0a76 0x604138400b91c6 0x183c4a6852f0dbe 0x25dc222839b0142)))))) (q (q (q (q (q (w 0x8f407181ab0936 0x170444a83fb05f2 0x164c44087850c66 0x136c00582330b76) (w 0xef406688e3000e 0x136c00587850466 0x2e06688e3000e 0x5842b1856b126d)) (q (w 0x1844654803b01be 0xaac295853d0c1e 0x36ec09c8375025e 0x16f431785c115fe) (w 0x238c26d80070016 0x2ed42b1417d819a 0x12540ecc35714b6 0x4d40be853b0a5a))) (q (q (w 0x2bfc2de82730d0e 0x170426d80070016 0x14b20bec0cd11c6 0x125422381d90c1e) (w 0x170409a813902fa 0x16f43178aff04e6 0x136c06680070016 0x136c56a400b91c6)) (q (w 0x76627c8a1e82fb 0x23c2119c79517f1 0x138c22243399ba2 0x2c26684950356) (w 0x2c3c16685268727 0xef62bf8ca28753 0x10be00584cd080d 0x113e4178ba510c1)))) (q (q (q (w 0x18dc2c98af312a1 0x1da4266830f01fa 0x23d447883a90f2e 0x309a1d4c00b0c7a) (w 0x23342048889047a 0x3346488795117e 0x23c431e88f50ade 0x8dc50944db8016)) (q (w 0x35b4640884110e6 0x164c4f383110332 0x22fc26684db12c2 0x1ddc3ca86d505a6) (w 0xea444e8c910f2e 0x18f447a856f019a 0x27e226dc00b11e2 0x136c47585bf09fe))) (q (q (w 0xea444e8c910f2a 0x22fc26688cd0812 0x18f447a856f019a 0x22221d4c8f10016) (w 0x22746ae897d15ce 0x4cc07d80fd12ee 0xe4c3c280e30e86 0x18f447a856f0752)) (q (w 0x3ee478800b099a 0xb4c2b781d90c31 0x133431785bb11ea 0x222411e88f10016) (w 0x3ec0be8a9d113a 0x33445f88cd0812 0x1e546ff88f483b3 0x76447584ff0d96))))) (q (q (q (q (w 0x22fc466840911e2 0x5f4444823d019a 0xe4e07d8a9d113a 0x52c4db80c9115d) (w 0x133406182af1082 0x23ac60c86df0016 0x233420488f103b2 0x222411e80cd117e)) (q (w 0x3ec54e889d02fa 0x1e1458d40c98726 0x2c26680fb0192 0x3ee1f88ac28193) (w 0xdda04dc1030135 0x25dc22a84e3190e 0x76600584cd1392 0x2c26686870176))) (q (q (w 0x126c22a8cdc86ef 0x4e409a89c912ee 0xe4e00584cd1636 0xea62c48a750bd1) (w 0x12d226dc6c90191 0x14fc4578cf3093a 0x18f447a80cd117e 0x32400584cd15fe)) (q (w 0x1e443944b5919a 0x6040cb877d002a 0xabc42084b50a5a 0x2bfc09a8dbb119a) (w 0x31e442d86df099a 0xbe42de842f0dea 0x23d444480c9047a 0x2c26d889d0c7a)))) (q (q (q (w 0x1e463a89c880f3 0x133457f81350272 0x1ca03cc00b0192 0x209440387e50af2) (w 0x164c11388eb11ea 0x292a039c2d311ea 0x36c3ca807b0e56 0x233424e84e31362)) (q (w 0xabc1608841092a 0x4d409c812f0dbe 0x21cc0398637085e 0x33445f88cd09be) (w 0x2274444823d05f2 0x18f426d8079099a 0xa2442041398016 0x2c436f8a33044f))) (q (q (w 0x4e40ec842f0142 0x222417c823d00f2 0x1e626d889d0192 0x147c2d081571c95) (w 0x24cc49d87951382 0x15e41118db10c32 0x23d441287e509ee 0x164c46688eb05a6)) (q (w 0x1e44b0868706ee 0x18f445f80c9099a 0x2c26d889d019a 0x2274039888880f3) (w 0x18cc2dc830f0622 0x233406688bf0c5e 0x13340648ab10726 0x382a039c0790016))))))) (q (q (q (q (q (q (w 0x126c1cd89490bfa 0x1ee444c889b0ade 0x2ddc00382730b26 0x2c266863b0c5e) (w 0x1e606680730b82 0x307a064c38b1179 0x1e5442b884b0e9e 0x29b209ccc910836)) (q (w 0x14ec09c41d989f2 0x1e429e80c9168a 0x18bc2c98b1f026a 0x1ee426682730c76) (w 0x3340058073000e 0x221c0ec88ac8273 0x32409c88ef1b36 0x6c429e853b168a))) (q (q (w 0x18bc2c987b904e6 0x18ec003813500f2 0x1cc58f80cd099a 0x1dac38140798016) (w 0x1e5c69f87690096 0x60470486df0bfa 0xe6c297849d129a 0x9cc24d81ab092a)) (q (w 0x4d4317859305ee 0x1ee403c8b1f0c76 0x1cc2e084cd000e 0x18ec0be800b019a) (w 0x22fa005c0730016 0x604298407388ce 0x32637081e880f3 0x33614783011912)))) (q (q (q (w 0x19841298cb7191d 0x7a43cd86d50dc2 0x4e61718301142a 0x1c5c05089c911c9) (w 0xb3c50986d1122e 0x210c4608009113e 0x5f643a888b046a 0x236c171849f16d1)) (q (w 0x222c1538843011a 0xa8c43a88c1053a 0xcb40be88ce8363 0xa9c421889f059e) (w 0xa8c43a888b1182 0xa740d8800916f2 0x307c18b88b082fb 0x28940b582090282))) (q (q (w 0x19844218a731bd2 0x23c3a786d50dd2 0x25f403d808d010e 0x1c643ca878f0f36) (w 0xa040f089110af2 0x239431f8b7911ee 0x12c305888b05b2 0x11c40038009113e)) (q (w 0x6c60be86151182 0x236a0ecc0b1088d 0x44448d41e18816 0x1f5c5ef420980ce) (w 0x92c17586ff0cd6 0x13e450c8a310ef2 0x29bc0b58a471352 0x6540df42538e9a))))) (q (q (q (q (w 0x5b446742c182f2 0x102c20488c282db 0x23ac49188f085d7 0xc1b5432d91ea) (w 0x10245d184390152 0x370a054c6570e16 0xc6618c831b043e 0x1bfa1b5c2e315d9)) (q (w 0x134c5c543778a0e 0xe4e2698d108717 0x236c460849f03fa 0x227c47284690012) (w 0x2e94509888b046e 0x1b5439580bd1182 0x5c42bc8a3c83fb 0x210c4f989c6885f))) (q (q (w 0x256225ac6d50e56 0x217414681711232 0x1b543a784b5060e 0xb8c1bd8ac11182) (w 0x5cc48f8426896b 0x14642f984fd09f6 0x23dc0ac85790a22 0x1d3c41388090fd2)) (q (w 0xdec56088c10e56 0x15f225ac8e5096a 0x12d447c44cd8af6 0x136e05080da896b) (w 0x137e16789cd1449 0x280c180851d0f45 0x310c68d82c489c7 0x137e11a84de8a0f)))) (q (q (q (w 0x2bc0a3809901ad 0x32e34780ca8133 0x149e2698457088d 0x21fa297c2eb15e1) (w 0x2cec46145318602 0x15f62b888d48af7 0x15fe5bc862b0c85 0xbae29782eb1165)) (q (w 0x14be16481350585 0x162e521800b05d5 0x1cd22dfc333152d 0x170443f460f9a0a) (w 0x6e404685d90a0a 0x1fcc416885f10f6 0x31ea2ecc8110f7a 0xf9c1d24611947a))) (q (q (w 0xc03287a90f6a 0x142603385088007 0x2441268c8b0dfd 0x199c32a86850a12) (w 0x108c0f781110786 0x1ca4205865b0c2e 0x2c422e41119352 0x9364b28b5c83df)) (q (w 0x1176222813b0891 0x18ae22d850986e2 0x12ea316c9e11429 0x150462941298252) (w 0xa0411a836a8c87 0x11a432146878602 0x1b2624f87668c87 0x1b46515823519d1)))))) (q (q (q (q (q (w 0xe5e2008545072d 0x8320f9c1f30379 0x1c2e36287038286 0x14820ffc1ff0461) (w 0x19445c486770b66 0x17d62fa82390476 0x15de25385770c2d 0x33ba38ccc1f1109)) (q (w 0xd1c418476b806a 0x1e163c988508ef3 0x1ea6312821b0c51 0xac016826d0fe5) (w 0x130c50089da90df 0x276c4b4835a9133 0x248e2058d2e923f 0xe5e2358035072d))) (q (q (w 0x21f249bc297170d 0x23e249ec891047a 0xabc41d49458796 0x20ea4a6c8971106) (w 0x13e427b883d0f72 0x22fc24f88d8929f 0x259622f861492c3 0x21d42ab8291087d)) (q (w 0xa46460885d1086 0x10fe0cc853917a1 0x161e2c383ff0bcd 0x26624b4c49f1ac5) (w 0x22624bbc6170986 0x165c47a48998822 0x210c2cb883c9317 0x26ce09684ec9333)))) (q (q (q (w 0x22724dbc37308b9 0x37d24e3c8f91c1e 0x14120bbc17703e6 0x273660581f393c2) (w 0x9da4efcb0b0a0d 0x27ce17b89e7815e 0x102c46849f98c52 0x231449488389403)) (q (w 0x93c214492990d6 0x1d3c39586cb12b2 0x22b40f388a8849f 0x28661718cc89413) (w 0xec2514ca651405 0xf362b18569079a 0xcfe326833f0cd1 0x28ce59d8ab510fd))) (q (q (w 0x127c4d4899d11ad 0x26763138ce50f42 0xf7e2cf83df0b99 0x2e6a2cfcc330c2d) (w 0xa6c6b545cd8026 0x180e0cc86029483 0x290e301829d11f1 0x20ca4a9c9530d99)) (q (w 0x256444647798ef2 0x29962b88856948f 0xf9c0e480590d81 0x1b545f7867e87cf) (w 0x130c469467f9a7e 0x7844604a6d918e 0x2d605a801483c3 0x29d644f823710e9))))) (q (q (q (q (w 0x223a03cc35900f1 0x22ea227c877089e 0x2efc27c883d1426 0x29f617e889294f7) (w 0x227c42e873f11d9 0x102c41b4a8590ea 0x19f44144a959066 0xd8c62e8a1a8cfb)) (q (w 0x2a7611b86cc952f 0x2b2e635813d1561 0xf1a1cfc39f16c5 0x7e442f43c7832e) (w 0xa4c42241b7836e 0x26ec4154ae3851e 0x24ac34549bb95c6 0x223a345cbbb0942))) (q (q (w 0x2340f9406b80d6 0x2852576ca151257 0x1e520f9cd2b03e6 0xa3448882e3085e) (w 0x8d4146813895df 0x22c425a8a068273 0x2bc61b9852a940f 0x13c2579ccbb1969)) (q (w 0x13c626c80118022 0x2bd65de8d7110e9 0x210c4cc8d6f105d 0x223c1c78d6e9333) (w 0x266441f4b019182 0x2341478cf49333 0x26645808d3f15ea 0x2c004860b168a)))) (q (q (q (w 0x23924ccc5fd000e 0x14f400581b108d2 0x2d344624af5800e 0x1e5446f84f9116e) (w 0x6bc2f74b018aba 0x26a42a541af8a5a 0xf6c26787a109d6 0x185430581af0b26)) (q (w 0x2c04234863f0802 0x1c29e800b0012 0x6be2fe8af51332 0x1b5446485511121) (w 0x2345098ccd19ea 0x1024100454b85c6 0xdac27c8571068e 0x20f4418883503d2))) (q (q (w 0xdae3f6880b0f62 0x2342a58b5919e9 0x7e669f81f906d6 0x20cc066c0cd10f5) (w 0x1f2440b87f91166 0x222a0fccd3f03f2 0x210c56088cf022a 0x4562bf81f9113e)) (q (w 0x2efc433896f10bd 0x45443a88611056 0x20cc0668864822b 0x205c3fc88c11166) (w 0x33669f81150f92 0x27f42e681fb02fd 0x33414e8199187a 0x2c00481af0072)))))))) (q (q (q (q (q (q (q (w 0x3362fe80070a7a 0x115c472898d0ab9 0x2142c985dd0c2a 0x182c2bf853d035a) (w 0x2c0048007019a 0xb1c2ae40859332 0x349c22b85930736 0x263c22e852b09b2)) (q (w 0x2c00484f11aba 0x6b60cb8115800e 0x33429e8085037e 0x14f40d64085800e) (w 0x265a0d6c007019a 0xe3444089a90c26 0x15fc69f88e50aba 0x6be13f800b0012))) (q (q (w 0x132c4e480770809 0x80c02881af08ae 0x111a03bc00702fe 0x4c26c860d13c6) (w 0x14f40e081bd00ee 0x1c066860b1332 0x1de01c81ad0bfa 0x15743c7897b07b5)) (q (w 0x6b40b1417f91ca 0x2c004822d03ae 0xe404281b51332 0x33429e811500ee) (w 0x13645f84077800e 0x1de00380cd00ee 0x238446f82b11225 0x231420482e1112a)))) (q (q (q (w 0x23945e98881116e 0x2c004864512ca 0x12c32583da810b 0x11b40d880cd968a) (w 0x14f40058009010a 0x182c03b82a7000e 0x2bc4d14085800e 0x2c43a04115854e)) (q (w 0x4540bf416388be 0x242c98085060e 0x21603b80070016 0x237c27c83bf09cd) (w 0x38c24b849d1a7e 0x14ac1ba833707f6 0x1e844d4855c822b 0x239408a84bf1692))) (q (q (w 0x21429e80090bfa 0x2c003807702c6 0x6ac09982f0822b 0x52c26785fd0862) (w 0x2c08a846d060e 0x1dc15380070a7a 0x1c29e808513b2 0x544a08010810b)) (q (w 0x14b4295819706de 0xc1c06640118a7a 0x6c4305800902fe 0x1dc042800b08de) (w 0x42066c0070a7a 0x1dc04280cd0b26 0x1de2fd8011800e 0x2392042cbdd0a31))))) (q (q (q (q (w 0x1e9c1c440cd8d36 0x8c40ff80510ace 0x221a08ac1c3166e 0x59461e41639516) (w 0x35742218ae682ff 0x6b609e8b8a8357 0x2ce40d541af88be 0x117c5c588fd035e)) (q (w 0xb8c59441ab853e 0x6d60b881af83d2 0x186445e8781125d 0x265c36a89a90bf6) (w 0x259c14081e905c6 0x117c41188050fc2 0x221c438823511ee 0x23820dec5fd0356))) (q (q (w 0x2a0a0dec1bd1a2e 0x21620e0c2e3046a 0x1d3c0b1860b1ab2 0x21c427c890f0f2a) (w 0x1ee42fe88ef168a 0x6f4465841111c2 0x2eb20b1c00b11ae 0x75e11a81710ef6)) (q (w 0x8d414081b510b1 0x17f430a88710a7a 0x23dc41188050fc2 0x7e6443816312ce) (w 0x7e60fc846d11c1 0x21c40dac2350369 0x9fc15382a510b2 0x1f84443896703f2)))) (q (q (q (w 0x58c47b8823100a 0x16141468e5c83f3 0x1e541af8b9d0b06 0x1cb439587331266) (w 0x21646cd88050e4e 0xd1c2fe88710c16 0x22f414f8bc9115a 0x232c0b188f70bf6)) (q (w 0x7e43f08823037a 0x235c0048e0283f7 0x182c0fd8423093e 0x366c45683470bfa) (w 0xa7c2fd8bc9117a 0x58c47b81bd03f2 0x6a40a584da83f3 0x380c153860b110e))) (q (q (w 0x235c23680091136 0x20143f0849f0c8a 0x7e40b188f71046 0x109c03d841d0492) (w 0x6f446584090846 0x1cdc4df80a88353 0xc0418187950f1e 0x102426186930cb6)) (q (w 0x38434340a985c6 0x1dac01a888709d2 0x2470182a70c16 0x11bc32280a911ae) (w 0x6a419d8347115a 0x208c40287e1083a 0x6f4465851b017a 0x9240fc816311ee)))))) (q (q (q (q (q (w 0x2d12054c04b04c6 0x235c004889b079e 0x243c171856b0cb6 0x1e540b188f710e2) (w 0x1cac2fd85fd117a 0x1e4402540098152 0x102c3ab40a99136 0x235c00488e90e7e)) (q (w 0x226c05488f70016 0x246a054c04b10b2 0x121c2428105064e 0x58e2fd800681c3) (w 0x1f0c11d8c6504b5 0x1e5454786d5086e 0x6a6205865b093e 0xc340dec63b17b1))) (q (q (w 0x1c0d488d683f3 0x23dc72a85fb0366 0xa340b888e103f2 0x1f842fe887105c6) (w 0x244748823100a 0x6d2054c0a910b2 0x1f8402581a9850e 0x21644438823100a)) (q (w 0x6ce0548da711ee 0x702064c0c90ef9 0x221c02581b5850e 0x98a054c8590152) (w 0x235c05481c1893e 0x235a054c1b30016 0x6ce00481c102c6 0x8320e0c00902c5)))) (q (q (q (w 0xc5c3eb81410d8e 0x5cc0b586cb0cc2 0x2a3c3ca879b00f6 0x8d41408a1516d2) (w 0x68440287e105c6 0x13dc0e088d70152 0x12c0d9800911d2 0x130c5c588ca8367)) (q (w 0x25ec47b89f9097e 0x196c470878f0c76 0x22f400382e311ae 0x6cc44385fb0096) (w 0x2405482a71612 0x306450540a988de 0x17f404e41b389fe 0x2cc14f803b001e))) (q (q (w 0x1e54125865a801f 0xd1c4c2824f0b96 0x22b4474809d89ee 0x22f424f840b0152) (w 0x242fd800711ae 0x26e2054c5fd10e2 0x22e20e0cc210442 0x130c59241fb9b0e)) (q (w 0x88618781bc841b 0x10ec50d80a51061 0x2912163c421194e 0x2cac45e42f189ba) (w 0x21c441f888712ce 0x201441188f70152 0x2a441f43378fc2 0xdae2ec887c86bf))))) (q (q (q (q (w 0xdd6419865b106d 0x5207fc0ff0029 0x25c00a4095812a 0x2e605c8014812f) (w 0x5207cc0f90029 0x2c0d8401581e2 0x6c61478a1881e3 0x1d0a1c4c23d0d3d)) (q (w 0x4c2df438d826e 0xfee14084de879f 0x822202c51b147d 0x13dc1ef42098036) (w 0xb1e21a82c687bf 0x1a2a210c2350f0d 0x153c4a444318116 0x32614080c88877))) (q (q (w 0xc62007c1ab001d 0x6c07043198526 0x110e27b8a9681c3 0x117224bc4591715) (w 0x30c46f444db88aa 0x5ac19f44df99f2 0xcfe32785130a22 0x1412274c6ad0325)) (q (w 0x2e1a088c7290222 0x6b614f845f035a 0x2bbc44b860b1091 0x13c6025889b1476) (w 0x15041468919148d 0xc1c30a88490bda 0x1d3c36a84f10c7e 0x11b47058a150f2a)))) (q (q (q (w 0x17f444a8877053e 0x152e2fd888f0096 0x20bc2a8c62d1441 0x17ec447804b0a96) (w 0x274409884ea8a97 0x17ec03584690802 0x18522aec63f0096 0x14d42ae829f08da)) (q (w 0x182c24e88950c7e 0x223c24f8893000e 0x152c27888770bf6 0x10d42fd8d9910ee) (w 0x152e26a8ad489e3 0x21dc278855d8c76 0xc0c31344f1912a 0x83c33945bf8b4a))) (q (q (w 0x261c52945cd87de 0x17ec44745d98ea6 0x17ec14e844e8bbb 0x18ec23486151612) (w 0x1b2c39745ef8a8e 0x345c44884f1046a 0x13dc025849f112a 0x1c449840b112e)) (q (w 0x1264278460d911e 0x1f0440987f50096 0x18b631f86148c27 0x102c27b86131121) (w 0x225c003888f1126 0x2252309c60d113e 0x184c22f88770716 0x17f424c88608c27))))))) (q (q (q (q (q (q (w 0x13dc3e088130fea 0x224c2058613112e 0x1c306889f111e 0x383449588608c1b) (w 0x223c41785fd093e 0x17ec30680071126 0x1cd44b18df88c1b 0x2182309c3630e1e)) (q (w 0x15fc064464b8bfa 0x21dc3e088130fea 0x117c007468b913e 0x212415388fa801f) (w 0x14b42c986271972 0x1f6c0c08165105e 0x34fc14080c9035e 0x204c3fa88770afe))) (q (q (w 0x227c430860d0f82 0x1a6e24f88930016 0x330c34fc4f11121 0xdc46fe46ad84c2) (w 0x1d0626389bc8e5f 0x224434d826109e1 0x11a424f88930e5e 0x3334278469b8c1a)) (q (w 0x7923a1c861105e 0xc8c024862716fe 0x1cdc2968b9b0b26 0x6040a986d50dc2) (w 0x1a2c14081e9035e 0x1ab443b857f1a7e 0x224c005889f0e86 0x1fd424f84a9094e)))) (q (q (q (w 0x218430687c11026 0x12634d8409086a 0x15fc140851d03d1 0x272405080bb10ee) (w 0x345c44f849f1126 0x1fd4024889108ae 0x218444a87c11026 0x79657788608093)) (q (w 0x14d444d853d1092 0x31a024c60d0092 0x28c04084270d1e 0x17742fe8048818f) (w 0x1fd461c888c8093 0x14763ca87c11026 0x382c0d8817f089d 0x288439886db00d6))) (q (q (w 0x115c43088911b32 0x20bc01c88950bfa 0x17ec44780490c1a 0x1ac236889480d7) (w 0x1ac234889480d7 0x23402489a680d7 0x17ec44785fd10c2 0x18ac28e8a1482ff)) (q (w 0x13c414e88910bda 0x218430a817f10ee 0x12444a85fd0c7e 0x1ae035860d0a6a) (w 0x183443b81ab0d3d 0x21241838894889f 0x20bc2278049036a 0x265a035c64b00d6))))) (q (q (q (q (w 0x22543dc889f0afe 0x183422f862b072a 0x98444d85fb111e 0x6d6140806b046a) (w 0x324c35481930d15 0x2254446864f0bde 0x22446cc8cf30402 0x1b543708777036a)) (q (w 0x21c255816b0e9e 0x1e543cb89a91092 0x24445778947151e 0x1fd469b8e0b0502) (w 0x183428d87c11026 0x226c2fd888f0092 0x8d4124826100d6 0x5fc41740498096))) (q (q (w 0x17f40f240498092 0x226c306860b1092 0x126024887700d6 0x13ca035c08d03e5) (w 0xdc426d417f897e 0x7962c2866a836b 0x18621cac2e30cb5 0x26a437f89c10496)) (q (w 0x2ed2125c4f70e9a 0x113e2db8bd10752 0x9d2255c0491139 0x16c406244db926a) (w 0x5cc28c40c593da 0x2352278c667099a 0x20f228ec8bb1816 0x12c4f545dd8ae2)))) (q (q (q (w 0x17be2b888aa8bdb 0x2b62306c5711175 0x1c2be82eb093e 0x1a2e2b888c88c97) (w 0x4421bbc23f06ed 0x18fc70d4111893e 0x18e418889ac8d1f 0x1a7e2b888e68d37)) (q (w 0x180e301829d13d5 0x316c356c76309d5 0x1004234863f0bf6 0x2d14301803713d6) (w 0x4c45e683548e63 0x11a431f85fb18b6 0x2d14200873113d6 0x17bc70d8603006e))) (q (q (w 0x18fc14f8bc88e63 0x1cc470d89eb0e87 0x27aa398c5ef168a 0xb8c1e547578bfa) (w 0x190c3a180368efb 0x1cc41b789eb1c36 0x180e2f78603168a 0x183453280230bb9)) (q (w 0xa7c0a580de8047 0xec01180af08da 0x1834204860b06f6 0x17f459e86030bf6) (w 0x386a011ce1b13d6 0x180e34580bb0a4e 0x27aa011c9eb0046 0x2aa345cb450d36)))))) (q (q (q (q (q (w 0x135431740ab893e 0x2d144f586390d37 0x6041c347319c36 0x14d459f852d05c6) (w 0x8c5ac873116a2 0x27ac5a285fd167a 0x14d42b585e9043a 0x2d1434789eb168a)) (q (w 0x17ec306438793d6 0x2cf4171865b0e63 0x189c3d089a90eae 0x2d442c989eb0602) (w 0x2d645a283870b76 0x189a3a1c57d0046 0x16ec5a88593167e 0x1e1e0118b45070e))) (q (q (w 0x2d643ab8cb91679 0xe1c2dd8b510046 0x1d0c03b8a65168a 0x2e92011c78713d6) (w 0x1a7a1c3c235135e 0x129458c469f8046 0x1d5e25b87ba8e87 0x18323c3c171133d)) (q (w 0x8c5328acf0c96 0x2d42325c4350bf6 0x1f9c18f804903f2 0x17ec147855b0c1a) (w 0x1dc2ee80390afa 0xdec3a88583060e 0x2d142a1869f06c6 0x200c2c2864b053a)))) (q (q (q (w 0x12c70d85711042 0x17f42ac8b3c83f3 0x17745158735063f 0x8c5678b45060e) (w 0x7e45ac869f06c6 0x2cf21bdce1b0822 0xc7c3ac45598bfa 0x10441bd8a650dba)) (q (w 0x1a7c1b18023159e 0x58a0fcc1f916b2 0x7e42be831f8046 0xf543b841f98c06) (w 0xc1c70d437b87fe 0x2d1408d817114ca 0x8c0fc8b59159e 0xd1c398411b85c6))) (q (q (w 0xbc208dc5590236 0x2e7c30d43d58c72 0x2b3c1c3873087ff 0x2cf417185dd0046) (w 0x102c398438796b2 0x7e408d85fd070e 0x27ac08dc31f0afa 0x148c10c851e83f3)) (q (w 0x25405680dc863f 0x11ac31a83990666 0xb0601a82c10802 0x15f424f8aed0bd9) (w 0x27ac011841d000e 0x18540368a38870f 0x150420084690be2 0x18342fd89ea80db))))) (q (q (q (q (w 0x75c5ac4387870e 0x102c532829f05c6 0x174430a860d0096 0x2c31c85fb0afa) (w 0x8c5a28541159e 0x17bc1c385dd08de 0x18522acc9eb03f2 0x2d6414f855b8d1e)) (q (w 0x17bc2378b450a82 0x27ac1c385dd03f2 0x2cf4152855a8bdb 0x15f420585ed0932) (w 0x2b3c3a8860d000e 0x17bc2378b450a82 0x15c4410880303f2 0x8c4f583870bba))) (q (q (w 0x27ac2fd855916a2 0x7e63ce81f48047 0x2b82152c53d13b1 0x21140d58e0b1376) (w 0xab44388621132a 0x217a1c3c79b0cc2 0x21c4422838718f2 0x3244439879b0cc2)) (q (w 0x29121c3c8710af2 0x17f4433455989aa 0x1cac3ca861d05b2 0x127c08d83471ac6) (w 0x2c46184691146 0x12422b84631166 0x23445a411b8442 0x260c5a3455b906e)))) (q (q (q (w 0x17761a385711ac6 0x254c373835915f9 0x260444245ed8bf2 0x17722f7c8ab107a) (w 0x35e446545dd893e 0x17c427b8a2e8be3 0x59a2f8c8e9110e 0x188422b84630b16)) (q (w 0x180e39a82210092 0x2a841bf85c90a21 0x21ec43c834706c6 0x1d34389893b0c06) (w 0x118c23487350e72 0x1d3450e460d89ee 0x3042e486f88c6b 0x1d641bf83811542))) (q (q (w 0xd8c21e86350e1e 0x21ec43c882d068e 0x20428240c189ee 0x9c44c383651212) (w 0x20c405286cd12a6 0x17843e288a1114a 0x1c3c3ac824712d6 0x13dc0de82f70dbe)) (q (w 0x30411e82c7097e 0x18842c585f10c1a 0x115c231846d08d2 0x884024800b0c76) (w 0x1834060823d0dfe 0x88402485f109ee 0x11a423186210b16 0x358a060c45708da))))))))) (q (q (q (q (q (q (q (q (w 0x9c645c872903f6 0xd1c13886df1299 0x2c06088a91172 0x884231846908da) (w 0x12fc16340c188ae 0x2b3c39a850593ea 0xd1c11e876704e2 0x22a445c888303f6)) (q (w 0x124310858b0016 0x6cc515803283f7 0x21ea019c363047a 0x37e433280330bba) (w 0x91c4b5857b0cee 0x13dc1b1843d063e 0xabc43c4033983a 0x27d42f780331062))) (q (q (w 0x1cd43ac82c7097e 0x162c00586df0e1e 0x21e2019c5c70c42 0x1414246416782ce) (w 0x18842c5823d0c06 0x3040fd803309ee 0x11b423482210092 0x25a20d9c45708c6)) (q (w 0x6cc43d887f068e 0x13dc019872902ce 0x11b400580c103f6 0x1884231858b08d2) (w 0xc4422b82210092 0x127c4c24033837a 0x18842c5893d118e 0x2c46184691146)))) (q (q (q (w 0x8842ae84631166 0x29ea019c4570066 0x1b7c5df89cb059e 0x162c05289310bda) (w 0x30669f82f70c42 0x20dc41987790d91 0x162c234846d0016 0x59e310845708c6)) (q (w 0x22141a384f90d91 0x2c43d887910fe 0x46a0d9c6210b16 0x30208dc0330f72) (w 0x253c0b340c1850a 0x18240d9811b0182 0x118c22b8d3f0096 0x1240de846908da))) (q (q (w 0xc4401987b90442 0x23a2019c5fd037a 0x2d6a060c8590e7e 0x18ec319411b8822) (w 0x19fc2bc8ac482cf 0x253a060ce0b0182 0x1b2c12a83eb011a 0x345c2c586d50dc2)) (q (w 0x2a340d9c2370c42 0x12740608b09036e 0x16e40978e0b09de 0xcc31d855d0f72) (w 0x162c2fe87ad02ce 0x1243108d170bf6 0x4bc27740c18096 0x1dec3c7861d093a))))) (q (q (q (q (w 0x18ec56780231c16 0x162c2fe81670066 0x8dc3108d170bf6 0x7ee060804b0092) (w 0x1e7c27c8b0910ad 0x1e5436a86cb0366 0x345c2c5863b0c3a 0x17f470582370c42)) (q (w 0x2d1402580490bf6 0xc4413f84ef093a 0x16ec29d8615025e 0xcc31d80c103f6) (w 0x59c18787ad02ce 0x127465040c189aa 0xc3c2778d3f1c16 0x2b3c011812f0622))) (q (q (w 0xb44019863b13ea 0x304019863b0c66 0x188468b85fb0b16 0x1354168416789aa) (w 0x18ec0b385bb037a 0x17f406087ad0066 0xc045fd890e8067 0x2bbc42e40c1846a)) (q (w 0x6ce3c8838682cf 0x6f614085790181 0x23da0fdc49f1421 0x127c481416782ce) (w 0x19d42e080488443 0x9c633185ea848f 0x2762163c5fb0b81 0x130433b42cf8a7e)))) (q (q (q (w 0x24c00085c485a3 0xe1e01988e08127 0x25c203ac0750a0d 0x27f2246c6730f66) (w 0x16dc2b145058a7e 0x2b72227c44f0abb 0x136424a804b01c6 0x182c440830511c2)) (q (w 0x170402488e5024a 0x29622bdc49d1a56 0x1dc2e2c5b709b2 0x34ac092849d0af6) (w 0x34ac2fe82470af7 0x1092123c45708a2 0x1e5439588b71402 0x17261a38b4688a3))) (q (q (w 0x1f644418c250351 0x12a2eec801103e 0x23b429e85e182ce 0x250a2f6c8f70da6) (w 0x17c647685ef8066 0x165629d8de10b2a 0x37842ca85ef11e5 0xe1c47b45958a76)) (q (w 0x14ec301cde1070f 0x17bc36945958b2a 0x17bc6f085f08bdf 0x242c50845ef8c06) (w 0x165427c85ff1a56 0x180e577886a8be3 0x23842f8860990a6 0x17c646f85ef0a7a)))))) (q (q (q (q (q (w 0x215c306caef0095 0x178231dc8ef0c6b 0xcc29e863b0b2e 0x2492325c5ef0be2) (w 0x185c01084a50946 0x198e41187e1100a 0x50c073807d0ce1 0x199c32882e7094a)) (q (w 0x5a40b7833d0cee 0x29bc5a387b7091a 0x1e3c3cc874f12f6 0x16bc2d686630f2a) (w 0x22b442c88d711ee 0x20143f0882306be 0x18ec27c8b450c96 0x17c401985950a7a))) (q (q (w 0x17f40d9407d8bde 0x1f72073c00b11e6 0x12a456f808502de 0x12407385d7094e) (w 0x17ec1c785c1068e 0x215c47985a50b46 0x165429e88ef1156 0x17bc03e800b168a)) (q (w 0x18645f2820881cf 0x1c543cb8343146e 0x1d4c4998243130e 0xd1c32c8b470e0e) (w 0x201427c838f1b36 0x17ec21a85971046 0x14f442c8031168a 0xd7c2ca88ad0bde)))) (q (q (q (w 0x226a0d9c0e70b2e 0x165c03e81b3058e 0xd645dc41b381ce 0x17ec2658d5f071e) (w 0x1654456835f0062 0x232c2f7853d10b2 0x1f407385970366 0x165c3a9871511c2)) (q (w 0xd1c13141b381ce 0x165c45681b3168e 0x17b40738b450b2a 0x235203ec07d0016) (w 0x1122073c8d70b2e 0xd6458940b98172 0x82605f8d548367 0x29443ca85f7144d))) (q (q (w 0x234171828f142a 0x1e3c2618b2084c7 0x2d1403b851d01ce 0x165c6f088c90c16) (w 0x149c46f448d883a 0x2bc42968197016e 0x378403e8593091a 0x1f62cb86350b2e)) (q (w 0x1f603e85fb071d 0x102c24f8a170cb5 0xb8c44d85c101ce 0x208c3f088050372) (w 0x18842fe8bbd011a 0x17ec1c7807d06be 0x237a073c38700fb 0x34ac507438797f2))))) (q (q (q (q (w 0x111a1c7cb450696 0xcc1c7448d9a6a 0x164c5f985fb0016 0x12d4119438f8bde) (w 0x12c1c788f31162 0x39c03e859317e6 0x22ca119c5ef0bf6 0x2fd21c7c8a31206)) (q (w 0xc4464044b58c1e 0x39c2fe86028a3b 0x13e4535459590a6 0x12c30583871102) (w 0x2c468841111be 0x17b61888d668baf 0x17bc07385d705c1 0xb8611988c50b2a))) (q (q (w 0x222c019860b02cd 0x1f42f7804b0066 0x24b4365459585c2 0x1fa4404858b1182) (w 0x1e543ef89050bf6 0x2fe417182350502 0xcc2b788271012 0x166c2cc85950096)) (q (w 0xcc073823311e6 0x21d2073c07d05c2 0x28c48342338bfa 0xc044c68bf885c3) (w 0xdec2fd83548b2b 0xdc32183990666 0x100431f854108d2 0x15fc33f840c86ab)))) (q (q (q (w 0x1441ec8b4a86f7 0x2a142c9837a87b3 0x12fc17584b91a82 0x1c09484d306f7) (w 0x17ec14f82990066 0x35427a83d909e6 0x11a430a835518b6 0x10362a0863f0802)) (q (w 0x12ec026858f1695 0x10346a085b7099e 0x35427a84f307b2 0x18fc30a840118b6) (w 0x17ec1aa84690a82 0x11241bd84f287b3 0x190c09480cf01aa 0x37041e78333000e))) (q (q (w 0xa7c14c84010066 0x150431f861506aa 0x33e1ec85fb08d2 0x274406a8ce30c85) (w 0x150431f8615019e 0xf642fd835508d2 0x1441eb8b4a819f 0x18fc20083d9019e)) (q (w 0x7e42e940cf8a82 0x7e626183ca81ab 0xec42b34299893e 0x12c067816686ab) (w 0xdee058852682cf 0x621e7c5c70bc1 0x59c23684570bfa 0xe2c531888a87af))))))) (q (q (q (q (q (q (w 0x13dc4b9874b07b3 0x2174560855702e2 0x78447683d702ce 0x10362fe8875000e) (w 0x103446084f70e09 0x1c46d849f0bfa 0x1036460816711da 0x19445ce815903c9)) (q (w 0x13ec27e8933130e 0x341c53386d70db2 0x23c445823505c6 0x643bf829f010e) (w 0x209c3f488090b16 0x2b042fe88c11162 0x14d430a827f02ce 0xf5c206804b02e2))) (q (q (w 0x21741e788f70c7e 0x2c426984468033 0xf3e2f9855703cb 0x1b6c14881ab0855) (w 0x641e789590eaa 0x10342fe804b02e2 0x22c442e88c107ae 0x25b44b9401982ce)) (q (w 0x24ec18f861282cf 0xa461b186d71396 0x6647285fb0031 0xf3e02482d914a1) (w 0x22da138c2710ac5 0x2c9c45943d79252 0x8361068530881b 0x10ae24f84c31aa1)))) (q (q (q (w 0x193a224c95f1815 0x155e508842900ca 0x155c1db83410749 0x1ea42d189050e02) (w 0x25ec3ca872b0c4a 0x121c2bc86170f1e 0x155e0f38a6c876f 0xffe0a182e707fd)) (q (w 0x159e2c18a0f1705 0x6242d983030eb5 0x189410686268313 0x4e0098354841b) (w 0x1dea1aac4590725 0x1a2c7c4fd0486 0x17ec00580190c16 0x175e25688e48ba7))) (q (q (w 0xa141e745e18016 0x29d44608843011a 0x17be00588750b82 0x3c42f7846d11c9) (w 0x12742a185e10bfa 0x2c2e9888b0032 0x11a422b8b108ba7 0x174c47b849d11ca)) (q (w 0x1c29e80f11182 0x2c2eb800b0032 0x14402684ba8ba7 0xf0c1e0861c809b) (w 0x182c1fd881080a3 0x8dc12c8171101a 0x1074003805d05b2 0xc1c4e780088783))))) (q (q (q (q (w 0x243c9880c8013 0x23440589cb1352 0x206c41280070782 0x10744e5849f103a) (w 0x1bfa004c9a9150e 0x17ec41243c188f6 0x2072004c009102e 0x12ee41383fb8066)) (q (w 0x244445e8a1306bd 0x8dc4e582d90bf6 0xc1c1ba45d79352 0x26a416c878511a2) (w 0x157400343759396 0x1074509865b06ea 0x272c4d482d9046e 0x13dc1e088b486eb))) (q (q (w 0x15742fd88b9000e 0x7142eb802306ea 0x28542b58de91b3e 0x26a411b890f05fa) (w 0x34ac54343758dd6 0x1e7c5c88e228783 0x8dc12a895d0492 0x2fdc47b45d785b2)) (q (w 0x11bc1d784408bc3 0x2e944218bed14b2 0x290c2db8b991116 0x6403b853d0ba6) (w 0x3c446085e10016 0x640b1853d0bf6 0x272c4d482d90016 0xcc1e0444186ea)))) (q (q (q (w 0x18521e0c4411352 0x23022e9c54302fa 0xb641e088db0cb6 0xf0622083751352) (w 0x178647184418bf6 0x241a0cecceb0339 0x264a2f7c8070fca 0x1a6a2f8c4d11a66)) (q (w 0x17842dcc63d0b72 0x17864d48cf90046 0x110467c857911e9 0x3ba2f0c9a90bc2) (w 0x127c4d48cd1010e 0x1a143608093057a 0x99432a866f0d2a 0x243758237064a))) (q (q (w 0x44c67c83c50036 0x9644d482d90c36 0x8c2a789cb05b2 0x24e11b89a919f2) (w 0x1fc4038c8b1239 0x110400486ff0126 0x44c67c83c50036 0xb6412c89a90c36)) (q (w 0x1952049c9cb046e 0xf140048685064a 0x26a416c861b19f2 0x24c20f8069186a) (w 0x186c089801b158e 0x8dc16c82591352 0x11ac01d40939396 0x3ba06bc0d701b6)))))) (q (q (q (q (q (w 0x8dc51882bd00e2 0x1b0432a86950dd6 0xf14004801d0cde 0x33e40f682d90c36) (w 0x1bfc23d80931352 0x367c0aa81090a16 0x1bac11b82fd1bd2 0x33e416c861b0126)) (q (w 0xcec21940099352 0x110400488f880e3 0x115439740098bc2 0x1c29e80f08127) (w 0x210c368888a81df 0x3c600c82a7053a 0x23dc24f85791a89 0x17ec460800711b6))) (q (q (w 0x6fa084c8ed1162 0x1c9c0b2895b145a 0x127c07889b50b96 0x17f4421803910ea) (w 0xd8c08483070a86 0x2b0446088e50032 0x236c47684f71162 0x3c62fd800703c2)) (q (w 0x239400c863f0ba5 0x1d2c1ec88428213 0x12c2bc8a1d190a 0x233c22b810911ee) (w 0x1c27b81e101e2 0x230445888e511da 0x17ec50340f18bf6 0x233a089c5fd10ea)))) (q (q (q (w 0x222c11a828518fa 0x290c421887508ae 0x23dc18385fd0212 0x2b0446088e50226) (w 0x3c600c80f10bf6 0x52c4d3807b062d 0x210c24f860b1116 0x236c32d879503fa)) (q (w 0x8cc17188c101de 0x3c423485fb0032 0x17540e1411391ca 0x270419d81650ed6) (w 0x15e408988ed1a5a 0x1d3c47b854702fa 0x210c01a87970eee 0x236c32d879503fa))) (q (q (w 0x11a408488c101de 0x17ec472823305c6 0xda200cc0f10032 0x140c0c289dd07da) (w 0x3c60c08bd081df 0x206a084ccbd0b9d 0x1acc06941138b82 0xa3417185cf0dee)) (q (w 0x34e02581a10492 0x3520b2c2e30b9d 0x17e2ce805f00c2 0x1562030c0d31049) (w 0x16ec3d240d38c7a 0x5f625d882481ab 0x32c4128ba70095 0x16c02e808d050a))))) (q (q (q (q (w 0xb8c140810880b7 0x203418388230af2 0x2052065c82500c2 0x32c0da880b00b6) (w 0x17f4407860b1022 0x2094030880d103a 0x32e140842080b7 0x27242e080a10afe)) (q (w 0x107402d849f1036 0x17f4407862100ba 0x207422b860b1022 0x5f44128061101a) (w 0x4262fd881680b7 0x44a02dc82500b6 0x25ec40989db0bf6 0x355437a86f306ea))) (q (q (w 0x209402e83010502 0x16e0be805b1032 0x209402d860b1021 0x203a02dc061101a) (w 0x16e412805b0bfa 0x150c02ec1e71045 0xcc22b88270c2a 0x2e34030880d103a)) (q (w 0x15c01e804100b6 0x44e4128055007e 0xcc31f805d104d 0xf4020805b171a) (w 0x209402a803f00ae 0x422089c81d0226 0x59437b86d51426 0xa9c405827f05c6)))) (q (q (q (w 0x203c14e8811046a 0x203441281130546 0x17c5c6410980c2 0x15c01e804100b6) (w 0x42440c8055007e 0xfec412405f9046 0x2074183805c8227 0x20344058113104e)) (q (w 0x16c5c6882500c2 0xfc02b803d0082 0xc0448f411380aa 0x20940198827014a) (w 0x44e08981091032 0xa7430a863f00b9 0x18440681131022 0xf4020805b171a))) (q (q (w 0x209c02a803f00ae 0x17a02ec8250066 0x2094030880d0a86 0x2094019882700ba) (w 0x205424f8a5e80bb 0x1742318469102e 0x209401988270986 0x16c5c681091032)) (q (w 0xfc02b803d0082 0x58a01ec81d00aa 0xf440d882500b6 0xfe2538b66807b) (w 0x1232020c0350229 0x16f426e87bf0c0a 0x15e019883880ab 0x1cf4373826d0095)))))))) (q (q (q (q (q (q (w 0x14ac1ac8181087a 0xcc4628057014a 0x14f42de852d00aa 0x15414488c50822) (w 0xa9444080570066 0x2c46880330b7a 0x18e43d240578066 0x157c378858c80b7)) (q (w 0x2a22020c0350082 0x10e439a89a905c6 0x17425f8a9280bb 0x34ac2de852b06b2) (w 0xe3c310858b0016 0x18842c5800b1a56 0x17f43d286050082 0x154019800b0096))) (q (q (w 0xa9c02d835f0bf6 0x15c05e853d0b7a 0x1b7c5c088808083 0x15602480330882) (w 0x15e37882030ac5 0x60402080550095 0x14f42de82a50a5a 0x1dac0af837c8083)) (q (w 0x1ad432e82f30ac6 0x51c0a589df0c8a 0x65c5558b0701ba 0x17ec2fe80410a5a) (w 0x11bc29e855f1612 0x2fa202ac035054e 0xdbc02a85b70a52 0x156153853d006a)))) (q (q (q (w 0x2c430a85270c89 0x17041ed405b88be 0x17e66c805d841a 0x164c2db833700b6) (w 0x17ec2fe804b0032 0x426488804a80c3 0x33cc33984a909e1 0x21ec43c8343068e)) (q (w 0x1fcc3de887d020e 0x16942d18cf7007a 0x1cac370897b00ba 0x4243ca878f0e9e) (w 0x12c00c833700b6 0x34aa02dc5fb0bfa 0x110450a8049058e 0x41e2fd804b1352))) (q (q (w 0x41c36f8cf71101 0x16c18380190096 0x154030852d0302 0x182c020853d054e) (w 0x277c56983ce80ab 0x4f409b8dc900f6 0x16e2fd85fd0096 0xbdc2b58af3121d)) (q (w 0x484201813f0bce 0x8746e4809f009e 0x1974486404f87a6 0x181402780150d6a) (w 0x12c695805b088e 0x18ac2fe81b70bf6 0x5605b85270b6e 0xc4c10381a30979))))) (q (q (q (q (w 0x170426c85c50a9a 0x65c05b8527002a 0x10429e85b717a2 0x294200ac60b0bf6) (w 0x382c6e4857b00f6 0x6dc2e0854d15a6 0x23441c404f816e 0x34ac4f78451116e)) (q (w 0x2a3c1188b2c80b7 0x382c0cb81770af6 0x16c2e0804f15a6 0x18ac01c81b70096) (w 0x17f42fd83370a7a 0x2fa2027c60b0082 0x4b40cb83d10c0e 0x134c22b8527016e))) (q (q (w 0x18ac01c8015009e 0x5602a853d06e6 0x20b202fc05f066d 0x2d7c43787bd0fb6) (w 0xf422086df07d6 0x186024857f15a6 0x1cac3708cf706d5 0x14b40c089110f2a)) (q (w 0x6419b805f0b26 0x23426180aa80bf 0x21f4416887b10fe 0x1bfc3c08618813f) (w 0x33dc36f89a91396 0x27c11a81b705c6 0x60403082c705d6 0x6dc00a805f17a2)))) (q (q (q (w 0x6429e835900aa 0x17ec30585fd0096 0x26a408440158082 0xcdc00c805d0f42) (w 0x1042fe85fb1732 0x5429585930c16 0x347c3c540558a7a 0x117c02d804f09b2)) (q (w 0xcdc02a845d08ae 0x12c29e80151732 0x1042fd860b0bfa 0x13e3d387d2802b) (w 0x3e407983ab00a5 0xe9202ac1d1039e 0x16e19387010ae2 0x317a02fc23f13fd))) (q (q (w 0xb4015802f09ee 0x1fba030c7fd0822 0x10d4259409f834e 0x3ce2fd87f88157) (w 0x184403851b02c5 0x41e01987fe80c3 0x2012084c63f0ffd 0x41c404810903ce)) (q (w 0x2ee43fc4107900e 0x12c40341098bf6 0xa401781088227 0xa744374109900e) (w 0x4243fb411584fe 0x1843fd811515f6 0x1d7c38a8807020e 0x44c65987610dce)))))) (q (q (q (w 0x1d8435b8113013e 0x13dc01680291966 0x2bbc2fe87f080c3 0x1fcc55a87f0813f) (w 0x2004015860b0bfa 0x27c3f7410780c2 0x20244028579020e 0x27e3ff80330c7e)) (q (w 0x1e1a083c53d03c5 0x8d408387ef0506 0x117c2fe87f30fe2 0xb4014802b0356) (w 0x27e0308801013e 0xbd2083c08d0fd5 0x1fcc0db87f9046a 0x17f430587f10bf6))) (w 0x200401680290056 0x42604f87ed00c2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,7018530795329335148238718489501715),(3,136904634491092),(4,27984879669),(5,2089179),(6,9445854494552153841833),(7,75263565325835445680275609),(8,1121524964774281385),(9,8707921668563799457955),(10,136904970133673),(11,118210252177591),(12,17047691390),(16,3113005),(17,1917037),(18,1085498367583641769),(19,831994842449396930543895257113),(25,17114800353),(27,11275534473),(28,13423018121),(29,13423149193),(30,17),(31,186922681647181),(32,1148554809949610153),(35,15089778950057228369924),(36,16711630906),(37,2039860),(38,121510666338477),(39,8855509141299146621127),(40,208912377225276),(41,13691617436),(42,1058457525413044379),(43,1071985916011389090),(44,1824000733125672966),(45,14499631777181145325637),(46,115461603215632674245828718),(47,14647012062340782800900),(48,843783),(53,67707889633648525634347033),(54,5192913425520880278843218493776024),(56,990910679572709445),(57,136353670561861),(58,855786745618432149),(59,136904902926505),(60,1071984270165729319),(62,1121528264315101295),(66,59378191794212),(68,11363446580123690835993),(72,10182836931263069331474),(73,1040455223679312073),(74,873797844385079445),(75,959373384130699413),(76,6789226077373263454344),(77,23575750731573682906464262),(78,31133234465860564644601909),(79,136903627317255),(84,136905305038960),(85,188022327517191),(86,873798943896707223),(90,106664910143639),(91,118210520432791),(92,7969961822627082723490),(96,65289926931158200603828277),(97,1049465171914481850),(98,14094924830806597451855),(99,215427259534895282353441234952),(100,314455510358071176356681531396),(101,279253417023766550),(102,1144042963245850727),(103,1121528813467541672),(105,140203907621051),(106,140754603090151),(107,68008866511834724789567636),(112,31606021167544139204145519899826778643484100395014),(114,123157786034227),(115,136905305702511),(116,15121510078609214046209153087049875460),(119,886463599383047497444481114147),(120,1085496718383702055),(121,16710795271),(124,106665178579099),(125,1657439569421631529),(127,986394983572717723),(131,107597534220988089853354009),(132,136903627448327),(134,1441185969377509405),(136,126033874385065670141329412),(139,130869614444426742494085140),(140,1860040527677186101),(141,242663753972343489486328840217),(146,1121522766086627540),(148,995415378645057725),(156,314464577301718287724759269380),(162,158331889221656),(164,1715922041402204228),(172,1603468390025502793),(177,16711991515),(179,3800358080444436348936),(182,1144046262184230998),(186,10773132750418941878306),(189,72846340749793457857699976),(191,9445746394416664543327),(193,14647174186978827886626),(195,1144046262184214612),(196,69825900961833),(200,10846928735012546469922),(201,10847144907794660253730),(206,7896107292886784344231),(210,970644126849359521332597170201),(211,1333094629511577608),(212,314455510358071178005948973060),(214,136903627563161),(215,2576019541155550585671783714701316),(216,1387155418031357977),(217,1540340482491244631),(218,127008694264009),(220,314462461829107905917286924292),(221,1474612),(222,7969961783588983070773),(224,38387564232380471254048809),(227,1914088669464338473),(233,572019282264178729),(234,1053946778960019610),(235,3615931166605556752425),(236,122060287959193),(238,1342104578082299938),(242,123709555400857),(243,8523751527),(244,1039908018682140691248810344452),(247,127008023060633),(248,128452353101016640017219620),(249,67707889633648525634347028),(250,1720444884026613847),(251,128657827258530),(252,4685968441264879362108),(253,508960640070230084),(255,16108069041),(256,127243427452557489923858453),(258,130304812941468),(260,96716353217666191829688341),(261,1914091971288031279),(264,136351656140851),(267,1058448727910678691),(272,508956791376855113),(273,62129319673903),(274,1441185969377484841),(275,136349642858551),(277,11216124826914795126824),(291,1144051209114148957),(293,15385093523612199698485),(294,486421199107579952),(295,1042375135155454510495603130421),(297,126034464676388372138213380),(299,210470662604424519479910858758),(303,6936804533563641110676),(305,50583239565337),(308,421967250557172199599835668075929242042372),(312,72846562344939213769277608),(313,1148554810352263390),(328,51343703222113254711065199555440082950),(332,4685968440714855096380),(341,1148547113099509926),(343,1396163717200535577),(344,115758816687716191296962619),(345,10994736877532027912235),(346,8486502191785355862216),(352,4888635186667774761822311968743577),(355,16711901371),(359,1071983718397567145),(360,119687161433097691044380678),(362,1896063277382287382),(368,14456936645532034035208933836733857796),(373,119861130461267),(375,112162871140533),(376,140754602877115),(377,14228742341),(387,1121528813467279513),(394,1270046984178466843),(396,435574391173376788740789441364833385627652),(399,1612345298024710191),(406,13208985781440727531558),(408,128451984265228652957433923),(410,7896161310237211942935),(412,9150666053125447942254),(415,65305546098163960627262069445190795268),(417,1531270608053706825),(418,1657386792662163497),(421,13135162773049664241864),(424,242661032893111665791353634836),(425,139654621216831),(426,123709488029849),(427,123160135106733),(429,1540300897656692758),(431,136905304703000),(435,572013783364026447),(442,1878137942334464053),(443,1878059873988960291),(444,23576045938024008080572432),(445,136904298913945),(449,8301940156211544694937),(450,101561870416186148748034056),(451,1711496516294549557),(452,93696436884974090198638617),(453,1013428677844066457),(454,1148549862080168091),(457,123709555400887),(458,208913316880437),(459,8892344063958369771673),(463,2170443155346935090975243673583620),(468,9445818464107142906029),(473,123157786050623),(475,31606389158426126326706818863045473357092729438212),(478,208914793275469),(479,123159665344595),(480,1878137948038717493),(483,1040449724912836771),(484,1414162722144469018),(485,572017632124567612),(486,1071985918561763498),(490,1148554810352132283),(491,4543789653634498269762549392752695),(493,1720477324451766382),(495,13578415989046484197455),(496,13577312604388126744624),(497,210015244394575),(499,1927014620883923180365153438924806),(500,130857655681099),(507,1513254010252525640),(508,1513271052884099148),(510,1085498367852109997),(511,414365254336880665),(514,58830784856124),(515,15385584476991726772274),(518,8043744303014377939028),(522,4694460689036342772768895390291027060418723844),(525,508967238280634409),(533,572007186294284347),(534,574473699433001613256222384281),(535,15532667449810442690601),(536,27506198712051302064660488),(539,231452701007907),(541,72539607947021556789100604),(543,1085496718316200105),(544,229264884981813),(545,3800452665383399792678),(548,210563725221973),(551,77380144848958515431923898),(553,999917329071923353),(563,136352864313413),(574,572016532612939831),(575,2231332483792551053195901590274098),(581,470966416093431625870345749205055105531910),(584,15436873827),(587,1013431976378949785),(588,314466391686580903445161623556),(597,1523770),(601,188030850342919),(602,3468402264857574424644),(603,123709890928812),(604,14966816955),(612,28715309017133162613047302),(614,14315182367881767813124),(619,104465887043737),(621,12349530278),(623,486422848576331818),(624,1541591888941272553707278082113540),(625,572008833413980182),(627,6862999497235124338738),(628,14905428604010761609250),(640,6287861445034861686845379528671236),(642,69822882502625414641688712),(643,855786745618448533),(644,127008090284233),(654,1148544910854889641),(663,12617998506),(664,981884782848458815),(677,140754602959031),(678,120409543688347),(680,414379000178581529),(683,8486484176281428435039),(685,8043735262827290992661),(686,1085497268340842666),(687,972882535221764232),(691,53882244472909),(694,572019282264277054),(697,195720251088973),(698,1486240109874995269),(699,208914390622285),(702,128657491075162),(704,117279824537068540302327812),(707,77380144857965714686615757),(711,227054654545955),(714,4685981961960439603253),(719,3984920108869878431818),(720,15533275520425351880754),(723,226506643832892),(725,1612347497383387183),(732,140203907703009),(735,210015244656687),(736,136903896236219),(740,1603340848153141321),(742,14352066841134760067078),(744,9445854494552153727129),(747,93095110286502003544096821),(748,1607835650345312324),(750,8486321998864409075753),(751,122060220711067),(753,38387453542908282603651134),(754,1486237360290619461),(758,1148554809680781481),(759,74956278805445373977575440),(760,1153061707440644309),(762,487305453014498292990516966988141828292612),(764,237501088940082),(772,123157383282801),(773,136904701305001),(774,16711032873),(776,486421748863377444),(783,1071985916615409820),(789,136904701567177),(790,9187564043776003080376),(804,14351864145614343290884),(806,14499438098204019703812),(807,1769969080590188548),(808,14647012050793696116740),(809,14942159955973048942596),(810,14794631044877875544068),(811,1842015131635154950),(813,208913316880444),(814,132507057873052),(815,1677910021),(816,3547457),(819,14315015698961427202052),(820,14499483139698522718212),(821,14610163604140780027908),(822,1805986334616190982),(825,1751943139087745030),(826,1144037462735388731),(827,1783468336479338502),(828,119988027662287466500734994),(829,117570176023058208151322642),(830,841850007206675450817648435240),(833,3252501),(835,38385424153314360788303876),(836,1396149973036736534),(837,1148546563343573101),(838,3514649),(840,3186971),(841,4685882870122777395253),(843,14094370921041806483550),(844,208922243137644),(845,140754603065569),(848,11438098344863561375785),(849,3219749),(850,3252517),(851,100067035119783),(853,3252519),(854,633893310382795286448174571714),(858,1085498367852232860),(859,3547433),(860,13758865588),(861,3219755),(863,70125372288515545213763736),(865,233103042428978),(869,231453774987314),(871,3514711),(874,3449141),(880,3449143),(884,3383611),(885,3416379),(887,3547451),(892,3984938119419493163028),(893,3383643),(894,3416411),(896,3219787),(897,6491123774564556857594492190171161),(899,486442641329258546),(900,3252551),(901,7870367241694127578591702049595417),(904,3449161),(905,3481929),(906,3514697),(907,1396148323769294870),(908,107603031841645752912257078),(909,65289373781066162262687892),(914,1531274456545771587),(916,3416405),(917,3449173),(921,3383639),(923,3449175),(925,1071985916682657955),(928,1720444884227907663),(929,208913316618269),(930,1387139475112828948),(931,1085498367583903945),(932,1612347497383321641),(934,3416421),(935,3449189),(939,77380144799411771429953708),(942,4685936919366223913033),(945,121510263562434),(946,3416427),(948,3481963),(950,12617996332616766644249),(952,1153045214430691536),(954,11438017276772003266728),(955,3481969),(956,954873082366435352),(957,227055728476210),(958,572017632124567605),(961,195719982325801),(964,130857655943341),(966,2213875031462952386601),(968,1080956278068961333),(979,119860459299015),(980,210015244501039),(983,23891640325),(985,14352138907528783331334),(986,12765570287955625025562),(987,195719647043657),(993,15532464787827211018276),(995,210563859537958),(997,195717969240100),(999,1720444883825385534),(1001,1080994768224878794),(1003,14647124667723489001476),(1007,3984766966688788135956),(1009,68623971403460006760400904543151374340),(1059,16107962477),(1100,572007186294161470),(1151,1148549312122904759),(1152,3121509),(1153,508957341132669001),(1154,1765453937969856518),(1156,255039224581488759048977383428),(1157,123159531028549),(1159,25502253109),(1160,25502294069),(1161,1720444884026351671),(1162,11437553315291882373142),(1163,3383607),(1167,572007186294095894),(1168,20871741499),(1169,3984938123268387938354),(1171,1062978718233223331),(1175,65289926931152704991846453),(1177,3481957),(1179,968378385771700377),(1180,140203706212539),(1181,3481959),(1183,1008905282778734613),(1186,9372062942631488618556),(1189,60480320782389),(1192,1630365194897940522),(1193,3615953696699328118806),(1194,38386863039906499629850649),(1195,195720318345252),(1196,1603335349118509092),(1200,136354073313373),(1201,1540287703517159503),(1205,108211478892380371997573199),(1207,38387010726462824154325017),(1210,13208364209366475857993),(1211,38387379683865596896174135),(1212,210022760964190),(1213,3383679),(1214,59377587773466),(1215,1387141674135920659),(1218,3800443657084633423922),(1219,3514709),(1220,1040432131384615062),(1221,1117024657506951275),(1224,486442641329111076),(1225,1148541614467752086),(1226,1144046262183952436),(1229,1030031402612367521627840618546),(1230,72543592529311519367217212),(1232,13135613054937746448420),(1233,1040432681274646678),(1234,572017633064091710),(1235,50581226299412),(1236,3416445),(1237,1040453574143271062),(1238,1153061708514517182),(1240,25502122043),(1241,8302034753247350751383),(1242,12544177830023884349465),(1243,127008090284227),(1245,98967322034233),(1247,1860056470931521615),(1248,195720653889572),(1249,210015244378174),(1250,104465886920859),(1251,1144050657277100124),(1254,59379735502868),(1255,25502294075),(1256,77380440019376194557911200),(1257,75264118629071318338977942),(1258,1071984270166909129),(1259,1148521271623344282),(1261,1720444882751512638),(1262,196819494158374),(1264,3121493),(1266,23891599365),(1267,104465954168985),(1268,1630365194897940554),(1269,16644915309),(1271,25502294108),(1272,1148541614467752119),(1273,101167351930943),(1274,1148554810352296158),(1275,1144051209583525947),(1277,2941285),(1281,210015244501047),(1282,1724938037488025636),(1284,1080990367828926536),(1286,3984960641266122113097),(1288,62128984391748),(1289,11363577188362316300313),(1290,25502122037),(1294,1603343596663775305),(1295,209463542431794),(1296,12544200349122673680409),(1297,1878054926387961875),(1298,1441184320042999840),(1300,4685914399168258302005),(1305,539796868861600480423515447349),(1306,4685936917166395187255),(1308,70126184012817579743191176),(1310,15532644931812305838116),(1312,855784545857093785),(1314,140754602934459),(1316,1044962120432017571),(1317,1531274456680013844),(1318,140754602934383),(1319,1720444884228071518),(1320,3394471156330082484244),(1321,1531274456680013892),(1322,8892393620597372223599),(1323,1657386792662171689),(1325,1080994217731006676),(1326,11363464596172608708628),(1327,3800452668132514504777),(1328,3615985224646304251954),(1332,3449191),(1335,23891632164),(1336,1603340847884443689),(1337,1387141674270367780),(1339,209465488818270),(1340,767586904140746863177292742709),(1342,981886981871714367),(1343,62129789435952),(1344,1724940787072729168),(1351,3394471156330082484260),(1352,4169459615447818666026),(1354,981901277200539672),(1355,31133455840301347552960550),(1356,33249260510085932840009801),(1357,4694447075082885402826061706540818800977166340),(1358,1927594522087743541),(1359,1711491016186822764),(1360,1612349146651091017),(1361,210015244632123),(1362,210022761488511),(1363,89463204128341442194341913),(1364,1071984270166532259),(1365,106663500783767),(1366,1531274456545697812),(1367,129758144053359),(1368,1153061708111864030),(1369,202317723713616),(1371,1040453574143418569),(1372,1441184869865873447),(1373,572007733902352406),(1374,1441211808303480877),(1375,60480320667690),(1377,1657386792527724585),(1380,8539877397150623004739092028112900),(1381,140754603040999),(1382,9445854480257496047785),(1383,15705358435),(1384,139654084739296),(1386,140754602934455),(1387,3615976216347537907748),(1389,1396148323836420134),(1393,98967321255961),(1394,38387564232380472663433271),(1395,1040435979809480854),(1396,11585127268431583174682),(1397,1040435979876753577),(1399,7583735849),(1400,1071984270166909123),(1403,1058450378654703779),(1404,1720444883825385566),(1407,1148547113099706558),(1409,572016532612694076),(1410,954863186761908281),(1412,1153058407294771353),(1418,11437553313642615029782),(1419,11437481256048577101871),(1425,127558852591727),(1432,16108069021),(1441,1720444882952609847),(1443,195720318378052),(1444,1720477324451766366),(1449,210015244501051),(1450,115459278781731209726378008),(1451,4685914397519326462002),(1453,242662544862056434120058617881),(1455,11437553315291949621286),(1456,1144037465285902431),(1458,126458199302230),(1462,1144046262183968822),(1463,228706942173243),(1464,21103076649220553042591711637287256068),(1466,1080990364607701016),(1469,70126220762172394527023240),(1470,11437553315291949621270),(1474,23958749237),(1475,968378385838825625),(1481,3800470677031586553897),(1482,1080990369439539311),(1483,14093884491596361588791),(1484,1085496718383702214),(1486,1603340845535633449),(1488,508960639465988146),(1490,11363577188362450542617),(1492,1603340846676647972),(1495,122060556427291),(1496,16644915299),(1497,572019282264440880),(1498,102266125508775),(1501,10330559518033947336712),(1504,104466155446440),(1506,1540292101295194191),(1512,1085496718383702182),(1515,138665304511909035328179175432),(1517,1117021365884412015),(1518,23958749244),(1519,230284051237417362433687814148),(1520,72544109294887601272307848),(1521,1058450378587398298),(1522,25501851693),(1524,8855482091660547244168),(1530,1540282755446382662),(1531,208914793062453),(1536,1720444883556851791),(1539,1531274456948449348),(1540,13624737989),(1541,208914457780309),(1542,10920972421984172711944),(1543,208912914014237),(1545,1040455223880638665),(1547,572019282264227881),(1549,1720444884228071486),(1551,1603343596932210761),(1552,1720444884227678255),(1553,7248191529),(1557,117661368910023),(1558,11806425148020893351983),(1563,13208440770560141221967),(1564,1042367577930015173592267931652),(1569,104466155413658),(1571,208922041221180),(1572,1896069325300359218),(1574,209464213651524),(1578,215427259018350419494434127897),(1580,255041944849009797556290584580),(1584,25502122029),(1585,1724175665335251888982071854546948),(1589,1153061708111863998),(1591,1720444882751512631),(1593,1008905283852820539),(1596,1441214007125401641),(1600,1040435979809628329),(1601,7010605020107538399386),(1604,11437553330685045260313),(1605,1751954682080706564),(1606,1085496718316462281),(1608,25502253115),(1610,1531271707766530077),(1611,102770500975310554949681181),(1621,945824576729604571422848581638),(1624,1657386792527847503),(1626,1441185969377550384),(1631,486422848643465264),(1632,1148548761762881719),(1637,1720444884227645487),(1639,940939010721994251028346396754),(1641,25502064669),(1642,12618144960200965808201),(1643,11363464596172743024660),(1645,896301837887633380293108015195),(1646,126457461932231),(1647,572017632728244265),(1648,1121527164602753222),(1654,195720317820963),(1657,508957341266911305),(1659,1396185707164639270),(1660,208914457518133),(1663,968374537346662553),(1664,1148520721666203814),(1665,6247665526216056093914274134720536),(1668,1116993324109840424),(1682,13208350698567593484326),(1685,123159933780061),(1686,195720318345284),(1687,486442642000461874),(1693,16711942196),(1695,102266796671027),(1696,9445818464106941382824),(1698,3984960641266256355401),(1703,27985281083),(1704,69825297350715),(1705,69826236891195),(1706,1441185969377550368),(1707,572017632996999260),(1708,195720250826793),(1714,1896066026765459524),(1719,69826371223611),(1722,1153061707440644279),(1725,140203706294455),(1732,104466155389079),(1733,12550750359),(1743,1414164371814653978),(1745,3984938120519206076466),(1749,139654621692134),(1751,208923317321788),(1755,136351656124469),(1764,873787398487720084),(1765,106665447014548),(1781,1720498215441129582),(1782,136351657132089),(1793,8855274923878597517424),(1794,1657386792662163504),(1797,12483723325),(1809,954862088324022309),(1818,16644472893),(1823,1058458075168858268),(1834,6912581673),(1837,63140905876276551261260658836693368836),(1839,571695479645807662086129040510033537843204)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475784 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ac43a6810701e5 0xb401487f1034e 0x184400862b0fee 0x1fb408487ef0526) (w 0x2aa04fc5fd013e 0xd1c1c0870d0e66 0x1fec3fc8029005e 0x2012014c5fb013e)) (q (w 0x1fc4067890f0af2 0x1fdc3ff85fd0c16 0x1e3c03088010052 0x1b3c2598bde8053) (w 0x130c0878abd078a 0x243c14080cb0dca 0x1eac67b84e3142a 0x1bcc3c7802d0056))) (q (q (w 0x12c01e83010ff6 0x1fcc04f80331012 0x1fe2014c7ff0052 0x27c01487330966) (w 0x134460940298bf6 0xa601488068057 0x25ec37d8a4f076d 0x15e42cf86170f1e)) (q (w 0xf4014849f0816 0x23ac51a8888805b 0x2272017c8f9113a 0x2e4c44440618422) (w 0x27e475889d10b6 0x27a055c46b0d7d 0x215204fc8eb09ee 0x21e2065c86d0bba)))) (q (q (q (w 0x218c3e2884b0272 0x21f2079c03d0052 0x1f34433884f0272 0x33a083c03d0052) (w 0xf44844109860e 0x44e01e8666821f 0x19aa08ac03d0cd1 0xf4023412d807a)) (q (w 0x4e601e8654808f 0x166014803d00b1 0x51e014803d0cd9 0x57e014803d0cad) (w 0x59601e80290ce5 0x5de014803d0ced 0x5f6014803d1209 0x19420c2c0290c91))) (q (q (w 0xa432641a38052 0x6ae0148652834f 0x2dc20dbc03d17bd 0x193a0dfc03d0052) (w 0xf462c41d18052 0xa401e8c3883c3 0xa401e825683c7 0xf401487e283fb)) (q (w 0x81e01487d68407 0x836014803d0915 0x846014803d1535 0x876014803d0f65) (w 0x7a2118c0291915 0x3a20f4c03d0052 0x396a074c029007a 0x1322119c029007a))))) (q (q (q (q (w 0x397a12bc03d0052 0x6e2132c029007a 0x14020dcc029007a 0x1262136c029007a) (w 0x2b22141c03d0052 0xf420a42858052 0xf41bc42898052 0x9a601e82688547)) (q (w 0x1382152c03d0b01 0xf404d42bd807a 0xa4129409b8052 0xf418c4253807a) (w 0xf434342f58052 0xf463143178052 0xa42fa43198052 0xf42664325807a))) (q (q (w 0xa401e83e6864f 0xf401481ae866f 0xa401e80c8835f 0xf401481a88193) (w 0xa401e80e08353 0xf401485cc81c3 0xf4014833e86d3 0xf4014839e867f)) (q (w 0xa401e8caa86d7 0xa401e82e086e7 0xf4014829085c3 0xa401e81108523) (w 0xa401e82d08223 0xf601e85ee85a3 0x235a014c02900bd 0x17e0b684c30aae)))) (q (q (q (w 0xaf21bcc1650225 0xd1c4ac851103da 0xcd619a891e83db 0x9b21bec1850225) (w 0xe0614081e90dc2 0x23c21c7c0610ef5 0x8c30b439f9316 0xe7e073839e8757)) (q (w 0xc6a1dbc5930ac6 0x27144eb409b8136 0xa8412f43c5861a 0xf3e18885c284bf) (w 0x3660a58aab01b1 0x6460bb86ab0321 0x27d431783cf0c65 0x4ec09b89d287a3))) (q (q (w 0x17ec2ad43d3861a 0x2fa21ecc7d1062e 0x1f1c31340398072 0x98e131804a87cf) (w 0x5429880e71349 0x79c2bc88d30c16 0xc1c46b80330032 0x98e4688263106e)) (q (w 0x22d21f5c03311a1 0x21fa131c2630bf6 0xa3c13243ed862e 0x26d41b385850e56) (w 0x129c3e883470df2 0x17f4434808d09ee 0x79c46b8307106e 0x98c69580330032)))))) (q (q (q (q (q (w 0x9962fd88b50812 0x18542b5829d1465 0x994452846900da 0x21a4183851b086a) (w 0x235c31f85430bfa 0x34ac019801903ce 0xfb2132c5fb04c6 0x230c1238615053a)) (q (w 0x20dc434808d04ca 0x150c31f83070bfa 0x22d43e881e711ae 0x98c69580330032) (w 0xf6443f42478bf6 0xc1c01980190c16 0x21a42fd82631a56 0x99612388d30bfa))) (q (q (w 0x5429880e71339 0x6445a82e30c16 0xcc132824711a6 0x91e2fd82631a56) (w 0x91e12385fd10d1 0x6a2131c5a302f9 0x21443e8887f0a62 0x2e146ac4265848e)) (q (w 0x15f446a824710a2 0x8a465f43d98096 0x2bbc46b43ed8af2 0x17f4434824710a2) (w 0x14d42db85e887f7 0x10560cf89c48807 0xb140e7822f0806 0xc2c31f8af70586)))) (q (q (q (w 0x21a41ec8c230ad6 0xfec12388510bfa 0x21a400c826511a2 0xd1c0b3422f8bfa) (w 0x28540be81b706c2 0x20dc01881e30f2a 0x2f8c0cf8275053e 0x1f44080811d022a)) (q (w 0x161406788a502e2 0x100c46981890b06 0x15ac11782651782 0x2bbc46b863f1846) (w 0x214446885fd10d2 0x47600c83d9048e 0x73c62180130829 0x2f04201811d00a6))) (q (q (w 0x99411786b907b2 0x235c611856b0c7e 0x21a4123885115de 0xc2c46880190bfa) (w 0x642fe886904ca 0x4762d281c08027 0x5c411b828d035d 0x1f4453e85fd10d2)) (q (w 0x12400c824710a2 0x5244d840138026 0x4e1f580128293 0x59e29b85bb1a81) (w 0x1c20dbc5450581 0x17ec48541c180f6 0x27d42a088df080a 0x29fa117c2d3097e))))) (q (q (q (q (w 0x23844298229149a 0x91e25f85350a7a 0xae41c383d10765 0x17e423b878f0dde) (w 0x39447084e70ef6 0x12442fe822f10d6 0x4c208824711ba 0xb4c46284bf0016)) (q (w 0x14f44fb40e58092 0x1240728b610186 0xb1c5b040c3897e 0x30e25f80c3148a) (w 0x39669782351a75 0xb1c25f8a4516c1 0x91e6cf804a845f 0x296c1ab8bb5076d))) (q (q (w 0x12fc5d7824684cb 0xbf4132862116c2 0x17ec648878f0dd2 0x164c5ca80c30a5a) (w 0x8bc42380491ade 0xa041088794848f 0x8f42fe886b153e 0x237420884c11102)) (q (w 0x2ac400982f7079e 0x6400586330c5e 0x12fc3ea88c5048e 0x237c1178049108e) (w 0x25f4241843a8423 0x13a2132c2d309f2 0x99444041ab8356 0x211c25f86330622)))) (q (q (q (w 0x153c073822f0092 0x84600580130422 0x84610882470031 0x34ac0118acf1a5d) (w 0x153c2fd827305d6 0x2b542fe82ad1a7e 0x8be25f821116c2 0x2d841178a450091)) (q (w 0x153c03b422f897e 0x8c611422f845e 0x214c2a785fd10d6 0x15ac6a7422f845e) (w 0x2ed45af855d0dbe 0xab45e883a90302 0x17f4435828102c6 0x645b080c31102))) (q (q (w 0x12fc11788df13ea 0x10fc0b140c38422 0x27d45b085fd0cea 0x101c3d04247897e) (w 0x30c11e85931bd6 0xab417e82471102 0x12fc4fa8b610032 0x30e11788df0422)) (q (w 0x2d8406182c70091 0x84411788df13ea 0x10fc03b40c3897e 0x30c32285fb024a) (w 0x17f463941258016 0x2c00c82c70092 0x1da092c1250423 0x1b7c67b818117a2))))))) (q (q (q (q (q (q (w 0x58c2fe886b0882 0x49444082110a86 0x191400c82c70092 0xdf203bc0c30016) (w 0x11fa092c087011e 0x39c009847509f2 0x30c03b8b610c72 0x1da411a89e911be)) (q (w 0x15bc17183870f2e 0x18e407388e110d6 0x182c440804111be 0x17f4061807716c2) (w 0x8ec0f0852282c7 0x104414486cb0322 0x32c40b588c514d2 0x1d3c3bb89c113ca))) (q (q (w 0xb8c3ca87970446 0x238443585791222 0x2d8431c84f70bfa 0x68403b80130186) (w 0x185a0b1c16311ba 0x1dcc4d4876519b6 0x237c2b78a5709f2 0x58c429801301ce)) (q (w 0x1dc5b0863911c2 0x17fc43542118186 0x18e4470822f95de 0x58c42980c316c2) (w 0x91e03b8d2b047b 0x7c211ec0770479 0x45410a82e502de 0xfdc38f872102ca)))) (q (q (q (w 0x1ebc11e88b719e6 0x8a41f08a570e9e 0x185c3cb87771586 0x15e40b18853048e) (w 0x30c5b0863911c2 0x13c67041f180ee 0xeec4538d2d11ba 0x8443a783b507ea)) (q (w 0x1ddc52b85931586 0x15e412386170f2e 0x1dc5b0863911c2 0x13e0b188530186) (w 0xacc11ec6bb02f9 0x12415d82b9042a 0xa1c08188811982 0x10c173810d063a))) (q (q (w 0x1ba42a7804f03e2 0xf843cd86610f1e 0x164c31b82f70452 0x185c3cb877714ae) (w 0x18e44708579048e 0x12fc0b188530186 0x231403b8b610422 0x18e44f788e08087)) (q (w 0x1e5403b80c316c2 0x8bc69540438086 0x58c42988e10086 0x30c03b8b610c72) (w 0x13e31c89ac8087 0x291203bc63901a9 0x1a9c1e640c387a6 0x16f4296852b06de))))) (q (q (q (q (w 0x24c00341038016 0x43602387228127 0x420b1c21d0225 0x1ea40be4011802a) (w 0x46008800683e3 0x53a108c67d1095 0x102c11041218242 0x214c02088dc829f)) (q (w 0x10741a58aef143a 0x2b42110c5c7114e 0x1d3c110834b002a 0x2bbc48888530f2a) (w 0x8862e3841d10d6 0x8be462804314bd 0x1cd45e282a306b5 0xf2c04383010606))) (q (q (w 0x34ac0f986930222 0xb8c3ea841d0026 0x9961e08b6e848f 0xefc12385c10092) (w 0x21ac20e88c50086 0x142c06042738bfa 0x8d4140892f035e 0x17f443587d50602)) (q (w 0x6b60d688808183 0x64139845f0182 0xf0436f40c1817a 0x3c1ea80490eea) (w 0x18e403b845f0ba2 0x8bc06a88dc801f 0x2c6958639114e 0x88447080c1001e)))) (q (q (q (w 0x3e20e85fd10d6 0x1074005806b0025 0x10740f980128183 0x17040dc804881ab) (w 0x24fc060801901aa 0x17f4435800f1072 0x21aa007c7d5083a 0x642fe804904ca)) (q (w 0x1074021800b0b82 0x21ac03582468183 0xefc02188c50bfa 0x1ae0608013083a) (w 0x1ae035807711c9 0x9dc05683230345 0xa7c39d81770476 0x3342d884370d96))) (q (q (w 0xbdc18187951102 0x285451483cb0092 0x1f546a882e30d26 0x34ac00983bf0086) (w 0x1884462841d000e 0x1ac46e84f70096 0x23142a8883880ef 0x1dc2c9877c815b)) (q (w 0x34ac021804b015a 0x1de035841d000e 0x261c0618a9d0091 0x20e41eb8a211102) (w 0x18e4462841d077e 0x2202056c8dd09ee 0x214c14f82e303ae 0x2b42378b090c2a)))))) (q (q (q (q (q (w 0x18e42fe804b09ee 0x2374695807711ca 0x10c1df806b000e 0x1ae0078541083a) (w 0x239442986390ba1 0x13dc3ea828303ae 0x237402581ad05c6 0x1c2a03bc45b0a12)) (q (w 0x5c40fe80ad830a 0x10a40d887450682 0x8ec39586d50cc2 0x29443ca879b0472) (w 0x1f54171828f142a 0x20e4695804b0b8e 0x4c2058077127e 0x107422d8509000e))) (q (q (w 0x1ae2fe800f00d6 0x1de007862b0181 0x40a060c62b001d 0x13e407240418082) (w 0x3c440804111be 0x102c03588e10af2 0x107403b8d2b0026 0x17f42f686088083)) (q (w 0x10603588e10082 0x10c020802d0031 0x1ac47087d50182 0x5da020c0770026) (w 0x1d643b981a307be 0x88c11c823b0682 0xb8c6978a110496 0x238427b85790faa)))) (q (q (q (w 0x10e435840b00d6 0x4c20e8d2b0bfa 0x1074020800711ba 0x237469580428083) (w 0x10429d80070026 0x3e2fe841d001e 0xeaa020c28502ed 0x3b2021c0e714ee)) (q (w 0x20c2032c065020a 0x30a035c863011a 0x27841ca40778c72 0x30e21788288183) (w 0x33647f83110c6d 0x35600f801b0851 0x39611a83011335 0x26a4072839316d9))) (q (q (w 0x643158995142a 0x4c24f84690066 0x107400785fd0b82 0x18fc56680ce81db) (w 0x7f41a080ac8207 0x6c44bf84290e8a 0x3544168437011a 0x1cac36a866101ca)) (q (w 0xb8c3ca879b1352 0x68424f840b142a 0x4242e38019019e 0x150430a827f0096) (w 0x18fc019810308d2 0x4c07680ad801e 0x2742076c41d0b82 0x12e409886b90252))))) (q (q (q (q (w 0x41631f85fd0b82 0x4ac091812f1905 0x41427584f3009a 0x11a4200863f0bfa) (w 0x30c1af404d8b82 0x6c40b8884e8187 0x1cac36a80c31442 0x30e50a82e30f2a)) (q (w 0x41c016c4c30059 0x27bc3ca872b01aa 0x276a06ac49f0816 0x4c019801913e6) (w 0xa7c20e800f0b82 0x41e577884e820b 0x25ec06a81050096 0x127c05489ef0f1e))) (q (q (w 0x1342fe85c10026 0xcc00c841d01da 0x41c43340d5801e 0xb145988204820b) (w 0x164c1cd80e30ac2 0x10c242848705ee 0x41426189db03ea 0x27bc3c7897b0df6)) (q (w 0x1704009849f0816 0x3c0198019083a 0x26ec0618870820b 0x4c24f80d5020a) (w 0x3b402685fd0b82 0x20fa061c00f083a 0x232c43880a90aa2 0x2dd4305882c81ab)))) (q (q (q (w 0x642618a211406 0x41e24f800f0066 0x20d43058ba510f9 0xcc171810702da) (w 0x172083c013001e 0x64305801501ce 0x15840ff81c281cf 0x12141cd897900ae)) (q (w 0x39c02f80430d2e 0x12c08382a7006a 0x1cac36a897b0df6 0x3544f787950f1e) (w 0x102c00c80c30a8e 0x17f42e08013093e 0x3c01980ed009a 0x1e4400c4043883a))) (q (q (w 0x31543e6404d8092 0x8dc0dc828f003e 0x1c02f8b5280af 0xf0402687a101ce) (w 0xcc02180190092 0x17e025841d001e 0x182c25f8a1316a9 0xcc00c8c1303de)) (q (w 0x2db2061c049046e 0x284c5ba80e50716 0x1e5436a89a90186 0x6432d878f12f6) (w 0xcc23485fd1c16 0x107402f80930026 0x1240258237001e 0x6402587910086)))))))) (q (q (q (q (q (q (q (w 0x3c01980430092 0x24c056801280bf 0x24e20e800f00be 0x4c34980571069) (w 0x33c17e80930022 0x17c084804b05b2 0x6420e80430092 0xe52021c00f0066)) (q (w 0xe5400940578f2a 0x24e0b889a080bf 0x5c404981b11061 0x1d3c39586d50422) (w 0x175a02fc05f0f2a 0x170402486d515c6 0x113a049c04b083a 0x15ac011863f0a6a))) (q (q (w 0x645fb8cf91c06 0x1c025800f0066 0x2b620e85c10092 0x24e05680930f29) (w 0x16142c184fd0249 0x2e744ac87cb04b2 0x20c4414877902e2 0x1d3c36a80930f62)) (q (w 0x8dc16c80ad0f2a 0x10c20e85c10092 0x127c02f40938096 0x10c04980130816) (w 0x93c02b405f8096 0x16142c181130462 0x44009849f0816 0x23c00d841d00be)))) (q (q (q (w 0x1ac1a3804b010e 0x5441d401b8086 0x80427c84f7107a 0xd1c00d8c0b0f2a) (w 0x12c021806b011a 0x17c00880130816 0x304214401b883a 0x102c02580430ef2)) (q (w 0x17c0088013093e 0x12a02bc01b083a 0x10740088013072a 0x10a428781b080d7) (w 0x1ac3ca872b0daa 0x4c24f840b0096 0x15c4e6841d0022 0x17c00880130036))) (q (q (w 0x39438c401b883a 0x22ac2ca887880af 0x182c03e80e700ae 0x11b40258043002a) (w 0x25ec3ca874f1352 0x2a42bc8c0b0f1e 0x44009801b060e 0x3c0198019083a)) (q (w 0xe2c072888280af 0xd1c679824f16ca 0x1e544d480571412 0x127c0f385791816) (w 0xc1c00980a90816 0x107401980190022 0x6c236804b0086 0x4140264011801e))))) (q (q (q (q (w 0x44007804b0066 0x6c1bd801b0152 0xdec00d404d801e 0x2740794057801e) (w 0x17e24f840b0196 0x1ae0a580af01bd 0x1c009805f053e 0x11b402580330032)) (q (w 0x10c00d80110076 0x14aa02fc41d001e 0x4a03ec52d033a 0xf0460580490b82) (w 0x17401187a11352 0x12c00c85930b6e 0x14d430a829f083a 0x13431f846d00be))) (q (q (w 0x3c01980570036 0x14d430a829f00fa 0x13431f805700be 0x3c00d846d0022) (w 0x18c135400f8086 0x2140b783788023 0x3e2fe800e8037 0x61436287030225)) (q (w 0x1edc19e817302d6 0x1e6c330851103c6 0xa3c3a78a7109ee 0xb8c3ca86d512fe) (w 0x9b407282ea8087 0x11a430a829d10f6 0x150c41980431142 0x61c426863f060e)))) (q (q (q (w 0x1c3e481e714e2 0xcc00c800f1172 0x1e54370874f1352 0x115c66a88b28087) (w 0x10e0218a14809b 0x136019804d0031 0x1b408180e510f5 0xcc00c84690212)) (q (w 0x82454a40578c7e 0x269c1808281060e 0x21ec53c826d1576 0x1e54370800f0f92) (w 0x6450a879b0cc2 0x1f2c192405d8066 0x2134711828d151e 0x2284026805d001a))) (q (q (w 0x15ac0c3863f00ae 0x29a44bd8c010086 0x1e3c4d4874f0e6e 0x1f241248a150f2a) (w 0x22e400388b505c6 0x10e0198019001e 0x340a026cc0102c9 0x1343d186d503c6)) (q (w 0x228409c81130d0a 0x33c14681891caa 0x1f24124884d1c46 0x129400c88b905c6) (w 0x1c45a80430946 0x1360078033030e 0x298410c815b0321 0xd9c1b184431532)))))) (q (q (q (q (q (w 0x228445982eb081a 0x984006846908ae 0x18fc27b80330032 0x11cc4aa400d8342) (w 0x3443d82830602 0x13dc02683071066 0x22d417187c9030e 0x6400788b9000e)) (q (w 0x322003c0430066 0x1b540f4400d8602 0x1362fd80068087 0x3c02bc5fb116d) (w 0x29244db80b880bb 0x17e22a83710a6e 0x18e4d486fd199d 0x1f0c37d80e104b5))) (q (q (w 0x1b611c823b0daa 0x1f62fd800f10f5 0x69c0e8833d0a21 0x28c03f8bd6810f) (w 0xc7c0c8407f8476 0xeaa046c4f713ba 0x4ec4d9408f9352 0x2762db85ea8127)) (q (w 0x1dea051c3710895 0xa61a0850d0052 0x782054c6c50455 0x13dc290851f02a6) (w 0x2e66768192815b 0x1862060c4d50c8d 0xa92061c51304a2 0x452064cc2102ca)))) (q (q (q (w 0x31412b40cb8b06 0x3560118c90818b 0x37e200863d02cd 0x952009c01311b1) (w 0x8ec0d140e18216 0x3ce188893681db 0x44a008c0670021 0xe741be41038b06)) (q (w 0x6447c41058742 0x2194305804c820f 0x30040f841098bfa 0x3c08488b68247) (w 0x4a601988b6824b 0x13e186804f00ed 0x12c007804d116d 0x22dc236862c80ef))) (q (q (w 0x3c45e8535053e 0xbdc5e08402825f 0x18440f4856b0046 0x18fc06788a103c6) (w 0xa3417187c9116e 0x3c4268aef117a 0x13c09788330032 0x21340258aef117a)) (q (w 0x17f4092800f1c46 0x5846c4404f80ee 0x13e2fd804e80ef 0x33e35387a70ad1) (w 0x1e00385fd10c9 0x17400785fb0a36 0x14ac067852c824b 0x16dc31f85350b0e))))) (q (q (q (q (w 0x33c30688bc819f 0x13c2e081251172 0x17400785fb109a 0x11b419a88b2819f) (w 0x1c00a80ce824b 0x1e02e800f0bf6 0xc0400784570249 0x39200ac0330032)) (q (w 0x176027807d04a6 0xb8c02e840d1605 0x542fe88650046 0x22ec3e485c10026) (w 0x1f400c8301000e 0x3c09488b7009e 0x8f40e440078bf6 0xa3471181ae802b))) (q (q (w 0x21342fe8865046e 0x3c2fd82fd0f92 0x1c02480330032 0xc5c05f8a24809f) (w 0x1f4582883316fa 0x17ec3e48109060e 0x1bd436f804f001e 0x124019801906ea)) (q (w 0x2fc18b405d800e 0x1f2067c28f16fa 0xa3c18d80cf0c16 0x1bd436f82d305fa) (w 0x124019801906ea 0x6f407340cf800e 0x20cc236860b00fa 0x1e8402e88bd019e)))) (q (q (q (w 0xcc00c804d06ea 0x17ec3e480070092 0x15c025804f001e 0x287c4e74007801e) (w 0x2c009400f89ee 0xce0048b6e8033 0x238a024c4dd0199 0x16ec34d404b800e)) (q (w 0x13e0af876e809b 0x1c63580c115fd 0x18c4060863680af 0x1542b0405d800e) (w 0x4cc0ea40558ac6 0x306003833880fb 0x23c2066c0d30095 0xcb2067c007157e))) (q (q (w 0x36ba072c00714d2 0xa5407287951c6a 0x9f40c0819f019a 0x396003830d04ee) (w 0xb2c1c680d311c5 0xc3413e80e502c2 0x2b9c0fb40e5800e 0x191a073c0e5061a)) (q (w 0x25840474109800e 0x30452b85ff0ee6 0x23d40738cc10b26 0x216c4f5800b019a) (w 0xc3413e80e50332 0x8c34c400b800e 0x340412e83c4811f 0xc34005807d00ee))))))) (q (q (q (q (q (q (w 0x38d42c98a9080ef 0x2ec400388f500ba 0x362c0e280cd11e2 0x1c03b830d0016) (w 0x22bc6a288be8017 0x222203bc007119a 0x222203ec007044e 0x11ac51c40c1800e)) (q (w 0x10b2066c545006a 0x13ec07440e58a8a 0x1c2dc88e281cf 0x4a6615852a824b) (w 0x1e0a04fc007013d 0x9ba097cc611202 0x1222087c10f05fe 0x1c2a44131862a))) (q (q (w 0x54e00388ea8277 0x22fa0adc0071081 0x1c4664161800e 0x5b600388ae82cf) (w 0x23d20c3c0070c01 0x1c1544193800e 0x67e00388f0833b 0x216a0d6c0070fc9)) (q (w 0x1c32041b1800e 0x6f60038d088373 0x36da0e1c0071b55 0x1c71a41c9800e) (w 0x75e003835283ab 0x1a820f1c0070b41 0x1c23341e7800e 0x1ce003807283df)))) (q (q (q (w 0x271a0f8c0071289 0x1c5d841f3800e 0xbe003802e83ef 0x18201ec0070079) (w 0x1c1c74061800e 0x7fe0038dec83fb 0x1412003c00717b5 0x9ea100c19917c2)) (q (w 0x126c0094195832a 0x8262498012840b 0x80601a853f0401 0x84614d80b31345) (w 0xc6200ec01d0579 0xa5c0db401f803e 0x86632f82e0836f 0x16a055c0ab0721))) (q (q (w 0x103c063405b8786 0xe24f8002818f 0x10c2110c7af067d 0x1407742278816) (w 0x8be180838081df 0x4a11ec3ad0025 0x12b40094247875e 0x9462578012849f)) (q (w 0x4a12ac4b10025 0x133c009425b8996 0x99626c801284bb 0x4a07ec0fd0025) (w 0x3d400940f781ee 0x9ae247801281eb 0x4a07fc0ff0025 0x1254009426d8a9a))))) (q (q (q (q (w 0x9ce23883b08027 0x4c204cc2970131 0x93c10441318bee 0x64400082a284eb) (w 0x13b2000c523063e 0x136a0a6c14d04aa 0x8dc1a842778336 0x30414381b084f7)) (q (w 0x102c50f865a84fb 0x127c20580628503 0x13fc2d4897480c7 0x13fc55c8d24850f) (w 0x4942bc81928513 0xa7e0848aca853b 0x12d214ec29d0d15 0x6c2151c3650682))) (q (q (w 0x6ec0e4828d004a 0x3040ff8cd6854b 0x2ec4c442a78376 0xace10e86268553) (w 0x30215cc39b0411 0xaee11a84ab0016 0x114a00ac2130029 0x38c009421389ba)) (q (w 0xb0607e82c4857b 0x956128825500a5 0x4a163c63d0a95 0xd940c240ff81fe) (w 0xb6611e82088597 0x4a43c482550411 0x14c07b80128253 0x1d344d480c285c3)))) (q (q (q (w 0xf404181128187 0x1d02041c1ad02ca 0xb8e1f985a31502 0x72053c0a70079) (w 0x144428c84fd03d6 0xaf615e8ae883d7 0x3ac24081d10d95 0x98a175c17d06e6)) (q (w 0x11640f242638b4a 0x16cc0c783e683cb 0x91c2b0418f8612 0xc2624f8922860f) (w 0x58403985d90b91 0xc66011819f02da 0xc6e0b08a0d02d9 0x54a17fc2ff02f9))) (q (q (w 0x95a191c0071542 0x544a84325841e 0x80614d8200802b 0xa6e10685ad0aa5) (w 0x30b20d5cab90355 0x8e407642fb85f6 0x8dc16b80e081db 0x165c658801481c3)) (q (w 0x16d200aca4f1836 0x8e40c8404f809e 0xcb610081b085af 0x45419383491a59) (w 0x56a0b2c17d02ca 0xa3c0e4828d065a 0x13f427d80a68393 0x18406086cb162a)))))) (q (q (q (q (q (w 0x96c22343278dc2 0x13141f28484865b 0xce61aa815a866b 0x96c24b433f851e) (w 0xd2e1d0803c868f 0xd4607e825d0025 0x1ed2095c12b0025 0x68c07484a105a2)) (q (w 0x189a0d1c341003e 0x1943da435383ae 0x102c39486fd084a 0x5cc16f8a7280cb) (w 0xd5e0e8851085bf 0x60e0bb8ced0305 0x8121adc53f13a9 0x28c09980b7048e))) (q (q (w 0x368a051c265078e 0x304a1afc16100e6 0x91c07f436184b6 0x2a9452040ff8412) (w 0x6a2012c199004a 0x30408381ad03ae 0x100409584ec8353 0xdfa095c25b08aa)) (q (w 0x6141fc833d06ba 0xd7602381130e46 0xd9617481730c21 0x56a1b8c4a70acd) (w 0x8dc15d4375851e 0xdee5ee85168577 0x5f413183e31565 0xba40b98a3c86fb)))) (q (q (q (w 0xdfe2df837c85d3 0xe060fb82bb0ef5 0x1240b68cf302cd 0xe1e00c849f059e) (w 0x16dc200853704e1 0x25e04b843284e3 0x7d44df87a9009d 0xe2e4bd84110986)) (q (w 0xd421c6c2470ad1 0x30ac299438f849e 0xe561c781868723 0x15a1cec4d1156d) (w 0x6641e243a1861e 0x96c15a82088753 0x32e2c280ca856b 0xcf410380ed0d95))) (q (q (w 0x144c288812d02d6 0x2be2076c74f0f6e 0x11341c94337866e 0x1e0c3db835c875b) (w 0x1d2c38682390112 0x2984148807f0b62 0x56c0188a990406 0x130c0b884f7035a)) (q (w 0x59c0b683630822 0x5c40b980a880ff 0x189c0d78369041e 0x1bd43d08629196a) (w 0x22611b800905fa 0x40a054c44d0659 0x1bd44d486190e86 0x614363822b196a))))) (q (q (q (q (w 0x2840548417040e 0x1a437081730d12 0x8bc0f481af031a 0x8d40c7800d062e) (w 0x6b406081d70352 0x61c2268393020e 0x6ec0ea85c70096 0xa2419b406982a6)) (q (w 0x5ac37a87590f42 0x1844129894b019e 0x8c0cf800706ca 0x6ec0d68187083a) (w 0x392054c15303aa 0x4dc28340e58802 0x2bc0a5871b09de 0x10043b841038616))) (q (q (w 0x226410d82d6831b 0x1d7454c8a9714c2 0x6ec0c6816d06c6 0x1044261826102a6) (w 0x80e0d08167071e 0x7c42c481cf155d 0xb5a103c49d096e 0x2a6454b8a610b66)) (q (w 0x83e1b3816d06c6 0x81c101821b88c2 0x54c0ea81bb0342 0x104408384c304c2) (w 0x13d2101c167071e 0x81e08184010296 0xe3c103818d00fd 0x1a405482030362)))) (q (q (q (w 0x224255815309ee 0x12c0d681070b8e 0x1e3a0c6c1bb030e 0x186c547879500da) (w 0x1194230807e80db 0x160c036849d031a 0x6c40b88c231caa 0x130c0a984f70406)) (q (w 0x12ac054838f0822 0x41c0ea85c70112 0x61c02581ad0376 0x13b203fc06902ce) (w 0x141c09b80550bb6 0xc2c057814b0e36 0x4040768794826f 0x15ac32e890f06ca))) (q (q (w 0x13dc072816d026e 0x12ac054838f02a6 0x6b40dd85c70112 0x3722072c1870096) (w 0xd3c139892701f2 0x24c03a8433069a 0x10041c7856b0616 0x1d403885108127)) (q (w 0x2c0c3ca82f70e9e 0x24c1074071921e 0x54c27b80e500e2 0xe3c20884c304c2) (w 0x171c04484ab0152 0x12c0d681bb03aa 0x1d60d08167030e 0x1bec1cd823b0419))))))))) (q (q (q (q (q (q (q (q (w 0x16c42d985650d96 0x73c3ca878f0b26 0x12dc30d81f10b12 0x24e2558107093a) (w 0x13dc0d0821b00e9 0x1044261826102a6 0x171c04484ab071e 0x61c02581ad0376)) (q (w 0x30dc0be407582ce 0x48c3d18a6901cb 0x160c03684a50196 0x5c461181891caa) (w 0x1fc04980750362 0x61c1c784c30822 0x54c27b84ab0096 0x224054806902ce))) (q (q (w 0x6b40dd81d50b8e 0x30dc134406d820e 0x7a420986e114d2 0x3040eb8235045e) (w 0x13dc034816700da 0x41c0dd81ad02a6 0x16b41a5829a80d3 0x130c20881f50f52)) (q (w 0x940ad897f072a 0x1e8436a87690df6 0x1e543cb878f02d6 0x7dc487861104a6) (w 0x107421f8023033e 0x12ac03483ad02ce 0x41c0ea85c70112 0x61c02581ad0376)))) (q (q (q (w 0x297417b8042804b 0x2a9a021c07b0a0e 0x11941c5815b0d5e 0x14cc0c080430866) (w 0x30ac60484b702da 0x15841fe805504e2 0x8c2b885b7071e 0x6c40b88c230ad6)) (q (w 0x61c1d68167004a 0x171c04484ab0096 0x6b40dd810703aa 0x32012c0690a36) (w 0x6aa021c1ad01e2 0x94c14186f50652 0x8c0cf81f70a22 0x14e40b580110086))) (q (q (w 0x6c40d7874f0dc2 0x8d4006831703d2 0x9406081d70352 0x61c20e80690a36) (w 0x75408381bb035a 0x137c60d81ca801b 0x40a012c5bf05fa 0x130c1ca40438402)) (q (w 0x56c4bf81d100e2 0x1e5436a81ad0086 0x2bbc0d883ad02ce 0xdfc35d80250956) (w 0x1e3c4bd87970eee 0x754308816b1222 0x6ec0c9857906ca 0xfa2021c1870096))))) (q (q (q (q (w 0x10442cf81cf0b26 0x93c25b81f90986 0x25fc0434055893a 0x1194230815b02da) (w 0x1540b34069835a 0x67c2558043075a 0x1da435d8025002a 0x1ddc1bf806906ca)) (q (w 0x1b543c7897b0f2e 0x5ac48887950e9e 0x7540c985790c22 0x560c381bb0096) (w 0x446aa810b0441 0x5406081d7054e 0x1ddc4bd866106fe 0x1e6c3a786d50dc2))) (q (q (w 0xd943ca87970f1e 0x70c0dc85791222 0x6ec0ea800d0326 0xe042d3400d820e) (w 0x59c2758411093a 0x100423089f109aa 0x494011863d0032 0x5631e85f08023)) (q (w 0xcf40b9816b0105 0x264418f878f00a2 0xd8c1c0870704f6 0xa1c00a81670822) (w 0x640c3801102da 0x54c0ea819f0576 0x12c09281f70046 0x6ec0048759001a)))) (q (q (q (w 0x1ec62384328023 0x9ec232878f0676 0x10440ad83810e0e 0x2844c981670236) (w 0x44060871705f2 0x12c0c380090dbe 0x7dc0dd82bb0032 0x75400681250046)) (q (w 0x4406984aa8023 0x132008c00d0096 0x12c00680110c7a 0x337405d844a8023) (w 0x1274012c25b0412 0x13620080cc8087 0x185c2a9849d0571 0x1892028c9a90eca))) (q (q (w 0xcfc0dd40558892 0x1a600881ff0096 0x30241238151012d 0x131c1278275011a) (w 0xcc5ab8759097e 0x119417e82370012 0x6444ee406d89ee 0x1e543ac8303086e)) (q (w 0x15ac48780c31606 0x130c049875d026e 0x12ac101838f0822 0x754083826100da) (w 0x5b41b184f708ca 0xa340d88187009a 0x440ff804b0376 0x1b60a9806902ce)))))) (q (q (q (q (q (w 0x67c19182530eb1 0x1074026816d00da 0x41c0d6804b030e 0xa340d8806902ce) (w 0x441ba81bb0022 0x31240b340698376 0xa3c3ca815b0426 0x61c567808f0576)) (q (w 0x49400c801103fe 0x243a036c0690376 0x59c20881190f1e 0x8c25584ff1aea) (w 0x1b431e8153033e 0x6409281bb0016 0x1a600881ff00d2 0x29041858d6f0955))) (q (q (w 0x6f40ad8023020e 0x164c2db85bb0362 0x6ec152828d051e 0x440ff80690a36) (w 0x1a60e782548023 0x1462036c11504c5 0x5cc25b82590382 0xb64170407183b6)) (q (w 0x70a03ac25b04aa 0x27c4025407b8022 0x3a03fc18700f6 0x104425581bb046e) (w 0x1fc03d801902ce 0x20e008819302a6 0x17411d85930159 0x1e543ac86cb147a)))) (q (q (q (w 0x15e448882230496 0x6ec041830d09ee 0x440c981d5035a 0x1fc0b3841102a6) (w 0x279a02ec07b0032 0xa3c0ad8083061a 0x1ec0dd805d04fe 0xf7c0d382fe80bb)) (q (w 0x1a240b58419082e 0x29a451e86cb0eee 0x2843ca87970dc2 0x264c27b85791222) (w 0x6b40ff80190096 0x54c008819303aa 0x6ec02e80c1046a 0x13dc5d0407f80f6))) (q (q (w 0x6403f81670822 0x8d40a980110326 0x1ec0dd805d0182 0x1884006405d830e) (w 0x41c024805c801b 0x39c3654049801a 0xea425582370792 0x15a41da86b9038a)) (q (w 0xb3c61582e90fa6 0xe0421b85bd0556 0x6b402481670822 0x15e400681070032) (w 0x146c57781bd0362 0x1e3c374879500ba 0x440c981bb1222 0x2e405f82668093))))) (q (q (q (q (w 0x88434e86a9028a 0x1f7c577805d0a36 0xb7c370874f046a 0x3840ea82fb05f2) (w 0x1b543cd8661144a 0x3ac0dd89110f2a 0x15e402480c112fa 0x41c00c80110326)) (q (w 0x67401c407b801a 0x111405885250a52 0xe7422684d11272 0x34083805d1326) (w 0x6c402581870092 0x6ec008819315de 0xe0201cc07b0956 0xe40b384110742))) (q (q (w 0x24443c7807b0956 0x41c00c80110326 0x360dd805d001a 0x12c2c9839104e9) (w 0x2a8c0c389db097e 0x72408382fd0066 0x59c28d81bd0022 0x174147815b0422)) (q (w 0x3414681b103fe 0x260dd80090f42 0xed40e280e90791 0xaac61587d30ad2) (w 0x10dc1c084fb0b7a 0x146c0de81ad0d96 0x1e3c37481670822 0x1d3c0ea846500e2)))) (q (q (q (w 0x8dc48887950daa 0x64c2bc804b030e 0x7fc147815b0422 0x2400c828d0362) (w 0x1740dd800d0392 0x2baa004c4ab0022 0xa340d880090616 0x6ec006827f03fe)) (q (w 0x36124800980ba 0xc92008c5ff0011 0x11541c9403387de 0x12607980088073) (w 0x5ec26a87570d59 0xe5c01a83990666 0x18f4200854508d6 0x136a02ec0090542))) (q (q (w 0x1c60048199052a 0x4c6e481270cb9 0x1c412e826d04e2 0x66c5cc836f016a) (w 0x2f4203dc53717a2 0x8b42db8563176a 0x25406c407f813a 0xd41cb8b7b06de)) (q (w 0x2429b846b0542 0x34427281208107 0x111c09f8dc90026 0x2aa413280b704da) (w 0x21e29c85b715e2 0x2262db85390251 0x33fc0cd80951b95 0x9b2047c009126e))))))) (q (q (q (q (q (q (w 0xc1c07a8053039a 0x24e4d48c0e80a7 0x25e08981bf0565 0x2760188c0d06e5) (w 0x814104811f0d69 0x649d80008143 0x22054c4bf0299 0x26ac04740ad8552)) (q (w 0x23e5c3813d0166 0x2404a8aab01b5 0x2d612d82088167 0x2de12d845903b1) (w 0xb2205cc30b09ad 0x2e4004406980d2 0x15ac13880228173 0x3f403483508177))) (q (q (w 0x2fe12a835080d3 0x22061c2a10011 0xa5400440cd852e 0x3660bc800881a3) (w 0x24206dc2ed0011 0x340ba4091801a 0x39e006867a81c3 0x22074c00d0cf1)) (q (w 0x320400440eb85de 0x3c65bd800881db 0x22079c3830011 0x3400e40f589ae) (w 0x26604c8008803b 0x2204ac0950011 0x147400440f9836e 0x40600681ec81fb)))) (q (q (q (w 0x7aa004c25f0011 0x249c04a400d801a 0x3d618680f48207 0x85a085c5e50aa5) (w 0x1a206cc0d9032e 0xb2205fc0bf01b6 0x36c0e7878904d6 0x50c64a832081b7)) (q (w 0xb0c07b8e3e8233 0x13a2075c0eb058a 0x164c03c40f7847e 0x67c0038d5680f3) (w 0x26140b6411b820e 0x1c6b7411f82c2 0x822090c1070046 0xe6419982f30ec6))) (q (q (w 0x10042a28397006a 0x127437582bc824f 0xb4c5a48d510f42 0xad2094c0c10956) (w 0x16c412b413788b2 0x4fe24e81f3027b 0x49c0c78129026e 0x304030828104b6)) (q (w 0x41c21a835508b2 0x12ac169815309ee 0x49e00881610096 0x13dc08089fb0119) (w 0x44a94101835a 0x1d62000c4f70d86 0x90c04681010126 0xd8c1b883670002))))) (q (q (q (q (w 0x13dc13080f902da 0x620480bd0342 0xf6c065821502f9 0x1e8c6488cd3056e) (w 0x78c3c784c70dda 0x403081fd005e 0x13dc09381670812 0x12ac17e82d302a6)) (q (w 0x440b0804b020e 0x1c9401e4001835a 0x1e542d885b30e56 0x196c122824303e6) (w 0x13dc140849f0816 0x58408384ab05a6 0x41c0218d50805f 0x4401784ab0072))) (q (q (w 0x92021c04b02a6 0x16cc12b408d8072 0x23424e81f30b62 0x12c08384350086) (w 0x10e0088153005e 0x2fd412282430595 0x12a439b81e30226 0x35443d185850b06)) (q (w 0x13dc0838b531aa6 0x2360d6816702a6 0x34409a819504d9 0x82400982470266) (w 0x16241168a548127 0x3e624e825503e6 0x40620085450126 0x1cc049849d0291)))) (q (q (q (w 0x59c04684bf0202 0x12c25581210086 0x54c008802f02c2 0x4ac2a280f88087) (w 0x33742ef40938802 0x4fc12d80b50026 0x96c0948093031e 0xbc0258107086a)) (q (w 0x12ac09081530022 0x59a017c0430182 0x10c060802f12de 0x440b0800102b6) (w 0x12ac0a984f7020e 0x1bdc04d8ae88003 0x1b7c37085b10dd6 0x30413e81e719be))) (q (q (w 0x6c40c482fd05a6 0x131c0be402f82a6 0x39542548115011a 0x41c1b881670312) (w 0x10e0d6815309ee 0xf41d383410661 0x163c38e824503c2 0x1e5c3c7815f03c6)) (q (w 0x7cc4d885b10f2a 0x12ac090854f0086 0x13dc08383710312 0x6b40b3840902a6) (w 0x440b0842b0087 0x2f4017835502ce 0x6c402584ab020e 0x3134648402f8002)))))) (q (q (q (q (q (w 0x7cc09e8d50811b 0x62401c8025093a 0x40d88435020e 0x960a984ab0096) (w 0x1e6c2d8866105e9 0x9424f865b03e6 0x13dc008816106e2 0x395425582fd05a6)) (q (w 0x41c0a980010362 0x960d6802f02b6 0x26c4574847b06e5 0x1b844d486eb0f46) (w 0x3040f3809f0dbe 0xbf41698435004a 0x41c0a981890956 0x582012c0010362))) (q (q (w 0x40d880430022 0x454072402f804a 0x1e8c2c184a514d2 0x130c4ed8d531aa2) (w 0x6240128167005e 0xbf400081b11caa 0x54c27b81070956 0x1443d04001835a)) (q (w 0x8c00380258f9e 0x54c12d80bf033e 0x7400f8514805f 0x26a4511823f19a6) (w 0x16142c1874f0d96 0x280c23e87a30f42 0xd5406081a109ee 0x10e0b0849f0816)))) (q (q (q (w 0x1974179810301b9 0x3cc1cc80b106da 0x10042a28397006a 0x24e061801108b2) (w 0x1d3c11f80e112b1 0x334c17387950502 0x26e0d685850196 0x1a9404d8c4d1815)) (q (w 0x1cc0c7817702fa 0x26e0b084f702da 0x4440cf87a10f9d 0x10c262809b0126) (w 0x58406081d7005e 0x41c0d0801106aa 0x2f4000815309ee 0xba021c1ad0096))) (q (q (w 0x13dc083834703ae 0x24e025800102a6 0x18e50180630f41 0x334c04dc2850f29) (w 0xdc40bb817d022a 0x6b424f840b09ee 0xd540608cdf0b62 0x62400881610126)) (q (w 0x12c02181b11caa 0x2be2021c153020e 0x1443ac87a1018a 0x67c01180070606) (w 0x41c12d80bf005e 0x10d4000815309ee 0x334c00e402f8096 0x160c39581570f2a))))) (q (q (q (q (w 0x47c6038ad70b0a 0x13dc0b680730636 0x1460b0849f0816 0x8fc669801f180d) (w 0x1cac36589a91446 0x11f43d187a10b0a 0x24e24f840b1406 0x5f4065809b1815)) (q (w 0x127c1ff840b02ee 0x24c262818f035a 0xe4060807d03ae 0x13dc083816100a2) (w 0x41201cc1a102b6 0x26a41bb82410042 0x1e8425284790d96 0x4401c40518f46))) (q (q (w 0xbc025804302a6 0x10a402d84848073 0x32c39586fb0116 0x8cc0be87950f1e) (w 0x16e0d6849f0816 0x29a437e83350a3d 0x30042d887a30f42 0x1bc07780e88127)) (q (w 0x50c0458117155a 0x1cac53486cb05ce 0x1e543cd81150e12 0x13dc119817d02ee) (w 0xde2045c1ad1caa 0x3954045809b87fe 0x24c1b882930312 0x6b427b840b093e)))) (q (q (q (w 0x22c180809a8117 0x102c24f83710126 0x624149801102c2 0xbc01c81b11caa) (w 0x41c21a804302b6 0x4156815309ee 0x2fc025402f835a 0x5b4026804a8073)) (q (w 0xc0c12e80248087 0x2be42ba837a804b 0x1da44bd81df0aa6 0xb943cb878f019e) (w 0x8c0cf84f70042 0x129c2548114809b 0x42c529408b835a 0x1e543cb872b0ed2))) (q (q (w 0x1c04026808b0756 0xd9c011819f09ee 0x5f2026c1610812 0x13dc1b3804d004a) (w 0x12c0b381610812 0xe40cf8023000e 0x41c01780110002 0x297c021400782a6)) (q (w 0x54c0088161093e 0x59c08380070986 0x161402d4025805e 0x1e841d289db0b3e) (w 0x1a5438e806506e2 0x56c151814702be 0x13dc2d885b3004a 0x104400082ad02a6)))))))) (q (q (q (q (q (q (w 0x58424f811b0a9e 0x41c00384c30022 0x1ed2012c02f02ce 0x78c37e8695062a) (w 0x1e8c3d085830272 0x7d402a82e505ce 0xab427b80250532 0x58424f81530002)) (q (w 0x59c08380070986 0x960d68011005e 0x1bc1d2800501d1 0x78c37d87b5090a) (w 0x8cc38087950f1e 0x280c4ed812302ee 0x59c261841102a6 0x5f2002c1ad093e))) (q (q (w 0x26a46058cd30196 0xdc404980050f42 0x940d88e550312 0x58424f811b0a9e) (w 0x1c20884c30022 0x4156802f02ce 0x6b4083815309ee 0x1618481608003)) (q (w 0x1e00080150095 0x102c3c782c703f9 0x6400381610c32 0x4940cf84ff0046) (w 0xbc425582d302a6 0x1e000804b0c7a 0x5600082c70095 0x15cc3a482450345)))) (q (q (q (w 0x71c37d858f168e 0x1e3c3a78a690d96 0xb4c30e87950f2e 0x6b424f841109fe) (w 0x90411f81e0804b 0x29a436585ab0a46 0x3040c586170f2a 0x6c401284ab0016)) (q (w 0x54c0cf84ff0046 0x640b0849f0822 0x302c0b04025835a 0xb441a0810e805f) (w 0xa14211876d12c6 0x1e5439586e10e6e 0x2940028241005e 0x56c00a80c100fa))) (q (q (w 0x127c03b802500ba 0x13fc011801102c2 0x12c0a98125033e 0x6400381670822) (w 0x1c4000c1ad0002 0x1c7c0ac8026800b 0x8c43a687290e26 0xe245ad86df0dc6)) (q (w 0x171c2558061060a 0xa2c01880c70812 0x6b400881610182 0x5605b804a800f) (w 0x2cc6b7836f1645 0x2e413b84ab0296 0x429b846b019a 0x19740548d52804b))))) (q (q (q (q (w 0x41c05f82710956 0x20c23584010032 0x287c06a402f8002 0xe60fb84ab00c2) (w 0x8942d7808b02f9 0x25ec33083531386 0x75c083874b0eaa 0x41c10e83528087)) (q (w 0x15624e8350809b 0x1e542d785ad0081 0x58420483ab134a 0x1060d681f7033e) (w 0x75c017803900aa 0x20c05d80250182 0x6402581070002 0x58400a81670812))) (q (q (w 0xc1c04a40258022 0x35c13c865d0336 0xec057814b0132 0x406685b7087e) (w 0x1a140108138805f 0x24cc03380910f2e 0x1c1c1b886f90952 0x8c0fb83190b92)) (q (w 0x2f4025802f033e 0x940b680730812 0x540b3801102c2 0x974044402f835a) (w 0x244213403b8002 0x1e8c3d0872b1446 0x4b40898683009a 0x6b406081610812)))) (q (q (q (w 0x134340809080b7 0x1b2c4bd84270482 0x843ca878f0e56 0x10425384a900b6) (w 0x41c0cf802303ee 0x75c06081610812 0xc9c3d089c280b7 0xadc10f86ed0dd6)) (q (w 0xb4c03080c10f1a 0x854027405d8956 0x15ac6a98d6f098e 0x9f402e81c50ac6) (w 0x2fc01d84ab0362 0x75c02d854f0b6e 0x10240128073005e 0x171c05e801502ce))) (q (q (w 0x440b080010a36 0x560258019020e 0x1e5406587110349 0x4c24e861b07fe) (w 0x15ac2c1856300a6 0x16dc050823d0b8e 0x960d682930002 0x19841a189c305e9)) (q (w 0x17cc0b7872b12f6 0x2143ca878f0f36 0xbf40128c91011a 0x2fc0d884ab05a6) (w 0x440b08001087e 0xbe0d68019020e 0x432029c0ad0001 0x1e5c5dd80270042)))))) (q (q (w 0x1d4c499868d0e2a 0xa4c01885c906e2 0x8c0fb80530362 0x5842e3802f033e) (w 0x5b412d801502b6 0x12c000836100e6 0x21a013c1ad0022 0x6400080bf0626)) (w 0xa7 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1974502),(1,856754247476720975063967506451),(2,16174735529),(3,4888521283185477390947204028768281),(4,846771849044107412),(5,140203437547703),(6,107598382784732876981469212),(7,508963388245106738),(8,213),(9,122060555894874),(10,16174489690),(11,118210252177591),(12,2089050),(13,2190693378812608525222435382067204),(14,2804103279580172009500),(15,3136257265096450080786),(16,3113005),(17,1917037),(18,328071252287125690825219190155619659489305),(19,132505581051994),(20,1022658461473636684649176801284),(21,1148544913673740489),(22,4685981951513737207812),(23,4888642614308785232800322998009881),(25,499951791480946737),(27,11275534473),(28,128655344189522),(29,72846451614923628590997594),(30,351317057905901586),(31,186922681647181),(32,579420016139956978064405545015),(33,883965961554403824353969373225),(35,1842014031989407748),(36,140202162446489),(37,224),(38,1752110278815170667),(39,4132570630350539702318),(40,948294412474256705148382797828),(41,72846451614924177138851930),(42,123707608244314),(43,1148549862147285182),(44,27179728942),(47,8892371098751414640823),(48,12483739699),(49,71939756808793915214438455),(52,1058469620108189786),(53,8302007711856162185352),(54,38387564236866477688586244),(56,15503646889),(57,14228717637),(58,8670983142769698373722),(60,1044962114592628775),(61,72846451641951273736396890),(62,12215058489),(63,596758434229925232387277930665),(69,216060276678700),(70,59380205125691),(71,1040449723772100761),(74,106663500783765),(75,7748194937706560297610513708449796),(78,520000640667178883615821449385996609462297),(81,8671010164368402096218),(83,26297014565961498303414295),(85,70125999509340898132000936),(93,8892371098750474846317),(95,129207717290074),(96,1490998),(97,12416524441),(100,945901042652875868009126125572),(101,216061349953540),(102,12416639129),(104,12416639145),(105,140203907621051),(106,25503285307),(108,1058472918575816867),(109,8781708646506764279898),(111,9408924972110761762984),(112,1315075283132653602),(115,14351828127814655426578),(117,1058458075370315866),(118,127006345191593),(120,8560329682881567023240),(121,1013420428419637401),(122,140200283398297),(123,122105271164594603533074471),(125,1657439569421631529),(126,140203236188329),(127,8670969634719595249754),(131,2080894),(132,17248944352),(136,1878051078097010692),(137,1747438439814627332),(140,841895943989744062848716480537),(142,4685981960857706684457),(146,17114734827),(151,56631023214633),(152,856739739850376759401481920540),(157,131957033582760),(167,62128514572361),(169,1884262),(173,1245208),(176,1736788),(177,38387490431875784340897796),(178,7220817624481849319742643187712004),(179,1753174),(182,1638472),(187,26575749166),(190,26307313710),(191,9445746394416664543327),(193,107598382901831963844608039),(194,1751936541212688388),(201,1966192),(207,1917034),(209,3858152796584435672251392558029353611125997572),(210,970644126849359521332597170201),(214,5),(216,1376296),(217,1540340482491244631),(218,127008694264009),(220,17249059056),(225,17047617766),(227,1914088669464338473),(233,572019282264178729),(235,17047142463),(238,1342104578082299938),(242,15101255833),(247,13422469189),(251,1917027),(253,508960640070230084),(261,1914091971288031279),(268,26297014565956549695709207),(270,213863535337579),(273,62129319673903),(274,1441185969377484841),(275,3357690258171736825864),(286,129206375243866),(294,486421199107579952),(295,123709890928730),(296,123709890863194),(299,427891448395448366),(301,123710025162842),(302,15101321306),(305,215512802795631),(318,12215189561),(334,140203236188269),(335,1148549862147285216),(343,1396163717200535577),(344,115758816687716191296962619),(352,104466222637146),(362,1896063277382287382),(369,4685981960859585994825),(373,4694826836850772840212590222060745470091943940),(388,486442641933377586),(396,1053958874459766871),(412,123709488029720),(418,1657386792662163497),(424,123709823606874),(425,1720514707847110766),(427,14500744182781242916868),(429,1071983719337238697),(431,7822320266558529265714),(432,1040455223410761818),(437,32342123319908009335029764),(440,6577365069),(441,14093884478950568607790),(444,2878034374362090668036),(446,14463967931164607258670),(450,101561870416186148748034056),(451,77077802691043826212937813),(452,93696436884974090198638617),(453,124826276852666623742140503),(454,1071985917018062938),(463,131957099847791),(464,1148549862147285179),(469,25503285340),(478,208914793275469),(495,13578415989046484197455),(502,508940846780317737),(525,508967238280634409),(543,1085496718316200105),(597,1523770),(663,12617998506),(687,972882535221764232),(694,572019282264277054),(697,195720251088973),(699,208914390622285),(711,227054654545955),(740,1603340848153141321),(753,38387453542908282603651134),(783,1071985916615409820),(816,3547457),(840,3186971),(849,3219749),(859,3547433),(861,3219755),(869,231453774987314),(880,3449143),(884,3383611),(893,3383643),(896,3219787),(905,3481929),(906,3514697),(917,3449173),(923,3449175),(931,1085498367583903945),(935,3449189),(946,3416427),(948,3481963),(950,12617996332616766644249),(955,3481969),(961,195719982325801),(1153,508957341132669001),(1161,1720444884026351671),(1162,11437553315291882373142),(1163,3383607),(1167,572007186294095894),(1168,20871741499),(1177,3481957),(1192,1630365194897940522),(1195,195720318345252),(1205,108211478892380371997573199),(1211,38387379683865596896174135),(1213,3383679),(1214,59377587773466),(1234,572017633064091710),(1236,3416445),(1240,25502122043),(1247,1860056470931521615),(1249,210015244378174),(1255,25502294075),(1268,1630365194897940554),(1281,210015244501047),(1282,1724938037488025636),(1288,62128984391748),(1317,1531274456680013844),(1321,1531274456680013892),(1332,3449191),(1335,23891632164),(1343,62129789435952),(1377,1657386792527724585),(1381,140754603040999),(1389,1396148323836420134),(1394,38387564232380472663433271),(1396,11585127268431583174682),(1409,572016532612694076),(1419,11437481256048577101871),(1441,1720444882952609847),(1453,242662544862056434120058617881),(1483,14093884491596361588791),(1492,1603340846676647972),(1497,572019282264440880),(1522,25501851693),(1539,1531274456948449348),(1541,208914457780309),(1547,572019282264227881),(1551,1603343596932210761),(1591,1720444882751512631),(1596,1441214007125401641),(1604,11437553330685045260313),(1606,1085496718316462281),(1611,102770500975310554949681181),(1637,1720444884227645487),(1641,25502064669),(1657,508957341266911305),(1705,69826236891195),(1714,1896066026765459524),(1719,69826371223611),(1725,140203706294455),(1751,208923317321788),(1794,1657386792662163504)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2475784 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x9346a980331add 0xdca019c019020e 0x26943c785af12f6 0x12ac1a8849d0756) (w 0x14c0cf80230066 0x3040258435020e 0x9c03e801903ae 0x940194053802a)) (q (w 0x56c05f84ab05a6 0xd840b6825b086a 0x960d880c10002 0x25ec35b809d06a5) (w 0x8c2e4874b0eaa 0x14c0d88025033e 0x1cc01381d700fa 0x58421a836102da))) (q (q (w 0x56c0258019020e 0x960088001002a 0x1cc0b6825d005d 0x12c008800100f6) (w 0x25a013c01502b6 0x25ec3308c97007e 0x1e6c2d6872b038e 0x35bc3ca87970f1e)) (q (w 0x58420480d505fa 0xbe0d68023033e 0x8c30c82cd0581 0x9c01784ab0067) (w 0x56c00281b10526 0x41c00a802502ce 0x14e17b80110032 0x294c0be816f0115)))) (q (q (q (w 0x1d3c39589bf0a2e 0xc0c02987950f1e 0x440b081670812 0x140d88019020e) (w 0x9c0fb8023004a 0x19c0b480e680b7 0x1cac3658517084e 0x87431387a30e9e)) (q (w 0x15dc089405d82c2 0x1960d6802119a6 0x325c01f82250225 0x1e543cd872b0cc2) (w 0x98402d805d00ca 0xbc0fb8023033e 0x140d88293004e 0x59c0ad81610812))) (q (q (w 0x640838015004a 0x155201fc1ad0022 0x10f4311821902ba 0x1b2c3b489bf0872) (w 0x1e543cb878f0e6e 0x56c083830300a6 0x67c0b384090032 0xd0401381f70046)) (q (w 0x2ac1ac801102c2 0x429b803f0676 0x5401280050802 0xc2c01940538096) (w 0xa4c013802f0956 0x59c0ad80050362 0x640838015004a 0x8940b1402f8022))))) (q (q (q (q (w 0x25ec3308c970c4e 0x1e543c7879b0e56 0xfc1a48053005e 0x41c008816102ce) (w 0x140d882930032 0x67c00a815b004a 0x1c82017c1ad004e 0x1e5c1c280210116)) (q (w 0x129c3a989330e2a 0x1cc18c80310b92 0x67c011802f02da 0x171c00281b1004e) (w 0x4400a815b02c2 0x1fa002c02502ce 0x15ac01180bb017e 0x12c20080010a6e))) (q (q (w 0xbe4908388804f 0x7400f8a050099 0x760b0802100ca 0x9bc21e807906a5) (w 0x1e3c370873712f6 0x75c06081070f2a 0x178c19582d4803f 0x13410e81850f46)) (q (w 0x90411f801f00ca 0x2fc0cf81f716b6 0x14dc013802f0956 0x40b084090096) (w 0x640eb81070022 0x1406080a500fa 0x940b3801502b6 0x1c0d84027835a)))) (q (q (q (w 0x6408380bf0076 0x72003c16d02ce 0x40d08539003e 0x7600881610812) (w 0x740d880430b91 0x129c2548241047e 0x8c0fb804116b6 0x5b40398007033e)) (q (w 0x75c03e80a5004e 0x59c20480050182 0x12c00a815b004a 0x440b08019020e) (w 0x294c1c58726800b 0x1cc603400782ce 0x76066808e802b 0x1cb406587130349))) (q (q (w 0xa4c0188c07044e 0x1424f85c702b6 0x6b4008858302c2 0x7c00e8006803f) (w 0x6c405d816d00e6 0xa7421f804b020e 0x146c2e380230ae2 0x584002849f0002)) (q (w 0x17c02540078022 0x6cc083401d8002 0x12c20080df0156 0x1cac39b8a530676) (w 0x58424f86170f2a 0x403885370022 0x1c002801d02ce 0x185c6b28794803b)))))) (q (q (q (q (q (w 0x740398161093e 0x1e0088005000e 0x2c5a00ec06302c1 0xe6c09881e500fa) (w 0x13c08986910ac2 0x1e5431389b119a6 0x1cac4bd89170df6 0x1cc2628c070e4e)) (q (w 0x160c2db8c8d003a 0x15ac01185710b0a 0x1424f851b0b8e 0x12c060801102c2) (w 0x400381d7020e 0x1cac00a401d835a 0x26943ca85930e8e 0x127c000801d0c2e))) (q (q (w 0x41c0088161000a 0x442000c00703ae 0x31bc48f87a1014a 0x41c0eb800102ce) (w 0x304002801102c2 0xe2000c1ad000e 0x12c000812501a6 0x584002840b000e)) (q (w 0x160c980018022 0x1e0688311002d 0x34401a846b00d5 0x20401e40158096) (w 0x255c525896b02ae 0x1cac39b8a690416 0x1e543cb83410e9e 0x127c18486171422)))) (q (q (q (w 0x540ad801102c2 0x15e400381670822 0x70c00c815309ee 0xe62003c001000a) (w 0x1e5c19d877701f6 0x58424f86171422 0x12422a80370022 0x640a984f70af2)) (q (w 0x6c4025813b0386 0x560008005000e 0xeec00881a302c1 0x1ddc37d87831586) (w 0x88c12282430e9e 0x3c3ca87970f1e 0x12ac4e782d3011a 0x54c27b857901ea))) (q (q (w 0x59c20880070362 0x6b40e18019002a 0x592007c001000a 0x82c330811912d6) (w 0x1d3c395873714d2 0x4bc3ca87970f36 0x440b0849f0c2e 0x1044007815b0526)) (q (w 0x6c4114801502ce 0x54c27b8579000e 0x6b400281c30032 0x1cc0fd40078002) (w 0x44007c00502c2 0x13dc0e18019000e 0xf2003c00102a6 0x29a43bb820b07be))))) (q (q (q (q (w 0x8fc1a087950f2e 0xc2450886170482 0x640088161093e 0x54c0e1857909ee) (w 0x400280070182 0x1200ac51b000f 0x1e8c06440178af2 0x7600281ad0f2a)) (q (w 0x8f404a80090b21 0xe3430f856301e2 0xd406180f30ad2 0x322415b815b038a) (w 0x164c02586e10dd2 0xb4c6b787950f1e 0x5c2558061139e 0x28c0b380c10a7e))) (q (q (w 0x14003800100e2 0x841de806c8013 0x6b4002879519a6 0x185c02a804a803f) (w 0x157c0754021802e 0x12fc23580ff04a2 0x1e3c4bd8a030096 0x41c01a80c30042)) (q (w 0x1c03880d90182 0x322407b826e8043 0x56c03e8059014a 0x168c00f86e10042) (w 0x59c06081a10b4a 0x2400881610146 0x54038810703ae 0x56a011c007000a)))) (q (q (q (w 0x1cdc25f876d0042 0x189c24e87a301fe 0x440b08023134a 0x59c0eb800901b2) (w 0x5c03880c10146 0x1a004c007020e 0x93c025402180e2 0x25f425f80e30026)) (q (w 0x30425580171aa6 0x29c0c189148027 0x13ec27e874f0dc2 0x5c0d0835f003a) (w 0x542d185a502c2 0x3430c4015800a 0x1e8c3d0874f1352 0x244c00ec4a70952))) (q (q (w 0xc1400b81a1134a 0x5412b8d528047 0x1cc01185a50b46 0x304030801302c2) (w 0x41c00b84ab0042 0x3b2009c0050012 0x2c0a00ac0070616 0x1d3c07f800d097e)) (q (w 0x7c24e84a70952 0x36400b81a119e6 0x3fa006c007000a 0x59c12d807501b6) (w 0x12c06c8593001a 0x74313400d800e 0x540eb800d134a 0x4c008816100e6))))))) (q (q (q (q (q (q (w 0x5c0d0800902da 0x240c0b64009820e 0xafc16d81ca801b 0x98c17586bb15d2) (w 0x244c5a1858f1386 0x18418289771996 0x25ec37480210182 0x127c60587950f1e)) (q (w 0x12ac00881610816 0x2408380170a9e 0x59a009c005035a 0x304637804b036a) (w 0x1e3c4bd8013002a 0x5c00881611816 0x7600381070012 0xd5c07080450005))) (q (q (w 0x10a427e86a30e02 0x1cc5d4800f06fa 0x1bec665801d02da 0x1d3c395877712f6) (w 0x302c3ca87970f1e 0x440b0840b093e 0x2400980150182 0x41c00b81a10a9e)) (q (w 0x157a001c005035a 0x56c13f803508d6 0x15c08482af15b6 0x2b2c29681670302) (w 0xe1c060853f06b6 0x1c00080030b7a 0x1e54370800d000a 0x584205849f0c2e)))) (q (q (q (w 0x6400b84ab0022 0xc1d080050006 0x5fa001c0070002 0x5040258d5308d6) (w 0x2b0c18e815b07e2 0xfb43bb86610526 0xb4c11487970f36 0x6c40dc82fd139e)) (q (w 0x12ac08385790006 0x59a004c001000a 0xa4c19c400d805a 0xbf416983ed04fa) (w 0x12c00184ab0362 0xb4c00d400f800a 0xb8c08e84a70952 0x6c4007816719e6))) (q (q (w 0x1cc25581070af2 0x584004816d0006 0x2600281ad0022 0x3e075825106a1) (w 0x9f41f682cd00d1 0x12c00782f70616 0x1400480030362 0x2400681068013)) (q (w 0x140d6801102c2 0x36003804b036a 0x5b4008814f02c1 0x260028009001a) (w 0x24000829f000d 0x1c2de8d7a801b 0x1e6c3308c790182 0xc0d8800d139e))))) (q (q (q (q (w 0xe00284ab0012 0x400380570011 0xe0048003061e 0xe7c6b74009833e) (w 0x400184ab020e 0xd84025400d802e 0x240838c1703de 0x6c2007c007000a)) (q (w 0x440b0800f002a 0x54006400f801a 0xb9c2638378801b 0x29fc5d9830305ca) (w 0x6c411481d306e2 0x5840078167001a 0x7dc083839f0022 0x40048005035a))) (q (q (w 0xdac4f4400f8006 0xc0c17282e70eca 0xd140e98a7f0ee6 0x41c1cf81b10452) (w 0x40d68009000a 0x36007800d0006 0x1c741d183dd15c9 0x36bc5f282dd008e)) (q (w 0x15b44d4832f0772 0xc143d082b1134a 0x304083839f172e 0x2400081f7001a) (w 0xc0d68017000a 0xb340e2852e801f 0x26a43b28daf12a2 0x3c25583530f42)))) (q (q (q (w 0x140068107073e 0x3e00180010012 0xd4c4d280510ad9 0x41c1cf81f703ae) (w 0x24007800d0182 0xc00b8005035a 0x3600c80018002 0x4003802b0095)) (q (w 0x1e543a78c1f02da 0x440b0849f0756 0x340048003000a 0x68c0b781b0801f) (w 0x12ac030824501fa 0x1c0d6800d02ae 0xa40bb40138002 0x59c009800b0182))) (q (q (w 0x166c2cc8309001e 0x15cc3c786fb0816 0xeac3ca874f14de 0x5840fb849f1422) (w 0x400681ad0022 0x2400280170006 0x6c407e80388027 0x104400984ab0836)) (q (w 0x1c001800f02ce 0x3400b80050002 0x30401486bc800f 0x1c156800b03ba) (w 0x29bc702895102aa 0x1e3c3a787770ed2 0xeac50887950f2e 0x7dc0088161093e)))))) (w 0x3c0b384110026 0x140018001035a 0xd0012 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  intro h32 h44 h48 h50 h52 h58 h59 h61 h62 h64 h79 h114 h122 h123 h125 h188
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
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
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
  have u72 := (R u79 (R u71 Z301 71) 79)
  have u67 := (R u79 (R u71 Z308 71) 79)
  have u87 := (R u79 (R u71 Z311 71) 79)
  have u103 := (R u79 (R u71 Z312 71) 79)
  have u15 := (R u79 Z686 79)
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
  have good : Claims4 f s2475784 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3967,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1100 70),Z2054,(R (R u122 (R Z2998 u114 114) 122) u126 126)⟩,⟨⟨Z425,(R Z4069 u48 48),Z425,Z425⟩,(R u32 Z1376 32),Z2289,Z3412⟩,⟨Z633,(R u32 Z1541 32),(R u57 Z2502 57),Z3625⟩,⟨Z898,(R (R Z1823 u44 44) u52 52),(R u62 Z2768 62),Z3839⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4005,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1170,Z2126,Z3211⟩,⟨⟨Z474,Z4102,Z474,Z474⟩,Z1415,Z2336,Z3488⟩,⟨(R u70 Z670 70),(R (R u32 Z1613 32) u64 64),(R (R Z2616 u52 52) u59 59),Z3690⟩,⟨Z951,Z1869,Z2813,Z3882⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z4029 u60 60),(R u6 Z257 6),(R u6 Z257 6)⟩,(R u57 Z1232 57),Z2201,(R (R Z3312 u96 96) u126 126)⟩,⟨⟨Z529,Z4122,Z529,Z529⟩,Z1462,Z2393,Z3524⟩,⟨Z739,(R u50 Z1701 50),Z2690,Z3735⟩,⟨Z1002,(R u6 Z1923 6),(R (R Z2856 u87 87) u103 103),Z3911⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4049,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1322,Z2260,Z3339⟩,⟨⟨Z579,(R Z4143 u48 48),Z579,Z579⟩,(R u32 Z1493 32),Z2467,Z3575⟩,⟨(R u65 Z830 65),Z1752,(R (R Z2747 u113 113) u125 125),Z3792⟩,⟨(R u6 Z1065 6),(R u7 Z1967 7),Z2897,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3977,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1113 7),(R u57 Z2067 57),(R u122 Z3092 122)⟩,⟨⟨Z433,(R Z4074 u60 60),Z433,Z433⟩,(R u32 Z1381 32),(R Z2301 u61 61),Z3432⟩,⟨(R u6 Z642 6),Z1552,(R u50 Z2547 50),Z3645⟩,⟨Z905,Z1832,Z2783,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4015,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u32 Z1181 32),(R Z2142 u58 58),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z495 u15 15),Z4107,(R Z495 u15 15),(R Z495 u15 15)⟩,(R Z1424 u96 96),(R u62 Z2348 62),Z3500⟩,⟨(R u70 Z679 70),(R u1 Z1649 1),Z2639,Z3708⟩,⟨(R Z976 u52 52),Z1883,Z2818,Z3886⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4034,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1269,(R (R Z2220 u105 105) u123 123),Z3317⟩,⟨⟨(R Z552 u44 44),Z4127,(R Z552 u44 44),(R Z552 u44 44)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2404 u15 15) u48 48),Z3550⟩,⟨(R u79 Z769 79),(R u50 Z1710 50),(R Z2695 u114 114),Z3763⟩,⟨(R Z1025 u5 5),(R u70 Z1938 70),Z2862,Z3917⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4054,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1344 u59 59),Z2266,Z3373⟩,⟨⟨Z590,Z4154,Z590,Z590⟩,(R u62 Z1499 62),Z2481,Z3589⟩,⟨(R u50 Z849 50),Z1768,(R (R Z2752 u113 113) u125 125),Z3806⟩,⟨(R u6 Z1073 6),(R u7 Z1974 7),Z2907,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3985,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1122 7),(R u57 Z2076 57),Z3096⟩,⟨⟨Z442,Z4080,Z442,Z442⟩,Z1389,Z2317,Z3441⟩,⟨(R u6 Z650 6),(R u79 Z1579 79),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3654⟩,⟨Z919,Z1846,(R (R Z2805 u114 114) u126 126),Z3874⟩⟩,⟨⟨⟨Z161,Z4020,Z161,Z161⟩,(R (R (R Z1213 u72 72) u87 87) u96 96),(R u122 Z2163 122),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u79 Z507 79),Z4112,(R u79 Z507 79),(R u79 Z507 79)⟩,Z1433,Z2359,Z3509⟩,⟨(R u79 (R u71 Z721 71) 79),Z1661,(R Z2645 u123 123),Z3715⟩,⟨Z984,(R (R Z1900 u69 69) u103 103),Z2823,Z3903⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4039,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1280,Z2252,Z3321⟩,⟨⟨Z566,(R Z4132 u48 48),Z566,Z566⟩,(R u32 Z1483 32),Z2414,Z3563⟩,⟨Z792,(R Z1742 u114 114),Z2704,Z3780⟩,⟨Z1048,(R u70 Z1946 70),(R Z2883 u64 64),Z3921⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4059,(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1348 u59 59),Z2276,Z3380⟩,⟨⟨(R u79 Z607 79),(R Z4159 u60 60),(R u79 Z607 79),(R u79 Z607 79)⟩,(R (R Z1529 u96 96) u126 126),Z2485,Z3613⟩,⟨(R u50 Z860 50),Z1780,(R u62 (R u50 Z2758 50) 62),Z3826⟩,⟨Z1079,Z2011,Z2911,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3995,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1129 7),(R u57 Z2083 57),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z459,Z4085,Z459,Z459⟩,Z1405,(R (R Z2327 u105 105) u125 125),Z3458⟩,⟨(R u70 Z661 70),(R (R u32 Z1609 32) u64 64),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3661⟩,⟨Z933,Z1851,Z2809,Z3878⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R Z4024 u48 48),(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,(R u57 Z1225 57),(R (R Z2191 u44 44) u59 59),Z3295⟩,⟨⟨Z516,Z4117,Z516,Z516⟩,(R Z1451 u61 61),Z2368,Z3517⟩,⟨(R u79 (R u71 Z729 71) 79),(R (R Z1687 u105 105) u113 113),Z2680,Z3721⟩,⟨Z998,(R u6 Z1914 6),Z2834,Z3907⟩⟩,⟨⟨⟨(R (R u7 (R Z298 u5 5) 7) u15 15),Z4044,(R (R u7 (R Z298 u5 5) 7) u15 15),(R (R u7 (R Z298 u5 5) 7) u15 15)⟩,(R Z1294 u58 58),Z2256,Z3331⟩,⟨⟨Z575,(R Z4137 u60 60),Z575,Z575⟩,(R u62 Z1488 62),(R u79 Z2421 79),Z3569⟩,⟨(R u1 Z804 1),Z1746,(R Z2726 u61 61),Z3786⟩,⟨(R (R Z1056 u69 69) u87 87),(R u70 Z1951 70),Z2891,Z3927⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4065,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R Z1372 u89 89) u123 123),Z2281,Z3386⟩,⟨⟨(R u79 Z618 79),(R Z4166 u60 60),(R u79 Z618 79),(R u79 Z618 79)⟩,(R u32 Z1535 32),(R u57 (R u50 Z2493 50) 57),Z3619⟩,⟨Z873,(R (R Z1798 u67 67) u103 103),(R u62 (R u50 Z2764 50) 62),Z3830⟩,⟨(R u70 Z1093 70),(R Z2035 u48 48),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3969,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1102 70),(R (R Z2059 u72 72) u103 103),(R u122 Z3089 122)⟩,⟨⟨Z427,Z4071,Z427,Z427⟩,Z1377,Z2291,Z3415⟩,⟨(R u6 Z635 6),(R u32 Z1543 32),(R u57 Z2503 57),Z3627⟩,⟨Z900,(R (R Z1824 u44 44) u52 52),(R u62 (R u50 Z2770 50) 62),Z3840⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4007,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u32 Z1172 32),(R (R Z2138 u44 44) u58 58),Z3231⟩,⟨⟨Z478,Z4103,Z478,Z478⟩,Z1416,(R u62 Z2337 62),Z3489⟩,⟨(R u70 Z674 70),Z1640,(R (R Z2618 u52 52) u59 59),Z3696⟩,⟨Z952,(R Z1874 u5 5),Z2814,Z3883⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4031,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u57 Z1234 57),Z2214,(R (R Z3313 u96 96) u126 126)⟩,⟨⟨Z532,Z4123,Z532,Z532⟩,(R (R Z1476 u89 89) u125 125),Z2394,Z3531⟩,⟨(R u32 Z751 32),Z1704,Z2691,Z3746⟩,⟨Z1003,(R u6 Z1924 6),(R (R Z2857 u87 87) u103 103),Z3912⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4051,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1328,Z2261,Z3341⟩,⟨⟨Z580,(R (R Z4144 u48 48) u60 60),Z580,Z580⟩,(R u62 (R u32 Z1494 32) 62),Z2473,Z3577⟩,⟨(R (R Z840 u89 89) u113 113),Z1754,(R (R Z2748 u113 113) u125 125),Z3801⟩,⟨(R u6 Z1067 6),(R u7 Z1968 7),Z2902,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3979,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1116 7),(R u57 Z2070 57),(R u122 Z3093 122)⟩,⟨⟨Z434,Z4076,Z434,Z434⟩,Z1383,(R Z2302 u61 61),Z3433⟩,⟨(R u6 Z644 6),(R u79 Z1572 79),(R u50 Z2548 50),Z3651⟩,⟨Z907,Z1833,(R (R Z2800 u114 114) u126 126),Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4016,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1186,(R (R Z2143 u44 44) u58 58),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u79 Z501 79),Z4108,(R u79 Z501 79),(R u79 Z501 79)⟩,(R Z1427 u96 96),(R Z2351 u48 48),Z3501⟩,⟨(R u79 (R u71 Z714 71) 79),(R u1 Z1653 1),(R (R Z2641 u113 113) u123 123),Z3710⟩,⟨(R Z977 u52 52),Z1884,Z2819,Z3895⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4036,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1274,(R (R Z2222 u105 105) u123 123),Z3318⟩,⟨⟨(R Z553 u44 44),Z4128,(R Z553 u44 44),(R Z553 u44 44)⟩,(R (R Z1480 u89 89) u125 125),Z2409,Z3553⟩,⟨(R u79 Z772 79),Z1715,(R Z2697 u114 114),Z3775⟩,⟨(R Z1027 u5 5),(R u70 Z1940 70),Z2863,Z3918⟩⟩,⟨⟨⟨(R u1 Z379 1),(R Z4055 u48 48),(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1345 u59 59),Z2267,Z3375⟩,⟨⟨Z599,(R Z4155 u60 60),Z599,Z599⟩,(R u62 Z1500 62),Z2482,Z3591⟩,⟨(R u50 Z854 50),Z1769,Z2753,Z3823⟩,⟨(R u6 Z1074 6),(R u7 Z1976 7),Z2908,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3987,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1124 7),(R u57 Z2078 57),Z3097⟩,⟨⟨Z443,Z4081,Z443,Z443⟩,(R u32 Z1392 32),(R (R Z2323 u105 105) u125 125),Z3443⟩,⟨(R u6 Z651 6),(R (R Z1582 u87 87) u96 96),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3656⟩,⟨Z921,Z1848,Z2806,Z3875⟩⟩,⟨⟨⟨Z162,Z4021,Z162,Z162⟩,(R (R (R Z1214 u72 72) u87 87) u96 96),(R Z2165 u105 105),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z510,Z4113,Z510,Z510⟩,Z1439,Z2360,Z3510⟩,⟨(R u79 (R u71 Z723 71) 79),(R u65 Z1670 65),(R (R Z2646 u113 113) u123 123),Z3716⟩,⟨Z986,(R (R Z1901 u69 69) u103 103),Z2824,Z3904⟩⟩,⟨⟨⟨(R (R u70 (R Z280 u69 69) 70) u72 72),(R Z4040 u48 48),(R (R u70 (R Z280 u69 69) 70) u72 72),(R (R u70 (R Z280 u69 69) 70) u72 72)⟩,(R Z1291 u58 58),Z2253,Z3325⟩,⟨⟨Z567,Z4134,Z567,Z567⟩,(R u62 (R u32 Z1485 32) 62),(R u79 Z2415 79),Z3564⟩,⟨(R u1 Z795 1),(R Z1743 u114 114),(R Z2721 u61 61),Z3782⟩,⟨(R (R Z1051 u69 69) u87 87),(R u70 Z1947 70),(R (R Z2884 u52 52) u64 64),Z3922⟩⟩,⟨⟨⟨Z391,(R Z4060 u60 60),Z391,Z391⟩,Z1365,Z2277,Z3382⟩,⟨⟨(R u79 Z609 79),Z4161,(R u79 Z609 79),(R u79 Z609 79)⟩,(R (R Z1530 u96 96) u126 126),Z2486,Z3614⟩,⟨(R u50 Z863 50),Z1786,(R u50 Z2759 50),Z3827⟩,⟨(R u70 Z1086 70),Z2017,(R u57 Z2926 57),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3997,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1130 7),Z2086,(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z468,Z4086,Z468,Z468⟩,Z1409,(R (R Z2328 u105 105) u125 125),Z3469⟩,⟨(R u70 Z664 70),(R (R u32 Z1610 32) u64 64),Z2594,Z3663⟩,⟨Z939,Z1852,Z2810,Z3879⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u72 72),Z4026,(R (R Z190 u67 67) u72 72),(R (R Z190 u67 67) u72 72)⟩,(R u57 Z1226 57),(R (R Z2193 u44 44) u59 59),Z3296⟩,⟨⟨(R u79 Z519 79),Z4118,(R u79 Z519 79),(R u79 Z519 79)⟩,(R Z1452 u61 61),(R Z2380 u126 126),Z3519⟩,⟨(R u79 (R u71 Z730 71) 79),Z1693,Z2681,Z3722⟩,⟨Z999,(R u6 Z1918 6),Z2837,Z3908⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4045 u60 60),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1295 u58 58),Z2257,Z3333⟩,⟨⟨Z576,Z4139,Z576,Z576⟩,(R u62 Z1490 62),(R u79 Z2424 79),Z3570⟩,⟨(R u1 Z806 1),Z1748,Z2729,Z3787⟩,⟨Z1057,Z1952,Z2893,Z3928⟩⟩,⟨⟨⟨Z421,Z4066,Z421,Z421⟩,(R Z1373 u123 123),Z2283,Z3388⟩,⟨(R u79 Z619 79),(R u32 Z1536 32),(R u57 (R u50 Z2496 50) 57),Z3620⟩,⟨Z882,Z1799,(R u50 Z2765 50),Z3833⟩,⟨(R u70 Z1095 70),Z2048,(R u122 (R u121 Z2975 121) 122),Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3971,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1103 70),(R (R Z2060 u72 72) u103 103),(R u122 Z3090 122)⟩,⟨⟨Z428,Z4072,Z428,Z428⟩,Z1378,(R Z2297 u61 61),Z3417⟩,⟨(R u6 Z638 6),Z1547,(R u57 Z2505 57),Z3633⟩,⟨Z902,(R (R Z1825 u44 44) u52 52),(R u62 (R u50 Z2771 50) 62),Z3841⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4009 u60 60),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u32 Z1174 32),(R (R Z2140 u44 44) u58 58),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z484,Z4104,Z484,Z484⟩,Z1417,(R u62 Z2339 62),Z3491⟩,⟨(R u70 Z676 70),(R u1 Z1644 1),Z2626,Z3706⟩,⟨(R Z973 u52 52),(R Z1875 u5 5),Z2815,Z3884⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4032,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u57 Z1235 57),(R (R Z2217 u105 105) u123 123),(R (R Z3314 u96 96) u126 126)⟩,⟨⟨(R Z550 u44 44),(R Z4124 u48 48),(R Z550 u44 44),(R Z550 u44 44)⟩,(R (R Z1477 u89 89) u125 125),Z2396,Z3545⟩,⟨(R (R Z761 u15 15) u48 48),(R u50 Z1705 50),Z2692,Z3756⟩,⟨Z1004,(R u6 Z1925 6),(R (R Z2858 u87 87) u103 103),Z3915⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4052,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1333,Z2262,Z3353⟩,⟨⟨Z586,(R Z4146 u48 48),Z586,Z586⟩,(R u62 (R u32 Z1496 32) 62),Z2474,Z3578⟩,⟨Z845,Z1760,(R Z2750 u125 125),Z3803⟩,⟨(R u6 Z1069 6),(R u7 Z1971 7),Z2905,(R Z3933 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3981,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1118 7),(R u57 Z2072 57),(R u122 Z3094 122)⟩,⟨⟨Z437,Z4078,Z437,Z437⟩,(R u32 Z1386 32),Z2304,Z3437⟩,⟨(R u6 Z647 6),Z1573,(R u50 Z2551 50),Z3652⟩,⟨Z913,Z1837,(R (R Z2801 u114 114) u126 126),Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4017,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1202,(R u122 Z2155 122),Z3246⟩,⟨⟨Z503,Z4109,Z503,Z503⟩,Z1428,Z2356,Z3505⟩,⟨(R u79 (R u71 Z717 71) 79),(R u1 Z1655 1),(R (R Z2642 u113 113) u123 123),Z3712⟩,⟨Z978,Z1886,Z2820,Z3897⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4037,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1275,Z2250,Z3319⟩,⟨⟨Z556,(R Z4129 u60 60),Z556,Z556⟩,Z1481,Z2411,Z3555⟩,⟨Z778,Z1721,(R Z2699 u114 114),Z3776⟩,⟨Z1037,(R u70 Z1941 70),(R (R Z2880 u52 52) u64 64),Z3919⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4057,(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1346 u59 59),Z2268,Z3376⟩,⟨⟨(R (R Z601 u5 5) u15 15),Z4157,(R (R Z601 u5 5) u15 15),(R (R Z601 u5 5) u15 15)⟩,Z1512,Z2483,Z3593⟩,⟨Z856,Z1774,(R u50 Z2754 50),Z3824⟩,⟨(R u6 Z1076 6),(R u7 Z1977 7),Z2909,Z3943⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3991,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u7 Z1126 7),(R u57 Z2080 57),(R Z3103 u123 123)⟩,⟨⟨Z450,(R Z4082 u48 48),Z450,Z450⟩,Z1403,(R (R Z2325 u105 105) u125 125),Z3446⟩,⟨(R u6 Z653 6),(R u32 Z1589 32),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3658⟩,⟨Z926,Z1849,Z2807,Z3876⟩⟩,⟨⟨⟨Z187,Z4022,Z187,Z187⟩,(R u57 Z1220 57),Z2170,(R Z3261 u125 125)⟩,⟨⟨(R u79 Z512 79),Z4114,(R u79 Z512 79),(R u79 Z512 79)⟩,Z1440,Z2362,Z3512⟩,⟨(R u79 (R u71 Z726 71) 79),(R u65 Z1673 65),Z2678,Z3718⟩,⟨Z988,Z1905,Z2829,Z3905⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4042,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1292 u58 58),Z2254,Z3327⟩,⟨⟨Z570,Z4135,Z570,Z570⟩,Z1486,(R u79 Z2418 79),Z3566⟩,⟨(R u1 Z798 1),(R Z1744 u114 114),(R Z2722 u61 61),Z3783⟩,⟨(R (R Z1053 u69 69) u87 87),(R u70 Z1949 70),(R (R Z2885 u52 52) u64 64),(R Z3923 u48 48)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4062,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1370 u89 89) u123 123),Z2278,Z3384⟩,⟨⟨(R u79 Z610 79),(R Z4162 u60 60),(R u79 Z610 79),(R u79 Z610 79)⟩,(R (R Z1533 u96 96) u126 126),Z2487,Z3615⟩,⟨Z866,(R (R Z1794 u67 67) u103 103),(R u50 Z2760 50),Z3828⟩,⟨(R u70 Z1089 70),Z2023,(R u57 Z2927 57),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3999 u48 48),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1163,Z2117,(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩,⟨⟨Z472,(R Z4087 u60 60),Z472,Z472⟩,Z1410,Z2329,Z3470⟩,⟨(R u70 Z667 70),(R (R u32 Z1611 32) u64 64),Z2607,Z3670⟩,⟨(R (R Z945 u67 67) u87 87),Z1860,Z2811,Z3880⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4027,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u57 Z1229 57),(R (R Z2194 u44 44) u59 59),Z3298⟩,⟨⟨Z527,Z4119,Z527,Z527⟩,(R Z1453 u61 61),(R Z2381 u126 126),Z3521⟩,⟨(R u79 (R u71 Z732 71) 79),(R u50 Z1696 50),Z2682,Z3724⟩,⟨Z1000,(R u6 Z1920 6),Z2843,Z3909⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4047,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u122 Z1308 122),Z2258,Z3335⟩,⟨⟨Z577,(R Z4141 u48 48),Z577,Z577⟩,(R u62 Z1491 62),(R u79 Z2427 79),Z3572⟩,⟨(R u1 Z809 1),Z1749,Z2736,Z3789⟩,⟨(R u6 Z1060 6),(R u7 Z1962 7),Z2894,Z3929⟩⟩,⟨⟨⟨Z422,Z4067,Z422,Z422⟩,(R (R Z1374 u89 89) u123 123),Z2285,Z3390⟩,⟨(R u79 Z622 79),(R u32 Z1538 32),(R u57 (R u50 Z2497 50) 57),Z3621⟩,⟨(R Z895 u114 114),Z1800,(R u50 Z2766 50),Z3835⟩,⟨(R u70 Z1097 70),Z2049,(R u122 (R u121 Z2976 121) 122),Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3973 u60 60),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1105,(R (R Z2061 u72 72) u103 103),(R u122 Z3091 122)⟩,⟨⟨Z431,Z4073,Z431,Z431⟩,(R u32 Z1380 32),(R Z2299 u61 61),Z3427⟩,⟨(R u6 Z641 6),Z1549,(R u57 Z2506 57),Z3644⟩,⟨Z903,Z1828,Z2782,Z3854⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4013,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u32 Z1178 32),(R (R Z2141 u44 44) u58 58),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z490,(R Z4105 u48 48),Z490,Z490⟩,Z1421,(R u62 Z2346 62),Z3495⟩,⟨(R u70 Z677 70),(R u1 Z1647 1),Z2627,Z3707⟩,⟨(R Z975 u52 52),(R Z1876 u5 5),Z2817,Z3885⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4033,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1237,(R (R Z2219 u105 105) u123 123),(R (R Z3316 u96 96) u126 126)⟩,⟨⟨(R Z551 u44 44),Z4126,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1478 u125 125),Z2399,Z3547⟩,⟨(R u79 Z766 79),(R u50 Z1707 50),Z2693,Z3757⟩,⟨Z1013,(R u70 Z1935 70),Z2859,Z3916⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4053,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1343,Z2264,Z3372⟩,⟨⟨Z587,Z4153,Z587,Z587⟩,(R u62 (R u32 Z1497 32) 62),Z2475,Z3579⟩,⟨Z847,Z1763,(R (R Z2751 u113 113) u125 125),Z3805⟩,⟨(R u6 Z1071 6),(R u7 Z1973 7),Z2906,(R Z3934 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3983,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1120 7),(R u57 Z2074 57),Z3095⟩,⟨⟨Z440,Z4079,Z440,Z440⟩,(R u32 Z1387 32),Z2311,Z3439⟩,⟨(R u6 Z648 6),(R u79 Z1576 79),(R u50 Z2560 50),Z3653⟩,⟨Z916,Z1839,(R (R Z2804 u114 114) u126 126),Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4018,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R Z1210 u72 72) u87 87) u96 96),(R u122 Z2160 122),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u79 Z506 79),(R Z4110 u60 60),(R u79 Z506 79),(R u79 Z506 79)⟩,Z1429,Z2357,Z3508⟩,⟨(R u79 (R u71 Z720 71) 79),(R u1 Z1658 1),(R (R Z2644 u113 113) u123 123),Z3713⟩,⟨Z982,Z1895,Z2821,Z3901⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4038,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1277,Z2251,Z3320⟩,⟨⟨Z561,Z4131,Z561,Z561⟩,(R u32 Z1482 32),(R u79 Z2412 79),Z3557⟩,⟨(R (R Z791 u72 72) u96 96),Z1730,Z2700,Z3778⟩,⟨Z1039,(R u70 Z1944 70),(R (R Z2881 u52 52) u64 64),Z3920⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4058,(R u1 Z385 1),(R u1 Z385 1)⟩,(R Z1347 u59 59),Z2269,Z3378⟩,⟨⟨(R (R Z602 u5 5) u15 15),Z4158,(R (R Z602 u5 5) u15 15),(R (R Z602 u5 5) u15 15)⟩,Z1513,Z2484,Z3596⟩,⟨(R u50 Z858 50),Z1775,(R u62 Z2755 62),Z3825⟩,⟨(R u6 Z1077 6),(R u7 Z1978 7),Z2910,Z3945⟩⟩⟩,⟨⟨⟨⟨Z35,Z3993,Z35,Z35⟩,(R u7 Z1127 7),(R u57 Z2081 57),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z451,Z4084,Z451,Z451⟩,Z1404,(R Z2326 u125 125),Z3456⟩,⟨Z656,(R u32 Z1595 32),(R (R u50 Z2566 50) u58 58),Z3660⟩,⟨Z928,Z1850,Z2808,Z3877⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u72 72),Z4023,(R (R Z188 u67 67) u72 72),(R (R Z188 u67 67) u72 72)⟩,(R u57 Z1223 57),Z2181,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u79 Z513 79),(R Z4115 u48 48),(R u79 Z513 79),(R u79 Z513 79)⟩,(R Z1450 u61 61),Z2366,Z3515⟩,⟨(R u79 (R u71 Z727 71) 79),(R u65 Z1679 65),Z2679,Z3719⟩,⟨Z994,(R u6 Z1912 6),Z2833,Z3906⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4043,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1293 u58 58),Z2255,Z3328⟩,⟨⟨Z574,Z4136,Z574,Z574⟩,Z1487,Z2420,Z3568⟩,⟨(R u1 Z800 1),(R Z1745 u114 114),(R Z2725 u61 61),Z3784⟩,⟨(R (R Z1054 u69 69) u87 87),(R u70 Z1950 70),Z2890,(R Z3924 u48 48)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4063,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1371 u89 89) u123 123),Z2280,Z3385⟩,⟨⟨Z616,Z4164,Z616,Z616⟩,Z1534,(R u57 (R u50 Z2490 50) 57),Z3616⟩,⟨Z872,(R (R Z1795 u67 67) u103 103),(R u62 Z2761 62),Z3829⟩,⟨(R u70 Z1091 70),(R Z2033 u48 48),(R u57 Z2928 57),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4003,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u32 Z1168 32),Z2124,(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨Z473,Z4089,Z473,Z473⟩,Z1411,(R u62 Z2335 62),Z3472⟩,⟨(R u70 Z668 70),(R (R u32 Z1612 32) u64 64),(R (R Z2615 u52 52) u59 59),Z3689⟩,⟨(R (R Z947 u67 67) u87 87),Z1866,Z2812,Z3881⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4028,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u57 Z1231 57),(R (R Z2195 u44 44) u59 59),Z3307⟩,⟨⟨Z528,(R Z4120 u60 60),Z528,Z528⟩,(R Z1454 u61 61),Z2382,Z3522⟩,⟨(R u79 Z735 79),(R u50 Z1699 50),Z2683,Z3733⟩,⟨Z1001,(R u6 Z1921 6),(R (R Z2855 u87 87) u103 103),Z3910⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4048,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1316 u89 89),Z2259,Z3337⟩,⟨⟨Z578,(R Z4142 u48 48),Z578,Z578⟩,(R u32 Z1492 32),Z2466,Z3574⟩,⟨(R u65 Z824 65),Z1751,Z2742,Z3791⟩,⟨(R u6 Z1063 6),(R u7 Z1965 7),Z2896,Z3930⟩⟩,⟨⟨⟨Z424,Z4068,Z424,Z424⟩,Z1375,Z2287,Z3410⟩,⟨Z625,(R u32 Z1539 32),(R u57 Z2499 57),Z3623⟩,⟨(R Z896 u114 114),(R (R Z1820 u44 44) u52 52),(R u62 Z2767 62),Z3837⟩,⟨(R u70 Z1099 70),Z2051,(R u122 (R u121 Z2982 121) 122),(R Z3963 u48 48)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
