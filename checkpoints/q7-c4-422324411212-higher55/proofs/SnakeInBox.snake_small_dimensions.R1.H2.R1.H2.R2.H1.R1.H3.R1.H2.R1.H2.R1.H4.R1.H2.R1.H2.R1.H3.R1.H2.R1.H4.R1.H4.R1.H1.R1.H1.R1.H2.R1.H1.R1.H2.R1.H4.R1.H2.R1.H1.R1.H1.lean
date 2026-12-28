import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s2438096 : Store4 := (node (node (node (node (node (lf 286739) (lf 1387137825643986964) (lf 6376087631) (lf 3408225)) (node (lf 10671562903) (lf 105015844192414) (lf 136905372803273) (lf 136351925076026)) (node (lf 2885984291) (lf 8560262142083443753096) (lf 3080313) (lf 2885984291)) (node (lf 129204361715875) (lf 121510330671253) (lf 3277089) (lf 129204361715875))) (node (node (lf 630813) (lf 101167352037526) (lf 1585320401457348640) (lf 3391851)) (node (lf 10404224882845128286226) (lf 97322144410151951708749891) (lf 62129722712109) (lf 10404224882845128286226)) (node (lf 99517413531813) (lf 14832771277) (lf 770110) (lf 99517413531813)) (node (lf 12684992677) (lf 14564368537) (lf 3375413) (lf 12684992677))) (node (node (lf 5570207763) (lf 11584834534455804051498) (lf 843875) (lf 3506547)) (node (lf 12684861595) (lf 954875284611965122) (lf 7449960495) (lf 12684861595)) (node (lf 100617059377319) (lf 16040714439) (lf 3547567) (lf 100617059377319)) (node (lf 11745452199) (lf 9150593986187708924056) (lf 3350935) (lf 11745452199))) (node (node (lf 99516071190675) (lf 103916332482716) (lf 1612349146651181094) (lf 131952670539816)) (node (lf 10671579287) (lf 15503777987) (lf 1657386792661942320) (lf 10671579287)) (node (lf 128104447402149) (lf 1008921229322191048) (lf 3326223) (lf 128104447402149)) (node (lf 131953275027628) (lf 51133398294605) (lf 3195211) (lf 131953275027628)))) (node (node (node (lf 1597587) (lf 103366442524820) (lf 123710025195727) (lf 3514795)) (node (lf 12282224791) (lf 1441185969645944864) (lf 1080992019110232232) (lf 1785946)) (node (lf 93469629776035) (lf 1053955576194228418) (lf 140754200363224) (lf 93469629776035)) (node (lf 3288703019) (lf 118761551593620) (lf 3227943) (lf 3288703019))) (node (node (lf 1679517) (lf 136901614297269) (lf 141302345490653) (lf 3244397)) (node (lf 981871590655615122) (lf 1613893) (lf 7584194605) (lf 981871590655615122)) (node (lf 30239321546787) (lf 6376005711) (lf 17248944352) (lf 30239321546787)) (node (lf 4228259887) (lf 16711885001) (lf 3506485) (lf 4228259887))) (node (node (lf 10403094675) (lf 855787295844155546) (lf 7181492323) (lf 3424633)) (node (lf 14832345237) (lf 116561924391109) (lf 132507192090855) (lf 14832345237)) (node (lf 127005338427555) (lf 53331750412361) (lf 3227913) (lf 127005338427555)) (node (lf 16040583343) (lf 52232909905995) (lf 3522881) (lf 16040583343))) (node (node (lf 117110136316053) (lf 516155) (lf 128108608413863) (lf 131953475846196)) (node (lf 14966841503) (lf 40136939708425) (lf 9445818464107210014928) (lf 14966841503)) (node (lf 6789194545579406164104) (lf 5704933443) (lf 3162391) (lf 6789194545579406164104)) (node (lf 3557187619) (lf 12839366271999406604316) (lf 3342673) (lf 3557187619)))) (node (node (node (lf 145138219417609) (lf 1499191) (lf 14967070927) (lf 3457381)) (node (lf 1261025489527685128) (lf 175926021586976) (lf 61030076801067) (lf 131956831289446)) (node (lf 3557072931) (lf 6241787981) (lf 1153058409375531192) (lf 3557072931)) (node (lf 4094042157) (lf 14899937478) (lf 3457321) (lf 4094042157))) (node (node (lf 1433759) (lf 101716973658265) (lf 141302345490593) (lf 3408241)) (node (lf 2214830101) (lf 5704818755) (lf 130307833036972) (lf 2214830101)) (node (lf 56628540153895) (lf 7449731143) (lf 3219847) (lf 56628540153895)) (node (lf 7449468971) (lf 136904298930389) (lf 3424567) (lf 7449468971))) (node (node (lf 46730922074131) (lf 4094124061) (lf 7315431461) (lf 3539321)) (node (lf 2080595991) (lf 1468216364308684866) (lf 131407411994799) (lf 2080595991)) (node (lf 1035923583082487970) (lf 62128917192777) (lf 3260685) (lf 1035923583082487970)) (node (lf 7583703087) (lf 12765561280206010400794) (lf 3227975) (lf 7583703087))) (node (node (lf 1237015) (lf 4228341815) (lf 127558852591782) (lf 128655075131446)) (node (lf 53328528777241) (lf 1477224663142137864) (lf 811091) (lf 53328528777241)) (node (lf 58827831877675) (lf 1744981) (lf 3408153) (lf 58827831877675)) (node (lf 3691405331) (lf 121510733455517) (lf 3473749) (lf 3691405331)))) (node (node (node (lf 11275534473) (lf 1396149973036613654) (lf 53332690051153) (lf 3408231)) (node (lf 7969714099905612644488) (lf 5033730115) (lf 13355938164155175485482) (lf 136355146301546)) (node (lf 3557138469) (lf 7315628109) (lf 15705260218) (lf 3557138469)) (node (lf 7315365933) (lf 14899789974) (lf 3309867) (lf 7315365933))) (node (node (lf 1204243) (lf 833265998702641304) (lf 9445746397716005191840) (lf 3359091)) (node (lf 6241361941) (lf 5704884293) (lf 7584211023) (lf 6241361941)) (node (lf 10847144907794660253730) (lf 14966989007) (lf 3416479) (lf 10847144907794660253730)) (node (lf 11879702699) (lf 136904298930377) (lf 3440955) (lf 11879702699))) (node (node (lf 46732801155093) (lf 4094074909) (lf 1603340847549022244) (lf 3383707)) (node (lf 10805829787) (lf 13893181639) (lf 1080995317645164718) (lf 10805829787)) (node (lf 1333091880732508196) (lf 132505178595529) (lf 3211535) (lf 1333091880732508196)) (node (lf 132503030849709) (lf 1810525) (lf 3424585) (lf 132503030849709))) (node (node (lf 1252030385236402194) (lf 4228309023) (lf 132506789404841) (lf 123157785346106)) (node (lf 123705863954585) (lf 8560262142083443769540) (lf 3080313) (lf 123705863954585)) (node (lf 102816082665643) (lf 1531270608053633044) (lf 3522841) (lf 102816082665643)) (node (lf 33538661834789) (lf 1826911) (lf 3277149) (lf 33538661834789))))) (node (node (node (node (lf 548899) (lf 1387141674136010772) (lf 6376087583) (lf 3440993)) (node (lf 12282175639) (lf 105015844126878) (lf 136905372803241) (lf 1523770)) (node (lf 2886000675) (lf 12175256455500821782594) (lf 141303956185305) (lf 2886000675)) (node (lf 129205167022243) (lf 120960776315076) (lf 3227941) (lf 129205167022243))) (node (node (lf 630829) (lf 104465886920854) (lf 12986944728738600452128) (lf 3539307)) (node (lf 10404368998033204142098) (lf 13356277955) (lf 7315742797) (lf 10404368998033204142098)) (node (lf 94569275629730) (lf 14832738501) (lf 7382745150) (lf 94569275629730)) (node (lf 15906218149) (lf 15101272265) (lf 3391797) (lf 15906218149))) (node (node (lf 1812127763) (lf 11584834534455804051482) (lf 876643) (lf 3252619)) (node (lf 10805813397) (lf 112163609419970) (lf 7449927759) (lf 10805813397)) (node (lf 127005338443943) (lf 16040845519) (lf 3383707) (lf 127005338443943)) (node (lf 16040452267) (lf 1794139) (lf 3375425) (lf 16040452267))) (node (node (lf 117108525670547) (lf 1564735) (lf 1612345298024710182) (lf 1376296)) (node (lf 12819095707) (lf 15503843527) (lf 1657386792527724592) (lf 12819095707)) (node (lf 128105521160359) (lf 1080978823360118984) (lf 3178773) (lf 128105521160359)) (node (lf 131953275011240) (lf 51133398294557) (lf 3293515) (lf 131953275011240)))) (node (node (node (lf 1597603) (lf 101167217803412) (lf 123710025195679) (lf 3375461)) (node (lf 819742003801809042) (lf 175926021685296) (lf 1117020816129196200) (lf 126458870415456)) (node (lf 1351717) (lf 5167996997) (lf 140754200363192) (lf 1351717)) (node (lf 3020251173) (lf 120960574849172) (lf 3309863) (lf 3020251173))) (node (node (lf 1679533) (lf 101717107875993) (lf 123710025179345) (lf 3342701)) (node (lf 2214830107) (lf 4899512387) (lf 13429734148749316948012) (lf 2214830107)) (node (lf 56627600613411) (lf 7449747535) (lf 3162371) (lf 56627600613411)) (node (lf 7449485359) (lf 14564270233) (lf 3522869) (lf 7449485359))) (node (node (lf 10403111059) (lf 1548349) (lf 6913024035) (lf 3449251)) (node (lf 14832607389) (lf 1630279) (lf 132507192058063) (lf 14832607389)) (node (lf 127005875298467) (lf 53331750395977) (lf 3178765) (lf 127005875298467)) (node (lf 8781505959783715651750) (lf 52232909905947) (lf 3547567) (lf 8781505959783715651750))) (node (node (lf 117110136348821) (lf 516151) (lf 130857454854342) (lf 1474612)) (node (lf 2214846489) (lf 1477224663142154308) (lf 9445818464107210014896) (lf 2214846489)) (node (lf 8560118005452542083208) (lf 5704933395) (lf 3211543) (lf 8560118005452542083208)) (node (lf 3557187603) (lf 12839366271999003951132) (lf 3375445) (lf 3557187603)))) (node (node (node (lf 145140366901257) (lf 1396149973036711974) (lf 14967070879) (lf 3506533)) (node (lf 1261025489527668744) (lf 175925887369248) (lf 13355938164705535475786) (lf 136354877866086)) (node (lf 29140078370853) (lf 7315529805) (lf 1925339) (lf 29140078370853)) (node (lf 7315267629) (lf 14899937430) (lf 3506473) (lf 7315267629))) (node (node (lf 1695903) (lf 136901614280873) (lf 141302345474209) (lf 3441009)) (node (lf 4093911069) (lf 46734412161093) (lf 1957999) (lf 4093911069)) (node (lf 56628540137507) (lf 7449862223) (lf 3227907) (lf 56628540137507)) (node (lf 4228243495) (lf 123709622493337) (lf 3473719) (lf 4228243495))) (node (node (lf 46732801122323) (lf 33539064504365) (lf 195720318304324) (lf 3187075)) (node (lf 6375596059) (lf 1468229558850871362) (lf 1080995317913796814) (lf 6375596059)) (node (lf 1035927981128999074) (lf 12396644407632502292552) (lf 3293453) (lf 1035927981128999074)) (node (lf 7583703085) (lf 14967087323) (lf 3342663) (lf 7583703085))) (node (node (lf 30238247673875) (lf 4228341807) (lf 130857387475110) (lf 131953610063926)) (node (lf 6509830173) (lf 128106595147973) (lf 811059) (lf 6509830173)) (node (lf 58827831861283) (lf 46734814781461) (lf 3424537) (lf 58827831861283)) (node (lf 3959840803) (lf 123709890928845) (lf 3490133) (lf 3959840803)))) (node (node (node (lf 13423018121) (lf 101717107859607) (lf 53332690051105) (lf 3424615)) (node (lf 7969822186296669536392) (lf 5570601027) (lf 1071986469458493610) (lf 1917034)) (node (lf 10773132750418941878306) (lf 13758980293) (lf 7449862207) (lf 10773132750418941878306)) (node (lf 11879686315) (lf 15101272277) (lf 3178801) (lf 11879686315))) (node (node (lf 1543675923) (lf 1116994424628641944) (lf 9445746397716005126304) (lf 3391859)) (node (lf 6241624093) (lf 117111478853827) (lf 7584210991) (lf 6241624093)) (node (lf 10847144912193109418018) (lf 13893198023) (lf 3449251) (lf 10847144912193109418018)) (node (lf 11879702695) (lf 123709622395033) (lf 3506491) (lf 11879702695))) (node (node (lf 46732801187861) (lf 11658617006051033448476) (lf 195720318058532) (lf 1245208)) (node (lf 10805829783) (lf 127007486189767) (lf 1974385) (lf 10805829783)) (node (lf 1333088032240467976) (lf 123709085556937) (lf 3244303) (lf 1333088032240467976)) (node (lf 132503030849705) (lf 53332555817045) (lf 3457353) (lf 132503030849705))) (node (node (lf 87421443301523) (lf 105015911309487) (lf 136904835915977) (lf 126456320278586)) (node (lf 123705863938201) (lf 7969930299079227113608) (lf 3080313) (lf 123705863938201)) (node (lf 102815948431523) (lf 1531274456545656852) (lf 3195163) (lf 102815948431523)) (node (lf 29140480991253) (lf 6510338139) (lf 3342685) (lf 29140480991253))))) (node (node (node (node (lf 141841429446674) (lf 101716973625493) (lf 12913153249393756454942) (lf 3473761)) (node (lf 10671546515) (lf 4228358193) (lf 132506789159081) (lf 1638472)) (node (lf 3422871587) (lf 120410416455883) (lf 141303956185273) (lf 3422871587)) (node (lf 1053944578930204834) (lf 990910679573102740) (lf 3309861) (lf 1053944578930204834))) (node (node (lf 147339658756124) (lf 101717107974313) (lf 1585320401457250336) (lf 3178861)) (node (lf 120407194820755) (lf 13624713411) (lf 7315742765) (lf 120407194820755)) (node (lf 98967590576290) (lf 15906480325) (lf 141303956250849) (lf 98967590576290)) (node (lf 15906349229) (lf 16711950553) (lf 3424565) (lf 15906349229))) (node (node (lf 5570224147) (lf 11584834534455803985946) (lf 811075) (lf 3375481)) (node (lf 12684894365) (lf 116561655931074) (lf 7449927727) (lf 12684894365)) (node (lf 127005875314855) (lf 8781650092566125297862) (lf 3178761) (lf 127005875314855)) (node (lf 12819226791) (lf 52233044189259) (lf 3408193) (lf 12819226791))) (node (node (lf 117110136283283) (lf 4228341815) (lf 131407277777095) (lf 102266661453876)) (node (lf 12819095703) (lf 1035941177416278210) (lf 141303419363537) (lf 12819095703)) (node (lf 128104984289445) (lf 1080987069898670284) (lf 3195157) (lf 128104984289445)) (node (lf 3691421747) (lf 53332555767885) (lf 3342667) (lf 3691421747)))) (node (node (node (lf 13020446866) (lf 103366241058964) (lf 15101321423) (lf 3391845)) (node (lf 1253401) (lf 175926021685280) (lf 1117024664621220008) (lf 1835104)) (node (lf 29139809902627) (lf 7315497035) (lf 140754200232120) (lf 29139809902627)) (node (lf 4094009387) (lf 14967054487) (lf 3408169) (lf 4094009387))) (node (node (lf 13691617436) (lf 136901614297257) (lf 141302345490649) (lf 3285391)) (node (lf 1946378261) (lf 46734412128323) (lf 132507057873101) (lf 1946378261)) (node (lf 30239724216359) (lf 6375989323) (lf 3187075) (lf 30239724216359)) (node (lf 3154468903) (lf 16711884953) (lf 3359031) (lf 3154468903))) (node (node (lf 1220629) (lf 4094124085) (lf 7315677221) (lf 3473785)) (node (lf 4228128799) (lf 56629748359235) (lf 132507192058031) (lf 4228128799)) (node (lf 127005875364007) (lf 62127843418185) (lf 3195149) (lf 127005875364007)) (node (lf 1450033) (lf 12765570287955625001034) (lf 3490115) (lf 1450033))) (node (node (lf 810733705035423890) (lf 516143) (lf 130857454854310) (lf 102266795671606)) (node (lf 6509830175) (lf 1477220814650114056) (lf 8892402629997261095088) (lf 6509830175)) (node (lf 8560118009301034123400) (lf 6107586627) (lf 3227927) (lf 8560118009301034123400)) (node (lf 3959873587) (lf 123709890978005) (lf 3391829) (lf 3959873587)))) (node (node (node (lf 145140367032329) (lf 1396149973036711958) (lf 1008928926708908190) (lf 3539301)) (node (lf 88520954929301) (lf 1597507) (lf 13355938164705535475754) (lf 1884262)) (node (lf 3020234789) (lf 6241755205) (lf 1925307) (lf 3020234789)) (node (lf 4094009381) (lf 14497136790) (lf 3522857) (lf 4094009381))) (node (node (lf 1695919) (lf 136901614280857) (lf 9445746397716005191888) (lf 3457393)) (node (lf 6241394717) (lf 5167980613) (lf 7584211051) (lf 6241394717)) (node (lf 56628540203047) (lf 14027448523) (lf 3326211) (lf 56628540203047)) (node (lf 7449468967) (lf 136903762026697) (lf 3522871) (lf 7449468967))) (node (node (lf 29139004497941) (lf 33539064504349) (lf 195720318304292) (lf 3219847)) (node (lf 6375596055) (lf 13490512067) (lf 1080995317913796782) (lf 6375596055)) (node (lf 1035927981531652258) (lf 12396716465226540220488) (lf 3326221) (lf 1035927981531652258)) (node (lf 7583703081) (lf 14967070923) (lf 3375433) (lf 7583703081))) (node (node (lf 30238650343447) (lf 4228341791) (lf 136905372803303) (lf 136351656640566)) (node (lf 6509830169) (lf 128107132035269) (lf 679987) (lf 6509830169)) (node (lf 10994520702001000833058) (lf 1531274456545771588) (lf 3473689) (lf 10994520702001000833058)) (node (lf 3959840787) (lf 123709890928797) (lf 3539285) (lf 3959840787)))) (node (node (node (lf 13423149193) (lf 104465954168998) (lf 53332689952801) (lf 3457383)) (node (lf 7969822190145161576584) (lf 6644342851) (lf 1941613) (lf 1966192)) (node (lf 99517145063587) (lf 14832738507) (lf 901214) (lf 99517145063587)) (node (lf 12685025453) (lf 14564368585) (lf 3211569) (lf 12685025453))) (node (node (lf 1812111379) (lf 1531963) (lf 9445746397715736690848) (lf 3424627)) (node (lf 10805813403) (lf 117111747289283) (lf 7449960551) (lf 10805813403)) (node (lf 100616656707747) (lf 16040714443) (lf 3482023) (lf 100616656707747)) (node (lf 12819243183) (lf 136904298930329) (lf 3522875) (lf 12819243183))) (node (node (lf 10182836931263069331474) (lf 103916399665325) (lf 1892455) (lf 102265856147496)) (node (lf 12819112095) (lf 15503794375) (lf 1657386792662171728) (lf 12819112095)) (node (lf 1333091880732508168) (lf 132506252353741) (lf 3260687) (lf 1333091880732508168)) (node (lf 132503030833321) (lf 53332555817037) (lf 3490121) (lf 132503030833321))) (node (node (lf 100615582834835) (lf 105015911309471) (lf 136904835915945) (lf 128655343566906)) (node (lf 88521290514584) (lf 8560262138234951729288) (lf 3080313) (lf 88521290514584)) (node (lf 129204227498147) (lf 121510599237829) (lf 3244315) (lf 129204227498147)) (node (lf 1387141674136125476) (lf 6510338127) (lf 3318163) (lf 1387141674136125476))))) (node (node (node (node (lf 1335443) (lf 103366442524836) (lf 15101321435) (lf 3490145)) (node (lf 12282159251) (lf 4094042145) (lf 136904835670185) (lf 1736788)) (node (lf 11208532131) (lf 981897982156300482) (lf 136904835801273) (lf 11208532131)) (node (lf 1417261) (lf 120960776315028) (lf 3211559) (lf 1417261))) (node (node (lf 1417373) (lf 101717107974297) (lf 1585320401323032608) (lf 3195245)) (node (lf 837756402579759250) (lf 13624729795) (lf 7584194637) (lf 837756402579759250)) (node (lf 1368103) (lf 5436465223) (lf 17249009888) (lf 1368103)) (node (lf 1433647) (lf 15101272217) (lf 3473717) (lf 1433647))) (node (node (lf 10134659219) (lf 11584834533905444192282) (lf 811043) (lf 3408249)) (node (lf 12684861589) (lf 116561924366530) (lf 110620845065368920025317422) (lf 12684861589)) (node (lf 100617059360931) (lf 1712209) (lf 3211529) (lf 100617059360931)) (node (lf 16040452263) (lf 52233044189211) (lf 3440961) (lf 16040452263))) (node (node (lf 99516339658901) (lf 4228341807) (lf 131407277777063) (lf 128654940913716)) (node (lf 14966579351) (lf 1646665) (lf 141303419314385) (lf 14966579351)) (node (lf 128105521225897) (lf 6107603027) (lf 3227925) (lf 128105521225897)) (node (lf 3959857203) (lf 53332555767837) (lf 3178833) (lf 3959857203)))) (node (node (node (lf 40134926082057) (lf 846777897163456660) (lf 15101321375) (lf 3424613)) (node (lf 1261025489527685140) (lf 1441185969645944864) (lf 1925227) (lf 128658296356966)) (node (lf 2751766563) (lf 5436448837) (lf 136904768684216) (lf 2751766563)) (node (lf 3288703013) (lf 14966907031) (lf 3424553) (lf 3288703013))) (node (node (lf 148439304618014) (lf 136901614297241) (lf 141302345490641) (lf 3309935)) (node (lf 4093878299) (lf 5167947843) (lf 132507057873069) (lf 4093878299)) (node (lf 56628003282983) (lf 6375989319) (lf 3195139) (lf 56628003282983)) (node (lf 4228243499) (lf 123709622493385) (lf 3408183) (lf 4228243499))) (node (node (lf 29138736029715) (lf 4094124077) (lf 6644342821) (lf 3506553)) (node (lf 6375612447) (lf 56630151028807) (lf 131407411994831) (lf 6375612447)) (node (lf 819750800968704162) (lf 62128917192781) (lf 3244301) (lf 819750800968704162)) (node (lf 3288719401) (lf 12765570287955625000986) (lf 3211591) (lf 3288719401))) (node (node (lf 954848893111279762) (lf 516127) (lf 1071984270166769830) (lf 123157516910646)) (node (lf 2214830105) (lf 1477224663142154248) (lf 9445818464107209818288) (lf 2214830105)) (node (lf 8560118009301034107016) (lf 6107586579) (lf 3277079) (lf 8560118009301034107016)) (node (lf 3691405347) (lf 121510733455565) (lf 3424597) (lf 3691405347)))) (node (node (node (lf 110512261243017) (lf 1396146124410372118) (lf 1843297) (lf 3359079)) (node (lf 101715631349909) (lf 4765294659) (lf 13355929156955920744490) (lf 131957099724906)) (node (lf 3557105701) (lf 7315497029) (lf 1794235) (lf 3557105701)) (node (lf 7315234853) (lf 122060287819926) (lf 3195179) (lf 7315234853))) (node (node (lf 13825851550) (lf 136901614182553) (lf 8302034753247350751392) (lf 3482023)) (node (lf 4093878293) (lf 5704851525) (lf 7584211047) (lf 4093878293)) (node (lf 10846928735012546469922) (lf 14027448519) (lf 3350935) (lf 10846928735012546469922)) (node (lf 7449600047) (lf 136903762026649) (lf 3391803) (lf 7449600047))) (node (node (lf 46731190542357) (lf 4094074925) (lf 195719646969892) (lf 3416479)) (node (lf 6375858207) (lf 127007083520195) (lf 1080995317913600174) (lf 6375858207)) (node (lf 1384489) (lf 12396716473473078771788) (lf 3162383) (lf 1384489)) (node (lf 11216124826914795126824) (lf 999920078253801626) (lf 3408201) (lf 11216124826914795126824))) (node (node (lf 1252017190694215698) (lf 4228309039) (lf 132506789404873) (lf 1490998)) (node (lf 10625756950164884652056) (lf 128107668906181) (lf 203416228479026) (lf 10625756950164884652056)) (node (lf 10994736874783114616866) (lf 1531274456545771540) (lf 3490073) (lf 10994736874783114616866)) (node (lf 1482805) (lf 1008927827197264028) (lf 3391835) (lf 1482805)))) (node (node (node (lf 368669) (lf 104465954168982) (lf 1585320401457348688) (lf 3539303)) (node (lf 7969822190145161560200) (lf 5033746499) (lf 7584194667) (lf 2031736)) (node (lf 99517413499043) (lf 14027432133) (lf 901182) (lf 99517413499043)) (node (lf 15906250925) (lf 16711885013) (lf 3309873) (lf 15906250925))) (node (node (lf 3422724115) (lf 34638576115755) (lf 9445746396616225063072) (lf 3473779)) (node (lf 10537361557) (lf 117111747322053) (lf 7449960527) (lf 10537361557)) (node (lf 127004935774371) (lf 14966972615) (lf 3514795) (lf 127004935774371)) (node (lf 16040468655) (lf 136903761928345) (lf 3277117) (lf 16040468655))) (node (node (lf 10182981046451145187346) (lf 103916399665309) (lf 1612349146651181126) (lf 128654135607336)) (node (lf 14966595743) (lf 13893165251) (lf 1657386792662171696) (lf 14966595743)) (node (lf 1333091880732491784) (lf 132506252353737) (lf 3293455) (lf 1333091880732491784)) (node (lf 97318457409704) (lf 53332555816989) (lf 3539273) (lf 97318457409704))) (node (node (lf 10268893331) (lf 105015844192430) (lf 128108608430249) (lf 131953878499386)) (node (lf 2617548835) (lf 8560262142083443769480) (lf 3080313) (lf 2617548835)) (node (lf 102816082649251) (lf 119311307415701) (lf 3277083) (lf 102816082649251)) (node (lf 1387141674136125460) (lf 6510338079) (lf 3342687) (lf 1387141674136125460))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe52350c0690711 0x196432246a38106 0x1a9627b84fb0c72 0x1562353c559005d) (w 0x14017852f0caa 0x4d609981350d53 0x147a355c2dd0721 0x19642d646ad84e2)) (q (w 0x152a358c6450d5f 0x1ace012852b0ca6 0x14ac00246b5800a 0x94298854c8a57) (w 0x1aca35bc5590a9b 0x17aa359c0050232 0x17b41bb46b98a86 0x4c410946bb8a72))) (q (q (w 0x1afe29e86108d7b 0x18dc30e46c188a6 0x1b0e32b86468c3b 0x110c24c46c58c1a) (w 0x1b260e480368d8f 0x1b2e09f847d08e1 0x1b36221849f0929 0xe4a364c3410d91)) (q (w 0x111400246cf873e 0x13da298c5310a5e 0x110422a46d186ce 0x1b5615b84568da7) (w 0x11c232cc6590c2d 0x142236bc2dd08f6 0xe9436cc4750a4a 0x1b7611482208db7)))) (q (q (q (w 0x13fc361c6c30b45 0x1b861ce83948dbf 0x11c22e8c6430ba1 0x14fc2ee46e385ba) (w 0x1b8616e86e08bbb 0x1b962a186450a01 0x115a2c4c6430b11 0x1b1427f46e78882)) (q (w 0x1bae25b851e8dd3 0x143a2d3c6bf0b4d 0x195c2f646ed8466 0x16a22ebc5d70ddf) (w 0x17c22d4c5f30c12 0xde4378c6110c6e 0x14fe29f85f28de7 0x13f22f9c2250441))) (q (q (w 0x1bd62f685390c8e 0x16b22d5c5410b55 0xfe429045ad8dca 0xe6237cc3930def) (w 0xfe41c946fb8826 0x1bfe1fd85208dfb 0x143a380c1450441 0xaf41c14703873e)) (q (w 0x164629e85908e0b 0x15ea383c229043d 0x28c2ac857b8caa 0xccc28f4559805e) (w 0x121c37647098a42 0x1c3632484fa8e17 0xe0a324c53b0c91 0xb741cb42bf857e))))) (q (q (q (q (w 0x1c4624085088e1f 0x18322bbc6090aed 0x101c1c947138cae 0x1c5e1fc851c8e2b) (w 0x14722d1c6570b45 0x168c2e247198656 0x1c76114850c8e37 0x17bc213853b0c05)) (q (w 0x1c7e0e280368a77 0x17ca390c3fb0841 0xb7423545f3828a 0x1c96389858c8e47) (w 0x1182393c14508d9 0x118a394c441096e 0x110422f472b8882 0x163a397c4b70e5b))) (q (q (w 0x130c28e458f8c96 0x16562a085948e63 0x1be2399c2290a1d 0xa8c17246f980e2) (w 0x1cde27a83788e6b 0x1ce62f686570c01 0x109229dc53b06f5 0x14dc2b0473b86a2)) (q (w 0xca438c4537805e 0x1c660ea815e8ac3 0xfe439ec26b0a41 0x1d061d6850e8e7f) (w 0x17c429e861108ad 0x184611a850c8a7b 0x147a3a1c12708d9 0x10c404e474584d6)))) (q (q (q (w 0x1d1e13185208863 0xe5a3a4c4cb08d5 0x147a1cbc40d05b2 0x18dc2ed474b8966) (w 0x1d3637a83788bb7 0xe523a7c4b30a39 0xe841ca475185ba 0x1d5627886d48ea7)) (q (w 0xb1a3abc00f0125 0x13340a747598646 0x2c170846b08e2 0xb0619182c0829f) (w 0x11b23a4c2e30e91 0xb1a3adc4cd0292 0x18ba3aec2a50636 0xbc263855f0bfa))) (q (q (w 0x114c3788374898f 0x1640ff462f856e 0x193c29f83768de3 0x14ae296852a8ebf) (w 0xdda296c2b708a5 0x152c012476180b2 0x1d8e23f846a8a97 0x1d960f3824d03f9)) (q (w 0xa323b3c0f50121 0x12f42304769849a 0x1db602a81fe8ed7 0xc0a3b7c4bd0e89) (w 0x125624c8495061a 0xa4a24cc1e50429 0xa2a3b8c195031e 0x1dd60ca8773831e)))))) (q (q (q (q (q (w 0x84a35bc6b7005d 0x3d4149477784d6 0x14be32a852e8ef3 0x1560778055011d) (w 0x1dee221849f08a5 0x82a3bec26b0429 0xae4229477f809a 0x1ad23c0c4430946)) (q (w 0x118a3c1c36906d6 0xaa41c547858262 0x99410a438b87b2 0x128c15a84528f0f) (w 0x1e261a884e28947 0x18e23c5c2630a3d 0xd9c36883790d72 0x1e360f287768d73))) (q (q (w 0x117a3c7c0f50ead 0x15042e44791897a 0x172613486fe8a83 0x11523c9c44308a9) (w 0x13f432385390c1a 0x1e5625a851c8c1b 0x12d43cbc2690a3d 0x1e6e0a584708f33)) (q (w 0x142a3cec14b08e5 0x1ba436a479f8466 0x1e8615b83748dd3 0x10823d1c1d509bd) (w 0x45c10047a581ea 0x1ea60ea815c8f4f 0x13da3d5c1170405 0x90a2a1c5430c72)))) (q (q (q (w 0x9a42904639849a 0x1d7e3af84fe8f5b 0x169c36a47af80b2 0x186a3d8c11703fa) (w 0x192c2d8461b8c96 0x1ece25b851c8b63 0x8023dac351083d 0xea417f47b780b2)) (q (w 0x1e823dcc2dd08f6 0x184229cc5390bda 0x45c22b45ed875a 0x1ef608b86d28f77) (w 0x1d4a3dfc2a90711 0x1343df47538106 0x1f060f281fc8f7f 0x14223e1c11703f9))) (q (q (w 0x1a404f47c58a52 0x1f2616587848f8f 0x1472303c6090c0d 0xfec3d247cb897a) (w 0x1c36386864b0c06 0x191a2adc55b005d 0x1e4a29cc4f90a72 0x1bd41ba47a5893e)) (q (w 0x18d631b86348deb 0x185a31bc13f08d9 0x3d421346178dca 0xadc17546e586a2) (w 0x1f3e15b837a8f9b 0x24170808b0731 0x16d62e585b48fa3 0x17623e9c39d0d55))))) (q (q (q (q (w 0x192c2b945d98c96 0x183e325860e8ae7 0x138a2f7c64b0bdd 0x14f41ba44e383aa) (w 0x1f560f381fc8a7b 0x18fa3ebc2a50611 0x194c2ab46c18d82 0x1c96392815a8aaf)) (q (w 0x1f6622084430d1d 0x1b0615b86c10da1 0x1c42368c39f070d 0xd9c3d047118752) (w 0x175e2eb82ec8f43 0x84a31dc63b09ed 0x18ba3edc1ed04ca 0x31c037462f8882))) (q (q (w 0xa0a063c20b040e 0xf6c38647dd81d2 0xa04018827e8e1b 0x39407486ce84ff) (w 0x1f7e0a582228503 0x1f860f682710485 0x11823f1c1450439 0xfe41c847e58882)) (q (w 0x1fa6243850e8fcf 0x1f2a3f5c3fb0a39 0xd6c21b47ed87f6 0x14be297800486b7) (w 0x14723f7c2dd0ec5 0xe423f3c2cb0fce 0x17f42a947f18596 0xffc2904553804a)))) (q (q (q (w 0x84a3fac2790fe7 0xba0dbc1b7036a 0x12bc01645578aae 0x5e40e544ad895a) (w 0x12be32b862082f3 0x27a2d2c64b0b49 0x5c17f4621802e 0x1fe607a828c8fef)) (q (w 0x11520cdc19b03c1 0x1fee27981ef0236 0x123ebc31b0fad 0x14d400245338a66) (w 0x14d62a88024800b 0x922a7c54f0049 0x157401740258aaa 0xbe2af802e8aa3))) (q (q (w 0x13da150c5cd0541 0x18f427b45558c7e 0x13de32084f68abb 0x15e2150c6090541) (w 0x172c2de455f8b96 0x16de32b85b68af3 0x18ea2dec6570bed 0x192c2ae45cb8cae)) (q (w 0x15a632985688abb 0x165a2b2c6550ac9 0x19542f045978caa 0x178632a86268b9b) (w 0x159a2a4c6430a91 0x190c2b645678c86 0x160e32185828adb 0x14d2299c6430a65))))))) (q (q (q (q (q (q (w 0x18b42a845358c5a 0x178e2fe85e28aa3 0x12017c5fd005d 0x170401240058b82) (w 0x66e0dc819a804b 0x1f0a0dcc1e50ff5 0x11ec28745c183ce 0x8240d081228bef)) (q (w 0xa405345fd8416 0x189e043821e8c13 0x18b61c480c90705 0x148217dc2bb05f5) (w 0x110c229463b84e2 0x18fe39e866c8c7b 0x190633987950ce1 0x1eb431f46438c76))) (q (q (w 0x192e224876a8c7f 0x422211c0f50845 0xbfa329c1c3038e 0xe5232ac339067e) (w 0x84a32bc3890546 0x9342e0476b83da 0x1f0e15c83748b83 0x142e947fb87ca)) (q (w 0x1ff62b6855a800b 0x14223ffc1e70b95 0x1b7c2e0480188f6 0x9d413986b68dbf) (w 0x20160ea828a9007 0x4ea3bcc1d50ef1 0x201e0af815d01fe 0x94e129811303f9)))) (q (q (q (w 0x107a404c083043d 0x1aa21eec3dd0696 0xe4a405c12f0256 0x203e1d0880d8106) (w 0x168c22b87bf0401 0x3c3b347bf8e26 0x204e1cf85089023 0xb4a40ac5c90d11)) (q (w 0xfec3444817852e 0x12ac012862a9033 0x206e1b785328c57 0xfe440ec0710d9d) (w 0xda41b5852a903f 0x13c41b984569043 0x79c12943738402 0xf9c1f2854c84a7))) (q (q (w 0x209625a86ac9047 0x147a3e1c3e10f85 0x159c2ad48278982 0xf405581cf00be) (w 0x90c14587f9051a 0x6c42ac40ab83fe 0x19dc117865a8acf 0x1abc2e282150ff2)) (q (w 0x170412685a10b46 0x1c428681e704d2 0x1eb41fc839f0d9e 0x116a414c6870cc6) (w 0x934055482b822e 0x1372055c1e704d2 0x2aa1a7c4a7069e 0x19442d185b70a82))))) (q (q (q (q (w 0xccc1ff84fb0c8e 0x20b6134851f0a42 0xbc2417c5130d35 0x20b434f4831801e) (w 0x7fa414c8290cc6 0x79c12a882d80b6 0x20d638d81fe9067 0x200241bc0590ff2)) (q (w 0xadc22d48398752 0x107e2b0841e88b7 0x8540db87fd00ed 0xda415683748ffb) (w 0xdac029875e855b 0x152c41182ad0a66 0xab62ab855b0d4e 0xab214ec29d0b95))) (q (q (w 0xab627e86470dde 0x20ee0d581b502b1 0x1d5615b875506e9 0x1d4241ec2e3006d) (w 0x104401b47518756 0x1d4241fc83d0732 0x93441b48418106 0x1bf603886fc906f)) (q (w 0x1be62d786f90429 0xe4c37c80830ced 0x168c29083f9075a 0x1a7c13485c11087) (w 0x211633181e70dbe 0x211e1b4836b0a5d 0x20da424c8230ec2 0x20a4422865b04d2)))) (q (q (q (w 0x17fc202482983ce 0x20a434644058a6e 0x14c622385308bff 0x1b52414c2dd08e5) (w 0x11dc39148458882 0x213602b80929097 0x107a2ffc5ff0cd5 0xeb4406441f87fa)) (q (w 0x12462488176909f 0x159a428c0830135 0x16942dc4853809e 0x34402180a28b73) (w 0x213e1fc884e81a3 0x90412281f50145 0x1e1e0f6878690ab 0x1e9a42bc0d10fc1))) (q (q (w 0x20da3d3c6470b46 0x9543b6483783ce 0x165c0bb425583ce 0x216641186a68edb) (w 0x90402980d30acd 0x159e0f381ff0486 0x1daa3d3c7a709f5 0x1ac609884fb0d62)) (q (w 0x3c177881705e1 0x90c2db85c4902f 0x216e0f3824d0ff2 0x217605f804900d9) (w 0x56a0a3c1470439 0x534239485f822e 0x1094188842090c3 0x16062a8858090c7)))))) (q (q (q (q (q (w 0x9a4432c24d0ff1 0x21a6165875290cf 0xc222ffc5270bfd 0xbcc161486b8676) (w 0x214c120486d8546 0x16942db825503fe 0x219c42d85c70b8a 0x147c1e181e7049a)) (q (w 0x95629083ff0e12 0x1abc2db85c30155 0x19dc10a86f91086 0x1c412a865b101e) (w 0xfe41ff839f0d9e 0xdc40f385210e12 0x219a055c5ff04d2 0x93440242558a82))) (q (q (w 0x2052402c2690b87 0xea435540ab8156 0x17de1df85f690a7 0x1ab437c85b70acd) (w 0x213c1d688330cee 0x1eb41fd83fd1086 0x9a412688370cb6 0x17fc0f380ab0d0e)) (q (w 0x12d43b640ab8cc6 0x43406981b10d4e 0x3da086c7090a3e 0x2ac34640f78b02) (w 0x159e01d80768157 0x1fe22c0c0f500bd 0xc6c16145ff84d2 0x1db61c1831b854a)))) (q (q (q (w 0x112e225812b08c1 0x2032055c0ab0cd5 0x3d414847f98756 0x6ac0da815c9087) (w 0x213e23a850e82bb 0x902355c3a30d55 0x94c3ea8243021a 0x171c2e285a50b6e)) (q (w 0x90e1d3880c821b 0x94e15c84a71055 0x147a3eac4b50a3d 0x21be139885b8976) (w 0x15862b0832f0f99 0x170a2aac6bf0aa9 0x1e5432f410d821a 0x103c20680368f9b))) (q (q (w 0x21ce2f3835290e3 0x14743ca84b70d1d 0x16a62d4837890eb 0xe1a3d2c1170f49) (w 0xa8c161487787da 0xe241f9886c90f3 0x934086487b8da2 0x79c3d6869d04d2)) (q (w 0x13de29f84f6821b 0x5da29fc10d0cc5 0x7fa43ec1010316 0x1b0e02c84fd0d86) (w 0x1b243fc87d0481 0x100428e4881808e 0xe5419f87349107 0x221e264846c910b))))) (q (q (q (q (w 0x7fa444c4010e61 0x85a445c04f03d6 0x1a9a10bc2150366 0x1534446c32f01ae) (w 0x22461cf8390911f 0x872449c29705a1 0x7a42e548958452 0x4443594897888e)) (q (w 0x37e06f80fc8d67 0x115444cc4f303f9 0x227638986309137 0x12d4229889f8f46) (w 0x40c0ba48a18886 0x1a410441ad835a 0x1e4a452c2351147 0xe6c1c347938232))) (q (q (w 0xae415886b4914f 0x22ae39c84209153 0x10ee21d8503086d 0x1432456c1d502b1) (w 0x13c42d448af846e 0x45c15b86d50402 0x22c637786f88b53 0x22ce22284470a55)) (q (w 0x212a45ac1170c19 0x6dc28f48b78992 0x95c0fe41b784ee 0xff428e48b98232) (w 0x2cc14548bb8972 0x9d43f948bd8522 0x22fe22186a48fe7 0x16fa460c2990605)))) (q (q (q (w 0x1d410a45bf8a6a 0xf4050407584f2 0x85406a85208143 0x12fc2ab427984f2) (w 0x231625a86cc9187 0x231e29087090809 0x1da2464c47d0a1d 0x964416476984ca)) (q (w 0xcbe197845e905b 0x7f2465c3a10711 0x13823b9c2570ee6 0xd52466c1d506a2) (w 0xd5a1aac4270652 0xdac2e54327864e 0x3fc0fe48cf83e2 0x7140a848d1820a))) (q (q (w 0x334067852091a7 0x235616682ec819b 0x115a46bc1cd0515 0x147a155c2ab088a) (w 0x13cc36a48d9897a 0x23622d4c1170b52 0x100c29048db84d2 0x235600788d491bb)) (q (w 0x80a46fc4130725 0x1422470c2570232 0x1bcc2d443b98772 0x11e439346f3856e) (w 0x1bce02c86f28e4f 0x8021dcc4810771 0x1ad2471c11103d2 0x1182472c115021e)))))))) (q (q (q (q (q (q (q (w 0xac435948e7898a 0x30405346b38572 0x23ae19282c291d3 0x24c42485470029) (w 0x16407a88e311c2 0x23b60e986b69093 0x23be27d86c50ef5 0x1a9a226c44d1131)) (q (w 0x147c38480cd0356 0x23ce1f688a691e3 0x125c12285790c45 0x5c622184a502e2) (w 0x1f4c37080e70115 0x125e0a1846c848b 0x183c2d2889908ad 0x183e1b386a48af3))) (q (q (w 0x145c06c80bd014d 0xdb440d40bd87ae 0x188e1cf838286db 0xb240dc47d0dd9) (w 0x1ba12fc25d04be 0x32606482c10012 0xb0611088d3043d 0x142a249c49f0925)) (q (w 0x802285c483045a 0xe1a469c45709e6 0x227422948f580d2 0x22761a882b709ba) (w 0x1b1627c86c508ad 0x23de1118163043d 0x1cda47cc1930515 0x31a39bc6c300b2)))) (q (q (q (w 0x183247dc20b008e 0xccc26e460d893e 0x3c38c43298652 0x1c66262851e89bb) (w 0x74447648fd84da 0x23b6117850e83a3 0x1cf23d4c00f0f51 0x12a42a548ff87f6)) (q (w 0x240e08381229203 0xffc482c26f0a41 0x24260c881d6920f 0x242e18c8313084d) (w 0x24360c981990525 0x1e2215cc2b90de9 0x18d40af883108a2 0x180c302858f0bb2))) (q (q (w 0x3d40ea8351084a 0x24036458f801e 0x147c0d987e48c0b 0x110c30641b3898a) (w 0x111c07f84548c1b 0x1c08380c681ff 0xa4c0d481d6921f 0x168c44d41a9851a)) (q (w 0x4f410e42938e26 0xdec026820e9223 0x96e2df825a9227 0x6560ca819102b1) (w 0x16fe03482310415 0xb0248ac3fd0e61 0xb0606388fb000e 0x88248bc00700d9))))) (q (q (q (q (w 0x87248cc083044e 0x11243c8478b8f16 0x124e22184928f23 0x134e269803509a9) (w 0x228226ac4a50f25 0x2241c94793893e 0x71e0e380369143 0x170a48dc0e50d91)) (q (w 0x8722e1c5c10e36 0x22ac3b0491d8282 0x1104229476181ea 0x247e02580a69157) (w 0x1c7a490c1170cb9 0x5342364923867e 0x249e1d28390924b 0x175a494c13f02d5))) (q (q (w 0x1ec00645d7801e 0x24ae042800c80f7 0xf441e680d30141 0xd3415a82ea8143) (w 0xf3606180fc869b 0x88a48fc0e1123d 0x11fc371492d810e 0x24be23e846c8dc7)) (q (w 0xc1e19d82a7060d 0x24c61f983f50059 0x84c0ac828503f9 0x185435785950b56) (w 0x110408b84570c16 0x1c9437342858262 0x24ce023808a8e4b 0x246c23649358726)))) (q (q (q (w 0x83a48dc22108e2 0x9820d1c1a50346 0x1c42065c1a10196 0xc841b141a58a4a) (w 0x2022107c439087a 0x31445143218456 0xfc41f7802c818b 0x1b4c0cc81fc87df)) (q (w 0x4a43bb43f18232 0x66447c412983de 0x147c38484c6887b 0x10e62738438898f) (w 0xda224c4490d49 0x12e444141818302 0x139e0ea88428973 0x10d2369c14d0439))) (q (q (w 0x143a06fc43f01be 0x228e24383b5045a 0x23e6145871b03f9 0x13b2461c4c11185) (w 0x24c41c3493783b6 0x9c09149398766 0x2472063c0c700de 0xc9c178493b844a)) (q (w 0x20f41cc432785da 0x8943f1493d829a 0x160e2c1854e927f 0x133626584cd006d) (w 0x133e26884cf006d 0xbea426c0ef1099 0xbee3e9839d0672 0x11ca19cc0870725)))))) (q (q (q (q (q (w 0x1334239439d85c2 0x250e170800c9283 0x10b621684290705 0x25161c4862d00d9) (w 0x24b24a3c59f0351 0x227a496c037029a 0x232a44fc7a5093e 0xe8447a48cb80d2)) (q (w 0x24a608e89289293 0x10da30bc6170fc9 0xd7c43b894b879a 0x1a6a4a6c3ed075e) (w 0x23be34f869d11de 0x1a6a4a7c4430d89 0x1f2c34b49518c1a 0x79414249538d22))) (q (q (w 0x1a5433186770cd6 0x1a6446c8692850b 0x1a6637b83d68d27 0x255617b82f30721) (w 0x255e34e877b0d35 0x29a4acc0ab0d05 0xfe43a3495b817e 0x1a6c24f869c92bb)) (q (w 0xf5c28987d692bf 0xb124b0c0e901c6 0x982179c2f30546 0xb224b1c0290056) (w 0x18224b2c2f5063e 0x182616282c90012 0x1a0c33585c10cc5 0x1a4c27d86470b46)))) (q (q (q (w 0x1a66304869892cf 0x25a63ae8967090a 0x1a624b5c6f70721 0x1a66018875d04c6) (w 0x98c34c82f712d5 0x1244ad469985e6 0x1d743ee83d692b7 0x38c14147dd8d32)) (q (w 0x38e28b86990fba 0xd8617a831f06c1 0x149a34cc2310411 0xd861b084ef0a06) (w 0x1a6c281c4bd0d29 0xd41cd83608fbb 0x256c1c381bd0392 0x23ba1b0c0e30062))) (q (q (w 0x256c36888ef8552 0xc43eb83d706c2 0x258201ac0e3006a 0x257401a40e38066) (w 0x3201ac0e30506 0xe4401b808705be 0x256c1c340e38726 0xe6c07142df87ae)) (q (w 0xd86490866481c7 0x18e201ac5170069 0x23ec110463983ce 0x198c086866a9243) (w 0x247c1eb410d8d06 0xe7c023839492bb 0x144c01a49618da2 0x25ae12f820c806b))))) (q (q (q (q (w 0xb2417b82f30721 0x1bdc01a832312db 0xdf41c8496f84c6 0xd4191886d12de) (w 0x198a01ac03507a6 0x19dc34a869f0d62 0x89c105496f8d06 0x25ce072803692e3)) (q (w 0x1a5a4bac4810585 0x1a3a348c691097a 0x1a3e34884b7096a 0x1a4633588650cb5) (w 0x25ba34bc0330fad 0x996341867704ca 0x19aa432c3ed0eb1 0x11a4111496f822e))) (q (q (w 0xc8c1eb891f0732 0xc6c161848b0052 0xc8c1eb891f11ee 0x255416180290636) (w 0x256411d820892ef 0x19d4138869292f3 0x95433546758d02 0x1944341868d0cb6)) (q (w 0x59c103867509f2 0xb941a084ef02ca 0x25dc1d0897908f2 0x247c1c9839906fe) (w 0xc7c191896307ae 0xc6c16182c50052 0x596293803512aa 0x1a4a0b3c2690cf9)))) (q (q (q (w 0x1a6a12ac68104d2 0x13be341869511b6 0xda33ac2690d05 0x5340068345014a) (w 0x122c3ef846908ce 0x247c111821f02c6 0xb0c1eb8029063e 0x9a433d40a58636)) (q (w 0x59c30e864b02c7 0x89c27d89690c9a 0x88c10f80fd024e 0xa41eb891f01b2) (w 0x29423b82c70eba 0x2f434b894c88cf 0x19ee1c3806511ea 0x1c4c22b826906c1))) (q (q (w 0x19ec4b384fb0c8e 0x10dc3ec825508ce 0xbdc17a8477090a 0xb7a052c2a9014a) (w 0xb7e1eb843701b2 0x198c33584430f75 0x1a7a1b0c7130d36 0x8241b0864709f2)) (q (w 0x11e4277423b8476 0xb7c1bf83b30476 0xb0c162831f12c6 0x8ee43282a90636) (w 0xdc0a981850395 0x2f41a280d9000e 0xb1c3ae802b07ae 0x11dc242826481b3))))))) (q (q (q (q (q (q (w 0x59443280a50476 0x12f435640a5806a 0x1a0c34a869b0cee 0xbdc17a843482a7) (w 0x1f7c1c7894082cb 0x104c496800d0296 0x9c433b41858822 0x61431f423b8d06)) (q (w 0x1b20c2c3f90916 0xe5404380371276 0xe1c208841305ca 0x23dc190838d07a6) (w 0xa40c2847902a6 0x59a0c2c2c3058a 0x59e290851d0a06 0xd40c2847707f2))) (q (q (w 0x51c00640a5814a 0x10442098627006e 0x9964ad820c830b 0xe54190c0470019) (w 0x29628980a4868b 0x254a1b0c40705bd 0x119e1fc843590ea 0x81a25ec4070721)) (q (w 0x29447745038242 0x2e437a40a58a26 0x160c08d467b8e9a 0x160e02c874c8237) (w 0x19fa340c225040d 0x3841eb46938f2a 0x12c006469781ce 0x19f429f86668097)))) (q (q (q (w 0x19fc29f86688f77 0x190c349867c8a7f 0x19f619f82e48c87 0x19e634588db0cf1) (w 0x1e5a33fc1310fb5 0x8d4037468b896e 0xe4a106c20d040e 0x8bc06f469392ba)) (q (w 0x1f2c0b147d98a0a 0x24cc172839482c7 0x252a43ac4130822 0x1f5c1ea8033066a) (w 0x217443a83d6866b 0x19dc25b86ac90bb 0x21d634186950d3a 0x81e4818963040d))) (q (q (w 0x236e0158229112a 0x3663ac80d9086d 0x134c06c83f90c85 0x236c01581e30a26) (w 0xbcc4b28035058e 0x11ec243848105ee 0x54a06cc0a5058a 0x364294871d0a26)) (q (w 0xb1423d848105ee 0x58c29040d9814a 0x247c1eb83f90f76 0x54c3ec8513043e) (w 0x1d6401a851302c7 0xb1c014875d12ca 0x11ec243848105ee 0x256406c80a5058a))))) (q (q (q (q (w 0x294162848701b2 0xcd438b82de81b3 0x23d417a85130d1e 0x3641d8887710ca) (w 0x87c0a942c5814a 0x59421b8505012a 0x144c0b183d5066a 0xec443b8865006a)) (q (w 0x121c16282f501b2 0x51c43a4095814a 0x10242058037001a 0x30c21f84370a0a) (w 0x219401a809500c6 0xbd406c83b110ee 0xc7c1b04063814a 0x2194031831b0586))) (q (q (w 0x18e05280d90762 0x10fc286809701bd 0x25d42928029063e 0xec443b886500c6) (w 0x1b4a031c0a501b2 0xdc04ac63f0fb2 0xb7c1fc84090816 0xc6c1618029063e)) (q (w 0x21941d8806308f6 0x18e05280d9006a 0x1c7431f83f912a9 0x18c05282f70a52) (w 0x19dc25b8744812f 0x51e34a80c38d3a 0x121c031809712b1 0xdfc2864097814a)))) (q (q (q (w 0x54e4b185290412 0x58e16184890466 0x1434116823710b9 0x14a41cf8489070e) (w 0xc6c161832302c6 0x18c05280d9012e 0x22c1148184812f 0x104c20882e5072a)) (q (w 0x22941c380650d26 0xdfc283820882c7 0xa418d896302c6 0x58e24089750646) (w 0x258403680830c7d 0x10441fc82e5072a 0x58c1cf83870d26 0x25d418d80290646))) (q (q (w 0x36401a80970902 0x144c3214097814a 0xfe401b8149112a 0x1a4c2098411001a) (w 0x54a0b1c38700ca 0xc8c23a81630a0e 0x11ec18d82c30052 0x199425a889e82a7)) (q (w 0x2ac3dd853f0cba 0x11f40a985130157 0x364031809708ea 0x18e28b80a5006a) (w 0x1a7204bc26b0ce5 0x25bc33140a5896a 0x54e0bd810881b3 0x19da0b1c73d0ce1)))))) (q (q (q (q (q (w 0x1e5404b41658e7a 0x227204bc52102c6 0x1bda0b1c443096a 0x18220c2c5170cea) (w 0xf5c28b895b11e6 0xb1e21c8436858b 0xb1416fc6970df5 0x61403182a50546)) (q (w 0x61405e82c705ee 0x2f60318009054a 0x1a0a132c8e904c9 0x1a6c33a86790d22) (w 0x822162c6510a82 0xb1427c42f3844a 0xe8404582f304aa 0x256c30483870732))) (q (q (w 0xf5c24582df11d2 0x48c132895884ab 0x11e416f80a7004e 0xf5c00482a304aa) (w 0xa9400585130a2e 0x18c0c280bd12aa 0x2f6221869a814f 0x29e053851311dd)) (q (w 0x145c1fc847502cd 0x197a0b3c513014e 0x199a0c2c63d1056 0x1a320c2c1850c7a) (w 0x1a6c342868702c6 0x9561a184d682c7 0x9962088413006d 0x11ca162c47d0869)))) (q (q (q (w 0x18fc0a682f38e9e 0x8b404542f58912 0xbd4294850d115e 0xaec203839f072a) (w 0xc41fc82a30012 0x141c36942f584ca 0x122401480950c7e 0x2564b282c9058a)) (q (w 0xfe404a847b08cd 0x1a7204ac2f504ca 0x2aa0b1c95f02c6 0xa40918963041a) (w 0x2ae16482c50056 0x254055847b0869 0x2c004803505ea 0xfe40318513014e))) (q (q (w 0x198a01ac51702ce 0xa8c44840958f46 0x255416f86088157 0xd41eb85170156) (w 0x18c15282a3014e 0x196a031c3d3006b 0x21b41c840a78b1e 0xd41be80630646)) (q (w 0x48e0ec81788157 0xd4191806312d9 0x236434a40358156 0x9f413d803680c7) (w 0x59e461854a8157 0xbb4177830f06ad 0x354067809082f3 0x14dc2f48178819f))))) (q (q (q (q (w 0x1f603e800c82f3 0x76604382d50019 0x114a106c32d1181 0x13143f242658632) (w 0xc3c455412f825e 0x1c4c07a890b084e 0xa9632786070c8e 0xbc2047c057011d)) (q (w 0x97428142c58022 0xdd402d878284bb 0x7ec1bc42c986f6 0xb7e126828a85ab) (w 0x172a162c5470589 0xbb638985a306e6 0x17a17ac2cb0e55 0x1a2c34140418082))) (q (q (w 0x1ecc34e42f78d3a 0x60e0c18108861f 0x9601285fb07d1 0x18820d1c1a307dd) (w 0xeec118806701f6 0x1e5c3a2866c80cf 0x6840ce816881f7 0xcd627a882c833b)) (q (w 0xd5e410845106f1 0x129c2a588e30402 0xdce03f800c86c3 0x2721bec9510d39) (w 0x99204ec0dd01ca 0x30401640dd862a 0x2404540c18342 0x99628984ee8343)))) (q (q (q (w 0x1f5218ac10b0efd 0x1a74289869b0cea 0xfb41d8838286ff 0x19ac33a88368743) (w 0x1a0c343868d0cb6 0xf5625b869c87a7 0xfa615b84f706e9 0xfa21f7c5db05e1)) (q (w 0xd2c35b43e98882 0x1e5c12782510356 0xa4420f84270fe6 0x9a42e386030bfe) (w 0x8dc287440981ea 0x1ba208c3ad0817 0x302024c049017e 0x124104820b12c6))) (q (q (w 0x1be06d80fc8093 0x1e5a05fc3a50a11 0x8dc28840c187aa 0x10d61de88ec883f) (w 0xe4220fc3bd083d 0x7661d4839303b2 0x832064c3810191 0x53441e420d8616)) (q (w 0xe060a6883e8617 0xd8216cc2d905f5 0x16c1bb42fb8952 0x16c1f3837686c3) (w 0xeec1af87f686ef 0x1762b1805c8873 0xd4e27084a706a5 0x10fe1df84870815))))))))) (q (q (q (q (q (q (q (q (w 0x57a078c0f10841 0x15142a580130226 0x119e3a286768227 0x119a04ac0950d39) (w 0x1c7c11044678fba 0x122e13d891c890f 0x19ac34e889f0cc5 0x8b43f444d38d36)) (q (w 0x1b7438f870689df 0x141e11a874089ef 0xbfc17e831f06c9 0x76e0ed816c85fb) (w 0x9921b2c4830821 0x211434a42658a2e 0x198c33f86768a7f 0x121c40445478d06))) (q (q (w 0x1d12243c083045e 0x33414645638d1e 0x17ee0f286f08bd3 0x182634e87d50d35) (w 0x107a310c22d0915 0xda20fc5250906 0xd0423846218c42 0xcec235434188da)) (q (w 0x71c235433b867a 0x50c23841c788e2 0x1b24236433d88fa 0x1822321c1c70e3e) (w 0x249a32ec67704d6 0x70c236465f85c6 0x10bc28441c18382 0x6ec23641c38856)))) (q (q (q (w 0xd0c23541bb837e 0x9ac33b442b867e 0x19c63ad80368cdb 0x1a322fbc2350bed) (w 0x29e3318685014e 0x1f8a063c0c70bf9 0x19ce0a2822d1236 0x125a19cc3a50671)) (q (w 0x8cc12e449789a2 0x19e61db88ae84bb 0x8d435080350a1d 0x1a411a81a3076e) (w 0x19aa0d1c3b711ea 0x170e33186830b86 0x198a33fc14308dd 0x5ba345c66b116a))) (q (q (w 0x1a520b7c1dd0242 0x11fc33f41dd8e5a 0x1a4623e84968cff 0x1d3234bc24f0a99) (w 0x4fc1a046a1856e 0x74c25084de8683 0x1b263a182128943 0x27a249c4b50925)) (q (w 0x1ac11a83b7018a 0x7ac0278200813f 0x73c1338842809f 0x1f8c0a2891a818b) (w 0x47409e816a84cf 0xc2619d830882d7 0x19ca18ac31506f1 0x11f4133467388fa))))) (q (q (q (q (w 0x14ac12c854a8dbb 0x183e0f2860e8de3 0x1a2434683db0d0d 0x3c61ef80f087b7) (w 0xb3e16682cf0d51 0xe521efc4a71201 0x11c00486cf0cfa 0x224233ec389128a)) (q (w 0x1bde01980e70e6a 0x1bee1cf88850d9d 0x1da2347c68f01f5 0x24ca383c24d106a) (w 0x207c3be46f78dee 0x1c5e2e385b10c7e 0x1b415180290585 0x22443678047128a))) (q (q (w 0x1b61cf816507f2 0x195c04580e70721 0xc8c16180090546 0xe7c03683870712) (w 0x1a0c38b886680db 0x1a3432d86770cd6 0x195e0f2870682cb 0xe4a383c4830dd9)) (q (w 0x2fa38bc40f074a 0x17fc34140bf8a4a 0xadc34247358cb6 0x3ea3a1c3790e83) (w 0x1b6c346474f8966 0x93c38488588eb3 0x198c06287350fea 0x171c33b86870cb6)))) (q (q (q (w 0x106431d475d8476 0x1a143a0800f05e2 0x1a1c3b581270dae 0x141c32d86630cee) (w 0x16c42ec875908ea 0x1d6428386830eba 0x106623a85170476 0x20c23aec0430ff9)) (q (w 0x1a9c34287410692 0x211c093812d0dae 0x7b42ae87db00ea 0x1a1c34180bd0252) (w 0x176432d86630cee 0x214c342412d8b62 0x1a0c39e83f90812 0x144c096865b0cee))) (q (q (w 0x11d428385170832 0x23fc344412d8eb2 0x4b420cc6770693 0xa5c002412d8eb2) (w 0xbbc418881700e6 0x16c42ec80910252 0x1600780f50ae6 0x13b2048c39f0259)) (q (w 0xac18f81df0e96 0x9143ad88eb0586 0x1b443118065001a 0x1b6c337826b029e) (w 0x4a6427823508ea 0x77e28b84130d25 0xd22177c51701f5 0xc6c3a4803703be)))))) (q (q (q (q (q (w 0x1ac00682450eb6 0x53c368862300ca 0x213c11a81290cee 0xf6409684750122) (w 0x147c12781668123 0x16c441785c70bfe 0x12cc49781270426 0xf941f3851f0fea)) (q (w 0x104432d868d0d0e 0x145c34181ed0476 0x1bb41cf867707b6 0x24636d809108ea) (w 0x11e2fe8047018d 0x19c40a580e51129 0x11e1148475008e 0x24184802b040d))) (q (q (w 0x11c110814b018e 0x99c1eb85130676 0x8a41ed85170092 0x11d436d83d90122) (w 0x104c1c08220808f 0x11d43998047071a 0x1b6c048822907b6 0x11c1d68732808f)) (q (w 0x1a12023c09108ea 0x196c331868d0f1e 0x1ccc1cf80468093 0x213a023c4750122) (w 0x145c34440c7873e 0xd9c0a5c6830253 0x180c2f783750f5a 0x196c3a080f50842)))) (q (q (q (w 0x1b6c34685070752 0x1a1c23a884f008e 0x20643464167818e 0x77e0b386db0a2e) (w 0x1534181824f02e1 0x16ec30384270696 0xda44238173048e 0x1cd20b8c5cd09ea)) (q (w 0x17d42a082090496 0x15c051817106ea 0x19d41e1804d00a2 0x15ec32d80f50d06) (w 0x64c0c784588147 0x94434b417183ae 0x55c0b8828f02e7 0x1afc2af85410092))) (q (q (w 0xdec1a585f10bea 0x1a9c2cd80a30a76 0xff41ff84c11186 0x3d434186750d0a) (w 0x1e5c34140498cb6 0x1d0405e869b0092 0x141c1d4868709b6 0x1b6c42781670d1a)) (q (w 0x11d402380c703be 0x59c34688190a26 0x1cfc3e940478db6 0x28e1fc87d28093) (w 0x232c47a832307ed 0x27e1db809f0346 0x1332063c4f503fd 0x59e3a8884b0102))))) (q (q (q (q (w 0x18cc273851b1199 0x20c42ef85d90a82 0x4b20b8c3510b1e 0x71a0c7c0470452) (w 0x32073c38f01ce 0x1fe040807f0ce2 0xd6a0d1c2e10726 0xe8c38741df87e6)) (q (w 0x102447f814a840f 0x1a1400780930ae6 0x1b6c34680f5048a 0x196c02682390122) (w 0x8e2048c6770cc6 0x592048c09100ca 0x59633b866b03ca 0x1a340b285170691))) (q (q (w 0x11d40488233017e 0x12403641658cee 0xb0a036c6770466 0x53c1c483230092) (w 0x143c33b806d02ca 0x187417a4049873e 0x151c1fc85b31122 0x198c33b81310c7e)) (q (w 0x53e34a84670a2a 0x23fc46c882f0d11 0x59633b868d04d6 0x82628784830a51) (w 0x1a54464823700d9 0xff4002406d82ca 0x171c34280a706a2 0x1a7429484e71072)))) (q (q (q (w 0x198c32d826b0d1a 0x2441c3400588ba 0x1423a884f0092 0x1633b806d029e) (w 0x5c2024c4190d19 0x14a441c86850e82 0x1a1c331812d0d3a 0xf4c132868d0cb6)) (q (w 0x206c00280490a2e 0x124132851707a6 0x8cc0234005800a 0x246104850c80db) (w 0x29e1af848505fd 0x156a096c19f03c1 0x7ac299880b11ce 0x5e20a7c4f303d2))) (q (q (w 0x1ce43d04165801e 0x5e632a82fc82e3 0xe7c16e847b0fa6 0xeec00b80a6833f) (w 0x78637e8786814f 0x68e3a481a30721 0xe62104c2271011 0xeb4288424590e2)) (q (w 0x1edc2d385a8849f 0x99e02c811703ca 0xa3e0a28479110d 0xf0217ac0bb05f5) (w 0xbee1cc839305ba 0xe1a0e3c42b038d 0x10da035c06b07ea 0xdc207839301b6))))))) (q (q (q (q (q (q (w 0xe54073839081b7 0x5ec12f824885fb 0x103417e417b8056 0x11b2124c2e10722) (w 0x72a181c1490ca6 0xdc0a4818109a2 0xb5c15d82f88293 0x144c183849a8577)) (q (w 0x1314139851e85f3 0xc26187869484e7 0xfe4135880d0ced 0x1a5425b851d0a3e) (w 0x1532187c8c90cb6 0x4e2157c52f055e 0x22a218dc441088e 0x114402782030176))) (q (q (w 0xbd219dc05911c6 0xcec3a6873709ea 0x168c37780590952 0x14a217ac4fd0c8e) (w 0xcee287850d0902 0x80a0bcc1790721 0xd2647188e10de2 0x178c01784030419)) (q (w 0xd2e19681750b32 0xb74429834305f9 0x219a1a1c3a908f6 0x1b9a1adc5c10e36) (w 0x1e1408b885f05d2 0x16bc38984410262 0xba62d9861d0b22 0x95426b80330fa1)))) (q (q (q (w 0xe0609f86e284ab 0xe3633586f30cc5 0x21341f186bb0ae1 0x1a1c1c686848783) (w 0xf662e1869c871b 0x196a17bc2f70d29 0x9ac47c438d871a 0xb8423543e583ca)) (q (w 0xfde11688c887cf 0x1b423e85290f3d 0x99440d83a504ca 0x22c116816c8813) (w 0xe9437187150036 0x994006813f08fa 0x22c16e81628117 0x11b426b81bf0062))) (q (q (w 0x341a0813f0d96 0x952045c26508fa 0xf9c19e8471028a 0x22c005847d1286) (w 0x145c1e9408b84ca 0x6ec3a781ca82db 0x9fc01b81430382 0x1c5432f8339010a)) (q (w 0x145c0b683a5080e 0x22c204826508fa 0x11f405f83d2810b 0x145c1328409010a) (w 0x22e11b86dc810b 0x93a0b6c3430e45 0xef446441bb8a52 0xeb404088de837f))))) (q (q (q (q (w 0x12cc04580fa8383 0x22e04282650a2e 0x6fa07dc1c10109 0x1d240dd41bf846e) (w 0x8dc07d8037037e 0x216132847d010a 0x22c0428143125d 0x8dc464408584ca)) (q (w 0x3ee29488128117 0x10920ddc3b70815 0x11ec0b641bf81e6 0x706074864282db) (w 0x8de4a1838f0fbd 0xb8c40680e9090d 0x8da127c3ad0d46 0x2034351824f0c4e))) (q (q (w 0x1c8a11bc22f075a 0x1f1a127c47b0e96 0xeb447a809f0866 0xe5c19d409f846a) (w 0xefc04182090156 0xedc28740ab845e 0xce6034897084ab 0x27e00e809f0bd9)) (q (w 0x196a19dc3a3072d 0xc2219ec68d01ea 0xacc37a43099032 0x1a12159c36707c2) (w 0xd0634e866309ba 0x2a2003c0070151 0xe400640098012 0x186030800c8073)))) (q (q (q (w 0x32043c0870019 0x1b40c7400d80ca 0x1b602b83c080cb 0xd8c19b840d0721) (w 0x114c08882ae8153 0xbb20c7c53108aa 0x80219bc4f109ea 0xbca1a1c1eb00a6)) (q (w 0x147a179c3f9071e 0xe5e25d836384da 0x12a412b81191135 0x5e42178926877b) (w 0x20e43dc847b05ba 0x5e61d4870b0032 0xefe19981ab0aad 0x225a15cc0dd0571))) (q (q (w 0x2421e0c111066e 0xb7425e4091845a 0x37c18f80a887a7 0x2a61d8862300d6) (w 0x146408f817d0211 0x27a084c3a11262 0xec436c411f8bee 0xea429488008813)) (q (w 0x104e20189048817 0x4220cc1e504f1 0xc4c1bd82f100b2 0x20842a2854b0632) (w 0x14b408b81190222 0xbc615b84f10d8a 0xc440c7882b0589 0xcba162c0230632)))))) (q (q (q (q (q (w 0xb0a188c7310986 0xb8c1c8432f8646 0x38400444278736 0x38400340098096) (w 0x20c38040078012 0xb84171807e8013 0xe4404081c68097 0x8ac004407f872a)) (q (w 0x2061f986d08013 0x201a023c229008d 0x51423740e1801e 0xd41d041c788f2) (w 0xd7419180de806b 0x9bc2f4435d8052 0x118c0da845e885f 0x10de20788a08867))) (q (q (w 0xa8c030807d0135 0xd7c1dd84390602 0x199a03ec01702d6 0x188c15485150f26) (w 0x7244b9409b8cca 0x726218839282d7 0x1822218c51512bd 0x114633684398a2a)) (q (w 0x104421a845f821a 0x10d611b84508823 0x119e08684110912 0x1044233847d05ed) (w 0x90c20686208823 0x1a6a235c3a5086e 0x11ac228446d8a2a 0x1d72208c4670822)))) (q (q (q (w 0x1f8413c86ad0e12 0x16dc33b81ed0f0e 0xa2c2e385c50b62 0x1e1c03881c888a3) (w 0x21bc06680f68393 0x16c42e382910e12 0x114433b82510392 0x72611d808d082e)) (q (w 0xe940e481d50cc5 0x8dc23e86830d3a 0x184411a847d003a 0x7262088507074a) (w 0x1a7404683a5061d 0x104411a85070912 0xc3a0e4c1c9061f 0x10ea0e4c1c9086a))) (q (q (w 0xe9403586cf00de 0x9fc0a4851880df 0x5fc3a381ca8293 0x119423481e30292) (w 0xb9401b84f708fa 0xfe4206840f071e 0x229c01a800d00de 0xac1f9831f064a)) (q (w 0xae0e4886d0546 0x11a4006817b0211 0x126a01ac93105c2 0x1a3c26c812d0336) (w 0x484005815502d2 0xd424482e504ba 0x24d401980310502 0x1c49885050036))))) (q (q (q (q (w 0xc1c1d2806b0d9e 0x38a018c3a107e6 0x140c0ce8141027a 0x3413d81088067) (w 0xb842348037006a 0x10dc0198489084e 0x1b3c49880070062 0x10b41c483a10706)) (q (w 0x72400d85050056 0x198a015c3a500d6 0x16cc2c886850f52 0x1a7432d86770432) (w 0x5ec11d8109024e 0xe2400689350502 0x1b3c1618071000e 0xfb421483f31262))) (q (q (w 0x1bb4399806b0392 0x36a003c3a50492 0x814006831f0606 0x1c31188a70586) (w 0xac287824905c6 0x158c33b4007874a 0xbdc28a83a50e66 0x21a003c02b000e)) (q (w 0x48408e802d057a 0x50449d81bd02d2 0x1b4c0b584728057 0x1ccc0158489029a) (w 0xdc45389330452 0x10342078429085a 0x6c0038927072a 0x1e1d2806b0392)))) (q (q (q (w 0x24cc0d082c30711 0xe944938395081e 0x8140a981088057 0xb842348389001a) (w 0x24c4244802b10da 0x2a438e823307e6 0xe9400388130a1a 0x11f411c40078392)) (q (w 0x204c00381c90cfa 0x1902018c3a50a1a 0xce08b820103ca 0x16ac019809b0cd1) (w 0x1982019c1850c2a 0xce4af80330f9a 0xd634e88c50d35 0xce11e85150065))) (q (q (w 0x21b4014831f01bd 0x204c0e480310192 0xe9443d4031874a 0x98c13d83d880df) (w 0x83c01b838f0446 0x12241e682e308d2 0x1bc018822d086e 0x143440980070392)) (q (w 0x245c1a24031874a 0xbcc244406f8c0a 0x204c286822d0436 0xc449383a5072a) (w 0xac49980808137 0x249c1ca840f0136 0xc60e483a50062 0x218425984d109a5)))))))) (q (q (q (q (q (q (q (w 0x1c6c14540818912 0x79c126826903fe 0x5a43358683039a 0x1414040848b0282) (w 0x11b2040c04d0036 0x1a74331810d0f26 0x494040850f045a 0xdc49982c30016)) (q (w 0x10342078029004e 0xe94493839500de 0x229c31182a90062 0x702005c1c9000e) (w 0xc2c11082230a0a 0xaa40194027881a 0x434453804d0c46 0x1b3c1fc8717004e))) (q (q (w 0x245c19086fb0062 0x72400382c30052 0x188c00582a3114e 0xfdc3488096804f) (w 0x1c5c1fc883d004e 0x245c19086cf0df6 0x2c15182c30052 0x7241d28623114e)) (q (w 0x21e41c4400b800e 0xfd436788911102 0xc4005842907e6 0x1e0e483a5000e) (w 0xbfc10d84e508dd 0x220a005c6e105ba 0x9e20985571186 0x115a014c26d104d)))) (q (q (q (w 0xf5434a40318562 0x1bbc18a84568067 0x12d434d406f8e26 0xcbc1c440818d3a) (w 0x1b94026838a812f 0x177430380931062 0x3c07a83510aee 0x2a621f865a8137)) (q (w 0x26e26e809b0b25 0x10e2064c475110d 0x2ac487889504c6 0x8a40ec80c10d06) (w 0x2ae1fc8695028e 0x1a0c28e85150101 0x5e2055c0ab0f5a 0x202055c0ab0bee))) (q (q (w 0x24a040c2ef0a26 0x150a049c0b3016e 0xa72059c44703e6 0x10ac0e040c18536) (w 0x37e154838481b7 0xafa071c3a307a5 0x108207ac02d1262 0xcc4168410986aa)) (q (w 0x496225812b0e56 0x133a096c7dd03b9 0x41c48c41498112 0x16fc090893882a7) (w 0x1642d4415580d2 0xb741d5807e82d7 0x16b410c417988fe 0x5fe206842682f7))))) (q (q (q (q (w 0x90412380af01a1 0x91c0c68490815f 0x10c2cc85cb0fc2 0xccc3fe802f008a) (w 0x9c43c381b704f2 0x16dc0f686ad0c76 0xd9c3a0853c8087 0xbe2068c6890d0e)) (q (w 0x115a0c2c49b063a 0x66e34380bd0e82 0x1b5422981970235 0xdcc1c9411b856e) (w 0x6761cd868c832f 0xda0d0c0ed03a1 0x7063a484cd124a 0x72e28485250009))) (q (q (w 0x766017859f03ad 0xe1a0eec5cd0d4d 0x149438e41e3801a 0xd0432d41f38762) (w 0x83e37b86fa840b 0x1b8423b84cb01cd 0x262073c84b0fa6 0x4da03dc0f900f6)) (q (w 0x1b4204cc55b0b12 0x13aa07cc623041e 0x1f2107c4750992 0xd6417f407d890a) (w 0x16c35a421b85b6 0x165c353423380a6 0x198c06c815a8473 0x41e083815082b7)))) (q (q (q (w 0x9920a8c5150d05 0x175c1bc40e381c6 0xf6c40c87b484bb 0x994024427f8d1a) (w 0x54405e40bf817e 0x1be42d187bf0b82 0x8d433580d903ca 0x198c1db82550cda)) (q (w 0x145408642558cee 0x95423a845e8503 0x145405e411f823e 0x120417486848537) (w 0x4c433581470f1a 0xa7633186770d2a 0xa7404f8481028d 0x17f204fc11f04aa))) (q (q (w 0x1c7a08fc33902a6 0x202419f822101d2 0xedc40686a30106 0x256204fc09f045e) (w 0x722074c10d0a4a 0x27c0dd8483087e 0x6ec24186790a52 0x244002409f813e)) (q (w 0x54e04f839f000e 0x1a540a988a30185 0xed401987e682a7 0x129c43941bb8d0a) (w 0x104c3d184e10aae 0x186c31983091112 0x23f434e81d50066 0x6ec39642558d2a)))))) (q (q (q (q (q (w 0x994344803304aa 0x6ee0a986630d2a 0x12241cf80070f89 0x54e0a981bb05ce) (w 0x14a404d871d01b1 0x196c34280070d1a 0x1a74331839f013e 0x1ee423d81c28137)) (q (w 0x120cfc19f0fa6 0x640cf80070136 0x26e1cf8153013e 0x11f407d816d000d) (w 0x72a003c1530136 0x1c23a809f073e 0x88a07dc2110137 0x1c4093839301b6))) (q (q (w 0x15dc2ca881102b6 0x3c02386130c2a 0x64409800b0d0a 0xe7c23a870302ae) (w 0x102434680fb0cee 0x36e04f865b000e 0xe42b885a30691 0x13430289170eae)) (q (w 0xaa415a83890c5a 0x1a1406d82ab08ae 0x204c381829b0016 0x3641ad8683073e) (w 0x19dc023833d0cd6 0x196c0ab801901f6 0x10243468475013e 0x19cc04d400b800e)))) (q (q (q (w 0x26c00586628137 0x1a6c28a86748017 0x2c34a87cb0a42 0x2c289812c8137) (w 0x1d9c2ba861d0596 0x206444886cf00e2 0x1a14007809b07f2 0x244331809f0cb6)) (q (w 0x206204dc39f082e 0x1ccc38880e90a2e 0x105c00380910902 0x1f2c34d40db873e) (w 0x3a406d80fb8a2a 0x24424087110e66 0x1a541cf8417000e 0x1a0a048c09b0016))) (q (q (w 0x16ac1fc85c101f6 0x1b9c43686150722 0x1a5433e82a906ba 0x19ac1d8809f0a12) (w 0x2c1dc81f301b2 0x1a34292850b0cc6 0x1f22048c0070122 0xfcc2d9802b0c3a)) (q (w 0xe7c22080050eee 0x1a54098809f01f2 0x26e04886770016 0x16d41fc881d0431) (w 0x1e143ee861f0a46 0x26c0f686830a2a 0x19dc22086630262 0xac165866d0d2a))))) (q (q (q (q (w 0x2c07c800507e6 0x120c04f839f0122 0x1c04f839f0396 0x12040e5400b8122) (w 0x244003809f076a 0x1ae434440078016 0x1a1c34a82650882 0x22c41bc400b800e)) (q (w 0x19b43a0868906ce 0x19dc32d81e500b2 0x231a015c0070d0e 0x1a741cb865701d6) (w 0xf0c28b86830396 0x164331847d0056 0x1a14003868704ce 0x196c00284170cda))) (q (q (w 0x19404040058cee 0x14412e402b800e 0x1b04222853105a6 0x155c2ad83df0ba2) (w 0x18ea040c3670d4e 0x104c04040918802 0x1b40f6885b0122 0x1a240a88367001e)) (q (w 0x1a7432e86630056 0x1433580651036 0x1c343874108ba 0x19dc32d866d0d0a) (w 0x1640f2800a800b 0x46a015c0070d0e 0x182c3bb86bd0266 0x150c02b85af07c2)))) (q (q (q (w 0x110400585cb07d2 0x99434483670d2a 0x1a1c3a086850056 0x1c1c0a34081800e) (w 0xac33586630123 0x1d0433b865b000a 0x1e12015c0070d0e 0x235416685d50cb2)) (q (w 0x17c418983ee8137 0x23941f083750c5e 0x4c4392809b00da 0x2040f8802b001e) (w 0x994220868906ce 0x196c33680050d2a 0x1c34387410d0a 0x23fc34640058cee))) (q (q (w 0x184428784890a4a 0xa141328689046a 0x1433b874102ae 0x8ca015c0070d0e) (w 0x464088872f059a 0x182c20f853f0d3a 0x150c30c83db07c2 0x79400585cb07d2)) (q (w 0x1a5422087410d0a 0x1a1c132868906ce 0x2443354081800e 0x19dc01586630102) (w 0x1940e4402b800a 0x14335802b000e 0xf6c0b8827e8103 0x1a1c1e180810123))))))) (q (q (q (q (q (q (w 0x1c032869d0d0a 0x58a040c66b0056 0x20434485130392 0x14003866b00ca) (w 0x170434140818056 0x1a2430a85170b56 0x1a1c278836708ae 0x32204dc117000e)) (q (w 0x20143ed869d024e 0x168405e85c70d5e 0x9342e087b10af2 0x1a1400386870e82) (w 0x19dc341811703ca 0x1a1a04fc0810056 0x73410740918122 0x20ac05e8159093a))) (q (q (w 0x16cc38985cb0b22 0x45c0f287770b5e 0x2f42aa819a8193 0x221c09380c881b7) (w 0x1532064c52508ea 0x1be4353871304a6 0x100c200825704b2 0x75439e885b07ca)) (q (w 0x1a3406d80c90d3a 0x145c344866d11fe 0x79408b809b013e 0x1c34387410102) (w 0x198a040c02b0cee 0x1401580810116 0xae2898084800b 0xaa040c3a50009)))) (q (q (q (w 0x24434e4085800e 0x20404280488117 0x144c03281628103 0x99c335804904ca) (w 0x19dc04086630cb6 0xe9434280070d0e 0x1600283ad000a 0x994023851706fd)) (q (w 0x1edc32d4049800a 0x66c30a85ab046e 0x79c01580d90a26 0x145c34180490cd6) (w 0x14003868704ca 0x1a1c1ed87a08057 0x1c7429282048093 0x42c06883db074a))) (q (q (w 0x1104037858d0582 0x14114874106ce 0x1a2400386870d2a 0xcc3c540658056) (w 0xe94399870702c2 0x110408580d107b6 0x1c34a80050452 0x1082040c0650056)) (q (w 0x1a341ed83f9067a 0x1cac16582450732 0x248447d81270282 0x180430c80650102) (w 0x1d0434a844100de 0x1a1c015868906ce 0x1960028229000e 0x53412e82cb0489))))) (q (q (q (q (w 0x82c49088fb009a 0x1a1c32d83670e82 0xac344808b0452 0x198c02380070d0a) (w 0x20600280650ce6 0x111c1ef80510a55 0x1bc22d82ab06f2 0x1b42c687130dde)) (q (w 0x3c040810b040a 0x11c339869d0cc6 0x143a0822900ca 0x196c015868906ce) (w 0x11e34280070d0e 0x8740b4826311ad 0x75c1444051845a 0xb3c2ce80eb04de))) (q (q (w 0x118416684c50a5e 0x14409387290e56 0x7ac085811903f2 0x2c29f844103d2) (w 0x1afc2a086730d2a 0x17ac2f885f50cb2 0xe34379805906f2 0x196c00d80470cd6)) (q (w 0xd9c00287410d0a 0x1c343802b0d12 0x22a023c3650017 0x1a1400380470392) (w 0xae005802b0d12 0x2034110809d1245 0xeb404188090d46 0x2c117802b003a)))) (q (q (q (w 0x179c1a94005800a 0x100c2ab87a303aa 0x18c4188812f0a3a 0x1ef2005c4410c32) (w 0x43400587130862 0x105c17386950066 0x1a7433180e30d12 0x1c00280ab0cd6)) (q (w 0x1a52005c00502da 0x1433680c3049e 0x141d4800b09de 0x102c13283088017) (w 0x2e002800b0d1a 0x12043358733017d 0xae00283a90016 0x206434a80fb12b1))) (q (q (w 0xac0fb82650d1a 0x11c3b080a8808f 0x1a241b380050056 0x1a3440c83db0d0e) (w 0x2c0d2800704ca 0x5b40024007800a 0xec10a4005800e 0x104c4448556800f)) (q (w 0xae0f282168017 0x1e6c12480870729 0x5ea01dc2dd08ee 0xe8c01d40478262) (w 0x1cac21980988077 0x2b42ac40518882 0x18e40d880d3007a 0x16942db81ff0482)))))) (q (q (q (q (q (w 0x9340f385c70b8a 0x1b638281e280cb 0x4d2037c1e5036d 0x1ce3c3807500e6) (w 0x14ca03ac4430945 0x2cc2e5855b03ea 0x14c16280248103 0xbc42c1874d0dea)) (q (w 0x13d43504053856e 0x191c2d1882d00b6 0x7ac299408589f6 0x24603486988117) (w 0x26e278844f0e99 0x7b402180010ff9 0x62442a40438e12 0x23c4143857b0a9a))) (q (q (w 0x6d410c409d84d2 0x27e2b485570ace 0x1e2003c03f000d 0x1e612c80551116) (w 0x4dc08180030929 0x11602287fc8153 0x1e9c0fe80b707bd 0x1a32055c117116a)) (q (w 0x8e40ba40b78fd6 0x30e2898688817f 0xa44384841301ed 0x682064c5c7117a) (w 0x144c40a40d181e6 0x36e3b6849a81a7 0x2442df825f0195 0x2464a488cb0646)))) (q (q (q (w 0x1a7c34186df0cc5 0x25c0f140cb800a 0x14246400d801a 0x38e002869e812f) (w 0xbea074c0050a4d 0x21c1114005800a 0x20c115822081ef 0x3e612188710282)) (q (w 0x77a07dc3d70d11 0x11dc10d412f875e 0x4d627c80e28263 0x3d203ec22700f9) (w 0x1a2c07140f5875e 0x51e1be80e28283 0x492024c3c30091 0xc1434440038006))) (q (q (w 0x5461f68688824b 0x10520a9c4070d11 0xf0c28c41598786 0x5861b3874282b7) (w 0x58e48c81c50411 0xd4421283dd01a1 0x155c1ef878881a3 0x1cec06881bf01da)) (q (w 0x3b435b40d186a2 0xd5c2a540ed81e6 0x16441687b711c6 0x5c6461851e82db) (w 0x1b1c24a829f0f21 0x5ee35385cd0886 0x130448387090d4d 0x3c08441898a3e))))) (q (q (q (q (w 0x2fe0d780be8213 0x21820cdc2a710d5 0x9220cfc037099a 0xd9c06141a1874e) (w 0x21c40d08196834b 0x9dc38c4197874e 0x6ee29a85f88343 0x5a407281bd0505)) (q (w 0x47409e89110442 0xb6036802c827b 0x1b32036c4f507a1 0x3c42a540bf817e) (w 0x21c00c82d881e3 0x2243ce876302b2 0x1b843e982dd1082 0x56616580508033))) (q (q (w 0x22a0b4c25907bd 0x35c05f408b83d2 0x1e543ea84b50652 0x7bc06e811a817f) (w 0x147208dc4f303ca 0x55c04b41bd8ac2 0x84c2e586c90636 0x6fe1b387c2812f)) (q (w 0x70e0e883df09bd 0x1bbc2e582d50da9 0xf0405f41c58e26 0x5b427a87ae817f) (w 0x5b625384a905ea 0x19fc0e4c8710d55 0x5a446841cb85ba 0x155c055809901fe)))) (q (q (q (w 0x13ec32385a30e26 0x416082813681ff 0x225c2c8813b1159 0x4de08b86470c9a) (w 0x4ee14889090519 0x7220b4c1bf0955 0x81a0e4c2dd10c2 0x21c20a4c1c90292)) (q (w 0x5260e4814909a2 0x2620e4c1530721 0x2662098889072e 0x131a0e6c1530485) (w 0x64c2a541d1836e 0xac4145867b0c7a 0x1a9c0fa853302e6 0x130446186a50ab6))) (q (q (w 0x150432387130886 0x2cc384851f0ca2 0x1bbc0df84ff0c8a 0xd9c27f84130c8e) (w 0xd9c1f183608167 0x77e26a854a8327 0x135422b81931151 0x7a40f587130dde)) (q (w 0x110c27f88bf0c8e 0x1e0a0f1c11706ce 0x7be3c084d51066 0x79c126887f0ec9) (w 0x53e018814e83e3 0x18d432384af017d 0x211c1bb40bf8c9a 0x22ec1e086a7055a)))))))))) (q (q (q (w 0xef43778397120e 0xdda0f9c7130b46 0x1dd422a41f9866a 0x23400241ff894a) (w 0x1abc3c3804300e2 0x77a002c6470c8a 0x167c09d41df8f02 0x1152076c02f01da)) (q (w 0x45622184a5022a 0x81612d8553128d 0x22a41bc81fb129d 0xf0441085cb03d6) (w 0x77c26a86ef0886 0x1dc422a41df8e26 0x43c37441fb894a 0xffc07640038006))) (q (q (w 0x211c35340ed87fa 0x191c48a83c10d4a 0xa32087c44109fa 0xc2103c0f304a2) (w 0x156c156808b0232 0x1c4c18883c1021e 0x13f4326861d0c8e 0x1da018c1f90882)) (w 0x10f8ade 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,886463600047206859586616500259),(2,62644555092646844851218235505070497822),(3,1396149973036474387),(4,127005875314841),(5,213861924560942),(6,7969952816527339593890),(12,71939609671755917717594203),(18,3542193746400703250460),(19,213862192996398),(20,876591),(21,1396146124611772438),(22,66498890031610685111419036),(23,222656339492894),(24,6896781872879574247909016656527390),(25,16108011631),(26,199027712671786),(28,13020446739),(29,1085494518890438839),(32,10182981076687983411221),(33,1032535688610483723006611013656),(34,51509836389653118272939183242211426327),(35,4464575970687882436630),(36,1531347032836104265),(37,8892375605648502759575),(39,1387137824704372755),(40,886396200846194710691126198302),(41,484618589338167191401239281394595827908636),(42,1261037034668236822),(46,14314907603774008893458),(48,873797844385079445),(49,15435915326),(50,794791056417995183301228716085),(51,8301940156211544694937),(53,1013428677709832349),(54,12765561280205473341466),(55,170427993727023),(57,6287802016356599338205893626224665),(58,195720251023433),(60,762655699263800201881550299161),(61,557138306830746684840423358600),(62,72846082571938719637774489),(63,1044962121640099993),(64,8458787372816904488796632388059166),(66,544982289055391773),(67,106664910143639),(69,218257487732787),(71,10330559504839807803414),(72,117110136447129),(73,1261041432714747912),(74,1657456615542866028),(75,4650127372882614101434708119467770000829726766),(76,34155954843249713942421538),(77,544989986441961492),(78,777453548306330980315197325340),(79,7890624892195426196320791975624725),(80,7018411948854286449054533474811925),(81,127007888842847),(82,16107036779),(83,8892344063958369771673),(84,4036884102509738602490587085209888001314062375),(85,960734562238186446243404070953),(87,777511577262194832877031866391),(89,4464594001031323959355),(91,15033286747),(94,1917027),(95,933440945760559492362653835308),(96,229252805451826),(97,1925210),(98,11806353088776715444249),(99,1387154318989631508),(100,126940753244259869750837272),(101,12483625013),(102,270367),(103,1261060124546637832),(104,7464798278087205119578089282150446),(105,15771377723),(108,12080971813),(109,589330793994158899296353190058),(110,195719647174733),(111,990910679572709445),(112,6004321182254296117118603859664921),(113,120),(115,132506655039689),(116,2105568),(118,6490648401057290810181119744770088),(120,960747859536672919386600079385),(122,1013427027637010588),(123,873802793596797090),(124,123707340431513),(125,999920077112557658),(127,20106865591191888962332085207030882334),(130,10846928737761728200743),(131,1035923583082487973),(132,58492846981491014014623998940031426569),(134,131953879056552),(135,1801456345233416210),(137,7870307809692352212156013556760600),(138,195720250761257),(141,881441418632772081399902830620),(143,64382089120556377554755732),(145,72846562137747238805676198),(146,113813212455002),(148,1531994),(150,196828286730310),(151,8302034749398321799328),(152,8892371093803075444872),(154,376),(155,7647196363475697462658925169328169),(157,96725281694004395597168672),(158,56221839838157630692679816),(160,98967321673826),(163,16108044324),(164,1058472921126215863),(165,737338),(167,487343502165927159552270243062110866407454),(168,123709890928730),(169,15101321306),(170,1013427026294808729),(172,886425215988238694273815691294),(173,15704997979),(174,1333126515751460872),(176,1531333830576349204),(177,100617462079641),(178,54500619694765224065958981640206401561),(179,132506654941337),(180,901323111426985706756959281196),(181,13134464626585258762265),(182,841892318466789945902549606425),(183,72846340749793457857699976),(184,213862192758814),(185,216059135631419),(188,127007083274393),(189,60154828184284701755802040436548517918),(191,127008694247631),(192,1058459173606678686),(193,1058448727910678691),(194,8781713157805254959274),(196,215511460487230),(199,118790096345335697382801426),(201,1531273906789720093),(202,1333099027826548774),(203,8560329705421890928793),(205,128656552321223),(206,14564368480),(207,8892371088304913178782),(208,6912663599),(209,8892375605650046779545),(210,15771279443),(212,96725281694003295951323168),(214,1342104577746755623),(217,24025817135),(219,170427993702447),(220,107605171330660042675683368),(221,191869879681052),(222,1477241156621951049),(223,186923084324941),(224,1085495069048758430),(225,960752695830319238709216788508),(226,126034132639514591737970741),(227,8892402627246200119465),(228,123709555261530),(229,1071983720008327337),(230,123707340300378),(232,767556678191054124931317383198),(236,33852800861986789043535902),(237,72846340749790159054356616),(238,181974409265182),(239,15385129551858254651420),(240,1396234638116479031),(241,4464594001031323885609),(247,881506399207287165550491770914),(248,777519442954066022663316742190),(249,15385129555157595103285),(252,12545173132139743846429),(253,13135522991192408432672),(255,13135522991192408571949),(258,6490648394709065090046575006449692),(259,1441205211233738781),(260,104465887043737),(262,1486240109874995269),(281,25692477869176789232009237),(285,12483739711),(289,123709957791897),(292,1044962122244227267),(297,13134590733973505613865),(313,6912696367),(316,170427993702431),(320,131957167390888),(327,1085496718316200105),(329,1878060422268362788),(336,129660910084843282132140099),(338,13909308955671109672985),(341,195717969240100),(343,14499451614501533876242),(345,544985588395778121),(348,13134626769917887266893),(349,70126220906305177406480579),(355,72846377827951733141864608),(356,841827035144198526891679121442),(367,1441185969578876976),(374,15385025956970049716260),(376,7221379717263090432829185858117660),(377,127008559644823),(380,8781713157804114108586),(382,1044962121640165574),(389,1040440927611838622),(392,196819494387791),(403,831994842449487004186045874184),(411,1878047779428147236),(412,959367338091905177),(413,123708951306390),(414,15033630753),(417,1387155418031357971),(421,235231277369251942769885536290),(422,1477242805352472646),(423,1657386792662081613),(433,901167),(438,218259165700130),(443,12544222866021097578525),(448,127007083274403),(459,925743),(462,130857387450534),(478,1603450799718309933),(479,1751961284318208030),(480,229253879078947),(490,16107036775),(499,130857454854339),(504,13135468945794836873261),(514,3542202753600092225566),(521,745503),(524,170427993727007),(529,12986944728738600452121),(535,21475328031),(536,16107659373),(537,1612345298024710191),(539,123709555138719),(542,175929175818285),(548,544994385696800818),(549,1612349146650714147),(550,1387168615258095669),(566,1532010),(585,199019188805706),(587,1058473471284469929),(588,1396149973036736534),(592,1657386792662163501),(598,132507057873052),(599,3416427),(604,7584047183),(611,4132548110150694977566),(614,132507192058014),(615,131407411994782),(618,195720250826797),(625,1657386792527724585),(662,1603340847549161545),(663,216058464321554),(664,26374594578),(665,218257487577106),(667,224855362748446),(668,544986138151632969),(672,3547457),(676,3252489),(677,213310356422684),(678,216059135492124),(679,217708402933788),(680,220457316237342),(683,213860246470686),(685,217708537167902),(690,3219733),(694,3252503),(699,3514649),(704,83419460600080225227939858),(708,3252519),(712,3481897),(715,3219755),(721,3416373),(724,13134464626585258762260),(731,3416379),(732,2580789),(734,3416411),(740,6510305339),(741,229254751731762),(742,3219787),(749,3481929),(752,3219821),(761,1040432131384615062),(765,11363577188362450542617),(767,1441205211099521049),(771,3514721),(774,66528037658660),(775,4464553468634677567541),(779,66527836299302),(782,3481959),(789,4132561623149539852316),(794,3481969),(795,1071984270166532259),(797,6308716599),(804,3449209),(805,196819762864166),(822,1491007),(826,1523775),(829,544982289659494429),(832,846777347407683748),(848,544982289659535380),(850,66527030820914),(851,215509513912350),(852,2877989338365145890834),(853,127008694321353),(854,7382458423),(855,3383607),(856,4464575970688150986793),(857,3136257270044453732370),(865,4464494904794943995929),(866,66527030706212),(867,1630363545428901930),(870,1630365194897940522),(874,1603335349118509092),(880,127007888842902),(883,195719982514212),(884,544989436686442532),(885,7584145470),(887,3416405),(894,14496292887),(895,6510305342),(900,647230),(902,544988887333380121),(905,3416421),(911,113262516822174),(912,1585320401323122720),(915,1085498367583641769),(917,196819494158374),(918,196819964190790),(926,770103),(928,13422469189),(930,901175),(934,544982289659494420),(937,117111277412505),(938,13135613054937746448420),(943,544986138151632916),(951,7181492279),(953,11807303349947760787501),(956,11806425167262346715161),(957,195720653922372),(960,195720251088973),(963,170428262178838),(966,170427993727014),(968,196819762864198),(970,7584178270),(971,901179),(972,7584178235),(978,1603343596931948585),(979,544964695325745172),(981,1387141674136051732),(982,770107),(987,11363577184513824161817),(990,1603340847884443689),(992,1387141674270367780),(997,7181492318),(999,1531274456545697812),(1002,7584178238),(1003,128656686538949),(1005,170428262178854),(1006,15705358447),(1007,1040435979809480854),(1009,1040435979876753577),(1011,14496415815),(1013,7382769755),(1014,58830785093723),(1015,130857387499689),(1016,14899937351),(1017,6510043167),(1020,122059281064089),(1021,1531277205324841037),(1022,6287821823397080312320553704947730),(1023,1878054926186668085),(1025,2878034383708946268188),(1028,104465954168985),(1029,31132717844412317951049746),(1031,122060086370457),(1040,213860716535842),(1041,1769967986112372780),(1042,62129588101175),(1044,130857387499686),(1045,1603340845535633449),(1046,1387155418031472669),(1053,1333126515751460900),(1054,127006949097630),(1059,216059739791394),(1060,6896781920934154162611299482402841),(1061,132507124949193),(1062,1261054626854281224),(1064,7969822202789545279624),(1067,777511577262185825678112555031),(1073,1585320401457225760),(1076,117110270533703),(1079,7583785007),(1086,1342130966160039973),(1093,1387141674135920659),(1094,1765463285496799278),(1095,28714792440736857998065692),(1097,1468216364308684869),(1099,229253677752355),(1100,1387163115082653732),(1109,195720318345284),(1113,26106159122),(1114,544994935116832809),(1115,132506923622601),(1116,169328347856941),(1119,66527634800690),(1121,213862461562910),(1123,432395046411943966),(1125,117111143178393),(1127,1878054926387961875),(1129,13135468926553383272468),(1132,7181492286),(1134,6107414559),(1136,169328347815956),(1137,169328347734036),(1150,843823),(1151,6510305335),(1155,794655),(1158,175929175679008),(1161,841856053016797535326412906564),(1164,100617462005913),(1172,70126220762172394527023240),(1173,106663500832919),(1176,123709890928812),(1179,72846562344937562890952873),(1182,8523395661787611512982),(1183,1040435979809628329),(1195,195729177788484),(1197,102265185853589),(1199,16108044397),(1205,918837140468826260)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2438096,get4 s2438096 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2438096 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x82e08c82570f81 0x1114119809b0401 0x1bbc0df88b9112e 0x13cc27e86470b46) (w 0x1bbc0c981de8137 0x1a9c03b802a8327 0x2ec012402b8ad6 0x62c11f834a804b)) (q (w 0x1b3445f8101035e 0x1dec24987d50f2a 0x1203bc4b50c1a 0x18ec356827107f2) (w 0x127c26a80be800b 0x246205fc6470e26 0x1012083c163020e 0x11220b1c55b06da))) (q (q (w 0x12fc28e418b86ce 0xddc0ef41bf87fa 0xf040f787fe83bf 0x13fc32387130b46) (w 0x58409441ef8886 0x7bc32386830dde 0x1a6c32d805909fa 0x5ac33142018076)) (q (w 0x191c389865b0d0a 0xec100828f09fe 0x1aaa0b5c66b0d0e 0x942fd420182a6) (w 0x168c3c084d50f9e 0x13f432387130dde 0xd9c0a986ab0d0a 0x196c0f280590d4a)))) (q (q (q (w 0x105c33b869b017a 0x30a012c66b02d6 0x13f432386ef02c2 0x19ac45b865b00b2) (w 0x960718687004a 0x198c0f781e30295 0x5ae0a983928297 0x1fc33b804b0c1e)) (q (w 0x2f40a584790012 0x9433583a70d36 0xc640cc82328097 0x1b543aa82ab1132) (w 0x198c06c85a91056 0x125c31b819680ff 0x1fa0a5c4c908f2 0x1c4c34287410782))) (q (q (w 0x191c03fc5a30dde 0x59c025814b09fe 0x38c343866b004a 0xb2c0c981c8804b) (w 0x1874323812d0d36 0x12aa025c5010c9a 0x41445a87ab0332 0x173c449872b0866)) (q (w 0x22c29786290b0e 0xae41bc81eb0562 0x1c4c22080590d4a 0x191c1e085a30dde) (w 0x694280864d0c3a 0xb9c188804b091e 0x187422082110746 0x196c34a85010c9a))))) (q (q (q (q (w 0x3741bd404b89b6 0x54049854f0d66 0x45c08c85330a8a 0x15dc1b480c71042) (w 0x1bbc2d183c1119e 0x193c35282ed0e26 0x110427d81e50c8e 0x196c34a867700b2)) (q (w 0x19ac012804b05ce 0x198c06c814e802b 0x564053404b8882 0x1660f2804b02ae) (w 0x19dc041841302d5 0xc441dd81e500b2 0x106401540598882 0x211c0a987f90cee))) (q (q (w 0x1642e5836706d6 0xf0430e86af0622 0x191c32686450e26 0x1a54220808d09f6) (w 0x56012866b002a 0xc9c05d86c30021 0x842a285e70592 0x176c27a82f11042)) (q (w 0x46438986ef038a 0x191c32681170222 0x1a5422084f90dd2 0x105c26d86850e82) (w 0x1a1c012866b002a 0x77c34d401181c6 0x13f432386ef0d1a 0x8ca00ac8b709ea)))) (q (q (q (w 0x1fec45981130322 0xcdc1a1805b088a 0x1e9c0fe82ed0f6e 0x1a3433180d90782) (w 0x168c32685910dde 0x196a012c4fd0c8e 0x940ab81791092 0x19ac173868d002a)) (q (w 0x15dc32385a30dde 0x5600884fd0c9e 0x1a3447e89070061 0x191c2d186ef0d2a) (w 0x44335801509fa 0x22e411940158d0e 0x1fec0e284f3088a 0x7e41e082f10d42))) (q (q (w 0x1c4c34287410d1a 0x176c32385a30dde 0x5433584fd0c9a 0x4607186870022) (w 0x1fa00ac799017d 0x5b432d81490012 0x191c34e85a30dde 0x14a012c01109f6)) (q (w 0x21429682f10136 0x105c01281490d0a 0xef432685db0dde 0x1a6c32387130b46) (w 0x4434e84fb002a 0x162c1298138802b 0x20b42ab802f0a96 0x7943c684190e12)))))) (q (q (q (q (q (w 0xe5c00a86770cda 0x168c1e086af077a 0x13ec32386450e26 0x19ac22e80110d3a) (w 0x2640ab804a802b 0x9ac137840501fe 0x147c22088fd0622 0x1a7434a851d0c2e)) (q (w 0x193430e83c10066 0x19ac27d86470e26 0x1a1c0088417002a 0x1a740f9866a802b) (w 0x5409a86470d1a 0x4607186870022 0x56138827903a1 0x96370892b0999))) (q (q (w 0x80a015c1bb07d5 0xac018c0b90176 0x230c1b180268057 0x12e209862b0a96) (w 0xa6413684010d51 0x7a4036828d079e 0xfc05680b109ea 0x11343d581fd08ae)) (q (w 0x1c4c015804b04b2 0x150432385bd0b46 0xae27d84130ca2 0x14ca01fc4a508d9) (w 0x2841e8857d007a 0x234c2788447088a 0xc5c18c830d08ae 0xc4390403d8042)))) (q (q (q (w 0xfc025802b01e6 0x168c2de8607007a 0x191c327823d0e26 0x198c06c84fb0196) (w 0xae335801106e2 0x50405e85150195 0x1162015c02b0cd6 0x24c444c804d01be)) (q (w 0xc60c3811911c2 0x166c14780270d35 0xa340d4866d04da 0x55c0258259016a) (w 0x9e32885410d3a 0x82c34d828f0ced 0x940e5403d894a 0xebc1af82bb0702))) (q (q (w 0xc64013402588f2 0x12cc3938676804f 0xbaa01fc51d0e7a 0x15402583170626) (w 0xe4c165865b00e2 0xfc1fc83910346 0xf40ce80250d0a 0x193c2d185db0aee)) (q (w 0x11e427d86470c9a 0x196a029c4170d3a 0x19b421187e30456 0x1bfc1a3802704c6) (w 0x168c30384e9007a 0x1fac323864f0966 0x127434e847909f6 0x14c074868d07f6))))) (q (q (q (q (w 0x9e015866b0022 0x168c38982570061 0xdc04486768063 0x1a0a01ec1a700de) (w 0x93409f80bd0306 0x222c01c85cb0216 0x63c0f5836f009e 0x154018803d0d4e)) (q (w 0x68c1c9865b00e2 0x92401f83f90802 0x1c4c23c839b02fe 0x3da018c4130b46) (w 0x12cc0a283e70c6e 0x1bfc3f5867704c6 0x11e4018868d11fe 0x191432786af0aee))) (q (q (w 0x9c27d869d0c8e 0x9e015866b0022 0x9c33581290195 0x1dcc2dc809c8057) (w 0x166c0eb801f0046 0x10bc14681ab077e 0x1eb4384806505be 0x19d40f3824d0f2e)) (q (w 0x9c33581290d06 0x4da011c02b02ae 0x14c405584f503ca 0x15242c48013009e) (w 0x156c0af85570d4e 0x3641cb81d50826 0xb9c335845d0cc6 0x164432385a30972)))) (q (q (q (w 0x4e01184fb0c9a 0xbf2013c0a30f29 0x441d7817f05ba 0x11b2009c01308fe) (w 0x19ac331810d0f4a 0x136c27d86470e26 0xf2403b402b8046 0x1c4c34d84930f2a)) (q (w 0x1482018c647095e 0xe6357827103c2 0x1e4165834d0a99 0x10dc32d84cf08e6) (w 0xf633b81450012 0x9ac39e86fd0931 0x1a9c2b6819d007a 0xef41cb84130ab6))) (q (q (w 0x44342802b0062 0x1c4c25c84170cd6 0x19342ed86470b46 0x193c2bb86450d5e) (w 0x4e011801309f6 0x1a12015c4db0501 0x1a6c01587ef01a2 0x29425d86350c0e)) (q (w 0xfec326864f0966 0x1a3427d87eb0972 0x4e009802309b6 0xae341867503e1) (w 0xcb410680d703b9 0x124c3ca87d5035e 0x136c34d8957006a 0x1c4c25780c30063))))))) (q (q (q (q (q (q (w 0x4c01ec4fb0c8e 0x145401840138046 0xfe40ce83908047 0x1f74096851d0596) (w 0xc627d864d0c3a 0xbc2cc85150055 0x16dc2d1866b0826 0x123c22083110366)) (q (w 0x193430e86470186 0x105c008803109f6 0x192a015c0130d2a 0x1a6c3ee87ed0152) (w 0x156c2c485370bca 0xa82018c6950622 0xabc3a9830d0596 0x7ac0458677031e))) (q (q (w 0x153438985cb03ca 0x19dc4348050807f 0x147c0228498809f 0x1043d3804f04d6) (w 0x191c1b8803f09ea 0x15942ad86af0c9e 0x6cc22083110d4e 0x13ec322864d0c3a)) (q (w 0x17c471403f8cb6 0x374152803f0002 0x168c38983710a9a 0x241c35385650c8e) (w 0x18740d984410622 0x2432000c4fb0c9a 0x238414981eb0b02 0x412b811907e2)))) (q (q (q (w 0x191c2d1871306e2 0x1a9c2b286510a82 0x6cc2208311120e 0x627d864d0c3a) (w 0x12ac04582970f21 0x45c3de86e703fa 0x8412c80f30352 0x191c2d18713003e)) (q (w 0x17842ad86510a82 0x241c2ab859b0d4e 0x18740d984410622 0x1a3400084fb0c9a) (w 0xac008866b09b6 0x196a000c0130d2a 0x96440781050ef2 0xfe4336826b01fe))) (q (q (w 0xd3c28f84610386 0x16241ea869d0a3a 0x6cc48385570ab6 0x1a3400884410622) (w 0x193430e86350cd6 0xac27d86510a82 0x38c00986950002 0x460a181da8003)) (q (w 0x4e044827d043d 0x2010c27511b9 0x41c19c402b83ee 0x34c018403f8002) (w 0x191c257821102ae 0x13ec3f9864d0c3a 0x37415240418d06 0xfc32d85ff02e6))))) (q (q (q (q (w 0x6cc3f986a70082 0x1c4c30e85410622 0x13ec323864d0ca2 0x1a54341868d0882) (w 0x2bc43e86c48083 0x1cc2cc857f0182 0x1e1c01785510086 0x1c2446c87f30fb6)) (q (w 0x16dc35786ff0a3e 0x68427d86470c8a 0x19dc11d844103da 0x10434a86830d1a) (w 0x1f5c092819a8083 0x7244ad80fb0186 0xb2021c153086e 0x4090811d1262))) (q (q (w 0xa2c0c381d8805b 0x19d4130842f0dd6 0xb40ab86810496 0x19442a0839b00d6) (w 0x1104188868304e6 0x427d864d0c3a 0x172c0998162805b 0x7b431d87db04f2)) (q (w 0x9cc188802d0cee 0x1934322861d0d5e 0x1a0c20b84fb0c8e 0xb602086950882) (w 0x5441c380430705 0x1f9c39640438736 0x193430e86950066 0x4bc0be82f88067)))) (q (q (q (w 0x594342404581ea 0x202c14a8087008a 0x4ac1b685cb03ea 0xe4c25682cb08c6) (w 0xfe425987dd0722 0x136c07e87ad0f2e 0xc44010855b0066 0x19342ed861d0366)) (q (w 0x1ac20b84fb0c8e 0xe6c21b86950882 0xfc02180010cb6 0x1ac2019c6630d06) (w 0x198c01986770476 0x10401686950d06 0x2c3128168805b 0x1bbc343843d0186))) (q (q (w 0x9cc32885410c8e 0x1e5c3ee88d90dd6 0x202005c69509f6 0xac406183670042) (w 0x1e5c3ee800b1156 0x187413983110cea 0x191c32686450e26 0xb4343868309f6)) (q (w 0x1012005c6950882 0x18ec0db870904f2 0xb613881ed0d5e 0x1a1a019c33b0e3d) (w 0x24dc01b403f8316 0x18403d4041899a 0x24a409882d70082 0xeec1188017014e)))))) (q (q (q (q (q (w 0x106000835f08ee 0x5bc18083250961 0xd7c1dd8231002e 0x133c00c40178002) (w 0x6637081490112 0x36a00ac1ed0029 0xb840068181030a 0x1ac21b84ad033e)) (q (w 0x4264839b02fe 0x152c4018170808b 0xb60168676809f 0x2c3cb84b31095) (w 0x1d402740518d06 0x30c34d80bd03fe 0x1a341fd8907040e 0xb2027c7090f5a))) (q (q (w 0x1a0c27d86450086 0x1140ad4043882e 0x10c1cd80390cee 0x1c4c33a800b009e) (w 0x191432885410c8e 0x1a0c028868509f6 0x106c11389128073 0xa44085865b0496)) (q (w 0x73c41d80c50516 0x123c14784c70cc6 0x1eb43cb84db08ba 0x1532021c001120e) (w 0x2f40c4878103fe 0x1433b80430d36 0x1c4c3468907040e 0x19342c886470dde)))) (q (q (q (w 0x1a1c27d86510a82 0x33c0ae88c6800b 0x39441e4043801e 0x71c49f85f30022) (w 0x10c3318479044a 0x1a140e6865b0036 0x164400084170966 0x1e5c32785770c9a)) (q (w 0x1d0400284fb0f5a 0x19d402880390d0e 0x1914016800b0d06 0x1d04002841709f6) (w 0x19d402880390d0e 0x14b2002c00b0d06 0x198c0ca84f30096 0x6c4393828b048e))) (q (q (w 0xf1c33b81b50356 0x14e433d8015098e 0xacc01083670166 0xe43438741000a) (w 0x15043cb87ad0966 0x1c4c2db85910d5e 0x191c32686450ca2 0x19d4028868509f6)) (q (w 0x136c341800b08ba 0x1401e869c800b 0x9c00c869a8023 0x2c00880050d3a) (w 0x1f5411f85ca802b 0x1a7434d80bd006a 0x5243464019895e 0x1a1c1b380190b92))))) (q (q (q (q (w 0x191c341800b002a 0x56008800509f6 0x1f6c25981271051 0x1abc00a86770d5a) (w 0x1a0c00584fb0c8a 0x6c09e8086802b 0x5142f98009073a 0x382004c001044a)) (q (w 0x90c331865b03aa 0x1a3425983f90012 0x162c2e487970f5a 0x4425c8021005e) (w 0x1644005845d0422 0x1a1427d886f0c9a 0x1a0c002869d002a 0x63400f88568013))) (q (q (w 0x7b4057810302ee 0xdb408182468023 0x166400880970796 0xbc2ad857f0b16) (w 0x9e438484b30aa2 0x18ec35687db0f0e 0x19dc11d81ed104a 0x16dc357886f0012)) (q (w 0x2c27d86470c8a 0x1434e80150d06 0x260488000800b 0x98c29083f91279) (w 0x10425680168017 0x46000847900ce 0x12400ac1290009 0x145400240178d0a)))) (q (q (q (w 0x4433680628033 0x19b2008c00100fa 0x1a3437f82630412 0x11b200dc001002a) (w 0x46002801b0022 0x1c24003811b0ff9 0x3e433686770a3e 0x191438986af0826)) (q (w 0x19ec3a684f90c8e 0x4434287410a72 0x6c0aa868706ce 0x40468157002a) (w 0x20c00980328023 0x411389191012 0x89c08f401f800a 0x4a2010c00100d2))) (q (q (w 0x1a34010866d0dfe 0x2142010c011000a 0x115a013c001044e 0x25ac0858515017a) (w 0xe1c46583f30552 0x1403480210766 0x427d86470e26 0x1544467810e8043)) (q (w 0x1a5447e8441008e 0x1c2400a841302ce 0x6c00f866d0cee 0x198c27d8647011a) (w 0x6e01086870022 0x58402683a7004d 0x17200fc687002a 0x58433d8007013e)))))))) (q (q (q (q (q (q (w 0x147c00a841306ce 0x7c33686770e12 0x6c00e8741002e 0x1bbc35780210d0e) (w 0x4427d86470c8a 0x2003c02b011a 0x24640004011844e 0x6e49f8000802f)) (q (w 0x200ec06b0001 0xac1024001801a 0x20c009800a801b 0x4400280171012) (w 0x1400384308017 0x1bac00586948027 0x4434e880904c6 0x1c4c011400b800e))) (q (q (w 0x13ec32384af0d3a 0x25a008c005000e 0x16142c586ab0372 0xfe434a84b303a6) (w 0x147c064802f0d1a 0x23fc39e84b90dd6 0x2343368413072e 0x1c4c32486770d3a)) (q (w 0x13ec32286af0c8e 0x4c0ab80070016 0x44004868706ce 0x33420e84048013) (w 0x19b41cb873d0522 0x23fc06440118cee 0x4433b866d072e 0x1c34e81d5011a)))) (q (q (q (w 0x4c04a84e30656 0x18d42a080090cc6 0x13ec32686510c92 0x1e00580070d3a) (w 0x9ec00082f30fbd 0x3f4170830b058e 0x10dc0cf81c1006e 0x740bf8007000a)) (q (w 0x1fc409640098736 0x19341fc861d033a 0x1f7427d851d0fd6 0x19b2005c019002a) (w 0x2008c2630036 0x12cc1f380250c6e 0x1bfc28f819d0d1a 0x3c2000c4790022))) (q (q (w 0x2dc1fd88631186 0x193c303868d067a 0x1c32d84fb0826 0x53413d81228027) (w 0x2426680371262 0xe6c00280e7086e 0xb2c0b2400982fe 0x1a1426083f90722)) (q (w 0x39c3a2873d0e12 0xe6c00486770cda 0x104c32685db09b6 0x198c08a8013082e) (w 0x191c389800b0002 0x54003865b09f6 0x252000c0190d36 0x257c05287d50022))))) (q (q (q (q (w 0x193431a80190d36 0x2c000869d09f6 0x26080834a8003 0x5d2005c3e30ebd) (w 0x5ec2cc85d30006 0x1dbc01785370062 0x8f434a87dd0366 0x193430e84af000a)) (q (w 0x1a340df89070e1a 0x191c389833d03f6 0x1a1c27f86510a82 0x2f4003865b0002) (w 0x3b2001c0190d36 0x4428f85210982 0x424426401382ae 0x1a9c2f3854b1046))) (q (q (w 0x7ec00986630aae 0xcf40018907037e 0x193c30385770d1a 0x1e0405e86510a82) (w 0x1a6c01486470e26 0x1c32d84ff0032 0x2a2001c0010d0e 0x191c2578105007e)) (q (w 0x17343b7864b0fba 0xbc2c5812d111a 0xa43e588d901ae 0x187434a83110d36) (w 0x13fc00c80bd0c9a 0xf143af40138002 0x211c02b817b0d8e 0x454225888f035a)))) (q (q (q (w 0x223406b85970026 0x192c18887cb11b2 0x8f434a812d0fba 0x193430e84af000a) (w 0x191c3898781017a 0x13fc00c869b0052 0x434380070cb6 0x354047800c8027)) (q (w 0x3bc09d400d81d6 0x342ab859b0a96 0x44384852103fe 0x15dc002823d02ae) (w 0x2f432885410c9e 0xa432387130f02 0x196c27f80190d36 0x4c0008687000e))) (q (q (w 0x461008684801b 0x9bc28f85210086 0x15dc32685910826 0x1c32d84ff0c9e) (w 0x198c00184170026 0x3c0084015801a 0x13fc3278577109a 0x4c00086870cb6)) (q (w 0x136c00686630006 0xec342400f800e 0x155c28f81bd0cda 0xa432685db1186) (w 0x1a1c27f80190d36 0x5400180130002 0xd9c005400389b6 0xc2a58057001e)))))) (q (q (w 0x136c0068663022a 0x1c4c00c869b0f02 0x1c32d84ff0c8e 0x22000c0010d0e) (w 0xd424987950942 0x1a740a380a512ae 0x6434d80290002 0x193438984af0c6a)) (w 0x1411e84ff0c8e 0x1c6 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h44 h50 h52 h58 h59 h61 h62 h63 h64 h107 h114 h125 h126 h191
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3935 u62 62) u126 126)
  have u66 := (R (R Z3936 u62 62) u126 126)
  have u3 := (R (R Z3975 u62 62) u126 126)
  have u67 := (R (R Z3976 u62 62) u126 126)
  have u8 := (R (R Z4011 u62 62) u126 126)
  have u72 := (R (R Z4012 u62 62) u126 126)
  have good : Claims4 f s2438096 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z1293 u28 28) u58 58),(R u63 Z2396 63),Z3759⟩,⟨(R u107 Z507 107),(R (R Z1583 u96 96) u127 127),Z2690,Z4087⟩,⟨(R u1 Z798 1),Z1851,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R u1 Z798 1)⟩,⟨Z1043,Z2161,Z3472,Z1043⟩⟩,⟨⟨(R u6 Z262 6),(R (R Z1372 u89 89) u123 123),(R (R Z2458 u44 44) u64 64),Z3803⟩,⟨(R Z601 u5 5),Z1661,Z2757,(R Z601 u5 5)⟩,⟨Z882,(R u70 Z1946 70),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z882⟩,⟨(R u70 Z1100 70),(R u107 Z2253 107),Z3563,(R u70 Z1100 70)⟩⟩,⟨⟨(R u1 Z377 1),(R Z1450 u61 61),(R u57 (R u50 Z2490 50) 57),Z3840⟩,⟨(R u70 Z667 70),(R Z1741 u66 66),(R u63 Z2821 63),(R u70 Z667 70)⟩,⟨Z929,(R u71 Z2003 71),Z3339,Z929⟩,⟨(R u71 Z1148 71),Z2275,Z3613,(R u71 Z1148 71)⟩⟩,⟨⟨Z450,(R (R Z1531 u96 96) u126 126),(R (R Z2616 u52 52) u59 59),Z4044⟩,⟨(R u71 Z723 71),(R u107 Z1786 107),(R (R Z2884 u52 52) u64 64),(R u71 Z723 71)⟩,⟨Z981,(R Z2059 u72 72),Z3390,Z981⟩,⟨(R (R Z1213 u72 72) u96 96),Z2334,Z3663,(R (R Z1213 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1318 u89 89) u122 122),Z2410,Z3763⟩,⟨(R u107 Z519 107),(R u32 (R Z1608 u28 28) 32),(R Z2696 u114 114),(R (R Z4138 u62 62) u126 126)⟩,⟨(R (R Z840 u89 89) u113 113),(R Z1901 u69 69),(R (R Z3099 u122 122) u123 123),(R (R Z840 u89 89) u113 113)⟩,⟨(R u6 Z1060 6),(R (R Z2167 u105 105) u122 122),Z3501,(R u6 Z1060 6)⟩⟩,⟨⟨(R u70 Z278 70),Z1405,Z2464,Z3813⟩,⟨(R Z628 u69 69),Z1693,(R u50 Z2766 50),(R Z628 u69 69)⟩,⟨Z900,(R u7 Z1967 7),(R (R (R Z3314 u96 96) u126 126) u127 127),Z900⟩,⟨(R u7 Z1118 7),(R u107 Z2257 107),Z3569,(R u7 Z1118 7)⟩⟩,⟨⟨(R u65 Z399 65),(R Z1475 u89 89),(R u57 Z2499 57),Z3860⟩,⟨(R u70 Z677 70),(R (R Z1745 u66 66) u114 114),Z2833,(R u70 Z677 70)⟩,⟨Z937,Z2016,Z3353,Z937⟩,⟨(R u71 Z1156 71),Z2287,Z3619,(R u71 Z1156 71)⟩⟩,⟨⟨Z463,(R u63 (R u32 Z1538 32) 63),Z2630,Z4059⟩,⟨(R u71 Z732 71),Z1803,Z2906,(R u71 Z732 71)⟩,⟨Z998,(R u57 Z2072 57),Z3422,Z998⟩,⟨(R u57 Z1225 57),(R Z2353 u62 62),Z3696,(R u57 Z1225 57)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z1322,(R u107 Z2419 107),Z3780⟩,⟨(R (R Z552 u28 28) u44 44),(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2713,Z4154⟩,⟨(R u50 Z854 50),(R u6 Z1920 6),(R Z3103 u123 123),(R u50 Z854 50)⟩,⟨(R u6 Z1071 6),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3512,(R u6 Z1071 6)⟩⟩,⟨⟨(R u71 Z311 71),Z1415,Z2471,Z3827⟩,⟨(R u6 Z644 6),(R u50 Z1701 50),(R (R Z2804 u114 114) u126 126),(R u6 Z644 6)⟩,⟨Z907,(R u7 Z1977 7),Z3320,Z907⟩,⟨(R u7 Z1126 7),Z2261,Z3575,(R u7 Z1126 7)⟩⟩,⟨⟨Z425,(R u32 Z1484 32),(R u50 Z2560 50),Z3864⟩,⟨(R u7 Z697 7),(R (R Z1768 u3 3) u43 43),Z2845,(R u7 Z697 7)⟩,⟨(R Z947 u67 67),Z2028,Z3376,(R Z947 u67 67)⟩,⟨(R u32 Z1172 32),(R Z2301 u61 61),Z3645,(R u32 Z1172 32)⟩⟩,⟨⟨Z474,(R u63 Z1547 63),(R (R Z2644 u113 113) u123 123),Z4072⟩,⟨Z752,(R (R Z1825 u44 44) u52 52),(R u57 Z2926 57),Z752⟩,⟨Z1013,Z2117,Z3433,Z1013⟩,⟨(R u57 Z1232 57),Z2362,Z3712,(R u57 Z1232 57)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z1347 u28 28) u59 59),Z2437,Z3786⟩,⟨Z575,(R u1 Z1647 1),(R Z2726 u61 61),Z4159⟩,⟨(R u50 Z863 50),(R u6 Z1925 6),(R (R (R u125 Z3155 125) u126 126) u127 127),(R u50 Z863 50)⟩,⟨(R u6 Z1077 6),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3524,(R u6 Z1077 6)⟩⟩,⟨⟨Z368,(R Z1422 u96 96),Z2484,Z3833⟩,⟨(R u6 Z651 6),(R u50 Z1710 50),(R u63 Z2814 63),(R u6 Z651 6)⟩,⟨(R Z921 u3 3),(R u71 Z1993 71),Z3331,(R Z921 u3 3)⟩,⟨(R u71 Z1139 71),Z2266,Z3593,(R u71 Z1139 71)⟩⟩,⟨⟨Z437,(R u32 Z1493 32),(R (R u50 Z2566 50) u58 58),Z3881⟩,⟨(R u71 Z714 71),(R u107 Z1777 107),(R Z2857 u127 127),(R u71 Z714 71)⟩,⟨(R (R Z973 u28 28) u52 52),Z2043,Z3384,(R (R Z973 u28 28) u52 52)⟩,⟨Z1193,Z2329,Z3654,Z1193⟩⟩,⟨⟨(R (R Z500 u3 3) u43 43),(R u63 Z1553 63),Z2680,Z4082⟩,⟨Z772,Z1846,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z772⟩,⟨Z1032,(R (R Z2141 u44 44) u58 58),Z3439,Z1032⟩,⟨Z1274,Z2382,Z3746,Z1274⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z1295 u28 28) u58 58),(R u63 Z2398 63),Z3760⟩,⟨(R u107 Z510 107),(R (R Z1584 u96 96) u127 127),Z2691,(R (R Z4088 u62 62) u126 126)⟩,⟨(R u1 Z804 1),(R Z1874 u5 5),Z3095,(R u1 Z804 1)⟩,⟨Z1048,(R (R Z2164 u105 105) u122 122),Z3491,Z1048⟩⟩,⟨⟨(R u6 Z263 6),(R (R Z1374 u89 89) u123 123),(R Z2459 u64 64),Z3809⟩,⟨(R Z602 u5 5),(R u65 Z1670 65),(R u50 Z2759 50),(R Z602 u5 5)⟩,⟨(R (R Z894 u66 66) u114 114),(R u70 Z1949 70),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R (R Z894 u66 66) u114 114)⟩,⟨(R u70 Z1102 70),(R u107 Z2254 107),Z3564,(R u70 Z1102 70)⟩⟩,⟨⟨(R u1 Z379 1),(R Z1451 u61 61),(R u57 (R u50 Z2493 50) 57),Z3854⟩,⟨(R u70 Z670 70),(R (R Z1742 u66 66) u114 114),(R u63 Z2823 63),(R u70 Z670 70)⟩,⟨Z931,(R u71 Z2004 71),Z3341,Z931⟩,⟨(R u71 Z1152 71),Z2276,Z3614,(R u71 Z1152 71)⟩⟩,⟨⟨Z454,Z1534,(R (R Z2618 u52 52) u59 59),(R (R Z4046 u62 62) u126 126)⟩,⟨(R u71 Z726 71),(R u107 Z1789 107),(R (R Z2885 u52 52) u64 64),(R u71 Z726 71)⟩,⟨Z986,(R Z2060 u72 72),Z3412,Z986⟩,⟨(R (R Z1215 u72 72) u96 96),Z2336,Z3668,(R (R Z1215 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1319 u89 89) u122 122),Z2412,Z3775⟩,⟨(R Z521 u67 67),(R (R u32 (R Z1609 u28 28) 32) u64 64),(R Z2697 u114 114),Z4141⟩,⟨Z845,(R u6 Z1912 6),(R (R Z3100 u122 122) u123 123),Z845⟩,⟨(R u6 Z1063 6),(R (R Z2168 u105 105) u122 122),Z3505,(R u6 Z1063 6)⟩⟩,⟨⟨(R u70 Z279 70),Z1409,Z2466,Z3817⟩,⟨(R u6 Z635 6),(R u50 Z1696 50),(R Z2777 u62 62),(R u6 Z635 6)⟩,⟨Z902,(R u7 Z1968 7),Z3317,Z902⟩,⟨(R u7 Z1120 7),(R u107 Z2258 107),Z3570,(R u7 Z1120 7)⟩⟩,⟨⟨(R u65 Z405 65),Z1481,(R u57 Z2503 57),Z3861⟩,⟨(R u70 Z679 70),Z1746,Z2838,(R u70 Z679 70)⟩,⟨Z939,Z2022,Z3372,Z939⟩,⟨Z1158,Z2289,Z3620,Z1158⟩⟩,⟨⟨Z466,(R u63 (R u32 Z1541 32) 63),(R (R Z2641 u113 113) u123 123),(R (R Z4061 u62 62) u126 126)⟩,⟨(R u32 Z745 32),(R (R Z1820 u44 44) u52 52),Z2907,(R u32 Z745 32)⟩,⟨Z1001,(R u57 Z2074 57),Z3424,Z1001⟩,⟨(R u57 Z1226 57),(R Z2355 u62 62),Z3707,(R u57 Z1226 57)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R (R Z1344 u28 28) u59 59),(R u107 Z2421 107),Z3782⟩,⟨(R (R Z553 u28 28) u44 44),(R (R u32 (R Z1613 u28 28) 32) u64 64),(R Z2721 u61 61),Z4155⟩,⟨Z856,(R u6 Z1921 6),(R u125 (R u121 Z3148 121) 125),Z856⟩,⟨(R u6 Z1073 6),(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3514,(R u6 Z1073 6)⟩⟩,⟨⟨(R u71 Z312 71),Z1416,Z2477,Z3828⟩,⟨(R u6 Z647 6),Z1704,Z2806,(R u6 Z647 6)⟩,⟨Z913,(R u7 Z1978 7),Z3321,Z913⟩,⟨(R u7 Z1127 7),Z2262,Z3577,(R u7 Z1127 7)⟩⟩,⟨⟨Z431,Z1486,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3866⟩,⟨(R u7 Z701 7),(R (R Z1772 u3 3) u43 43),(R Z2853 u127 127),(R u7 Z701 7)⟩,⟨(R Z948 u67 67),(R Z2033 u8 8),Z3378,(R Z948 u67 67)⟩,⟨(R u32 Z1178 32),(R u125 Z2305 125),Z3651,(R u32 Z1178 32)⟩⟩,⟨⟨Z477,(R u63 Z1549 63),(R (R Z2646 u113 113) u123 123),Z4073⟩,⟨(R u32 Z755 32),Z1828,(R u57 Z2927 57),(R u32 Z755 32)⟩,⟨Z1022,Z2126,Z3434,Z1022⟩,⟨(R u57 Z1234 57),Z2366,Z3713,(R u57 Z1234 57)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1356,Z2439,Z3787⟩,⟨Z577,(R u1 Z1649 1),(R Z2749 u113 113),(R (R Z4160 u62 62) u126 126)⟩,⟨(R Z866 u2 2),(R u70 Z1938 70),(R u63 Z3231 63),(R Z866 u2 2)⟩,⟨(R u70 Z1086 70),(R u107 Z2250 107),Z3545,(R u70 Z1086 70)⟩⟩,⟨⟨(R u1 Z370 1),(R Z1426 u96 96),Z2485,Z3835⟩,⟨(R u6 Z653 6),Z1721,(R u63 Z2815 63),(R u6 Z653 6)⟩,⟨(R Z924 u3 3),(R u71 Z1997 71),Z3333,(R Z924 u3 3)⟩,⟨(R u71 Z1142 71),Z2267,Z3595,(R u71 Z1142 71)⟩⟩,⟨⟨Z440,(R Z1506 u62 62),(R (R (R u50 Z2567 50) u52 52) u58 58),(R (R Z4030 u62 62) u126 126)⟩,⟨(R u71 Z717 71),Z1778,Z2859,(R u71 Z717 71)⟩,⟨(R (R Z975 u28 28) u52 52),Z2048,Z3385,(R (R Z975 u28 28) u52 52)⟩,⟨Z1196,Z2330,Z3656,Z1196⟩⟩,⟨⟨Z501,Z1571,Z2681,Z4084⟩,⟨Z778,Z1847,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z778⟩,⟨Z1035,(R (R Z2143 u44 44) u58 58),Z3443,Z1035⟩,⟨Z1277,(R u63 Z2385 63),Z3749,Z1277⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1309,(R Z2404 u43 43),Z3761⟩,⟨(R u107 Z513 107),(R u32 Z1589 32),Z2692,(R (R Z4111 u62 62) u126 126)⟩,⟨(R u1 Z806 1),Z1880,Z3096,(R u1 Z806 1)⟩,⟨(R Z1055 u69 69),(R Z2165 u105 105),Z3495,(R Z1055 u69 69)⟩⟩,⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1403,(R (R Z2460 u44 44) u64 64),Z3810⟩,⟨Z619,(R u65 Z1673 65),(R u50 Z2760 50),Z619⟩,⟨(R (R Z896 u66 66) u114 114),(R u70 Z1950 70),Z3307,(R (R Z896 u66 66) u114 114)⟩,⟨(R u70 Z1103 70),(R u107 Z2255 107),Z3566,(R u70 Z1103 70)⟩⟩,⟨⟨(R u1 Z383 1),(R Z1452 u61 61),(R u57 (R u50 Z2496 50) 57),Z3858⟩,⟨(R u70 Z673 70),(R (R Z1743 u66 66) u114 114),(R u63 Z2824 63),(R u70 Z673 70)⟩,⟨Z933,Z2005,Z3351,Z933⟩,⟨(R u71 Z1153 71),Z2278,Z3615,(R u71 Z1153 71)⟩⟩,⟨⟨Z457,(R u32 Z1535 32),Z2626,Z4049⟩,⟨(R u71 Z729 71),(R Z1795 u67 67),Z2893,(R u71 Z729 71)⟩,⟨Z990,(R Z2061 u72 72),Z3413,Z990⟩,⟨(R u57 Z1220 57),Z2340,Z3670,(R u57 Z1220 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z1320 u89 89) u122 122),(R u107 Z2413 107),Z3776⟩,⟨Z527,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R Z2699 u114 114),(R (R Z4145 u62 62) u126 126)⟩,⟨Z847,(R u6 Z1915 6),(R (R Z3101 u122 122) u123 123),Z847⟩,⟨(R u6 Z1065 6),(R u107 Z2203 107),Z3509,(R u6 Z1065 6)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1410,Z2467,Z3823⟩,⟨(R u6 Z638 6),Z1698,Z2782,(R u6 Z638 6)⟩,⟨Z903,(R u7 Z1973 7),Z3318,Z903⟩,⟨(R u7 Z1122 7),(R u107 Z2259 107),Z3572,(R u7 Z1122 7)⟩⟩,⟨⟨Z421,(R u32 Z1482 32),(R u50 Z2548 50),Z3862⟩,⟨(R u7 Z694 7),Z1749,Z2839,(R u7 Z694 7)⟩,⟨Z942,Z2023,Z3373,Z942⟩,⟨Z1163,(R Z2297 u61 61),Z3629,Z1163⟩⟩,⟨⟨(R Z468 u66 66),(R u63 (R u32 Z1543 32) 63),(R (R Z2642 u113 113) u123 123),Z4063⟩,⟨(R u32 Z749 32),(R (R Z1823 u44 44) u52 52),Z2908,(R u32 Z749 32)⟩,⟨Z1002,(R u57 Z2081 57),Z3425,Z1002⟩,⟨(R u57 Z1229 57),Z2356,Z3708,(R u57 Z1229 57)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R (R Z1345 u28 28) u59 59),(R Z2432 u127 127),Z3783⟩,⟨Z554,Z1640,(R Z2722 u61 61),(R (R Z4156 u62 62) u126 126)⟩,⟨(R u50 Z858 50),(R u6 Z1923 6),(R u125 (R u121 Z3149 121) 125),(R u50 Z858 50)⟩,⟨(R u6 Z1074 6),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3515,(R u6 Z1074 6)⟩⟩,⟨⟨(R u71 Z313 71),Z1417,Z2482,Z3829⟩,⟨(R u6 Z648 6),(R u50 Z1705 50),(R u63 Z2808 63),(R u6 Z648 6)⟩,⟨Z916,(R u71 Z1988 71),Z3327,Z916⟩,⟨(R u7 Z1129 7),Z2263,Z3579,(R u7 Z1129 7)⟩⟩,⟨⟨Z433,Z1487,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3868⟩,⟨(R u7 Z704 7),(R u107 Z1774 107),(R Z2854 u127 127),(R u7 Z704 7)⟩,⟨(R Z950 u67 67),(R Z2034 u8 8),Z3380,(R Z950 u67 67)⟩,⟨(R u32 Z1181 32),(R u125 Z2316 125),Z3652,(R u32 Z1181 32)⟩⟩,⟨⟨Z480,(R u63 Z1550 63),Z2678,Z4074⟩,⟨(R u32 Z758 32),Z1837,(R u57 Z2928 57),(R u32 Z758 32)⟩,⟨(R Z1025 u5 5),(R (R Z2138 u44 44) u58 58),Z3436,(R Z1025 u5 5)⟩,⟨(R u57 Z1235 57),Z2368,Z3715,(R u57 Z1235 57)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z1370 u89 89) u123 123),Z2444,Z3789⟩,⟨Z578,(R u1 Z1650 1),Z2753,(R (R Z4163 u62 62) u126 126)⟩,⟨Z873,(R u70 Z1940 70),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),Z873⟩,⟨(R u70 Z1097 70),(R u107 Z2251 107),Z3546,(R u70 Z1097 70)⟩⟩,⟨⟨(R u1 Z373 1),Z1428,Z2486,Z3837⟩,⟨(R u70 Z661 70),Z1724,(R u63 Z2817 63),(R u70 Z661 70)⟩,⟨Z926,(R u71 Z2000 71),Z3335,Z926⟩,⟨(R u71 Z1144 71),Z2268,Z3596,(R u71 Z1144 71)⟩⟩,⟨⟨(R Z442 u2 2),Z1512,Z2594,Z4034⟩,⟨(R u71 Z720 71),(R u107 Z1780 107),(R (R Z2880 u52 52) u64 64),(R u71 Z720 71)⟩,⟨(R (R Z976 u28 28) u52 52),Z2051,Z3386,(R (R Z976 u28 28) u52 52)⟩,⟨Z1202,Z2331,Z3658,Z1202⟩⟩,⟨⟨Z503,Z1572,Z2682,Z4085⟩,⟨(R (R Z786 u72 72) u96 96),Z1849,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R Z786 u72 72) u96 96)⟩,⟨Z1037,Z2154,Z3445,Z1037⟩,⟨(R (R Z1291 u28 28) u58 58),(R u63 Z2390 63),Z3756,(R (R Z1291 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z1317 u89 89) u122 122),(R u107 Z2409 107),Z3762⟩,⟨(R u107 Z516 107),(R u32 Z1601 32),Z2693,(R (R Z4121 u62 62) u126 126)⟩,⟨(R u65 Z821 65),(R Z1900 u69 69),Z3098,(R u65 Z821 65)⟩,⟨Z1057,(R (R Z2166 u105 105) u122 122),Z3500,Z1057⟩⟩,⟨⟨(R u70 Z277 70),Z1404,(R (R Z2461 u44 44) u64 64),Z3811⟩,⟨(R Z627 u69 69),(R u65 Z1679 65),(R u50 Z2765 50),(R Z627 u69 69)⟩,⟨Z898,(R u7 Z1965 7),(R (R (R Z3313 u96 96) u126 126) u127 127),Z898⟩,⟨Z1110,(R u107 Z2256 107),Z3568,Z1110⟩⟩,⟨⟨(R u65 Z396 65),(R Z1454 u61 61),(R u57 (R u50 Z2497 50) 57),Z3859⟩,⟨(R u70 Z676 70),(R (R Z1744 u66 66) u114 114),Z2829,(R u70 Z676 70)⟩,⟨Z935,Z2011,Z3352,Z935⟩,⟨(R u71 Z1155 71),Z2280,Z3616,(R u71 Z1155 71)⟩⟩,⟨⟨Z459,(R u32 Z1536 32),Z2627,Z4058⟩,⟨(R u71 Z730 71),Z1799,Z2902,(R u71 Z730 71)⟩,⟨Z995,(R u57 Z2070 57),Z3415,Z995⟩,⟨(R u57 Z1223 57),Z2342,Z3689,(R u57 Z1223 57)⟩⟩⟩,⟨⟨⟨Z161,(R Z1321 u122 122),(R u107 Z2415 107),Z3778⟩,⟨(R (R Z550 u28 28) u44 44),(R (R u32 Z1611 32) u64 64),Z2700,Z4153⟩,⟨(R u50 Z849 50),(R u6 Z1918 6),(R (R Z3102 u122 122) u123 123),(R u50 Z849 50)⟩,⟨(R u6 Z1069 6),(R u107 Z2214 107),Z3510,(R u6 Z1069 6)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1411,Z2469,Z3824⟩,⟨(R u6 Z641 6),(R u50 Z1699 50),Z2783,(R u6 Z641 6)⟩,⟨Z905,(R u7 Z1976 7),Z3319,Z905⟩,⟨(R u7 Z1124 7),Z2260,Z3574,(R u7 Z1124 7)⟩⟩,⟨⟨Z424,(R u32 Z1483 32),(R u50 Z2551 50),Z3863⟩,⟨(R u7 Z695 7),Z1752,Z2844,(R u7 Z695 7)⟩,⟨(R Z945 u67 67),Z2025,Z3375,(R Z945 u67 67)⟩,⟨(R u32 Z1168 32),(R Z2299 u61 61),Z3644,(R u32 Z1168 32)⟩⟩,⟨⟨(R Z469 u66 66),(R u63 (R u32 Z1544 32) 63),(R Z2643 u113 113),Z4069⟩,⟨(R u32 Z751 32),(R (R Z1824 u44 44) u52 52),Z2909,(R u32 Z751 32)⟩,⟨Z1003,(R u57 Z2083 57),Z3427,Z1003⟩,⟨(R u57 Z1231 57),Z2360,Z3710,(R u57 Z1231 57)⟩⟩⟩,⟨⟨⟨Z187,(R (R Z1346 u28 28) u59 59),Z2435,Z3784⟩,⟨Z565,(R u1 Z1644 1),(R Z2725 u61 61),Z4158⟩,⟨(R u50 Z860 50),(R u6 Z1924 6),(R u125 (R u121 Z3150 121) 125),(R u50 Z860 50)⟩,⟨(R u6 Z1076 6),(R (R u107 Z2221 107) u123 123),Z3519,(R u6 Z1076 6)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1421,Z2483,Z3830⟩,⟨(R u6 Z650 6),(R u50 Z1707 50),(R u63 Z2811 63),(R u6 Z650 6)⟩,⟨(R Z919 u3 3),(R u71 Z1991 71),Z3328,(R Z919 u3 3)⟩,⟨(R u7 Z1130 7),Z2265,Z3591,(R u7 Z1130 7)⟩⟩,⟨⟨Z434,(R u32 Z1492 32),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3875⟩,⟨(R u7 Z706 7),Z1775,(R Z2856 u127 127),(R u7 Z706 7)⟩,⟨Z951,(R Z2035 u8 8),Z3382,Z951⟩,⟨(R Z1186 u8 8),(R Z2324 u105 105),Z3653,(R Z1186 u8 8)⟩⟩,⟨⟨(R (R Z496 u3 3) u43 43),(R u63 Z1552 63),Z2679,(R (R Z4075 u62 62) u126 126)⟩,⟨(R Z761 u8 8),Z1839,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R Z761 u8 8)⟩,⟨(R Z1027 u5 5),(R (R Z2140 u44 44) u58 58),Z3437,(R Z1027 u5 5)⟩,⟨Z1269,(R Z2379 u126 126),Z3735,Z1269⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z1371 u89 89) u123 123),(R (R Z2456 u44 44) u64 64),Z3792⟩,⟨Z579,(R u1 Z1653 1),(R u50 Z2754 50),(R (R Z4165 u62 62) u126 126)⟩,⟨Z876,(R u70 Z1944 70),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z876⟩,⟨(R u70 Z1099 70),(R u107 Z2252 107),Z3550,(R u70 Z1099 70)⟩⟩,⟨⟨(R u1 Z376 1),Z1439,Z2487,Z3839⟩,⟨(R u70 Z664 70),Z1730,(R u63 Z2820 63),(R u70 Z664 70)⟩,⟨Z928,(R u71 Z2002 71),Z3337,Z928⟩,⟨(R u71 Z1146 71),Z2269,Z3602,(R u71 Z1146 71)⟩⟩,⟨⟨(R Z443 u2 2),Z1513,(R (R Z2615 u52 52) u59 59),Z4043⟩,⟨(R u71 Z721 71),(R u107 Z1783 107),(R (R Z2881 u52 52) u64 64),(R u71 Z721 71)⟩,⟨(R (R Z977 u28 28) u52 52),Z2054,Z3388,(R (R Z977 u28 28) u52 52)⟩,⟨(R (R Z1210 u72 72) u96 96),Z2333,Z3660,(R (R Z1210 u72 72) u96 96)⟩⟩,⟨⟨(R u107 Z504 107),(R (R Z1582 u96 96) u127 127),Z2683,Z4086⟩,⟨(R u1 Z795 1),Z1850,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R u1 Z795 1)⟩,⟨Z1041,Z2158,Z3446,Z1041⟩,⟨(R (R Z1292 u28 28) u58 58),(R u63 Z2392 63),Z3757,(R (R Z1292 u28 28) u58 58)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
