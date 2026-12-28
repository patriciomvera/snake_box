import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2443520 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 1630279) (lf 3285391) (lf 141841429446674)) (node (lf 10671579287) (lf 14698504347) (lf 138554169589866) (lf 10671579287)) (node (lf 4094009381) (lf 8389501035) (lf 4094009381) (lf 4094009381)) (node (lf 8120639513) (lf 811059) (lf 8120639513) (lf 8120639513))) (node (node (lf 1695903) (lf 8560262142083443753096) (lf 138549740404776) (lf 1695903)) (node (lf 1351717) (lf 2089175) (lf 1351717) (lf 1351717)) (node (lf 11745452199) (lf 1135037413930401964) (lf 11745452199) (lf 11745452199)) (node (lf 103366643761306) (lf 1040446) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 47832447049751) (lf 7449747535) (lf 131953610063926) (lf 47832447049751)) (node (lf 56628540203047) (lf 7248560164) (lf 56628540203047) (lf 56628540203047)) (node (lf 3959857203) (lf 69826438291535) (lf 3959857203) (lf 3959857203)) (node (lf 1564735) (lf 3350935) (lf 1564735) (lf 1564735))) (node (node (lf 50031738707987) (lf 6107586579) (lf 2031736) (lf 50031738707987)) (node (lf 252227970163572744) (lf 136904835915945) (lf 252227970163572744) (lf 252227970163572744)) (node (lf 252231819058266134) (lf 140203773485231) (lf 252231819058266134) (lf 252231819058266134)) (node (lf 140200551833775) (lf 3195173) (lf 140200551833775) (lf 140200551833775)))) (node (node (node (lf 40134926082057) (lf 56630687948871) (lf 3219847) (lf 40134926082057)) (node (lf 1564831) (lf 68725718605853) (lf 139654889193596) (lf 1564831)) (node (lf 12684992677) (lf 68726792478765) (lf 12684992677) (lf 12684992677)) (node (lf 136901614297257) (lf 2039989) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 1812127763) (lf 129207314768067) (lf 1474612) (lf 1812127763)) (node (lf 3557105701) (lf 17114521807) (lf 3557105701) (lf 3557105701)) (node (lf 16040452263) (lf 69826572574827) (lf 16040452263) (lf 16040452263)) (node (lf 8389107771) (lf 17249067261) (lf 8389107771) (lf 8389107771))) (node (node (lf 118209782161559) (lf 16040714439) (lf 109963645616186) (lf 118209782161559)) (node (lf 127004935774371) (lf 60480052543526) (lf 127004935774371) (lf 127004935774371)) (node (lf 3691405347) (lf 132507192090855) (lf 3691405347) (lf 3691405347)) (node (lf 4228309039) (lf 3244301) (lf 4228309039) (lf 4228309039))) (node (node (lf 120409073868947) (lf 5839044630) (lf 128657222615126) (lf 120409073868947)) (node (lf 8560081976655523119240) (lf 132506789159081) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 101167352037526) (lf 9372026984762365821102) (lf 101167352037526) (lf 101167352037526)) (node (lf 4228358177) (lf 3227943) (lf 4228358177) (lf 4228358177)))) (node (node (node (lf 13423018121) (lf 127008023044291) (lf 1245208) (lf 13423018121)) (node (lf 10805813401) (lf 14832853149) (lf 10805813401) (lf 10805813401)) (node (lf 3288719399) (lf 8389500973) (lf 3288719399) (lf 3288719399)) (node (lf 833265998702641304) (lf 8389492828) (lf 833265998702641304) (lf 833265998702641304))) (node (node (lf 99516071190675) (lf 6241755205) (lf 139650057355316) (lf 99516071190675)) (node (lf 99517413531813) (lf 876643) (lf 99517413531813) (lf 99517413531813)) (node (lf 62125695672361) (lf 62129856897103) (lf 62125695672361) (lf 62125695672361)) (node (lf 8389107757) (lf 17249050865) (lf 8389107757) (lf 8389107757))) (node (node (lf 1253401) (lf 132505178595529) (lf 131953878499386) (lf 1253401)) (node (lf 100617059360931) (lf 130857454854342) (lf 100617059360931) (lf 100617059360931)) (node (lf 270246767524986916) (lf 140203907735783) (lf 270246767524986916) (lf 270246767524986916)) (node (lf 8523341855) (lf 3162383) (lf 8523341855) (lf 8523341855))) (node (node (lf 6241361941) (lf 16711885001) (lf 128657491050586) (lf 6241361941)) (node (lf 10994520702001000833058) (lf 495455339820105770) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 3825655849) (lf 62129655382064) (lf 3825655849) (lf 3825655849)) (node (lf 34088618950688) (lf 3350935) (lf 34088618950688) (lf 34088618950688)))) (node (node (node (lf 1679533) (lf 40136872591368) (lf 98967321215016) (lf 1679533)) (node (lf 11208532131) (lf 1794255) (lf 11208532131) (lf 11208532131)) (node (lf 7449600047) (lf 139104127639757) (lf 7449600047) (lf 7449600047)) (node (lf 279256166205636650) (lf 1153060608667254972) (lf 279256166205636650) (lf 279256166205636650))) (node (node (lf 30238650343447) (lf 15906480325) (lf 117659958689846) (lf 30238650343447)) (node (lf 56627600613411) (lf 6913024067) (lf 56627600613411) (lf 56627600613411)) (node (lf 132503030849705) (lf 69826438324327) (lf 132503030849705) (lf 132503030849705)) (node (lf 103916399665309) (lf 3195139) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 7969714099905612644488) (lf 6107619411) (lf 1785946) (lf 7969714099905612644488)) (node (lf 1035923583082487970) (lf 130857387475110) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 30239992635415) (lf 140203907735727) (lf 30239992635415) (lf 30239992635415)) (node (lf 105015911309471) (lf 3326223) (lf 105015911309471) (lf 105015911309471))) (node (node (lf 2214846487) (lf 51133398278171) (lf 136354877866086) (lf 2214846487)) (node (lf 129205167055019) (lf 130857655943338) (lf 129205167055019) (lf 129205167055019)) (node (lf 3825639465) (lf 9445818464107209818288) (lf 3825639465) (lf 3825639465)) (node (lf 13356277955) (lf 3342673) (lf 13356277955) (lf 13356277955))))) (node (node (node (node (lf 1335443) (lf 47834058006599) (lf 3342703) (lf 1335443)) (node (lf 1302683) (lf 120960977551514) (lf 139653681234026) (lf 1302683)) (node (lf 11879686315) (lf 7315742797) (lf 11879686315) (lf 11879686315)) (node (lf 101717107974313) (lf 679987) (lf 101717107974313) (lf 101717107974313))) (node (node (lf 1695919) (lf 12175328513094859710530) (lf 139649252048936) (lf 1695919)) (node (lf 2751766563) (lf 1761439) (lf 2751766563) (lf 2751766563)) (node (lf 12819226795) (lf 1135039063399170220) (lf 12819226795) (lf 12819226795)) (node (lf 104466155389082) (lf 17114718399) (lf 104466155389082) (lf 104466155389082))) (node (node (lf 87421443301523) (lf 7449731143) (lf 136351656640566) (lf 87421443301523)) (node (lf 10847144907794660253730) (lf 7248314404) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 3557187619) (lf 69826438291503) (lf 3557187619) (lf 3557187619)) (node (lf 4228341815) (lf 3178761) (lf 4228341815) (lf 4228341815))) (node (node (lf 10404224882845128286226) (lf 5839142982) (lf 2064508) (lf 10404224882845128286226)) (node (lf 128105521160359) (lf 128108608430249) (lf 128105521160359) (lf 128105521160359)) (node (lf 105015642742935) (lf 140203773452495) (lf 105015642742935) (lf 105015642742935)) (node (lf 140200551833759) (lf 3227941) (lf 140200551833759) (lf 140200551833759)))) (node (node (node (lf 145140366901257) (lf 127007083520195) (lf 92369177608216) (lf 145140366901257)) (node (lf 2214846489) (lf 1567303803656044572) (lf 2214846489) (lf 2214846489)) (node (lf 15906218149) (lf 8389533805) (lf 15906218149) (lf 15906218149)) (node (lf 136901614297241) (lf 2072757) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 10403094675) (lf 981897982156300482) (lf 128654940913716) (lf 10403094675)) (node (lf 3557138469) (lf 17114521759) (lf 3557138469) (lf 3557138469)) (node (lf 16040583343) (lf 62129856929871) (lf 16040583343) (lf 16040583343)) (node (lf 68723570860085) (lf 141304358969585) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 118209782145171) (lf 1958095) (lf 1523770) (lf 118209782145171)) (node (lf 100617059377319) (lf 56631426072614) (lf 100617059377319) (lf 100617059377319)) (node (lf 3691405331) (lf 140203907735787) (lf 3691405331) (lf 3691405331)) (node (lf 4228309023) (lf 3260685) (lf 4228309023) (lf 4228309023))) (node (node (lf 981871590655615122) (lf 118761685827734) (lf 131955757547606) (lf 981871590655615122)) (node (lf 8560118005452542083208) (lf 1117024664621220008) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 104465886920854) (lf 1974385) (lf 104465886920854) (lf 104465886920854)) (node (lf 4228259873) (lf 3309863) (lf 4228259873) (lf 4228259873)))) (node (node (node (lf 147339658756124) (lf 127008023109831) (lf 131951596797976) (lf 147339658756124)) (node (lf 2617548835) (lf 16980353229) (lf 2617548835) (lf 2617548835)) (node (lf 4228259887) (lf 139104396091627) (lf 4228259887) (lf 4228259887)) (node (lf 1116994424628641944) (lf 8389492796) (lf 1116994424628641944) (lf 1116994424628641944))) (node (node (lf 99516339658901) (lf 7315628109) (lf 102266795671606) (lf 99516339658901)) (node (lf 98967590576290) (lf 811075) (lf 98967590576290) (lf 98967590576290)) (node (lf 7583703085) (lf 62129856897071) (lf 7583703085) (lf 7583703085)) (node (lf 8389107741) (lf 17249018097) (lf 8389107741) (lf 8389107741))) (node (node (lf 252219172996694024) (lf 16174948559) (lf 136351925076026) (lf 252219172996694024)) (node (lf 127005338427555) (lf 130857454854310) (lf 127005338427555) (lf 127005338427555)) (node (lf 270246767524872212) (lf 132507192058063) (lf 270246767524872212) (lf 270246767524872212)) (node (lf 69823216672815) (lf 3211535) (lf 69823216672815) (lf 69823216672815))) (node (node (lf 6241624093) (lf 14564270233) (lf 131956025983066) (lf 6241624093)) (node (lf 102816082665643) (lf 486447590205374506) (lf 102816082665643) (lf 102816082665643)) (node (lf 3825655833) (lf 9445818464107210014928) (lf 3825655833) (lf 3825655833)) (node (lf 32989107322912) (lf 3195205) (lf 32989107322912) (lf 32989107322912)))) (node (node (node (lf 13691617436) (lf 43985364615176) (lf 100066832859176) (lf 13691617436)) (node (lf 11476967587) (lf 2089179) (lf 11476967587) (lf 11476967587)) (node (lf 11879702695) (lf 139104127639725) (lf 11879702695) (lf 11879702695)) (node (lf 279256166205636634) (lf 2089087) (lf 279256166205636634) (lf 279256166205636634))) (node (node (lf 47830836387863) (lf 15906611405) (lf 119858981978166) (lf 47830836387863)) (node (lf 56628003282983) (lf 6913024035) (lf 56628003282983) (lf 56628003282983)) (node (lf 132503030833321) (lf 61030076833839) (lf 132503030833321) (lf 132503030833321)) (node (lf 139100906021037) (lf 3219847) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 7969822186296669536392) (lf 5839151171) (lf 1884262) (lf 7969822186296669536392)) (node (lf 1384489) (lf 136905372803303) (lf 1384489) (lf 1384489)) (node (lf 34638307581975) (lf 140203773485287) (lf 34638307581975) (lf 34638307581975)) (node (lf 140200551866551) (lf 3227925) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 4228128799) (lf 50583642456138) (lf 138553901154406) (lf 4228128799)) (node (lf 129205167022243) (lf 1941613) (lf 129205167022243) (lf 129205167022243)) (node (lf 8120639541) (lf 9445818464106941382832) (lf 8120639541) (lf 8120639541)) (node (lf 13624729795) (lf 3277149) (lf 13624729795) (lf 13624729795))))) (node (node (node (node (lf 1597587) (lf 56630687899719) (lf 3252619) (lf 1597587)) (node (lf 12819095703) (lf 1810525) (lf 138554572243056) (lf 12819095703)) (node (lf 12684992683) (lf 7315742765) (lf 12684992683) (lf 12684992683)) (node (lf 101717107974297) (lf 6577340466) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 13825851550) (lf 120410282221763) (lf 100067638165556) (lf 13825851550)) (node (lf 3557072931) (lf 2089167) (lf 3557072931) (lf 3557072931)) (node (lf 16040452267) (lf 1957999) (lf 16040452267) (lf 16040452267)) (node (lf 1548349) (lf 140754603065534) (lf 1548349) (lf 1548349))) (node (node (lf 100615582834835) (lf 13893198023) (lf 138550679928886) (lf 100615582834835)) (node (lf 10847144912193109418018) (lf 1892455) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 3557187603) (lf 110620845065368920025317422) (lf 3557187603) (lf 3557187603)) (node (lf 4228341807) (lf 3178765) (lf 4228341807) (lf 4228341807))) (node (node (lf 120409073885339) (lf 5839142934) (lf 2080894) (lf 120409073885339)) (node (lf 101716705222793) (lf 136905372803273) (lf 101716705222793) (lf 101716705222793)) (node (lf 104465954168998) (lf 140203773452463) (lf 104465954168998) (lf 104465954168998)) (node (lf 860289795624386718) (lf 3309861) (lf 860289795624386718) (lf 860289795624386718)))) (node (node (node (lf 110512261243017) (lf 127007486189767) (lf 98966247473176) (lf 110512261243017)) (node (lf 1297054836638056472) (lf 14832853197) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 15906349229) (lf 68727060930637) (lf 15906349229) (lf 15906349229)) (node (lf 101716973658265) (lf 16913465524) (lf 101716973658265) (lf 101716973658265))) (node (node (lf 10403111059) (lf 1679437) (lf 131953475846196) (lf 10403111059)) (node (lf 10773132750418941878306) (lf 1153042465383121056) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1450033) (lf 62129856929839) (lf 1450033) (lf 1450033)) (node (lf 4094074909) (lf 17249067257) (lf 4094074909) (lf 4094074909))) (node (node (lf 118209782210711) (lf 1513254010252525640) (lf 117660227125306) (lf 118209782210711)) (node (lf 127005338443943) (lf 60480052314150) (lf 127005338443943) (lf 127005338443943)) (node (lf 1482805) (lf 132507192090831) (lf 1482805) (lf 1482805)) (node (lf 8523341879) (lf 3293453) (lf 8523341879) (lf 8523341879))) (node (node (lf 6241361947) (lf 14564384969) (lf 136353804124246) (lf 6241361947)) (node (lf 8560118009301034107016) (lf 1925227) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 3825655861) (lf 62129789829200) (lf 3825655861) (lf 3825655861)) (node (lf 34088887451696) (lf 3309867) (lf 34088887451696) (lf 34088887451696)))) (node (node (node (lf 1417373) (lf 1035945575865442498) (lf 136349643374616) (lf 1417373)) (node (lf 2885984291) (lf 16980353181) (lf 2885984291) (lf 2885984291)) (node (lf 7449485359) (lf 132507057873101) (lf 7449485359) (lf 7449485359)) (node (lf 1116994424494424216) (lf 8389361724) (lf 1116994424494424216) (lf 1116994424494424216))) (node (node (lf 85772108734610) (lf 15906480331) (lf 109963377180726) (lf 85772108734610)) (node (lf 98967590600869) (lf 811043) (lf 98967590600869) (lf 98967590600869)) (node (lf 7583703081) (lf 69826572574799) (lf 7583703081) (lf 7583703081)) (node (lf 68723570810909) (lf 3162371) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 252219172996677640) (lf 16174948557) (lf 1638472) (lf 252219172996677640)) (node (lf 127005875364007) (lf 127558852591782) (lf 127005875364007) (lf 127005875364007)) (node (lf 12685090997) (lf 132507192058031) (lf 12685090997) (lf 12685090997)) (node (lf 69823216672799) (lf 3244303) (lf 69823216672799) (lf 69823216672799))) (node (node (lf 10537361557) (lf 16711884953) (lf 128658296356966) (lf 10537361557)) (node (lf 129205167038635) (lf 130857723322570) (lf 129205167038635) (lf 129205167038635)) (node (lf 8120639543) (lf 9445818464107210014896) (lf 8120639543) (lf 8120639543)) (node (lf 4765294659) (lf 3195211) (lf 4765294659) (lf 4765294659)))) (node (node (node (lf 148439304618014) (lf 128106595147973) (lf 1376296) (lf 148439304618014)) (node (lf 11476983971) (lf 1794207) (lf 11476983971) (lf 11476983971)) (node (lf 12819243183) (lf 139104396091597) (lf 12819243183) (lf 12819243183)) (node (lf 104466222637226) (lf 1040494) (lf 104466222637226) (lf 104466222637226))) (node (node (lf 47832447000599) (lf 8707854109071898132676) (lf 126456051843126) (lf 47832447000599)) (node (lf 56628540153895) (lf 7315431461) (lf 56628540153895) (lf 56628540153895)) (node (lf 97318457409704) (lf 69826438324303) (lf 97318457409704) (lf 97318457409704)) (node (lf 139100906021021) (lf 3227907) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 7969822190145161560200) (lf 5839151123) (lf 1917034) (lf 7969822190145161560200)) (node (lf 252227970163589156) (lf 132506789404873) (lf 252227970163589156) (lf 252227970163589156)) (node (lf 279253966913945638) (lf 131407411994831) (lf 279253966913945638) (lf 279253966913945638)) (node (lf 140200551866543) (lf 3195163) (lf 140200551866543) (lf 140200551866543))) (node (node (lf 4228112411) (lf 50033282596890) (lf 139653412798566) (lf 4228112411)) (node (lf 1053937981860438178) (lf 7584194667) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 3825541145) (lf 9445818463007429755056) (lf 3825541145) (lf 3825541145)) (node (lf 1459208065542299714) (lf 3318163) (lf 1459208065542299714) (lf 1459208065542299714))))) (node (node (node (node (lf 13020446866) (lf 56630687883331) (lf 3187075) (lf 13020446866)) (node (lf 1302679) (lf 68725718605901) (lf 139654083887216) (lf 1302679)) (node (lf 12685025453) (lf 68726792478797) (lf 12685025453) (lf 12685025453)) (node (lf 101717107875993) (lf 2072825) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 1543675923) (lf 129207314784459) (lf 102266661453876) (lf 1543675923)) (node (lf 3020234789) (lf 2089119) (lf 3020234789) (lf 3020234789)) (node (lf 12819226791) (lf 62129856929895) (lf 12819226791) (lf 12819226791)) (node (lf 4094124085) (lf 141304359002353) (lf 4094124085) (lf 4094124085))) (node (node (lf 100615985504407) (lf 1695943) (lf 139650191573046) (lf 100615985504407)) (node (lf 100616656707747) (lf 60480052543558) (lf 100616656707747) (lf 100616656707747)) (node (lf 3959873587) (lf 110621361574202983892762670) (lf 3959873587) (lf 3959873587)) (node (lf 8523341883) (lf 3195149) (lf 8523341883) (lf 8523341883))) (node (node (lf 120409073901723) (lf 47834259308566) (lf 126458199326806) (lf 120409073901723)) (node (lf 8560118009301034123428) (lf 136905372803241) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 104465954168982) (lf 8855513644349823500462) (lf 104465954168982) (lf 104465954168982)) (node (lf 1144019320927797406) (lf 3211559) (lf 1144019320927797406) (lf 1144019320927797406)))) (node (node (node (lf 11275534473) (lf 127008023060679) (lf 100065759117336) (lf 11275534473)) (node (lf 10805829785) (lf 16980353243) (lf 10805829785) (lf 10805829785)) (node (lf 8707709976289488486564) (lf 8389501005) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 136901614182553) (lf 1153058409375531192) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 1243022086335799314) (lf 6241787981) (lf 136351522422836) (lf 1243022086335799314)) (node (lf 99517145063587) (lf 843875) (lf 99517145063587) (lf 99517145063587)) (node (lf 7583703087) (lf 69826572574823) (lf 7583703087) (lf 7583703087)) (node (lf 8389107765) (lf 17249067249) (lf 8389107765) (lf 8389107765))) (node (node (lf 963857191877664914) (lf 1513271052884099148) (lf 126456320278586) (lf 963857191877664914)) (node (lf 127005875314855) (lf 128108608413863) (lf 127005875314855) (lf 127005875314855)) (node (lf 33538661834789) (lf 132507192090799) (lf 33538661834789) (lf 33538661834789)) (node (lf 8523341871) (lf 3326221) (lf 8523341871) (lf 8523341871))) (node (node (lf 6241394717) (lf 16711885015) (lf 139652339056726) (lf 6241394717)) (node (lf 1400875) (lf 61030211084363) (lf 1400875) (lf 1400875)) (node (lf 31339772813337) (lf 62129789829168) (lf 31339772813337) (lf 31339772813337)) (node (lf 34088887451680) (lf 3309873) (lf 34088887451680) (lf 34088887451680)))) (node (node (node (lf 1679517) (lf 44535120437257) (lf 139648178307096) (lf 1679517)) (node (lf 3422855203) (lf 1794263) (lf 3422855203) (lf 3422855203)) (node (lf 7449468967) (lf 132507057873069) (lf 7449468967) (lf 7449468967)) (node (lf 1531963) (lf 16980484285) (lf 1531963) (lf 1531963))) (node (node (lf 1237015) (lf 15906513101) (lf 1490998) (lf 1237015)) (node (lf 1368103) (lf 7181492323) (lf 1368103) (lf 1368103)) (node (lf 11216124826914795126824) (lf 69826572574767) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 103916399665325) (lf 3187075) (lf 103916399665325) (lf 103916399665325))) (node (node (lf 101715631349897) (lf 16174948553) (lf 1753174) (lf 101715631349897)) (node (lf 819750800968704162) (lf 1071984270166769830) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 846777897163456660) (lf 140203907735759) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 105015911309487) (lf 3293455) (lf 105015911309487) (lf 105015911309487))) (node (node (lf 12684861595) (lf 51133398278219) (lf 131956831289446) (lf 12684861595)) (node (lf 102816082649251) (lf 130857723322538) (lf 102816082649251) (lf 102816082649251)) (node (lf 66524279136297) (lf 8892402629997261095088) (lf 66524279136297) (lf 66524279136297)) (node (lf 5033746499) (lf 3211601) (lf 5033746499) (lf 5033746499)))) (node (node (node (lf 1433759) (lf 8560262142083443769480) (lf 117659019165736) (lf 1433759)) (node (lf 93469629776035) (lf 1761487) (lf 93469629776035) (lf 93469629776035)) (node (lf 16040468655) (lf 139104396091565) (lf 16040468655) (lf 16040468655)) (node (lf 104466222637210) (lf 8523726910) (lf 104466222637210) (lf 104466222637210))) (node (node (lf 47832446984211) (lf 5436465223) (lf 128655075131446) (lf 47832446984211)) (node (lf 56628540137507) (lf 7248560196) (lf 56628540137507) (lf 56628540137507)) (node (lf 3691421747) (lf 69826438324271) (lf 3691421747) (lf 3691421747)) (node (lf 1135011022027194524) (lf 3293443) (lf 1135011022027194524) (lf 1135011022027194524))) (node (node (lf 50029725442067) (lf 6107586627) (lf 1966192) (lf 50029725442067)) (node (lf 252227970163589128) (lf 132506789404841) (lf 252227970163589128) (lf 252227970163589128)) (node (lf 279253966913945622) (lf 131407411994799) (lf 279253966913945622) (lf 279253966913945622)) (node (lf 140200551866527) (lf 3277089) (lf 140200551866527) (lf 140200551866527))) (node (node (lf 4228112407) (lf 14832853147) (lf 131957099724906) (lf 4228112407)) (node (lf 4094042157) (lf 68727060930667) (lf 4094042157) (lf 4094042157)) (node (lf 8120639529) (lf 811091) (lf 8120639529) (lf 8120639529)) (node (lf 13423386818) (lf 3211631) (lf 13423386818) (lf 13423386818))))))
set_option maxRecDepth 65536 in
private def p2443520 : Prog := (q (q (q (q (q (q (q (q (q (w 0x122e0ba817b0849 0x7220dc17f0835 0x10241e9448d87a6 0x123e000801d0772) (w 0xe4a248c0bf0182 0x12561858493835e 0xc6618d83190035 0x4c1da84070789)) (q (w 0xed4000431b8002 0x4c1dd83c6876b 0x6a1e9c3d3078f 0xbdc17c810d046a) (w 0x126605e815c892f 0x124224dc03d02bd 0xa0a248c041007e 0x4ac012449d846a))) (q (q (w 0xacc00042498492 0xb021dcc3bb0772 0x6ac0a843bb855e 0x824131449f8282) (w 0x83c16a44a184b2 0xfa620283e88947 0xe92252c18302d1 0xcd41ce435186a2)) (q (w 0x98c121839c894f 0xf7620483dc8953 0xe7218fc31f0035 0x49c01244ab8482) (w 0x129606784a4895b 0x67a257c20f05a1 0x33c16944b183b6 0x12d615782ca8967)))) (q (q (q (w 0xe7218ec31d063d 0x1a40d1431f8682 0x12e61858390896f 0xe8225dc1ab0335) (w 0xf041ec44bd839a 0xc2c1c943c1803a 0x81416343d98352 0x1306192839c897f)) (q (w 0xb42261c35305a1 0x84c26144c5841a 0xd5406982d28987 0x13260d78394898f) (w 0x98a265c3010721 0xedc1da44cd840a 0xede1e28012876b 0xe121e2c3d30039))) (q (q (w 0xc041c943d3828e 0x134605e82ca899f 0xb02269c3390591 0x7041d044d58562) (w 0x1366194839c89af 0x99226dc13506dd 0x2a40a944dd807a 0xabc05f82c882a7)) (q (w 0x1386054815089bf 0xe72271c0a90775 0x96426e44e5865e 0xf561ea801c89bb) (w 0x57e0af849102b9 0x13520adc15b0599 0xabc1c2449185fa 0x13a6185836c89cf))))) (q (q (q (q (w 0xf42275c13506e1 0xac423a43d1880e 0x4fc2194407855e 0xd641bd44ed8282) (w 0x7741d244ef8272 0x70c0ae44f186b2 0xa5400d44f3828e 0x7541d042938526)) (q (w 0xa56067816483ab 0xb0416182b303f9 0x67403b849683fb 0xabc16444978346) (w 0x13de1bf826689eb 0x117a27cc25908b1 0x13dc16344fb8616 0xfce20483f289ef))) (q (q (w 0x8de1ba823706f5 0xf3227ec25904c5 0x5721e6c01307fa 0x13da27fc119022e) (w 0xf4400e44f7840a 0x140607a819c87a3 0x140e18a83170035 0x67a282c25908ad)) (q (w 0x3402e45078106 0x5be0b7849a80bb 0xb02284c00d043d 0x142e1c08149015a) (w 0x21dec3bd0001 0xf2c0094001877e 0xf261e48012877f 0x72009c3cf0025)))) (q (q (q (w 0x10241f0401d87ae 0xf3e20483f48797 0xf8a1ebc40507b5 0x10141de43db880a) (w 0xefe20083be877b 0x72000c3fd0001 0xfc4009401d87fa 0xf8609f850a8027)) (q (w 0x7b21ddc0a70775 0x13821f1c1c302e2 0x127a0bcc14102f2 0xc0423f43f18152) (w 0x12f421943f58616 0x101c18082be87fb 0x101618084828803 0xff4204c1c70741))) (q (q (w 0x127e15b84d287fb 0x134e07d850305ed 0x10620bcc1a702f1 0x992270c17f02f6) (w 0xf74246450b84b2 0x1436157845a87bb 0x9f2031c3dd00c5 0xac41c240298052)) (q (w 0x143e15b838487bb 0x59a24fc0bd093d 0x2e424745118092 0x97c1c245138176) (w 0x145e19384da8a2b 0x86a130c2610779 0xad41dc421b8012 0x12be16e84ae8773)))))) (q (q (q (q (q (w 0xfea121c24304c5 0x37a145c28b077e 0xcbc22f43fb8226 0xc441dd451988b6) (w 0x146e06a82d88777 0xfcc1e380a703f9 0xaec05c82c883fb 0x45408b80de8173)) (q (w 0xb1c1bf826281bf 0x93400983f8822b 0x2e1e1800a8027 0x45e151829f0049) (w 0xf0e26c832f08e9 0x7b21f9c0a90921 0xd2416943f9825e 0xad40a1838488eb))) (q (q (w 0x14760ed819c8287 0x6cc0d8822f0025 0xfda009c3930722 0x68a0fec24d03fa) (w 0xab2126c19f020a 0x7e410a451f84ae 0x81c104848e842b 0x5c00a8320891f)) (q (w 0x58401f83bc802f 0x13521dec0bd0572 0xec28940ab8156 0x4d41f144d58596) (w 0x37609a80dc87c7 0x144e15982b50769 0x12ba290c0a90581 0x3e417b44af8692)))) (q (q (q (w 0x14960d483928a47 0x149e09784ff06dd 0xf42294c2310721 0x80c131452b867a) (w 0x14b609581e68407 0xb5a297c0f90345 0x8fc12742d7819a 0x1ec1d042198432)) (q (w 0x93e026816a80f7 0x14c60d982890729 0x12ca299c03702d5 0x204027453585be) (w 0xc440d88392809f 0x2410c821a8a6f 0x86e1d383a48433 0xe3a1d3c35f0a45))) (q (q (w 0x59a291c18905ce 0x28c18d404d809a 0xec13240a3814e 0x29e1ad82d88077) (w 0x572099c1330789 0x18a18dc13f02da 0x9f413d807d00da 0x1b612f826080c7)) (q (w 0xdfc12d825d09a9 0x45413182690682 0x4561e0840280fb 0x6e60db81b90035) (w 0x88212dc1a90865 0xe7210ac21f042a 0xe4212ec27b05de 0xc04160425f850e))))) (q (q (q (q (w 0xb4407182ea84c3 0xd0c1cf40e385b2 0x74c1cf4269839e 0xcdc1ce41d3866e) (w 0x4be097813285d7 0x992099c1d10741 0x13321e0c3a100fe 0x1bc0f7440384b2)) (q (w 0xca619484da89ab 0x5ba07fc0ff026d 0xabc15f416f827e 0xad404982c08a73) (w 0x7cc08981368127 0xfc0b0411383de 0x7ce0e6831a826f 0xc6e024818502d1))) (q (q (w 0x38229dc1db02c9 0x13a0bec00902fa 0x1314012404f805a 0x2ae18280aa898b) (w 0x92200c2ed0801 0x21412441298252 0x14f609f8384810b 0xe9229fc38708c5)) (q (w 0x3622a0c1e106c2 0x3660c481a3013a 0x5922a1c0f9092d 0x51c21245458196) (w 0xe242144425884e 0xb4412384ac884f 0xb4a2a3c08905a6 0x324075454981aa)))) (q (q (q (w 0x153616d85468a97 0x1a2a7c1030279 0x78401240438086 0xb8c251455183c6) (w 0x154e17082d28947 0x91612281fb0455 0xb4a283c0890a0d 0x2160b482d5010a)) (q (w 0x5822aac31905ed 0x121a2abc4d10702 0x4a40b54559839a 0x424059455b874a) (w 0x98615882608167 0x15760de81bb0035 0x103a2afc3650749 0x1402207c18102ea))) (q (q (w 0x62400745018376 0xd5c012400f8316 0x14aa0c5c4f1074a 0x4e41bb433f867e) (w 0xb4c06a84c486af 0x14ae17f836e898b 0xf222b0c1830529 0xd54012456387b6)) (q (w 0xd74012456586a6 0x4741bc456786be 0x15ae0f180248ad3 0xb622b6c3590435) (w 0x41407e416382c6 0x3f604181a30a0e 0x152a082c0450329 0x49c0f34195815e))))))) (q (q (q (q (q (q (w 0x8be117828a8a97 0x12ea2b7c2b70591 0x48c17b44bb8282 0xbf424245718256) (w 0x922b9c3f50902 0x27a0efc1dd03be 0x1014271409f81ee 0x1016218842308fa)) (q (w 0x7fe10e81f903fd 0x110a10ec3f50725 0x7921fac17b02da 0x4ac2b445758046) (w 0x15de20484648ad3 0xa4400d45798896 0x12660bb84988af7 0xf0c23b833908fd))) (q (q (w 0x109627684248787 0x5ac0b28105000d 0x5961a5821a820b 0x110a10dc3c30739) (w 0x70c21b43c3828e 0x13b60e1844088ff 0x113a2b1c5630159 0xb4003457d838e)) (q (w 0x27e04f80248aff 0x107422e849f086d 0x9a41e2449f88b6 0x94068809e8b03) (w 0x3ee07d81a281a3 0x11022c1c1cd0879 0x34c01245858ab2 0x92c16c409f813e)))) (q (q (q (w 0x69410e4587848e 0x19c0d14589833a 0x10fe25e843e8b17 0x3cc0ce458d8672) (w 0x163e25e844481e7 0x161220dc1750835 0x10fe1d0843f09b2 0x2a621480a90839)) (q (w 0xe722c2c2b10901 0x15cc249458d8b1a 0x164e14e80248b23 0x2f421b45958532) (w 0x4240df4597883a 0x166e1a785428b33 0xa342bd459d8ae2 0xfee05d83fa8af7))) (q (q (w 0x6660d581410331 0x56e102815b09ed 0x102a022c045000d 0x14e2205c17f0302) (w 0xe5227bc30f0a52 0xafa26ac1b309aa 0xd0c27a42338466 0x8fc16340bb8176)) (q (w 0xd0410482c6847f 0x3d4058810e8413 0x43e18b81b70276 0xe8215fc4090895) (w 0x4041c942c78afa 0x44a1a0c3110582 0x15741cc406f80de 0xd0e091819e8227))))) (q (q (q (q (w 0x117a204c0f50341 0x5ec20644e589ca 0xcc048805c881b 0xdba019c273031a) (w 0x17619984f50222 0xd64088c1e10749 0x5e60bc841c86df 0x56616581590709)) (q (w 0xe920c5c1db0315 0x9fc12642cb86b2 0x8400f8366849b 0x8ce118823284ff) (w 0x1192010c0210ae9 0x12fa19cc45d0672 0x8ec19144bf880e 0xca617e83288477))) (q (q (w 0xd227ac3f308d1 0x126a015c02b00ea 0x10dc22b814702e6 0x117a01ac41108fe) (w 0x119203ac44b07b2 0x63c1c743d989ca 0x3042b7427584ea 0xcc424640c18676)) (q (w 0x11fe05e85568677 0x10fa07ec01f01f9 0x8d4122443f8736 0x9409182f90ae2) (w 0xe9404484ad05b2 0xeb424dc29b054a 0x22407e44e586b6 0xaee15d83bc81fb)))) (q (q (q (w 0xef613982570a11 0xb2a284c2e706e9 0x4e428442cb8756 0x14a614d85768a13) (w 0x112a28fc2710a3d 0x78416545298a52 0x138c17d859c8597 0x101623e8423080a)) (q (w 0x116c19c84bf08a9 0x3640b544bf88ae 0xd842a140d982ce 0x1940d144e383ba) (w 0xc8c11d849c8a87 0xc8e1ec845a8477 0x6fa11dc10d0475 0x42405a410d821a))) (q (q (w 0x5b40b88418816b 0x5b60eb85448213 0x5c62c685830741 0xdf41b9811f0279) (w 0xf660eb859a837f 0x682202c4050049 0x101424443438686 0x2ce059819c880b)) (q (w 0xdea19cc33908b5 0x1942cc411d823a 0x4a40d1819d01d2 0x127600f8023024a) (w 0x672079c10d01e5 0x40e09e8103020e 0x105a2a1c5430b31 0x11bc223843102de)))))) (q (q (q (q (q (w 0x1084194848082df 0xbc220bc489090a 0xd3c1bd42b7856e 0xbc617280e5004a) (w 0x476296811d03cd 0x43600b810d0339 0x941bd837d024a 0x9d2072c2e501ca)) (q (w 0xc820f3c3b305ce 0x12741ba823701e6 0xf6425f40f38272 0x85211bc3230b2a) (w 0xb9412b838f001e 0xc8c1d9823704e2 0xe840b7400f8532 0x14220b7c59b0382))) (q (q (w 0xe1c24e80f3002e 0x5e09c82e70712 0x3a4284810b0641 0x4742a5852d04aa) (w 0x9409c816f002e 0xe1c17381e70022 0xa6419183b30712 0x166a00bc00f053a)) (q (w 0x1654202817109ae 0xe242138387002e 0x3c14e82990646 0x47417880e4802f) (w 0x9342bd40e585ca 0x3940c880570a3e 0x95c1c78215023a 0x3c00b827105ca)))) (q (q (q (w 0xc8c1d98299053a 0x14a414b8389070e 0x4a4168400f8536 0x162c012401785aa) (w 0x15e16980d3013a 0xb4a069c12b06d1 0x39600b84ad0492 0x1274073818f0021)) (q (w 0x34c0ce4011823e 0x26604c809b05a6 0x26e07a831705ed 0x82c09280b30021) (w 0x154c09284b7000e 0x39400b8389019a 0x3c14e8299004a 0x48409282d28023))) (q (q (w 0x47c08d82d28167 0x442c48416819b 0xa7407280250166 0x1a008c00f0532) (w 0x3e417c84b70452 0x164c00880d386be 0x3c14c829d01ca 0x39e2c884168023)) (q (w 0x10c421583290831 0xe24074c0e7085a 0x46007801105c2 0xbe4140823b0685) (w 0x3ce1d3835f01f2 0x3c14c80110b26 0x3cc2a180988023 0x394012809f01ee))))) (q (q (q (q (w 0x3ec1b480568133 0x26400f80670112 0x9407980e6803f 0x4400f82e1084e) (w 0x26600782990712 0x19c04480fb01d1 0x4400f82e10132 0xe1c14c800f0712)) (q (w 0x91c12582d08023 0xecc0868374803f 0x941aa80b3019a 0xe1c16d801f01ca) (w 0x3c00880fd0712 0x39406980248133 0xb6c00f8099053a 0x122204cc00f0022))) (q (q (w 0xc941ce8483099e 0x141c07d8057034a 0x131c01280670112 0xb6c1c3801f0132) (w 0x4614d800f0022 0xbe202bc1dd0abd 0x21414a409986be 0x5aa04fc0cf0312)) (q (w 0x7842af40cd809e 0x4ec05880ec81a7 0x3960c281668163 0x10ba073c2f308d1) (w 0xb5a074c3f50916 0x149422540ed85c6 0x3de15783d281e7 0x3ee1da803f04c9)))) (q (q (q (w 0xeda023c04701c9 0x27406b40e581f6 0x27e170809e813b 0x14aa009c01309d5) (w 0x35e09783d1065a 0xa2a07dc1730829 0x6d41c283c900da 0x132c2678233029e)) (q (w 0x98405280ab0562 0x2bc06380ea81fb 0x31e14f84ac815f 0x3ae0b481670546) (w 0x115a085c255037d 0x96c222410d89f2 0x119414d810c8237 0x5c043826a823b))) (q (q (w 0x3d42aa4017803e 0xba410f4015802a 0x7dc111401f84ae 0x47e12c806304c6) (w 0x123c1da800b07f5 0x2e40ad803d007e 0x57403f82b9059a 0x5dc164838102c2)) (q (w 0xcac06b400b817a 0x132c03982fd09b6 0xa94012403d899e 0xe7408c83a0807f) (w 0x9cc006801e80ff 0x2e60c28510803f 0x2f622681470871 0x35e06782df08e9)))))))) (q (q (q (q (q (q (q (w 0x4a618a825506e5 0x145200bc211002d 0xaac012412b8572 0x4e60eb852e825f) (w 0xbdc17c82350455 0xabc15a80c28277 0xcc411f836c829f 0xd341a7802482b7)) (q (w 0x154013802e82df 0xa9c012402780a6 0x2241d2402f854a 0x1562b6802e80a7) (w 0xa9402a836f0ad5 0x10e412c843a80ab 0x32606484a282e3 0x68c0de802d00d5))) (q (q (w 0xd9c2ad81250a3a 0x76c1d2824b04fe 0x6261308482805b 0x110424385590741) (w 0x3ae02480ea831f 0xaec12184ff07a9 0x1344020837f0702 0x2e0bb800b08fe)) (q (w 0xfe2a081e3007d 0x1aa001c00300d5 0x1a40034005800a 0xc601880068083) (w 0x56a003c04b000d 0xa6c016404b855e 0x1a61f580c2805b 0x1ae1d48541005d)))) (q (q (q (w 0x212061c4f70b01 0x2162b080cf05be 0x56e18d80cb022d 0x5942b8805303c9) (w 0x15602a834b0626 0x7c20b2c2e909dd 0xe920bbc1cb0116 0x204002403f807e)) (q (w 0x20400140058afe 0xc0422e4003800a 0x20628d8116800b 0x6461d784f1005d) (w 0x16a097c2a9025d 0x8840fc8031008a 0x2bc12b8273077a 0x4b41bc4045801a))) (q (q (w 0x15e02b802e80b7 0x157c01740af875a 0x6d60ee802e825b 0x16120dfc3d30869) (w 0x11c20eec53d07e2 0x7720f0c47307e6 0x2bc22581e104b2 0x11aa057c29b09ca)) (q (w 0xeb41d241dd89ea 0x151c16d80ae83c3 0x42421381e1070e 0x15340ee40af81b6) (w 0x78405784270542 0xb8420e40af89ca 0x2bc1d683a50a8e 0xbc0698436815f))))) (q (q (q (q (w 0x44401240d3875a 0x34a029c2a500a6 0xeb402940af815e 0x4260da83a481a7) (w 0xeb408480d30849 0xe6c08e838481a7 0x2bc06982a10a1a 0x67422540af8712)) (q (w 0x15cc1c981a50356 0xe8c1c384270a7e 0xbc1b0812506b2 0xd9401740af815e) (w 0x446199833a81a7 0xdda02bc3a900ad 0x12ca059c0b30a9e 0xcfc1ce41ab85c6))) (q (q (w 0xd2417b41b58266 0x78624a842683bb 0x920f1c3430049 0x7960ce81d903ae) (w 0xe12059c0b305ed 0x125422f41e784f2 0xabc0f3845883ef 0x140ee845b001e)) (q (w 0x66425d80ef03ee 0x124c0e384c905f6 0x2bc23240ef8282 0xc3c1e640ef81de) (w 0x6661ca83910366 0x66414482870799 0x77600283908333 0x11940c784950b1d)))) (q (q (q (w 0x2dc0f9843683cf 0x119417081e708ea 0xe1c057809f084e 0x7ae0f583a083cf) (w 0x114a0f9c5650989 0x81400541f78786 0xfe1a5803e8017 0x7e61bc85690279)) (q (w 0xeda0acc15904cd 0xa2a108c309060e 0x6e41a1421580e6 0x15942a480248373) (w 0xf3c246422b8986 0x76c06684b0846b 0x8d611a8222819b 0x10e047804300b1))) (q (q (w 0x62c043808301b1 0x123202cc1db0596 0xd241ba4083866a 0xba4022408785b6) (w 0x834128821e808b 0x3661e683ee811f 0x1a2095c12b02bd 0x1dc00140018002)) (q (w 0x1a61d583508007 0x16203bc1210139 0x13c409740598756 0xbdc2a78378813b) (w 0x6600c810a82bf 0xec13d82070469 0xabc03e80bb0412 0x1f60e684368077)))))) (q (q (q (q (q (w 0x42e099831f07a1 0x107405d83bb076e 0xa1c144846508b6 0x3c22c84c90317) (w 0x4342664207815e 0x9c4137845508ae 0x10da086c3b30a46 0x81c0868209897a)) (q (w 0x119422d800f0646 0x2be29f800f815e 0x1ac08480d30059 0x5240ae402d8752) (w 0x72c24640938126 0x30e18f80c281a7 0x68a084c30f078d 0x4ba001c1e50006))) (q (q (w 0x2ba086c51d01f2 0x27e1c48429013e 0x162057c5330a15 0x118a02cc1db00d2) (w 0x1a61c38427001e 0x7041d38103010d 0xe4c1d082fb000a 0x125422f81af0766)) (q (w 0x117c02c846308ca 0xe1c2318427092a 0xbe202cc069013e 0x109a034c077048a) (w 0x14fc162800f801e 0xb4403482d280ef 0xd241d982db0252 0x1a40f0845e80d3)))) (q (q (q (w 0x164008807708b6 0x14fc00781e70a7e 0xe2407e8428801f 0x3e29f800f08ba) (w 0x14fc00780ef0895 0xa6c22c400f884e 0x6740aa838c8023 0x76c0b3816b0242)) (q (w 0xe3202cc02f001e 0x5540664069801e 0x14ec1508069030a 0xa6c01180030242) (w 0xe017805903b6 0x2f201fc3af007d 0xabc1c281bf099a 0x3ec22140598866))) (q (q (w 0x139a03bc00f081e 0x21e0fb846d04b2 0x56202cc17100b1 0x2f41c2409f840a) (w 0x27c0df844881df 0x164157811d01de 0x166150829b0736 0x3dc222811b0729)) (q (w 0xbc2818568813f 0xebc13982ad0122 0x27c142803504ae 0xa8414d845904b2) (w 0xa940ef805500b2 0xba01ac03f075e 0x2f424c841f02ca 0x95c15080350872))))) (q (q (q (q (w 0x70415281df00b2 0x77c225803f075e 0xa940ef8087054a 0xa8401f829b08b2) (w 0x7ec09d4035801e 0x12b409180a70132 0x16614d8089005e 0xe1415982b501c9)) (q (w 0xe4c26a8311061e 0x11ec0e081a902ea 0x113c21e814708f2 0x8402c846704b2) (w 0xd41a582a1007e 0x644007829b08b2 0xebc0c880548043 0x841d783a4806b))) (q (q (w 0x1182010c34b006a 0x3c0c94035801e 0x15600780e2807f 0x3a202cc00f0209) (w 0x61c0b4400f801e 0x12608b80cb0092 0x14a043c02108c9 0xb7404740538752)) (q (w 0xb60c8802c8113 0x112047c17302ed 0x89c22c4045830a 0x26611484588123) (w 0x116204fc28d08b1 0xa4422c40a7851e 0x32e14b8458817b 0x1162071c29908b1)))) (q (q (q (w 0x89422c40e5853a 0x19e033845881d3 0x1162032c06508b1 0x10422c40ef8502) (w 0x3de14184588083 0x2e618d81270171 0x126a017c4e3005d 0x4b207dc35b0752)) (q (w 0x2f400d40fd8752 0xb7c09e409f813e 0xd4c1bc8373020e 0x146a011c02304a6) (w 0x6a05ec0250aca 0x20a00dc2f50122 0x26417a4083866e 0x26426980408133))) (q (q (w 0x724069404180ca 0x34e27684508133 0x5ba081c1810819 0x3dc020c04100ce) (w 0x29403640678122 0x34c250812a80db 0x29623584770882 0x117a069c1c507f1)) (q (w 0x41622e846509b2 0x125a083c1150689 0x38c01280f903ae 0xc6400d411581ca) (w 0x3e1c5800e8037 0x80401b805502cd 0x116c08a84fd0a16 0xcbc22b844b086e))))))) (q (q (q (q (q (q (w 0x9201bc1c1064a 0x1561af835d01ca 0xe7208ac1390049 0xde0e681c7006e) (w 0xc9424b80f9022d 0x117c1d081c1006e 0xe840e3844b020a 0x1940f14037873a)) (q (w 0x6c07280e3037a 0x119200ac055002a 0x6d41db401b806e 0x49429681a2806f) (w 0x9ac076857f000e 0xb8c1518117002e 0x1e107826d0192 0x37200bc0e30049))) (q (q (w 0x6ac02ac41d0152 0x7421b83eb018a 0x9640a18133097a 0x10a422d817b002a) (w 0xcd419b838b08ae 0x41400d8325065e 0x15e401a839d08be 0x3fc0f7401588ca)) (q (w 0x2dc02a40c583e2 0x83c22f84c105b2 0x6c00a80070716 0x1561078080800f) (w 0x119400385190739 0xcbc02a82c6800f 0x117c1fe839d064a 0x1194003801b002a)))) (q (q (q (w 0x1382007c00f000f 0x3c1c581030092 0x1e01a8007002a 0x15740f6825500b5) (w 0x1192007c399034a 0xac422e40158412 0x4a416f815e8037 0xa4c1cc855d04aa)) (q (w 0xc4c1d883a70136 0x19c08940498692 0x15618983b1014e 0xc9404d8293001d) (w 0x3e18983b1073e 0xe5c0328343002d 0x8f202dc0e5063a 0xb3c0ff805901d2))) (q (q (w 0x6406880bd03f2 0x157401180b504aa 0x14d402d83990376 0xec405380e50aca) (w 0x33c05740198716 0x18c02f827c8047 0xc0c177833d006e 0x1074290839d060a)) (q (w 0xac422b82590046 0x8aa011c1cf0382 0x16616f80cf049e 0x54c1c1807104b9) (w 0xc0c1db81ad02a2 0x16420e80a90a42 0x70401180ab036a 0x10a4158817b0742))))) (q (q (q (q (w 0x641c5819708ba 0x660038015057e 0xe72011c00901bd 0x115200cc0190672) (w 0x16622d84570806 0x112a00cc01908c9 0x10a402480d702f2 0x45c22b40498716)) (q (w 0x16e1168145023e 0x16c1c2806d02a1 0xa4c1cc81a50aba 0xf540e083cf0a02) (w 0xc7c134800f091a 0x65c02a859d0266 0x143418982ed0762 0x10a40bd804908b6))) (q (q (w 0x5400c82bf0716 0x1e01a8465000e 0xf8c0cd80610001 0x1542000c14701a6) (w 0x3e02980fd06c6 0x117a00cc3dd08b9 0x62024c41d09b6 0x472029c00701f6)) (q (w 0xe6c02980558542 0x1c02b838b084a 0x116c09f850e80a7 0xe6c08e845d086e) (w 0x14c1c580070852 0x13ca02bc0070542 0x113c0d381c30002 0xad415982af087a)))) (q (q (q (w 0xa8408e80a5070a 0x15c010802f084a 0x10a40bd80110736 0x6029838b000e) (w 0x101c1cd80550709 0xb42258141001e 0xe2c214800100d6 0x1a4000c035000e)) (q (w 0x1942818040800f 0x20c25584e8801f 0x464083402d891a 0xe841ce83c10406) (w 0x404145402f84b2 0x10603982c10466 0xd2412b82dd0165 0x15613b82f280a7))) (q (q (w 0xdc4070821703f9 0x15e08081310586 0xedc175813307a1 0x1cc253828700ae) (w 0x15e25c830b0726 0x16e29b822f09d5 0x17e09983c70059 0x16e1c9807300b5)) (q (w 0x88c0a7802902c1 0xf541e783b907d2 0xe0415981d5005a 0x40413082c106fe) (w 0x12e414381d30616 0x74c253828700be 0x12e4185839300e6 0xf0403f81068053)))))) (q (q (q (q (q (w 0xb612c839d0952 0x33202fc30d04bd 0x186067853b030e 0x18e0858531076d) (w 0x6cc1f7806f0729 0xc7c13480c3003a 0x135406c80c4803b 0xd0400e807b03a2)) (q (w 0x19613484f7055e 0xc82033c3110211 0x423140698002 0x6000800280d7) (w 0x39400780e30229 0x1b626b819e8007 0x1be108825f076d 0x442026c1d90099))) (q (q (w 0x2fc26f81610072 0x5e07280168073 0x5a038c0f5013d 0x17c1e2407b82da) (w 0x1374220407f894e 0x3c2040c46b0826 0xbfc15b80c109be 0x534003409b864e)) (q (w 0x8400280f2814b 0x1ac03a806b0af2 0x15941ab802480eb 0x29c0188042814f) (w 0x7c0ca80890416 0xb74139818d001a 0x1a200fc00704ae 0x3405882210472)))) (q (q (q (w 0x1c12b8273031a 0x11940178456801b 0x4cc03f402f88aa 0x10e0bf841c8063) (w 0xcc00f85030019 0x15a006c00705be 0x7e20e84650836 0xce03a800f00d9)) (q (w 0x1a6003818d0109 0x3dc00b80910371 0x43c007809f00db 0x6c020407f800e) (w 0x141c981dd0083 0x1ac03a807f010b 0x14dc0ba801c80ff 0xdac21b845b0266))) (q (q (w 0x1c006804501b6 0x1a402c400d88ca 0x1194104800702b6 0x36035807f001a) (w 0xb740f981d9008d 0x1160d980c2803b 0x1a023c0710341 0x3c036401d803a)) (q (w 0xbec029800480b3 0x1041c940538722 0x1d40018069800a 0x7740d280328007) (w 0x1194001c003072a 0x16602c80068067 0x1b603a8285093e 0x694007804700b1))))) (q (q (q (q (w 0x1d4036839503ba 0x1060028040808f 0x1d4142805900d1 0xcc232804700a6) (w 0x2ec0314053801a 0xa1c20e845b0776 0x144402680c680c7 0x1a600381850636)) (q (w 0x116c0d881d10089 0x11603183950742 0x1d400e806d88ca 0x5600a8053001a) (w 0x6d401780b9022d 0x18c1628537076e 0x760038289050e 0xb1426580eb005d))) (q (q (w 0x1c0c2801d008a 0x341b5803308ca 0x1ac2328209002a 0x560c88074801b) (w 0x7d4051400d801a 0x984200814b096a 0x10dc22d845d0b2e 0xa1c1448385083a)) (q (w 0x7600284070722 0x1a017c18d000d 0x6dc00340338306 0x14e0ab8006808b) (w 0x1a031c0a50159 0x129400340718ac2 0x1fe0528562800f 0x1d2013c0a5004d)))) (q (q (q (w 0x3427d406980d2 0x1fc04c80928113 0xb041a0804b078e 0x10dc286845b02ea) (w 0x34143828908be 0x1192051c3910123 0x10dc0ba80290542 0x3422f80db00d2)) (q (w 0xa8400f40a58196 0x32c03480a508be 0x1ec03a401f801a 0x44191402f805e) (w 0x3422f4069801a 0x296006832280f7 0x1a2053c0750002 0x22406d80a70146))) (q (q (w 0xcc400581fc8147 0x115c22d843706e2 0xa1c14481350092 0x29400083910122) (w 0x3403a806900f6 0x2e0518089003e 0xbc008800d031d 0xf2c03182c2801b)) (q (w 0x4cc10a80830462 0x24c1c98537073e 0x10dc03e81750722 0xbc06d801108ca) (w 0xe42006c00d0112 0x1ec006841d00b6 0x115a006c07b0616 0x135c038402f803e))))))))) (q (q (q (q (q (w 0x15c20e400b8016 0x1ec00580430093 0x1d40008465001a 0x144c0a781368017) (w 0x5d41f083850a4e 0x992021c3930362 0x2640f8808d00f2 0x136c09a84eb0482)) (q (w 0x7c28280510086 0xfa41ed83c7076e 0x6c41df83df0792 0xa2403d805f0726) (w 0x2c21b81750722 0x1ac0068089005e 0x360c080648017 0xe1412c827701cd))) (q (q (w 0xd0403f8097012a 0x7e14482870582 0x1044232800d08b5 0xc8c06d836b0016) (w 0x14140868436801b 0x1fc04b83850072 0xe4c1a081a5078e 0x17c25c82c10512)) (q (w 0x13ec286845b0302 0x2c03a841108be 0x34010801101b6 0x1400f81dc805f) (w 0xe600a800c803f 0x6c41e683ed0135 0x117c22d845d086e 0x8741c88073050e)))) (q (q (q (w 0xbc00280010072 0x1d40cb800d0022 0xbe0228408801b 0xe6006806d0195) (w 0x3c02c802f013d 0x62c01d400f80ea 0x116c20e845709ee 0x3c28284650822)) (q (w 0xbb4006800b0072 0xc023402f8646 0xe42001c465001a 0x1400680030316) (w 0x145c2414003805e 0x86c211847d090e 0x3401780050006 0xebc04e85048007))) (q (q (w 0x1d40108001003a 0x760018011001a 0x12341eb808b004d 0xf1c1e48013042e) (w 0x12c29c84eb00ba 0x104422d841d0362 0xe4c143828908be 0x2c20584fb0722)) (q (w 0x740018011001a 0x35c10480868007 0x7ac0be400d8006 0xf5c10c8027057a) (w 0x2403383c907ee 0x7a41d0401d861e 0xa1c1e483d7004e 0x14c400e83910726))))) (q (q (q (q (w 0x115c25784550012 0x119420e802d0a6e 0x34205800f0822 0xc162800b05da) (w 0x36042800986d6 0x6c4232803708b9 0x774039800d050e 0x2600480050726)) (q (w 0x1192006c2eb0061 0x84c0b18325073e 0x5b402681c1004a 0x1d4019800700e2) (w 0xa421b40078006 0x24065846508be 0x1c005807701b6 0x5b42c38024800f))) (q (q (w 0x1d4019807103b2 0xe9c00b400f819e 0x7603a800305f6 0x3e41a180ef05f1) (w 0x6942838567002e 0x1d4001801d0726 0x6c40068464803b 0x13ec04083930a62)) (q (w 0x24003800f003a 0x772006c00b0006 0x24006821d0082 0x3c00d801e801f) (w 0x1e06d8007001a 0x102c232804908bd 0x24005801d001b 0xd0c00b400f800e)))) (q (q (q (w 0x3540eb816a803b 0x2c00e804f002e 0x62200bc0cb00ea 0xac02980a1087e) (w 0x1d400b803f003a 0x2410e81a5000e 0x340058003001e 0x1e0058009000e)) (q (w 0x10c21b4009802a 0xa84282845700c2 0xedc0d2807501b6 0xf241ed83c707ce) (w 0x6cc008805f0362 0x8c009400d8726 0x13ac26d8241068e 0xf1c1ff800d083a))) (q (q (w 0x6cc0d8818100be 0x13ec208845f0726 0x441cd82c505da 0x240058003000e) (w 0x6404a80548007 0x10dc00d83e100c6 0xf9422e845f0922 0x41c881b10332)) (q (w 0x1c03a80110726 0x3600180050012 0x3409a808f0079 0x117421b81b100de) (w 0x1cc143841108be 0x1400083930722 0x1c00880090006 0xd4035800b00ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2443520 : (runProg 5 (evenMask 217) (s2443520,get4 s2443520 0) p2443520).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h42 h44 h48 h50 h52 h58 h59 h61 h64 h106 h111 h114 h122 h123 h125 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have u112 := (R (R (R Z4115 u42 42) u48 48) u106 106)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2443520 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1746,Z3823,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u71 Z723 71),(R u111 Z2317 111),Z4160,(R u71 Z723 71)⟩,⟨(R u6 Z1074 6),(R u50 Z2758 50),(R u6 Z1074 6),(R u6 Z1074 6)⟩,⟨(R u32 Z1394 32),(R u57 Z2927 57),(R u32 Z1394 32),(R u32 Z1394 32)⟩⟩,⟨⟨(R u71 Z312 71),Z1851,Z4046,(R u71 Z312 71)⟩,⟨Z845,(R u112 (R u111 Z2414 111) 112),Z845,Z845⟩,⟨(R u71 Z1148 71),(R Z2804 u114 114),(R u71 Z1148 71),(R u71 Z1148 71)⟩,⟨(R (R Z1479 u89 89) u125 125),(R (R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64) u191 191),(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩⟩,⟨⟨Z493,(R u7 Z1968 7),Z4073,Z493⟩,⟨Z916,(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z916,Z916⟩,⟨(R u57 Z1223 57),Z2823,(R u57 Z1223 57),(R u57 Z1223 57)⟩,⟨Z1534,Z3328,Z1534,Z1534⟩⟩,⟨⟨Z599,(R u57 Z2083 57),(R (R Z4120 u42 42) u106 106),Z599⟩,⟨(R (R Z977 u52 52) u148 148),Z2682,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,⟨(R (R Z1346 u59 59) u155 155),Z2847,(R (R Z1346 u59 59) u155 155),(R (R Z1346 u59 59) u155 155)⟩,⟨Z1578,Z3489,Z1578,Z1578⟩⟩⟩,⟨⟨⟨Z161,Z1763,Z3868,Z161⟩,⟨(R u111 (R u71 Z732 71) 111),Z2339,Z4167,(R u111 (R u71 Z732 71) 111)⟩,⟨(R u70 Z1100 70),Z2762,(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨Z1410,(R u122 (R u121 Z2976 121) 122),Z1410,Z1410⟩⟩,⟨⟨(R u1 Z379 1),Z1895,(R (R Z4052 u42 42) u106 106),(R u1 Z379 1)⟩,⟨(R u50 Z860 50),(R u111 Z2425 111),(R u50 Z860 50),(R u50 Z860 50)⟩,⟨(R u71 Z1155 71),Z2808,(R u71 Z1155 71),(R u71 Z1155 71)⟩,⟨(R u32 Z1485 32),(R u112 Z3293 112),(R u32 Z1485 32),(R u32 Z1485 32)⟩⟩,⟨⟨Z510,(R u71 Z2003 71),Z4078,Z510⟩,⟨Z928,(R (R (R Z2616 u52 52) u59 59) u179 179),Z928,Z928⟩,⟨(R u57 Z1231 57),Z2833,(R u57 Z1231 57),(R u57 Z1231 57)⟩,⟨(R u32 Z1539 32),Z3375,(R u32 Z1539 32),(R u32 Z1539 32)⟩⟩,⟨⟨Z625,(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),Z4127,Z625⟩,⟨Z1000,Z2692,Z1000,Z1000⟩,⟨(R (R Z1372 u89 89) u123 123),Z2856,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,⟨(R u32 Z1590 32),Z3501,(R u32 Z1590 32),(R u32 Z1590 32)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1786,(R (R Z4021 u42 42) u106 106),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u112 Z778 112),(R u112 Z2359 112),(R u112 Z778 112),(R u112 Z778 112)⟩,⟨(R u7 Z1116 7),(R u50 Z2771 50),(R u7 Z1116 7),(R u7 Z1116 7)⟩,⟨(R Z1422 u96 96),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R Z1422 u96 96),(R Z1422 u96 96)⟩⟩,⟨⟨Z450,(R u6 Z1923 6),Z4062,Z450⟩,⟨Z882,(R u57 (R u50 Z2493 50) 57),Z882,Z882⟩,⟨Z1176,Z2812,Z1176,Z1176⟩,⟨(R u32 Z1496 32),(R u112 Z3304 112),(R u32 Z1496 32),(R u32 Z1496 32)⟩⟩,⟨⟨Z527,Z2043,Z4086,Z527⟩,⟨Z935,(R (R Z2641 u113 113) u123 123),Z935,Z935⟩,⟨(R (R Z1291 u58 58) u154 154),Z2837,(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,⟨(R u32 Z1544 32),Z3382,(R u32 Z1544 32),(R u32 Z1544 32)⟩⟩,⟨⟨(R u6 Z651 6),(R u112 Z2266 112),Z4135,(R u6 Z651 6)⟩,⟨(R Z1025 u5 5),(R (R Z2722 u61 61) u181 181),(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨(R u32 Z1380 32),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u32 Z1380 32),(R u32 Z1380 32)⟩,⟨(R (R (R u32 Z1612 32) u64 64) u160 160),Z3613,(R (R (R u32 Z1612 32) u64 64) u160 160),(R (R (R u32 Z1612 32) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R Z1823 u44 44) u52 52) u164 164),Z4032,(R u70 Z279 70)⟩,⟨(R u65 Z821 65),(R u112 (R u111 Z2410 111) 112),(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R u7 Z1130 7),Z2787,(R u7 Z1130 7),(R u7 Z1130 7)⟩,⟨(R (R Z1450 u61 61) u157 157),(R Z3208 u125 125),(R (R Z1450 u61 61) u157 157),(R (R Z1450 u61 61) u157 157)⟩⟩,⟨⟨Z480,(R u70 Z1950 70),Z4067,Z480⟩,⟨Z902,(R u57 Z2502 57),Z902,Z902⟩,⟨Z1196,Z2817,Z1196,Z1196⟩,⟨Z1513,Z3319,Z1513,Z1513⟩⟩,⟨⟨Z575,(R u57 Z2076 57),(R (R Z4114 u42 42) u106 106),Z575⟩,⟨(R Z947 u67 67),(R (R Z2646 u113 113) u123 123),(R Z947 u67 67),(R Z947 u67 67)⟩,⟨Z1336,Z2841,Z1336,Z1336⟩,⟨Z1572,Z3390,Z1572,Z1572⟩⟩,⟨⟨(R u7 Z691 7),Z2283,Z4155,(R u7 Z691 7)⟩,⟨Z1045,(R (R Z2752 u113 113) u125 125),Z1045,Z1045⟩,⟨(R u32 Z1386 32),Z2909,(R u32 Z1386 32),(R u32 Z1386 32)⟩,⟨(R u65 Z1670 65),Z3696,(R u65 Z1670 65),(R u65 Z1670 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1751,Z3825,(R u65 Z31 65)⟩,⟨(R u111 (R u71 Z727 71) 111),(R (R Z2327 u105 105) u125 125),Z4161,(R u111 (R u71 Z727 71) 111)⟩,⟨(R u70 Z1086 70),(R u50 Z2759 50),(R u70 Z1086 70),(R u70 Z1086 70)⟩,⟨Z1403,(R u57 Z2928 57),Z1403,Z1403⟩⟩,⟨⟨(R u71 Z313 71),(R Z1875 u5 5),Z4047,(R u71 Z313 71)⟩,⟨(R u50 Z849 50),(R u112 (R u111 Z2415 111) 112),(R u50 Z849 50),(R u50 Z849 50)⟩,⟨(R u71 Z1150 71),(R Z2805 u114 114),(R u71 Z1150 71),(R u71 Z1150 71)⟩,⟨(R (R Z1480 u89 89) u125 125),(R u111 Z3257 111),(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩⟩,⟨⟨Z501,(R u7 Z1977 7),Z4074,Z501⟩,⟨(R Z921 u3 3),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),(R Z921 u3 3),(R Z921 u3 3)⟩,⟨(R u57 Z1225 57),Z2824,(R u57 Z1225 57),(R u57 Z1225 57)⟩,⟨(R u32 Z1535 32),Z3351,(R u32 Z1535 32),(R u32 Z1535 32)⟩⟩,⟨⟨(R Z601 u5 5),(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),(R (R Z4121 u42 42) u106 106),(R Z601 u5 5)⟩,⟨Z986,Z2683,Z986,Z986⟩,⟨Z1365,Z2849,Z1365,Z1365⟩,⟨Z1579,Z3491,Z1579,Z1579⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z1775,Z4015,(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨(R u32 Z745 32),(R (R Z2351 u42 42) u48 48),(R u32 Z745 32),(R u32 Z745 32)⟩,⟨(R u70 Z1102 70),(R u50 Z2764 50),(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨Z1411,(R u122 (R u121 Z2979 121) 122),Z1411,Z1411⟩⟩,⟨⟨(R u65 Z399 65),(R Z1900 u69 69),Z4058,(R u65 Z399 65)⟩,⟨(R u50 Z863 50),(R u111 Z2427 111),(R u50 Z863 50),(R u50 Z863 50)⟩,⟨(R u71 Z1156 71),Z2809,(R u71 Z1156 71),(R u71 Z1156 71)⟩,⟨Z1488,Z3295,Z1488,Z1488⟩⟩,⟨⟨Z516,(R u111 (R u71 Z2004 71) 111),(R (R Z4079 u42 42) u106 106),Z516⟩,⟨Z929,(R (R (R Z2618 u52 52) u59 59) u179 179),Z929,Z929⟩,⟨(R u57 Z1232 57),Z2834,(R u57 Z1232 57),(R u57 Z1232 57)⟩,⟨(R u32 Z1540 32),Z3376,(R u32 Z1540 32),(R u32 Z1540 32)⟩⟩,⟨⟨(R Z628 u69 69),(R (R Z2220 u105 105) u123 123),Z4128,(R Z628 u69 69)⟩,⟨Z1001,(R Z2699 u114 114),Z1001,Z1001⟩,⟨(R (R Z1374 u89 89) u123 123),Z2859,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,⟨(R u32 Z1595 32),Z3505,(R u32 Z1595 32),(R u32 Z1595 32)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1789,Z4028,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u1 Z795 1),(R u112 Z2369 112),(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R u7 Z1118 7),Z2781,(R u7 Z1118 7),(R u7 Z1118 7)⟩,⟨(R Z1426 u96 96),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R Z1426 u96 96),(R Z1426 u96 96)⟩⟩,⟨⟨Z459,(R u6 Z1925 6),Z4063,Z459⟩,⟨(R (R Z896 u66 66) u114 114),(R u57 (R u50 Z2496 50) 57),(R (R Z896 u66 66) u114 114),(R (R Z896 u66 66) u114 114)⟩,⟨(R u32 Z1178 32),Z2813,(R u32 Z1178 32),(R u32 Z1178 32)⟩,⟨(R u32 Z1497 32),(R u112 Z3307 112),(R u32 Z1497 32),(R u32 Z1497 32)⟩⟩,⟨⟨(R (R Z552 u44 44) u140 140),(R u112 Z2045 112),Z4087,(R (R Z552 u44 44) u140 140)⟩,⟨Z937,(R (R Z2642 u113 113) u123 123),Z937,Z937⟩,⟨(R (R Z1295 u58 58) u154 154),Z2838,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,⟨Z1552,Z3384,Z1552,Z1552⟩⟩,⟨⟨(R u6 Z653 6),(R u112 Z2267 112),Z4136,(R u6 Z653 6)⟩,⟨Z1032,(R (R Z2725 u61 61) u181 181),Z1032,Z1032⟩,⟨(R u32 Z1381 32),Z2906,(R u32 Z1381 32),(R u32 Z1381 32)⟩,⟨(R (R (R u32 Z1613 32) u64 64) u160 160),Z3633,(R (R (R u32 Z1613 32) u64 64) u160 160),(R (R (R u32 Z1613 32) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R (R Z1825 u44 44) u52 52) u164 164),Z4033,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u65 Z824 65),(R u112 (R u111 Z2411 111) 112),(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R u71 Z1142 71),Z2788,(R u71 Z1142 71),(R u71 Z1142 71)⟩,⟨(R (R Z1451 u61 61) u157 157),Z3211,(R (R Z1451 u61 61) u157 157),(R (R Z1451 u61 61) u157 157)⟩⟩,⟨⟨Z481,(R u70 Z1951 70),Z4068,Z481⟩,⟨Z905,(R u57 Z2503 57),Z905,Z905⟩,⟨Z1202,Z2819,Z1202,Z1202⟩,⟨Z1516,Z3320,Z1516,Z1516⟩⟩,⟨⟨Z577,(R u57 Z2078 57),(R (R Z4117 u42 42) u106 106),Z577⟩,⟨Z951,Z2678,Z951,Z951⟩,⟨Z1339,Z2843,Z1339,Z1339⟩,⟨Z1573,Z3415,Z1573,Z1573⟩⟩,⟨⟨(R u7 Z694 7),(R (R (R Z2297 u47 47) u61 61) u173 173),Z4156,(R u7 Z694 7)⟩,⟨Z1048,Z2753,Z1048,Z1048⟩,⟨(R u32 Z1388 32),Z2910,(R u32 Z1388 32),(R u32 Z1388 32)⟩,⟨(R u65 Z1679 65),Z3746,(R u65 Z1679 65),(R u65 Z1679 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1754,Z3854,(R u65 Z32 65)⟩,⟨(R u71 Z729 71),Z2329,Z4163,(R u71 Z729 71)⟩,⟨(R u70 Z1091 70),(R u50 Z2760 50),(R u70 Z1091 70),(R u70 Z1091 70)⟩,⟨Z1404,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z1404,Z1404⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1883,Z4048,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u50 Z854 50),(R u112 (R u111 Z2416 111) 112),(R u50 Z854 50),(R u50 Z854 50)⟩,⟨(R u71 Z1152 71),Z2806,(R u71 Z1152 71),(R u71 Z1152 71)⟩,⟨Z1481,(R (R Z3259 u123 123) u125 125),Z1481,Z1481⟩⟩,⟨⟨Z503,(R u71 Z1997 71),Z4075,Z503⟩,⟨(R Z924 u3 3),Z2594,(R Z924 u3 3),(R Z924 u3 3)⟩,⟨(R u57 Z1226 57),Z2829,(R u57 Z1226 57),(R u57 Z1226 57)⟩,⟨(R u32 Z1536 32),Z3372,(R u32 Z1536 32),(R u32 Z1536 32)⟩⟩,⟨⟨Z616,(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),(R (R Z4122 u42 42) u106 106),Z616⟩,⟨Z994,Z2690,Z994,Z994⟩,⟨(R (R Z1370 u89 89) u123 123),Z2850,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,⟨(R Z1581 u96 96),Z3495,(R Z1581 u96 96),(R Z1581 u96 96)⟩⟩⟩,⟨⟨⟨Z187,Z1778,Z4016,Z187⟩,⟨(R (R Z761 u8 8) u48 48),(R u112 Z2357 112),(R (R Z761 u8 8) u48 48),(R (R Z761 u8 8) u48 48)⟩,⟨(R u70 Z1103 70),Z2767,(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨Z1415,(R u122 (R (R Z2998 u106 106) u114 114) 122),Z1415,Z1415⟩⟩,⟨⟨(R u65 Z405 65),Z1905,Z4059,(R u65 Z405 65)⟩,⟨(R Z866 u2 2),(R u112 Z2487 112),(R Z866 u2 2),(R Z866 u2 2)⟩,⟨Z1163,Z2810,Z1163,Z1163⟩,⟨(R u32 Z1493 32),(R u112 Z3296 112),(R u32 Z1493 32),(R u32 Z1493 32)⟩⟩,⟨⟨Z519,(R (R Z2033 u8 8) u48 48),Z4080,Z519⟩,⟨Z931,(R (R (R Z2619 u52 52) u59 59) u179 179),Z931,Z931⟩,⟨Z1269,Z2835,Z1269,Z1269⟩,⟨(R u32 Z1541 32),Z3378,(R u32 Z1541 32),(R u32 Z1541 32)⟩⟩,⟨⟨(R u6 Z642 6),(R u112 Z2254 112),Z4129,(R u6 Z642 6)⟩,⟨Z1003,Z2700,Z1003,Z1003⟩,⟨(R u32 Z1376 32),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u32 Z1376 32),(R u32 Z1376 32)⟩,⟨(R (R (R u32 Z1609 32) u64 64) u160 160),Z3524,(R (R (R u32 Z1609 32) u64 64) u160 160),(R (R (R u32 Z1609 32) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z1798 u67 67),Z4029,(R u70 Z277 70)⟩,⟨(R u1 Z798 1),(R u112 Z2371 112),(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R u7 Z1120 7),Z2782,(R u7 Z1120 7),(R u7 Z1120 7)⟩,⟨(R Z1427 u96 96),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R Z1427 u96 96),(R Z1427 u96 96)⟩⟩,⟨⟨(R (R Z469 u66 66) u106 106),(R u70 Z1941 70),Z4065,(R (R Z469 u66 66) u106 106)⟩,⟨(R (R Z897 u66 66) u114 114),(R u57 (R u50 Z2497 50) 57),(R (R Z897 u66 66) u114 114),(R (R Z897 u66 66) u114 114)⟩,⟨(R u32 Z1181 32),Z2814,(R u32 Z1181 32),(R u32 Z1181 32)⟩,⟨Z1500,Z3317,Z1500,Z1500⟩⟩,⟨⟨(R (R Z553 u44 44) u140 140),(R u112 Z2051 112),(R (R Z4102 u42 42) u106 106),(R (R Z553 u44 44) u140 140)⟩,⟨Z942,(R (R Z2644 u113 113) u123 123),Z942,Z942⟩,⟨(R u122 Z1308 122),Z2839,(R u122 Z1308 122),(R u122 Z1308 122)⟩,⟨Z1553,Z3385,Z1553,Z1553⟩⟩,⟨⟨(R u70 Z664 70),(R u112 Z2268 112),Z4153,(R u70 Z664 70)⟩,⟨Z1039,(R (R Z2747 u113 113) u125 125),Z1039,Z1039⟩,⟨(R u32 Z1382 32),Z2907,(R u32 Z1382 32),(R u32 Z1382 32)⟩,⟨(R u1 Z1644 1),Z3663,(R u1 Z1644 1),(R u1 Z1644 1)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1828,(R (R Z4037 u42 42) u106 106),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u65 Z830 65),(R u112 (R u111 Z2412 111) 112),(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R u71 Z1144 71),Z2793,(R u71 Z1144 71),(R u71 Z1144 71)⟩,⟨(R (R Z1476 u89 89) u125 125),(R (R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64) u191 191),(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩⟩,⟨⟨Z484,Z1952,Z4071,Z484⟩,⟨Z907,(R u50 Z2560 50),Z907,Z907⟩,⟨(R (R Z1210 u72 72) u96 96),Z2820,(R (R Z1210 u72 72) u96 96),(R (R Z1210 u72 72) u96 96)⟩,⟨Z1517,Z3321,Z1517,Z1517⟩⟩,⟨⟨Z579,(R u57 Z2080 57),(R (R Z4118 u42 42) u106 106),Z579⟩,⟨(R (R Z973 u52 52) u148 148),Z2679,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,⟨(R (R Z1344 u59 59) u155 155),Z2844,(R (R Z1344 u59 59) u155 155),(R (R Z1344 u59 59) u155 155)⟩,⟨Z1575,Z3443,Z1575,Z1575⟩⟩,⟨⟨(R u7 Z700 7),(R (R (R Z2302 u47 47) u61 61) u173 173),Z4157,(R u7 Z700 7)⟩,⟨(R Z1053 u69 69),(R u50 Z2754 50),(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨(R u32 Z1392 32),Z2911,(R u32 Z1392 32),(R u32 Z1392 32)⟩,⟨(R (R Z1715 u2 2) u42 42),Z3756,(R (R Z1715 u2 2) u42 42),(R (R Z1715 u2 2) u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1760,Z3866,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u111 (R u71 Z730 71) 111),Z2337,Z4164,(R u111 (R u71 Z730 71) 111)⟩,⟨(R u70 Z1097 70),Z2761,(R u70 Z1097 70),(R u70 Z1097 70)⟩,⟨Z1409,(R u122 (R u121 Z2973 121) 122),Z1409,Z1409⟩⟩,⟨⟨(R u1 Z370 1),Z1886,Z4049,(R u1 Z370 1)⟩,⟨(R u50 Z858 50),(R u112 (R u111 Z2418 111) 112),(R u50 Z858 50),(R u50 Z858 50)⟩,⟨(R u71 Z1153 71),Z2807,(R u71 Z1153 71),(R u71 Z1153 71)⟩,⟨(R u32 Z1482 32),Z3292,(R u32 Z1482 32),(R u32 Z1482 32)⟩⟩,⟨⟨Z506,(R u111 (R u71 Z2002 71) 111),Z4076,Z506⟩,⟨Z926,(R (R (R Z2615 u52 52) u59 59) u179 179),Z926,Z926⟩,⟨(R u57 Z1229 57),Z2832,(R u57 Z1229 57),(R u57 Z1229 57)⟩,⟨(R u32 Z1538 32),Z3373,(R u32 Z1538 32),(R u32 Z1538 32)⟩⟩,⟨⟨Z622,(R (R (R Z2194 u44 44) u59 59) u171 171),Z4126,Z622⟩,⟨Z999,Z2691,Z999,Z999⟩,⟨(R (R Z1371 u89 89) u123 123),Z2855,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,⟨(R Z1585 u96 96),Z3500,(R Z1585 u96 96),(R Z1585 u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1780,Z4017,(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u112 Z772 112),(R u112 Z2358 112),(R u112 Z772 112),(R u112 Z772 112)⟩,⟨Z1105,(R u50 Z2770 50),Z1105,Z1105⟩,⟨Z1421,(R Z3103 u123 123),Z1421,Z1421⟩⟩,⟨⟨(R (R Z446 u2 2) u42 42),(R u6 Z1920 6),Z4060,(R (R Z446 u2 2) u42 42)⟩,⟨Z873,(R u57 (R u50 Z2490 50) 57),Z873,Z873⟩,⟨(R u32 Z1172 32),Z2811,(R u32 Z1172 32),(R u32 Z1172 32)⟩,⟨(R u32 Z1494 32),(R u112 Z3298 112),(R u32 Z1494 32),(R u32 Z1494 32)⟩⟩,⟨⟨(R Z522 u67 67),(R (R Z2035 u8 8) u48 48),Z4084,(R Z522 u67 67)⟩,⟨Z933,Z2630,Z933,Z933⟩,⟨Z1274,Z2836,Z1274,Z1274⟩,⟨(R u32 Z1543 32),Z3380,(R u32 Z1543 32),(R u32 Z1543 32)⟩⟩,⟨⟨(R u6 Z648 6),(R u112 Z2255 112),Z4131,(R u6 Z648 6)⟩,⟨Z1004,Z2703,Z1004,Z1004⟩,⟨Z1378,(R (R (R Z2881 u52 52) u64 64) u184 184),Z1378,Z1378⟩,⟨(R (R (R u32 Z1610 32) u64 64) u160 160),Z3550,(R (R (R u32 Z1610 32) u64 64) u160 160),(R (R (R u32 Z1610 32) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1812,Z4031,(R u70 Z278 70)⟩,⟨(R u1 Z800 1),(R u112 (R u111 Z2409 111) 112),(R u1 Z800 1),(R u1 Z800 1)⟩,⟨(R u7 Z1129 7),Z2783,(R u7 Z1129 7),(R u7 Z1129 7)⟩,⟨Z1428,(R u122 Z3202 122),Z1428,Z1428⟩⟩,⟨⟨Z474,(R u70 Z1947 70),(R (R Z4066 u42 42) u106 106),Z474⟩,⟨Z898,(R u57 Z2499 57),Z898,Z898⟩,⟨(R Z1186 u8 8),Z2815,(R Z1186 u8 8),(R Z1186 u8 8)⟩,⟨Z1512,Z3318,Z1512,Z1512⟩⟩,⟨⟨Z570,(R u112 Z2054 112),(R (R Z4113 u42 42) u106 106),Z570⟩,⟨(R Z945 u67 67),(R Z2645 u123 123),(R Z945 u67 67),(R Z945 u67 67)⟩,⟨(R Z1316 u89 89),Z2840,(R Z1316 u89 89),(R Z1316 u89 89)⟩,⟨Z1571,Z3388,Z1571,Z1571⟩⟩,⟨⟨(R u70 Z667 70),Z2281,Z4154,(R u70 Z667 70)⟩,⟨Z1041,(R (R Z2748 u113 113) u125 125),Z1041,Z1041⟩,⟨Z1384,Z2908,Z1384,Z1384⟩,⟨(R u1 Z1653 1),Z3690,(R u1 Z1653 1),(R u1 Z1653 1)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1850,Z4038,(R u71 Z311 71)⟩,⟨(R (R Z840 u89 89) u113 113),(R u112 (R u111 Z2413 111) 112),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨(R u71 Z1146 71),Z2794,(R u71 Z1146 71),(R u71 Z1146 71)⟩,⟨(R (R Z1477 u89 89) u125 125),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩⟩,⟨⟨Z490,(R u7 Z1965 7),Z4072,Z490⟩,⟨Z913,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z913,Z913⟩,⟨(R u57 Z1220 57),Z2821,(R u57 Z1220 57),(R u57 Z1220 57)⟩,⟨(R Z1533 u96 96),Z3325,(R Z1533 u96 96),(R Z1533 u96 96)⟩⟩,⟨⟨Z587,(R u57 Z2081 57),(R (R Z4119 u42 42) u106 106),Z587⟩,⟨(R (R Z976 u52 52) u148 148),Z2680,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,⟨(R (R Z1345 u59 59) u155 155),Z2845,(R (R Z1345 u59 59) u155 155),(R (R Z1345 u59 59) u155 155)⟩,⟨Z1576,Z3472,Z1576,Z1576⟩⟩,⟨⟨(R u7 Z703 7),(R u111 Z2306 111),Z4158,(R u7 Z703 7)⟩,⟨(R u6 Z1071 6),Z2755,(R u6 Z1071 6),(R u6 Z1071 6)⟩,⟨(R u32 Z1393 32),(R u57 Z2926 57),(R u32 Z1393 32),(R u32 Z1393 32)⟩,⟨(R (R (R Z1743 u66 66) u106 106) u114 114),Z3820,(R (R (R Z1743 u66 66) u106 106) u114 114),(R (R (R Z1743 u66 66) u106 106) u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2443520 ok2443520)
