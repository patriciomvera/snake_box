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
private def s2313333 : Store4 := (node (node (node (node (node (lf 286725) (lf 102816082649251) (lf 16040714439) (lf 3211559)) (node (lf 1695919) (lf 270246767524986900) (lf 15101288655) (lf 1187847)) (node (lf 119307817394327) (lf 12684984476) (lf 130857723322570) (lf 128653061865496)) (node (lf 3422871587) (lf 40136872591368) (lf 62129655382064) (lf 139652339056726))) (node (node (lf 73733) (lf 11611234469) (lf 12470404365078690807826) (lf 3211601)) (node (lf 1812127763) (lf 1515577) (lf 1144037465285836958) (lf 1835015)) (node (lf 120407060603027) (lf 140200551866543) (lf 68727060930605) (lf 12214255668)) (node (lf 1368103) (lf 7969930299079227113608) (lf 679987) (lf 15436021862))) (node (node (lf 40134926082057) (lf 11879702699) (lf 14564384921) (lf 1089543)) (node (lf 702645114753925252) (lf 8120639513) (lf 6913024035) (lf 426001)) (node (lf 10805813403) (lf 13624713411) (lf 69826572574799) (lf 15033876534)) (node (lf 127005338427555) (lf 129206509461699) (lf 17248944352) (lf 127005338427555))) (node (node (lf 1679493) (lf 7583703081) (lf 14698504347) (lf 14630469637)) (node (lf 7895918115861830975622) (lf 104466155389082) (lf 1071984270166769830) (lf 16107044881)) (node (lf 1302683) (lf 56630687899719) (lf 132507192058063) (lf 139650460008506)) (node (lf 128104447402121) (lf 14027432133) (lf 3211535) (lf 128104447402121)))) (node (node (node (lf 9518817198302440767492) (lf 837765199746654370) (lf 12396716465226540220432) (lf 3162411)) (node (lf 270353) (lf 1499191) (lf 17114603735) (lf 11275395112)) (node (lf 7969714099905612644488) (lf 8523341883) (lf 130857655943338) (lf 11274715176)) (node (lf 1351717) (lf 128106595147973) (lf 141303419347153) (lf 131956025983066))) (node (node (lf 1122437) (lf 15906250925) (lf 14832672917) (lf 3277149)) (node (lf 3025491222364862709779) (lf 66524279136309) (lf 15101272273) (lf 15704342535)) (node (lf 120409073901723) (lf 860289795624386718) (lf 132507057873101) (lf 14630469684)) (node (lf 56628540137507) (lf 8560262142083443753096) (lf 8389492796) (lf 15704457322))) (node (node (lf 6198790635083801870468) (lf 11745452199) (lf 15101272217) (lf 1187973)) (node (lf 47832447000599) (lf 12416630936) (lf 7248560164) (lf 12483436602)) (node (lf 12684894365) (lf 4899512387) (lf 69826438324303) (lf 12214796342)) (node (lf 8486285992611741450374) (lf 1053955576194228418) (lf 3219847) (lf 8486285992611741450374))) (node (node (lf 918828892453732484) (lf 132503030849705) (lf 68725718605853) (lf 15435874309)) (node (lf 13745439023113) (lf 33539064504349) (lf 128108608430249) (lf 1015825)) (node (lf 1318945) (lf 127007486189767) (lf 140203773485287) (lf 128656283091016)) (node (lf 8560118005452542083208) (lf 1695823) (lf 3326223) (lf 8560118005452542083208)))) (node (node (node (lf 1204359) (lf 3020251173) (lf 132506252353737) (lf 3350935)) (node (lf 1319057) (lf 252231819058266134) (lf 14698602703) (lf 12214919222)) (node (lf 7969822190145161560200) (lf 8523341871) (lf 8389501035) (lf 119858042454056)) (node (lf 3020234789) (lf 119310502125705) (lf 141303419117745) (lf 15436873830))) (node (node (lf 73735) (lf 8707709976289488486564) (lf 5839142982) (lf 3162479)) (node (lf 84672462880915) (lf 66524279136297) (lf 17248821409) (lf 983047)) (node (lf 1286173) (lf 34088887451680) (lf 1957999) (lf 16107044916)) (node (lf 88859811120685952352403462) (lf 58829979607107) (lf 8523726910) (lf 16107143280))) (node (node (lf 368669) (lf 16040452263) (lf 1794139) (lf 425989)) (node (lf 47832447049751) (lf 279256166205636634) (lf 60480052543558) (lf 14362484822)) (node (lf 2214846487) (lf 13758931139) (lf 110620845065368920025317422) (lf 117660227125306)) (node (lf 252227970163589156) (lf 6241787981) (lf 3227913) (lf 252227970163589156))) (node (node (lf 1302673) (lf 3959857203) (lf 123709890977997) (lf 16107044869)) (node (lf 252219172996694036) (lf 4094074909) (lf 128108541313192) (lf 92369177608216)) (node (lf 123705863954589) (lf 7896134315035445444742) (lf 140203773452495) (lf 139651399532616)) (node (lf 10994520702001000833058) (lf 7449731147) (lf 3227927) (lf 10994520702001000833058)))) (node (node (node (lf 1597587) (lf 4094009381) (lf 5839151171) (lf 3342661)) (node (lf 1543675923) (lf 104465954168982) (lf 17114554527) (lf 13422878792)) (node (lf 10404368998033204142098) (lf 69823216672799) (lf 8389533805) (lf 131952670539816)) (node (lf 95119098552483) (lf 128106595131529) (lf 9445818464107209818288) (lf 1835132))) (node (node (lf 1122439) (lf 4228243499) (lf 14430036119) (lf 3342703)) (node (lf 10182728842672787832836) (lf 66524279119913) (lf 811075) (lf 17046757502)) (node (lf 6241394717) (lf 4765294659) (lf 62129856929839) (lf 102266795671606)) (node (lf 100617059377319) (lf 129206509478091) (lf 17114718399) (lf 17046683772))) (node (node (lf 1417361) (lf 3288719401) (lf 50583642456090) (lf 12483338298)) (node (lf 100615985504407) (lf 104466222637226) (lf 131407143297191) (lf 15435874321)) (node (lf 4228112407) (lf 47833655337027) (lf 140203907735787) (lf 128655343566906)) (node (lf 128104447402149) (lf 7315628109) (lf 3260685) (lf 128104447402149))) (node (node (lf 1433735) (lf 3691405347) (lf 15101305037) (lf 1015813)) (node (lf 84122774184073) (lf 68723570810925) (lf 495455339820105770) (lf 109961363914776)) (node (lf 2617548835) (lf 1646665) (lf 1974385) (lf 128657222615126)) (node (lf 129204361732267) (lf 13893198023) (lf 3211553) (lf 129204361732267))))) (node (node (node (node (lf 286727) (lf 129204361715875) (lf 1958095) (lf 3227943)) (node (lf 927837191354318982) (lf 252230719546621972) (lf 17114603739) (lf 10200743943)) (node (lf 119309428007063) (lf 1564735) (lf 130857723322538) (lf 10201530392)) (node (lf 11476967587) (lf 43985364631560) (lf 141303419363561) (lf 15034171482))) (node (node (lf 172037) (lf 12684992683) (lf 1777861) (lf 3342673)) (node (lf 3422740499) (lf 3825655861) (lf 1144037465017401502) (lf 1835143)) (node (lf 120409073885339) (lf 140200551866527) (lf 8389501005) (lf 12482723892)) (node (lf 56627600613411) (lf 8560226109437932765320) (lf 6577340466) (lf 15436054630))) (node (node (lf 79790579942186610048679940) (lf 11879702695) (lf 123709622509769) (lf 1106053)) (node (lf 1237015) (lf 66524279021593) (lf 7315677221) (lf 1187892)) (node (lf 10537361557) (lf 13624729795) (lf 69826572574767) (lf 126456051843126)) (node (lf 127005875298467) (lf 129207314800843) (lf 3162371) (lf 127005875298467))) (node (node (lf 1417373) (lf 91882494582086001678942224) (lf 120960977551514) (lf 14630821978)) (node (lf 7896026205551489900678) (lf 1548349) (lf 130857387475110) (lf 16107315312)) (node (lf 12819095703) (lf 56630687883331) (lf 132507192058031) (lf 119860189937736)) (node (lf 128104447385737) (lf 15906513101) (lf 3244303) (lf 128104447385737)))) (node (node (node (lf 1204357) (lf 1053937981860438178) (lf 132505178595529) (lf 3309867)) (node (lf 401425) (lf 30239992635415) (lf 15101255839) (lf 425991)) (node (lf 7969822190145161576596) (lf 4228309039) (lf 1941613) (lf 100066832859176)) (node (lf 2751766563) (lf 110514274869385) (lf 141303419347121) (lf 14630715482))) (node (node (lf 1220741) (lf 12684992677) (lf 1613973) (lf 3342685)) (node (lf 10134659219) (lf 3825655849) (lf 17248821465) (lf 15704580202)) (node (lf 120409073868947) (lf 1144019321196232862) (lf 132507057873069) (lf 1835060)) (node (lf 56628540203047) (lf 1663051) (lf 8389361724) (lf 15704490090))) (node (node (lf 7379382255801213173892) (lf 12819226795) (lf 14564270233) (lf 10201636888)) (node (lf 30238650327059) (lf 12416516248) (lf 6577225764) (lf 13422362641)) (node (lf 12684861589) (lf 5167980613) (lf 69826438324271) (lf 12214829110)) (node (lf 8486322024707295297670) (lf 5167996997) (lf 3227907) (lf 8486322024707295297670))) (node (node (lf 385055) (lf 132503030833321) (lf 1567303803656044572) (lf 15436128358)) (node (lf 18143619768329) (lf 68723570860085) (lf 132506789159081) (lf 1187964)) (node (lf 2214846489) (lf 127008023060679) (lf 131407411994831) (lf 131954818023496)) (node (lf 8560118009301034123400) (lf 5436465223) (lf 3195157) (lf 8560118009301034123400)))) (node (node (node (lf 1335431) (lf 3288703013) (lf 8265082710607389065360) (lf 3178821)) (node (lf 1450129) (lf 105015777091751) (lf 17114554583) (lf 12482723847)) (node (lf 1269787) (lf 8523341855) (lf 7315742797) (lf 15033761832)) (node (lf 3557105701) (lf 128107132035269) (lf 9445818464107210014928) (lf 15705309290))) (node (node (lf 188423) (lf 1433647) (lf 5839142934) (lf 3211631)) (node (lf 1220629) (lf 3825639465) (lf 9445746396616225063072) (lf 1106040)) (node (lf 1946378261) (lf 34088618950688) (lf 62129856929895) (lf 983092)) (node (lf 96218610196643) (lf 12175256455500821782594) (lf 1040446) (lf 139654083887216))) (node (node (lf 630829) (lf 16040583343) (lf 51133398278219) (lf 1089588)) (node (lf 84022336846697872777953286) (lf 270248416591036442) (lf 60480052543526) (lf 14630920282)) (node (lf 4228128799) (lf 13758963909) (lf 110621361578709332567638062) (lf 119859250413626)) (node (lf 252224121671548936) (lf 7315529805) (lf 3178765) (lf 252224121671548936))) (node (node (lf 1433745) (lf 3557187619) (lf 123709890977949) (lf 16107217008)) (node (lf 252215324504653832) (lf 8389107765) (lf 131957033337000) (lf 10200973336)) (node (lf 123705863954585) (lf 8486430125394151096454) (lf 140203773452463) (lf 119861129461846)) (node (lf 10994736874783114616866) (lf 7449731143) (lf 3277079) (lf 10994736874783114616866)))) (node (node (node (lf 1597603) (lf 7315234853) (lf 5839151123) (lf 3162443)) (node (lf 1812111379) (lf 101167352037526) (lf 17114521807) (lf 14362001415)) (node (lf 102815008792731) (lf 105015911309487) (lf 7584194637) (lf 11275272232)) (node (lf 92370051022980) (lf 128107668971721) (lf 9445818464106941382832) (lf 17047486590))) (node (node (lf 1237127) (lf 4228243495) (lf 118761685827734) (lf 3252619)) (node (lf 10268876947) (lf 66524279119897) (lf 811043) (lf 10201735192)) (node (lf 4093878293) (lf 5033730115) (lf 69826572574823) (lf 109963377180726)) (node (lf 127005338443943) (lf 120410282221763) (lf 140754603065534) (lf 127005338443943))) (node (node (lf 1679505) (lf 7583703087) (lf 50033282596890) (lf 13422362629)) (node (lf 118209782161559) (lf 104466222637210) (lf 130857454854342) (lf 15436226662)) (node (lf 1319071) (lf 56629748359235) (lf 132507192090831) (lf 131953878499386)) (node (lf 101716705222823) (lf 14027432139) (lf 3293453) (lf 101716705222823))) (node (node (lf 1695879) (lf 3691405331) (lf 15101304989) (lf 1089660)) (node (lf 101715094462613) (lf 68723570810909) (lf 486447590205374506) (lf 117657945423896)) (node (lf 2885984291) (lf 40136939708425) (lf 62129856946257) (lf 131955757547606)) (node (lf 102815948431523) (lf 1695947) (lf 3178789) (lf 102815948431523))))) (node (node (node (node (lf 286739) (lf 129205167055019) (lf 62127843418185) (lf 3309863)) (node (lf 1187857) (lf 270245118056103956) (lf 15101288607) (lf 10201653272)) (node (lf 101715094446217) (lf 4228341815) (lf 1071986469458493610) (lf 10201563160)) (node (lf 11476983971) (lf 43985364615176) (lf 141303419347177) (lf 126458467762266))) (node (node (lf 303109) (lf 15906218155) (lf 1777813) (lf 3227987)) (node (lf 5570224147) (lf 31339772813353) (lf 1144034166482518174) (lf 15435874311)) (node (lf 102815008776339) (lf 140200551833775) (lf 8389500973) (lf 13422362676)) (node (lf 56628003282983) (lf 8560262138234951729288) (lf 68726792364093) (lf 139653412798566))) (node (node (lf 79791760533807327459983364) (lf 12819243183) (lf 123709622509721) (lf 1187845)) (node (lf 47830433718291) (lf 101717107875993) (lf 7315431461) (lf 12215001142)) (node (lf 12684861595) (lf 111063963566275) (lf 69826438324327) (lf 128655075131446)) (node (lf 127005875364007) (lf 129207314768067) (lf 3187075) (lf 127005875364007))) (node (node (lf 1679517) (lf 97318524526761) (lf 1810525) (lf 1835013)) (node (lf 7896026205551422750854) (lf 4094124085) (lf 132506789404873) (lf 983057)) (node (lf 1302679) (lf 56630687948871) (lf 140203907735759) (lf 15034024008)) (node (lf 8560118009301034123428) (lf 15906611405) (lf 3260687) (lf 8560118009301034123428)))) (node (node (node (lf 1335429) (lf 1053944578930204834) (lf 132505178579145) (lf 3178801)) (node (lf 663569) (lf 279253966913945638) (lf 17114603727) (lf 1105972)) (node (lf 7969822186296669536392) (lf 4228309023) (lf 7584194667) (lf 102265856147496)) (node (lf 3557072931) (lf 119311039013063) (lf 141303419314385) (lf 14630748250))) (node (node (lf 1351813) (lf 15906218149) (lf 120960776175764) (lf 3318163)) (node (lf 10403094675) (lf 3825655833) (lf 15101272225) (lf 16107044871)) (node (lf 837756402579759250) (lf 4228358193) (lf 130307833036972) (lf 15435874356)) (node (lf 88858040197222780681601030) (lf 50033081278531) (lf 2089087) (lf 139653681234026))) (node (node (lf 7379454313395251101828) (lf 16040452267) (lf 123709622395033) (lf 11274616837)) (node (lf 47830836371475) (lf 1531963) (lf 7248314404) (lf 13422960712)) (node (lf 14832607389) (lf 11953832472922519257092) (lf 69826438291535) (lf 139650191573046)) (node (lf 1384489) (lf 7315497035) (lf 3350935) (lf 1384489))) (node (node (lf 647199) (lf 797232803100295312) (lf 1567320846287601692) (lf 15704342533)) (node (lf 31337759301641) (lf 68723570860077) (lf 131957033582792) (lf 17046683665)) (node (lf 2214830105) (lf 127008023044291) (lf 131407411994799) (lf 13422755912)) (node (lf 8560118009301034107016) (lf 7449747535) (lf 3227925) (lf 8560118009301034107016)))) (node (node (node (lf 1597575) (lf 4094042157) (lf 8855446076609906966672) (lf 3195205)) (node (lf 1712273) (lf 101717107859607) (lf 14698602655) (lf 12483354682)) (node (lf 50031738740763) (lf 69823216705591) (lf 7315742765) (lf 126455112319016)) (node (lf 3557138469) (lf 114912455598217) (lf 9445818464107210014896) (lf 16107962480))) (node (node (lf 319495) (lf 3288719399) (lf 47834259308566) (lf 3285391)) (node (lf 29138736029715) (lf 3825639449) (lf 843875) (lf 1015815)) (node (lf 6241361947) (lf 32989107322912) (lf 69826572574827) (lf 1015860)) (node (lf 100616656707747) (lf 12175328513094859710530) (lf 17249067247) (lf 1015928))) (node (node (lf 9887797121271134814212) (lf 8781505959783715651750) (lf 51133398278171) (lf 12214902838)) (node (lf 84023517546408279781031942) (lf 103916399583387) (lf 56631426072614) (lf 1835025)) (node (lf 2080595991) (lf 918844288368394372) (lf 110621361574202983892762670) (lf 15033909306)) (node (lf 252227970163589128) (lf 6241755205) (lf 3195149) (lf 252227970163589128))) (node (node (lf 1695889) (lf 3557187603) (lf 14832853197) (lf 983045)) (node (lf 252219172996694024) (lf 8389107757) (lf 1925227) (lf 100065759117336)) (node (lf 1008894837821505680) (lf 8486466157489772093574) (lf 8855513644349823500462) (lf 15034138710)) (node (lf 96218878664867) (lf 14027448523) (lf 3162395) (lf 96218878664867)))) (node (node (node (lf 873787397950718084) (lf 7315365933) (lf 6107586627) (lf 3195211)) (node (lf 3422724115) (lf 855785096552431766) (lf 17114521759) (lf 14362402902)) (node (lf 120407194837147) (lf 105015911309471) (lf 7584194605) (lf 11275305000)) (node (lf 94569074278532) (lf 119311039013001) (lf 811091) (lf 128658296356966))) (node (node (lf 1368199) (lf 7449468967) (lf 15101272279) (lf 3187075)) (node (lf 10537312403) (lf 3825541145) (lf 7181492323) (lf 11274616849)) (node (lf 6241361941) (lf 3615931174303144902723) (lf 62129856897103) (lf 117659958689846)) (node (lf 127005875314855) (lf 129206375243971) (lf 141304358904033) (lf 127005875314855))) (node (node (lf 1286277) (lf 3288703017) (lf 14832853195) (lf 13422862408)) (node (lf 118209782145171) (lf 855787295844155546) (lf 130857454854310) (lf 15704342545)) (node (lf 10671579287) (lf 47834058006599) (lf 132507192090799) (lf 12483231802)) (node (lf 97318121824393) (lf 13758980293) (lf 3326221) (lf 97318121824393))) (node (node (lf 1433759) (lf 33538661834789) (lf 1008927827197264028) (lf 17046683653)) (node (lf 88520954929289) (lf 12685099180) (lf 130307900137643) (lf 119856968712216)) (node (lf 3422855203) (lf 44535120437257) (lf 62129789829200) (lf 14362280022)) (node (lf 129204227498147) (lf 16040714443) (lf 3227941) (lf 129204227498147))))) (node (node (node (node (lf 548899) (lf 129205167022243) (lf 12396576851988690042896) (lf 3326247)) (node (lf 139273) (lf 270246767524872212) (lf 15101255887) (lf 11274616839)) (node (lf 6789122479188201341064) (lf 4228341791) (lf 129758144315562) (lf 139648178307096)) (node (lf 93469629776035) (lf 114912455614661) (lf 132507057856721) (lf 128657491050586))) (node (node (lf 565253) (lf 12685025453) (lf 1810629) (lf 3178845)) (node (lf 5570256915) (lf 31339772813337) (lf 17248821469) (lf 15436144742)) (node (lf 120407194820755) (lf 140200551833759) (lf 110016824881924623630434348) (lf 14362001460)) (node (lf 56628540153895) (lf 8560262142083443769480) (lf 8389492828) (lf 131957099724906))) (node (node (lf 110512261243017) (lf 16040468655) (lf 15101272265) (lf 1089553)) (node (lf 47830836387863) (lf 12416630952) (lf 7248560196) (lf 12482723857)) (node (lf 10805813397) (lf 1613893) (lf 61030076833871) (lf 131953610063926)) (node (lf 6715398561535624495238) (lf 981897982156300482) (lf 3195139) (lf 6715398561535624495238))) (node (node (lf 1679533) (lf 132503030849709) (lf 68725718605901) (lf 1835141)) (node (lf 1253401) (lf 8389107771) (lf 132506789404841) (lf 1187960)) (node (lf 1564831) (lf 127007083520195) (lf 140203907735727) (lf 126457259802696)) (node (lf 8560081976655523119240) (lf 8707854109071898132676) (lf 3293455) (lf 8560081976655523119240)))) (node (node (node (lf 1597573) (lf 1417261) (lf 132506252353741) (lf 3309873)) (node (lf 1187977) (lf 279253966913945622) (lf 17114603679) (lf 12214255623)) (node (lf 7969822190145161576584) (lf 8523341879) (lf 68727060930667) (lf 117659019165736)) (node (lf 29140078370853) (lf 128107668906183) (lf 141303419314353) (lf 139652607492186))) (node (node (lf 1613957) (lf 15906349229) (lf 1761367) (lf 3342701)) (node (lf 10403111059) (lf 8120639543) (lf 17248821457) (lf 16107233392)) (node (lf 981871590655615122) (lf 34088887451696) (lf 131957301805228) (lf 15704342580)) (node (lf 88859811084653856798556166) (lf 58829979639883) (lf 1040494) (lf 16107110512))) (node (node (lf 368645) (lf 12819226791) (lf 1008925627905540248) (lf 11275378728)) (node (lf 47832446984211) (lf 279256166205636650) (lf 1892455) (lf 14362001425)) (node (lf 8117414157133615939732) (lf 13490495683) (lf 69826438291503) (lf 109963645616186)) (node (lf 26940786663461) (lf 5436448837) (lf 3178761) (lf 26940786663461))) (node (node (lf 9961593105864873607174) (lf 3691421747) (lf 15101305051) (lf 15704563818)) (node (lf 18143619751945) (lf 4094074925) (lf 131957033582760) (lf 17046839422)) (node (lf 10625473221738958618640) (lf 127008023109831) (lf 140203773485231) (lf 13422788680)) (node (lf 1400875) (lf 5302214727) (lf 3277077) (lf 1400875)))) (node (node (node (lf 1335443) (lf 7315267629) (lf 6107619411) (lf 3227973)) (node (lf 1204243) (lf 104465954168998) (lf 17114554575) (lf 13422362631)) (node (lf 10404224882845128286226) (lf 69823216672815) (lf 68726792478765) (lf 128654135607336)) (node (lf 88253503491431971867082756) (lf 128107668906181) (lf 8892402629997261095088) (lf 1835128))) (node (node (lf 581639) (lf 4228259887) (lf 5839044630) (lf 3309935)) (node (lf 29139004497941) (lf 8120639541) (lf 876643) (lf 1106044)) (node (lf 2214830101) (lf 1597507) (lf 62129856929871) (lf 17046683700)) (node (lf 127004935774371) (lf 12175328519692063703115) (lf 17249067199) (lf 17046683768))) (node (node (lf 1286289) (lf 1450033) (lf 50583642456138) (lf 12482723845)) (node (lf 100615582834835) (lf 105015911211163) (lf 128108608413863) (lf 1835153)) (node (lf 4228112411) (lf 1630279) (lf 132507192090855) (lf 126456320278586)) (node (lf 252227970163572744) (lf 7315497029) (lf 3244301) (lf 252227970163572744))) (node (node (lf 1302663) (lf 3959873587) (lf 14832853149) (lf 1089656)) (node (lf 252219172996677640) (lf 8389107741) (lf 495455339820105802) (lf 102264782405656)) (node (lf 1008894837821472912) (lf 8486466157489704943750) (lf 9372026984762365821102) (lf 126458199326806)) (node (lf 102816082665643) (lf 1712335) (lf 3277083) (lf 102816082665643)))) (node (node (node (lf 1089541) (lf 11879686315) (lf 6107586579) (lf 3342667)) (node (lf 5570207763) (lf 104465886920854) (lf 1008926177661403294) (lf 14630838362)) (node (lf 102814874558611) (lf 140200551866551) (lf 68727060930637) (lf 139649252048936)) (node (lf 94569275629700) (lf 8560262142083443769540) (lf 811059) (lf 131956831289446))) (node (node (lf 1630343) (lf 7449600047) (lf 14564384969) (lf 3219847)) (node (lf 10537345173) (lf 8120639529) (lf 6913024067) (lf 11275477032)) (node (lf 6241624093) (lf 13356277955) (lf 62129856897071) (lf 119858981978166)) (node (lf 100617059360931) (lf 129207314784459) (lf 17249059040) (lf 100617059360931))) (node (node (lf 1417349) (lf 62125695672361) (lf 14832853147) (lf 14362386518)) (node (lf 118209782210711) (lf 103366643761306) (lf 127558852591782) (lf 15704662122)) (node (lf 12819095707) (lf 56630151028807) (lf 140203907735783) (lf 12483264570)) (node (lf 128105521160359) (lf 15906480331) (lf 3162383) (lf 128105521160359))) (node (node (lf 1695903) (lf 270246767524986916) (lf 15101288663) (lf 17046741118)) (node (lf 101715631349911) (lf 12685099164) (lf 131407411765419) (lf 126454038577176)) (node (lf 2886000675) (lf 43985364631620) (lf 62129789829168) (lf 14362312790)) (node (lf 129205167038635) (lf 1695943) (lf 3162407) (lf 129205167038635))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1eee15782b70e41 0x1ba3dec3410a01 0x18fc2f047bf8bc2 0x1f06004806f0b8e) (w 0x16a23e1c1a90356 0x1f1e28c87c585e6 0x174a3e4c1890991 0x2402a85c30c7a)) (q (w 0x170e2e180088f97 0x175602a85c90ba9 0x6240c345e18bc2 0x8bc1ef80688313) (w 0xa323e6c5030a12 0x33c3e147cf834e 0xf7c23147d181a2 0x1f5612980828fa7))) (q (q (w 0x13e23ebc5110f89 0x14223ecc4b70a1a 0x100404147db840e 0x10043ea47dd8ae6) (w 0x186c31e86128803 0x171c25c80088fab 0x12d426445c98b92 0x9c4175827e8fbf)) (q (w 0xe041f583848fc3 0x10ea3f1c0270042 0xd94218443f887e 0xdac26f47e5882e) (w 0x10fe1b5843e8fcf 0x1fa601280230505 0x132a301c63b0c05 0x9c01287eb896a)))) (q (q (q (w 0xd7e1af84d08fdb 0x16ea3f7c1bd0535 0xb9c2d547f18abe 0x1fd62a085ae8fe7) (w 0x1fde21883f30b5d 0x17d23fcc5190fbd 0xfb42d745f58c7a 0x1ff612780828ff7)) (q (w 0xb6a3ffc36b09b5 0x6f426e4801863e 0x201625a84d49007 0x12d4268480786c2) (w 0x202e3f686689013 0xb82406c54d0b5d 0x14642d3480f8256 0x204e17582d09023))) (q (q (w 0x17a240ac30f0b65 0x16a22e6c06f0b9a 0x205e17385e98a32 0x12f440cc36109a1) (w 0x207613081d69037 0x16c240fc1a10535 0x14443364821861e 0x209629885ae9047)) (q (w 0x10ea413c4e509b9 0xda426d48298882 0x3de02080f69057 0x158c416c1c109b9) (w 0xbfc03182fc905f 0xbfe31e861a85fb 0x169a30dc2f30b55 0xd8421848318a22))))) (q (q (q (q (w 0x170e2e285c29067 0x1b7c37587d70d85 0x174e2e980548b8b 0x1b5a41ac1bd053d) (w 0x15142d748378912 0x9c4172827e9073 0xb94198483b856e 0x20862a28820907b)) (q (w 0x171a2f0c5e100dd 0x2dc07845c78c7e 0x1434263483f82da 0x9dc2d14841896e) (w 0x211628885a89087 0xa3a423c1a709a9 0xd2c2634849860a 0x21362a284d29097))) (q (q (w 0x1342427c277051d 0x12dc26448518a8a 0x21560e184de90a7 0x16ca42bc1c309c5) (w 0x14d42d748598606 0x217629884d090b7 0x10ca42fc2610afd 0x64c14148618192)) (q (w 0x219613081d490c7 0xa1a433c1930fd5 0x21ae17988698326 0x134a436c2e505a1) (w 0x9fa437c4b50352 0x69c26948718326 0x21d628584c690e7 0x132a43bc2db0d91)))) (q (q (q (w 0x64c3ef48798326 0x20a606d882890f7 0x9fa42ec35710b9 0x12f4268487d84de) (w 0x129c36b487f8a66 0x220e29d85ae9103 0x1bac442c4651021 0x166425385be910f)) (q (w 0x16bc2d385310a16 0x1bbc23280950126 0x221c37188370dd6 0x221e28c86e2906f) (w 0x1c4251846f0949 0x1b7a41bc83700ea 0x222637585591062 0x22242cc850b0b4d))) (q (q (w 0x20dc37580950126 0x1b8a41bc88108ca 0x20de3758837110a 0x131a440c4650b55) (w 0xd8421a48858a32 0x178e2f1806e9113 0x214a445c5690b89 0xd84404488d8a1a)) (q (w 0x223e18485b09013 0x21da448c37d03ad 0x16c243bc3030612 0x12d42d148938a62) (w 0x225e05782da912b 0x15f244cc3030b61 0x144436f489b8a32 0x24c28585990aae)))))) (q (q (q (q (q (w 0x12d4442489d812a 0x22861308580913f 0x9fa451c31f053d 0x18d42f948a584e2) (w 0x17ce03780d30bca 0xf22318c63d0c61 0x18f42ef48a78682 0x22a613885a28bbf)) (q (w 0x22ae25a84b70f39 0x1ce2456c6b30105 0x166a457c27104de 0x16ea458c2690ace) (w 0x22d62b388b38642 0xa323fec03d0ff9 0x22e613b88b7860a 0x1d621f1c3e30825))) (q (q (w 0xfac21848bb85ce 0xc6618c85b2917b 0xa7a45fc361086d 0x6f414b48c18386) (w 0x133425c834c9187 0x5143e648c58992 0x134a3e6c2e105b2 0xb8c2d448c7896a)) (q (w 0x232e10382d89193 0x672466c18505b1 0x18fc30a48cf8306 0x234610282d88c2b) (w 0x175c30bc63b0c2d 0x22469c055069a 0x143c2d445c78b8e 0x235e20b843091ab)))) (q (q (q (w 0x176e02a862d0bb5 0xa0246cc13d0501 0xa3246dc0b705f6 0x16aa46ec23f047a) (w 0x89410548df85f6 0x238e1dc850091c3 0x16aa2efc5df00dd 0x14ac03448e5827a)) (q (w 0x58416d48e78a52 0x23ae0fb825491d3 0x23b61e1856b0a01 0x229a477c0670601) (w 0xb40cd48a787ba 0x676016819c8337 0x7221aac02f06a9 0xf40e541c9807a))) (q (q (w 0x5d604881748397 0x3920cfc02d033d 0xf40e340e58076 0x38e01d80e2838f) (w 0x1002070c03b01c1 0xe40254401807e 0x12601c80488097 0x9b20bbc09102ed)) (q (w 0xac060426d8126 0x105604a84148183 0x132209c0950825 0xfc1b9404d8072) (w 0xdd601f837486e7 0xdda1b8c03f06e1 0x2541f14377807e 0x233e11088ce87c7))))) (q (q (q (q (w 0x10a204c08d0811 0x8402240438042 0x11604684068043 0x6c21a6c0270699) (w 0xd40d641b1806a 0x6be01a81ae835b 0x352069c03301a5 0x940cb40d58066)) (q (w 0x2e601180b8832f 0x98a0b7c08902dd 0xfc3ee42638116 0x1f76299881a880f) (w 0x1f0a41fc2b5107d 0xcc3e847c3806a 0x262e580088fa3 0x1522e5c5d900a9))) (q (q (w 0x177402a45d78bae 0x17662f2806e80ab 0x1082037c5e700dd 0x18f42ff44218c4a) (w 0x179631e86088bbb 0x18722f3c63f0bd5 0x18ec2e845eb8c7e 0x17b631d85ec8ba3)) (q (w 0x17f22f8c63b0be1 0x18ec00445fd8c76 0x108631d84208013 0x17622e5c6350b95) (w 0x18b403745d98c6a 0x17fe308860680df 0x7202ac61100a9 0x1ec00e403b8076)))) (q (q (q (w 0xe601c801c80f7 0x7201ec03d0039 0x1dc00e403f807e 0x1e603c801c80ef) (w 0x72303c69f0039 0x1a2400e46098d2a 0x1876353801c8c23 0x72312c6850039)) (q (w 0x1a6400e462d8d1a 0x18ee355801c8c6b 0x7231ec6b90039 0x1a8c00e463f8d66) (w 0x1a2635b801c8d0b 0x72346c6910039 0x1abc00e46918d3a 0x460088082803b))) (q (q (w 0x20a009c0130105 0x190c0414015802a 0x10e01880428107 0x10a010c0310041) (w 0x21c0104043810e 0x12e014804a8043 0x132024c0290091 0xb4467404d8052)) (q (w 0xa60148038805b 0x181a01cc6490105 0x196430440838cc6 0x182632786108c0f) (w 0x1892308c66b0c39 0x194c316461d8c96 0x18b632e86348c4b 0x18f231ac66f0c75))))))) (q (q (q (q (q (q (w 0x19dc31f463b8cfe 0x18fe33386848c7b 0x1a32321c67b0d11 0x197c34846498caa) (w 0x76339801c8c9f 0x142232cc1910fbd 0xd12331c501044a 0xacc4384677878a)) (q (w 0x198c034467b84e2 0x1f82342c45d08ee 0x198c29746898326 0xf427146638a02) (w 0xe3c279468d807e 0x140a348c4dd09c6 0x11d43424695843e 0x1a243904685906e))) (q (q (w 0x82402c80108d33 0x1bd234ec0170492 0x1bc2155c2bd0556 0xaae155870b055a) (w 0x392026c08f0099 0x594070408f82ca 0x160c2c28500855b 0x1a8e03e84a28d3f)) (q (w 0x1a9e28c85110f4d 0x18d4355c4b7098d 0x1ace40a87388d5f 0x131a35bc2e71089) (w 0x1bc645586b98a22 0x4b2467c6ab0f59 0x14443d648f182c2 0x16ca467c8cf11e7)))) (q (q (q (w 0x1ace35988f58612 0xdda426c4bd1099 0x59407148f787fe 0xfc01d843a81c7) (w 0x23ee27284da91f3 0x140a47ec8e70a01 0x138a47fc20711ce 0x9440c349018382)) (q (w 0x5840974903849a 0x241e2888744920b 0xb42484c8450c69 0x1f32485c759060a) (w 0xb9c197490d840e 0x127400a490f860a 0x7e428249118936 0x245613b828c9227))) (q (q (w 0x1c2a33dc2e50cf5 0x1c8248bc7090552 0x245e48b82b10572 0x246615f82b70e11) (w 0x20a48dc4170865 0x1b4c00a80110026 0x1b4e182874c8107 0x168a48ec5ed0bad)) (q (w 0x144c2ea491f896e 0x6c2490c4c90f7e 0x248e0eb81d502f2 0x1f02492c18f04fd) (w 0x18ba0d1c1a50346 0x22493c52700aa 0x155c26d4929883e 0x24b61fd88a69257))))) (q (q (q (q (w 0x2292497c1930999 0x152c49049318326 0x4401e4921896e 0x7f42814933802a) (w 0x21c04581d683fb 0x70c1b78932926b 0x24e60c28208926f 0x1c4a49dc5450f25)) (q (w 0x12ec2e4493d8cf6 0x1ffe27287fe8b93 0x1caa49fc4b70e5d 0xfcc218493d927a) (w 0x24c615c89309283 0x250e20d80a10865 0x34a4a2c5450f41 0x34e21b8431014a))) (q (q (w 0x18f248ec91d0171 0x4c30449478026 0x11ac2e586289293 0x5640a980f49297) (w 0x540098624929b 0x104a4a7c6c30022 0x14942d4495187b6 0x255605e814e92a7)) (q (w 0xe0a32cc5250cb1 0x140a4abc7fb07e6 0x10c1c1495983de 0x9c417488d892b7) (w 0x25760d3891485d3 0x257e0a180ad0181 0xc401a819303a5 0x258e0e284e292c3)))) (q (q (q (w 0x118a4abc04112ad 0xed422d496582c2 0x259e2f281f2876b 0x25a619f838906a9) (w 0x17a24b5c8f108c5 0x1064218496d85d6 0x25c625a87a492df 0x24c24b9c35912dd)) (q (w 0x644462497585d6 0xd5230ac6150baa 0x16a24bbc34107ba 0xbb617685218a42) (w 0x10c24bcc6170bad 0x188a4bdc4d10b3a 0x10d24bec04500aa 0x12ca4bfc0370066))) (q (q (w 0x2460488095106e 0x24ca41bc1931269 0x1e7249ac48b090e 0x22324c0c85b0a76) (w 0xfe41b849838326 0x146438c49858686 0x5ec10881f2930f 0x262615a80b88423)) (q (w 0x1b2a4c5c211059d 0xe160468087070a 0xea4c6c55709b9 0xa024c7c013002a) (w 0x10d24c8c0b504ea 0xa421acc41906b2 0xa024c9c28f0476 0x9cc2d1499585d6)))))) (q (q (q (q (q (w 0xbe44a949978976 0x4c008863e85f3 0xf2c1a649538dae 0x266e18f82d89333) (w 0x13244cec59f04fd 0xbd41e8897c933f 0x25f62d485a705ee 0xa3c4c9830d0bbd)) (q (w 0x11430a86209343 0xb6c11182e0808b 0xb8411183008c2b 0x268e06487068c43) (w 0x118a4d2c33f06ed 0xd943e049a78246 0x18c29647c186c6 0x65442949a980ca))) (q (q (w 0x26b60ad81749357 0x724d7c3fb08c5 0x15a42dd49b18a32 0x26d613081d09367) (w 0x26de30888670c11 0x26e625c84bb0b85 0x13224ddc48f0071 0x64c42949bd8326)) (q (w 0x26fe20b85a290a7 0x16c24e0c2050a05 0x9fa18bc31711ba 0x16a24e1c19505de) (w 0xb9c2d449c585d6 0x96c46e857e938f 0x2726102803891bb 0xfc44e5c33b0765)))) (q (q (q (w 0xd2c1e8837e939b 0x27461ea85a6939f 0x177a4e9c523125e 0x144435749d58a92) (w 0x275e30d86428d5f 0x2766005800f001a 0xbc015843d0859 0x175c1ae89ce93b7)) (q (w 0xd642e380090f7e 0x10b4223865d032a 0x1904017802b003e 0x11944ed865f0c8e) (w 0x264c148830d02f2 0x264413f88db051e 0x276c32f80c905e6 0x34151826f0c86))) (q (q (w 0x2764232800b001e 0x10b21acc6550cce 0x186a015c02f0056 0x190c015802f88ca) (w 0x2c32ac4490c8f 0xd64325800f001a 0xa8c182883c86b3 0xd761ae8430907b)) (q (w 0xa8c18680d1051d 0xc84170499384de 0x92428149cf840a 0x277610282e093b3) (w 0x4224efc4e709b9 0xd6433349e1935a 0x2496177892486b3 0x26ea1acc3590ca5))))) (q (q (q (q (w 0x2c48449bb891a 0x199a4f1c00f001a 0x8d419749e58892 0x6040bc827e93cf) (w 0x8ee11d89e693d3 0x16ca4f3c1c9053d 0x100c280415382a6 0x272624b89c893d7)) (q (w 0x27b61e1855b0a01 0x2c31e82b70c49 0x191a4f7c00f001a 0x2c007862513ca) (w 0xab414c4647801a 0x26ea4f2c00b06b2 0x19fa4ddc359064a 0x279418189bb0b66))) (q (q (w 0x275a323c6670c8e 0x191c4ed89bb88ca 0x2c00786250cce 0xc7c2dd4647801a) (w 0x27c63fd840893cb 0xe240fc0c3103d 0x27ce1ac831d0636 0x132a4fac2730b85)) (q (w 0x165a4fbc3490972 0x9444ec49f984ae 0x220c00e49d98392 0xbec05b828693f7) (w 0x27fe2ac85ba93fb 0x16aa500c0df053d 0x281617b8a0388d2 0x281e12e819103a1)))) (q (q (q (w 0x2c31286550595 0x199c323800f001a 0x3400589ba8cab 0x106441949bb801e) (w 0x27a40d686010b8e 0x8f432182f31322 0x19741b0880509a2 0x276c015865f088e)) (q (w 0xa24320801f1376 0x18740e684b513de 0x191c32a8625058a 0x3c006800b06b2) (w 0x654143401f8cce 0x139c401402b85de 0x18d42ab82cb0c03 0x2c28c85110ce6))) (q (q (w 0x1f141ac800f001a 0x190c00f866b0c8e 0x2c007800d01ce 0x19060ae80e08c3b) (w 0x195629282f50b51 0x10da30ec61d0ca5 0x278a329c3570186 0x200448281611392)) (q (w 0x190c18082f31336 0x20ec303805f00ba 0xb1430481930c7a 0x191c30e864b0c4a) (w 0x2c007800d06b2 0x142c3e286428cbb 0xe42b5865f8a02 0xb6c102816108c2)))))))) (q (q (q (q (q (q (q (w 0x3c006800b05b2 0x19ac02f805d0602 0x64c41d8607003e 0x18f431282c50c12) (w 0xd64323861d0c96 0xe6007800d0016 0x142c28083fb078d 0x14c413f859f137a)) (q (w 0x241416d85af05c6 0x19fc02e80610072 0x27bc41d86070cba 0xb1430481930c7a) (w 0x191c30e864b0c4a 0x2c007800d06b2 0x1762b689c08073 0x15ac27183f90cbd))) (q (q (w 0x19ac01c829313e6 0x18f441d8607003e 0x189416286090326 0xd64323861d0c96) (w 0x7e005800f001a 0x12dc4de85110c85 0x1894304801f0cde 0x191c30e864b058a)) (q (w 0xd64007800d0016 0x63413982828017 0x19244518606801b 0xf401d826f04e2) (w 0x62c3e5400f8016 0x31c219401f8322 0x14ec34686108073 0x15a4271405f8a62)))) (q (q (q (w 0x31e154887c80c3 0x82202fc00b00bd 0x112c084418b8442 0x1a600580688323) (w 0x1f32110c00b11cd 0x2c34643598016 0xfe005803e8c3b 0xf2323c00b11f1)) (q (w 0x2c03d403d8016 0xee005803a80f7 0x1a1203bc00b00ed 0x2c47e464b8016) (w 0x1e600580788cbb 0x23fa32fc00b1219 0x2c49946678016 0x19be00589368cd7))) (q (q (w 0x24d2339c00b131d 0xce44b7400b8016 0x14ce299872e8cff 0xa32342c14b0181) (w 0x2672346c26f0546 0x9426647cd8986 0x139c29748e7804e 0x1d7c45b874a91f3)) (q (w 0x4400a8648916f 0x212a47ec6c50026 0x6ec26e484b8a46 0x24a2482c4e711ff) (w 0x534034441d883a 0x130c2d1414d87ca 0x24a62e68638921b 0x13da499c2070a0d))))) (q (q (q (q (w 0x118428049358a1a 0x16bc2d9853110ee 0xc0428586df094a 0x1d417987c5108a) (w 0x16b4038805900ae 0xd0c28046df8dd6 0xea21bbc37710ef 0xa0a49bc3a7134a)) (q (w 0x218a4b7c4cb0b3e 0x2ac07248638572 0x74a087c111021e 0x1b7c4a74111803e) (w 0x1b7e039807100ea 0x118a4c7c0b30859 0x239414349bb8256 0x144426448e585f6))) (q (q (w 0xa7c0ef82989383 0x272610b832e83bf 0x174c188831313a9 0x1b7a4edc5b30b5e) (w 0x20942cc46df88fe 0x10415e881c93c7 0xc442a785b0857b 0x148617a8520903b)) (q (w 0x16ba4f7c18505c1 0x222c27149f38a86 0x28263e3894e9117 0x10ca505c3130b65) (w 0x442506c5b302b2 0x4fc23386bf0082 0x169c2d488f90342 0x22742cc859b09c6)))) (q (q (q (w 0x1b6c1ab82c10abe 0x20cc2188973018a 0x164322805b0866 0x1aec3408093010a) (w 0x1b9c22386cd0892 0x105c3758095094a 0x1c403980750106 0x216048843d0da2)) (q (w 0x6f435f804110c9 0x222c36d40c58342 0xd5c22386cd1066 0x1cc04184170862) (w 0x1d403884a50da2 0x312088c091087a 0x4440de86bf0586 0x218441986c50db6))) (q (q (w 0x20c20b80850dc6 0x1aec039807100ea 0x1b9c22386cd0892 0x216048843d0da2) (w 0xa7c180889701c1 0xc2436286c9018a 0xc0c36d82c1102a 0x15c2d785b30a76)) (q (w 0x112435d807100b2 0x10f437384470d9a 0x21424186ef0122 0x142c3e286c28123) (w 0x16bc2988599018b 0x21424186ef0126 0x24437186eb012a 0x24609e894a810b)))))) (q (q (q (q (q (w 0x1cc03880751411 0xb6a039c6e30dd6 0x641808303025e 0x16c36f83c70b66) (w 0x1c402c805700ea 0x14c42de86ef0a02 0x1bac062808500e6 0x1662de807280af)) (q (w 0xa0202bc0570b89 0x16ba02dc2f304de 0x164042405780ae 0x221a02bc0570dde) (w 0x16637580850b7a 0x1b22038c1390661 0x16a2039c05711ea 0xb9c03986ef00b2))) (q (q (w 0x15e37580570d92 0x21ca02cc303053d 0x14742e94073896a 0x70c0cf818680eb) (w 0x24e10a8262810b 0x25610b821d0669 0x131a02bc0570dad 0x157c41340c5896a)) (q (w 0x85649485548223 0x85e25d81790991 0x98a2e2c26f0521 0x8de1988335046e) (w 0x253a322c305109d 0x81c28146818f8a 0xa0404c80b88d77 0xa0235fc2a90522)))) (q (q (q (w 0xc3c34646c385e6 0x1b2618f82968d8b 0xa5a366c2a310f9 0x4c33546d19132) (w 0x1b5e02b87fc8cd7 0x1e8236dc0bb0161 0x187236fc71b037a 0x15c00880150026)) (q (w 0x190605786408dc7 0x1842373c82b0dc5 0x15c0098011002a 0x60e0c1818a8dd7) (w 0x26620c5c2491271 0x158c48246ef8676 0x209e25e88508ffb 0x24d2415c2b31249))) (q (q (w 0xd40d1484f896e 0x1f0601b87c08347 0x11200fc025003d 0x14544d54045811a) (w 0x1bc627a86f090a3 0x23f401e803b053d 0x127448880130022 0x15c335486180ae)) (q (w 0x1002432c2510cd7 0x44321487382c6 0x21f602b8013002a 0x1c72443c26f0b45) (w 0x15bc2dd488b8cf6 0x52c1804897864a 0xd6247cc1ff113b 0x1052482c057040a))))) (q (q (q (q (w 0x1cb2488c3f507b6 0x19ca299c7310a66 0x4b2339c0570022 0x14643ad4925815e) (w 0x24d628c87309253 0x1c3234cc6990e15 0x9dc39049398326 0x12dc35c49998e46)) (q (w 0x26ae0e081868d73 0x1c92504c8f50e45 0xd844134a0f9066 0x136c1ff86d69423) (w 0x1c8a509c16709ba 0xc243914a15911e 0x286610f826c942f 0x1cc250dc1670531))) (q (q (w 0x287639687371106 0x2c21fac3f512a1 0x5fc4b34a1f817a 0x4d428785d30476) (w 0x245416882cf07b2 0x9dc3f989c705da 0xd2c1bf417f85ce 0x1adc391423b880a)) (q (w 0x1cd40b3894f0642 0x142c4e3873485db 0x1c8c176872f0a06 0x59c4a7824b0642) (w 0x123439542ed8b72 0x151439742ed85da 0xbb442c8736880b 0x245609182de85db)))) (q (q (q (w 0x24924b3c50f0e5d 0x64070492582ba 0x288e06e829e9443 0x82a3f3c4e90fcd) (w 0xf1a512c01b0782 0x1972513c3f90686 0x181a514c0570ab2 0x15c0098011002a)) (q (w 0x140412682089457 0x11d423142098a0e 0x11e423d8068945b 0xcb413f447980ae) (w 0x59c47441d183a2 0x137c43984dc88f7 0x2522439c0570536 0x17e2474c057002a))) (q (q (w 0xabc0bf45e78bce 0x1d040d3879082ff 0x28be18787b29293 0x28c62dd8865053d) (w 0x15c24b84991159 0x15c00a8946915b 0x28ce15a8990928f 0xa7a4e0c4b71381)) (q (w 0x1a251ac29701fe 0x28de02b847708ea 0x54009803f09c1 0x28e602b866b0022) (w 0x6543ef821d04fd 0x7fc09180689477 0x28f602b82d905b6 0x1002034c05700d1))))))) (q (q (q (q (q (q (w 0x15c025440180ae 0x12602b80488097 0x882203c057080d 0x15c1ac422180ae) (w 0x5602b801486b3 0x4a008c0570021 0x15c32e401380ae 0x197e02b865e8cbb)) (q (w 0x19ba333c0570ccd 0x15c005466f80ae 0x15e02b814c8017 0x5362ad855d0021) (w 0x16ec12684030021 0x87610e89c8947f 0x1b2414f82c50559 0x15cc2dd49c9863e))) (q (q (w 0x80e10180129483 0x17820bfc30502fd 0x16141184a4388d2 0x15943394a458b1e) (w 0x2752523c8b50b76 0x15cc339454b8a96 0x1040e949d58ae2 0x10407941d38586)) (q (w 0x143c2bf42c38586 0x44009864e9493 0x17f42eb464f802a 0x4400a863a8bfb) (w 0x29361b684e29497 0x293e162804d0211 0x2802528c2f30661 0x293401d4a01864e)))) (q (q (q (w 0x280414f8a2313aa 0x288e06f89d49403 0xa724efc55f13bd 0x6e414f4a5381b2) (w 0x295e307823694ab 0xa7c50084391201 0x88c1054a01838a 0x88e0b082e108f6)) (q (w 0x19ca52cc0d70595 0x118a52dc55b0aba 0x292a4d7c9af114e 0x2bc0724a4b8026) (w 0x57417040e582ba 0xefc32e416382c6 0x1f0c1464a5d80d2 0x29861e8894a94bf))) (q (q (w 0x298e39888410e5d 0x29963d888410f55 0xa32533c26f0f9d 0x12dc2654a6984de) (w 0x1c74433873494d7 0x16fc2cc48678f46 0x25143d44a6d84da 0x29be45584ca928b)) (q (w 0x2164467c8cf0f71 0xfec4998347092e 0x1cbc0c9871690b3 0x22ac538c4cb0de2) (w 0x1fc24b832a94e7 0x1c4a42cc8590102 0x12f426949499292 0x1cbc3ee872489a7))))) (q (q (q (q (w 0x204a53ac72d0e4e 0x1a9c263481384e2 0x50c0964a7794ca 0x29e6441875a8287) (w 0x140a042c4e90109 0x29ba53dc2530496 0x21043d941898312 0x14343d84a6f8f5a)) (q (w 0x233a53ec6a70f56 0xc8c0094a7f8b66 0x8040c34a818642 0xe2448081889507) (w 0x26bc096806506aa 0x1f400d8017068e 0x29ec125824f04a6 0x1dfc3ee87b08313))) (q (q (w 0x94e3b787ab0f46 0x21640b381890025 0x2a162d987b88313 0x16cc39b88f30f89) (w 0x4c1908303150a 0x29ec0c4885902ce 0x62642c81670026 0x1cd242cc3e10b31)) (q (w 0x1eba542c75f1116 0x1a9c2d44a879106 0x2a2e4558a769513 0x29fa056c0ad0285) (w 0xa8c3a44143868e 0x1abc31a42a3856e 0x54008887d0d5f 0x18d4420801c951b)))) (q (q (q (w 0x50e1818142951f 0x2a461c983e10825 0x2a4e3ac88410eb5 0x2a4c53286a71389) (w 0x1664531c34714c6 0x120c5488a8d048a 0x57c24b85b90b6e 0x57e0c48347135e)) (q (w 0x1eac546c5450f45 0x1c8c28888529527 0x24f43ac875f0e1a 0x2a564e2872e90a7) (w 0xdc254bc0af01c1 0x12ac2cc4a99867e 0x57c0a144a98952 0x57e1c48a988287))) (q (q (w 0x2a66391893914d5 0x124400a80110c8d 0x1dc440487a48c8f 0x10143964a9b8f02) (w 0x24e649c8722880b 0x125c24180150c7d 0xc0c1a38a7f0642 0x6244d7812b02ce)) (q (w 0x20419441438286 0x21b6138886c8653 0x2a763af88f50f71 0x1b8a54fc8f50ebd) (w 0xfec4dd45778aee 0x16cc31d43fb8022 0x1edc54387a09543 0x2a8e53d8142950f)))))) (q (q (q (q (q (w 0xb3a552c01512a5 0xbac2dc850303de 0x4443e82ed001e 0xc0c24b8a2b002a) (w 0x2a8c0c4814302ce 0xcae55181670656 0x125c24187bd12a5 0x59c55181430b72)) (q (w 0x118c16b85068f7b 0xd3c5504aa792ee 0x50c0c48303154e 0x59c1958aa307f6) (w 0x138c45541438f7a 0x4c00886ae8313 0x138a195c87d002a 0x257438e46af837a))) (q (q (w 0x1ef63af874b0f46 0x1cc24aec93d0ea9 0x11cc0344a7594ea 0x2a8e15887ce9543) (w 0xd52323c0130c8d 0x22143dc4aa789d6 0x1b6c01448858f66 0x2aae24b80149553)) (q (w 0x2aaa556c3210646 0x169c3cc4aab8642 0x9141184aaf94fa 0x109c0a14ab18496) (w 0x1e7c2a287a68287 0x20c445d49819302 0x1adc54c4ab38b56 0x1d1445d890a9533)))) (q (q (q (w 0x2a6639588af1532 0x1cd455ac19314d5 0x71454c87ab0e3a 0x5c008820d04aa) (w 0x126424b8113025a 0x19c516858f0b7a 0x25dc1aa85bb00ca 0xd1c27284e70abe)) (q (w 0x1e8c403877e9533 0x201c3ab4ab78ede 0x1d12403c74f0ea2 0x201c17386b71216) (w 0x1ade55b872b115e 0x1e64403c6f10f25 0x2a641a384831573 0x21e439a4a998286))) (q (q (w 0x19cc14f48798e3a 0x1ef255ec66b1577 0x1c743a582b1060a 0x4b23dec75f0f6a) (w 0x12641954abf8022 0x64c39a4ac1892e 0x2b1618487589587 0x1cca563c3090ebd)) (q (w 0x2b263ae871b0cf6 0x2b2e3a289070d55 0x2b2c18a86b90eb1 0x1d7c18a874a8d73) (w 0x16bc4038a92862b 0x151437887a29527 0x2a4a562c5af158a 0xd1c467885309ce))))) (q (q (q (q (w 0x2a4e5628a7e90a7 0xa7a429ca9910a5 0x249455f8ac5838a 0x16bc54d4acd88c6) (w 0x6e410682550a62 0x23c455f801704d2 0x121456684f108c6 0x2a6e23f8481114e)) (q (w 0xc5653f86b90629 0x1940338a9b119e 0x11bc0a1834706aa 0x16ba35cca9910a6) (w 0x2a4c4674853951a 0x1bc43da4a8d868e 0x13945464a938f52 0x2b235cca990d72))) (q (q (w 0x25dc34f4a9982c2 0x266254dc4e51366 0x20cc3b748af915e 0x14024ccc77f0f46) (w 0x2b3635c855912ee 0x181c17389310c79 0x28d40bb463d8c12 0x24c6031814f0316)) (q (w 0x7f40fc89d91575 0x10ac17e893114ba 0x126434f850308c2 0x13ac24b85590b76) (w 0x1ae454d8acd0906 0x7f403b49318286 0x2aee4248698946b 0x2b3e49c87eb0ead)))) (q (q (q (w 0x2aee45789171576 0x1d743a4883d0e65 0x5dc08680c31576 0x1892086c2c702d2) (w 0x297405881fd0c7a 0x434087814f01c6 0x118421582fd058e 0xd1c3de85010932)) (q (w 0x120c27583990ab2 0x2a6c56683970926 0x43649881430d72 0x28ac4a38975129d) (w 0x4320fec01111d2 0x155c280410d884e 0x118a1cbc97709e2 0x7f443e463d9532))) (q (q (w 0x24f42d78760907b 0xa5c52c803a9263 0x12c40a74a59853e 0x166403485bf0242) (w 0x7f403c824103f2 0x276417e8a590f7a 0xf0c1df82030856 0x23f20fec5010a06)) (q (w 0x23a4375829f00e6 0x5342ad886514b6 0x1ce0fe85310aba 0x4740938a3500d1) (w 0x2c451a8a6c823b 0x1f408e8165090a 0x24c208ec965077e 0x10ac08e8531090a))))))))) (q (q (q (q (q (q (q (q (w 0xe5c1c984e500e6 0x1ce08686b90286 0x118c47880170411 0x2a9c032806707ba) (w 0x18fa039c6b900e6 0x109c039410d8026 0x49e101850280e7 0x1ce20a6c2eb05a5)) (q (w 0x17042dd41fd861e 0x12c618a8a6e8413 0x1ae653789810b5d 0x138c29885af119d) (w 0x11fc2bb815f0376 0x13b41a384850902 0x120c355879289db 0x2992498ca7d068e))) (q (q (w 0x1d524c0ca7d0b52 0x299453e89d9938e 0x18c042803a946b 0x138c49280af049a) (w 0x12c42bb81c5158a 0x26bc0b0895d0902 0x13bc0a183471262 0x21603984f30712)) (q (w 0x12c62b981bb09c5 0xa5c14f82c5152d 0x12c454545778372 0x125c2498ac102be) (w 0x2a543ac4925868e 0x28d61a38a3494b7 0x2af2545c4e90d71 0x2a2c2764a958aee)))) (q (q (q (w 0x109c0428925146a 0x1332042c073068e 0x2a7449e89391252 0x140c12486e289db) (w 0x26cc24c85b500c2 0xd1c276892591da 0x13cc27783890286 0x2afa276c08500e6)) (q (w 0x28b4032856d02c2 0x23b44bb83550a02 0x25b43964a2d89d2 0x140a51ac7570f3e) (w 0x642545c56f03f2 0x170451f417582ea 0x4c44f801c947f 0x1e244fc87d0dd6))) (q (q (w 0x4444f4a97824e 0x2a660d98186913f 0x82254dc56f1225 0x125c24c889f0ade) (w 0x13b45168143068e 0x1e254ec073010a 0x292a54cc1f91532 0x27ee375801313f6)) (q (w 0x27ea442c9711109 0x24a43e249718022 0x23d455dc72313f7 0x28b454e8799110a) (w 0x214039834709da 0x28b6545806889db 0x1bd615482bb0de9 0x140c54ec24909c5))))) (q (q (q (q (w 0x23d45254abd8ada 0x12040af8abd1456 0x214276848308fe 0x14041268506810b) (w 0x2aee55d875e957b 0x2141a3888511ea 0x121403984ed0906 0x2ac01d407389da)) (q (w 0x13b6480861c810b 0x9dc3a44abf8dc6 0x17f62fe8196959b 0x211a568c1bf053d) (w 0xb1c083484786c2 0x2b563f4865095a7 0x2b5e00881211459 0xb4c168823903e5))) (q (q (w 0x118c24b88a683e7 0xb4615b87368473 0x61a169c3c313d5 0xc243ab49eb8406) (w 0x1b4e369876095b3 0xea4b3c9670e61 0x15143c84adb815e 0xcd256ec5af0f26)) (q (w 0x3ec14f4adf8272 0xbcc39140fb852e 0x186c3914ae185ce 0x2b962d582e715c7) (w 0x2b9e38a867b0e59 0x26bc453807f0159 0x71414b40ad8c7a 0x1ec03b8970914f)))) (q (q (q (w 0x204351497180f2 0x2ba62ac8a5c8d47 0x1782541ca830025 0x1dc44f4aeb903a) (w 0x2a0a576c07900f6 0x1dba577c013037e 0x1e8c3bf87ab1422 0xc3c5654a118f72)) (q (w 0x2bc453587aa95e3 0x16bc31d4af394fe 0x2bde53684f295eb 0x235257cc20705c1) (w 0xc3c3a14afb85e6 0x1d1e517874695fb 0x952517cac30e39 0x2ad431a41d983b2))) (q (q (w 0x4a55ac6250c12 0x2a3a541ca830382 0xb8c4c04a8f868e 0xd4c03481fb05b2) (w 0x26bc091834709e6 0xffc20184e29303 0xb641718a889587 0x299456180130402)) (q (w 0x4ac5478981036e 0x50c1a389af0252 0x13b4560498180e6 0x125c2af849302be) (w 0x13944bb89bb068e 0x13b61a38ab482bf 0x1c5c3a28193018d 0x28ba547c7a90e5e)))))) (q (q (q (q (q (w 0x29ae53586ab0a22 0x158404083e115ed 0x19c0cf8a830902 0x26ec0af84ed06aa) (w 0x13944bb896509ce 0xdc20afc0731302 0x50c49283890926 0x17c2d744ed91da)) (q (w 0x2c200ec01d0c76 0x4ac1fd81650856 0x13b4039805d003a 0x209431d401d82be) (w 0xe5a02fc9bb0a02 0xb821cbc4e509ce 0x81c00984ed8252 0x23b402e8397003a))) (q (q (w 0x76039814302be 0x1e6a0afc30f0e89 0x2b021cbc48115ba 0x24b44dd8079068e) (w 0x20e431d492580e6 0x26ec3088635124a 0x184600e8073125a 0x22ac31dc34714ed)) (q (w 0x1bc45474925803a 0x99c12a81bf10ce 0x80416c82e30602 0x48c1a38ac10ace) (w 0x184400e81430472 0x9524c0c92500e6 0x159c10081b304d2 0x24944c084970026)))) (q (q (q (w 0x1cc0a182390252 0x1f5c3da42398c22 0x21e24c0c7330f52 0xd1c43cc8ab14e2) (w 0x1bc43dc4ac1803a 0x14443c94add8f5a 0x2bfe091830095ef 0x19c039892d08c6)) (q (w 0x2c064928ac1154e 0x124424088071421 0x2c0416c82010026 0x50c1a38ac109d6) (w 0x249400e82390c22 0x8e6039892d12ca 0x18463d488390f41 0x1892403c1b304a9))) (q (q (w 0x273c1fd4925936e 0x2c24dbc4990256 0xb542834ac182ca 0x2b041fd450788c6) (w 0x814034814b12e2 0x118457c82e103fe 0x118416d49718a0e 0x249202fc05f1583)) (q (w 0xd1c02f8b01936e 0x7411c80730286 0x29744128a4a80bf 0x259403c807b15d2) (w 0x19403383dd1376 0x50c465805f154e 0xfea02fc23900e6 0x1a40a58925023a))))) (q (q (q (q (w 0xb840ff820509fe 0xf74580850708c2 0x2be208ec3470a0e 0x47227fc93308c2) (w 0x13fc00e84f10726 0x17c0a180730472 0x14c42ac8af4823b 0x26ec23182d50a0a)) (q (w 0x17c08e8aa707ba 0x50c039823909fe 0x50c560807280bf 0x4744dd8aec823b) (w 0x1cc11c84ff068e 0x47600e805f0286 0x13fc4b889b715d9 0x4741a3850707ba))) (q (q (w 0x74039814300be 0x2af400a401d8472 0x1a202fc96505a6 0x1ce0fb824d10b2) (w 0x151408ec8150e89 0x2b7453f85af15fa 0x6e441282548473 0x1cc56e823904d2)) (q (w 0x50c1a384f104d2 0xd0402f84630246 0x13ac43c4393803a 0x120400a83930a0f) (w 0xd044b2805f068e 0x100c2cc4393803a 0x7dc16c485987ee 0x1a2492c0151197)))) (q (q (q (w 0x9a44f1493386a2 0x233c1cb80151522 0x259402f834709e2 0xe4e1c9801d0682) (w 0xe5e42c821f05b1 0x17c1a385070725 0x521c9c01d0682 0x1cc1184397872e)) (q (w 0x138a039c39704ce 0x24ca1cbc5990486 0x1ce00d819b00e6 0x141e42c82271265) (w 0x233c5788a2f15e5 0x89c12a81c514fe 0x158c16a834700d2 0x50c0398507002a))) (q (q (w 0x118c091805f09ce 0xe4c00e834112ca 0x48c0a1807311de 0x741a0846312ca) (w 0x2162039c39309ce 0x1d2a1c9c01504da 0x29fc5788507902a 0x7641184933919e)) (q (w 0x1bc4397497183ee 0x12042df49e38e6a 0xd4403481f7002a 0x95253fc14305b2) (w 0x120400a8aa78372 0x50c2df88790472 0xb541a3858f0b06 0x1e4a11cc12314fe))))))) (q (q (q (q (q (q (w 0x7dc00a848114d6 0x66c1a380690462 0x163c09183510036 0x24ca53fc23909ce) (w 0x120400a8255038a 0xb544b283470b7e 0x163c2c1834108c6 0x50c039823914fe)) (q (w 0xd0402f896508c6 0xd1c35c4073803a 0x1cc00e834100be 0x47442d87468473) (w 0x6f4561411d8b66 0x50c5378925023a 0x1a41a784f3068e 0x29f4464812306a2))) (q (q (w 0x1cc11c834714ca 0xd0402f846312ca 0x90c1184073803a 0x108406486be823b) (w 0xf6409e85d70bda 0x9bc2d485ab0b46 0x9bc14085c50132 0x9455b8acb070a)) (q (w 0x2a4c4f184cb0f76 0x95417181a10372 0x99410781f712e2 0xd3c1a884f100d2) (w 0x22ac2b38337068e 0x8e606485c48463 0xb641718a6b151d 0x9240e284e7068e)))) (q (q (q (w 0x11442b3823109c6 0x125c00a833f0286 0x17c039849312ca 0x741a084630246) (w 0x99625884f28463 0x17c03982311261 0xc52039c01d0682 0x120400a856312c6)) (q (w 0x158c54883968463 0x8c42df83930102 0xcfc54684e7119e 0x118c00c88f100c6) (w 0x1cc1a0896500be 0x17c5318347003a 0x8c600e834100e6 0x22bc45b88bb151d))) (q (q (w 0xd1c08482ab14d6 0x714072804d0846 0x42627884e30342 0x9540d081b90d6d) (w 0x44c08484e704d2 0x139455c41098ace 0xcfc0a183470212 0x18c10681410c7a)) (q (w 0x1cc00c846311e2 0x54249801b00be 0x125c00e834112ca 0x8c449882310906) (w 0x7600e834100be 0x1d62039c2cb0531 0x12dc3d541098a22 0x8c6032896a8287))))) (q (q (q (q (w 0xaae355892f0e2d 0xaae15586ab0e5d 0xb8216ac2e305b1 0x185451b41fb83f6) (w 0x109c00e431588be 0xd065598798803b 0x1cba08ec2490239 0x13456943858c36)) (q (w 0xe5e18486d28727 0x1cca08ec11d0391 0xac4533442185e6 0x8ae11583008563) (w 0x29ec2c1c55d1209 0x1ade2388aa08d57 0x4a35cc011128d 0x1afe17082550252))) (q (q (w 0x251c47482b1129d 0xc8419188fd0dd6 0xd1403c42b18606 0xac2467c4611177) (w 0xc8c18f83210022 0x249611282d88563 0x1022498c4fd05bd 0x24ce1c08383079e)) (q (w 0x251e1758271059d 0x24ce2e686231265 0xea25fc4bf09a1 0x1f5c396403b81ae) (w 0x1efa4b5c83912cb 0xa1c09e85d5101a 0xbe44e982f30326 0x1c5c1c2881d0626)))) (q (q (q (w 0x1aa4336879d0e5e 0x16cc48c896b0dba 0x214e42987aa92d7 0x4fc4a5496b92d6) (w 0x29c4418884507aa 0x4fc4ed497190a2 0xd1c43a801c93b7 0x278e1df83e690eb)) (q (w 0x298e36082b9106d 0x299e01b803509a9 0x274629189d10189 0x1c617b80710b55) (w 0x14a41df847107cd 0x29ae1ec84c688e3 0x6960d2854f118d 0x11c6294801d08e1))) (q (q (w 0x140c120822704d9 0xfac2684a6f8b32 0x29fe0ff850287d7 0x22c1994a8d946e) (w 0x11d41f34a918112 0x14a41df840d06a6 0x12407c8aa88a53 0x14041d083c508c2)) (q (w 0x12144128377024e 0x11bc240842d08fe 0x742788411088e 0x16ac0ff82d481f3) (w 0xa1a16ac465146e 0x16ac0c98377827a 0x19642ea82f70e56 0xc4c3df879913a2)))))) (q (q (q (q (q (w 0x1fb45318a670b66 0x24642d7854d0a9e 0x3e4389c713096a 0xe6c5374a6392d6) (w 0xa1c51e80b3085a 0xc0c2df82d505e6 0xae42d785310b66 0x24f439687570326)) (q (w 0x3e453187150f46 0x13c44b58529003a 0x2b3c0628ae681f3 0x10b427e8347122a) (w 0x5040a3814908c6 0x51e28584470966 0x52639189bd0e19 0x1c4c3d187c50e59))) (q (q (w 0x161c1108a37028e 0x3e4285852b0b0a 0x1ae207cc4f112d6 0x1d720a3c31d0636) (w 0x19fc1a642d591ea 0x15341b284d08737 0x1b3636687488b0f 0xb8424a82050021)) (q (w 0x1ae2389c12b0922 0x120424286b98d56 0x125424886b8927b 0x141410f8a6c8d73) (w 0xf0c2ad840b10b2 0x13fc4f348598b7e 0x2164251816702ca 0x1d7449e86b90d46)))) (q (q (q (w 0x1ed4210867b0d9a 0x3e438d87330326 0x13fe07c861109e2 0x1c6c3d0887b0e65) (w 0x3e607c84ff0a16 0x189227fc50b138d 0x1fcc303461193ae 0xd1442e865c8c0f)) (q (w 0x1574093465d878a 0x174a33dc9ed0026 0x103c23846b985f2 0x13ac47a874e881f) (w 0x1bc09c8a5688e3 0x186c189894b0d9b 0xbe417982b70fe7 0x28f447c835890b3))) (q (q (w 0xbcc3f9485d885a 0x112437c82bb0fe7 0x14c42a7830310ba 0x114440685af0b66) (w 0x1a5c32d81cd0af2 0x11bc392876f0d96 0x103c4e8887505f2 0x1c943b78767096a)) (q (w 0x3e4275876509d6 0x882238c0f908e2 0x1be600e8977134e 0x28f432a82e3046d) (w 0x24cc30780ed01d6 0xd8445f815900de 0x73436087270de6 0x3ae25a8a670606))))) (q (q (q (q (w 0x2a52076c6f50fe5 0x4c40348615090a 0x28f417185ab1296 0x7342bc845101da) (w 0x299c1818481081e 0x1b3c1b0838281db 0x3b2043c08d010e 0x1fb404380eb05f2)) (q (w 0x15e425a880d13a2 0x16bc2d9823f081e 0x236c2d087f681d7 0x1f141ec894b0fe6) (w 0x1bfc17c82bb0c36 0x1a94334872d0eee 0x10f422480eb0db2 0x14c4181823f10ba))) (q (q (w 0x15e422885af0b66 0x11bc37c840f039a 0x3400440eb89d6 0x2942f1897301d2) (w 0xaec18984311266 0x1dfc3828361117e 0xc0c42e843d0892 0x16cc40685310a9e)) (q (w 0x19e423785790b5e 0x1e8c39a86e90d6a 0x11bc37c840f01d6 0x3a623880f909d6) (w 0x20344e888590e55 0x114425a87ed14ce 0x16cc36a823f0af2 0x3e40e687910b5e)))) (q (q (q (w 0x11dc23140eb81d2 0x3b61e2865d0246 0xfec0b28a1f0601 0x185416d86a3146e) (w 0x197c321812b0e26 0x16bc2d985310606 0x1e8c25a887501da 0x12a2074c0e901d6)) (q (w 0x216450440eb84d6 0x20342d785b3047e 0x299c04380ed93a2 0x15e422884b50fda) (w 0x11fc56c8ac7039a 0x3a42d9847101f2 0x1fb453380ec87f7 0x114456c8ac7096a))) (q (q (w 0x15e436a85b3039a 0x3a61fd80e901f2 0x142c09880eb00d1 0x212c30d87c508d6) (w 0x176431487b508a2 0x153c181885d0626 0x1ac42d785b30a62 0x11bc25a880d0dca)) (q (w 0x11bc20786f90e66 0x13ac074876d0f42 0x1e5c07482d501f2 0x8642d440e981d2) (w 0x3b629284c901d7 0x1e4423f893b0b5d 0x1da216ac0e908fe 0x20e43bc43fb9072)))))))) (q (q (q (q (q (q (q (w 0x11c609c8236881f 0x1754202838505e6 0x1bc3df82a10c1e 0xc0c0ac8745053a) (w 0x16cc4b987d10342 0x21c40e8827100a 0x27444bd87ed01da 0xd8445f80c30066)) (q (w 0x7341fd880d081e 0x276c422429d9156 0x1e7442580ed1062 0x1b6435286690ece) (w 0xb5450888ab053a 0x15e407c84eb01d2 0x8842ae891281d3 0xa7612582da81f3))) (q (q (w 0x166216ac9150246 0x23cc2d343858482 0x11cc35b80f90f72 0x1214525846508ba) (w 0x21ac39b43fb8902 0xfec223842d0166 0x1edc38f82bf0f72 0x1e9425a88750f36)) (q (w 0x234a1fdc4f101d2 0x1aac479440f91ca 0x1ee439b87c50a16 0x3a424084851496) (w 0x12a62a387d088e7 0x168439b82d10501 0x14944a58833027a 0xb9c2d585a90a46)))) (q (q (q (w 0x1e0433e86ed08a2 0xfec275877108fe 0x1d843dc87a50f6e 0x3a43cd80e908e6) (w 0xfee15b86f281d3 0x1e7c3d187c70e59 0x16cc32a87f288e7 0x16bc2a6854f13a2)) (q (w 0x19c43568731056e 0x1ec22ecc8830dc2 0x73422885d91106 0x3a454384ef08e6) (w 0x61e103818688e7 0x169c17d83d51295 0x1fe439b81950b52 0x19f43768451110a))) (q (q (w 0x1ecc3dc85190f4a 0x1cb2074c0e908e6 0xaec37b4473856e 0x5440b745d98e46) (w 0x231c11a857e8cbb 0xefc51442358a7e 0x181e30386428a7f 0x1a8e074855914fd)) (q (w 0x1842355c00f10e1 0xf1402f46118022 0x9ac209859880bf 0x14fe032853e8d6f) (w 0x1aaa367c4970825 0x1894304864305e6 0x26dc02f84990cf6 0x3a448c86a3146e))))) (q (q (q (q (w 0x26dc02f863e8c13 0x156424c867b151a 0x20f2312c0e90b7a 0x125c51b845d1536) (w 0x7e452246438932 0x53c22581768d47 0x1aae09080bd085a 0x14a403c86a300d2)) (q (w 0x66c321805f107a 0x13ac24b84990cf6 0x189417e85bd003a 0x5430346e181d2) (w 0x28dc22e8a9b0022 0x181e24c849708ca 0x163c35181f903b1 0x113c08080b083b3))) (q (q (w 0x48405e842d029e 0x254c03c81d900d2 0x19ec303805f13c6 0x125c24c84930b6e) (w 0x189417e86e109e2 0x3a42ac85bd0b1a 0x13ac35b4101803a 0x14fc2ac8a370c86)) (q (w 0x254a0ecc483092e 0x13c4209859904d2 0x156455885ba8c0f 0x1aac574462585fa) (w 0xbf402f80790c4a 0x13ac41e867b0336 0x14fc2ac801d0c0e 0x17c24c8483092e)))) (q (q (q (w 0x766074810103b2 0x11d4367826b0b31 0x14fe2ac846f146e 0x120c4db867b0c7d) (w 0x13ac29f805f0932 0x3a408081d90c12 0x253c4ba88e880bf 0x21f2080c0111456)) (q (w 0x1f1439141d9912e 0xd2c3e5453f938e 0x28ec20c841b031a 0x132406282b704e2) (w 0x1cd44cc877f096a 0x1ad43d1875f0ede 0x181e36a853f0cf2 0x5263ab84b50291))) (q (q (w 0x5244e381d90f79 0x125c24c860709d6 0x3a42c284930a16 0x120c02f82210262) (w 0x197c03c414981d2 0x1a0443e41d98642 0xc8455586108c0f 0x119422e85bb0fb6)) (q (w 0x432304c499092e 0x126430489b7002a 0x52445a8559092e 0x120c074805f0b0a) (w 0x2bdc4e3405f81d2 0x17c086c7990eaa 0x182623283408293 0x159c308c3250b75)))))) (q (q (q (q (q (w 0x3a424181488c4b 0x193c404862c8293 0x1bac0098011002a 0x168a31fc5310ace) (w 0x1caa145c4d50516 0x641e446438f8a 0x92423180651392 0xb843398a370602)) (q (w 0x2a540ef861505b6 0x1a8e3e184d48d03 0x264c4b9841b0a8e 0x1d2c4cc880906c2) (w 0x1e8c3b787350efe 0x148c20746ab8cf2 0x19643e281930cfe 0x19b438b877914e2))) (q (q (w 0x1e743d5872f0dba 0xe6a207c9191156 0x25c42eb87270c2e 0x270410c8a710daa) (w 0x1fb41ea813f108a 0x22ac4b28a71108a 0x13e44e684fa8737 0xb642e981ef05fe)) (q (w 0xf54171813f0432 0x211428889c1004e 0x1e6435bc8310de2 0x16f42db86d50f26) (w 0x17c45580e908a2 0x22d430346cf8292 0x181e24c84970a22 0x181c355831f0d01)))) (q (q (q (w 0x125c24c86d50f26 0x124c0a4805f1156 0x120c27880e90d9e 0xe6c41844f181d2) (w 0x124c1bc840f08a2 0x17c07484f109d6 0x17c45a887c80bf 0x126424b86cf0292)) (q (w 0x17e074848301d2 0x52618f8a471461 0xe6e36c80870d95 0x271c167850b12b1) (w 0x120c3cb440f85ce 0x169a02fc05f01d2 0x4c4d844f19252 0x28ac4e386078022))) (q (q (w 0x49c56b80788d03 0x1b3e18288fc8d57 0x29aa370c4b50e59 0xd9443f46ed87aa) (w 0xca603f832886cb 0x1d8237ac4050e6d 0x20243a746f994f2 0x220c3cd46ff8ea2)) (q (w 0xf9429747138f2a 0x1dbc404877e87cb 0x1ec429d87b88f97 0xa9615286888a77) (w 0x1e42286c50d0e5d 0x26c0f946898e26 0x22404583348e27 0x15e11780568fa3))))) (q (q (q (q (w 0x28923f6c3cb1395 0xb341cb47f38102 0x19be0e2866e872f 0x7620a6c2710299) (w 0x18c07c41d98ade 0x20e6138899481f3 0x2b241eca4f0215 0x5430340ad8852)) (q (w 0x212e24d88608c0f 0x2802111c07d0445 0x1f42bb48598ae6 0x217647388c48aef) (w 0x112046c08d12f9 0x1524490404591ce 0x3440678a5e90c3 0x59c111486b851e))) (q (q (w 0x216619288588447 0x1f7a0bac04702e9 0x18b2438c51d032a 0x18b600880150026) (w 0xf8e2cd83e30b29 0x72a2cdc50b0f89 0x72e0f681e90486 0x7a624b84991549)) (q (w 0x16bc18185310cbd 0x15bc482487f8b66 0x22163ce86eb0642 0x8140ec83c50a11) (w 0x4ac4e741d98ade 0x96c2bf41d983b2 0x12fe1b184be84b7 0x23f2462c6150415)))) (q (q (q (w 0x228e33586731146 0xf9629783e50fa5 0xc023e9c27b0011 0x1434398422f845e) (w 0x124424a86468a1b 0xe941f084148c8f 0x20543a043e1874e 0x236e0ce81ca91a7)) (q (w 0x1cba473c0df0ce5 0xc6c2c148e98a22 0xa7614e82de8b07 0xb7e13481b903d5) (w 0x19b435486dd0bc1 0x19b60a983308bc3 0x94e12987c514e9 0x672354c8cb00d1))) (q (q (w 0x14440af48cb845a 0x23e60f7825482bf 0x2bfa47ec22f05b1 0x1afc16c82e1044e) (w 0x1afe3e387b8844f 0xfe61fe83f909b5 0xff626f886509b5 0x7040c284ed1471)) (q (w 0x14d442744df89ba 0x1b5c20084dc89db 0x194477440187fa 0x18741e286628a6b) (w 0x7fc295850291df 0x92412684dc9227 0x91c12184dc922b 0x231646282e0848f))))))) (q (q (q (q (q (q (w 0x24861ff840309b5 0x4a49dc30f0e95 0x1f4462482f905e 0x254e0e284e0927b) (w 0x136a02bc0570b2d 0x25ae2b9807906ce 0x4c540857309bd 0xdc42b9890089bf)) (q (w 0x1422480c01b0026 0xd0c1fe49718ada 0xdc41fe497587f2 0x264e2b688fe92fb) (w 0xa2367c6cf1455 0x524ccc011002a 0xa7a4d3c4970932 0x26941f049b18c82))) (q (q (w 0x26961928a4087c3 0x1c8a4dbc3251589 0xa9c41c49c995f6 0x22ce4598a38854f) (w 0x25f624b849912f9 0x242234cc6990e71 0x272e4a7890985e6 0x269c00889cd90fa)) (q (w 0x120c2e088b30ae6 0x137e24b849909be 0x99c209805705b9 0x28dc23a845f03ee) (w 0x1ea428887b480af 0x14d4209859685bb 0xb8416c8123045e 0x28e42db8915048e)))) (q (q (q (w 0x120c26f855f1166 0x290223ac4970932 0x2a9424183210b82 0x137e2418499092e) (w 0x135c09188eb00d1 0x741a2846307ce 0xd0c54e82e087cf 0x16142c683e708c2)) (q (w 0x2ab44d387f10b1e 0xf9e26f84750abe 0xa742c6c5350791 0x1b8c03c812b1376) (w 0x240426f855f07ce 0xd121f3c499092e 0x161412a801d09ae 0x269c3f881f704ce))) (q (q (w 0xc520fbc55f155a 0x20c431a43158642 0x7dc18a801110fa 0xf9c2328a3708ba) (w 0x137c24b84991202 0x28bc06341f788ea 0x1b8a1f3c74b0e6a 0x76423ac4970932)) (q (w 0x1d7a0fbc1f70ad2 0xbb43e284df90da 0x118c08982090606 0x29f425883710686) (w 0x15cc241849709e6 0x125c24c8aa503ee 0x119455746e38906 0x822371c4830dc6))))) (q (q (q (q (w 0x125c1fe8401080e 0x101e37184830932 0x1cca371c48303d1 0x1c6c3ae8749054a) (w 0x15cc47f42a58f6a 0x4b4031820c90db 0xd0c26b846304aa 0x211454744d78032)) (q (w 0x22dc559853f0b4a 0x138c45788b38342 0x16dc48c84d712c6 0x139c2af84990b1e) (w 0x113c0a0839289af 0x18f4231842d025a 0x23c12784e30686 0x7dc26b89a50b76))) (q (q (w 0x157c24b84991202 0x120c203801909ce 0x26bc4d4812c849f 0x93c56444d7803a) (w 0x12640fb801909ae 0x22ca127c40709ce 0x258c27188af122e 0x7dc56484e70abe)) (q (w 0x93c1b8840709ce 0x40443e424f892e 0x12640fb824f115a 0x93e20384e7092e) (w 0x93a2c7cab31509 0x93e24181f70c12 0xb1c2278141020d 0x714216812d01ca)))) (q (q (q (w 0x137431e8463067e 0x13400c897509b6 0x21b40fb80e592fa 0x157c1278a390906) (w 0x18242038499092e 0x1eaa096c48303ee 0x1d62127c7b1109e 0x9941fe4407908a)) (q (w 0xf1411888ee84cb 0x7dc13283710032 0x4b42b4864b08ea 0x8c624b84991202) (w 0x25c434f824b1365 0x26cc2c2850284cb 0xdc403086d70492 0x3942b48265078a))) (q (q (w 0x11d432582310ffa 0x15a40fb84970932 0x1c72072c483025a 0x392096c735137a) (w 0x29f412940e58926 0x1e8a0fbc0e50926 0x8c633486d902fe 0x4c1008a8105b1)) (q (w 0x1da4423871684a7 0xac435b879d0ef2 0x14d412988db04cb 0xac636a88ab00ce) (w 0x9ac0f6822d0b2d 0x22ac31f82650b0b 0x1a415884130daa 0x1f5c39042658562)))))) (q (q (q (q (q (w 0x2012132c2650e8a 0x22fc40c89730952 0x1dbc3d5874b06c2 0x22ac3d186790efe) (w 0x2ec467829c8563 0x82a025c04b1332 0xb6c16c84611176 0x2ab448482ec8953)) (q (w 0x99416480bb0952 0x19c29a82530096 0xdd424c845100ca 0x1b54158805f092e) (w 0x394249848303ee 0x16dc11789248097 0x26621f1c3e30b2e 0x9ac1f185670026))) (q (q (w 0xac40348265009a 0xf22132c4130daa 0x52c231829d134e 0xb1a0a5c4970246) (w 0x1a413283e304d6 0x114402584130296 0x7dc241863f00be 0x39424984970932)) (q (w 0xa7409584a88097 0x125c24c82530642 0x269c00889ca8297 0x19c29a82530296) (w 0x269a132c499092e 0x16dc1e482e10482 0x48c2cb859308c6 0x12a624b80690a5a)))) (q (q (q (w 0x99c13586730725 0x12a403183e3135a 0x10b422782650826 0x1b54158863f0096) (w 0x17c24b83750932 0x120c24981f701ca 0x19c29a814a8097 0x99613383e28297)) (q (w 0x52c20984a900c6 0xa240a488a30b6a 0x125c1ba84990096 0x124c0fb80e500be) (w 0x1bc431a404b8906 0xd1c1a8853504a6 0xe4e4b2879c8297 0x99c2cb850b018a))) (q (q (w 0x104c0348355134e 0x18fc36a82b10296 0x124c2418499092e 0xd1c0fb80e500be) (w 0x14d41298ab48297 0x1a2158c34706a2 0x16d4158841304ca 0xc7c0a48a951146)) (q (w 0x126424b814b0512 0x39402f84930906 0x26bc4dd812303ee 0x23a2025c04b125a) (w 0x4320a5c7bb0502 0x15a025c04b0906 0x120c24b85670642 0x12c23286e30682))))) (q (q (q (q (w 0x7dc072805f0906 0x15e00989cc8097 0x163c29f85a50295 0x137a086c8af0f7a) (w 0x1d2c39a875f060a 0x7de224842c8297 0x1a8a132c30d0f85 0x294068859d07da)) (q (w 0x25cc419837f12f6 0x1d043ba8361117e 0xe6c3dd88af15aa 0xa060ec8aa4814b) (w 0xac62418499092e 0x1bac11888970e85 0x1f2a118c79f0eae 0xd06298856f0d02))) (q (q (w 0x14fc340850b14f5 0x16ec1ba86770f32 0x170415882310682 0xdd433b84990906) (w 0x12c0728493092e 0x5fc44b873a8683 0x1dbc365874f0c5a 0x1a020bfc65b0ed6)) (q (w 0x2943cc8897134e 0xac4118817f068e 0x12c24b84990b82 0xd04249848301ca) (w 0x165a052c4830f2e 0x2af428189510482 0x1e6429f850b154a 0x39424c828100be)))) (q (q (q (w 0x125c24180a50ab2 0x181c4e2404b8096 0x296515887d129e 0x10b2072c3210411) (w 0x1cd20bfc0bb0896 0x826397873111aa 0x2a92118c2d50d51 0x39624c849701ca)) (q (w 0xac627780490745 0xe7c1d0804709dd 0xd9c1a242d591ee 0xd461c784dc8683) (w 0xdd603c8abf0382 0xe3e31e842d0682 0x1e621cdca350f45 0x39453e83e393b2))) (q (q (w 0x104e1a188f681cb 0x113e44286b70f45 0xd1403c87c91205 0x1b5422784d106ae) (w 0x126424b853108a2 0x11842b988ab14fa 0x39412685b905c2 0x13dc52d824e89bf)) (q (w 0xfbc3f6424f94fa 0xd3430982ff049e 0xf541cd84d10672 0x93e4558aaf14ee) (w 0x14c41bc845109be 0x18ec07285730096 0xce607285731156 0x114419c880f049d)))))))))) (q (q (w 0x12c2dc853106f2 0x396072824d0ae6 0x93e37787d50fd9 0x126424b80e51549) (w 0x125c14080e58906 0x8b44d543398932 0x18740348203024e 0xe3c05f83c5077e)) (q (w 0xe3e225817f085a 0x1a421f7c3c50681 0x10b4124891509d2 0xd4226fc63d0a12) (w 0x2c40718963038a 0x49a1a8c42506ea 0x30430e806307ca 0x183))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14647012050793696116740),(5,1013428125336658082),(6,30789882634260),(7,9408713264989821378611),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,129758010237125),(15,188186834760201105790816354310),(16,145140366901257),(20,106663500726409),(21,30789882716180),(22,1400997),(23,14832082997),(28,47834258989081),(29,873798943896707223),(30,106663836401810),(31,109414427410578),(33,145138219417609),(34,32643985853457485873356828),(36,11275534473),(37,17114554568),(38,13423149193),(42,15089778950057228369924),(43,8634004074683614609554),(44,100616455241791),(45,562980743438311444),(46,1062978720179380399),(47,132506789396699),(48,1148547113099509926),(52,13691617436),(55,14942214005766452543494),(56,68723637944349),(57,855784545789870230),(58,117269973957713831009583108),(59,106663500832914),(60,106664373272722),(61,113812473921682),(65,981897980142665818),(66,106663500767381),(67,117654656983057),(70,4612172451722599923716),(71,117659959222418),(72,28110846062271158376595460),(73,11216124833512066236456),(74,59927142178848),(82,1080977172750254238),(86,1053962722549907605),(92,1243008891927830546),(96,2676413411687741665481854672516410456178598034),(98,7248601156),(99,544968543952085028),(105,10256781556636623028248),(106,10256777044239291965458),(112,963857191877664914),(113,117659959230615),(114,140203840585947),(116,139653614977243),(117,68726724861989),(118,8389410861),(123,2693476858882863341588),(124,1085496716369977517),(125,855784545655660693),(128,62266542682667527193993337),(132,1053944575775580218),(134,70730646787499310638374932),(135,534854781291855223646099546248),(136,1148550411634417830),(142,584377218714082317750443999394),(150,92367299117154),(161,15704490083),(163,927846539149631608),(164,77380661380294631497326750),(165,102266796212250),(166,562982392571445274),(169,8523096095),(175,8633895951455629451327),(177,102815747006615),(183,1297054836638056472),(186,554657892357997149697965473940),(187,123156108132504),(191,990902432094691475),(193,102266259726501),(195,1058448727910678691),(196,1071985367463542883),(197,102266125508775),(200,7416311777694326096008),(203,10773132750418941878306),(205,11275640994),(206,11544076450),(207,11544101029),(209,2089281327771039405301756061679620),(210,69825900961833),(214,10846928735012546469922),(215,10847144907794660253730),(216,10847144912193109418018),(227,819750800968704162),(228,1035923583082487970),(229,574473698252265855907775398024),(232,19042647932984935764508708),(233,4464440851153048338457),(236,1148547112294113455),(239,1049443179064270998),(244,140202766721198),(249,737844302162181460226912567322),(251,1013430875592007828),(253,855786745148760218),(254,837769594772381754),(257,1058459173606678686),(260,131957099298868),(264,1342130966160039973),(266,2555858464789129534723152861593606),(267,7248076835),(270,59927544922157),(272,132507057873052),(273,128655411134623),(275,589325654989379256912581017763),(277,12684927132),(279,15906349212),(280,8080592743074989826223),(282,62129655570479),(283,91882494631631095138156576),(284,3209985700644721573913),(285,62127574949958),(291,127558852419759),(295,405366852450582597),(297,9408767322481753350302),(301,62129789829167),(305,11216124826914795126824),(306,2089281327771851134103541122203652),(310,97318457409704),(320,77077691979073980256968862),(325,3800470677032324751383),(334,103366643802266),(337,12214280245),(338,102266796572792),(339,4611951761045529501716),(341,128654135623748),(342,117657945956498),(344,594280739766361240182206038168),(350,508946892819038233),(353,4464440851152175808532),(360,139646433435705),(361,129758144454863),(362,4868347822584362579186553594593433),(366,15704457325),(367,72846340749794557503545480),(372,418867204697006109),(374,1564724),(380,8389042221),(382,1548474),(383,3187019),(394,1148539415712719023),(395,571987942693027887),(396,8523276319),(404,113812272791734),(405,1053955574180593732),(412,1148549861408989371),(416,1040442578087477443),(422,1459208065542299714),(424,323987199168924491259285523523698605375640),(426,112163609419970),(428,1071985916682657962),(430,47834259382345),(431,495452590436900937),(434,508965588677877839),(440,963883583378350274),(441,1035941177416278210),(442,4827785479559074084568639739248786),(443,3431364644477501472797),(450,77380144857966262831407275),(455,2654108582435970886680659547347477375053185177),(457,128658296512614),(459,139650191056955),(461,131956831895654),(474,817072465820247528577188773914),(496,39881545962095649261783236684061122696),(497,15033909356),(499,819747499480653884),(501,495452590436917327),(503,8671010166567425573059),(506,123159329726664),(508,127558852665547),(509,83571004350488),(510,1044962120969011358),(512,1044962120968954014),(514,1053968765165625396),(515,1053944575775178810),(516,1513271052884099148),(519,8781708593721816604722),(521,126458200154311),(522,1080987069898670284),(526,14647124667723489001476),(528,8389591101),(543,127008023060630),(551,42373807829941760394808634448636755984),(568,752701397239825061232456826909),(569,126451958202425),(570,1148548762367123630),(572,15101305004),(573,12617998495),(596,347128062080523165056611537079798748111020),(600,1148544911861473449),(607,60480052453443),(617,60480321019942),(619,579426366432104309867192500370),(623,326710621543913777827351569255676465594543),(630,69826572542026),(632,1080966173539663930),(639,15905824827),(643,12214853756),(646,131957099700276),(656,8389533741),(660,1085496717511073993),(665,1080992568865316916),(666,1679549),(669,1144046255069847655),(671,12483272812),(677,117572721930475793989894150),(699,7896062248093947863195),(705,1085496715363410095),(706,596759038582046463027678879880),(707,572013784102264911),(710,1053955576127045821),(711,128655344074844),(717,15905824821),(737,14351864145614343290884),(738,252231819259592726),(739,14499438098204019703812),(740,1769969080590188548),(741,14794631044877875544068),(742,15089787958356128956422),(744,3252489),(745,14315015698961427202052),(746,14499483139698522718212),(747,14610163604140780027908),(748,837753101695270969),(749,14942204997467551956996),(750,3186983),(751,14351918195407746891782),(752,579387977797812130688010534940),(753,14610172612439680614406),(754,3186987),(755,2367765),(756,8389533756),(757,3219787),(758,3252501),(760,3252503),(761,1582161660512826952449269436645382),(762,3186971),(766,1541591888941272553707278082113540),(767,3350823),(768,1085498367583641769),(769,3252519),(772,128657894645946),(776,1153061708312797359),(778,104466155413658),(779,3252549),(781,8389361717),(782,1071983717927633042),(784,855787845599854746),(786,1153061708514123951),(792,3187055),(794,1053948976305422442),(798,990912328102264981),(800,117658147291287),(801,15033409644),(802,32439351566358),(803,120411020517550),(804,873798394140835894),(805,130857656099035),(807,963883581633183830),(809,13355901015),(810,1024045),(812,68726389317673),(814,1297054836503805975),(815,1071985916682657955),(817,1080994768224878794),(819,8892402629444485013660),(821,113261375971486),(822,571991241563504671),(823,8523364145387386757278),(825,113261375897751),(829,8892393622247377756318),(831,5839036483),(834,103914050592914),(836,139654084739296),(838,34088551882790),(842,1071986469458288813),(844,6863008542919500431414),(846,7600896321918478827667),(851,131957099831405),(853,347127563579462398456408937921504815071387),(855,1071983718196240553),(857,12483739775),(859,569509848947351913690638794768),(860,117270416530940167951876100),(861,1071986469458370723),(863,139646433370165),(865,562980743304069140),(866,69822679785510),(868,1148520721666203814),(870,1248968329119399527176746130041626525287186438),(871,7600896327966262542399),(872,828762947891224686),(873,1144016572148334655),(875,113262516822174),(877,84672664223891),(879,824250549083619368),(880,15435849780),(883,8781695141206379839646),(885,1035941175671111782),(886,6577430605),(888,126452226678852),(890,1144042963648503860),(892,1144046259230531642),(895,7896107285735126392890),(905,6044420523312590522178867751460883),(931,1144046258962169919),(989,12214804537),(990,1035930181091786876),(991,14462598659850004201478),(992,2089303612203088261587729672962052),(994,8389492789),(995,8389533749),(998,490946789235949621),(999,3800308533151081578537),(1000,4026990609),(1001,119988322814695694584037380),(1003,8389484597),(1004,62129789820970),(1005,1071985917487964323),(1006,508965588677877833),(1007,7248601124),(1008,562982392772861988),(1009,5302198277),(1010,56630956449871),(1011,1040449724912836774),(1012,30789882757125),(1013,6912770084),(1015,1040432681274646678),(1016,1153061708514517182),(1017,932356736383549611),(1018,8523751503),(1019,69824827506767),(1020,68727060881444),(1021,8523489359),(1022,132506654728361),(1023,1085498367583903945),(1024,1148521271623344282),(1025,1071984270166646953),(1026,6912786470),(1027,71938096822548198619160739),(1028,60480052453449),(1029,1884165),(1030,8523669583),(1032,8389533788),(1033,562984042241630234),(1034,1040439),(1035,8389533755),(1036,495452590436966473),(1037,495454789795766345),(1038,8523669551),(1039,101167350997015),(1040,69826169856055),(1041,128651249950725),(1042,1958015),(1043,69826169856070),(1044,118210789040281),(1045,29140413947945),(1046,1071984270166581411),(1047,8892375605648972603550),(1048,8389484636),(1049,56630687973449),(1050,1040435979809530006),(1051,30789882683409),(1052,562982392772861972),(1053,66524413337636),(1054,65289373781066162262687892),(1055,29139004497942),(1056,7584178244),(1057,53881573171255),(1058,8389484604),(1060,265743168031834134),(1061,1148536115231572022),(1062,69826169856038),(1063,62129789821002),(1064,7181082669),(1065,128658296529020),(1066,1044962120432017571),(1067,1071983718196240547),(1068,1148544913002389679),(1069,8523751531),(1070,1459225657996804132),(1071,62129789829161),(1072,21103746045484012737152831666322980868),(1073,544964695325745172),(1074,131405465313438),(1075,126455112499268),(1076,270246767524913172),(1077,17115575208504905251154860536659836932),(1079,60480052191267),(1080,62129319616557),(1081,8560329686730864517286),(1082,128107803091042),(1083,1071986469458469059),(1084,128658296864836),(1085,59380540547113),(1086,113261375897724),(1087,129205166956671),(1088,14832083004),(1089,8523751527),(1091,53881573138485),(1092,463918595878494230),(1093,92367298715701),(1094,7584178212),(1095,8523726907),(1096,24483441382610166218039332),(1097,16040058942),(1098,6912884786),(1099,1153061708111470767),(1100,12818833518),(1101,68727060938832),(1102,12684984469),(1103,72544035606999844420567108),(1104,62129655382057),(1106,270248416993779748),(1107,1040435979876753583),(1108,53881573171253),(1109,15705358435),(1110,140202430808184),(1111,12483739699),(1112,77380661380308926557708457),(1114,1153061708514156719),(1116,32439351566374),(1118,47834259398735),(1119,56630687899670),(1120,1040435979809480854),(1121,1040435979876753577),(1122,8633932013241286017178),(1123,7382818854),(1124,12684599404),(1125,15906152610),(1126,855787295844130979),(1128,1058450378654703791),(1129,15033876607),(1131,6107619398),(1132,3431364644477501587485),(1133,574473698252265857557378384008),(1134,4169450580208131653679),(1135,68725651185693),(1136,1067481766225600674),(1137,1071986469458534605),(1138,562980743303954461),(1139,968387181864665239),(1140,128651249950772),(1142,1062978720179642575),(1144,102265051635858),(1145,1144042956669296749),(1146,1040443),(1147,126458200121538),(1148,8781505959783715618859),(1149,1085498367583789254),(1150,1067457577842196636),(1154,1071985916682657967),(1155,1053942376752324662),(1157,70729023113665776215015450),(1158,59928887050277),(1159,562982392772878384),(1160,131956429430987),(1161,1085498367852109997),(1162,127558852403371),(1163,100066833408057),(1164,11275280441),(1165,6107619350),(1166,188180185188519328770460614660),(1167,7181320242),(1168,15571149007),(1169,727939572774482331711354249224),(1171,2515296122368746694291070814126084),(1172,1080966173539803194),(1173,1085496718383702214),(1174,15705137349),(1175,59378191736873),(1176,8744815148463807750298),(1177,2271823016320594566124354790293510),(1178,131949784834100),(1179,574473699433001613256558190728),(1180,102265856147493),(1181,100064081969215),(1182,8633932013240480686234),(1183,15704285236),(1184,61028734484559),(1185,5838692371),(1186,1053968765165699183),(1187,562984042241630250),(1188,1035951071812714535),(1189,28110846062271158846357508),(1190,283757564930498568),(1191,113261375897652),(1193,8781695141206178586799),(1194,8117414157133615939731),(1195,4685972937716472815641),(1196,130857723322411),(1197,9740241199025705254936),(1198,15033909416),(1199,10403119253),(1200,30789882683399),(1201,1071983718196240559),(1203,1080992561818869812),(1204,128106796474565),(1205,77077581330124837706023058),(1206,68727060521013),(1207,306275564543836180),(1208,1058472919582498986),(1209,5839069251),(1211,13624737989),(1212,11990725945674023698436),(1213,60480052453446),(1215,5839142919),(1216,1917048),(1217,62129588052009),(1218,117661368910023),(1219,1080956277935153192),(1220,10182859463005369966610),(1221,737844302235972945069583220773),(1222,1085496718383702182),(1223,120960776175637),(1224,270246767524782099),(1225,1058473471284469929),(1226,4611951761595285520404),(1227,5503361059),(1228,927837191622869129),(1229,1148521271623344298),(1230,445889352217042980),(1231,486421748863377444),(1232,963140926683791400864667795462),(1233,9371630605862884007959),(1235,140202430980270),(1236,15906717853),(1238,15033704604),(1239,1053963273782206618),(1240,7896062248093343768728),(1241,1153061708111863998),(1242,508937546970218532),(1243,1148544910854840470),(1244,1751954682080706564),(1245,990912328102273171),(1246,59380205002793),(1247,53882177380402),(1248,8389484580),(1249,30789882757165),(1250,68726724976693),(1251,8389492795),(1252,837738257751826490),(1255,1148547110146531482),(1256,8389451853),(1257,68724644552745),(1258,1148549312122437783),(1262,1058450378587496602),(1263,1148550411634155686),(1264,67707815594504740886708360),(1266,1153061708312830135),(1268,270246767524896803),(1269,8670897547437199876254),(1271,855786744746107034),(1272,1513279301301706828),(1273,8523751471),(1274,117570471166459235906142212),(1275,4899495972),(1276,8892402629997261094961),(1277,1080966173539385397),(1278,4611938249145994944537),(1279,1153061708514549950),(1281,68725584134173),(1282,8389353501),(1283,30789345812518),(1284,12483289140),(1285,1040415),(1286,69824827506719),(1287,900776556162072628),(1289,130857454854335),(1290,102263105110068),(1291,102263104725044),(1292,97318457401512),(1293,101167351980182),(1294,139654084739124),(1296,963877533245440151),(1297,9408915964910835785879),(1299,119860459299015),(1301,927843789497942074),(1302,9408902456310238666908),(1303,11275304997),(1304,77380661222659848177696918),(1305,32988905807891),(1307,14832853164),(1309,463901551501918253),(1311,77077876446498772084834451),(1313,170156637581812646928428209682656945815556),(1316,563012083211132976),(1317,1144027566728003710),(1318,1071983719337189542),(1320,562984042040303648),(1321,7010591510957521100953),(1322,855784546259771542),(1324,7158192485145096011938),(1326,8892402629446632571036),(1328,28110846084789156983209988),(1330,131957099823172),(1331,6913015815),(1332,279253966913970214),(1337,1053968767917203524),(1340,1080966173673971770),(1341,129758144225455),(1342,16108044397),(1345,8523323606392395554974),(1346,12483625084),(1347,139654084739192),(1348,131957099831356),(1349,1148547663123570861),(1351,1053942379637981244),(1352,4161208337),(1354,64685132263725575039074459),(1355,589330793994095836804391616658),(1356,71031550027285117208395922),(1359,12483289212),(1361,4464575970687882510377),(1362,123159128162462),(1363,71938096854073946102120617),(1369,128655343722588),(1373,16107651130),(1374,129758144315567),(1375,71939609590682877617750162),(1379,102263105224767),(1381,1053942376751988790),(1382,100063611674675),(1384,855784546259722390),(1386,3758505989),(1389,106663500800151),(1391,418867754452779037),(1392,12483272765),(1393,102262970744890),(1394,12483272796),(1396,9408924974309382127772),(1397,21103583714416332946942206356913963012),(1399,7600900832114974679198),(1403,128657893859437)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2313333,get4 s2313333 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2313333 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cac3aa89950f31 0x1c0a093c8af0f76 0x1d743da8749054e 0x2ac4db81270e66) (w 0xd4421680b30182 0x124c1c784df08c2 0xfbc19c8499092e 0x12c072856908ea)) (q (w 0x3061928a548157 0x1e8c39689c50ead 0xf1448882d4854f 0xb56225842d0c7a) (w 0x1a4545850b07c5 0x7844f58079017a 0xe841cf82b103c6 0xf141df89110826))) (q (q (w 0x126424b84250c7a 0x12c19c80ab05aa 0x27aa0f0c0e50926 0x1e403481990366) (w 0x23c423183c5077e 0x14bc1e28a9683c7 0xac603280630cc6 0x12448884130745)) (q (w 0x23c40f1846309de 0x92c51f438f8562 0x38c05884610a12 0x3942b784930932) (w 0xf8e2e088968743 0x15bc0f0838f0742 0x2ac16a8499092e 0x12c07284930672)))) (q (q (q (w 0xce424c8497014a 0x126424b80a48157 0xa8c3dd8732814b 0xb562b7864a83c3) (w 0x2ac19c80e5014a 0xce616481e48157 0x1cd43a582bb0471 0x20b211cc77f0e0a)) (q (w 0x2afc23a861d0712 0xe2624c84970ad2 0x126424b81d9113d 0xe86062839a871f) (w 0x126424b82d50025 0x2a64339817485ab 0x13bc297822d00c6 0x8b61a9834f003a))) (q (q (w 0x15bc281850b0741 0xf8401480130406 0x126424b8493045a 0xe241c7842b0846) (w 0x2ac1a3804b069e 0x1241f0402981ca 0x15bc15881e309de 0x108c1c78029014a)) (q (w 0x125c24c8389084e 0xd3c1a380e50926 0x1c72014c04b0156 0x64c49a40a5930e) (w 0x31426580a5145e 0x10044b484e2814b 0x245428141e38dae 0x1a643a5422d803a))))) (q (q (q (q (w 0x245c158c8af0522 0x6840dd81c5054a 0x14bc114822504aa 0x24da0f1c1e3045a) (w 0x21d40528225808e 0x38c1a3839b096a 0xf8c2118353082a 0x118405880c303c6)) (q (w 0x7642b7842b0cc6 0x124c24b84990022 0x12c055835301ca 0x2a9a014c4830052) (w 0x70403c40a584d2 0x113a055c3410222 0x684071c4d50db2 0x8c411581e701cb))) (q (q (w 0x9a40238937081a 0x126424b804b08a2 0x124c05f84250642 0x766455802900be) (w 0x78e36088370d79 0x764071c94901c5 0x1264190849708a2 0x3ea0ecc3571156)) (q (w 0x125c22881d901ca 0xd5c45583210932 0xf9a072c461068a 0x1eec54781e30d6e) (w 0x11c57781d99156 0x94c1d282e30456 0x2604072807911ee 0x114423080ab00be)))) (q (q (q (w 0x125c24980290096 0x2fc21283210932 0x394310829c81cb 0xa72072c321017e) (w 0x396072895f0d0a 0xdd447d83430155 0x161446d40ab8ace 0xd5c1c6839101c6)) (q (w 0x125c228801b068a 0x17c19085670932 0xb2423088ab0052 0x762071c04b0896) (w 0x80417182270366 0x1144071807904a6 0x10b405583210ace 0xa424b849901ca))) (q (q (w 0x2a5403940e38096 0xc8424c849701c6 0x394216844b055a 0xf9a071c4930096) (w 0xb240e58a8f108a 0x924254829f073a 0xb8c29a8201005a 0x38c14e861505c2)) (q (w 0x112c15683210ace 0x10b4055805f0926 0x12c24b849901ca 0x25aa055c9810052) (w 0x38e08884e50382 0x104c1d280470219 0x112c21680b30c7a 0x794016825481cb)))))) (q (q (q (q (q (w 0x1bb451d8090805b 0x8e455983930e56 0x49c36a87bb15aa 0x22c2086c8ab115e) (w 0x7ac016839d0b6e 0x9fa0e0c56704d2 0x14fc39584c50b4a 0x7043de858f14e6)) (q (w 0x2cc216810d0342 0x1eec07282c9024e 0x124c0258451115e 0x1a2072c02900be) (w 0x66c1dd8589023a 0x6fc01e81b9073e 0x18f405f80fb0826 0x1ca01ec44b085a))) (q (q (w 0xf415680738182 0x124c02583250b76 0xf601482fd0ace 0x1d743da82dd1389) (w 0x2ac01e80e50e66 0xa402580e300be 0xb7a055c315007b 0x1822086c2c5008e)) (q (w 0x15a01ec03d0156 0x126424b803d134e 0xb1c1ca810e807b 0x99c0df81b30b2e) (w 0xc044d68227003a 0x94c0918201045e 0x126424b84930642 0x12c22580290ace)))) (q (q (q (w 0x64402382c6803b 0x15e225808f0216 0x50402b810d10f1 0x2b426b88f1105a) (w 0xd1c24c8493003a 0xd3c03c80290ace 0x7601e89af0096 0x219c0ec88450f51)) (q (w 0x89c54181bf0366 0x48c10082e30456 0x125c228832104a6 0xa42b383470932) (w 0x1694485408f935e 0x2acc06286f11596 0x2ae457814b0726 0x2ac056c32515a1))) (q (q (w 0xab404784d7105a 0xd1c24c8493003a 0xd3c03c80290ace 0xf44d781130096) (w 0xc940df8254803b 0x43e19081fa811f 0x13ac0d9819903c9 0x15c164858f04ce)) (q (w 0x7d4047810f135a 0x28dc22f842904ce 0x1e400e846508ee 0xd3c01484930ace) (w 0xd1c195804b007a 0x7624c8497007a 0x26ec190858d05b5 0x165a01ec0190256))))) (q (q (q (q (w 0x14fc216850b071a 0x68409382390166 0x44427288fb048e 0x5fc014856701ca) (w 0x1264008803d0096 0x1e5c2498497003a 0x1ce192807280af 0x8341d180a50091)) (q (w 0x19c206805f11ee 0x118c21683c906a2 0xc940398641010a 0x6400b849300ae) (w 0x12c0bf80290ace 0x7424c8011007a 0xc543044057892e 0x126400e801100ae))) (q (q (w 0x14fc0964057892e 0x258c2cb88ab0a16 0xe641c58395058e 0x99c0c8810b02ea) (w 0x17a042c35300d2 0x14fc0a5405f89ca 0x23ec1c385970a16 0x21403980ab0ace)) (q (w 0x159c02f89ad0846 0x44c496863d068e 0x1a4133803d015e 0x15c1a989af0242) (w 0x126400e80110096 0x79a00ec029092e 0x109c02b403d808e 0x125c140801d803a)))) (q (q (q (w 0x90428140578932 0x2a2c57440858b16 0x112c21680bf0442 0x2552055c0290096) (w 0x14fc3de40af8242 0x924285802d01cb 0x53c2308509157a 0xb2417e81270166)) (q (w 0x38407180730f2e 0xbf4249805f015e 0x12c04285b700ae 0x2ac0bb80290ab2) (w 0x28b2016c499003a 0x14a401680738442 0xb6014804b003a 0x3c207829f0d9d))) (q (q (w 0x19cc43e80131456 0x269c4a7866b0022 0x742ac85b7005a 0x15c0148499092e) (w 0x2cc41c8754805b 0x14241518461029e 0x1e642ca822105da 0x5dc4ff82450496)) (q (w 0x742ac80ab112e 0xbf424c804b00be 0x2ae016802900ae 0x3c2dd8303081d) (w 0x4443e80131456 0xb405589a7129e 0x126424b801d0ab2 0x402016c0570052))))))) (q (q (q (q (q (q (w 0x26640c1821f03ce 0x1414456866b10fa 0xb5422e822101f2 0x15c0168477146e) (w 0xa402f801d0ab2 0xb624c84970096 0x80c403808f01c9 0x125c2ac838900f2)) (q (w 0x12c1a780290932 0x9540d082b0811f 0x35c27e81ed0f76 0x118c06180fd01fe) (w 0x48405780b1033a 0x17c285808f002e 0x10ac2db805705fa 0x18c2ac8085005a))) (q (q (w 0x74025852900e6 0x2524158408f8052 0x30c06b81e70f76 0x6741ca86db0d3a) (w 0x1aac281822d00f2 0x17c047867b0b2e 0x15c1a78499092e 0x18c2ac8085005a)) (q (w 0x74025852900e6 0x21243a440858052 0x1b6c06180d70546 0x13fc33d86ab00f2) (w 0x1ccc3ae87b504e2 0x126424b8559010a 0x14a40168057069e 0x216014801d0096)))) (q (q (q (w 0x1e423082030a11 0x2140bb80af029e 0x14a42ac842b00e6 0xd3c24c8497003a) (w 0x15c17e804b005a 0x31415340738052 0x16ec53d8a130a16 0x17c00e855900e6)) (q (w 0x15c025802d068e 0x117407c402d8052 0xa40f4802d146e 0x23e200ec483003a) (w 0x994435402984ae 0xb620d85a1055e 0x10ca025c0330be5 0x15e2e985c3019e))) (q (q (w 0xdc202fc4d30f55 0xd9404640738686 0x23445040858afa 0x2ae45e857c811f) (w 0x5400880130c69 0x14ac34a8594815f 0x175c20e894a81af 0x1bb413e82fb0b46)) (q (w 0x214425b8831108a 0xa0a070c9c1031a 0x38e15d8275016a 0x128a072c01d01d1) (w 0x594074c49f003a 0x170c17885d281f3 0x84c0e785fc81fb 0x3fe3ef857f042e))))) (q (q (q (q (w 0x1d2080c1bd0fcd 0x16c3dc40758a36 0xb6a02dc7370e9a 0x1cfa085c615113a) (w 0x14443c3410f861e 0x23cc3dc41118f1a 0x476483874a8227 0x7f2090c4070ebd)) (q (w 0x1cf2093c6d3072e 0x289c2804141902a 0x13da0a5c92b0aae 0x10ea0bac3af0a8e) (w 0xff20bbc3fd02ca 0xa7a0bfc43902ca 0x12dc05741839132 0x4401f866b00c2))) (q (q (w 0xe9a01fc013002a 0x1382057c41109d6 0x16432441919126 0x4c33580110b66) (w 0x16640a8673002a 0x168c01f84b50dd5 0x4c008894f001e 0x740418417002a)) (q (w 0x2a92007c0591496 0x292c007864f0912 0x10742d1400f80b2 0x12340074011831a) (w 0x16bc11f85b28027 0xd42e2868e802b 0x4ec48e40358066 0x634002800d04fe)))) (q (q (q (w 0x113402380ae807f 0x1d4413b873c808f 0xf601e833880b3 0x169c041c3d11141) (w 0x18e429189d10aa2 0x2be3df85cd0baa 0x3a0ccc36911f5 0x26320cdc5630ac2)) (q (w 0x289a0cec1bd09ce 0x1f1439b41b3890a 0x16540dfc50b0f72 0x24aa0e0c55709ce) (w 0x164c1ed81b38366 0x1c1a0e5c5570a02 0x2cc06180c9020e 0x1d3439b805b0b8a))) (q (q (w 0x16c005878080b7 0x6840e5822102e2 0x7743db874d055e 0x9a427381b703b6) (w 0x139c26e819d0382 0x2484007405b8aae 0x139c0e0826900b6 0x194273814a80b7)) (q (w 0x41e134800f11da 0x19408381b30a01 0x10d2083c4e70aae 0x105c1d4844d1346) (w 0x2c1ab878106e2 0xf741de84db00fe 0x139c0db81dd0a02 0x1a4134819d0e9a)))))) (q (q (q (q (q (w 0x155c0838a5d0f1e 0x155c27384dd04d6 0x1fc471800e80ff 0x9ac2ab810700d2) (w 0x1fe2c8858b04d2 0x6fc2ab84af0b2d 0x1e6c02d84e700fe 0x1ec03c800e80b7)) (q (w 0x15b4007407780ee 0x121c0bb40798ad6 0xe7a03fc36d00f7 0x1412083c367069e) (w 0x1494521414b944e 0x27442d485ab103a 0x2f605e807682e3 0x3a0bbc49d001d))) (q (q (w 0x230a0d9c3230642 0x147407f41bf8606 0xc6c4ee40ff90e2 0x72e0b3800e8383) (w 0x140c28483df078d 0x14f41f5857c839f 0x156c2ae800e83b3 0x78e306823683bb)) (q (w 0x3a0f2c2c514a5 0x3a0f3c3ff02ca 0x100c07441e9891e 0x7a624681e883d7) (w 0x3401580fd050d 0x168c0c084d481fb 0x144438b41818982 0x1b1c349806e83db)))) (q (q (q (w 0x944121859483eb 0x7f60b385ba83f7 0x1d4a058c0b100ed 0x105c39f42038612) (w 0xdb426d420d8e7a 0x87e18787368427 0x1b6035806d0aa1 0x264c007856b0dcd)) (q (w 0x225c1938012844f 0x87e10f87208027 0x1702114c93b0f71 0xaf43b7422b8912) (w 0x1dba116c7b10e3a 0x4ba117c71d03a6 0x640974017802e 0x25e04b80768033))) (q (q (w 0x1da095c12b00ed 0x37403b40bb8176 0x496092807681bb 0x140203bc11f00ed) (w 0x49449e411f8ad2 0x8c62b486e6825f 0x7620bac4bd02e9 0x106401641d9896a)) (q (w 0x14e02980fe805b 0x7a203dc44300f5 0x18940f440ff912e 0x1d7a11cc7550e72) (w 0x7a43aa424395c6 0x1d644e4875e848b 0x8e43ad8245112e 0x6544cf42458e72))))) (q (q (q (q (w 0x2baa0cac51d05de 0x946505824793a2 0x78a129c2b70e45 0x1b3412341e38272) (w 0x20742c38a0b04ab 0xbcc25a85ab05f2 0x195c36386930ebe 0x2aec12987230af2)) (q (w 0x9963ae82450ec2 0x5c4143813d08d5 0x1a4c3af82f30c36 0xf5c31386570d8e) (w 0x69443d84cb0bbe 0x1b1c3498939096a 0x282c0d2c1cd0e46 0x99425a858704cf))) (q (q (w 0x1d74122876104a6 0x174c3fb85de84cb 0x186c17c8311027a 0x132c1eb875f0b66) (w 0xa1c4ce85a1137a 0x195c363869304fe 0x2b843af426b9416 0x1c3449c826b0503)) (q (w 0x21143af426b8e46 0x9ac0ce87590502 0x9143b08abb04a6 0x9943ab87390eba) (w 0x94e27588b0848b 0x99639c81270d19 0x25e2140c1270b65 0x13c42d4885d027e)))) (q (q (q (w 0xa7632b86c71252 0x1d84135819d080d 0xadc3af8ae10b7a 0x9144fd87230eba) (w 0x1ce43aa875f0e46 0x7451342458ea2 0x6840c5826500ce 0x24ac2ab85010a06)) (q (w 0x1f143ac850b131a 0x2b843e3875b108a 0x996144875f0e46 0x1c3449c89d30539) (w 0x912135c72305f2 0xdac03d424584ca 0x1d5203dc2450eaa 0x2b840b842458912))) (q (q (w 0x16cc3a983130ebe 0x1b1c349847f101a 0x1d5c12287610cae 0x8e2132c75500f6) (w 0x9f42d442398b7a 0x12d42d187f904fb 0x1d6c152c929053b 0x1c8c443875f0472)) (q (w 0x1d5403d8757096a 0x1d4400e8753082e 0xbe4238426584ca 0x183c31589d108d6) (w 0x5c40fa85cd034a 0x2b8415b8a0b0b56 0x1b1c349880d103a 0x1be42bc87610cae)))))))) (q (q (q (q (q (q (q (w 0x1ec3ab875d04ca 0x74203dc7230ebe 0x1f3c0d381cd1272 0x1d7415c8739115e) (w 0x73426784ee82e3 0x203413341a580f6 0x1d540d282390ec2 0x1d7415c81710512)) (q (w 0x1ec2758a7882e3 0x1d7c20b82a4834b 0x6943b082450ea2 0x1d6c26780e50ea6) (w 0x1ec0b8870d09d6 0x9ac3af41718e46 0x5c43ab84e909ca 0x1bda03dc37900f6))) (q (q (w 0xa0c07180b303ee 0x24bc2cf89b9068e 0x1d7432b8693137a 0x9fc04e89f482e3) (w 0x27dc0b885a5050e 0x195c349870d1272 0x1ec3a787230ebe 0x26e4264417188ca)) (q (w 0x31c14185a50132 0x33c1098750818f 0x10742d189b9012e 0x6dc14880c7031a) (w 0x263439c88af0342 0x1a4c0b884e7033a 0x174c2eb87550eba 0x195c233872305f2)))) (q (q (q (w 0x155c363875f08d2 0x67439c40c79576 0x31c15c82a90e1a 0x1b1c34980e10eb2) (w 0x1d7c3ae87230cae 0xbec1bb40c79576 0x24e40b889d30ba6 0xbe432b86c70e1a)) (q (w 0x49a067c75f0e46 0x16cc067875b033a 0x3843ac82b70f8e 0x195c36386930eaa) (w 0x1d4c00e87610e46 0x90c3ae875f018e 0x105c2448750818f 0x12d4391826f0b46))) (q (q (w 0x1d4c3aa80c70eae 0x8e44fd40cf803a 0x1d54391875f019e 0xbec46c85aa819f) (w 0x5c613782a9024f 0x6b20d2c54d06bd 0x6de141800d0326 0xd240048ae113d1)) (q (w 0x20740db809f06fe 0x188c4f885d70c06 0xc644e8888300aa 0x195c17c81a5048e) (w 0x201439186930d8e 0x1d842d1807b0e9e 0x1d5c25a875f019e 0xaec4ad41b7818e))))) (q (q (q (q (w 0x27c42eb85d10572 0x274444180550c46 0x1d5c17c807b0e9e 0x1d7c3638657018e) (w 0x1d7439180cf0ec2 0x64c1a487ea83a3 0x9cc13a81ad0012 0x207440281d1036e)) (q (w 0xc644e885d70c06 0x1d3c25a81a5048e 0x31c3ab82f900f6 0x1d7c34986c70cae) (w 0x6de39180cf0ec2 0x240e8c18d0995 0x3c407a80b506f6 0x10ec37b85d90186))) (q (q (w 0xd843a8843d1052 0x1ce40db835706b6 0x175c12381530632 0x1d5432b86c70d26) (w 0x69439182f913a2 0x12d406787610ebe 0x1ec3a780c70eae 0x121451540f18eba)) (q (w 0x14c42818a5d03f2 0x1d4c169847f0dfe 0xbec11085ab08d2 0x3843ac80f10262) (w 0x1d5c3aa80cf0df2 0x1a4c3af8723018e 0x1ee03d86570d8e 0x16ea063c873052d)))) (q (q (q (w 0x207412a40138026 0x2b6c0ae8018819f 0x3c40ae801681e3 0x1394205859281e3) (w 0x6de288870082bb 0x7b40fac2bf05b9 0x7dc0fa871c83ef 0x7de288876883eb)) (q (w 0x1e720fcc5110ef1 0x144429286dd048e 0x144429285e08473 0x37c41780dc8487) (w 0x372122c36d06de 0x1e72109c19b0426 0x180435342558a22 0x157c412811284cb))) (q (q (w 0x996353826504cf 0xdac21d844315ed 0x9ac06f821284d7 0x1a9c272836b10aa) (w 0x1a9c0cd88fa8427 0x84c0fc865302ca 0x13640c1811284d7 0x9ac35385310abe)) (q (w 0x714242800e8307 0xc0c20b829f0222 0x16f408985b30862 0x139428581830b26) (w 0xd5c135821303f2 0x7dc57b86a70822 0x84e1358a1a8307 0xc9c14981910225)))))) (q (q (q (q (q (w 0x96412141918606 0x23d40904259865e 0x2bda135cab30b4a 0x4bc1358113091e) (w 0x139442a82130322 0x254c00741918d4e 0x13940c181910336 0x136a0c1c6a703ee)) (q (w 0x1a9c1b384e504ce 0x6620c1c1f70306 0x1a9c0fb81830ac2 0x64613386a68307) (w 0x84e27381bd09c1 0x215c27189630015 0x3a005c19115ee 0xa4624382678916))) (q (q (w 0xc0c19285b30225 0x72e005836f0396 0x1c42d283d904b1 0x4dc12142599566) (w 0x3d44a683d30ff6 0x7b402082c30706 0xa8427381b705ba 0x8cc061824501b6)) (q (w 0x19bc007829f052e 0xdbc1ab81830d4e 0x3d62d981cb0016 0xbcc184812f0241) (w 0x37c46085b311d2 0x2c1b681cb01ea 0xa2442c884a8017 0x2e0e5800b0226)))) (q (q (q (w 0x1a9c3f885bd15ed 0x5442d2833081eb 0x7d412c84331566 0x84a090c41703da) (w 0x3c1f4812107fe 0xc0c1938325063e 0x1a9c00e811101ea 0x3d600581f90322)) (q (w 0x105c23487f70485 0x64c472412187b2 0x4be30d83d90486 0x1684361882b0121) (w 0x484097835d0fc6 0x20dc1ec85b30622 0x7d44748a0b0c36 0x44c0c1826503da))) (q (q (w 0x2e00581f901ea 0x24600588150239 0x7a207ac2af00e1 0x7e2090c5bd116a) (w 0xcc432e80c90912 0x17e455985a50c8a 0x148c548821d0baa 0x48408482af1046)) (q (w 0x4743538af701ea 0xc1404881130016 0x24408981210212 0x2c08e86a715ee) (w 0x24612a800b85ba 0x8e2064c46911bd 0x22ac0488a671046 0x126c0bb40f58016))))) (q (q (q (q (w 0x16ac17988e88213 0x208c36e8250825f 0x2c45581a514ce 0xadc47441378122) (w 0x3da0bbc2dd02a3 0x4dc067816d027a 0x15142d985250626 0x1a9c2bc81a50b5e)) (q (w 0x22ac0488a671046 0x3de2d2800b0fa2 0x90a09bc48915ed 0x11a400a85b30626) (w 0x36c14f416d8a46 0x16fc0fd831b036e 0x39423f864701ee 0x44c0d2816d0222))) (q (q (w 0x22ac353850b026e 0x2c0bb812f0122 0x4be09b811281ef 0x2bda07bc0f704d6) (w 0x17820b6c11108fe 0xc6418b8071043a 0x148c0af81a51042 0xabc2d080911156)) (q (w 0x4bc16e800b023a 0xb0406740f781ee 0xbdc2e885ab0086 0x68c12385e31266) (w 0x8f40d28a0b0a4a 0x299c40c84d50226 0x106c088801d010e 0x7e41b084170832)))) (q (q (q (w 0x22ac41186a70af2 0x33e00582dd0122 0x134208ec3130cd9 0x2bda097c4d5047a) (w 0x33e06780f7087a 0x24409b883303f1 0xd2419e40f7819e 0x28c2f585c7076e)) (q (w 0x282c44488d70f7e 0x21c0c0812f104e 0xd844bf85a3101a 0x22ac411852303f2) (w 0x44c067800b0122 0x11a40b6408781ee 0x148c12182f70b56 0x2c45581a5010e))) (q (q (w 0x24407b8113103a 0x21e07b81131416 0x90c2ef805103c5 0x186c3e885b30626) (w 0x148c353857905e6 0x2444068a67103a 0x734474800b1156 0x20942cb40cf82a2)) (q (w 0x16ac09c833504ae 0x2bdc208850b05ee 0x7d404381f70d4e 0x14c44fc40f7819e) (w 0xc4c0a985b10666 0x7d407b880d01ea 0x1044048850b019e 0x21c0fb86a715ee))))))) (q (q (q (q (q (q (w 0x282c50280f4819f 0x33c072880d0222 0x442005c0910016 0x44c00e82f71406) (w 0x22c40f440cf8016 0x2c08984110b7a 0x1a9c04381f709d6 0x95c2cc40e595ee)) (q (w 0x7a40b48567066a 0xbcc30d84650966 0x2bdc20885bd11d2 0x21c0fb86a70a16) (w 0x3940fa800b0226 0x21c0fb81b70896 0x90c20b8038810f 0x7a40fc82330fca))) (q (q (w 0x2442918af70912 0x2c089801d0222 0xe616e8087019e 0x7a2043c8430e75) (w 0x18440074091864a 0x16ca067c48d03fa 0x74a072c737043e 0x165a07ac2c3103e)) (q (w 0x200a07bc9151432 0x14389411189d2 0x257c08540058172 0x282c2a585ae826f) (w 0x2fe05f842c8273 0x10ea0a8c53b0f45 0x5ac52840dd81ba 0x1f4252415f8626)))) (q (q (q (w 0xc6c00741698102 0x140a0b5c2d9063a 0x71413340f781ee 0x7c20b6c0db053e) (w 0xcec42784fb0a72 0x176c2eb860b0012 0x11942164177896e 0x60e02e800e8303)) (q (w 0x186a0c8c2c50c81 0xadc19a41818302 0x1b94045808905d6 0x22e27a80388113) (w 0xadc41d87cd0021 0x175c008c2eb04e2 0x1e5c23486a10cca 0x27142d582f907b2))) (q (q (w 0x743c1808905d6 0x10740bd814c834b 0x25644a3414d88aa 0x1df20dbc749060a) (w 0x5320e5c78b082e 0x252c2eb84170d36 0x20ec3f482e90436 0xf640448271056e)) (q (w 0x72c17585ab138a 0x72e0d28489003a 0x9c415b87cd0b45 0x72e0e582eb138a) (w 0x16f42ac80cf036d 0x72c4e2850b034a 0x2712067c9c50072 0x14643d7408b8116))))) (q (q (q (q (w 0x420dbc0cf138a 0x175c4a5896d0d5a 0x27141ec87e10436 0xbac2d582e90112) (w 0x33c0db82b70fd2 0x8444a3401184e2 0x9c40a6890c819f 0x53617585ab138a)) (q (w 0x176c2f7860b0009 0x22413882f90b96 0x4f44e283d90046 0xbac14282eb0b56) (w 0x9c44e2803909ea 0x1ac44dc86b8800b 0x168c00282bb016a 0xf6401188a50112))) (q (q (w 0xa142d5813d138a 0x172a002c27105d6 0xf6404485ef05f2 0x262417585ab138a) (w 0x8c4528005013e 0xbac14285ab027a 0x5342eb400584e2 0xf64012808908d2)) (q (w 0x271410d82eb0b56 0x22c0f9409f800a 0x252c04f84550006 0x168c10d85db0c16) (w 0x16ac4e283d90986 0x224002802505d6 0x55c067400384e2 0x7cc053811900d6)))) (q (q (q (w 0x172c2fb8271108a 0x22401285db0c16 0x86c17585ab07b2 0x168c22a8005138a) (w 0x204c0bd81350986 0x141388309128e 0x164e282eb0b56 0xbac2d582d105d1)) (q (w 0x1600880050f6e 0xa008c3470859 0x148c2ed4003800a 0x162d585a705ee) (w 0x1423484670bb5 0x1ae46b877a800b 0x165406b824104d9 0xe42d340898a06))) (q (q (w 0x27e01c85a88117 0x1b02053c2f30fa1 0x64414f40cf856e 0x29c37440d7852e) (w 0x1a2053c6c1019e 0xc0c534407780ee 0x29e05386e4819f 0x49408d83bd00d1)) (q (w 0x1f4a08cc20703fe 0x12d4533411b84f2 0x1a3c1548034826b 0x4d408086a4806b) (w 0xcc01b84368203 0x1a6a080c1010d36 0xdc06d814d886e 0xbc35a41578066)))))) (q (q (q (q (q (w 0x992017c43d085a 0x6de3e28191833a 0xd1c059802f0299 0xdc350838101e6) (w 0x1a5c15b80310066 0xbe34586b10202 0x1a0c16281570fdd 0xbe09a86a5005e)) (q (w 0x1a1c15f89610d15 0x1ac401a86b1005e 0x13a4113402f8d16 0xce566875c8063) (w 0x68a009c5590025 0x29c2e94035814e 0x3ce05385d4806f 0x152080c0a70bad))) (q (q (w 0x29c2ed4055814e 0x53605385ca826b 0x1be01780a700dd 0x55e01780a70b99) (w 0x68e053802f0bbd 0x72e01780a70bc5 0x74e01780a70f7d 0x220f1c02f0b85)) (q (w 0x29c4a54009805e 0x7ce01785c883db 0x7d6053802f10c1 0x26820fbc0a70f81) (w 0x7a0fcc0a7005e 0x107200fc02f014e 0x29c2a541fb805e 0xbc4dc41fd805e)))) (q (q (q (w 0x29c0178932840f 0x84e05389268423 0x15a025c0a70095 0xb202bc02f014e) (w 0x29c2fe402d814e 0x29c01780e08437 0x29c017821481c3 0xbc05380ae842b)) (q (w 0x29c01780fc815f 0xfe053803e81fb 0x14a03ac0a700e9 0xbc1234053814e) (w 0x29c09c421f814e 0x29c5304139805e 0x29c0178176844f 0x16053800482ef))) (q (q (w 0xda017c02f0235 0x105c39440a783c6 0x20cc3b1411b8e4e 0xa2c21a42398f0a) (w 0x90e09f81ec8483 0x9163bf843d0f31 0x2c2066c0cd03c5 0x26c44004247852a)) (q (w 0x8b43824251863e 0x13942b0817e845b 0x6b20bfc7ff087e 0x3a212ac1cb0c06) (w 0x74a12bc08100fa 0xd1c0c042598a82 0xa1c4ce80b30996 0x17c40e5418185e6))))) (q (q (q (q (w 0x99e09a860e84cb 0x1cac135c0390f89 0x9e60a280f084db 0x74a142c31f0cbd) (w 0xb6a145ca0b002a 0x4cc08b4125824a 0x22d4084409b8136 0x140c50c85988527)) (q (w 0x26604c828e852b 0x68a039c3f900e5 0x602147ca0b101a 0xa5e22381930576) (w 0x26f2152c2f30f45 0xa940c982b3133a 0x1d9c14b8790854b 0x17b400480b90692))) (q (q (w 0x9d4265813d0202 0x9fc4ce828704e6 0x64c33482f30a4a 0xa943d183d90566) (w 0x1fc06e42978f42 0x1fe1b584e510aa 0x16a40d182f5006d 0x20a06ec57b07da)) (q (w 0xbdc56f40838a3e 0x1fe221807e854b 0x6ae0d5830b0519 0xa9e11189ef053d) (w 0x12d4402812f04a9 0x2ae4a080aa8553 0x7ac07c8161054d 0x1e32153c31f0aca)))) (q (q (q (w 0x183413142ad8006 0xaf613c82d88563 0x20c0d7c217035d 0xc3407985ff051a) (w 0x155410a86330c72 0x1ca210ac51911ba 0x1702146c5e905e6 0x26cc10282bf83d2)) (q (w 0xadc39442c386b2 0x203410f42c78f16 0xb4e29180f28593 0x3c1dc87f300ed) (w 0x1de10281ff0232 0x21208cc41b0b45 0x1e1c3c6850f0fba 0x15cc2b787890f0a))) (q (q (w 0x12240f487730ace 0x14c433088250f1e 0x7fe2d9878e810b 0x1ca216ac30303d2) (w 0xb541908753055a 0x1e1a0ffc30303fe 0x10ec42685350296 0x924222878502d6)) (q (w 0xa6416581a1038a 0x121c0428a55053e 0xa442d9810f0406 0x1ca43e2850b03fe) (w 0x52e244878f0f1a 0x5ac13cc27905c1 0x5ac102803882d7 0x80c39487c50296))))))))) (q (q (q (q (q (q (q (q (w 0xa440ff85b3021e 0x1e34244878f090e 0xb3c0d08028821f 0x9dc17388b9121e) (w 0x1e24146878c8053 0x80e01c89c68297 0x524009878d0ea6 0x52c2de848f091a)) (q (w 0xa618280288293 0x21401481210ea5 0x1cfc15781e903fe 0x1e340a5878b0292) (w 0x154419688448053 0x55c30186391246 0x15e402089570396 0x16bc00a8a0b0b66))) (q (q (w 0x1e341638815099e 0x106014878f0296 0x18e42a884f50015 0x2e267857902ae) (w 0x5840b2810b1079 0x2c1f4800f02b6 0x5a40ff86fd0892 0x1d4c2d780151416)) (q (w 0x1cfc39487c511ea 0x52c3c6810f102a 0x2e014878f0f16 0x2c02081910e21) (w 0x1f140a588150e7e 0x1e3c3c687630e52 0x27a412a400b8052 0x167420d84d5006a)))) (q (q (q (w 0x1e1411c8361101a 0x25cc39482f30016 0x1d8c40a8a0b002a 0x1e3c08787730cc2) (w 0x2e3c682c70052 0x195423582630549 0x15e417985ab13a2 0x1ca40a5878d058e)) (q (w 0x55c315806f0c1e 0x5260c981808083 0x2c16384470e52 0x203450580150082) (w 0x1063c680290f1e 0x58412380bb0595 0x230414f8299106a 0x23ec1ff81e7001e))) (q (q (w 0x205439f8447020e 0x1394208816903fe 0x1e3c00580410f0a 0x214087814b0052) (w 0x64c44888a08017 0x1e0a014c261125e 0x51400b400b8016 0x10628b80ea802f)) (q (w 0x262042c2750011 0x28cc06a4099813a 0x84a04ec2f1107e 0x9d408c40d587ae) (w 0x4ec03a40eb83ee 0x64c4de886304fe 0x43e29c825a80eb 0xa2a08cc2b71385))))) (q (q (q (q (w 0x238c034414b901a 0x61413c88cc82b7 0x30e06187ee82cb 0x2920b4c01d0015) (w 0x18e2052c2050636 0xafc4d9419182ae 0x7fe15f85ba83cf 0x1de28180770a01)) (q (w 0x5e16c801705c1 0x21942b8805f0f45 0x14c418f829f0342 0x58e0b1801680bf) (w 0x2314105806301e1 0x3c61fb859680c7 0x82e4d488e111f9 0x42415380f101d1))) (q (q (w 0x76c0ef81210446 0xa6414f81b50416 0x18c15e40e9863e 0x26f43974063918a) (w 0x3c645584f90e2e 0x2794518824d02d5 0x1f4040831f003a 0x11f41c5842c836b)) (q (w 0x1104244837313c2 0x131a0edc01d1052 0x12ac53e842d068e 0x76c12b8121094e) (w 0xb2c29a80190176 0x92416c82e1028a 0x1f40da80ad0182 0xa6414f801d0102)))) (q (q (q (w 0x1e7200cc8ab063e 0x266c46381ef09f2 0x14c402f8a8905c6 0x3a453e816103fe) (w 0xa7c0d088c50392 0x6600c88ab063e 0x6141708161002d 0xc7c14f801d0032)) (q (w 0x4240f581fe802f 0x714460822303d2 0x5e00b831f053e 0x66090826d0f31) (w 0x641154017802e 0x3ec008405f836a 0x16a41718251098e 0x92400c8a7d1156))) (q (q (w 0x17c12b84ab094e 0x5c18f808102d6 0x4da008c1b5003a 0x13a448a40ad81f6) (w 0x4406287a28183 0xb2c29a83550182 0x6453e8a2104a2 0x10b41a386c900fa)) (q (w 0x12ac2538249015a 0x2040b5805f04ae 0x6d400e8017063e 0x624008812c80fb) (w 0xec162833f12c6 0x29f4056842d00fa 0x92436482010032 0x17c12b84ab094e)))))) (q (q (q (q (q (w 0xc7c040816b049a 0x460da801d002e 0xb2c07880d913a9 0x2324128403b8a62) (w 0x17e36482c51446 0xec02f84030ae9 0x1b2400c8a7d03fe 0x18c0b181ef02ca)) (q (w 0x7418f80170022 0x7fc29884f88077 0x7bc01d87ab0286 0x29f4008806302c6) (w 0x5c18f801d0032 0x4e2de80128023 0x16200bc8af1129 0x12d42d180871066))) (q (q (w 0x105c44a40198e72 0x62019c0330efa 0xd841204019841a 0x17e02c85a28077) (w 0x17c01d80870e9d 0x1d44001811a8077 0x12d401d84170efe 0x122400e800b0032)) (q (w 0xee27582248033 0x740058417002d 0x5e009848d0366 0x2a8c387825303d1) (w 0x122400b873d00b2 0x12340d980190822 0xcc00985bd0606 0x74005848d0366)))) (q (q (q (w 0x73a00bc4890026 0x92c03089710686 0x740b381e90dae 0x12e425d80568033) (w 0x1c429285230b46 0xc0c17382af0b52 0x9dc3d087a30cd2 0x1ddc20b87570e86)) (q (w 0x122400983290032 0x7400580170ab2 0x1431b40138242 0x4c2de85ba802f) (w 0x4bc2a940138ab2 0x4242db88d08033 0x142c32187988067 0x277c4ae40578026))) (q (q (w 0x69439540598026 0x18e542805f8eaa 0x19c513892b09ce 0x4c00e80590316) (w 0x15c08f85590a06 0x19e03984da80b3 0x2844b98997014d 0x1d94395852508b6)) (q (w 0x119c20b891b0cca 0xb8c2d5877508d2 0x1840e388010c86 0x2c03384e7130a) (w 0x17408f83ab003a 0x156402c86bb00ee 0x492039c01300ae 0xd9c0d98a270a6a))))) (q (q (q (q (w 0x66427288fb0462 0x156435d811f003a 0x1f602b805900ba 0x1f400980730f31) (w 0x15c02c805d0212 0x18e009806280b3 0x1ce084805714f5 0x18a03ec88b0ebd)) (q (w 0x15640848073120a 0x1564052810880c7 0x17c3cc406380c6 0xfcc2a940738026) (w 0x7ec0d4886f100a 0xca040c5a30356 0x18dc040403385c6 0x1f3413780050202))) (q (q (w 0x119c332872b0a4a 0x13d401985ab08d2 0x7400586430b5a 0x1e640f087410f22) (w 0xa4c02c80130af2 0x12fa019c07300c6 0x1caa00cc3630032 0x4c031c7990c36)) (q (w 0x24318801880e7 0x1aec0808037012e 0xbe433284b5132e 0x13d4234846700be) (w 0x7400584170b5a 0x1dd43f2872b0f32 0x15c2ac857900e6 0x4c02c80330f22)))) (q (q (q (w 0x29a004c01d0016 0x190c395852504e6 0x119c234845b1286 0x105c25a85a30cca) (w 0x1e6400587910eea 0x14041d58063003a 0x1640198009066e 0x262ac801300ae)) (q (w 0x4e06d82c50535 0x6639a82b70f69 0x7416886f50b5d 0x13ac08681e88067) (w 0x206c392820900af 0x1bcc2d787370e5e 0x1cdc0088ae10582 0x11cc48c81e10b5e))) (q (q (w 0x283a02cc7270032 0x16437a853300ae 0xb04379891903c2 0xcc08d872708e6) (w 0xa440dc80128067 0x78439580330027 0xce16086f31232 0x34c2a6854f04c9)) (q (w 0x16ca02bc36112f6 0x46c00e82d1037e 0x7648c81e10542 0xa8400e80c30865) (w 0x76217891903c2 0x1fba02cc2b70e55 0x66c300405f81b6 0x1ce23987a080c7))))))) (q (q (q (q (q (q (w 0x17a02dc00900b5 0x15840ae405f858a 0x21e012821a8103 0x1ed2050c2b70329) (w 0xad40af40a7845e 0x6000803e8183 0x2a01fc04f00a5 0xf14005404f877e)) (q (w 0x30e248800a80a7 0x2a062c3c30015 0x11fc00540d388de 0x3a6240800a81b7) (w 0x2a078c4850015 0x4a400540fb892a 0x436091800a8213 0x2a08dc4770015))) (q (q (w 0x118c00541238256 0x49622883c68017 0x1da094c4510941 0x9cc00040778d76) (w 0xfe028803e8003 0x2a22063c1c3018d 0x1224393412b95c2 0x1cd45708844826f)) (q (w 0x48439541458e5e 0xce019873282bb 0x9ec04c80cb0151 0x7c408a8307083e) (w 0x17940d181e3035a 0x65c1d885fb0bba 0x213c3ec817510be 0x13240bc8235007e)))) (q (q (q (w 0x1cc4299850d118e 0x1cbc39686e10ca2 0xfc0ae8144807f 0x21a019c1690066) (w 0x185c047834d000e 0x26fc09b403f8202 0x13240b4872b02fa 0x1cc439a85190dc2)) (q (w 0x4da047c0330012 0x78c2d180a31112 0xfc1a4808f03f6 0x76417a80370202) (w 0x11a439584c70b52 0x5a440884c908ce 0x146439686e10ca2 0xcc00487310e6a))) (q (q (w 0x131c1be803e8067 0x20c23480ab1142 0x194439a88110a32 0x5a425c803f882e) (w 0x5a449f803e811f 0x25c14287208133 0x15fc055801f042a 0x20c29f859f08d2)) (q (w 0x1cd401f88110a32 0x23c04c84f50ad2 0x98450389b503aa 0xcc26786510b5a) (w 0x7a200fc169082e 0xed201fc72b0466 0x234219897302aa 0xfc2aa81d31136))))) (q (q (q (q (w 0x18dc02a80f30c3e 0x1423384690156 0x1cd440885210a32 0x133c32885ad09ea) (w 0xfe0b484170066 0x68c219867f0199 0x1cd2041c4170bf6 0x5f404181970082)) (q (w 0x223448f80ab021e 0xfc397850d1082 0x5a420b85790ca2 0x1062908734807f) (w 0x13d42aa80170e69 0x133c32881690b5a 0x9ec39040178066 0x205c234801102ee))) (q (q (w 0x15e432888110256 0xf3c39a81690e5e 0x5c39782ab123e 0x2ac4508217047a) (w 0x7340b4841710be 0x1cd200bc03f0082 0x5c09b40418a32 0xfa00bc72b0082)) (q (w 0x5c2448727003e 0x24446140178e56 0x5c15081e11232 0x5e399872b0066) (w 0x1cd200fc0910e55 0x48439180090406 0x5c39880418e56 0x10401f8730802f)))) (q (q (q (w 0xcc1b68727039a 0x12c40f4403f802e 0xfe019872b007e 0x1c241308a490e69) (w 0x15a4286885e8107 0x10439880330a62 0x7e2046c03f0e12 0x1c84393802f01a2)) (q (w 0x442448101006e 0x228457082f501ba 0x14e423384690412 0x20c4b385a70a6e) (w 0x1cac32881690e5e 0x1cd448c8017066e 0x10439887330e12 0xbc10a4083807e))) (q (q (w 0x11a417a83ed0202 0x169c2d488a108ce 0x133c32881690b5a 0x246400b83370066) (w 0x1cc439987090e6a 0x1c8404184f50082 0x10449a402f807e 0xbc2bf408f8e6a)) (q (w 0x1cc43848261011e 0x266a017c03f0082 0x1c8c17181e7040a 0xcc4e385a9003e) (w 0xbc04180410e6a 0xf044b1800e803f 0x7c285811f0686 0x234041802f091e)))))) (q (q (q (q (q (w 0x5e019872b002e 0x1c6a00fc0a70e09 0x1ccc15182b30c02 0xfe0fd8100805f) (w 0x20e07d80c3001d 0x35a046c10905b5 0x239c14c408f85ae 0x443af4091914e)) (q (w 0x43400540998e96 0x29e06285008147 0x1404489804f00d1 0x29e2b580a68153) (w 0x1402055c54304b1 0x199c09140c380a6 0xeca061c10d0186 0x31627d84f90a92))) (q (q (w 0x199c3ed80650249 0x534314401b8036 0x32e1a7834080cb 0x336243814702d9) (w 0x34608987c50f71 0x3764a288090f41 0x77207dc2c107f5 0x2c061c0c30212)) (q (w 0x14c065404f809e 0x216139808480a7 0x3a065c1910aa1 0x704007410981e2) (w 0x44e40a8748821f 0x1d7208ac139006d 0x3a4007411f911e 0x265c0d889b48247)))) (q (q (q (w 0xcc2092c2b30326 0x2462049c3330126 0x1c6a095c0fb0026 0xad415987030026) (w 0x1fbc06c80628027 0x18e15080fb1232 0x4de30080f10335 0x9c4172898b1075)) (q (w 0x944b78650828b 0x116a011c0270046 0x105c4544025822e 0x5561038036804f) (w 0xa420aec4470751 0x30a0afc4e71326 0x27f20b1c10d0442 0xaa402581930572))) (q (q (w 0x9d40fb821f086a 0x168c4cb8a0d04de 0x12e40e880d05f2 0x18640f1834d03a1) (w 0x106420d8055006e 0x16cc0ac88be82cb 0x173c15d804282b3 0x68c1088035024e)) (q (w 0x20142d08159043e 0xd8402584190836 0xd640e880d05f2 0x10241a4835b06fd) (w 0x15401b862303c6 0x15606480da8087 0x168c4cb82750085 0x49e15a87028087))))) (q (q (q (q (w 0x74c05587fb1135 0xd7411f80ca8157 0x105c2d985af141a 0x1bb410c81ec82cf) (w 0x3da0b5c13f0992 0x3de2ab841109ca 0x122c007805d1411 0x1c940b38727090e)) (q (w 0x1cc439b84cf01ee 0x1c40548a1682db 0xb6a0bac7350262 0x16ac57282e30186) (w 0x5b4176817503da 0xe428885230aae 0x195439886510a16 0xa2a0b6c7350e6e))) (q (q (w 0x1fc39384170fee 0x59c0fe85ae80ff 0x296400d872e82eb 0x71418d8139149a) (w 0x121c245819b001e 0x1fc39281750e4e 0x119c50580f3006e 0x19543988651099e)) (q (w 0x6e09f873515c2 0xbb4482808d0245 0x6c0b5893f0aae 0x169c2d482e315c2) (w 0x1cdc328873502da 0x13ea00dc72b0e62 0x5ec2d180c508a6 0x21c17f800702fa)))) (q (q (q (w 0x2114376813f006e 0x24fc01c808b1382 0x6c0e6819d0e5e 0x1cdc32887350caa) (w 0xdf402240078e62 0x97c266858103ae 0x282c0d1401b8432 0x119c00d803713e6)) (q (w 0x14642d4813f0fea 0x89c45040459022 0x194438480450caa 0x14642d4813f0e6e) (w 0x11639a80071022 0x27cc50580f30155 0x194439a84670caa 0x35c102808280ff))) (q (q (w 0x1cbc17682db05b2 0x6f403f8ae110b6 0x16a4171813f008a 0x1cd400385191022) (w 0x11b2003c0e50e6e 0x4fc143404580ca 0x10440ae4065827a 0x194022407f89ca)) (q (w 0x45410940458cf2 0x168422c40838cf2 0xbc4434827f0266 0x2962022c0450106) (w 0x61c2ab84e310ee 0x67c3d583030342 0x83c28a821d140e 0x115a041c71d0a16)))))))) (q (q (q (q (q (q (w 0xf641e684cb0b3a 0x20c114408787ae 0x21c0228083843a 0x1ec438e8a2f00fa) (w 0x168422d4045800e 0x64c434827f0136 0x116c20b870e810f 0x264416581170122)) (q (w 0x1c2c11b816f01ce 0xfa42d783f1010e 0x2054181831103a6 0x17d417985b31416) (w 0x3cc01b860f0bf2 0xc0648023026a 0x1c02285230a4a 0x1dbc0b38244808b))) (q (q (w 0x133c23c807f085a 0xf2c22b40878f62 0x11ec094408b87aa 0x1dfc043882906de) (w 0x1c141bc8167009a 0x78c30b80b510ba 0x244c3a580370202 0x22c03e88150232)) (q (w 0x267c05982e30276 0x12e41a388630aae 0x167c0a184b70976 0x28bc09684cd0b3a) (w 0x133c33c87b10e3a 0x1143e28045000e 0x111c3b84045800e 0x132c042879b0692)))) (q (q (q (w 0xbcc0c087cd04fe 0x274c06481010326 0x1ee438f82f90cfa 0x1c02287b90f8a) (w 0x5bc2f380b8808b 0x20ac143833504ea 0x136028818f04ba 0x205429886010e95)) (q (w 0x14602287b10b5e 0x1fdc50680150195 0x92043c4170b5e 0x154420b809707e2) (w 0x1acc0a0887f00da 0x18dc2fb85af002a 0x148c0ce8135029a 0x41c3e284cf0072))) (q (q (w 0xbe40648411088e 0x205439d401589ce 0x940b38140804b 0x8c0708015036e) (w 0x9aa00ac003099e 0x1aa00ac01502be 0x3c2d780df07e6 0x74c0de83e9053e)) (q (w 0xc443a3805d01e6 0x2a2428585230606 0xbcc3e285b31416 0xbe406486710eb6) (w 0x1ae1fa8500804b 0x54136819d11a5 0x1140038003004a 0x16c068401580a2))))) (q (q (q (q (w 0x11400a87b3000e 0x9603281ec802b 0x12408280c70175 0x1044083807f085a) (w 0x50a022c4e5088e 0x1141a384cb01ee 0x6840fa86d0808b 0x1c1400f80f5016e)) (q (w 0x28bc38e86790596 0x9d407e401f8ede 0x112421680b30506 0x132c2898347003e) (w 0x27dc33c81430f56 0x42200fca2f0ede 0x7a024c0a700ba 0x141c2858a2f008a))) (q (q (w 0x34c28580830092 0x7e505800700fa 0x10b408684ad029d 0x218c02480b30442) (w 0x167c0a182e3068e 0x7c096899f099a 0x1c38e8a2f00fa 0xc03d401f81a6)) (q (w 0x11628580390092 0x1f12028c9d30485 0x7e003801f008a 0xa52022c0150f32) (w 0x22427283f5070a 0xe42ab85030a02 0x16fc02287c50a16 0x7e00a8007003e)))) (q (q (q (w 0x16ac29285230049 0x1c640c982f30f8a 0x1c00f87b10ce2 0x1804283401f802a) (w 0x5400f80f10336 0x67414040458f32 0x232a03dcae1013e 0x165c09b803d105a)) (q (w 0x3a400781bb04d2 0x3c40cd84e70822 0x88403380a2807b 0xf4135804902be) (w 0x34c03d80f10336 0x2c201ec4e7000e 0x1dc35d80bd01f2 0x14c2ab80810152))) (q (q (w 0x434171893080a7 0x8842d4811b0146 0x1d5413580530a16 0x164a029c17f0006) (w 0x9ac2ab859b00d6 0x11401e85bf00a6 0x7c00a800709ce 0xf60538182803f)) (q (w 0x2a243ad850b0091 0xbcc00a80030b52 0x7c3ca87b1000e 0x16a402885a6803f) (w 0x12402d850b0e3e 0x38417c87610f5a 0x1ee400a80070006 0x1e6c00f867d0f66)))))) (q (q (q (q (w 0x9bc0924015803e 0x38c0f980750b42 0x74c2e886030042 0x282c0e581d70346) (w 0x1c7451789f304c2 0xde400384cf0cf2 0x1c3e380150fea 0x444114401f802a)) (q (w 0x7c2d785b30a62 0x7e00a80070f8e 0xc3c30180010361 0x26d42d981cb0a36) (w 0x2844f98a0b0052 0x1c74517822d01ce 0x15e43fa8007099e 0x600f876f002a))) (q (q (w 0x1aba010c85b0f55 0x10c4298822906ae 0xa620b85af0b66 0x2741ab823b01e5) (w 0x122c382807909c6 0x19e43a581bd00be 0x17c401488150efe 0x27cc50581cb03a6)) (q (w 0x1dbc00080210142 0x5400f87f5000e 0x543e380068003 0x1f1c3cc8001003f) (w 0x218a000c015000e 0x24bc2cf8347131e 0x552014c71d025a 0x4ec05a834b0036)))) (q (w 0x218c3fb87050ede 0x167c1228449088e 0x24bc4cf80290b3a 0x1eac01e850b025a) (w 0x28bc54f898301e2 0x5433c80070e3a 0xdc00101a6 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9371986390785484087352),(1,8389091381),(2,1824026574669053956),(3,139653479333940),(4,17114734827),(5,120959836307546),(6,30789882634260),(7,13825851550),(8,140203437547703),(9,8302003207702550356021),(10,1144041307066204216),(11,2089012),(12,1015865),(13,628943363724847432217601712184),(14,1040398040215003188),(15,1144041307334713400),(16,128651384291441),(17,458757),(18,230284050942179390210663809028),(19,441402797100326965),(21,30789882716180),(22,299612622557024413706015268868),(23,1085498367583125561),(24,1058472919515340958),(25,17114644532),(26,21104030033901339171632846412146188292),(27,1747438439814627332),(28,15704498285),(29,4888630232188014249613249960288409),(30,8707921675709484089434),(31,27506124898046812728033284),(32,17114734644),(33,152463616178905349324619680933632918388740),(35,8892344063958369771673),(37,2576175541247390002932340138352644),(38,18135953568271215104344088),(39,72846488553451071154380890),(42,1013428122047389725),(43,38387195193896963844325400),(44,15033376825),(46,1062978720179380399),(47,1040449723704877209),(48,1148547113099509926),(49,1085494516071211065),(50,418865555228098589),(52,13691617436),(54,13503521126143666995231),(55,222656339492894),(56,68723637944349),(57,15435874361),(60,131407411994782),(62,102265856688181),(66,1787965339506991108),(67,4685977456161453727831),(71,64684431255918979614818459),(72,8523364149236147355831),(73,91882494640638294527115296),(74,59927142178848),(76,1148546556161900598),(82,72846562340409222574235817),(84,72846562344939210748952666),(86,855786745819873429),(87,20771439044072179928820782716179152900),(95,990910678431932569),(96,572025875709812761),(97,8892393622245230207066),(100,68725584076829),(102,69823768085954740641538168),(103,860218318844764198),(104,139653681233973),(105,15101304922),(106,307042983687591145357162283012),(109,15101255770),(110,8634112124237407510601),(112,68726657818628),(116,15101190234),(117,2089330851720578241193169717018628),(118,8389410861),(120,15100797018),(121,1769956437951479812),(125,10201538617),(127,1153061708111814839),(128,1783467236833591300),(133,104466155258005),(135,8670897558983346995354),(137,12214853752),(140,66524010659885),(142,69823015354399),(143,102263105192046),(144,140203907621051),(147,83570937241653),(149,1013428125940260921),(150,92367299117154),(151,56631426072623),(161,15704490083),(162,90069438150771360548692014),(163,927846539149631608),(164,972846242747293737),(165,26307715175),(166,1805985234970443780),(168,1144046262183493743),(169,8523096095),(171,224855362748446),(172,572013783363952671),(173,8781713157804315213980),(177,1085496715363180634),(178,1987891567812714344105735482474500),(180,2089050),(184,563016477566214173),(192,972846242747293732),(205,132507192058014),(209,213860246470686),(214,10846928735012546469922),(215,10847171960179152715815),(217,140201558532283),(229,217708537167902),(238,132507192090782),(240,1491001),(242,7010586999661312336025),(243,9408920470710560211118),(244,17114603694),(246,3431499763460834820100),(253,1787979085415464964),(271,314474552710730131132458958852),(272,132507057873052),(289,3431499763461975801860),(295,405366852450582597),(307,1373639670742876164),(309,15704498229),(310,15705309309),(318,563009330606399525),(325,26307715150),(327,213863535271982),(328,15101255854),(329,1153061708514386107),(331,1035883995629789225),(334,4612194984565821554741),(338,563001084470493213),(340,31132717862433863353253918),(344,14315177831297999798312),(353,77077876509573909906440379),(356,38388006922677856573292548),(361,14499703851815465615364),(366,15704457325),(380,8389042221),(514,1053968765165625396),(528,8389591101),(568,752701397239825061232456826909),(600,1148544911861473449),(630,69826572542026),(671,12483272812),(699,7896062248093947863195),(705,1085496715363410095),(717,15905824821),(778,104466155413658),(781,8389361717),(812,68726389317673),(836,139654084739296),(863,139646433370165),(866,69822679785510),(868,1148520721666203814),(879,824250549083619368),(886,6577430605),(994,8389492789),(995,8389533749),(998,490946789235949621),(1003,8389484597),(1007,7248601124),(1010,56630956449871),(1013,6912770084),(1018,8523751503),(1020,68727060881444),(1022,132506654728361),(1026,6912786470),(1029,1884165),(1030,8523669583),(1032,8389533788),(1038,8523669551),(1054,65289373781066162262687892),(1058,8389484604),(1065,128658296529020),(1088,14832083004),(1089,8523751527),(1108,53881573171253),(1109,15705358435),(1131,6107619398),(1138,562980743303954461),(1161,1085498367852109997),(1164,11275280441),(1211,13624737989),(1216,1917048),(1217,62129588052009),(1218,117661368910023),(1227,5503361059),(1242,508937546970218532),(1246,59380205002793),(1255,1148547110146531482),(1256,8389451853),(1257,68724644552745),(1273,8523751471),(1282,8389353501),(1285,1040415),(1290,102263105110068),(1294,139654084739124),(1303,11275304997),(1330,131957099823172),(1342,16108044397),(1347,139654084739192),(1379,102263105224767),(1392,12483272765)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2313333 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1eac532824f09d9 0x3c401840298af2 0x1d7c56381448063 0x1fd40188028808b) (w 0x6c00080150ede 0x1424047800a8053 0x1d2c0de84e3130a 0xf428581af0d8a)) (q (w 0x182c02280f100f2 0x27cc505806f0c0a 0x8427a84cf085e 0x2e1bc81cd01a6) (w 0x2a010c0db0efd 0x6c01480210fea 0x1e6400a8001000e 0x1c00a86bf003e))) (q (q (w 0x1e244877e8003 0x5a4090875f004e 0x262005c0090286 0x562d188a904de) (w 0x5c3d8800b0f31 0x4843ac400b8002 0x24136401b8012 0x7e00580010f2a)) (q (w 0x1f14285805d03d1 0x38400d87a70eb6 0x400b80030046 0xb0a005c01f0016) (w 0x137427983690366 0x1f44da81a100c2 0x28bc4c187ab0ad2 0x6e2bc80170e3a)))) (q (q (q (w 0x6f40f380cf0e95 0x7e03084b10342 0x50c00a8417000d 0x235c3bf400782d2) (w 0x7c244835702d2 0x400b801b000e 0x1f1c3cc800b0af2 0x600080170016)) (q (w 0x75a003c8530f71 0x254015804d01de 0x18bc29382ef04ba 0x1cd42bc8a0b02ae) (w 0x1fac1eb880d103a 0x13d43d1871d145e 0x6e0a885ae8017 0x1ee409680070016))) (q (q (w 0x2e00087a3096a 0x439b84050b5d 0x19340708716803f 0x7c01c88ab137a) (w 0x2ba00fc00b0002 0x2854184811d00e2 0x7c27a82cd15c2 0x207438486590ca2)) (q (w 0x1cdc000872d101a 0x185403440218016 0x119423480c3009e 0x1c411085ab0606) (w 0x282c10f813105ee 0x203438486590ca2 0x3a011c7230e6e 0xa624584870b06))))) (q (q (q (q (w 0xae1478a05006d 0x287439680210045 0x7e00f800b0002 0x8638a82970c35) (w 0x87c0d182b10549 0x8e17c8a0b0c36 0x12d401a81650095 0xc406086fa8063)) (q (w 0x52422488e50592 0x15e417c80230326 0x8e4e8880d103a 0x154179811d0591) (w 0xbe440580210046 0x1f1c3cf40218002 0x186c01580248047 0x20744e887190326))) (q (q (w 0x202c01080231106 0x2c00f800105f2 0x1dc43f280428043 0x111c2d081ed0f02) (w 0x60413f8065087a 0x274c3fc82f30c36 0x1e9438f84b50326 0x440582f90042)) (q (w 0x168a005c01f0016 0x2014154826f005a 0x35200fc4b501d6 0x9fc3ef84cb0276) (w 0x9cc0c6800d0232 0x7a006c4b50cf2 0x7e406881d1416 0x11413780290e95)))) (q (q (q (w 0x1bc0fd860b0b46 0x1cd433c8a0b0396 0x13d425a880d103a 0x3400f877f01b6) (w 0x13d439a86790af2 0x2c0e680070036 0x1e00087a30f72 0x45c14583ad08b5)) (q (w 0x9d404285af00da 0xc20b800d8b46 0x3cc17987cd108a 0x17dc00286370202) (w 0x1f1429180c9029a 0x7ec006401b85f2 0x21140018181031a 0x40407982f30f9a))) (q (q (w 0x5342fb80050c6e 0x19a43e285230192 0x6c3bb843d05f2 0x439686690af2) (w 0x4c40ee80a8801b 0x148c00681ed01e2 0x186c3ab879d0a16 0xc42282f90f8a)) (q (w 0x439682f30cd2 0x3600380010f4a 0xbdc30784710b55 0x203440e82c900de) (w 0x1c413380928037 0x3b400d81530626 0x6e40e89d1096a 0x6b200fc579039a)))))) (q (q (q (q (q (w 0x2141b18805025e 0x105c4cb85a304de 0x7740524021896a 0x1d342458291004b) (w 0x6340fd85a304de 0x843c0843d0302 0x32400281010c0a 0x1d8425a80ed039a)) (q (w 0xa63e285230006 0x3a43a680a5001d 0x7b4078817103ba 0x186c3b085230052) (w 0x1cdc00180d10f8a 0x12d440580ed003e 0x1c0058001001a 0x4fc01f8242801b))) (q (q (w 0x1fe42d486ed031a 0xbe428c8811053a 0x6c3d9401f896a 0x28744058023003e) (w 0x2c0e68007001a 0x2413540078002 0x2e3d180230f46 0x5a43bf84170029)) (q (w 0x2c2448009096a 0x360038001002e 0x168c20b87d70ef1 0x5a425a87df04fa) (w 0x14fa011c009002e 0x3401c80230526 0x5c00580090b7a 0x10b2006c001000e)))) (q (q (q (w 0xa7c1658103094e 0x3fc18f86c9015a 0x6840d383470e96 0x1f44da87eb14fa) (w 0x5c38e8a2f025a 0x273a011c7b1096a 0x1d2c0f4831f0aee 0x168c00a875f04de)) (q (w 0x5a43bf84171152 0x340118489096a 0x400380170016 0x2141a4876a802b) (w 0x1fac0c0827f088e 0x1dea011c2f30326 0x40401180210912 0x143e286050a46))) (q (q (w 0x54064801f05f2 0x5c005800d1016 0x16000800702d2 0x12d40768a0b0591) (w 0x6c0c98064800f 0x15e400382fb0b56 0x202c3cd872b0f32 0x43c880050002)) (q (w 0x143444007800a 0x1e4a003c001000e 0x4405879901c2 0x1c0048017000a) (w 0x5c00f87948017 0x14005880b000e 0x1e4400287990002 0xb4a000c001000a))))) (q (q (q (q (w 0x43cb40058a4a 0x58c074810e800f 0x44c0400b81e2 0x11c1ff803a801b) (w 0x58408540158822 0xc7406c8173107a 0x6e489815a802f 0x140400d8977017d)) (q (w 0x5c0ee8025001e 0x140a540178b36 0x6e44087b4800b 0x1f142d584690009) (w 0x1e843ae80070016 0x1ccc2108003001a 0x43db86750f6a 0x1600087b70226))) (q (q (w 0x24400787fd0595 0x121c066848b028e 0x1444043800a801b 0x343be87c505ba) (w 0x15e4001875d000e 0x43da87330f6e 0x1edc0898005099e 0x1f1c3d740058002)) (q (w 0x439987b5000a 0x1ed40018732800b 0x4843ae400b8002 0x400280070016) (w 0x1e3cb8059000b 0x1c002812b03c1 0x2c00987328017 0x2e00281e1000e)))) (q (q (q (w 0x12006c15900ad 0x112400a400f856e 0x4c00687248027 0x1cb400381e10512) (w 0x3c39b800b0e4e 0x3ec002891901ce 0x6c00b400d800a 0x1ed421080030eba)) (q (w 0xacc38d80130892 0x140f080070e66 0x1db406e800d0016 0x1df43db80070026) (w 0x14159871b0016 0x14093800d0e66 0x62001c00d0e66 0xc004800504da))) (q (q (w 0x1224013877c800f 0x1cc3d4875d097a 0x1040088007056e 0x78400181690012) (w 0x7840318003800a 0xc7408f4007800a 0x1b7c38187b703ca 0x14c42af819b0e36)) (q (w 0x1ccc01782b3056a 0x78400184cf000e 0xadc0004003800a 0x2a1c0018a1d000b) (w 0x1401940078006 0x1f1c0194009800e 0x2400187af0f6a 0x1f1c3da4007800e))))))) (q (w 0x17c00e87268013 0x40f0891901f6 0x1cca000c007000a 0x400187af0012) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h48 h50 h52 h58 h59 h61 h64 h106 h111 h114 h122 h123 h125 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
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
  have u42 := (R u106 Z2117 106)
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2313333 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1041,(R u71 Z2003 71),Z3500⟩,⟨(R u71 Z313 71),(R (R Z1292 u58 58) u154 154),(R u111 Z2410 111),Z3940⟩,⟨Z560,(R (R (R Z1533 u90 90) u96 96) u126 126),(R (R Z2747 u113 113) u125 125),Z4027⟩,⟨(R u1 Z806 1),(R (R (R Z1823 u44 44) u52 52) u164 164),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4131⟩⟩,⟨⟨(R u6 (R u1 Z36 1) 6),(R u70 Z1089 70),(R Z2086 u42 42),Z3690⟩,⟨(R u1 Z379 1),Z1375,(R u111 Z2432 111),(R Z3963 u48 48)⟩,⟨Z613,Z1575,Z2768,(R Z4048 u90 90)⟩,⟨Z898,Z1847,(R u57 Z2928 57),(R Z4155 u124 124)⟩⟩,⟨⟨Z161,(R u71 Z1139 71),(R u106 Z2253 106),Z3897⟩,⟨(R Z468 u90 90),(R u32 Z1394 32),(R u57 Z2503 57),(R Z3983 u90 90)⟩,⟨(R u70 Z661 70),(R u65 Z1673 65),Z2814,(R Z4069 u48 48)⟩,⟨Z937,Z1890,(R (R (R Z3316 u96 96) u124 124) u126 126),Z937⟩⟩,⟨⟨(R u70 Z276 70),(R u32 Z1181 32),(R u111 Z2317 111),Z3921⟩,⟨Z522,(R (R Z1480 u89 89) u125 125),(R Z2645 u123 123),Z4007⟩,⟨(R u111 (R u71 Z727 71) 111),Z1754,Z2838,Z4089⟩,⟨Z987,(R u70 Z1944 70),Z3384,Z987⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1051 u69 69),(R Z2035 u48 48),Z3517⟩,⟨(R u7 (R u6 Z317 6) 7),Z1322,(R u111 Z2414 111),Z3946⟩,⟨Z575,(R u32 Z1538 32),(R (R Z2752 u113 113) u125 125),(R Z4032 u90 90)⟩,⟨Z845,Z1828,Z2899,Z4136⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u70 Z1099 70),(R u106 Z2161 106),Z3746⟩,⟨(R Z391 u137 137),Z1379,(R u111 Z2466 111),Z3969⟩,⟨Z622,(R Z1581 u96 96),Z2782,(R Z4054 u90 90)⟩,⟨Z913,Z1851,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R Z4159 u124 124)⟩⟩,⟨⟨Z188,(R u71 Z1148 71),(R u106 Z2262 106),Z3902⟩,⟨Z484,(R (R (R Z1424 u90 90) u96 96) u124 124),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3988⟩,⟨(R u70 Z673 70),(R u50 Z1696 50),Z2820,(R Z4074 u124 124)⟩,⟨Z947,(R Z1901 u69 69),Z3320,Z947⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1196,Z2339,Z3927⟩,⟨Z529,Z1487,Z2683,(R Z4011 u126 126)⟩,⟨Z739,Z1778,Z2843,Z4108⟩,⟨Z1001,Z1958,Z3390,Z1001⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u6 Z1063 6),Z2054,Z3613⟩,⟨(R u71 (R u70 Z343 70) 71),(R (R Z1346 u59 59) u155 155),(R u111 Z2419 111),Z3950⟩,⟨Z579,(R u32 Z1543 32),(R u50 Z2758 50),Z4039⟩,⟨(R u50 Z858 50),Z1834,Z2905,(R Z4141 u48 48)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1105,(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),Z3818⟩,⟨(R (R Z417 u89 89) u105 105),Z1384,(R u111 Z2471 111),(R Z3973 u124 124)⟩,⟨Z633,(R (R (R u32 Z1610 32) u64 64) u160 160),Z2806,(R Z4059 u90 90)⟩,⟨Z924,Z1869,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R Z4163 u126 126)⟩⟩,⟨⟨(R u6 Z261 6),(R u71 Z1155 71),Z2276,(R Z3907 u90 90)⟩,⟨Z493,(R (R Z1451 u61 61) u157 157),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3996⟩,⟨(R u7 Z691 7),(R u106 Z1724 106),Z2829,Z4080⟩,⟨(R (R Z973 u52 52) u148 148),(R u6 Z1920 6),Z3353,(R (R Z973 u52 52) u148 148)⟩⟩,⟨⟨(R u71 Z301 71),(R u57 Z1223 57),Z2357,Z3931⟩,⟨(R (R Z550 u44 44) u140 140),(R u32 Z1493 32),(R (R Z2697 u114 114) u124 124),Z4015⟩,⟨Z769,Z1794,Z2849,Z4112⟩,⟨(R Z1025 u5 5),(R u7 Z1974 7),Z3425,(R Z1025 u5 5)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u6 Z1074 6),(R u57 Z2078 57),Z3641⟩,⟨(R u1 Z370 1),(R (R Z1371 u89 89) u123 123),(R u111 Z2424 111),Z3956⟩,⟨(R Z602 u5 5),Z1553,(R u50 Z2764 50),Z4044⟩,⟨Z872,Z1841,Z2909,(R (R Z4145 u48 48) u126 126)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u7 Z1124 7),(R u111 Z2214 111),Z3825⟩,⟨(R Z443 u42 42),Z1390,(R u57 (R u50 Z2496 50) 57),Z3978⟩,⟨(R u6 Z648 6),(R u1 Z1644 1),Z2810,Z4063⟩,⟨Z929,Z1881,(R u111 Z3257 111),(R Z4167 u126 126)⟩⟩,⟨⟨(R u70 Z272 70),(R u32 Z1168 32),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3912⟩,⟨Z506,(R (R Z1476 u89 89) u125 125),Z2639,Z4003⟩,⟨(R u7 Z703 7),Z1748,Z2834,Z4085⟩,⟨Z981,(R u6 Z1925 6),Z3376,Z981⟩⟩,⟨⟨(R u71 Z309 71),(R u57 Z1231 57),(R u106 Z2366 106),(R Z3935 u126 126)⟩,⟨Z555,Z1499,(R (R Z2722 u61 61) u181 181),Z4020⟩,⟨(R u1 Z795 1),Z1799,Z2859,Z4127⟩,⟨Z1034,(R u71 Z1997 71),Z3470,Z1034⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1043,(R u111 (R u71 Z2004 71) 111),Z3501⟩,⟨(R u71 (R Z314 u69 69) 71),(R (R Z1293 u58 58) u154 154),(R u111 Z2411 111),Z3943⟩,⟨Z563,Z1534,(R (R Z2748 u113 113) u125 125),(R Z4029 u124 124)⟩,⟨(R u65 Z824 65),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2890,(R Z4132 u48 48)⟩⟩,⟨⟨(R u6 (R u1 Z40 1) 6),(R u70 Z1091 70),(R u122 (R u106 Z2157 106) 122),Z3696⟩,⟨(R u1 Z382 1),(R u32 Z1376 32),(R u111 Z2433 111),(R Z3964 u48 48)⟩,⟨Z616,Z1576,(R u50 Z2770 50),(R Z4049 u90 90)⟩,⟨Z902,Z1848,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R Z4156 u126 126)⟩⟩,⟨⟨Z162,(R u71 Z1142 71),Z2254,Z3898⟩,⟨Z474,Z1395,(R u50 Z2548 50),(R Z3984 u90 90)⟩,⟨(R u70 Z664 70),(R u65 Z1679 65),Z2815,Z4071⟩,⟨Z939,Z1892,Z3317,Z939⟩⟩,⟨⟨(R u70 Z277 70),Z1186,(R (R Z2327 u105 105) u125 125),Z3922⟩,⟨Z525,Z1481,(R (R Z2646 u113 113) u123 123),Z4008⟩,⟨(R u71 Z729 71),Z1760,Z2839,Z4104⟩,⟨Z993,(R u70 Z1947 70),Z3385,Z993⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1053 u69 69),Z2043,Z3524⟩,⟨(R u7 (R u6 Z318 6) 7),Z1336,(R u111 Z2415 111),(R Z3947 u90 90)⟩,⟨Z576,(R u32 Z1539 32),Z2753,Z4033⟩,⟨(R u50 Z849 50),Z1829,Z2900,(R Z4137 u124 124)⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u70 Z1100 70),(R u122 (R u106 Z2163 106) 122),Z3749⟩,⟨(R u65 Z396 65),(R u32 Z1380 32),(R u111 Z2467 111),Z3970⟩,⟨Z625,(R Z1584 u96 96),Z2783,(R (R Z4055 u48 48) u90 90)⟩,⟨Z916,Z1852,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R Z4160 u126 126)⟩⟩,⟨⟨Z189,(R u71 Z1150 71),(R u106 Z2264 106),Z3904⟩,⟨Z486,(R (R (R Z1427 u90 90) u96 96) u124 124),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3991⟩,⟨(R u70 Z676 70),(R u50 Z1705 50),Z2821,(R Z4075 u126 126)⟩,⟨Z950,(R u6 Z1912 6),Z3321,Z950⟩⟩,⟨⟨(R u7 Z295 7),Z1202,(R (R Z2351 u42 42) u48 48),Z3928⟩,⟨Z532,Z1488,Z2692,(R Z4012 u126 126)⟩,⟨(R u32 Z745 32),Z1780,Z2844,Z4109⟩,⟨Z1002,(R u7 Z1965 7),Z3413,Z1002⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u6 Z1069 6),Z2059,Z3632⟩,⟨(R u71 (R u70 Z344 70) 71),Z1353,(R u111 Z2420 111),Z3951⟩,⟨Z580,(R u32 Z1544 32),(R u50 Z2759 50),(R Z4040 u48 48)⟩,⟨(R u50 Z860 50),Z1837,Z2906,(R Z4142 u48 48)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1110,(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),Z3820⟩,⟨Z421,(R u32 Z1386 32),Z2487,(R Z3974 u124 124)⟩,⟨(R u6 Z638 6),(R (R (R u32 Z1612 32) u64 64) u160 160),Z2807,(R (R Z4060 u90 90) u124 124)⟩,⟨Z925,(R Z1874 u5 5),(R (R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64) u191 191),Z4164⟩⟩,⟨⟨(R u6 Z263 6),(R u71 Z1156 71),Z2281,(R Z3908 u90 90)⟩,⟨Z495,(R (R Z1453 u61 61) u157 157),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3998⟩,⟨(R u7 Z694 7),(R u106 Z1730 106),Z2830,Z4081⟩,⟨(R (R Z975 u52 52) u148 148),(R u6 Z1921 6),Z3372,(R (R Z975 u52 52) u148 148)⟩⟩,⟨⟨(R u71 Z302 71),(R u57 Z1225 57),Z2359,Z3932⟩,⟨(R (R Z551 u44 44) u140 140),(R u32 Z1494 32),(R (R Z2699 u114 114) u124 124),(R Z4016 u90 90)⟩,⟨Z772,Z1795,Z2850,Z4123⟩,⟨(R Z1027 u5 5),(R u7 Z1977 7),Z3427,(R Z1027 u5 5)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u6 Z1076 6),(R u57 Z2080 57),Z3661⟩,⟨(R u1 Z373 1),(R (R Z1372 u89 89) u123 123),(R u111 Z2425 111),Z3959⟩,⟨Z609,Z1571,(R u50 Z2765 50),(R Z4045 u124 124)⟩,⟨(R (R Z895 u90 90) u114 114),Z1842,Z2910,(R Z4146 u48 48)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u7 Z1127 7),(R (R Z2220 u105 105) u123 123),Z3854⟩,⟨(R u106 Z451 106),Z1391,(R u57 (R u50 Z2497 50) 57),Z3980⟩,⟨(R u6 Z650 6),(R u1 Z1647 1),Z2811,Z4065⟩,⟨Z931,Z1883,(R (R Z3259 u123 123) u125 125),Z931⟩⟩,⟨⟨(R u70 Z273 70),(R u32 Z1172 32),(R (R (R Z2302 u47 47) u61 61) u173 173),Z3915⟩,⟨Z510,(R (R Z1477 u89 89) u125 125),(R (R Z2641 u113 113) u123 123),Z4004⟩,⟨(R u111 (R u71 Z721 71) 111),Z1749,Z2835,Z4086⟩,⟨Z982,(R u70 Z1935 70),Z3378,Z982⟩⟩,⟨⟨(R u71 Z310 71),(R u57 Z1232 57),(R u106 Z2368 106),(R Z3936 u126 126)⟩,⟨Z556,Z1500,(R (R Z2725 u61 61) u181 181),Z4022⟩,⟨(R u1 Z798 1),Z1803,Z2862,Z4128⟩,⟨Z1035,(R u111 (R u71 Z1999 71) 111),Z3488,Z1035⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1045,Z2023,Z3505⟩,⟨Z315,(R (R Z1294 u58 58) u154 154),(R u111 Z2412 111),Z3944⟩,⟨Z567,(R u32 Z1535 32),(R Z2750 u125 125),(R Z4030 u126 126)⟩,⟨(R u65 Z830 65),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2896,Z4134⟩⟩,⟨⟨(R u6 (R u1 Z41 1) 6),(R u70 Z1093 70),(R u122 (R u106 Z2159 106) 122),Z3701⟩,⟨(R u1 Z383 1),Z1377,(R u111 Z2434 111),Z3967⟩,⟨Z618,Z1578,(R u50 Z2771 50),(R Z4051 u90 90)⟩,⟨Z905,Z1849,Z3178,Z4157⟩⟩,⟨⟨Z163,(R u71 Z1144 71),Z2256,Z3900⟩,⟨Z478,Z1409,(R u50 Z2560 50),Z3986⟩,⟨(R u70 Z667 70),(R (R Z1687 u105 105) u113 113),Z2817,Z4072⟩,⟨Z942,Z1895,Z3318,Z942⟩⟩,⟨⟨(R u70 Z278 70),Z1190,Z2329,(R Z3923 u48 48)⟩,⟨Z526,(R u32 Z1482 32),Z2679,(R Z4009 u124 124)⟩,⟨(R u111 (R u71 Z730 71) 111),Z1763,Z2840,(R Z4105 u48 48)⟩,⟨Z999,(R u70 Z1951 70),Z3386,Z999⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1055 u69 69),Z2049,Z3545⟩,⟨(R u7 (R u6 Z319 6) 7),(R (R Z1344 u59 59) u155 155),(R u111 Z2416 111),(R Z3948 u90 90)⟩,⟨Z577,(R u32 Z1540 32),(R u50 Z2754 50),Z4034⟩,⟨(R u50 Z854 50),Z1830,Z2902,(R Z4138 u126 126)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u70 Z1102 70),(R u106 (R Z2165 u105 105) 106),Z3756⟩,⟨(R u65 Z399 65),(R u32 Z1381 32),(R u111 Z2468 111),Z3971⟩,⟨(R Z627 u69 69),(R u32 Z1589 32),(R (R Z2804 u114 114) u126 126),(R Z4057 u90 90)⟩,⟨Z919,Z1863,Z3211,Z4161⟩⟩,⟨⟨Z190,(R u71 Z1152 71),Z2267,Z3905⟩,⟨Z487,Z1428,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3992⟩,⟨(R u70 Z679 70),(R Z1715 u42 42),Z2823,Z4076⟩,⟨Z951,(R u6 Z1915 6),Z3328,Z951⟩⟩,⟨⟨(R u7 Z296 7),(R Z1210 u96 96),(R (R Z2355 u42 42) u48 48),Z3929⟩,⟨Z535,Z1490,(R (R Z2694 u114 114) u124 124),Z4013⟩,⟨(R u32 Z751 32),Z1786,Z2845,(R Z4110 u124 124)⟩,⟨Z1003,(R u7 Z1968 7),Z3415,Z1003⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u6 Z1071 6),Z2061,Z3633⟩,⟨(R u71 (R u70 Z345 70) 71),Z1356,(R u111 Z2421 111),Z3952⟩,⟨Z596,Z1547,(R u50 Z2760 50),Z4042⟩,⟨(R u50 Z863 50),Z1838,Z2907,(R Z4143 u48 48)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u7 Z1116 7),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3823⟩,⟨Z424,(R u32 Z1387 32),(R u57 (R u50 Z2490 50) 57),(R Z3975 u126 126)⟩,⟨(R u6 Z642 6),(R (R (R u32 Z1613 32) u64 64) u160 160),Z2808,(R (R Z4061 u90 90) u126 126)⟩,⟨Z926,(R Z1875 u5 5),(R u111 Z3245 111),(R (R Z4165 u124 124) u126 126)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1158,Z2283,Z3910⟩,⟨Z500,Z1462,(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3999 u48 48)⟩,⟨(R u7 Z697 7),(R Z1742 u114 114),Z2832,(R Z4082 u48 48)⟩,⟨(R (R Z976 u52 52) u148 148),(R u6 Z1923 6),Z3373,(R (R Z976 u52 52) u148 148)⟩⟩,⟨⟨(R u71 Z303 71),(R u57 Z1226 57),(R u106 Z2360 106),(R Z3933 u124 124)⟩,⟨(R (R Z552 u44 44) u140 140),(R u32 Z1496 32),Z2700,Z4017⟩,⟨(R Z789 u96 96),Z1797,Z2855,(R Z4124 u48 48)⟩,⟨Z1031,(R u71 Z1988 71),Z3441,Z1031⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u6 Z1077 6),(R u57 Z2081 57),Z3663⟩,⟨(R u1 Z376 1),(R Z1373 u123 123),(R u111 Z2427 111),Z3960⟩,⟨Z610,Z1572,(R u50 Z2766 50),(R Z4046 u126 126)⟩,⟨(R (R Z896 u90 90) u114 114),Z1843,(R u57 Z2926 57),Z4153⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u7 Z1129 7),(R u106 Z2250 106),Z3866⟩,⟨(R u106 Z454 106),(R u32 Z1392 32),(R u57 Z2499 57),Z3981⟩,⟨(R u6 Z651 6),(R Z1661 u161 161),Z2812,Z4067⟩,⟨Z933,Z1884,Z3298,Z933⟩⟩,⟨⟨(R u70 Z274 70),(R u32 Z1174 32),(R u111 Z2304 111),Z3916⟩,⟨Z516,(R Z1478 u125 125),(R (R Z2642 u113 113) u123 123),Z4005⟩,⟨(R u71 Z723 71),Z1751,Z2836,(R Z4087 u124 124)⟩,⟨Z983,(R u70 Z1938 70),Z3380,Z983⟩⟩,⟨⟨(R u71 Z311 71),Z1274,(R Z2379 u126 126),Z3937⟩,⟨Z558,(R (R (R Z1529 u90 90) u96 96) u126 126),Z2736,Z4023⟩,⟨(R u1 Z800 1),Z1812,(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4129 u124 124)⟩,⟨Z1037,(R u71 Z2000 71),Z3491,Z1037⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1048,(R Z2033 u48 48),Z3506⟩,⟨(R u7 (R u6 Z316 6) 7),(R (R Z1295 u58 58) u154 154),(R u111 Z2413 111),Z3945⟩,⟨Z574,(R u32 Z1537 32),(R (R Z2751 u113 113) u125 125),Z4031⟩,⟨(R (R Z840 u89 89) u113 113),Z1826,Z2897,Z4135⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),(R u70 Z1097 70),(R u122 (R u106 Z2160 106) 122),Z3742⟩,⟨(R u1 Z386 1),Z1378,(R u111 Z2464 111),Z3968⟩,⟨Z619,Z1579,Z2777,(R Z4053 u90 90)⟩,⟨Z907,Z1850,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z4158⟩⟩,⟨⟨Z187,(R u71 Z1146 71),(R u106 Z2260 106),Z3901⟩,⟨Z481,(R (R (R Z1423 u90 90) u96 96) u124 124),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3987⟩,⟨(R u70 Z670 70),Z1693,Z2818,Z4073⟩,⟨Z945,(R Z1900 u69 69),Z3319,Z945⟩⟩,⟨⟨(R u70 Z279 70),Z1193,Z2337,(R Z3924 u48 48)⟩,⟨Z527,(R u32 Z1485 32),Z2680,(R Z4010 u124 124)⟩,⟨(R u111 (R u71 Z732 71) 111),Z1775,Z2841,Z4107⟩,⟨Z1000,Z1952,Z3388,Z1000⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1057,Z2051,Z3550⟩,⟨(R u71 (R u70 Z342 70) 71),(R (R Z1345 u59 59) u155 155),(R u111 Z2418 111),Z3949⟩,⟨Z578,(R u32 Z1541 32),Z2755,Z4038⟩,⟨Z856,Z1833,Z2903,Z4139⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u70 Z1103 70),Z2170,Z3817⟩,⟨(R u65 Z405 65),(R u32 Z1382 32),(R u111 Z2469 111),Z3972⟩,⟨(R Z628 u69 69),(R (R (R u32 Z1609 32) u64 64) u160 160),(R (R Z2805 u114 114) u126 126),(R Z4058 u90 90)⟩,⟨Z921,Z1866,(R (R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64) u191 191),(R Z4162 u124 124)⟩⟩,⟨⟨(R u6 Z259 6),(R u71 Z1153 71),(R Z2274 u124 124),Z3906⟩,⟨Z490,(R (R Z1450 u61 61) u157 157),Z2594,Z3995⟩,⟨Z682,(R u106 Z1721 106),Z2824,Z4078⟩,⟨Z952,(R u6 Z1918 6),Z3351,Z952⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u57 Z1220 57),(R u106 Z2356 106),Z3930⟩,⟨Z538,(R u32 Z1492 32),(R (R Z2695 u114 114) u124 124),Z4014⟩,⟨(R Z761 u48 48),Z1789,Z2847,(R Z4111 u126 126)⟩,⟨Z1004,(R u7 Z1971 7),Z3417,Z1004⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u6 Z1073 6),(R u57 Z2076 57),Z3635⟩,⟨Z368,(R (R Z1370 u89 89) u123 123),(R u111 Z2422 111),Z3955⟩,⟨(R Z601 u5 5),Z1552,Z2762,Z4043⟩,⟨Z866,Z1839,Z2908,(R (R Z4144 u48 48) u124 124)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u7 Z1118 7),(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),Z3824⟩,⟨Z433,(R u32 Z1388 32),(R u57 (R u50 Z2493 50) 57),(R Z3976 u126 126)⟩,⟨(R u6 Z644 6),Z1640,Z2809,(R Z4062 u90 90)⟩,⟨Z928,(R Z1876 u5 5),(R u111 Z3247 111),(R Z4166 u124 124)⟩⟩,⟨⟨(R u70 Z271 70),Z1163,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3911⟩,⟨Z503,Z1468,Z2630,(R Z4000 u48 48)⟩,⟨(R u7 Z700 7),Z1746,Z2833,Z4084⟩,⟨(R (R Z977 u52 52) u148 148),(R u6 Z1924 6),Z3375,(R (R Z977 u52 52) u148 148)⟩⟩,⟨⟨(R u71 Z308 71),(R u57 Z1229 57),(R u106 Z2362 106),(R Z3934 u124 124)⟩,⟨(R (R Z553 u44 44) u140 140),(R u32 Z1497 32),(R (R Z2721 u61 61) u181 181),Z4018⟩,⟨(R Z790 u96 96),Z1798,Z2856,Z4126⟩,⟨Z1032,(R u111 (R u71 Z1993 71) 111),Z3446,Z1032⟩⟩⟩,⟨⟨⟨Z35,(R u70 Z1086 70),(R u57 Z2083 57),Z3670⟩,⟨(R u1 Z377 1),(R (R Z1374 u89 89) u123 123),(R u111 Z2430 111),Z3962⟩,⟨Z612,Z1573,Z2767,Z4047⟩,⟨(R (R Z897 u90 90) u114 114),Z1846,(R u57 Z2927 57),Z4154⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u7 Z1130 7),(R u106 Z2251 106),Z3868⟩,⟨(R u106 Z460 106),(R u32 Z1393 32),(R u57 Z2502 57),Z3982⟩,⟨(R u6 Z653 6),(R u65 Z1670 65),Z2813,Z4068⟩,⟨Z935,Z1886,(R (R (R Z3313 u96 96) u124 124) u126 126),Z935⟩⟩,⟨⟨(R u70 Z275 70),Z1176,(R u111 Z2306 111),Z3920⟩,⟨Z519,(R (R Z1479 u89 89) u125 125),(R (R Z2644 u113 113) u123 123),Z4006⟩,⟨(R u71 Z726 71),Z1752,Z2837,(R Z4088 u126 126)⟩,⟨Z986,(R u70 Z1941 70),Z3382,Z986⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1291 u58 58) u154 154),(R u111 Z2409 111),Z3938⟩,⟨Z559,(R (R (R Z1530 u90 90) u96 96) u126 126),Z2742,Z4026⟩,⟨(R u1 Z804 1),(R (R (R Z1820 u44 44) u52 52) u164 164),(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4130 u126 126)⟩,⟨Z1039,(R u111 (R u71 Z2002 71) 111),Z3498,Z1039⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
