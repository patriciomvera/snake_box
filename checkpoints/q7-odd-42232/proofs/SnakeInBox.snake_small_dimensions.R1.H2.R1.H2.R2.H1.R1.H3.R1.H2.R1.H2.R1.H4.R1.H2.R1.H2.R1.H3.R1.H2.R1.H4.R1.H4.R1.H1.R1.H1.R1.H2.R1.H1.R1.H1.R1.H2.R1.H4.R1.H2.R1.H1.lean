import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2475392 : Store4 := (node (node (node (node (node (lf 548883) (lf 4228259887) (lf 1540278906820018198) (lf 3326221)) (node (lf 3422773267) (lf 1531963) (lf 876643) (lf 3424599)) (node (lf 4093911069) (lf 13624713411) (lf 1135039063399416012) (lf 12214902838)) (node (lf 100616656707747) (lf 5436448843) (lf 2072757) (lf 126456320278586))) (node (node (lf 303109) (lf 8781505959783715651750) (lf 1558297154224209946) (lf 3195163)) (node (lf 47832447000599) (lf 8389107771) (lf 1612345298024710182) (lf 3506533)) (node (lf 4228112407) (lf 56630687883331) (lf 61030076833839) (lf 1474695)) (node (lf 10920724719606218129416) (lf 5436465227) (lf 208915598770236) (lf 131955757547606))) (node (node (lf 40134926082057) (lf 3959840803) (lf 6376087639) (lf 3408183)) (node (lf 10330428900450345598996) (lf 8523341855) (lf 136905372803241) (lf 3457393)) (node (lf 88521290514576) (lf 44535120453701) (lf 131407411994831) (lf 2031633)) (node (lf 102816082665643) (lf 14966972615) (lf 141304358756543) (lf 139654083887216))) (node (node (lf 1695903) (lf 104465954168982) (lf 140202699612375) (lf 3162443)) (node (lf 10404368998033204142098) (lf 1144019321196232862) (lf 1071986469458493610) (lf 3441021)) (node (lf 3020234789) (lf 58829979607107) (lf 1657386792527724592) (lf 14631207002)) (node (lf 4094009381) (lf 745555) (lf 3260675) (lf 4094009381)))) (node (node (node (lf 1335429) (lf 4228243495) (lf 118761685827734) (lf 3260687)) (node (lf 10403094675) (lf 11584834534455803985946) (lf 6913024035) (lf 3391835)) (node (lf 12684861595) (lf 565315) (lf 1957999) (lf 15435874309)) (node (lf 127005875314855) (lf 7315497029) (lf 17249018041) (lf 138550948364346))) (node (node (lf 1351813) (lf 3288703017) (lf 122610245001371) (lf 3490077)) (node (lf 84022336846697872777953286) (lf 8389107741) (lf 130857454854342) (lf 3457383)) (node (lf 14966595743) (lf 118210990497987) (lf 69826438291503) (lf 14362402902)) (node (lf 6789194545579406164104) (lf 5302214727) (lf 141304224653533) (lf 16644784218))) (node (node (lf 7379382255801213173892) (lf 12685058213) (lf 6376054863) (lf 3391803)) (node (lf 6789122479188201341064) (lf 69823216672815) (lf 1117020816129196200) (lf 3391859)) (node (lf 2885984291) (lf 128107668906183) (lf 140203773452495) (lf 100065759117336)) (node (lf 129205167038635) (lf 1712209) (lf 140754602934462) (lf 129205167038635))) (node (node (lf 270353) (lf 3825655849) (lf 140202699579599) (lf 3342667)) (node (lf 120407060603027) (lf 4094107681) (lf 7584194667) (lf 3359103)) (node (lf 774711505958748292) (lf 129206509478091) (lf 141303419314385) (lf 2031796)) (node (lf 11611234469) (lf 5839151171) (lf 3416479) (lf 11611234469)))) (node (node (node (lf 1597575) (lf 11879702695) (lf 119311441666201) (lf 3178773)) (node (lf 1677893651) (lf 105015911211163) (lf 7315431461) (lf 3408225)) (node (lf 14832607389) (lf 918844288368394372) (lf 62129856929839) (lf 2031621)) (node (lf 127005875364007) (lf 15906480331) (lf 141303956185305) (lf 128656283091016))) (node (node (lf 188423) (lf 132503030849709) (lf 120960977551514) (lf 3326245)) (node (lf 118209782161559) (lf 139100906021037) (lf 130857387475110) (lf 3391851)) (node (lf 12819095703) (lf 127008023060679) (lf 132507192090831) (lf 2031623)) (node (lf 1400875) (lf 7449731143) (lf 69826438225983) (lf 138553901154406))) (node (node (lf 1679533) (lf 34638307581975) (lf 8523603999) (lf 3408193)) (node (lf 7969822190145161576584) (lf 140200551866551) (lf 13355938164705535475754) (lf 3539315)) (node (lf 87650737709102135901454371) (lf 128106595131529) (lf 8855513644349823500462) (lf 109962437656616)) (node (lf 129205167022243) (lf 7583965261) (lf 141304291885304) (lf 129205167022243))) (node (node (lf 1450129) (lf 101717107974297) (lf 1144036915261587614) (lf 3342673)) (node (lf 120409073901723) (lf 1441185969645944864) (lf 7315742797) (lf 3473791)) (node (lf 1368103) (lf 120410416439491) (lf 9445818464107209818288) (lf 117659958689846)) (node (lf 15906250925) (lf 22817685572) (lf 3547567) (lf 15906250925)))) (node (node (node (lf 873787397950718084) (lf 16040452267) (lf 136354006106264) (lf 3277079)) (node (lf 99516071190675) (lf 103366643761306) (lf 1603340847549022244) (lf 3375461)) (node (lf 4228128799) (lf 1630279) (lf 69826572574799) (lf 139271)) (node (lf 26940786663461) (lf 14832738501) (lf 25502392428) (lf 139651399532616))) (node (node (lf 1237127) (lf 1080961229026295952) (lf 138553297944780) (lf 3309867)) (node (lf 6715326495144419672198) (lf 4228341815) (lf 136904835915977) (lf 3309935)) (node (lf 2214846489) (lf 7896134315035445444742) (lf 132507192058031) (lf 1474577)) (node (lf 58827831894059) (lf 14966989007) (lf 1720444884026638398) (lf 138554169589866))) (node (node (lf 1302663) (lf 11437260579116744491030) (lf 69825364451359) (lf 3211591)) (node (lf 50031738724379) (lf 140200551833759) (lf 130307900137643) (lf 3219847)) (node (lf 93469629776035) (lf 8560262142083443753096) (lf 1974385) (lf 12215287862)) (node (lf 3020251173) (lf 132505178579145) (lf 3187075) (lf 3020251173))) (node (node (lf 1812111379) (lf 136901614297241) (lf 193520355377184) (lf 3473749)) (node (lf 1286173) (lf 5033730115) (lf 8389500973) (lf 1089553)) (node (lf 56628003266595) (lf 981897982156300482) (lf 679987) (lf 138550679928886)) (node (lf 8707709976289488486564) (lf 22817570836) (lf 3195149) (lf 8707709976289488486564))))) (node (node (node (node (lf 548899) (lf 7449485359) (lf 12617996332616565440534) (lf 3162383)) (node (lf 5570256915) (lf 34638710399027) (lf 811075) (lf 3473751)) (node (lf 4093878293) (lf 13624729795) (lf 1135039063399415980) (lf 12483338298)) (node (lf 127004935774371) (lf 5167996997) (lf 16913465524) (lf 128655343566906))) (node (node (lf 565253) (lf 1450033) (lf 1558295504352788506) (lf 3244315)) (node (lf 30238650327059) (lf 68723570860077) (lf 13208364209366475784230) (lf 3359079)) (node (lf 6375596055) (lf 56630687948871) (lf 69826438324303) (lf 12214919222)) (node (lf 101716705222823) (lf 5436465223) (lf 208915598770236) (lf 16644751446))) (node (node (lf 79791760533807327459983364) (lf 3959840787) (lf 6376087631) (lf 3424567)) (node (lf 10330428900450345598984) (lf 69823216705591) (lf 132506789159081) (lf 3482023)) (node (lf 88521290481808) (lf 1477224663142154308) (lf 131407411994799) (lf 2031761)) (node (lf 129204361732267) (lf 16040714439) (lf 140203773386943) (lf 16913465468))) (node (node (lf 1695919) (lf 101167352037526) (lf 122610245099679) (lf 3195211)) (node (lf 102815008792731) (lf 1144019320927797406) (lf 129758144315562) (lf 3473789)) (node (lf 10773096719422698307588) (lf 12175256455500821782594) (lf 141303419363561) (lf 15436513382)) (node (lf 7315234853) (lf 680003) (lf 3293443) (lf 7315234853)))) (node (node (node (lf 1597573) (lf 7449468967) (lf 999917878962077846) (lf 3293455)) (node (lf 10403111059) (lf 11584834533905444192282) (lf 7181459523) (lf 3490139)) (node (lf 14832345243) (lf 598085) (lf 62129856929895) (lf 15436128358)) (node (lf 100617059360931) (lf 14027432139) (lf 16712016089) (lf 139650460008506))) (node (node (lf 1613957) (lf 7583703085) (lf 122060556427466) (lf 3359011)) (node (lf 118207768879251) (lf 103916399665325) (lf 130857454854310) (lf 3506535)) (node (lf 10671579287) (lf 127007083520195) (lf 110620845065368920025317422) (lf 15436144742)) (node (lf 8560118009301034123428) (lf 6375989323) (lf 16980353213) (lf 128658296356966))) (node (node (lf 9887797121271134814212) (lf 846777897163456660) (lf 8523604055) (lf 3522875)) (node (lf 7969714099905612644488) (lf 69823216672799) (lf 1117024664621220008) (lf 3424627)) (node (lf 3422855203) (lf 128106595147913) (lf 140203773452463) (lf 16644243480)) (node (lf 102816082649251) (lf 5436465225) (lf 140203706269886) (lf 102816082649251))) (node (node (lf 401425) (lf 3825655833) (lf 140202699579551) (lf 3178833)) (node (lf 120409073885339) (lf 4094042145) (lf 68727060930667) (lf 3383707)) (node (lf 810740302977712260) (lf 120410282221763) (lf 9445818464107210014928) (lf 16912908412)) (node (lf 12684992683) (lf 5839151123) (lf 3449251) (lf 12684992683)))) (node (node (node (lf 1335443) (lf 12819243183) (lf 136903762043033) (lf 3195157)) (node (lf 1946329107) (lf 104466222637226) (lf 195720318304324) (lf 3440993)) (node (lf 8117414157133615939732) (lf 109964384813188) (lf 69826572574823) (lf 2031749)) (node (lf 6715398561535624495238) (lf 14027432133) (lf 141303956185273) (lf 131954818023496))) (node (node (lf 319495) (lf 132503030849705) (lf 122060489179290) (lf 3424553)) (node (lf 118208171532435) (lf 851282596235411612) (lf 136905372803303) (lf 3441003)) (node (lf 14966579351) (lf 127007486173379) (lf 132507192090799) (lf 2031751)) (node (lf 32438747504683) (lf 7449862223) (lf 210015244632158) (lf 139653412798566))) (node (node (lf 918828892453732484) (lf 11437260579666835947558) (lf 52232909938767) (lf 3522881)) (node (lf 7969822190145161560200) (lf 140200551866543) (lf 13355929156955920744490) (lf 3252619)) (node (lf 11208532131) (lf 8560262142083443769540) (lf 9372026984762365821102) (lf 117659019165736)) (node (lf 837765199746654370) (lf 7583965257) (lf 141304291852528) (lf 837765199746654370))) (node (node (lf 1712273) (lf 136901614297269) (lf 6376005665) (lf 3375445)) (node (lf 120409073868947) (lf 1441185969377509408) (lf 7315742765) (lf 3506559)) (node (lf 56627600613411) (lf 129206509461699) (lf 9445818464106941382832) (lf 126456051843126)) (node (lf 12684992677) (lf 22817685524) (lf 3383707) (lf 12684992677)))) (node (node (node (lf 1089541) (lf 12819226791) (lf 1794139) (lf 3408153)) (node (lf 99516339626131) (lf 104466155389082) (lf 1892455) (lf 3391845)) (node (lf 6375612447) (lf 56629748359235) (lf 69826572574767) (lf 1105937)) (node (lf 31339370061861) (lf 15906480325) (lf 208915598770236) (lf 119861129461846))) (node (node (lf 1368199) (lf 3959873587) (lf 138553297944732) (lf 3178801)) (node (lf 7895918115861830975622) (lf 8523341883) (lf 136904835915945) (lf 3375473)) (node (lf 270367) (lf 8486430125394151096454) (lf 140203907735759) (lf 1474705)) (node (lf 58827831861283) (lf 13893198023) (lf 1720444884026638398) (lf 139653681234026))) (node (node (lf 1433735) (lf 105015777091735) (lf 69825364418639) (lf 3342663)) (node (lf 50031738740763) (lf 860289795624386718) (lf 131407411765419) (lf 3375485)) (node (lf 1351717) (lf 1663051) (lf 1657386792662171728) (lf 12483723322)) (node (lf 3288703013) (lf 941365585509941392) (lf 3195139) (lf 3288703013))) (node (node (lf 3422724115) (lf 101716973658265) (lf 193520355377184) (lf 3490133)) (node (lf 1946378261) (lf 5570601027) (lf 139104396091627) (lf 11275378728)) (node (lf 56628540137507) (lf 1053955576194228418) (lf 203416228479026) (lf 139650191573046)) (node (lf 1433647) (lf 1761367) (lf 3244301) (lf 1433647))))) (node (node (node (node (lf 9518817198302440767492) (lf 3154468903) (lf 122060287959238) (lf 3211535)) (node (lf 82814444134824463330082835) (lf 11584834534455804051498) (lf 811043) (lf 3490135)) (node (lf 10478020867438799962132) (lf 111063963566275) (lf 1135037413930401964) (lf 13422862408)) (node (lf 100617059377319) (lf 5436448837) (lf 17249018089) (lf 131953878499386))) (node (node (lf 1122437) (lf 3288719405) (lf 122610379350219) (lf 3277083)) (node (lf 47832446984211) (lf 68723570860061) (lf 131407277777095) (lf 3408231)) (node (lf 6375858207) (lf 98530627489893313900199942) (lf 69826438324271) (lf 12483354682)) (node (lf 97318121824393) (lf 6376005711) (lf 17249050861) (lf 138552827412566))) (node (node (lf 110512261243017) (lf 11289668611578869858322) (lf 8523604059) (lf 3522871)) (node (lf 119307280507017) (lf 69823216705583) (lf 136904835670185) (lf 3539313)) (node (lf 1335331) (lf 1477220814650114056) (lf 140203773485263) (lf 92369177608216)) (node (lf 102815948431523) (lf 16040845519) (lf 140754603065566) (lf 17047683198))) (node (node (lf 927837191354318982) (lf 104465886920854) (lf 140202699612367) (lf 3244363)) (node (lf 120407194837147) (lf 4228358193) (lf 130857655943338) (lf 3506557)) (node (lf 99517145063587) (lf 12175328513094859710530) (lf 141303419347177) (lf 15704948842)) (node (lf 7315365933) (lf 679955) (lf 3326211) (lf 7315365933)))) (node (node (node (lf 1204359) (lf 7449600047) (lf 122060220711062) (lf 3326223)) (node (lf 84672462880915) (lf 105016045559963) (lf 7315677253) (lf 3318163)) (node (lf 10805813397) (lf 630853) (lf 69826572574827) (lf 15704563818)) (node (lf 127005338427555) (lf 13758980293) (lf 16712016057) (lf 117661166649416))) (node (node (lf 1105927) (lf 7583703081) (lf 122060556427418) (lf 3178789)) (node (lf 100615985504407) (lf 103916399665309) (lf 127558852591782) (lf 3539303)) (node (lf 12819095707) (lf 118211393167559) (lf 132507192090855) (lf 15704580202)) (node (lf 8560118005452542083208) (lf 7449731147) (lf 1153060608667254972) (lf 131956831289446))) (node (node (lf 1417373) (lf 1499191) (lf 6376054815) (lf 3350935)) (node (lf 7969822190145161576596) (lf 105015911309487) (lf 1925227) (lf 3473779)) (node (lf 2886000675) (lf 128107132035269) (lf 9372026984762366017742) (lf 12080971816)) (node (lf 129204361715875) (lf 7583965263) (lf 141304359002353) (lf 129204361715875))) (node (node (lf 663569) (lf 3825541145) (lf 1004422578034032798) (lf 3211601)) (node (lf 102815008776339) (lf 1441185969646010416) (lf 62129722712109) (lf 3408255)) (node (lf 810742502000967812) (lf 129206375243971) (lf 9445818464107210014896) (lf 17047126142)) (node (lf 15906218155) (lf 6107586627) (lf 3482023) (lf 15906218155)))) (node (node (node (lf 1597587) (lf 11745452199) (lf 136903761928345) (lf 3227925)) (node (lf 1946361877) (lf 104466222637210) (lf 195720318304292) (lf 3490145)) (node (lf 1302559) (lf 112163408068740) (lf 62129856897103) (lf 16912523388)) (node (lf 8486285992611741450374) (lf 14832771277) (lf 1153058409375531192) (lf 16644636744))) (node (node (lf 581639) (lf 132503030833321) (lf 139103053766861) (lf 3195179)) (node (lf 118209782145171) (lf 1135011022027194524) (lf 132506789404873) (lf 3457387)) (node (lf 14966841503) (lf 127008023044291) (lf 140203907735783) (lf 16912539772)) (node (lf 58827026571307) (lf 14027448523) (lf 210015244632126) (lf 131957099724906))) (node (node (lf 647199) (lf 11437260579666835947542) (lf 69825364451415) (lf 3547567)) (node (lf 1269787) (lf 140200551866527) (lf 13355938164155175485482) (lf 3449251)) (node (lf 11476967587) (lf 7969930299079227113608) (lf 9372026984762097385646) (lf 16644374568)) (node (lf 1053937981860438178) (lf 101553901283135817486237712) (lf 141304157634800) (lf 1053937981860438178))) (node (node (lf 1204243) (lf 101717107875993) (lf 23623090256) (lf 3391829)) (node (lf 837756402579759250) (lf 1441184869865881632) (lf 8389533805) (lf 1105925)) (node (lf 56628003282983) (lf 129207314800843) (lf 9445818463007429755056) (lf 128655075131446)) (node (lf 15906218149) (lf 186922480205844) (lf 3211529) (lf 15906218149)))) (node (node (node (lf 73733) (lf 16040452263) (lf 1558297154224275530) (lf 3424537)) (node (lf 810733704834072708) (lf 1548349) (lf 1612349146651181126) (lf 3424613)) (node (lf 4228112411) (lf 56630151028807) (lf 69826438324327) (lf 11275395112)) (node (lf 10920724719606218145828) (lf 15906611405) (lf 25502392380) (lf 126458199326806))) (node (node (lf 1630343) (lf 3691405347) (lf 138553297830044) (lf 3195187)) (node (lf 1253401) (lf 8523341879) (lf 128108608430249) (lf 3408241)) (node (lf 270365) (lf 8486466157489704943750) (lf 140203907735727) (lf 12215001142)) (node (lf 10994520702001000833058) (lf 14966972619) (lf 141304358887647) (lf 16644964464))) (node (node (lf 1695879) (lf 105015642742935) (lf 69825364418591) (lf 3408201)) (node (lf 50031738707987) (lf 1144019321196298414) (lf 130857723322570) (lf 3391869)) (node (lf 2751766563) (lf 58829979623499) (lf 1657386792662171696) (lf 13423247432)) (node (lf 4094042157) (lf 1080978823360118928) (lf 3219847) (lf 4094042157))) (node (node (lf 1812127763) (lf 136901614182553) (lf 23622975520) (lf 3359063)) (node (lf 4093878299) (lf 5033746499) (lf 132507057873101) (lf 1474565)) (node (lf 56628540203047) (lf 1053962173398212802) (lf 2072825) (lf 109963645616186)) (node (lf 3288719403) (lf 1540282755446358086) (lf 3260685) (lf 3288719403))))) (node (node (node (node (lf 1204357) (lf 7449468971) (lf 122060287959190) (lf 3244303)) (node (lf 10134659219) (lf 11584834534455804051482) (lf 7181492323) (lf 3359067)) (node (lf 10537361557) (lf 1613893) (lf 1135039063399170220) (lf 14362386518)) (node (lf 127005338443943) (lf 7315529805) (lf 17249018073) (lf 16644522042))) (node (node (lf 1220741) (lf 7583703087) (lf 122610379350171) (lf 3440925)) (node (lf 47832447049751) (lf 8389107757) (lf 131407143297191) (lf 3424615)) (node (lf 12819112095) (lf 98531217785703672605851654) (lf 69826438291535) (lf 13422878792)) (node (lf 101716705222793) (lf 7449747535) (lf 17249050845) (lf 139652339056726))) (node (node (lf 6198790635083801870468) (lf 12685090997) (lf 6376087583) (lf 3359035)) (node (lf 119309428007063) (lf 69823216705567) (lf 1117024664621465768) (lf 3359091)) (node (lf 2617548835) (lf 128106595147973) (lf 140203773485231) (lf 12080840728)) (node (lf 129204227498147) (lf 8781650092566125297862) (lf 140754603065534) (lf 139654889193596))) (node (node (lf 139273) (lf 1515577) (lf 140202699612319) (lf 3260747)) (node (lf 102814874558611) (lf 4228358177) (lf 1941613) (lf 3539325)) (node (lf 99517413531813) (lf 120410416455883) (lf 141303419347153) (lf 16107602032)) (node (lf 11879686315) (lf 6107619411) (lf 3350935) (lf 11879686315)))) (node (node (node (lf 1335431) (lf 11879702699) (lf 136903762043081) (lf 3424531)) (node (lf 1220629) (lf 103916399583387) (lf 6644342821) (lf 3375457)) (node (lf 14832345237) (lf 112713432342723) (lf 62129856929871) (lf 16107217008)) (node (lf 127005875298467) (lf 14832738507) (lf 16711884985) (lf 126457259802696))) (node (node (lf 73735) (lf 91882494582086001678942224) (lf 999920078253801626) (lf 3227941)) (node (lf 118208171548823) (lf 139100906021045) (lf 1071984270166769830) (lf 3359083)) (node (lf 14966579355) (lf 127007486189767) (lf 140203907735787) (lf 16107233392)) (node (lf 8560118009301034123400) (lf 6375989319) (lf 2089087) (lf 16644882534))) (node (node (lf 1679517) (lf 31339772796951) (lf 8523604047) (lf 3375425)) (node (lf 7969822186296669536392) (lf 105015911309471) (lf 13355938164705535475786) (lf 3506547)) (node (lf 3422904355) (lf 128107668906181) (lf 9372026984762366017710) (lf 100066832859176)) (node (lf 129205167055019) (lf 5436448841) (lf 141304358969585) (lf 129205167055019))) (node (node (lf 1319057) (lf 101717107974313) (lf 1144036915530023070) (lf 3244369)) (node (lf 120407194820755) (lf 1441185969646010400) (lf 8389501035) (lf 3441023)) (node (lf 810742502202318980) (lf 129207314784459) (lf 8892402629997261095088) (lf 109963377180726)) (node (lf 12685025453) (lf 6107586579) (lf 3514795) (lf 12685025453)))) (node (node (node (lf 1597603) (lf 12819226795) (lf 136354006220952) (lf 3277077)) (node (lf 10182728842672787832836) (lf 855787295844155546) (lf 195719646969892) (lf 3514795)) (node (lf 2214846487) (lf 112163609419908) (lf 62129856897071) (lf 17046741118)) (node (lf 1384489) (lf 15906513101) (lf 2072701) (lf 138551887888456))) (node (node (lf 1122439) (lf 797232803100295312) (lf 139103053766813) (lf 3244331)) (node (lf 118209782210711) (lf 1564735) (lf 132506789404841) (lf 3285391)) (node (lf 1318945) (lf 127008023109831) (lf 132507192058063) (lf 17046757502)) (node (lf 58827831877675) (lf 14027448519) (lf 210015244501054) (lf 16644915306))) (node (node (lf 9961593105864873607174) (lf 11437260579666835849238) (lf 52232909938719) (lf 3162439)) (node (lf 50029859676187) (lf 140200551833775) (lf 131407546245323) (lf 3187075)) (node (lf 11476983971) (lf 8560226109437932765320) (lf 9372022478413690945710) (lf 139649252048936)) (node (lf 3288703019) (lf 132505178595529) (lf 3162371) (lf 3288703019))) (node (node (lf 1543675923) (lf 136901614297257) (lf 23623090208) (lf 3424597)) (node (lf 981871590655615122) (lf 4765294659) (lf 8389501005) (lf 1089543)) (node (lf 56628540153895) (lf 129207314768067) (lf 811091) (lf 16644489270)) (node (lf 15906349229) (lf 186922480205844) (lf 3178765) (lf 15906349229)))) (node (node (node (lf 172037) (lf 16040583343) (lf 1558297154224275482) (lf 3162395)) (node (lf 1237015) (lf 4094124061) (lf 1612349146651181094) (lf 3457381)) (node (lf 6375596059) (lf 56630687899719) (lf 61030076833871) (lf 1474567)) (node (lf 10920724719606218145800) (lf 1695823) (lf 208915598770236) (lf 128657222615126))) (node (node (lf 1122313) (lf 3691405331) (lf 1826911) (lf 3359031)) (node (lf 18143619768341) (lf 8523341871) (lf 136905372803273) (lf 3441009)) (node (lf 270361) (lf 1646665) (lf 140203773485287) (lf 15704342545)) (node (lf 10994736874783114616866) (lf 16040714443) (lf 141304358887615) (lf 138554572243056))) (node (node (lf 1433759) (lf 104465954168998) (lf 122610245099727) (lf 3490121)) (node (lf 10404224882845128286226) (lf 1144019321196298398) (lf 130857723322538) (lf 3416479)) (node (lf 3020202019) (lf 58829979639883) (lf 1657386792661942320) (lf 14362771542)) (node (lf 7315267629) (lf 712787) (lf 3227907) (lf 7315267629))) (node (node (lf 3422740499) (lf 1116994424494424216) (lf 843875) (lf 3408215)) (node (lf 2214830101) (lf 13356277955) (lf 132507057873069) (lf 1474693)) (node (lf 96218610196643) (lf 1679437) (lf 2039989) (lf 117660227125306)) (node (lf 3288719399) (lf 1540282755446358038) (lf 3293453) (lf 3288719399))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b823e4c30109b9 0x1f362cc87cb8bd6 0x18123e7c60500ad 0x1402b85db0db2) (w 0x1f4e0bd817d0fa3 0x10123eac3710609 0xb0c2da47d78662 0x1f6e232842a8fb3)) (q (w 0x1b5c33547dd86ea 0x1bac31f47df8c06 0x175c36b85f68fc3 0x138a3f1c0050096) (w 0x175c00247e586ee 0x1f9e285849e8baf 0x17e602585dd0bf1 0x86c0ac46058c0a))) (q (q (w 0x7dc1c880528fd3 0x14a3f5c4df09ca 0x17cc3394435886a 0x1fbe2ed80048fdb) (w 0x1a7a3f6c7ed0cf9 0x3cc21647f18bda 0xb5423585ca8fe7 0x1fde36186a88feb)) (q (w 0x1fe605380a50fa5 0x14ec3fdc5cd0b89 0x1ffe0e082968ffb 0x192400c5cf0b89) (w 0x1bac3574803843e 0x133a402c6db0d5f 0x1392403c48109de 0x13a426848098a5a)))) (q (q (q (w 0x744272480b8902 0x152c1e18064901b 0x200e1e18802901f 0x12408c1fd0379) (w 0x204e2ee85db0906 0x125a40ac47f0929 0x1bac35148178616 0x206e1f083f49033)) (q (w 0xf9c229832307f9 0x207e19884ac903b 0x1a04410c6d50ddd 0xff41d9849c9047) (w 0x17bc32f48258646 0x191a1a2c3450cbf 0x11fc24b46478be6 0x20a6230840c904f))) (q (q (w 0x19d2415c6eb0dd1 0x197632e882d8dbe 0x20be34f86c30cf1 0x10ca2f7c5ef0cf5) (w 0x10fc203467b86ee 0x8c00f881a9063 0x17a436e859c9037 0x20d636f86dc9067)) (q (w 0x20de22f83750865 0xfd241cc2a10b39 0xfd6011801f07be 0x16ca41dc2af0529) (w 0x20521d8c3fd0762 0x1b64310483d89ea 0x16dc1d985b48c43 0x187e36b861e907f))))) (q (q (q (q (w 0x18fe31f86eb0c9d 0x1bca327c8210b69 0x1b7c34d4345868a 0xe9e1d385b28d37) (w 0x1a3a420c21b00c9 0xcc425448439056 0x211e2a485c4908b 0x112c2db484988d2)) (q (w 0x213616882949097 0x213e23f8513093d 0x19da428c47f0939 0x8441348538f96) (w 0x1a6424b40238046 0x1a62413c6e90be6 0x1b5431948559056 0x215e29385b28c67))) (q (q (w 0x166242cc0f30535 0x1b7c348485b89ea 0x8c384485d8cea 0x15c2f3860c8047) (w 0x94612882f28bcf 0x166a1d3c3a5074d 0x1272306c2a109ea 0x12cc0114709863e)) (q (w 0x218640c869890bf 0xff233ec6eb0cf9 0x1b5434048638fda 0x219641183fc8d03) (w 0x219e18f844b1096 0x1662434c2bd0b6d 0x14bc400486b8dc2 0x8e25c802290db)))) (q (q (q (w 0x1664437c82b0db5 0x17cc37485ba90e3 0x125a2ddc6990a26 0x17b633c85ed0d3e) (w 0x12a233cc18f04c5 0x12d4255469f8a6e 0x21d6198840890e7 0x12a243bc577102d)) (q (w 0x10dc21a4879865e 0x21ee1cc8314886b 0x12a425685390325 0x19243ec017066a) (w 0x103429c8537016e 0x21f619a887d0952 0x12aa34fc3370d3d 0xc5243fc539031a))) (q (q (w 0x1982440c301071a 0xd743f146618dae 0x107406c80dd06c2 0x220e0db81bb083e) (w 0x14ac305868d0d71 0x20bc1f8452b80ae 0x1a7235cc30b0926 0x221e24988858f9a)) (q (w 0x13bc2cc48898616 0x223618f83fc9117 0x124a2ebc5d90bad 0x17dc02545d98616) (w 0x7840ed82f48bef 0x1816302805685eb 0xc243f7488f827a 0x1b642ed45dd8bba)))))) (q (q (q (q (q (w 0x1fbe27484928bb7 0x13bc2cd48918902 0x13c418684929127 0xae412a44f18902) (w 0x147424f48958142 0x1f2e3e5869c912f 0x214c2d048999126 0x16ca2d0c3df07e6)) (q (w 0x226e28688538896 0x194a44ec51d0939 0x4fc17745f18be2 0x227e1bd84328ca7) (w 0x12c2450c18f0959 0xf7c1f948a3831e 0x229e28685b2914b 0xfc2454c44108e9))) (q (q (w 0xc2c1f848ab87be 0x22be116855c915b 0x1a44458c13f08ed 0x1cea33ac6750bd2) (w 0x218c45248b38afe 0x22d614e859c90c7 0xfc245bc57d0879 0xc7c18583fd0fda)) (q (w 0x1b1c2bd47ed87be 0x5ec24f46c78be6 0x2c406848b988fe 0x17cc374886881a3) (w 0x22ee36a86a68be7 0x1b5432148bd8dde 0x22fe1e984748c87 0x16ca460c177093d)))) (q (q (q (w 0x17ae35385eb0dde 0x1272173c2e708ed 0x1a42461c50b090e 0x11dc2ce88c5906a) (w 0x23262e88570918f 0x1664465c86f0b65 0x233e437859c919b 0x1ba4468c6eb0d75)) (q (w 0x1b742cc46e98ab6 0x22d414a45e98bd2 0x22d640284d08dbb 0x227e00a80f3113d) (w 0x1a52469c4eb0b31 0x210c23b46958d2e 0x1b0c354849c9087 0x23561fe86830d53))) (q (q (w 0x181c02b48d7863e 0x236615d85b48c0f 0xff2360c6c30d81 0x208436548db8632) (w 0x1a0a410c57b0b66 0xadc2da46838fee 0xf4c185834291bb 0x11fc27a85d891bf)) (q (w 0x238e29f85c491c3 0x10ca322c6550c89 0x1aa437848e58606 0x187636a861c8d53) (w 0x1a72473c26b04a9 0x20bc249469d8daa 0x23ae2f486bc91d3 0x1f3433b48ed8ab6))))) (q (q (q (q (w 0xc2c477c3f10f9b 0x19da479c3df11e3 0x13d447846778daa 0x1586116856091e3) (w 0xfc247ac0bf1149 0xc7c18583430cba 0xb4413248f787a6 0x17b62f683f091f3)) (q (w 0x2a430486b70c31 0x17542e248fb80ae 0x1274430849291fb 0x23fe180837a90c3) (w 0x1eaa301c6d70c05 0x1032480c47f0902 0x1ccc03249038262 0xb6423585c8920b))) (q (q (w 0x17b618585ec920f 0x171a456c3e11159 0x2102484c53d05a6 0x1b242bd48418076) (w 0x242e15c82528d93 0x243e134890d8476 0xf6a35cc47f0d71 0xa843c14911872e)) (q (w 0x13c02882b29227 0x193e32786a68567 0xb7616f805f05b9 0x97a16fc18f04c9) (w 0x1b5c32b46a78312 0x140402885028caf 0xa4c08487ea8a03 0x20d435e45038536)))) (q (q (q (w 0x127a36bc55d0b36 0x234435147eb88fe 0x1b5e27a86d68d47 0xa4a468c4610b95) (w 0x1f7c02b491583a2 0x14742d947df87aa 0x246629f85ca922f 0x32248dc1570525)) (q (w 0x5540b640c9808a 0x131420a8594923b 0x247e0e782928b2b 0x19fa2edc5db0009) (w 0x1ba44294921906a 0x13ac2cd46e987a6 0x24962bb84929247 0x17fa493c3e707f9))) (q (q (w 0x16da2ffc04b0d1a 0xb2e165892988a2 0x14a301c60300ad 0xa52495c4fd09fe) (w 0x1b7c358492d825e 0x24be02280d28d63 0x137235ac6c30d69 0x15ca361c3750a82)) (q (w 0x12c2498c3c50772 0x14415a4933866e 0x24de088843d126b 0x23fa440c02b1101) (w 0xa40b548ff871a 0x5a6014816882d7 0xc5a0b6c02902d9 0xac18843178056))))))) (q (q (q (q (q (q (w 0xc5601583148623 0x5020cac03b0329 0xa40b7414180de 0x64e01d819282df) (w 0x2e205dc0390175 0xf440140b98072 0x75e0eb88109007 0x11a024c0370091)) (q (w 0x1bc0a14047806e 0x50e038823880df 0x272038c071046d 0x1cc1ee4027804e) (w 0x8de03983da813b 0xcea11cc02b0625 0xf419c4313807a 0xcee01e833c8673))) (q (q (w 0x2442015c02b10f5 0x7a448e407380e6 0x25e00f809683d3 0x10a19ec06d07a9) (w 0xd4193401d803a 0xc9601a83248087 0x58a054c0310151 0x1ac11741638042)) (q (w 0xc9e01e880e845f 0x1f4a13ec27d0b29 0xc43fc43d58066 0xf76008887c87b7) (w 0x122cac47f10c1 0x178400245df8bbe 0x178e2f180048bc3 0x12a002c5e50009)))) (q (q (q (w 0x17ec02545e58bfa 0x12e300804a8bf7 0x15a2fec60900ad 0x183c04240578c16) (w 0x18063138104810b 0x542082c6290209 0x18f412241518c56 0x1826366857a848b)) (q (w 0x15ea305c6cb0af5 0x1b442bd460f8d9e 0x189e34b86848af7 0x412314c6970d15) (w 0x195432541058d2e 0x18f637586868c57 0x19220a8c6eb02a1 0x1b7c34446498dbe))) (q (q (w 0x195636f86c88c97 0x182a042c6d50109 0x1b64309460b8daa 0x18d636c86348c27) (w 0x912331c6d90cc5 0x1b4c30a42458db2 0x18be369862e8c2b 0x199a2efc6d30bbd)) (q (w 0x1adc2f046678d6e 0x179635b85e48bc3 0x178a2fec6b70bf9 0x1a3402b45e38d1a) (w 0x18c6326863080af 0x12a002c64d0009 0xe400c404b8c9a 0x17602e80188073))))) (q (q (q (q (w 0x62326c6f50031 0xdc00c402d805a 0xee01d8018806f 0x6201ec03d0031) (w 0x16c00c405980b2 0x1a1638d801880b7 0x62343c7250031 0x1cac00c46898e3a)) (q (w 0x1a3639080188d17 0x6234bc7270031 0x1cdc00c46b78e5a 0x1b2e39980188d93) (w 0x62366c7350031 0x1ca400c46cf8e46 0x6639780188da3 0x192006c00d00c9))) (q (q (w 0x44032400f801e 0x19c017801c8023 0xbe0128048803b 0x7a2023c025008d) (w 0x6c32640298052 0xb637b802c8037 0x1a12012c025006d 0x1c0c34340378df2)) (q (w 0x19637d86888093 0x1a32033c70b0d15 0x1c1434b41e98dfe 0x1a1638686b68c9b) (w 0x1b2a343c7170d91 0x1c5436646898e26 0x1a3638086ce8d17 0x6234bc7070da1)))) (q (q (q (w 0x58440a40198e1e 0x94c31f82ec8d6f 0x8ec15c826902ee 0x13740f684e48c7f) (w 0x1d1c13c875883db 0x13740f6850684f3 0xf401d84b08d93 0x1b3602780f48d97)) (q (w 0x1b3e13682690e91 0x1b3c3a7826b0e89 0x158c2b284dc8d9f 0x1b4e02f84708da3) (w 0x16da36ac3c50aaa 0x13bc3da46d98586 0x120424946df89ea 0x124a37ac6850dd7))) (q (q (w 0x1eea37bc90109de 0x4bc07a46f98dd6 0x1c0628584ce8df7 0x1be4381c4ef0f75) (w 0x1c1615d85b68df3 0x1022383c487112d 0x12a2385c03d0072 0x7b40e9470d896a)) (q (w 0x1c3e03183bd09ca 0x137a389c92b09b9 0x56238ac1d11256 0x1dd238bc219043a) (w 0xf34302471b89de 0x74428143d187a2 0xae415082ec8e3b 0x1c8e1f383fe8e43)))))) (q (q (q (q (q (w 0x184e3e78613012d 0x196a392c30d07e1 0xd41d48043000a 0xea632a86ec8087) (w 0x18f4357888309a1 0x18fe116863e8e4f 0x1a6036806908f5 0xea223dc0dd0fc5)) (q (w 0x178430b43a98476 0x1cae05f84768e53 0xb1616382c50c09 0x1cb6243851d1041) (w 0x94a311c6150c45 0x1f42397c23b04d2 0x36e1f783ed01b6 0x11d21f6c0b104c1))) (q (q (w 0x5cc3e843cf879e 0x2c420343ef82ea 0xf4c286855a8e67 0xf8c1f285d68e6b) (w 0x1d1629684a88e6f 0xea3a4c3bd11fd 0x11da01dc011001a 0xf7c305474f827a)) (q (w 0x1f4e1ef83fe8eeb 0x182a0e3c1c709bd 0x11d2245c3e30916 0x82c0ce47f9874e) (w 0x21dc1f8480f8406 0x12043db48118616 0x218620888749043 0xf7c3d348758162)))) (q (q (q (w 0x16dc04f883090ef 0x95632086ed04aa 0x176a418c15703a5 0x1f4a43dc3e307ca) (w 0x1214409487d8896 0x225e19884b09027 0x1d62488c4b51089 0x15f43b4491d82ee)) (q (w 0x113c3fc49398ed6 0x116c43288568ff3 0xec622d83b090cb 0x11da49dc4130e65) (w 0x1894070493d8232 0xfac03e83fe927f 0x250628e87ae80fb 0xfae03b83eb07fd))) (q (q (w 0x250e372869508ed 0x1924a2c00f0d11 0x1c640024947801e 0x1c661b286690096) (w 0x34008800f03d1 0x8ec12a473b8e76 0x252649d84130eb2 0x1d1c329c2a10ca5)) (q (w 0x16dc3af843f1292 0x20d441585f11096 0xaec41c86db0dce 0xe2c11b49498ed2) (w 0x252e2b584dd046f 0x16dc3af843f1275 0x20d441c493b9096 0xaec49d894d8dda))))) (q (q (q (q (w 0x1d6249dc7470ed2 0x25243a6893b04d2 0x24ee3a6894904da 0x1ada4a4c2bb0ca5) (w 0x24ec3b6494f89f2 0x6c426f49399272 0x25460c5825e9277 0x10c24a9c1910961)) (q (w 0x36420f4955825e 0x25564aa842a92af 0x1f5a4acc63d0d1d 0x16a4215495b881e) (w 0x12e4422495d89ba 0x257e1ef83fc908b 0xff21e8c06d07a1 0x1aa442b43e987d2))) (q (q (w 0x1902354c527063a 0xf841f84961906a 0x2596222876092c7 0x259e180838d0621) (w 0x12262448173093d 0x1f4a4b4c4110e65 0x1a0434a88a50e56 0xc1c455472b8cee)) (q (w 0x19dc47a87d292d7 0xa942ce48f58d02 0xbbc0cd82f092db 0x252613689488337) (w 0x25be15d894d0b6d 0x19c24b8c4cb0951 0x121c32a49738096 0xd4018840092eb)))) (q (q (q (w 0x25e6185889092ef 0x1ae036806b0abd 0x229a036c7f10c11 0x25ee448855f90aa) (w 0x16cc45385130f55 0xc0c1dd833892fb 0x26062f7860e92ff 0x1072315c62b0dcd)) (q (w 0x6fa4c1c6db0c7a 0x107a0dfc14903b2 0x14b4255498587c2 0x3c0088038930f) (w 0x1f9e24387e69313 0x262e1d781250f9d 0x15724c6c12b0171 0x824100884f0d46))) (q (q (w 0x221a100c51309ea 0x11fc27a855b0682 0x17e44c542098a26 0x82427a88ea909f) (w 0x262e27a88708413 0xebc17b844b0649 0x1ac2f3865b110e 0x804092847f09ea)) (q (w 0xebc10480350b6a 0x1ae289898b0b66 0x97a092c035109d 0x23ac035420184e6) (w 0xb942ae406b89ea 0x22ec41a86bf0b36 0x16d4035849d0d4a 0x13d423f85131316)))))))) (q (q (q (q (q (q (q (w 0x4441c7805280d7 0x124a104c42d0866 0x1a6c35e406d80da 0x143424988af04e7) (w 0x5340de42e58902 0x7ac14d414d840a 0xc8c3e84205852a 0x13428243af8642)) (q (w 0xa9c2d14505809e 0x1b1c36d45a389f2 0x1b9434a88b08cb7 0x23ae29f85c6909f) (w 0x262e39b862d02c5 0x20b432a848d07e1 0x137a246c8350b32 0xa842cd498f839e))) (q (q (w 0x264e20884069323 0x22924cac1031149 0x26564ca82ef01fe 0xbb24cbc3851155) (w 0x24a24ccc2f30202 0x136c14d42c7858e 0xffa494c0f10866 0x113449e499b814e)) (q (w 0x267617c8362927b 0x12c2291c5230c05 0xc242ef499f8326 0x268e0ea82989343) (w 0x26960e782d30535 0xa4a4d3c52f0ba9 0x19dc45549a985a6 0x26b61f083f29357)))) (q (q (q (w 0xcf237fc57f0dfd 0x19521d2c47d074a 0x1a224d7c23f07ca 0x2c00480070dfe) (w 0x2641a8650800f 0x652005c2ed0b36 0xb442e546ff8436 0x172c2b185c89363)) (q (w 0x26d612e840c9367 0x46608c811b0b6d 0x46e2a284650b95 0x10ac4dbc3c509b9) (w 0xdd429884dc9373 0xf9c22083fe9377 0x26fe2e685c8937b 0x18124e0c4550b6d))) (q (q (w 0xb442e349c38582 0x271e28e85b4938b 0x215a4e4c06b0031 0x2dc13249cb88b6) (w 0x8a40b0819c939b 0x273e189840c8453 0x27461f3844107f9 0x4ac05d49d3863e)) (q (w 0x275e2e685c693ab 0x1f8a4c7c543131d 0x276e0b089d982ba 0x203e0ba880f093d) (w 0x1f3c0ce81df0bf1 0x1adc4ec419d87de 0x203c0ce41df902a 0x67623f89db03be))))) (q (q (q (q (w 0x12c21f7c44b08e9 0xe341bc46b78a7e 0x4440858296901f 0x14e0038052852f) (w 0x24aa21ac0070869 0x1c281492b800e 0x1b2e00386ca8a07 0x1c2a01ec0070079)) (q (w 0x1c02e470b800e 0xe6003803880bb 0x1c4a02cc00700b1 0x1c02d4713800e) (w 0x1c76003871c80b7 0xea38ac0070e29 0x1c4c4403b800e 0x1e00382089313))) (q (q (w 0xfa2104c53f0951 0x8ac30242f785ee 0x1d9c31f875a87d3 0x18fe3a687630eb2) (w 0x18924ecc50b0ec9 0x37c333c3650cce 0x22ac20f841d05ee 0x27762f786270c52)) (q (w 0x3c00680110d19 0x404302473d8e7a 0xf3c23a84770796 0xf2e0c384aa8203) (w 0x90432a49df896e 0x18942ef881301be 0x8342fe86070f9e 0xeb408e807901f6)))) (q (q (q (w 0x192c20e89850b6e 0xe7408880528c4b 0xb4c2a385ca93c3 0x7d43f4850293c7) (w 0xab402947e989ae 0x74427142ad8556 0x98c37f826093cb 0x279e27484ce8dff)) (q (w 0xff4249869b0cfd 0x124a4f4c31f0616 0xf4c185855b04e6 0x1af441a88d284e7) (w 0x27b6079843093d7 0xbba421c13f1085 0xf7c46b49ef8012 0x27c645d849c91af))) (q (q (w 0x221a477c4eb11dd 0x19b419e49f389ea 0x25ce4b9833c93eb 0x12524fbc4f70b31) (w 0x3cc14c49f989de 0x4e609c847693f7 0x27f63e781470bb5 0xec24ffc3770855)) (q (w 0x16d21d8c67d1056 0x89c1f442c98592 0x2806154859c87d3 0x1d0a501c5e90cfd) (w 0xc0c18947439166 0x21c422288689167 0x1bbc34087d2940b 0x5dc327849e940f)))))) (q (q (q (q (q (w 0x1cea327c2bd08fe 0x5bc0ac4a098afe 0xb0616085b69417 0x7741174a0d88a2) (w 0xf7c50183fc83bb 0x2ec37f422f8896 0x233e46785b48177 0x21ca492c92507e1)) (q (w 0xc2c4f948738a6a 0x10a621482949407 0x283e416869b1249 0x23c2508c1d109bd) (w 0x11fc4444a1387be 0x1b8439586e49113 0x285600a80f48e57 0x285e058827104c5))) (q (q (w 0x22aa50cc2d104bd 0x4ec4474a1b905a 0x287622483fc911f 0x210201dc00f0075) (w 0x3c36548418e86 0x1b2e3a1800d0022 0x12b24eac08b13a9 0x1d0c2a483271082)) (q (w 0x21e643c86ca864f 0x200425983c10951 0x16344c48262943f 0x1524193800d1082) (w 0xc9e3a182d705b2 0x3c006801100cd 0x22c4c64a218e86 0x22ce1dd88b2931b)))) (q (q (q (w 0x277a418c2151061 0x121c44e49df8a72 0x1c3e1e2870e913b 0x279a021c2fd0085) (w 0xd41d742fd8902 0x276e01089da875f 0x10e621c804f0875 0x10ee2a680630a9d)) (q (w 0xb922a6c4cd0ded 0x35414d42e589d2 0x1e7c29787a08a9f 0xea37bc4ef09ea) (w 0x279e10e803b8e86 0x1c2c4c4858f04c5 0x21040078011001a 0x288e3a182d905ae))) (q (q (w 0x6ba512c1311005 0x137436f4a278426 0x343454a2989ce 0x28ae3a1800f0022) (w 0x28b6234832d0809 0x171a517c21f0aa1 0x15142e24a318a8e 0xb5c5184a3388d2)) (q (w 0x1b241cd84dc9463 0xf041dc83bd06a6 0x1d0c0e78502946b 0x43402280ce8a07) (w 0x97a086c14100de 0xe6421e4a37830a 0x2204219842b0216 0xed41c5809c9473))))) (q (q (q (q (w 0x42c1ca843c813b 0xe5604e84330856 0xb4c51dc1cb0525 0x15fc3b54025804a) (w 0x11fc5014a3d8afa 0x29063b1875d147f 0x278c1e180110e15 0x1d0c36f8a2913ca)) (q (w 0x1eb4444879293c7 0x28a651e857f1482 0xcb419480251311 0xe744f18a2906b2) (w 0x42c49b843d01ea 0x10cc215812b0116 0x15f42bf8a39072a 0x1d0c2038585147a))) (q (q (w 0x2e45118950804b 0x278e3a189890e16 0x27663b389d90ec5 0x1d8a514c47f13e5) (w 0x13743b2485190a2 0x11fc24e88c30a12 0x15fc3b38a418ec6 0x1b8418c8a439176)) (q (w 0x1392522ca3d0b32 0x291e2a385cb042e 0x26263a1800d1311 0x4c42e5850910a1) (w 0x1d72428c8bb080e 0x1d9c3b188e191c2 0x291c4288989145a 0x1b8434e8a450a02)))) (q (q (q (w 0xc642be857f0b32 0x290a428ca3d080e 0x13d43b34a2d89ce 0x2622522c5991487) (w 0x172c26f8131042e 0x9ac15c8652948f 0x1d643a3875b1493 0x262405b80af1497)) (q (w 0x16fc26d85470526 0x1441c882b5148e 0xc0c1be8379009e 0x17c420384050776) (w 0x21421beca450dce 0x2914370837d145a 0x101418c857d0afe 0x28942e2437d947a))) (q (q (w 0x3d2428c7430b92 0x10b41498a2d8116 0x13c028838f056a 0x26242a3821906f6) (w 0x4fc13580c2949b 0x21ac30e87590e8e 0x187627a87848187 0x2dc0578a430185)) (q (w 0x28f42bf85bf149a 0xfc18183bb013e 0xe5401288b306b2 0x21441be8a390b0a) (w 0x30e2be8405080e 0x11437385f11495 0xa8427a863f0b3e 0x10f22cfc7670eb6))))))) (q (q (q (q (q (q (w 0x5b41c785bf809a 0x263400981ab085a 0x15f42bf89e3008e 0x101c42885890b0a) (w 0x1d0c20283030776 0x7d4523837a82db 0x1c2c0ac816f00a2 0x84c0b680ab008a)) (q (w 0x21045118989042e 0xd6406185cb0262 0x941dd88b30606 0x16141be8a39072a) (w 0x15fc202840710a2 0xc0c19d40258afa 0x30e440809d06a6 0x10cc215810b01e9))) (q (q (w 0x1d6c150863e82db 0xdf632d859883eb 0x1184012463f87be 0xf843af8761081e) (w 0x22ba435c57f07be 0x13142e2874d0a12 0x15f43b584f50b0a 0x145c4fe49e38afe)) (q (w 0xff4250812300ee 0xd4c18c8401093a 0xfcc412830913c6 0x22ec360883d0926) (w 0x1b8c34e86770d02 0x1ce437e871f0dc2 0x1ac3b684f508fe 0x16642bf857d0ed6)))) (q (q (q (w 0x1d8c43580250ebe 0x15f43b5876709ea 0x33452540778afe 0x1684246808f0ca2) (w 0x1d6c3ac823b0542 0x49c16a82d907be 0x86c01d875f0262 0x1dac255832f0662)) (q (w 0xd4c03b857f0afa 0x15f43b5876709ea 0x17142c485cb0afe 0x15fc52041238a12) (w 0x278e3eb80248b43 0x1d842cc88c51151 0x1d9c27a83c9072a 0xe562bf857d0ed6))) (q (q (w 0xcbc2e2858700ed 0xb5c16c873b1006 0xc2c3ae830704c2 0x67a03bc7430afe) (w 0x1b1431985f104a2 0x8b413488af0d7e 0xd2c022874d0246 0x3340678137007e)) (q (w 0x1d640508747082a 0xfcc047830700ee 0x22ac185875d07be 0x1dac27a822f0eda) (w 0xe542bf83190afa 0xdea01fc09f0ab2 0xcac29f8077871e 0xb642cf8433085a))))) (q (q (q (q (w 0x200c1e182d5025a 0x16241ac85c90b8a 0x100401f858f0b1a 0x10fc22083950ec2) (w 0x1d74183862707be 0x15642f788ab0616 0x1dac27a822f0eda 0x1d0c2bf83190afa)) (q (w 0xcec09688e4807f 0x172429a853b1006 0x1d843b385cf1002 0x112c220803f0eda) (w 0x189c18c83fd087e 0x1d0c2bf875f07be 0x1d6c11d8758807f 0xb5416c80a186fa))) (q (q (w 0x24043b2873b09de 0x14d429e80cd8a76 0x173c400886d0b92 0x15fc1ef857d0ed6) (w 0x167c2628356819f 0x67e16a82d903ea 0x52c03d81ff075d 0xfcc3f585a10aba)) (q (w 0x19dc45d86c1107a 0xdf437086e30d3a 0x1514280876511a6 0x1d740cf873b077e) (w 0x1bf43b1847f1112 0x1d9c27a83df0e72 0x14242bf857d0ed6 0x8ec1be419f843e)))) (q (q (q (w 0x120419dc75b04a3 0x1d6439d876505aa 0x67c19385490a7e 0xf7c2e485c5043e) (w 0x33c3b384f5072a 0x67e2bf857d0ed6 0x23bc3b182090ec9 0xd4c3ae830b1112)) (q (w 0x13d40cf85850b0e 0xf7c0678767072a 0x33e2bf857d0ed6 0x11343b687611472) (w 0x15fc2be844b0882 0x9443ac419f887e 0x21b429a80cc8413 0x87c2bf857d0ed6))) (q (q (w 0xc2c18f8594819b 0xd2e2a7875a864f 0x107410683ad0a55 0x20ac31e85b70b66) (w 0x139c4f4875c875b 0xf7c2b98571097e 0x1474327450188fe 0x264443787048a57)) (q (w 0x168614a875a8a9f 0x3cc02987e900b5 0x1d0c1bb836f01d6 0x1c5c0f982928c4f) (w 0x73431384df043e 0xddc39d805303d2 0x3ac078837506de 0xa4a313c74301e6)))))) (q (q (q (q (q (w 0x72c2bf857d056a 0x2764400876c8d7f 0x1b163b2849b0a3a 0x17143b3850d0ed9) (w 0x1d8c25485850966 0x1b162bf87650d8a 0x12e4422803f0951 0x1b943f889790eba)) (q (w 0x15f43b5888b0dc6 0xf0442047058afe 0x1fa609a84ab0952 0x1dac25c8a030eb9) (w 0x23162bf84810afa 0x12042be8a030ed5 0x1d42eb48e58afe 0xc140b181e90c5a))) (q (q (w 0x6641ad81b102b2 0x52c0ec81710632 0x1574403880b02b6 0x1ad441e87eb093a) (w 0xc2434e88bb0d82 0xdf437086e3060e 0x1d74435888b13e6 0x120437e871f11ca)) (q (w 0x13342ac89d909de 0x1dac3b1806b0eda 0x1c140ccc57f0afa 0xa9423981048c5b) (w 0xd8c06e809312ae 0x198c43d85db03ae 0x7f41e887cf0c6a 0xc240a481d9079a)))) (q (q (q (w 0x13c424a855b0aba 0x1b94277848113e6 0x18f436086e10d3a 0x1ad440588070db6) (w 0x278a06ec88b0dc6 0x25ac0674105881e 0x454082875f007e 0x6642a585490e76)) (q (w 0x280c3ae862d0ab2 0x1b9437086770902 0x15fc2be876b1116 0x226c4ad875e83af) (w 0x20ac0eb876d0876 0x280c445875d0db6 0x12042be876b099a 0x75e31685590afe))) (q (q (w 0x1d6a0ecc30713e5 0x6c41ef88830536 0x4bc405875f0ec2 0x1ad431e846b08ce) (w 0x152c37186db0e76 0x1c7c2e181991116 0x15f43b587390dfa 0xf1421f85090afe)) (q (w 0x11c20ccc62d03ae 0x2394256875d0662 0x154c462805f043a 0x75c1e281990876) (w 0x13342bf85590c5a 0x75e465888a8333 0x18f4393834b1309 0x120439c86fd0e3e))))) (q (q (q (q (w 0x10fc2be876b09de 0x75a10ec57f07c2 0x15fc2be876b0a12 0x75c3b5434b887e) (w 0x10ee21f857f0afa 0x118c3ae88ad0ec1 0x1b9433b803f1222 0x13bc39d85990dc2)) (q (w 0x12a41e0857d0ed6 0xd2c0cc87670966 0x15fc21d851d0ec6 0x7a442c875a88e7) (w 0x11c423783351272 0x21fc10a83c10afe 0x1fa4239805f13be 0x1d8c25984ab0952))) (q (q (w 0x1d9c1a5843b0a3a 0xd2e2bf876d0332 0x103c20283191139 0x1d8c3af88890eba) (w 0x1d9c284853910a6 0x1b8445d834b0332 0x1db42cc86db1056 0x15fc2be876b09de)) (q (w 0xf402886be8877 0x42c045843d02da 0x1d84194842b0866 0x1d7c2228405080e) (w 0x214c0eb82b706b6 0xd2c28e89c7100e 0x20ac37186b500be 0x1dac27785990db6)))) (q (q (q (w 0x11be2bf876d0afa 0x11ce488803f0e19 0x11bc429840f0ebd 0x1d9c23987630a3a) (w 0x1b6c41586e50332 0x1dac277876d0b32 0x10ee21d857f0afa 0x1a7421d85d90eb9)) (q (w 0x13bc24085990dc2 0x10ee2bf857d0ed6 0x11be05980ef0119 0x13bc2ecc481110d) (w 0xc2c2be876b0c5b 0x258a35fc57f0eba 0x201444547058cee 0x2016219835b100e))) (q (q (w 0x220e46c886f1321 0x1dac0eb880512c9 0x1f5c3b1851d0afa 0xcb439d812b0eda) (w 0x101c2bf843b080a 0x10ee1a586bf081e 0x8bc28483190d89 0x10ec3af844b03ae)) (q (w 0x13bc266876d0696 0x8be2bf857d0ed6 0x1034219840f1165 0xf843af8761080e) (w 0x334098812d07be 0x14d429d853d0e76 0x8bc2e788010b92 0x3362bf81990ece))))))))) (q (q (q (q (q (q (q (q (w 0x171c3ad8a230411 0x1cec1f0853d1212 0x1184234846b0ec2 0x15f43b584ef0902) (w 0x3340cc87670b9e 0x222a104c57f045e 0x10543a3813f1286 0x1414029839b06a6)) (q (w 0x1d7425f856b03e2 0x287c3b187ed0a02 0x15f43b583c10772 0x6643b385cf099a) (w 0x15fc11780cd087e 0xb5c05041f18e86 0x7c4050c73b1212 0x13bc24085c7026a))) (q (q (w 0x1d9c2e7857d0ed6 0xf7c11780cd0332 0x7c62bf82090ebe 0x1ad410e81b109a1) (w 0x13bc24086e30db6 0x170c284857d0ed6 0x14f439d84670ec2 0x8bc1e281990ece)) (q (w 0x7c42cc857f019a 0x15fc2be876b09de 0x19fc41a8a44819b 0x1d7c18c83df07fa) (w 0x10fc3b588450952 0x15f42bf85c70b0a 0x7c609d83d08333 0x168c23a84770e9e)))) (q (q (q (w 0x19fc34088350d26 0xc6446a83fd0a2e 0x1b241cb839b06a6 0x1c7c3af80c309ba) (w 0x28d421f876b0dfa 0x11fc2be80cd0eca 0x8262bf87670ec6 0x77c12f81850e99)) (q (w 0xc3418489570eb2 0x18f43ad823b0486 0x140c1be89f30d3a 0x291439d86e10db6) (w 0x824230846b0ec2 0x6643b1886b08fe 0x16142c48587146a 0x1ce437e871f0b8e))) (q (q (w 0x13d421f80cd0eca 0x15fc3b3857d0ed6 0x1d64169833a830b 0x1dac2348a230e76) (w 0x66609a857f0afa 0x7d4061858f035d 0xb4c16b84e50b3e 0x210439d82170426)) (q (w 0x3343b2857d0ed6 0x1cac3a340c38afe 0x30c51a84150b32 0x4d421f80cd0eca) (w 0x1d8c23f81990ebe 0x1d9c27a818510d6 0x30e2bf857d0ed6 0x52c1f580fb0e31))))) (q (q (q (q (w 0x253c4528985083a 0x19dc340863d107a 0x1b8436d83090d3a 0x16641bf837d13e6) (w 0x11941de87610d92 0x3343b286fd073e 0x15f43b584f5087e 0x6be2bf876708fe)) (q (w 0x1cec16982d703e9 0x30c262874d035e 0x21ac23f81990ebe 0x15f43b584f50ec6) (w 0x61409a857f0ece 0x30c25c87e88187 0x283c34840c3830a 0x30c3ae830b117e))) (q (q (w 0x15f43b5876709ea 0x1fa2061c57f087e 0x139c35c41858966 0x1cec10b83e109be) (w 0x1d7c23084690ec2 0x10fc06687650fda 0x171c0c28763026a 0x6be2bf80c30b9e)) (q (w 0x137c1de82170e75 0x15fc066876509ba 0x11843b041df826a 0x8261ef83e10ebe) (w 0x11da0ccc57f0332 0x9f434a874711ea 0x166403886e10dca 0x173c21f80631262)))) (q (q (q (w 0x15fc2be876b097e 0x8240cc875f0142 0x1d740ef84e709fe 0x6143b1847f035e) (w 0x30c2e785c7026a 0x3343b2857d0ed6 0x3fc30940a18afe 0xfac09080bf041a)) (q (w 0x21f4429884b08ee 0x20ac1d88695114a 0x1b6c37286770d02 0x1c7c1ef85990dc2) (w 0x2843b6843f0e72 0x2fe2bf857d0ed6 0x211419e806b0ec5 0xc2c301875d0cd6))) (q (q (w 0x11dc1f883850232 0x1ce438f84750ff2 0x1dac2d985b7041a 0x2843b6843f0afa) (w 0x19dc05f875f0afe 0x20ac37286950dc2 0x15f43b585990db6 0xaec3ad40c38afe)) (q (w 0x117c231873b0a06 0x1d9406183e10ec2 0xadc05f875f019a 0x166436d882b0b6e) (w 0x1dac050876d087e 0x6aa05fc57f0afa 0x24e4260856d0b12 0x85410781cf0eb6)))))) (q (q (q (q (q (w 0x1dac27a87670142 0x139c26f80290afa 0x15fc0668765017e 0x20e414e85a08187) (w 0x21a437688350b3a 0x1624130875901ff 0x77c050876d087e 0x4bc099857d0ed6)) (q (w 0x13741de80c30e76 0x3343b280bf09ce 0x17cc36d41218afe 0xa5414e859d030b) (w 0x1dac050876d087e 0x1cec09781df0afa 0x139c26e83bd0186 0x15fc0668765017e))) (q (q (w 0x1d6c4a686d88333 0x2843b6843f0332 0x2862bf857d0ed6 0x9dc2b681e700e1) (w 0x2843ac82610b1a 0x30c39d81330242 0x137c0ef8767077a 0x2fc27384f509ba)) (q (w 0x3343b2857d0ed6 0x210c13c40a18afe 0x4cc09a82610b66 0x14cc297873b0eda) (w 0x10fc2bf80cd0eca 0x93405083c50a12 0x4cc09a8260817f 0x1cec10f825e8187)))) (q (q (q (w 0x1d3413b80c313ce 0x291437186c1115e 0x1dac05f876709ea 0x2841e285090afa) (w 0x1ac3b340bf8afe 0x151c29987630eda 0x6142cc40c38a86 0x8ec11f89dc8243)) (q (w 0x1a543a78323061a 0x1b9446a89f30d8e 0x16643af847f0db6 0x119c23587630ec2) (w 0x4843b682090a7e 0x454284843f09ea 0x2fc3ac83c50e76 0x3343b280a10186))) (q (q (w 0x4862bf857d0ed6 0x1d9c29780ff0ed9 0x10fc05f87590242 0x30c39d812f026a) (w 0x15f43b580cd0eca 0x2862bf80a1078a 0x233205fc9390eb5 0x15f43b5850909ea)) (q (w 0x1a0c3e940ff8afe 0x27c0b8875f0fd6 0x161c130825f004a 0x28416c85c90b12) (w 0x33a090c57f0ec6 0xf7c46a831903b2 0x2842c380250ebe 0x1d8c23f85090ab2))))) (q (q (q (q (w 0x151439d81150a7e 0x1d9406180ff0eda 0x15fc2be876b019a 0x156c1d183d4819f) (w 0x1b041f287eb093a 0x1b8c1be83091176 0x216c11d89f30dc2 0x33c2e482d50eb6)) (q (w 0x11fc08a81210eb2 0x14fc2a287630e76 0x142406180ff0eda 0x3343b287390dfa) (w 0x1dac27a85590142 0x1daa067c57f0afa 0x3fe2bf857d03b2 0x48c1a9831911a9))) (q (q (w 0x1d741ef839501fe 0x161c01288890ebe 0x1ac3b685c50b0a 0x1564050876308fe) (w 0x15fc2be876b09ea 0x15dc4784025819e 0x48618580ff93e6 0x1dac01288450eba)) (q (w 0x48e067857f0afa 0x12e40c2c8db0951 0x1d7c1ef8a130eba 0x166437086810246) (w 0x1dac27a80cf004a 0x67a012c57f0afa 0x166437283fb007e 0x942be876b09ea)))) (q (q (q (w 0x3fc3b540258afe 0x1d742bf830b0afa 0x943af840f007f 0x1f5c01f40cf8afe) (w 0x943af80a1019e 0x22243ae403f8afe 0x1d8c035876d020a 0x13d4012875f007e)) (q (w 0x15fc2be876b0ab2 0x22243b540258142 0x15fc3b1875d0afa 0x33e1f08760807f) (w 0x4ac416843307e2 0x14c424e873b0d4a 0x22cc26e85090186 0x11fc20384050632))) (q (q (w 0x1d9405080250ece 0x1dac3b1830b019a 0x3fe2bf875d0afa 0xb143b089290eb5) (w 0x16d41f08095056e 0x1bc41f883f90ff2 0x1aac3fb882d0d2a 0x1ce437e871f0d4a)) (q (w 0x1424050886d0eda 0x943b385310e76 0x1dac06687650186 0x1d32082c57f0afa) (w 0x10340d680b7123a 0x12743f5831902e2 0x14c4014873b020a 0x137427185090186))))))) (q (q (q (q (q (q (w 0x1d9c23f857d0ed6 0x3343b280a1004a 0x1bb43ec41238afe 0xa6c1ea875b135e) (w 0x4c418e831b0eb2 0x1fac08a80b70256 0x41426d873b093a 0x1bf428480c30a62)) (q (w 0x11fc2be876b0e72 0x943b3886d0eda 0xc2c06687650142 0xed411b41058afe) (w 0x22cc20681050ad6 0x104c3a3802f0246 0x3fc2c585870b1e 0xfc27384f709f2))) (q (q (w 0x15f43b5875d0616 0x1d8c01287670142 0x952017c7430afe 0x1cdc161823b0caa) (w 0x1c2c14a81450eb6 0x4c42fb80070eb2 0x3e407280b70166 0x79c1bc80530e76)) (q (w 0x15ac2b683d9041e 0x1bf438f82670b12 0x21b43b6847f0e72 0x101c0128767097e) (w 0x103c2028329065a 0x1dac27c84f70142 0x1d9427384df0afa 0xfe3a1857f019a)))) (q (q (q (w 0x2ac39d81cd0e15 0x15fc0668765015e 0x1014194832d080e 0x239a07fc0a1081e) (w 0x8ec3ec86ef0c86 0x1d6414d875b0586 0x2dc09581310e8e 0x30c26d873b015e)) (q (w 0x1db42be876b0a12 0x1d94012876710da 0x101c04f857f019a 0x2842078405065a) (w 0x292c0048838820b 0x2cc38581d10eb6 0x101c0668765016e 0x15fc2be876b0142))) (q (q (w 0x48e0d589388013 0x73c10a820f0eb6 0xa407f80090e76 0x21b408284df007e) (w 0x1d9c25f80cd0eca 0xca4196857f004a 0x139c050840f080a 0x1d6c1d487d88013)) (q (w 0x1c2c3b081d107c2 0x4ac05987590866 0x1424061873b016e 0x139c00484dd09c6) (w 0x1db423f857d0ed6 0x1d94012876710da 0xcb4203857f019a 0x28420784050652))))) (q (q (q (q (w 0x20ac3ec875a8013 0x1d6438586db03a2 0x1cec05b80b30b32 0x15f43b585090186) (w 0x943b3886d0eda 0x101c2bf80cd0eca 0x33c1be403f8142 0x11fc2be876b0866)) (q (w 0x181a061c57f0142 0x9642da883f0416 0xf8c321882b0bbe 0xdf437086db07ca) (w 0x33e161823b0b32 0x1c2c0a281d10eb6 0x45405b80b30eb2 0x1dac39c86fd0e3e))) (q (q (w 0x21b43b6847f0afa 0x3343b280250ece 0x284203809f0afe 0x15b42c4812281ff) (w 0x1d6411d80c309b2 0x1d6c0f480b50116 0x73c0e68215041e 0xa401f80ff0e76)) (q (w 0x1d94012876710da 0x284203857f019a 0x20fc16583d48053 0xf8c321882b04b2) (w 0x16641be86e10db6 0x1dac39c86fd00ea 0x21b43b6847f0afa 0x1d9405080250ece)))) (q (q (q (w 0xfe04f857f019a 0xdf41f882430bb9 0xb0c01f40c390f6 0x9040f480b50eb2) (w 0x1fe43e780c3028a 0x19dc4158695058e 0x166437086db0dca 0x1dac39c86fd0e3e)) (q (w 0x21b43b6847f0afa 0xca400481fb080e 0x943b380a1080a 0x15fc0668765081e) (w 0x189c0038298807f 0x13f41bc803f0eb6 0x14cc26f84e509fe 0x2401480cd0eca))) (q (q (w 0x284202832d0652 0x15fc0128767097e 0x33a01fc743081e 0xa6c385875b028a) (w 0x4ac05981310eb2 0xfc39d8115016e 0xcb419480090052 0x12fc2038405013e)) (q (w 0x1bf438f802f081e 0x11fc2be876b0e72 0x1d9c436876d0ec6 0x3343b280a1004a) (w 0x13e44b940098afe 0xfbc18681030646 0x22941fe85990b3a 0x1a0441a86951156)))))) (q (q (q (q (q (w 0x1bbc37686f30cee 0xa622587ed07be 0x13743ad86270529 0x139c14e82830ec2) (w 0x16642ce83090c4a 0x1954017c8ab114a 0x11fc38f882d106a 0x212c15b844b07be)) (q (w 0x1d8c01488530a12 0x15f43b586fd0e72 0x943b3886d0eda 0x1d7c06687650142) (w 0x265a01fc57f0012 0x19c419e84f70f9a 0x1a441f7893d0bce 0x214c4e58529007e))) (q (q (w 0x112c3f680291096 0x1c7c3b180090ebe 0x21b43b687390dfa 0x1d9405080250ece) (w 0x15fc2be876b019a 0x1c7c017848c8013 0x20b429687390dfa 0xadc2d9867f106a)) (q (w 0xff434086ef0b6e 0x12cc3a2831907be 0x1db42be876b0012 0x284012876710da) (w 0xbe2bf80cd0eca 0x1cec4ef8503017d 0x12ac050886d1082 0x1a7c06687650a5a)))) (q (q (q (w 0x1d9c259802f0ebe 0xfe004857f004a 0x1d3436c80410689 0x1c2c38e81830eb6) (w 0x2cc09887470eb2 0x1db420380af016e 0xc6425580a110da 0xc2c2598745066a)) (q (w 0x2429689110eba 0x943b380cd0eca 0xfc2bf802f0ebe 0x213c2cc403f8e86) (w 0x104c3a384e70083 0x1dac017875f007e 0x161c4a5857f0afa 0x1d7c34f8911007e))) (q (q (w 0x3343b2852d005e 0x943b380090966 0x4c4046402f8afe 0x10b4003810f052a) (w 0x1cec02c80530c4e 0x55c0f3883106f2 0x15b4181838b042a 0x12ac05084dd09be)) (q (w 0x1d943a283b70a5a 0x1d9c00484b3019a 0xfe3a1857f004a 0x166403984730dc9) (w 0xedc296857d0ed6 0x139c00484b30e8a 0x943b380cd0eca 0x24e201fc03f0afe))))) (q (q (q (q (w 0x1d7c23780590306 0x43c14c875b0896 0x10b4003830309b2 0x11143b080e50866) (w 0x1d14050886d0eda 0x24ac27f802f0956 0x14b4259803f0ad6 0x1d9c06687650012)) (q (w 0x1e3a1857f004a 0x1d72039c9ab0dc1 0x1a7c197875f11e6 0x139c10880070e76) (w 0x1dac01f856b0ae6 0x14b425587450afa 0x2425980cd0eca 0x1e2bf80250ece))) (q (q (w 0x1b8434e86771249 0xc2c2be876b0b32 0x112c3af89110eba 0xbc050886d0eda) (w 0x3343b280090a5a 0xfe2bf80250ece 0x1cec059c0b300b1 0x139c26f821502ae)) (q (w 0x1a7c19a8407007e 0x1c2c3844b0ebe 0x284436876d005e 0x1d9429684ab0e8a) (w 0x1d9c00484b3019a 0x1712003c57f004a 0x1c3b440098a76 0xbe0228356804b)))) (q (q (q (w 0x10b201fc729012d 0x3ac14c40a1825a 0x28609a80a08187 0x172a066c12b1459) (w 0x2d413240cf8a96 0x41625e881e81ff 0x48e00b837303a9 0x6661dd830306f1)) (q (w 0x3c00680110091 0x8640e940498e86 0x1faa0cfc4e309ba 0x24b20d6c5b9117a) (w 0x42c06641af826a 0x10cc414842b03b3 0x12aa104c3bf03bf 0x1d0c13184ad144a))) (q (q (w 0x1d0c00889468417 0x103420880b8843b 0x1d0c15640b9880a 0x171c4f38264845f) (w 0x9562778888846f 0x1d0c23284671209 0x1d0c008894484b3 0x9de24089f884c7)) (q (w 0x2102068c27501a1 0x14d443984a9065e 0x9f619784ae84f3 0xa540e480eb00a5) (w 0x14a141c7430526 0x1d0c40140538e86 0x11e3a18046855b 0xf72161c7430869)))))))) (q (q (q (q (q (q (q (w 0x1d0c49542c78e86 0x463a180108597 0x3a006c7430019 0x1d0c389400f8e86) (w 0xc763a1871c8637 0x278219dc7430e29 0x14cc00643458e86 0x714149434b8a62)) (q (w 0x224c27788b4838b 0xd7430243538902 0xe5e2a585c6872b 0x1c1a0e6c1cd001d) (w 0x1f8a1cdc51d0bd6 0x90412182a50546 0x14a151c28b0512 0x10b421580eb06de))) (q (q (w 0xea6173884a854b 0x28da1e8c5250a45 0x20cc32843d584de 0x17221eec2a10ca6) (w 0x3401e44138baa 0x1a9a20ac335066e 0x129c206443584de 0x17ea21dc46b016e)) (q (w 0x14e44c4446f8c5e 0x2d420644738a6e 0x340088686894f 0x140616c89cc895f) (w 0x141625384690019 0x9f2291c37709b9 0x11ac282427d8a92 0xb640084505894e)))) (q (q (q (w 0x14f44eb456b85ae 0x15ce31582868adb 0xa6c0d781eb03a9 0x36423d41af825e) (w 0x7c60f882f283d7 0x1e6a23dc2430d8d 0x161e45583f107c2 0x127a257c00f095d)) (q (w 0xb8a2c4c1750a42 0x8bc061458f8436 0x137c27e82cb0187 0x14c1b7831a8b3f) (w 0x17761ce84dc8b43 0x11942f5c8810855 0x1f1c4bd87b88be7 0x63c2c746058f7e))) (q (q (w 0x54c258418f82b2 0x6042c74153831e 0x160a0c0c06102b2 0x606263818102ca) (w 0x54c0c085d30b59 0x10c41e28291051a 0x8e41a380610856 0x54e2f980171102)) (q (w 0x1e8a0c0c50d0dd1 0x23bc3db418f8896 0x215444d458f8f7a 0x1e943dc84e90926) (w 0x54a2f9c7bf0f8e 0x112c3d04153800e 0x5dc1cd46138f82 0x189e03888c88737))))) (q (q (q (q (w 0x18ae34e854d0f6d 0x1eda317c5b70dde 0x1f143d781ad0a3a 0x1f0a0d6c2b702e2) (w 0x5bc2c087c50c5e 0x10fc23281ad02b2 0xadc218842b0522 0x14425a84c313ca)) (q (w 0xc1c18a88810472 0x8e20d6c153002e 0x5c0d6862f897e 0x25043db415382a6) (w 0x271c42a854c835b 0x1a0e3db87af0f86 0x10ba353c7c5056e 0x13c07a82e108ca))) (q (q (w 0x5c00983151102 0x54e0a9806300c2 0x1ee224fc487093d 0x1b7c24946ab9122) (w 0x1afc35587be8d7f 0x1afe49c87868d57 0x3d2362c9390f11 0x1ac3c24107820e)) (q (w 0x1b2649c878b0f02 0xb5c00746e98d8a 0x3d421846f185b2 0x4b421746fd8026) (w 0x1bf637e842f826a 0x1a6441585b70f89 0x1c4e480843f092e 0x1b5a341c6830f89)))) (q (q (q (w 0x1f04116850b0542 0x1f1c3d9878b0f76 0x13c37e47158eae 0x1bf600b83151102) (w 0x1c6610f821709bd 0x5dc34c88190fcd 0x1eec3e0877b0df2 0x1c763ab87c70f66)) (q (w 0x1ef43aa82e50f6d 0x12d425c84bd0f8a 0x1a9e4f286a685cb 0x10c42e9828d0b59) (w 0x16040ac816f0986 0xb4c0e588410d4e 0x1efa2e9c135001e 0x1a9e36f87b909d2))) (q (q (w 0x16dc377869d0d55 0x10fc480871d0d57 0x1c7c2c08a0a8e3f 0xb942e984c5097e) (w 0x21040e582d3059a 0x27942158135001e 0xc54440823900a2 0x54c00b82b7060e)) (q (w 0x72c0ac41538dfa 0xd1c17f823882b3 0x174e1c9857085cb 0x1bf61a68393062d) (w 0x8e418b80150d99 0x1cae03587bc8e53 0x1f1c3d987031111 0x1b7c2cd47038f32)))))) (q (q (q (q (q (w 0x1ee43f787be8e77 0x240435587028e87 0x12fc2e085d08d57 0x84c10f86fd0ae2) (w 0x12c23a3c05f0e52 0xf7c2c7475785ca 0xc1c2c7c7c30f46 0x1d7637189908eb3)) (q (w 0x1d8623080070eb1 0xadc18384b10d05 0x86c10f800705ca 0x1d86440842b0ec2) (w 0x1d82044c089020d 0x2204218842b0e8e 0x42450a8314820f 0x17042d685810566))) (q (q (w 0x92c35f42b380be 0x334026810902d2 0x130c238840904b6 0x1fbc3de40898112) (w 0x16dc377869d0f6e 0x1d5c48085ad8f8a 0xb9415b83070112 0x10fc10d821f00c6)) (q (w 0xacc16e8729069e 0x54c21881070856 0x41c2be805f1102 0x1edc44587c28113) (w 0x16dc3768107906a 0x17ca159c43f0f8a 0xc5235fc7b90902 0x10c4008800d0d9a)))) (q (q (q (w 0xb8444087db0d9b 0x2260448881085e 0x1ca62b885850ba1 0x1aae21f84b10d55) (w 0x1aaa2d6c8210b59 0x12d438946ab8e52 0x10fc2d64713897e 0x12e4262871e8b5b)) (q (w 0x7e40ad87130b5a 0xc1c355830f00a6 0x922d6c6fd05ca 0x16c2d686ab8b02) (w 0x10ac079828d01d6 0x85c10982cd0862 0xadc10f821b05a6 0x16b6044888102a6))) (q (q (w 0x87451081770fcd 0x12fc25c84c50032 0x1bd434c881904c6 0x28ac11c868509de) (w 0x1f6c39e8011001a 0x2204217830705a2 0xadc159842a843b 0x1bfa10ec21d1102)) (q (w 0x10c4079858d0072 0x876003821c8b1b 0x87225dc4bb133d 0x2262d6808902a6) (w 0x1e543d1851d11ad 0x24043e287af0f6e 0x2263558088843b 0x117c008800d0e15))))) (q (q (q (q (w 0x1e14225897a8b5b 0x17237fc7830efe 0xb6a385c8ff0602 0x96c069471380c6) (w 0xef44f640cb8196 0x1c2c21540d3801a 0x87c26e470b8fe6 0x1d1e44086cc8e53)) (q (w 0x1ca43a3870f0855 0x1eba3a3c881085e 0x1cae3e287c30e56 0x1d1e0a987470111) (w 0x1d5e10f87c900b5 0x1a2425f84b90aa9 0xf14008823900ba 0x10ac3ab84dd0b86))) (q (q (w 0x54c440842f13da 0x3d2044c7470112 0x163a0a9c10b025a 0x441098571000e) (w 0x17042e1846108ca 0x540a98433026a 0x1d1e4808886885f 0x54c21947578d4e)) (q (w 0x220401580150ec3 0x232436f477b8112 0x86c10f84b10e8e 0x1ec236fc7c30426) (w 0x1d5c3df87430b76 0x131425c87151202 0x10fc15b86df097e 0x12e43ab86be8b77)))) (q (q (q (w 0x44159845f097e 0x10bc3bd81350b76 0xb9444082b7060e 0xe6418b802b0dfa) (w 0x22ac3d1442f8112 0x1b7e35085ef0b77 0x56c2be8715892e 0x12c448085ab03f2)) (q (w 0x4442082170426 0xb0c2e1846108ca 0x169c2b845ab826a 0x1f14413897c8b87) (w 0x6a42c0815b0ece 0x2404109840904b6 0x4d403184710962 0xb7421f821f0436))) (q (q (w 0x84c25885c3098e 0x4d4170821f0436 0x10bc219857d0b56 0x541a7835102a6) (w 0xb9437e802b062e 0x2241cc83071102 0x4b447f843282a7 0x1c3c00841a980c2)) (q (w 0x1ca409a802b002e 0x54c044877b084a 0x84e1e2801082a7 0x1d82170c9390f15) (w 0x1daa217c01506ee 0xf142aa41f583ea 0x422aac42509ba 0x5c217870f026a))))))) (q (q (q (q (q (w 0x170e09889888b57 0x1012394c02b0111 0x3c2d6474788c2 0x16b6167840508be) (w 0xb8c09881350815 0x4d40d447578b5a 0x119429d83c68353 0x1d8616982d50022)) (q (w 0x42159c2b70565 0xacc38c87c90a62 0xbfc37e8761026a 0x28e40a987290602) (w 0x1ebc29587768ef7 0xb343e287b70eaa 0x32c13f80ba8a57 0xb3c0a08581004e))) (q (q (w 0x1d5c1718017002a 0xc040d487610a56 0xd3c37e872905fe 0xc5c26184b506a2) (w 0x54c04484370732 0x72427140278ef6 0x2243bd82c3004e 0x9e394830102a6)) (q (w 0x2ee16984650021 0x1ca40d48a390566 0x22443de40cb82a6 0x1d1c0a0c6df0f6e) (w 0xb342d6814084ff 0x101421382988567 0xb0c15882e3042e 0x32c13f82b30282)))) (q (q (q (w 0xbfc0a983070352 0xc5c1a780270e52 0x84a013c0890732 0x1f241488433026a) (w 0x32e18084e30e32 0x9e0a98729004e 0xc420a0c2cd1345 0x15fc0b54213897e)) (q (w 0xa44146805303f2 0x2ec0a184330216 0x1c7a05dc01705a6 0x3ac08884330282) (w 0x42e15b82c300a6 0x2ec085804d116d 0xc5c25f84c50972 0x9c0448399060e))) (q (q (w 0x32c0d48301002e 0x1ed2013c1530e52 0x1eaa044c7ad0a3a 0x22604485130a1a) (w 0x2ee2ce888b1225 0x1e1a065c4b50471 0x13bc2a687f10eba 0xc1c3e1810b8f6e)) (q (w 0x119436640cb8196 0x26cc2b6888108ce 0x32e01380cb0056 0x189a0a0c2bb0f05) (w 0x10242388063078a 0x13c02880cd025e 0xac18a88810862 0xd3c1a3834d0986))))) (q (q (q (q (w 0x32e51c80cb0472 0x32c097c5810ed1 0x17c2ab86268197 0x71c02c414380c2) (w 0x5ae006826282a7 0x14a0d4c0271365 0x3be07280ef02a6 0x1bea0a9c1cd09bd)) (q (w 0x10c44aa84dd0696 0xc54440804f0856 0x171a065c02b0196 0x1d1c2c742638baa) (w 0xc1c11c82e5069e 0x1b61ef806c84ff 0x1bfa146c7470eb1 0x1f1430286a70a9e))) (q (q (w 0x61c25842b38812 0xac2f541878a96 0x10c406682b285c7 0x2204172804f069e) (w 0xac18383150472 0x32c13f82e3087e 0x25540e6819e84ff 0xc54440805109c6)) (q (w 0x1b2a0cfc6c30056 0x16f435b84df042a 0x246436188eb08ce 0x32c0138412839b) (w 0x151c0e184de8567 0x67c159872a8387 0x98a159c0cb04fe 0x9fc01382590a8e)))) (q (q (q (w 0x12ba159c2b30196 0x28ac510800f1392 0xacc39542e3801a 0x32e065827f033e) (w 0x138a0cfc37509b9 0x32a13fc4dd0432 0x21c01c40cb825e 0xace11d8776810f)) (q (w 0x74a188c46f02c5 0x74e02680e900b6 0x14a0c5c18b04c9 0x70e00680e90386) (w 0xd0a0d4c4670351 0xf4c18f88ab0cba 0xd2e1ba89b68687 0x1f121a6c3751371))) (w 0x22c01c418f831e 0xd46275855c8117 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725355524),(3,249),(4,1153061708514443471),(5,4612172441276031369264),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,106663500726277),(14,145140366901257),(17,1603418372179566597),(18,180),(19,1062977619862528191),(20,948300458099564533265366908932),(21,14832672962),(22,106663500726279),(23,70125372288515545213771929),(27,106663500726289),(28,106663500767378),(29,113261375971486),(30,109414427410578),(31,163418362088262686699541282820),(32,68726725263385),(33,30830375736082308503060484),(35,11275534473),(36,927843789497942074),(37,15089778950057228369924),(41,13691617436),(43,14942214005766452543494),(44,106663500832914),(45,106664373272722),(46,113812473921682),(50,873790697559441448),(51,1035934577795940454),(52,23623090193),(53,69827377897575),(54,486442641664802866),(55,10805821592),(56,97318457409704),(57,25569189956),(59,1053963822665654466),(62,1540282755445907475),(66,127242468005662085500534803),(67,106663500767381),(68,1080992568865448047),(69,106663500800151),(75,1243008891927830546),(78,16107839691),(80,120960977461407),(84,10256632915856673923090),(89,968380583385489559),(92,67103315993896003271114898),(93,208922914275453),(95,139650460450984),(97,8080592741425252483229),(100,60755311598650549368701076),(101,74962108728768922662748346),(102,102265051635863),(103,1148544913472209071),(104,65289927183393321821347976),(105,67405731997299143102152851),(109,15121652085187000624538223610226065412),(110,309519166034514779868944711684),(119,589330793994154389098380648603),(127,968378385771577491),(128,58487938541796725216500634582773710852),(130,1040449724912836774),(131,229265087856874),(133,9150639029329062764612),(134,65289410679062857648423062),(140,210015244001311),(141,1148547112294277310),(144,8389533769),(145,7637866384454172639403),(146,1927017100693637863179502787624964),(151,2072824),(156,193520354975769),(160,1053944575909773375),(161,345768760504175043868592358936387456925855),(166,1342104577746755623),(168,124825206662251983023669283),(169,8781713157804248031390),(172,842269348727128227),(177,1315075283132653602),(180,94569275629730),(181,136353267695774),(182,8191340768108593004690),(183,98967590600869),(192,4685981960860928237641),(194,103371939272191993635856466),(195,1148544911861473449),(197,855784546259722390),(199,139654621479007),(201,819750800968704162),(202,1035923583082487970),(204,119860459299015),(205,11806195463339110604832),(206,2194800032385321308686015562851482927395126465505192361988),(207,1071986469458632911),(212,77077913394053757753925791),(214,1117021365884412015),(215,70730388551099426396192927),(223,1342130966160039973),(225,5172598827662191161713734290989203),(226,855787295844180131),(227,1071986469458256035),(230,77077728922108321519419582),(233,66195846798365096429199515),(235,572025879535640670),(236,121508518387863),(238,11216124833512066236456),(239,77077212341207866380173498),(244,106664708817042),(245,15121510078609214046209153087049875460),(246,130857655943341),(248,435580206647270394557213524506863172894724),(250,76171182108807199683149992),(256,1121500773102297254),(258,104466155413658),(260,631421661544606689548570247354),(261,8560329686730864517286),(265,9187564044324349452482),(270,76775940184558283536269406),(276,1333096279047479334),(279,112162871140533),(283,77380661222659848177696918),(284,13423386818),(290,14499402080404331839506),(296,4612172461068717088823),(298,68726658228297),(300,1148554259388391598),(305,9408974521053518610622),(313,508967238280953929),(315,195721459228708),(316,77077913376038258524807326),(318,9408884439712907468966),(319,129758144315567),(321,8670956115124821655739),(326,5172638445673232096990211478175941),(331,995399983804268701),(337,427415423581759406123752360328824545656836),(338,8670969634721742938284),(342,131404995747998),(345,136351656140851),(352,210015244501023),(353,139103053766828),(354,21103076649220553042591711637287256068),(355,72846340961485183151268008),(356,1720444884026318895),(357,132507057873052),(366,139650796044470),(367,1040435979809480854),(368,1144016572014461054),(369,628949711139081997844359790750),(370,15637995717),(371,193520355237949),(378,1441182670104338464),(379,1540282755446251587),(382,1630365194897940554),(392,188180185631299740482142339076),(393,1035941177416278210),(394,13691822274),(395,13691846853),(397,1085498367852232860),(398,1071985916682657955),(402,12027664488512367419458),(403,495455339551580233),(412,963883583378350274),(413,8892402629444485013660),(414,12396716465226540220488),(417,508963388580765764),(418,130306960498860),(421,1062978719642771663),(422,1062978719441445071),(424,13577366650333441122352),(425,563010433741979690),(446,563009333626552370),(458,145655974592827369775372087065332959723524),(459,1153061707843092655),(461,4685954936513512267817),(466,106397868842560290361507872),(467,210015244394575),(468,14094897809208229158973),(470,562167573919715776909369585446283225726982),(471,2089303612203088261587729672962052),(472,1860056470931521615),(485,1071984270166581417),(487,193520355352649),(488,117572721930475793989894150),(490,855784546662473897),(493,2089303614319446410256819423412228),(494,562984042241654809),(500,2292105426830165765949484571869188),(501,1540282755445858323),(502,968378385838825625),(503,193522570027088),(506,22817726469),(521,9408974521053518479550),(522,8523364145386782736542),(532,8228234256806036603067),(535,71032583252144118314819770),(538,1040435979809628329),(540,16913244378),(541,77077839584549566758051999),(569,1085498917339250839),(573,1860040527677186067),(580,1612349146650714147),(581,231454378844210),(582,229256563671090),(591,1612349146919657510),(595,999917328065290387),(605,616566079247609626062098907298),(632,23891632205),(640,1148536114761744543),(641,1071985916682657967),(642,9408807860375689478291),(657,1071986469458632899),(678,1603407919570575428),(682,5152326321881675633142842877763758),(687,1607854893543809118),(688,1657386792527724585),(693,1148531167764930743),(694,1148557009375183023),(697,14056698240332883968026),(701,237501088940082),(707,186931608207428),(708,13208350698567593484329),(710,338959955884130913937631179519365517476002),(711,9298276037814302457924),(714,495455339551440964),(719,72846562340426815028764842),(720,8892402629446632571036),(721,25502392365),(725,71032546349635577232965806),(733,186933621473348),(735,138553297830061),(737,113262516879511),(745,77380144857966262630260912),(747,14351864145614343290884),(748,68726725369924),(749,14499438098204019703812),(750,1071985918763180234),(751,14647012050793696116740),(752,14794586003383372529668),(753,14942159955973048942596),(754,14794631044877875544068),(755,15089787958356128956422),(756,27985420396),(757,122060556427461),(758,53881573285924),(759,3514709),(760,3547457),(761,628949711139100016636217540676),(763,14315015698961427202052),(764,14499483139698522718212),(765,14610163604140780027908),(766,14794640053176776130566),(767,14942204997467551956996),(768,15495535255487798001684),(769,14351918195407746891782),(771,14610172612439680614406),(772,233103042428978),(773,231453774987314),(774,208915598811195),(775,235302065684530),(777,1144046261109653599),(778,3252501),(782,1080966173539803194),(783,3186971),(784,3219739),(785,2318613),(786,4650225346454036132294147587623336047145959428),(787,42208100647482305233536249587660325032),(788,3514715),(789,15533275531429326856260),(790,8389484612),(791,1121528814004379842),(792,3350821),(793,3449129),(794,3219755),(798,3383643),(799,563009333626593330),(801,3449143),(802,3547447),(803,3383611),(804,3416379),(805,3416411),(806,900826588974825544),(807,572017632728244265),(809,11806479191216354689049),(810,229254751731762),(811,3187015),(813,209463542431794),(815,3514697),(816,3187019),(817,3219787),(819,10441334570166161858626),(826,22884892697),(827,3449173),(828,1040432681274597526),(829,1058467972921188506),(830,3383639),(832,3449175),(833,76776087821563468091785278),(834,1053948976305422442),(835,1144020968852832382),(836,136352462291090),(837,1135013769598091388),(838,873798394140835894),(842,3514721),(843,963876983758012502),(845,3416421),(846,3449189),(847,1085495069049020623),(849,3023207),(851,138554573144173),(852,4685936919366223913033),(853,253),(855,3383659),(856,3416427),(858,3481963),(859,1148547113099509926),(860,59380540784713),(863,76776087785534669999538244),(864,3481969),(865,1062978720179642575),(866,9372080998817211940988),(867,227055728476210),(868,76775645018614514136187005),(869,1071983718733037726),(871,100066833662009),(872,1157557611157856458),(873,1144036915261587631),(874,9372026984762097524950),(875,563012083210747952),(876,1720444882952609847),(878,1711472324556046461),(884,76776087785532469097693352),(885,195720318378052),(888,1148531167496429731),(890,107603031895715890569510980),(891,9408915955558946545750),(892,13135225823437870047300),(894,15638077637),(896,109411956125732189210689610),(897,9372081025208846712958),(898,28253577284),(899,1612358492768493606),(900,13208364209366475923529),(901,70730351792736861527957666),(902,1085498367583789254),(903,1058468521871622306),(905,932350138709885086),(906,1117010361909280804),(907,131403384914083),(908,129758144225455),(909,1053942376752324662),(910,5152356033651507408373378666446916),(912,11806479189566885912624),(913,1540282755714834454),(914,22817685581),(915,4605253625684767295239665535438140985753780228),(917,1144052860462170342),(918,4685954936513512489010),(919,11437260581316103315494),(921,999917878961954969),(922,13577375657532561645641),(923,1751945887061426180),(925,1711499815500619836),(926,927841590474686518),(929,107603696185707707914534980),(930,1085496718383702214),(931,1148538315999994054),(932,128657827389637),(935,23623090205),(940,9298276037814302458053),(942,233104854581307),(954,231453775028274),(996,1071986469458452675),(997,3121509),(999,14462598659850004201478),(1000,1582191371073917402547305542893572),(1001,188022797295638),(1002,986402131136774339),(1005,1148538865957069002),(1006,1148547112361484495),(1007,2271830445472209030955562512285702),(1008,3383607),(1010,1062978719374139562),(1011,1612350796187099174),(1013,196819964190758),(1014,56631157776457),(1016,3481957),(1017,999920078253678739),(1018,1148548761293119647),(1019,3481959),(1020,210030344265807),(1021,1148557009375576286),(1022,1148557009375445199),(1023,7010609527555657932954),(1027,1630371791967707210),(1028,1085496718316355754),(1029,1630365194897940522),(1030,1071985917487964323),(1031,981897982089142466),(1032,195735887355940),(1033,1769969080590188548),(1034,195720318345252),(1035,195719647010852),(1036,3383655),(1037,22817759237),(1038,1540287703517159503),(1040,16644915299),(1041,3137879),(1042,108211478892380371997573199),(1044,1148538315932745878),(1045,3383679),(1046,3416405),(1047,2924885),(1048,102266125508775),(1050,3416445),(1051,1058466323385409690),(1052,25502392379),(1053,1139515171880214682),(1054,1603350194404778020),(1056,113262516822174),(1059,1153061707843354831),(1060,1153061707843297487),(1061,210015244443710),(1062,1148521271623344282),(1063,25569247257),(1064,1153061707239186583),(1067,1720444883556876367),(1068,986392784549527699),(1069,25502392433),(1070,2892117),(1071,1603418372716699653),(1072,1040449724912705686),(1073,423386199232135188),(1074,4685936913318104653894),(1075,4685936913318104604734),(1076,210015244501047),(1078,1148554810352296158),(1079,3137917),(1080,25703719020),(1081,1148550411634417830),(1082,1040449724912951449),(1083,139652339056723),(1084,8781695141206379839646),(1085,1769960285570908164),(1087,1085495069048692899),(1088,1663173),(1089,572025879535648827),(1090,23958888556),(1092,68726725337161),(1093,25502392427),(1094,12618036868861838114889),(1095,193141617416390632146481496068),(1097,208915598762044),(1098,93694961019345754533543961),(1099,1071983719337238694),(1100,196271215042620),(1102,1612358492768493638),(1103,70730351788226115544768659),(1104,1044962120432017571),(1105,1071983718196240547),(1106,22817726484),(1107,1720444884228071518),(1108,193520154107984),(1109,22817726532),(1110,22817759305),(1111,1657386792662171689),(1112,23623090201),(1113,126457461932231),(1114,14056914439506498437162),(1116,1612349146650828835),(1117,3449191),(1120,13208364209366475661353),(1121,1612350796187099206),(1123,68725785460768),(1127,572025879535271996),(1128,1148548761561784510),(1129,208915598811243),(1130,33249260510085932840009798),(1132,210015244632123),(1134,210019539738734),(1135,180327490854982),(1136,13134982599371110883431),(1137,1153061708111864030),(1140,187473981096004),(1141,1153061708111863998),(1142,563012083211141200),(1144,68727060709449),(1147,508963388580839497),(1148,1148520721598955670),(1149,1582161660512826952449269436645382),(1150,9408974521053518610654),(1151,128656686538949),(1152,15705358435),(1153,999917328065355935),(1155,1153061706769293471),(1156,1153061708514156719),(1157,11437247068867953836070),(1158,1396148323836420134),(1159,1396148323769196582),(1160,1085498367583903945),(1161,1053944575775555645),(1162,1058450378654703779),(1163,1720444883825385566),(1164,1148547113099706558),(1165,855787295844130979),(1167,1058450378654703791),(1168,3121495),(1169,1711436585461702716),(1171,1540282755714834502),(1172,72241988691608263229661343),(1175,65289410679062857581273236),(1177,1071983719337287846),(1178,1135019818724262044),(1179,138553297707188),(1180,139650057699387),(1181,130857723322411),(1183,14757800599428658323474),(1188,11806488233050225582105),(1191,1603350193733214249),(1192,855785096552505507),(1193,1071983718196240559),(1194,120960977551519),(1196,2892123),(1198,77682819034727140338393290),(1199,188022797295686),(1200,3121463),(1203,13624737989),(1204,999917328266616985),(1206,208915598368797),(1207,69827377741883),(1208,74962256325246107747139752),(1210,1878059875398467634),(1211,188022327492615),(1212,195720653922377),(1215,117661368910023),(1216,187473309876274),(1217,1715923141182242890),(1218,190221820583962),(1219,1085496718383702182),(1220,113261375897751),(1221,25086834250646370157379588),(1222,100065961246871),(1223,1062978720179380399),(1224,208915598770235),(1225,999917328266371222),(1226,12545227169836170674205),(1228,1441185969377509405),(1229,12617996332616565317663),(1230,12175256455500821782597),(1232,14647025561592578228228),(1234,1148547110146531482),(1235,9482775010346799063275),(1236,1148521271623278762),(1238,22817759252),(1240,1148548761762881719),(1241,1148550411768807614),(1242,8191322751511396016295),(1245,1085497268340744399),(1246,188022595969046),(1247,1148557009375445182),(1248,1720444882751512638),(1249,21103076649220552562976365720838914052),(1250,1153061708312830135),(1251,1720444883825385534),(1255,69521425950597087592202390),(1256,188022595969094),(1257,1540287703517159497),(1258,117658147291287),(1261,188186834760201105790816354310),(1266,1062978718233223331),(1267,131405465313438),(1269,202868284858475),(1270,990912328102273171),(1271,1715905546915610656),(1272,1896075923175522374),(1273,68727060840516),(1274,14462751801482010001480),(1275,25502392397),(1277,986391685037899923),(1279,1058467972988494019),(1280,25502392349),(1282,572025879401291831),(1283,210562785665046),(1284,136903023509662),(1286,25636626463),(1287,27985281092),(1288,1071986469458370723),(1289,68727060750409),(1291,968374537346662553),(1292,1148520721666203814),(1293,27985109060),(1294,1540278906820091974),(1296,1035941175671111782),(1299,70124745022643199228035208),(1300,68727060881476),(1301,1135020367473262716),(1303,8855513644349823500479),(1304,1153061708111470767),(1305,1153061708111732943),(1308,138553365061829),(1309,855787295844196515),(1311,68727060881481),(1316,1441220604195168281)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475392,get4 s2475392 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475392 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e121e9c2bb0ef9 0x166448984eb1072 0x2b44c444378b3a 0x1674150875a815b) (w 0x12be0bb890e88df 0x144e41c886f11b1 0x12963a384a511a1 0x1e043c283430efd)) (q (w 0x28a43d043438efa 0x1b8433b88ab0f3a 0x1d1c2bf876b08de 0x8e4172834f097e) (w 0x20e2237c0cb060e 0x15f4065452b92c2 0x155e25c82388a9f 0x11be065854f08de))) (q (q (w 0x12e4374857f0195 0x32c11c84bf098a 0x64412f446f88de 0x17402c82e28a9f) (w 0x18c36945ad80b6 0x32c2be846e8b7b 0x11be29785a08197 0xb8a0acc159001d)) (q (w 0x1dda0bfc15902fe 0x224c3d842bd857a 0x10fc2d987b70a3a 0x1fc441586e30856) (w 0xa743e284970d32 0x56c0b481550526 0x117c0bf41559202 0xa342c7842b12aa)))) (q (q (q (w 0x131c34489e502ca 0xb9444089ed060e 0x224a0b4c0cb0b02 0x1edc3e1862b0dc2) (w 0xa36149829d02ff 0x1f6c0d4800f0396 0x27b40b4868913ca 0x32c44083070b02)) (q (w 0x8442b841a9804e 0xb8e00781590e2e 0x18c31383c51471 0x27940a185d105c6) (w 0x279402881550b02 0xc1c4f683150d12 0x22642a641438b02 0x130c0d4814282ab))) (q (q (w 0x8e4013888102d2 0xa4a0a1c0cb0dfa 0x6340e581590492 0x7343ac4159801e) (w 0x16041728027094a 0x5a611c8143096a 0x154c14d81570961 0x636030805f01e2)) (q (w 0x163c202845f02b1 0x5a434489e5031a 0x16041838143096a 0x32c013888113da) (w 0x22aa0a1c2e50472 0x1a5c23f84f511d2 0x56603380190d16 0x8e20a1c57f0285))))) (q (q (q (q (w 0x50e0158143069e 0x15420b4c1d10535 0x17242e384650e2e 0x13ac45a8922831b) (w 0xd1c46883388353 0x1b0c01381cd0a7e 0x9263f98688839b 0x10b41c680eb00a5)) (q (w 0x117c10e42e38856 0x50c3b4421d887e 0x125e04485b285cb 0x1b6c34e882b0df2) (w 0xf7c39644a58dc2 0x1eec0aa87c68aa7 0x3cc4d280d282ab 0xa3c27140d388ce))) (q (q (w 0x50c0f4428f8862 0x32c25f896713da 0x9c065891505ca 0x27b42ab85ac8b43) (w 0x32c48a82e50852 0x562214c5a1004e 0x10a40e6846101a6 0x9c0658915060e)) (q (w 0xe3414140d38b42 0x9c2be80d30856 0xa3a069c2e50196 0x34e06980cb1102) (w 0x1942c6839b0d19 0x27b4342868700ce 0x1cd2032c4b30982 0x12e434d864d0d7a)))) (q (q (q (w 0x1a1c27585ad0dea 0xc1c342868b0032 0x16620acc74913da 0x1a9c48085f3094a) (w 0xf041e2845f0962 0x246c14981cb001e 0x10fc183862f02b2 0x16520e6c74912aa)) (q (w 0x171c277831f0a12 0x12cc2e7864d00ce 0x28ec0074067897e 0x25540e6846503d2) (w 0xb8a0e6c74913da 0x15f40e6870b038a 0xb940658143004e 0x1940ac41c581a6))) (q (q (w 0x1bd2032c749087e 0x6439d84eb0f96 0x194230869700ce 0x27b418386850d16) (w 0x24d410940198e92 0x7143a4843101d6 0x34c065814305ca 0x20d439d874280cb)) (q (w 0x16cc37786ed0d3a 0x19448081550112 0xa742ab843f060e 0x19617281c501a6) (w 0x5ba033c5cf1211 0x6340f98239098a 0x3c03385570b0a 0x9c00c806508ca)))))) (q (q (q (q (q (w 0x255414e82e50286 0x32c0e280d30e92 0x662f582e50afa 0x25541a6827f0021) (w 0x8642e9805280cb 0xf142b840678382 0x70414940898772 0x2240f382928197)) (q (w 0x8cc033828c81a7 0xc1c264821d0022 0x2240084143804e 0x8bc14981c103ce) (w 0x160c0a1830f00a6 0x255403280eb004e 0x50e00c83010862 0x12c2069c0d30021))) (q (q (w 0x55629c85710422 0x34e00b80d303a9 0xa4c069820f00cd 0x44038808880cf) (w 0x8bc155839302aa 0x50c25b858300ce 0x3ac4aa82ff004e 0x6418080650862)) (q (w 0x1e5412a87ae80cf 0x34e3e187b70113 0x19a0a1c3df1119 0x157c37540678ba2) (w 0x1f140aac7b70f7a 0x10fc18380670d4e 0x19e00c830100ca 0x8c40fc822f0b05)))) (q (q (q (w 0x34a0acc0530382 0x1c540ad8159061e 0x224a0acc3071202 0x1edc3e187a300e6) (w 0x12c410a8293053a 0x9c183853d02b2 0x2554232801105fe 0x3ac032806708c2)) (q (w 0x1d6400c83010862 0xc04032806708c2 0x552033c12f0032 0x1f143db87bd09d2) (w 0x1d743f886ea82ab 0x1e1c3e187b709de 0xc040328067060e 0xc04215812f0032))) (q (q (w 0x240424940198032 0x125c377869d0d4e 0xc1c25d871d060e 0x62032c2ff002e) (w 0x6043be4019800e 0x24e43af87650ece 0x42033c6a705c2 0x19a0acc45f08c6)) (q (w 0x80436440678afe 0x19403384b9032a 0x19618386bf002e 0x62033c57f0dd1) (w 0x19dc2dd416f8056 0x10fc3e285b30dde 0x14240ac801108ce 0xc1c3e4834b04fe))))) (q (q (q (q (w 0x5660b78019084a 0x12d43e182950215 0x109c0138307062e 0xe6421e811102b2) (w 0x11840aa410b8032 0x10fc183810b0b1e 0x1ffa085c12f02b2 0x12bc3b741558562)) (q (w 0x5663be87510f1e 0x641cc84bf062d 0xa5c032416f8216 0x13436a855503aa) (w 0x10f400b84c50972 0x9c2de8315062e 0x42c00c843f0732 0x196085857d02de))) (q (q (w 0xa5421b88ab0f49 0x1a843f885ef0dc6 0x9fc48086a70926 0xc5c18a84b90022) (w 0xe64183843d0222 0x5bc00c8427084a 0x119c23280270216 0x196085857d00ca)) (q (w 0x640c0c399062d 0x10f40888294831b 0x7140aa82c2838b 0x5542be806682ab) (w 0x131425c84091312 0x118c0c6834f068e 0x5bc032846108be 0x642138399004e)))) (q (q (q (w 0xe420540198216 0x5dc24f4027807a 0x1d4c3ce879f0ee2 0x6600c8a3880cb) (w 0x6600c857d025e 0x19e00880f10865 0x42e3d7889d0f6d 0x7520aac5df0c6d)) (q (w 0x8bc14a8299042e 0x16fa0b7c433071e 0xdc4008418d80a2 0x7362948602838b) (w 0x7a60088989139d 0x10320f9c5330a05 0x1c640f942019166 0x1034057841883e7))) (q (q (w 0x3c421988b3080a 0x8464dd81f303d2 0x10cc088838f0879 0x84e07987f3052a) (w 0x10ac075836b00a5 0xca4182421d885a 0x3cc0b787f28463 0x8ce43885b482df)) (q (w 0x1f1211cc4650011 0xd24203427f857a 0x20d4445428d881a 0x1354279814c851f) (w 0x9140008363099e 0x124a0a6c6630c6a 0x1282122c30d09ee 0xe0018173064a))))))) (q (q (q (q (q (q (w 0xa920b9ca011385 0xcc25042978586 0x7240294033806a 0xac61178282806b) (w 0x5d60ba85290fd5 0x11443e78a010bf1 0xcf423e42bd889e 0xb8e12285f885c3)) (q (w 0x189c2b8820f09c1 0xbfe335833c85cb 0x1272162c96d0589 0xddc118430f8746) (w 0x253c3e585a28463 0x13dc4428244862b 0x10f40e38248862f 0x1f3c2fc80f900a6))) (q (q (w 0x1cc438885090a52 0x5d415e41c78e82 0x1bbc37688bb106a 0x71c46e4249862a) (w 0x25a43a541c78562 0x17c425789490eee 0x20e437086e70c86 0xc5c12481c70f0e)) (q (w 0x63c22784510462 0x11fc3a087310e22 0x10fc3e183150032 0x27940798688838f) (w 0x13840d882888493 0x144c36d85090c8e 0x1e1c15d82a11072 0x8c421980d50492)))) (q (q (q (w 0x10fc0e3836f031e 0x11e200cc7c30032 0x71e3e7833d0276 0x1ddc16782cd02d5) (w 0x71c1cf85270c9e 0x280402585f90ce2 0x22ec41a869502ea 0x16dc37786ed0de6)) (q (w 0x1d043988711056e 0xb962e882e48493 0x1bb407888350db9 0x14c429985b302d6) (w 0xdbc1ec82e50a12 0xc5c12482b100a2 0xc5423f833f0ab2 0x1e1a124c7550f86))) (q (q (w 0x6412482e592de 0x1ebc26487c30eaa 0x92615f81728033 0x1f3c19e811908f1) (w 0x118c0e7800c8233 0x3cc10988370536 0x6600c8582863f 0xd1e18e85230d11)) (q (w 0x1624244814d0f9d 0x22ec30586b10e0e 0x271c18686ef0dda 0x11fc3a087310d06) (w 0x5363d787b70a3a 0x1acc154869d05c5 0xb8e27784d106a6 0x12240a789750d49))))) (q (q (q (q (w 0x1f3c31a82e3037a 0x11741ef814d057e 0x1d04398871108b6 0x193c3e1831508fe) (w 0x5363d787b70a3a 0x4fc13680950181 0x16244e3874b024a 0x27c05883170216)) (q (w 0xa3430d86a50dda 0xa040a687a3051e 0x11fc3a087110836 0x1ddc3e18315087e) (w 0x1ebc3db851d0c9e 0x1ebc28e88830f0e 0x13243e187b709de 0x14740eb40c18eaa))) (q (q (w 0x304085c7af0f6e 0x4bc3e180190183 0x496458874a8033 0x1f3a0a6c66d038d) (w 0x1b842fc88bb02ea 0x11442cc8317062a 0x1d043988711089e 0xb8e07c84e708fe)) (q (w 0x19b40ba88570231 0x17e445d882b0d2a 0xc5437086db0dca 0x1c4419f8599062e) (w 0x139c23f87410e62 0x1d543e182e301f2 0x156416584c90f5e 0x4bc3e180c10032)))) (q (q (q (w 0x7240b381f88033 0x14a060c2ab046a 0x3ac21940c38186 0xdbc08780528233) (w 0x59e1b789e4821f 0x54a0bac37703d9 0x7e64dd800f0a66 0xa142fe80fd127d)) (q (w 0x1fac2d885290516 0xf944c581470292 0x1741bd40fd8af2 0x17dc0e685b4846b) (w 0x113c228896d058a 0x30627f80c0839b 0x130c21f8211031d 0x139c44442118032))) (q (q (w 0x130c3ca87af0422 0x3f2108c7c30032 0x16c41d982a3023e 0xf8c0a381490fd6) (w 0x3f640b83f11316 0x1a7433b88bb0c92 0xc2c23f86ef0dda 0x22ec32380fc828f)) (q (w 0x1b8436d869d0cee 0x222427c8147039a 0x106c185847f062e 0x1d043988711032e) (w 0x6426187950f5e 0x3f610887870f86 0x1ebc3db82550f85 0x64261879501fa)))))) (q (q (q (q (q (w 0x16dc294817281fb 0x1d0439887110b66 0x4fc13d874a828f 0xfe414e808f0496) (w 0x1bcc34a859d08ee 0x124c0ad81e3028e 0x20b441a8817048a 0x11fc354830b0d36)) (q (w 0x1e8a0a3c4c30f2a 0x13f41a38143063e 0x16dc28482b70562 0x51c33f86ed0b66) (w 0xb943e184c30f2a 0x643d787690f86 0x42c3e1401981fa 0x6609780fd0032))) (q (q (w 0xa5207ec3d3138d 0x643e2410b842e 0x71c22680028033 0x67432b85d70cda) (w 0xe23f85f70bf2 0x180c336813b05c1 0x59a0a3c5f70bf2 0x11ec2eb415b89fa)) (q (w 0x1e920b3c5f70e6e 0x1caa0b9c7a100d6 0x663b485810032 0x145c3f581ff0ab9) (w 0xe20cec7f70d82 0x11842e241c78156 0x3d60e980f4839b 0x74e169831d00b5)))) (q (q (q (w 0x4b4219828d0401 0x28aa0f1c4610262 0x17144d9853d05b2 0x78c0f441ff8472) (w 0x73411c89b30a7a 0x14f42e1420188c2 0x73414682391366 0x1fcc0c6816e8423)) (q (w 0x262419680b90026 0x1fd4468828d05a6 0x11343a7424b9362 0x1184108820084f7) (w 0x84616889b28403 0x264414284e71275 0xa2e15088350c92 0xb5c151c23902d5))) (q (q (w 0x12bc3bb42ab85b2 0x3ec0a48166858b 0x15e41f18287050a 0x22241f883f909f2) (w 0x191c33b830b102e 0x1b8434e82450db6 0x66a0b3c47f0b3a 0x162413b8147027a)) (q (w 0x5ac1cf819f0f6e 0x253c3bb82d905ae 0x1e542618755095e 0x1c442ac82b702ce) (w 0x22ec32187410e62 0x1b9c2f886e50d2a 0x1674370869d048a 0x1f0c23f87870542))))) (q (q (q (q (w 0x11d20a3c5630aca 0x66e19e89b3087e 0x1ec12085db0cda 0xc2c18486c7104a) (w 0x1e8c45583df114a 0x15642b1814711a2 0x19dc36d87310e22 0x1b9434a88bb0d02)) (q (w 0x1674370869d048a 0x1f0c23f87870542 0x19b4155819a828f 0x90411d85db0eee) (w 0xc24363882500f6 0x22ac1ef88a50616 0x9140a382010f46 0x19dc34088bb0d2a))) (q (q (w 0x1b8436d86e50d3a 0x1c442ac80190b3a 0xa843d7847f0e62 0x26ea0a3c7870f86) (w 0x13ec38c419b8596 0x51e0978146833f 0x92c00189950f45 0x95c129876900fe)) (q (w 0xc2413481770b12 0x9dc2a6875502c2 0x1a542f884c3048a 0x19dc31986431176) (w 0x1b9437387950d3a 0x13bc44588890dc2 0x15642b289bb0f6e 0x11fc3a087310e22)))) (q (q (q (w 0x8443bb87c30f5e 0x5ac29d839f056e 0x640a382d305aa 0xb4c16a816b0472) (w 0x1b82001c019028e 0xc4d9417793e2 0x159448440038032 0x5743aa41f383e6)) (q (w 0x1a7426183af04ee 0x1b843ca807f022e 0x1f4c1fe847706fa 0x1c441ef888b0fda) (w 0x13bc3d1847f0e82 0x1ebc14786910cfe 0x7ec230843f0f86 0xc12c81f30f6e))) (q (q (w 0xa8a001c019028e 0x17342e482d305aa 0x576169856c822f 0x51c001811704b2) (w 0xe3c21940038032 0xb541098058822f 0x7ce16287ae828f 0x1752108c39d0855)) (q (w 0xdbc2ee424b8006 0x1674150861c84af 0x171400c428f8b32 0xdd40f6424b8496) (w 0xa8e243870083db 0x822155c2d90825 0x54c07a42098786 0x28426f836f0386)))))))) (q (q (q (q (q (q (q (w 0x257421689ff0fba 0x17142e585a70b4a 0xb5c2e540a18032 0x54e030871281eb) (w 0x70e11385170dad 0x552162c7750f45 0x5240df82fb0106 0xae414382850c16)) (q (w 0x1cc438887770476 0x264415c85728107 0x92a0aac23b0542 0x18c40b140a18142) (w 0xe141d0899d0cd2 0x6ec41e855b0546 0x8ac34e86c10d6a 0x1b84371817f0352))) (q (q (w 0x1f0c4c882a10dae 0x13a43d7850b08fe 0x1abc35d41638f6e 0x4bc0b1417f8aba) (w 0x131c0cb80a102c7 0xc3c3841b0f7a 0x124c15580828143 0x70c34e8647107a)) (q (w 0x264415086e10db6 0x1e1c3de87c309ea 0x13343d7847f0006 0x642a3854502d6) (w 0x58a041c12f0142 0x1ef43c384c7032e 0x20e00180830836 0x28621581d90865)))) (q (q (q (w 0x1b20b1c209145d 0x1dcc277830b0476 0x5aa036c79d0f1e 0x58c2e441a98ffa) (w 0x1c240ac41638b8a 0x18242bd87f70c8a 0x283c352415987be 0x1e9403286f70616)) (q (w 0x1ec2032c5090f1a 0x24043c087ab00da 0x1dbc38d832680db 0x1ae20dfc23b0ef2) (w 0x1e0c3c4877d09de 0x24040ac8579037e 0x196284806500da 0xb401b801b02cd))) (q (q (w 0x12400682a10c9a 0xb64378856b1442 0x130425f806503fe 0x172415b82390402) (w 0x20c2e785c50a7a 0x101445980a0801b 0x13bc442854c8037 0x5040b3402d8616)) (q (w 0xb43c1873f1226 0xb407e8790805b 0x22ec415885f0066 0x2ec37086db0d3a) (w 0x3425f87031202 0x15fc362402d8106 0x20c00684c1005a 0x13bc18585d8801b))))) (q (q (q (q (w 0x343d5878f0f62 0x101a006c083097e 0x15fc05f401b8036 0x20c006886d0982) (w 0xb62bf8082801b 0x184c3f640378ec6 0x16bc0b9806b0f26 0xc2c039828e8093)) (q (w 0x28fc3c640658f26 0xc2c1a1406d8f42 0x23dc3cb40738efa 0x2ee3d283df0f7e) (w 0x2fe45786a31181 0x78c519821f03d1 0x16442e481630b8a 0x16440b140fd8036))) (q (q (w 0x1ba20a0c0830036 0x1e9a0acc02d001a 0x1243e087991426 0xe7428340498176) (w 0x162c00d804882c7 0x340418159098a 0x1b8434e88e08093 0x1df20acc4f51322)) (q (w 0x19427a81591112 0x1f3a036c0bb00da 0x176c41289db04f6 0x90c120874d0e72) (w 0xcc34083df0c16 0x1d7c0ce88bb08fe 0x20f424982450612 0x1b9434e86950046)))) (q (q (q (w 0x13144c886e10dc6 0x1d9c3ad84f508fe 0xce036876b0047 0x28c451982d903d1) (w 0x50400d85910b92 0xb5c4a8401b8106 0x21444c480270b26 0x2dc202832d0652)) (q (w 0x6c146840f016a 0xb400680330106 0x1e8200dc0490106 0x564039402780ca) (w 0x2ec016800d004e 0x8c0414027801a 0xb400680270ed6 0x9e07e80828047))) (q (q (w 0x8c01384c503e9 0x3404180490036 0x22ba006c037005a 0x26041f8401b89d2) (w 0x15f400640238616 0x11fc011400d8106 0x9e337833c8047 0xb611d826b1129)) (q (w 0x9ca019c1530b95 0x112c48b403789d2 0x14840be849e8093 0xafc29485b880cb) (w 0x1ce09d847680db 0x7dc1a24083889a 0x3f6180880e8177 0x48a0a0c3831339)))))) (q (q (q (q (q (w 0x10bc4ff412380c6 0x5ce2a381d282b3 0x77a0dfc4b504f1 0x17c0d741d388c2) (w 0x86010898a835f 0x4020ecc32310c9 0x7c312406980d2 0x1c641c88198803f)) (q (w 0x12c4365821709ca 0x21242e2846b1082 0x40629f81cd11d6 0x6ba0efc3e10845) (w 0xf8400f41af826a 0xde2858036803f 0x15b20f1c86f0db1 0x213c41c419f833e))) (q (q (w 0x4fc308809683d3 0x9043a784770bae 0x22944bb82f70486 0x182c34a83f51156) (w 0x1b8437286770d02 0x25a0fac3df1072 0xcf423e813f027a 0x19b43e786170386)) (q (w 0xc2c18485db0bc2 0x1c9445282430482 0x19dc16286951156 0x112422686e10dca) (w 0x1f0c15081f51072 0x1cc43a087110b02 0x1e8c1ef87690f5e 0x1ebc23f80070f0e)))) (q (q (q (w 0x13bc3b241f7800e 0xdd408c819a83ff 0xadc284831c8233 0x58a0cdc5b70b66) (w 0xa442704201831a 0x1f6c219818d02c6 0x119408d83750a8a 0x5cc1bb84e482c7)) (q (w 0x19a0b9c547039e 0x119c0a3806786ee 0x51e078816900be 0x5ce0b980f31349) (w 0x15720a3c2d5028d 0xb542e44227844e 0x1a541f7423988ce 0x81610281d4848b))) (q (q (w 0xec4c488f90e79 0x92e12b80528077 0x95e29981cf0b3d 0x8ba139c3df10c5) (w 0x3c078829902b6 0x74412b859f0a62 0x95e11f85de82b7 0xfc411f823d1341)) (q (w 0x245a13cc6770c16 0x1dc216427b940e 0x8432a40778866 0x13a44058815036e) (w 0x15fc3b640218d62 0x101c11881c6851f 0x42c14c42ab9472 0xf401c840c8217))))) (q (q (q (q (w 0x13c02685068073 0x17c0308066807b 0x84c0b4805880cf 0x16a0b4c06701e2) (w 0x1fcc0e581c1043a 0x79c0f782928383 0x6c411041cb80e2 0x84e24384d083df)) (q (w 0x87625583c30959 0x8861df83bb0951 0xb1625689e70951 0x18c03081c50855) (w 0x44007803885c3 0xe619987d4801f 0xb1442082ad0955 0x45e08b889e855b))) (q (q (w 0xb8e1df83bb1145 0x1fca172c04f1269 0x137a08bc0f3022e 0xa6a17bc1c909fe) (w 0x24dc14a4205840a 0xf041e284a885f7 0xc7602f82048603 0x33a18fc2c3126d)) (q (w 0xcac254432785a6 0xc72199c54b00b6 0x139218ec0f105aa 0x150c1e5433d8a86) (w 0xd1623288468687 0x54c16d8841144d 0xd264ea8264868f 0x5b40e282e30469)))) (q (q (q (w 0xce2a48032838b 0xdec03b804f0199 0x13bc3e140a18142 0x15240b540cd8f6e) (w 0x4601c8010846b 0x175201cc54b11f9 0x23aa171c5c90a6a 0xd2e19e86d1042e)) (q (w 0x854475856509bd 0xddc19c86b71082 0x7121a5c53f0696 0x18c19b8033094e) (w 0x9943bb403388c2 0x27e04f817107b6 0xdbc07282cb01dd 0x3be4ff842b085a))) (q (q (w 0x11d20a3c14702d5 0xb4420941c5870a 0x7060e089a8869b 0x1da065c2d30195) (w 0x5b21a7c3bb0606 0x16621b5c06106ea 0x1ebc27a847f02ee 0x62e16b818a82ef)) (q (w 0xa1bdc19110e5 0xb542e54003896a 0xe3e1a78432871b 0x246213ec18904f9) (w 0xe4e02f8063055a 0x1f9a0f7c22303dd 0x19fc35287d3013e 0xc8419187410e22))))))) (q (q (q (q (q (q (w 0x142c1ef848711aa 0x171c2c085d4813f 0x1f0a1ccc54b05a6 0x10fc0fa839b8b02) (w 0x1e1c3db84810f46 0xe6623087690732 0x27c41a888b0735 0x1ef43db81f705a6)) (q (w 0x10fc3d784610f46 0xe6600383990ed2 0xe6e169856d0b05 0x33418585d90f6d) (w 0x16041cec7950f86 0xe444f643b38ed2 0x8bc1ec856f0176 0x3cc42c8295041e))) (q (q (w 0x7d2107c53d05a6 0x1e8c3e187870902 0x21fc199820f0f6e 0x1da42c083b30006) (w 0x83e2308399087e 0x83c0fb839b0731 0xa9c034433388c2 0x20d4349859d0106)) (q (w 0x1f0c0a1867f0d02 0x1cc43d187af0f2a 0x11840fd843f0e22 0x1a61998581041e) (w 0x11d404183230fbd 0x1a0434a872512be 0x222c37086e50cee 0x1e8c3d787c307be)))) (q (q (q (w 0x57439887410f6e 0xe642ac81fb087e 0x1a419f8461041e 0x1c230820f03ee) (w 0x234c41a809e80d3 0x1edc3e187a30f7a 0x50e2d284de813f 0x61c0b8872f0ea9)) (q (w 0xff415c83190d6e 0x19f43f087a30eee 0xa84490859a82bb 0x1e1c3e183df07fa) (w 0x1adc27383190f46 0x1754475821b0e32 0x11840b9843f025e 0xd2c255418780d2))) (q (q (w 0x1b6c0ae837b0322 0x1e1c3e183df1072 0x10fc0c3819f0f46 0x151c0b9846708ca) (w 0x11840fb846100d2 0x1a6003806902e6 0x962018c03111f5 0x5b2034c00700d2)) (q (w 0x57600a84b10606 0xb0a0c3c0c90ea9 0x1fea065c1c10196 0xabc065419f8a7a) (w 0xd2a065c0690ed2 0x17c031839310e6 0x9420e0c0cf0436 0x1ddc06683df0902))))) (q (q (q (q (w 0x7043c387b70f86 0x33c01c832705ae 0xe609783fb00d2 0xa8a0e0c44d1335) (w 0x179c35a86690282 0x13ac224844d0dc6 0x1ef404f858f11a6 0x1edc3a0873107f6)) (q (w 0xebc50e409f8f86 0x1a0413c81c10c0e 0x18fc370823f047a 0x1cc438880cd1116) (w 0x1edc24383df0e82 0x3d43bb81c18f86 0x5cc169809f0a7a 0x4bc01c87af03ee))) (q (q (w 0x7ec034841b07f6 0x27e19480b88073 0x50e2e282170285 0x18c050818b00b5) (w 0xe4c2b2871882e7 0x20a40ae80a0841f 0x33c2a583310436 0x237a10bc05f00c6)) (q (w 0x1a84414865f0632 0x1e540ae89790142 0x33c2a582170436 0x33e3db805f00c6) (w 0x8204fc015013d 0x1a6c322825302f6 0x1d2c35286ad04d6 0x101c18c84111186)))) (q (q (q (w 0x1e5404f80a11052 0x1ebc2858037017e 0x18c24084e9019e 0x8ec3de873100be) (w 0x1e1c3db87770572 0x1a40cf80390f46 0x50c46840218196 0xe43d180210a8e)) (q (w 0xf543b4402180d2 0x2c420c8357008e 0x23fc1818829080a 0x3fc0b68173013a) (w 0x151c2a589e7001a 0x18c01080f505ae 0x67c01c87a300be 0x1752010c0cb00d2))) (q (q (w 0x2762e485cb0a7a 0x31406383470ea9 0x20a4202800d03e6 0x18c03b834f02ba) (w 0x1e1c10d821f00be 0x7e2050c43305a6 0x11415583590ace 0x1d540b387950822)) (q (w 0xac00687af03e6 0x10b40508159041e 0xa1c52480d50e96 0x1c4402f87770476) (w 0x171415b87410e62 0xa8410f88fd0f46 0x1b6c32386e10c86 0x1e1c41c86e70be2)))))) (q (q (q (q (q (w 0x1a401c809d05a6 0x27416b80210f86 0x86003802100d2 0x4201cc30b0f29) (w 0x10aa04ec2e10302 0x12c41dd80a18b4e 0x171404e805d0306 0x2fe224895e813b)) (q (w 0x316392882f09e1 0x31e11584ed0ab9 0x5aa05fc323017d 0x6a2065c551071a) (w 0x7c2067c5cd0472 0x26fc2a840f59332 0x8d207fc9b105a2 0x1a42e280210472))) (q (q (w 0xa520a1c12f0baa 0x1da0aec0f105aa 0x59e18e80f1002e 0x134a0b6c2e30b95) (w 0x1c940a085fb036a 0x199430388ab132a 0x1b8c13c86770d6a 0x33444584810dc2)) (q (w 0xf7c3a087310e22 0xba0b9c7c30f6e 0xc1c01c831907ae 0x93c25b88ab0802) (w 0x1b1c3a587550cee 0x9ac13486e10db6 0xe7c0b9888b0902 0xb4416a877702d6)))) (q (q (q (w 0x1edc1ef841b0286 0x1a44041867f0ca2 0x1e8c3e18021020e 0x1a4097816d056e) (w 0x1e40dd803e805f 0xa1c142848b01f6 0x1c443bb802d0476 0xe201fc7a30e62)) (q (w 0x152447e82d9037e 0x22ac01f82d902d6 0x1b6c33b8647114a 0x1e1c15088390dc2) (w 0x1edc0b682b7005e 0x1e8c08386410f86 0xbe0348021025e 0x1ad428480cd0425))) (q (q (w 0x6c444986e30b96 0xb540ae829b053a 0x84034816b01e2 0x201a01fc7c30f6e) (w 0x1ad445586650282 0x1b84371867704f2 0x1c440e0888b0a42 0x121c3e183df0e62)) (q (w 0x1ebc05f841b0f6e 0x4bc3d181070cfe 0x14ec01f40bf805e 0x26c416885c90baa) (w 0x1ebc0fb80bf0eee 0xbe0978069005e 0xa5c2d481c909c1 0x15142e283750fb6))))) (q (q (q (q (w 0x46c0b4803a807f 0x92a01dc24d05a2 0x1f6c219818d01d6 0xe3205fc54506ea) (w 0xfc0b582d51252 0xfc05f8146807f 0x2fe017802100d2 0x246429f82d90d95)) (q (w 0x41e0ab819281f7 0x159419c84df0d6e 0x50629f84b5096e 0x50e2e589a70b91) (w 0x7b436888310955 0x61a0aec3751012 0x22941338269011e 0xce43a586771216))) (q (q (w 0x12a401686e102e2 0x50432088390956 0x4bc3e185d50516 0x4c409387770476) (w 0x1e8c010816b01f6 0xadc29f85c50f0e 0x1a40fb891902b2 0x141a016c02f017e)) (q (w 0x7b40ae8211025e 0x171401683750d86 0xbc05f81f70a7e 0x59c007402d80d2) (w 0xb40108069022e 0xbe2d3842c801f 0x4c4096838f1051 0x45e0578992817f)))) (q (q (q (w 0x2ac208809d12e1 0x20a42a487fd00c2 0x28204ec337080a 0xefc0e640a1877e) (w 0x26343f984330b4e 0x54c46840ab8172 0xc7c4fd41278412 0x1fcc0c681d502de)) (q (w 0x4b6010806900ba 0x17520a0c2cb0fc9 0x3c403b41598a76 0x1de19b833502d6) (w 0x32c01b832d0f29 0x1edc24080770f5e 0x1da2065c7bd007e 0x57616a80f11076))) (q (q (w 0xd1404e898d005d 0x1044055402f82d6 0xbc3d780370f2a 0x20a4202815d02d6) (w 0x1edc24087bd0196 0x8403480cf007e 0xcb4069402f805a 0x2e41ce403780ee)) (q (w 0x28e4008812d0026 0xbc007803700c2 0x460348021005a 0x27c05c80130259) (w 0x443d788890f2a 0x3340078061006e 0x1f0c016802100d2 0x5043444011805e))))))))) (q (q (q (q (q (q (q (q (w 0x203407580f30522 0xdd441b811b02c6 0x8400881470a8a 0x1402008c02f005a) (w 0x26c40b580ff0876 0x17244d8803f0142 0xec007402f85a2 0x84008802d005e)) (q (w 0x1724017815900d2 0x1a400882d11362 0x5b2007c02d0042 0x840b580bf025e) (w 0x1f7a008c02d00d2 0x14c23e837f0742 0x1d2c0c680e5027e 0xd6c08b842b0866))) (q (q (w 0xd4c40387950372 0x1cc4016806904aa 0x1ad415081150e82 0x20e437286950dc6) (w 0x4bc3e1800f0f0e 0x443d785510ab2 0x5ac05f88d10a12 0x1edc016802100d2)) (q (w 0xcb419b80888023 0x443db812f0f86 0x184019402f805a 0x3c01781d306ce) (w 0x6aa019c02d0022 0x9b4111875502ca 0x17c409f865305e2 0x1b9c344874b0ed2)))) (q (q (q (w 0x1414058825b04ba 0x3409388390542 0x20a40e983710066 0x82446882b7005e) (w 0xb401080690022 0x4bc3e1800f0f0e 0x3843118096801b 0x3e401c83f900f2)) (q (w 0x191c23780bd050e 0x1b6c0c684190cee 0x3bc203823b0dc2 0x4c43bb88390542) (w 0x1b2c07d85d5022a 0x40419b8331056e 0x1a420d89190a7e 0x3c3c3802d0042))) (q (q (w 0x46006812f0f86 0x23f428481770f79 0xc6409787c300d2 0x29243a5402f8022) (w 0xc4c37381170be2 0x3bc0a185ab1072 0x1a43bb802f0a5e 0x1f0c0078787005a)) (q (w 0x5ac008800d025e 0x14bc01740118042 0xb400682d911a2 0x46008802102d6) (w 0x3a421e821109b9 0xdd441b87dd06d6 0x4c40a1402f8a8a 0xbc0b580111052))))) (q (q (q (q (w 0x4bc0068021001e 0x36003802d00d2 0x1d2a007c3030671 0x8f4021401184d6) (w 0xf841ef879a8043 0x62017c3f3005b 0x342384019801a 0x34016403388da)) (q (w 0x208c4af402d90ee 0x19fa01bc44b1096 0xeac1b2403b9436 0x403c81df130a) (w 0x25c03d848c8003 0x40c1c485e50c2e 0x16742cc83f103ca 0xfe41a882d07c2))) (q (q (w 0x1861af851f099d 0x218448880af08e5 0xc2400f85b280d3 0x1de04a83f2803f) (w 0x107a03dca0902d5 0x21741f9408987ce 0x171c1e285c8813b 0xb6403d40a182a6)) (q (w 0x16cc10685b68157 0x11ac234807a8173 0x344094810c817f 0x32e02287330162) (w 0x1ea067c63d0db5 0x34616b82d904fa 0xfb2069c3e106f9 0x12dc0c940e584e2)))) (q (q (q (w 0x3ee197870c81df 0x13f42b7838b09b9 0x135c25440ff8a5a 0x17402d807a8207) (w 0x14343de405980b2 0x17609a890280b7 0x103420383310831 0x45622281e2821b)) (q (w 0x40e1c881990205 0x1e1a08dc3010589 0x49e3e187c50a26 0x162096c9830b31) (w 0x1ea097c9ff0fe6 0x21242e4839708d6 0xb54169807a8283 0x50642481410287))) (q (q (w 0x11d406f83a10ccd 0x150449941478106 0x1454187855a82a7 0x14c4299807a82b3) (w 0xf04099807a82bb 0x58e1e280328267 0x15ba04dc09b00b1 0x4d4019407180e2)) (q (w 0x28c4483807a82cb 0x14ec4d841679466 0x236046805882d7 0x28438783c11145) (w 0x14fc47181350066 0xd7c1ca40a191d6 0x4160c1810482db 0x1ea004c4690011)))))) (q (q (q (q (q (w 0x4d4156416f85aa 0x1ec2a0887882e7 0x3a6074805882ef 0x102a0bbc34302ed) (w 0x3da0bdc32d0822 0x5407b40138026 0x1d603a8058802b 0x162079c0f300b1)) (q (w 0x2d402c40998132 0x3b60768058816b 0x137202cc0e700b1 0x14b418d40e78a7e) (w 0x60629f887881ef 0x562030c48700c1 0x1ac014415988fe 0x9d420880ca8053))) (q (q (w 0x20b401f89ac80d7 0x32e2288138807f 0xd920c1c0070f0d 0x107400080df00aa) (w 0x22b2000c3e1083e 0x59202ac6e10cee 0x40405040df877a 0x40618c89d08143)) (q (w 0x97a0b2c4590581 0xe1c44741878416 0x520cfc47508ee 0x4a00ac08b0256) (w 0x33200ac0150256 0x2bc08d41a9800e 0x1ea057c409080a 0x3320d5c46308be)))) (q (q (q (w 0x15fc0ff41b18b2e 0x27bc2ce41b18362 0x5be0b785c8836b 0x181a021c0430805) (w 0x257a0ddc45308ae 0x34421a403b8076 0xb3c166807a81a3 0xde20e0c293037f)) (q (w 0x73626f84e3077e 0x27cc1fb80791025 0xe0c184836483a7 0x4743e7866303a6) (w 0x16cc2db80b90a32 0x1b6c41586e10cee 0x47620f84f50b32 0x2b62a780ad04c1))) (q (q (w 0x74e24282410d8d 0x62039c44700e5 0x10441aa83590662 0xf3422184748033) (w 0x7b64c7807a83c7 0x1f420b9c30102e5 0x2320f8c7310e22 0xe9423b41f7816a)) (q (w 0x7fe003874083f3 0x62421a84bd0415 0x164029420984de 0x82e334836480b3) (w 0x3b4071836d00a5 0x232071c1d10392 0x8f412b40e981d2 0x83e0038730841b))))) (q (q (q (q (w 0x171c2e28719017d 0xcc420880ae8423 0x229c08e40af897a 0x166436d882b0c7a) (w 0x83c1f084f5025a 0x1044202411d83fe 0x5de25e8176842f 0x92210fc2b30f0d)) (q (w 0x107427c86290dca 0xc8418b8365025a 0x7fc107847f08aa 0xec00f867e8447) (w 0x19a4111827312be 0x245c05c81650bce 0x83c0ec84550b6e 0x7fc2fb401f83fe))) (q (q (w 0x5960ff85f88077 0x12a111c1ff0bf5 0x7fc2ff404b83fe 0x8d60ff85e48457) (w 0x15e10781ff00ad 0x8e60ff820f0c05 0x92610781ff0c0d 0x93e10781ff0f9d)) (q (w 0x177a128c20f0bad 0x7fc06d4253841e 0x83c2ed40db841e 0x96610785e084af) (w 0x178a002c20f0009 0x83c43d425b841e 0x83c0ff872684bb 0x83c0ff83ac84bf)))) (q (q (q (w 0x7fc10780dc84d7 0xa60ff802881bb 0x9ce10781ff07a1 0x7ae10781ff03d5) (w 0x9d60ff820f0579 0x53610781ff0299 0x9f610781ff07d1 0xc213cc20f04f1)) (q (w 0x83c07a403183fe 0xa2e0ff831081eb 0x5b60ff820f02d9 0x67e10781ff033d) (w 0x6ea01fc1ff007d 0x7c20ddc20f03fe 0x83c10641f183fe 0x12e025820a83ff))) (q (q (w 0x63c220800d0f51 0x87c363418f8f46 0x83628b82268417 0x166202dc05b0f6d) (w 0x1c02d41b18362 0x2ae16b80aa80b7 0x83e16883491099 0x89e031853b00e1)) (q (w 0x5b60dc81b702d9 0xce031805f0065 0x13720b9c17311d5 0x238a06fc5c701be) (w 0x8b4005417382e6 0xf641ac400b89ea 0x42400a41b78986 0x41e10a81068213))))))) (q (q (q (q (q (q (w 0x6e61d3823905fd 0xa52148c30d1155 0x4fc01f40ed81da 0x19dc34a881b08ee) (w 0xa5e37786ed0de6 0x5ba056c0ab0159 0x264848009017e 0x3a0b7c8711381)) (q (w 0x94c332400f8442 0xa8e09e88c68443 0x4ba155c35d0839 0x22b43ca42ad82b6) (w 0xace41a81b0855f 0x1b1a15ec3310819 0xb06184848f03fe 0x23aa161c1090525))) (q (q (w 0x48c02c42c58baa 0x724071807b06d2 0xd40e64059839e 0x38e084829a806b) (w 0x5c40f741098382 0xa844868721050a 0x2dc20641238476 0x72604f81c68383)) (q (w 0x6820e6c22106c5 0x20440fc801d05d6 0x7840f28498803b 0xf9404b8617046a) (w 0x1a6c1f883f90aee 0x11a40bd41a1905a 0x78607280ab0162 0x27d20f2c0070f51)))) (q (q (q (w 0xa3c3e241ef82ca 0x55c071891a8443 0x44608882b481c7 0x8d617c8383028d) (w 0x73c4c781030679 0x11fc32d860c8477 0x13440b684ce851f 0xa6e00681e482db)) (q (w 0x23208cc1ab0231 0x4d40988433021e 0x43e0ba824a811b 0x98a09ac0070589) (w 0x16426e4175800e 0x1c3e1405989be 0x75402680148357 0x72c2b74015840a))) (q (q (w 0x72e1378768809b 0x5610280150585 0x271411b82190211 0x17c03182d1001a) (w 0xa4c123858280bf 0xb441308265042a 0x72c0ca4063800e 0x18c168826104ca)) (q (w 0x91c3b44063800e 0x98413280631236 0x222031c00705a2 0x2fc36d87a30c7a) (w 0x14d44d88599087e 0x226003800d03ca 0x6bc05f816302e9 0x3543e180cd0112))))) (q (q (q (q (w 0x9940c882df040a 0x426003806305a2 0x1af20b1c0070ba9 0x26c428488af0566) (w 0x35404487bd0212 0x1f0c0c882df040a 0x18c0c48755019a 0x18e00382d104ca)) (q (w 0x1ea044c0070b05 0x83c09580bf02d6 0x28641388247109a 0xb44006801501c6) (w 0x334020874a8213 0x10fc01980b10f86 0x224084853d1362 0x1754019c00700c6))) (q (q (w 0xd32020c00700be 0x9c4123820f017e 0x540718a190066 0x3416880630082) (w 0x1da200ac025000e 0xe41f8403381ca 0x16741f086e10cee 0x1072020c7870542)) (q (w 0x7943d183e7031e 0xd202fc007001a 0x443bb40358226 0x7bc23a4011800e) (w 0x1fec10880de80c7 0x22627d85cd0a5e 0x1e8c0c782350925 0xb2c07c84cd000e)))) (q (q (q (w 0x1a54370869d0502 0x107c040805f0dca 0x166436d863d031e 0x139c006837d03ca) (w 0x20600380890f86 0x33605f85c1123d 0x354211835b09c9 0xcb415740df8532)) (q (w 0x50c06f84d9078e 0x1da411780cd0b96 0x14bc04080090ace 0x18f4370867709fa) (w 0x79427385990db6 0x1c04487c3001a 0x341f081e48103 0x8ec34f807a81bf))) (q (q (w 0x1fd4004856501c7 0x37c040847f0f5e 0x426003852f001a 0x14bc0c781850f45) (w 0xf3c0a3412b800e 0x4ac25a879500fa 0x1e8c0c7805f083e 0x11fc24187af0212)) (q (w 0x18f434a80df0102 0x1b8436d86e50d02 0x79426687c30b32 0x3e42738089001a) (w 0x20600382810596 0x1f0c3c383dd0e95 0x1c09240df800e 0x10fc2f486910213)))))) (q (q (q (q (q (w 0x139c3e1852f0b96 0x49600382b70112 0x7bc33582250471 0x1cc392844303f2) (w 0x11dc23e83e11112 0x1d2c150813f05e2 0x17c438887870f5e 0x1b9437386770d2a)) (q (w 0x3e42ac85990dc2 0x139c04081250596 0x1f0c003800d03ca 0x1032092c0070112) (w 0x170441884e50332 0x59c00680e5142e 0x13f429787690162 0x4ae003808109fe))) (q (q (w 0x1b6c09583e10415 0x1f0c3d7859908fe 0x22400681e5024a 0x496003808109ce) (w 0x11fc095c3e706f9 0x1f0c3d787a3043e 0x96430c4147800e 0x249c39180a90642)) (q (w 0x74c33f813b0486 0x231c37086db0c16 0xa8423f83e70bd2 0x1ebc3d1818f0b32) (w 0x2f438887c30f0e 0x2040928147049a 0x340f2808909ce 0x63c0f440a9800e)))) (q (q (q (w 0x1c3e187870e96 0x20404481250152 0x261c41888088153 0x2a405085650206) (w 0x20600684ff0102 0x79443980410f85 0x1060038089001a 0x2a605f89b50b95)) (q (w 0x1e1c02f80cf1071 0x2a4081c0070f86 0x6643a284b70326 0x20c410a815700a2) (w 0x137c044800d0082 0x204073835b0a5e 0x3e00784a88083 0x6dc20b80990191))) (q (q (w 0x4cc09481a50346 0x3fc172838b009a 0x3f40cc80ed0b96 0x1c340c0832b0286) (w 0x3407d8873096a 0x14bc50880e70112 0x1c0408041131e 0x17c067859c809b)) (q (w 0x64c426829d0f86 0x3c4bf84b70d6e 0x39c1ad8089009a 0x1045088059131e) (w 0x3e00380810a5e 0x38c4d880ef0d6d 0x3c3fa80bf082a 0x340208a11131e))))) (q (q (q (q (w 0xd2007c0810a5e 0x1d2c09f81b5053a 0x1b3c1b983690f86 0x22c04382db000e) (w 0x10e41e38373016a 0x174208806f00f6 0xadc006828d080a 0x1c26480bf0b96)) (q (w 0x10602e82da806b 0x37a026c0bf0b96 0x1c3aa874b04da 0x134146805d8162) (w 0x15a426480351422 0x171400780810112 0x14bc05f85cb056e 0xadc02e4035800e))) (q (q (w 0x1761da8226809b 0x172c044804d0819 0x2fc2e580410a5e 0xbdc02e40418a5e) (w 0x50c040852f09ba 0x2fc2e580350082 0x79c11340358a5e 0xedc26484e10ade)) (q (w 0x204297832d0776 0x1372020c007001e 0x1c2026c52f0102 0x1340cc80510716) (w 0x14bc01a8081001a 0x13414684c8809b 0xd4020807b0262 0x3c29780bf0b96)))) (q (q (q (w 0x20438c4035800e 0x14ac0f94041806a 0x1f0c00387870eaa 0x7a43a5404d800e) (w 0x9407287c30f0e 0x3c2e5843f009a 0x1c020852f0112 0x14bc01a80410a06)) (q (w 0xd6c0678420806b 0xa7427080d50b3a 0x2fc06681cf134a 0x85a020c00d03ca) (w 0x1e543a5804d865a 0x19dc34a88ad1162 0x340f286e10dca 0x8f41454051800e))) (q (q (w 0x8e23f80230bda 0x7bc23a82790d25 0xe7c23f83e10046 0x13dc00387110446) (w 0x16742cc85a30552 0x65c0f2855900a2 0x172c0a187af006a 0x1044d88777001e)) (q (w 0x2043e1800d0012 0x26003852f0112 0x8a020c0550b39 0xa9c1f0888909ee) (w 0x65c0f280410552 0x1f0c3d78711006a 0x1ddc007800d0112 0x14bc004843f1362)))))))) (q (q (q (q (q (q (w 0x8bc0894023800e 0x21c045836900a6 0x103421c83c700de 0xcb41eb809f009a) (w 0x26c40a180230f2a 0x304004843f0b96 0x14bc0068a110fea 0x1c01a80810112)) (q (w 0x57c0bc81508013 0x8e412881b30482 0x11f4221866b03de 0xc2404a809103f2) (w 0xfc44d6813f1162 0x1ac3a580730e4a 0x11fc38883e10416 0x1b8433b86db0f5e))) (q (q (w 0x1e1c41c86e50d2a 0x1c3e18007067e 0x20e43708677055e 0x7942ac80090f0e) (w 0x2243e18035001e 0x260128007001a 0x107a011c0070f5d 0x1fc03e860f0c52)) (q (w 0x11d201ac72307ce 0x17a409686910702 0xaa4151404189ee 0x50c37286dc809b) (w 0x17c081862900b2 0xdcc1ad80170f86 0x200bc00709ba 0x25c18488b112b2)))) (q (q (q (w 0x1c0c7802f0b0e 0x1a4441280628003 0x19cc41688190cfa 0x60c50880750002) (w 0x7d430f86610c2a 0x1fb418a803b0446 0x1d54020847f009a 0x1ebc3d1818f002e)) (q (w 0x79426687110f86 0x1c2d7802d001a 0x11d42d181ee8003 0x19f434886e1103a) (w 0x5e339882d0cee 0x11433f810106ad 0x22c41e4874b007e 0xbe003871108ea))) (q (q (w 0x20742d1804b00bd 0x1a4434088350c96 0x161c184802f0d26 0x1fb43ca84c3002e) (w 0x1e8c0c78041009a 0x156438887c30f5e 0x16bc016800d03ca 0x5c455402f800e)) (q (w 0x1fb40268041060e 0x1ebc3d1818f005e 0xb400087110f86 0x224040800f0012) (w 0x16bc00681e50a5e 0x600384cd0ab2 0xa5c1ef8711003d 0x2600380010442))))) (q (q (q (q (w 0x1b6c34782e70b39 0x28342db800904d6 0x8842668559052e 0x7ba004c3df0002) (w 0x71423a83410746 0x1bcc33b86951156 0xadc2db80370dde 0x1c443b482a70562)) (q (w 0x2e4018400d800e 0xfcc1ff83eb10d2 0x19dc340882b0762 0x1b8436d813f0276) (w 0x3e1ef859d118e 0x5e50680b90471 0x3dc3d781d90052 0x13c1bf836f0076))) (q (q (w 0x79400782a7001a 0x1344b781830012 0x15643d1818f07be 0x1f0c00082210e22) (w 0x69c4974009800e 0x643aa85750132 0x7400182310822 0x19b424883070072)) (q (w 0x56c0b281a10bea 0x4dc17483c9070e 0x1da427382a70e96 0x1674458847708ea) (w 0x20d434a81e50b32 0xa5c34e86770c66 0x156437786ed0de6 0x25bc0c1804d0e22)))) (q (q (q (w 0xe00380010442 0x139c14e80590529 0x1a4441a85990b3a 0xcc3a5400d8ff2) (w 0xa9c00cc8c7027e 0xadc02687110076 0x1c43487770b6e 0x660038018803b)) (q (w 0xa0c0f283e10081 0x741bf8019053a 0x142415b800d002e 0x16cc2db819b0eee) (w 0x25bc0c1800310d2 0xe00380010442 0x5a407880670119 0x9d40fd811900f6))) (q (q (w 0xab40ad818d13ee 0x16743b48183054e 0x243e187111072 0x88422281e5087e) (w 0x1ea006c0070002 0x20dc085867b011a 0x3ac08780f28033 0xac41178018803b)) (q (w 0x63400e843306de 0x6200fc2ad02b6 0x4bc00e818d0222 0xa6405d82a48033) (w 0xcec0e882f701d6 0x6417d40299422 0x7c014812f003a 0x4416e81228033)))))) (q (q (q (q (q (w 0x71c05a807b0eee 0x14c04d80e90166 0x19ec216836f031a 0xaec3e188370866) (w 0x7600382210f0e 0x81c1f8830903e1 0xa242bc82430482 0x7e0038787050e)) (q (w 0x974070807907e5 0x2dc33c40298c42 0xbb41428267043e 0x80c103807b0f5e) (w 0xa412781fb0a52 0x6340a2805301f2 0x10cc216801d06de 0x9400f80d5106e))) (q (q (w 0x1e1c09382bb0542 0x190c32385f10032 0x1b8436d86e70cee 0x113c21f8711001a) (w 0x88422281e508a2 0x17443e180090006 0x1da2006c0070002 0xdbc26d818d0186)) (q (w 0x49c0788433085a 0x794006850902ba 0x1744001843f088a 0x243e180010442) (w 0x1c2654003800e 0x36003874a8013 0x1e5200cc0070f45 0x1c3de401d800e)))) (q (q (q (w 0xa60038776803f 0x1c42016c0070f6d 0x1c3aa402f800e 0xde003872a8067) (w 0xe201fc00704fd 0x1c4104039800e 0x12e00381f0808b 0x87a027c0070219)) (q (w 0x1c0c74051800e 0x1e00381ac80a7 0x79202cc43303c9 0x14dc07d405d8856) (w 0x19e25e80d080c7 0x792037c3e10555 0x117c0f2407186ee 0x1e61ba81e480eb))) (q (q (w 0x79203ec46303c9 0x10b40f2408181e2 0x4e20d8012810f 0x22650b821b01c9) (w 0xca045c4b5030d 0x6a2046c02904d2 0x27445840918d56 0x1d403d409787c2)) (q (w 0xec400b407580fa 0x45c0e440179056 0xfc204cc733080e 0x14c2a9409b8cea) (w 0x256423b409d8032 0x2ac2e5409f883a 0x2640bd818b0aa2 0xc1204cc4110162))))) (q (q (q (w 0x1e426e40a9866a 0x29c052804a8157 0x29e0958018814b 0x172055c5410155) (w 0xf84392407980f2 0xbcc0ee82ee8163 0x7ac0dd8984816f 0x16d205cc30904a6)) (q (w 0xbd424a40bb807e 0x120423e81ef09e6 0xc840a781cc8183 0x1c944af8213099e) (w 0x1bb433b86810d62 0x1240ec807f0dde 0x64029809d04f6 0x3540fb4049805e))) (q (w 0x12d419889851142 0xe41ad864b0152 0x27c0478691060e 0x4fc04b88b10136) (w 0x7f87c2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17114734827),(1,16913408235),(2,1842008533760098308),(3,128658296529007),(4,131957033337000),(5,4612194959274168221737),(6,1245208),(7,572025878461734972),(8,12215058489),(9,734173611150237787),(10,1148556459149582519),(11,15238762574964434067538),(12,1753174),(13,1657386792662163497),(14,1638472),(15,1966192),(16,252562438029986282804158283780),(17,1884262),(18,180),(19,14610325754071686414408),(20,1490998),(21,14832672962),(22,1917034),(23,5),(24,23576045938027306682605586),(25,1376296),(26,12618014350863969738771),(27,139654890127590),(28,1638469),(29,1747438439814627332),(30,138554573168797),(31,17047142463),(32,563001636575395917),(33,465523227511552004791115300514372415275012),(34,1917027),(35,11275534473),(36,4340750125200880975378551275208786),(37,2877989338365145890834),(38,8389378077),(39,1040453574142918806),(40,12483739699),(41,1753183),(42,25569222729),(43,222656339492894),(44,122059347935322),(45,131957099847791),(46,122060556288090),(47,190232626118730),(48,13355929156956256428111),(49,132506654990537),(50,1612347497383387183),(51,9408879919618994905257),(52,1085494518219350169),(53,968384433085554841),(54,1720444883556876335),(55,1558304301251256397),(56,129206240960602),(57,23623065631),(58,122609976328282),(59,186922479886361),(60,1058467972988395610),(61,13825851550),(62,122609976205402),(63,72846303995917993096470553),(64,102815008776282),(65,23623032863),(66,127242468005662085500534803),(67,122060555894874),(68,968374537346736281),(69,8892371085555194585254),(70,12215189561),(72,1917037),(76,5172608730880679890285542038233241),(80,1153061708111863994),(82,26297014565961498303414295),(83,7895769472881314717746),(85,1062978720179544154),(86,9408879922367841099929),(87,1040449724912836761),(88,22817759309),(89,968380583385489559),(90,968380584794800279),(91,792373507637284014229966618656),(92,470965917551788710111178753518898809815044),(93,1720514707847110766),(95,140202699579566),(96,3970011816082467326764903452001690043879227396),(98,7181320269),(99,1657386792662163501),(101,193522569568281),(105,563009333626626098),(109,225330175238654026754770034692),(110,4612194985665601191940),(122,6490650872100448527294598884982788),(130,1040449724912836771),(131,100067035119783),(132,23623565406),(138,1715941283123912759),(141,1044962122109862046),(142,4686036006804363370500),(144,8389533769),(150,4612172458870298001482),(154,9408974516655136497854),(156,193520354975769),(160,1153061707843297467),(161,140201558532283),(166,970651380404358276650254270510),(169,1058472920455176358),(170,563009331009085466),(172,13578415989046484197455),(177,17249042672),(179,1153061708111732919),(182,60149798141751235799932432834730622980),(183,4686036004055382941758),(185,1153061708111872231),(187,1058472919515340958),(191,1634868794525319216),(193,1523770),(201,819750800968704162),(206,1914091971288031279),(207,106389493939676685070073860),(213,2064508),(216,25503285373),(220,945824577541238800366258470942),(221,1783477685348655150),(223,113262516986039),(224,999917328065290399),(225,563012082740985903),(235,572025879535640670),(236,572013783364026447),(239,190221619118106),(240,9408807862024956977305),(241,193521630535759),(246,8707921675710759395486),(247,277323052425806766473933455364),(250,563003835800019003),(252,12988021098944072843296),(255,1787965339641208836),(256,138554573168861),(260,1040442027123581097),(262,1657386792527913007),(265,13355938164705535516714),(270,127558852665510),(272,2080894),(276,1333096279047479334),(277,1823999633479925764),(281,572025879535648830),(284,213860246470686),(290,235853767696464),(292,217708537167902),(298,68726658228297),(299,1769950939722170372),(301,1823994135250616324),(303,68623626614880074489707731238575890436),(313,1751970081485447198),(315,195721459228708),(316,15533946492997081686020),(318,34155032438489284604035076),(327,4612194981815633010738),(328,22817726541),(333,2089050),(350,1040453574143320214),(352,124836237959338093959225348),(355,72846340961485183151268008),(356,1720444884026318895),(382,1630365194897940554),(402,12027664488512367419458),(424,13577366650333441122352),(468,14094897809208229158973),(503,193522570027088),(538,1040435979809628329),(632,23891632205),(678,1603407919570575428),(688,1657386792527724585),(756,27985420396),(760,3547457),(768,15495535255487798001684),(774,208915598811195),(790,8389484612),(793,3449129),(798,3383643),(803,3383611),(807,572017632728244265),(827,3449173),(832,3449175),(842,3514721),(846,3449189),(853,253),(856,3416427),(858,3481963),(859,1148547113099509926),(860,59380540784713),(864,3481969),(898,28253577284),(914,22817685581),(1029,1630365194897940522),(1034,195720318345252),(1045,3383679),(1069,25502392433),(1075,4685936913318104604734),(1082,1040449724912951449),(1088,1663173),(1092,68726725337161),(1099,1071983719337238694),(1104,1044962120432017571),(1108,193520154107984),(1111,1657386792662171689),(1112,23623090201),(1116,1612349146650828835),(1117,3449191),(1127,572025879535271996),(1142,563012083211141200),(1144,68727060709449),(1193,1071983718196240559),(1199,188022797295686),(1204,999917328266616985),(1212,195720653922377),(1222,100065961246871),(1246,188022595969046),(1257,1540287703517159497),(1269,202868284858475),(1273,68727060840516),(1282,572025879401291831)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475392 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x922047c63b016d 0x9f40bf40978582 0x19dc300409b82da 0xf8406c8077012a) (w 0x1cc0f1809a812b 0x97c223816c8137 0x26c348868f0d62 0x2fc04c409b87c2)) (q (w 0xa7c04a800d0112 0x142c062809b027a 0x11fc00f802f005a 0x8c1f086b9003a) (w 0x20403d40898536 0x16203cc079010e 0x5dc4c680b300e2 0x1e202cc105057a))) (q (q (w 0x1f408d407180ea 0x16602c84bd0662 0x6203ac6ab0355 0x8840d58053001e) (w 0x2ac0f6400f8d56 0x1ee355816280f3 0x80201bc6ab006d 0x1aac01e40818d56)) (q (w 0x21e3558134807b 0xa00ac6ab0029 0xb2411c40038d56 0x47c20e409584e6) (w 0x19445c81bc8133 0x26e28584eb0426 0x22a04ec1e10049 0x22e012818904de)))) (q (q (q (w 0x16204fc2090049 0x1f40e04059815e 0x18c056407d8662 0x2a6138802480c7) (w 0x92055c4350049 0x224012406780ce 0x22603d8140804b 0x884016800703ad)) (q (w 0xac02e40ad80ea 0x244444402b9102 0x1d40358003003a 0x244003823280bb) (w 0x8c02e803f0006 0xa202ec0750442 0x193c21f803912d2 0xb400380ad0c5a))) (q (q (w 0x8c02e80330006 0x6e202ec0750442 0x1ad423e84cf0702 0x114415f86910dda) (w 0x95411985e90dc6 0x24400381b1015a 0x8842ac8003005a 0x3409f802308fe)) (q (w 0x12202ec07500ba 0x1c00c83df08fe 0x174001802d0122 0x1a3a003c0230442) (w 0x13e40cf803b002e 0xfba00bc075005e 0x1bb44e980830372 0x5c2f4867f0d22))))) (q (q (q (q (w 0xf9c0ec84550082 0x7bc122401780ea 0x233c43386f3054e 0x5c15f852900da) (w 0xf9c02081d9009a 0x1d4017801908aa 0x1c01182210ab2 0x148411c400780ba)) (q (w 0x1cc0fc816d0cd6 0x3409f80770e4a 0x1b8433b84870ab2 0x1ad403086e50d2a) (w 0xf8401685990dc6 0x24401188890536 0x1d401780070002 0x6402981f4802f))) (q (q (w 0x540c18017013a 0x222400e802d090e 0x1c00080910046 0x5f4251401780ea) (w 0x19640a683250a42 0x4b4037836104ae 0x1b6c31e86e11176 0x1ad403086e50d2a)) (q (w 0x8f41f085990dc6 0xbc24380d3047e 0x25c2a6403b80ea 0xec223827700ca) (w 0x1a7436d855907f6 0x1ad403086e11176 0xf8401685990dc6 0x24401188890536)))) (q (q (q (w 0x5c01480070002 0x9a01dc075005e 0x6414888a904f2 0x222400b80290076) (w 0x1ad434a806107c2 0x1b8437186e50cee 0x121c04885590b32 0xa6c0118001005a)) (q (w 0x603a802f000e 0x18b2003c0530211 0x403480178072 0x9e03a8003005a) (w 0x6402983a9001d 0x1494047403b8442 0xfc05d8011012a 0x15640cb808b0052))) (q (q (w 0xd5a020c2210002 0x10402382c70056 0x17c401684b50662 0x113c21f80cb0dce) (w 0x11f41e482211162 0xec013800d027e 0x1b6c41586e50d2a 0x414d80030362)) (q (w 0xc016801700ea 0xc048401780ea 0x13c16380b4804f 0x34450807f087e) (w 0x12d400b88750662 0x18a015c0010116 0x4003803b0152 0x1b6c372882b0d2a)))))) (q (q (q (q (q (w 0x9c01580750b32 0x1d402a85988057 0x166438286e08083 0x5c013802b0072) (w 0x110c060402780ea 0x4409f80771162 0x42ac8069001a 0x10400e802d07c2)) (q (w 0x1b9434a869d004e 0x19dc05886e70be2 0xc04885990dc2 0x4603a802f002e) (w 0x17c01a802112bd 0x4400c8053014e 0x1b6c11086810c7a 0x16640208a050dc2))) (q (q (w 0x126c0018091008a 0x9c01480170002 0x7c000c075005e 0x5401281828007) (w 0x1ec27a803702ce 0x4603a80030002 0x20c01a80bd0061 0x14c0038159137a)) (q (w 0x1a5410680110032 0x1b9434088bb0d82 0x93442d86e10dc6 0xa6c011847f09ea) (w 0x403a8003006e 0xa140a480da800f 0x1b04323881502b2 0x1b6c0e1869d1176)))) (q (q (q (w 0x55414786e10dc6 0x14430682a10572 0x1c01480230306 0xbc01b829b09ea) (w 0x4600080750006 0x5e1f0809903bd 0xd9428580c70135 0x19a40ac804b002e)) (q (w 0x1ad40ce863d0c72 0x96c00288bb0d82 0xc3437086e30db6 0x166411f823d0612) (w 0x4414080d313e6 0xdc27a847f0536 0xc00380290046 0x16000802f00ea))) (q (q (w 0x13d403a40078936 0x1d42cc80118006 0x20ac34a803a803f 0x16400f86db0dca) (w 0x7200fc005013e 0x1d400f80218242 0x6fc055401f8006 0x45442d4023800a)) (q (w 0x72012c00300ea 0x1404f802791e2 0xa2015c00300ea 0x60c1f0802b004a) (w 0x62012c01f0442 0x8c15b815302de 0x1d400880ab0312 0x28140144023800a))))) (q (q (q (q (w 0x7c00880250046 0x5ca00fc0750442 0x400f84bd00f6 0xa6c1f08027000a) (w 0x7e03a8003003e 0x9b40068875001d 0xaec150800b011a 0x60c110801f0066)) (q (w 0x3e001800500ea 0x3c001802100e9 0x1e40408070801f 0x4198807d12a6) (w 0x8a407a4023800a 0x5c4011803f011a 0xec284851b112e 0x1a542f888af0ac2))) (q (q (w 0x1b9c31986c11056 0x1b8437186db0dca 0x3c11084f50b32 0xc00f8033045a) (w 0x3e03a8005005e 0xbc11084450239 0x84007800300ea 0x282007c00300ea)) (q (w 0x3c000800500f6 0x14043800e8043 0xf400940238002 0x41c0c984df0532) (w 0xb54169853f0536 0xb44046800b053a 0xcc01182b70042 0x14000800f003e)))) (q (q (q (w 0x22005c0750006 0x2c35b821d065e 0x3c01080230286 0x260028001003e) (w 0x27ac00d400b805a 0x1d4005822100b6 0x3e00080090006 0xcc05582b70465)) (q (w 0x1d4110805b001e 0x40048011000a 0x16c01f8232801f 0x1d4008800f0442) (w 0xa6c007c0090002 0x3422381388027 0x14412188750096 0x22400280130306))) (q (q (w 0x1b9434a85110a1e 0x27cc1848979003a 0x9dc02280d30296 0xc0d886e10d3a) (w 0x400780050022 0x4c03a800b0012 0x2e40b080328003 0x60c028824300ce)) (q (w 0x1401780130296 0x10c00b4005801e 0x8fc05282490376 0x1400a80290582) (w 0x34c0a580010032 0x1a041f085110a1e 0x25e400e86db0c7a 0x1b8434e827709e2))))))) (q (q (q (w 0x1144f983090362 0x3c009802f000e 0xc00880750012 0x111c06e40018016) (w 0x1d401780030026 0xf840c1825f0016 0x6c400080450db6 0x4c008800b005e)) (q (w 0x212002c00900ea 0x96c05180d70126 0x18dc0ff80570456 0x540de80290c72) (w 0x140a4835f0502 0x202c17e81fd03b6 0x1b0435a827706a2 0x1b8c1c283090d3a))) (q (w 0x6c447689f30dc2 0x4c000804507c2 0x2c004800f005e 0x880750006) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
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
  intro h26 h32 h42 h44 h46 h48 h50 h52 h58 h59 h61 h64 h114 h122 h123 h125 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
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
  have u106 := (R u42 Z2117 42)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475392 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R u7 Z1118 7),(R (R Z2194 u44 44) u59 59),Z3380⟩,⟨(R u1 Z385 1),Z1428,(R u57 (R u50 Z2493 50) 57),Z3719⟩,⟨(R u6 Z647 6),(R u65 Z1673 65),(R Z2800 u114 114),Z3910⟩,⟨Z926,(R u6 Z1909 6),(R u122 (R u121 Z2979 121) 122),Z4084⟩⟩,⟨⟨(R u6 (R u1 Z41 1) 6),Z1158,(R (R Z2300 u46 46) u61 61),Z3443⟩,⟨Z484,(R u32 Z1485 32),(R (R Z2618 u52 52) u59 59),Z3782⟩,⟨(R u7 Z703 7),Z1760,Z2819,(R Z3948 u26 26)⟩,⟨(R Z977 u52 52),(R u7 Z1962 7),(R (R (R Z3183 u46 46) u58 58) u61 61),Z4128⟩⟩,⟨⟨Z161,(R u57 Z1234 57),(R u48 Z2383 48),Z3574⟩,⟨(R Z550 u44 44),(R u32 Z1544 32),Z2691,Z3829⟩,⟨(R (R Z789 u96 96) u112 112),Z1800,Z2844,(R Z4009 u60 60)⟩,⟨Z1032,(R u71 Z2002 71),Z3247,Z4164⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1371 u89 89) u123 123),Z2420,Z3661⟩,⟨(R Z602 u5 5),(R Z1584 u96 96),(R Z2750 u125 125),Z3876⟩,⟨(R u50 Z858 50),Z1869,(R (R Z2885 u52 52) u64 64),(R Z4054 u26 26)⟩,⟨(R u6 Z1074 6),(R u57 (R u42 Z2070 42) 57),Z3323,(R u6 Z1074 6)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u7 Z1127 7),(R (R Z2220 u105 105) u123 123),Z3386⟩,⟨(R u65 Z399 65),(R Z1452 u61 61),(R u57 Z2503 57),Z3735⟩,⟨(R u70 Z667 70),(R u50 (R u42 Z1701 42) 50),Z2806,Z3927⟩,⟨Z933,(R u6 Z1924 6),(R u122 Z3091 122),Z4088⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u32 Z1174 32),Z2317,Z3456⟩,⟨Z495,(R u32 Z1497 32),(R (R Z2641 u113 113) u123 123),Z3789⟩,⟨(R u71 Z721 71),Z1774,Z2824,Z3960⟩,⟨Z998,(R u7 Z1971 7),Z3198,(R Z4137 u60 60)⟩⟩,⟨⟨Z189,(R u122 Z1313 122),(R u48 Z2387 48),Z3591⟩,⟨Z574,Z1552,(R Z2697 u114 114),Z3835⟩,⟨(R u1 Z798 1),Z1833,Z2849,Z4017⟩,⟨Z1039,Z2011,(R (R Z3260 u123 123) u125 125),Z1039⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u32 Z1380 32),Z2425,Z3670⟩,⟨Z613,(R u32 Z1599 32),(R u50 Z2754 50),Z3880⟩,⟨(R Z894 u114 114),Z1881,Z2902,(R (R Z4060 u26 26) u60 60)⟩,⟨(R u70 Z1089 70),(R u57 Z2078 57),Z3331,(R u70 Z1089 70)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u71 Z1142 71),Z2258,Z3412⟩,⟨(R u42 Z425 42),Z1468,(R u50 Z2560 50),Z3759⟩,⟨(R u70 Z679 70),(R Z1742 u114 114),Z2810,(R Z3933 u60 60)⟩,⟨Z942,(R u70 Z1941 70),Z3095,Z4108⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1193,(R (R Z2327 u105 105) u125 125),Z3496⟩,⟨Z510,Z1516,(R (R Z2646 u113 113) u123 123),Z3803⟩,⟨(R u71 Z729 71),Z1780,Z2835,(R Z3973 u60 60)⟩,⟨Z1004,(R u7 Z1977 7),Z3231,Z4156⟩⟩,⟨⟨(R u70 Z279 70),Z1339,(R u48 Z2392 48),Z3615⟩,⟨Z578,Z1573,(R Z2722 u61 61),Z3841⟩,⟨Z814,Z1841,Z2855,Z4036⟩,⟨Z1048,(R u48 Z2025 48),(R (R Z3313 u96 96) u112 112),Z1048⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1404,(R Z2433 u112 112),Z3696⟩,⟨Z622,(R (R u32 Z1611 32) u64 64),(R u50 Z2759 50),Z3884⟩,⟨Z898,Z1889,Z2909,Z4067⟩,⟨(R u70 Z1099 70),(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),Z3339,(R u70 Z1099 70)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u71 Z1152 71),(R (R Z2275 u106 106) u112 112),Z3427⟩,⟨Z450,(R (R Z1479 u89 89) u125 125),(R (R u50 Z2566 50) u58 58),Z3775⟩,⟨(R u7 Z694 7),Z1746,Z2814,Z3939⟩,⟨Z952,(R u70 Z1949 70),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z4112⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1214 u96 96),(R (R Z2376 u106 106) u112 112),Z3524⟩,⟨Z521,(R u32 Z1535 32),Z2681,Z3824⟩,⟨(R u48 Z746 48),Z1794,Z2839,(R Z3983 u26 26)⟩,⟨Z1019,(R u71 Z1993 71),(R (R Z3236 u59 59) u64 64),Z4160⟩⟩,⟨⟨(R u71 Z308 71),(R Z1348 u59 59),Z2398,Z3644⟩,⟨Z590,Z1579,Z2736,Z3868⟩,⟨(R (R Z840 u89 89) u113 113),Z1851,Z2859,(R Z4048 u26 26)⟩,⟨(R u6 Z1063 6),Z2049,Z3318,(R u6 Z1063 6)⟩⟩,⟨⟨(R u1 Z373 1),Z1411,(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3712⟩,⟨Z633,(R u1 Z1647 1),(R u50 Z2771 50),Z3901⟩,⟨Z911,(R Z1900 u69 69),(R u57 Z2928 57),Z4075⟩,⟨Z1105,(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),Z3373,Z1105⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u7 Z1120 7),(R Z2196 u59 59),Z3382⟩,⟨(R u1 Z386 1),Z1429,(R u57 (R u50 Z2496 50) 57),Z3721⟩,⟨(R u6 Z650 6),(R u65 Z1679 65),(R Z2801 u114 114),Z3912⟩,⟨Z928,(R u6 Z1912 6),(R u122 (R (R Z2998 u106 106) u114 114) 122),Z4085⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),Z1163,(R (R Z2301 u46 46) u61 61),Z3445⟩,⟨Z486,Z1490,(R Z2620 u59 59),Z3784⟩,⟨(R u7 Z704 7),Z1763,Z2820,Z3950⟩,⟨Z982,(R u7 Z1965 7),(R (R (R Z3184 u46 46) u58 58) u64 64),(R Z4129 u60 60)⟩⟩,⟨⟨Z163,(R u57 Z1235 57),(R u48 Z2384 48),Z3575⟩,⟨(R Z552 u44 44),Z1547,Z2692,Z3830⟩,⟨(R (R Z790 u96 96) u112 112),(R (R Z1820 u44 44) u52 52),Z2845,(R Z4010 u60 60)⟩,⟨Z1034,(R u71 Z2003 71),Z3257,(R Z4165 u60 60)⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1372 u89 89) u123 123),Z2421,Z3663⟩,⟨Z609,(R Z1585 u96 96),(R (R Z2751 u113 113) u125 125),Z3877⟩,⟨(R Z866 u26 26),(R Z1874 u5 5),Z2890,(R Z4057 u26 26)⟩,⟨(R u6 Z1076 6),(R u57 (R u42 Z2072 42) 57),Z3325,(R u6 Z1076 6)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u7 Z1129 7),(R Z2221 u123 123),Z3388⟩,⟨(R u65 Z405 65),(R Z1454 u61 61),(R u57 Z2505 57),Z3739⟩,⟨(R u70 Z668 70),(R u50 (R u42 Z1707 42) 50),Z2807,Z3928⟩,⟨Z935,(R u70 Z1935 70),(R u122 Z3092 122),Z4089⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u32 Z1178 32),(R (R Z2323 u105 105) u125 125),Z3477⟩,⟨Z504,Z1512,(R (R Z2642 u113 113) u123 123),Z3791⟩,⟨(R u71 Z723 71),Z1775,Z2829,Z3968⟩,⟨Z999,(R u7 Z1973 7),(R u122 Z3203 122),Z4153⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R Z1316 u89 89),(R u48 Z2388 48),Z3596⟩,⟨Z575,Z1553,(R Z2699 u114 114),Z3837⟩,⟨(R u1 Z800 1),Z1835,Z2850,(R Z4029 u60 60)⟩,⟨Z1041,(R u48 Z2016 48),(R (R Z3263 u123 123) u125 125),Z1041⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u32 Z1381 32),Z2427,Z3689⟩,⟨Z616,(R u32 Z1601 32),Z2755,Z3881⟩,⟨(R Z895 u114 114),Z1883,Z2906,(R Z4061 u26 26)⟩,⟨(R u70 Z1091 70),(R u57 Z2080 57),Z3333,(R u70 Z1091 70)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1144 71),Z2259,Z3413⟩,⟨(R u42 Z428 42),(R (R Z1476 u89 89) u125 125),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3760⟩,⟨Z682,(R (R Z1743 u106 106) u114 114),Z2811,(R Z3934 u60 60)⟩,⟨Z945,(R u70 Z1944 70),Z3096,Z4109⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1196,(R (R Z2328 u105 105) u125 125),Z3510⟩,⟨Z513,(R Z1528 u96 96),Z2678,Z3805⟩,⟨(R u71 Z730 71),Z1784,Z2836,(R Z3974 u60 60)⟩,⟨Z1006,(R u7 Z1978 7),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4157⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R Z1344 u59 59),Z2393,Z3619⟩,⟨Z579,Z1575,(R Z2725 u61 61),Z3854⟩,⟨(R u65 Z821 65),Z1846,Z2856,Z4038⟩,⟨(R Z1051 u69 69),(R u48 Z2028 48),(R (R Z3315 u96 96) u112 112),(R Z1051 u69 69)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1405,(R u48 Z2444 48),Z3707⟩,⟨Z625,(R (R u32 Z1612 32) u64 64),(R u50 Z2760 50),Z3885⟩,⟨Z902,Z1890,Z2910,Z4071⟩,⟨(R u70 Z1100 70),(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),Z3341,(R u70 Z1100 70)⟩⟩⟩,⟨⟨⟨Z35,(R u71 Z1153 71),Z2276,Z3433⟩,⟨Z453,(R (R Z1480 u89 89) u125 125),Z2594,Z3776⟩,⟨(R u7 Z695 7),Z1749,Z2815,Z3941⟩,⟨Z962,(R u70 Z1950 70),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4123⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z1229 57),(R (R Z2378 u106 106) u112 112),Z3545⟩,⟨Z522,(R u32 Z1538 32),Z2682,Z3826⟩,⟨(R u48 (R u32 Z749 32) 48),Z1795,Z2840,(R Z3984 u26 26)⟩,⟨Z1022,(R u71 Z1997 71),(R (R Z3237 u59 59) u61 61),Z4161⟩⟩,⟨⟨(R u71 Z309 71),Z1354,Z2399,Z3651⟩,⟨Z596,(R Z1581 u96 96),Z2742,Z3873⟩,⟨Z845,Z1852,(R (R Z2880 u52 52) u64 64),(R Z4049 u26 26)⟩,⟨(R u6 Z1069 6),(R Z2059 u112 112),Z3319,(R u6 Z1069 6)⟩⟩,⟨⟨(R u1 Z376 1),Z1415,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3713⟩,⟨(R u6 Z638 6),(R u1 Z1649 1),Z2781,Z3906⟩,⟨Z913,(R Z1901 u69 69),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4076⟩,⟨Z1110,Z2170,Z3375,Z1110⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u7 Z1122 7),(R (R Z2217 u105 105) u123 123),Z3384⟩,⟨Z391,(R Z1450 u61 61),(R u57 (R u50 Z2497 50) 57),Z3722⟩,⟨(R Z656 u46 46),(R (R Z1687 u105 105) u113 113),(R Z2804 u114 114),Z3916⟩,⟨Z929,(R u6 Z1918 6),(R u122 Z3089 122),Z4086⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u32 Z1165 32),Z2304,Z3446⟩,⟨Z490,Z1491,Z2626,Z3786⟩,⟨(R u7 Z706 7),Z1768,Z2821,Z3952⟩,⟨Z983,(R u7 Z1967 7),(R u122 Z3195 122),Z4130⟩⟩,⟨⟨Z187,(R Z1237 u26 26),(R u48 Z2385 48),Z3579⟩,⟨Z562,Z1549,Z2693,Z3832⟩,⟨Z792,(R (R Z1823 u44 44) u52 52),Z2846,Z4015⟩,⟨Z1035,(R u71 Z2004 71),(R (R Z3258 u123 123) u125 125),(R Z4166 u60 60)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z1374 u89 89) u123 123),Z2422,Z3665⟩,⟨Z610,(R u32 Z1589 32),(R (R Z2752 u113 113) u125 125),Z3878⟩,⟨Z873,(R Z1875 u5 5),Z2896,(R Z4058 u26 26)⟩,⟨(R u6 Z1077 6),(R u57 (R u42 Z2074 42) 57),Z3327,(R u6 Z1077 6)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u7 Z1130 7),(R (R Z2222 u105 105) u123 123),Z3390⟩,⟨(R (R Z417 u89 89) u105 105),Z1457,(R u50 Z2547 50),Z3756⟩,⟨(R u70 Z670 70),(R u50 (R u42 Z1710 42) 50),Z2808,Z3930⟩,⟨Z937,(R u70 Z1938 70),(R u122 Z3093 122),Z4103⟩⟩,⟨⟨Z88,(R u32 Z1181 32),(R (R Z2325 u105 105) u125 125),Z3488⟩,⟨Z506,Z1513,(R (R Z2644 u113 113) u123 123),Z3792⟩,⟨(R u71 Z726 71),Z1777,Z2833,Z3970⟩,⟨Z1001,(R u7 Z1974 7),(R Z3208 u125 125),Z4154⟩⟩,⟨⟨(R u70 Z277 70),Z1322,(R u48 Z2389 48),Z3613⟩,⟨Z576,Z1571,Z2700,Z3839⟩,⟨(R u1 Z804 1),Z1837,Z2853,(R Z4032 u26 26)⟩,⟨Z1043,(R u48 Z2019 48),Z3292,Z1043⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u32 Z1392 32),(R Z2430 u112 112),Z3690⟩,⟨Z618,(R (R u32 Z1609 32) u64 64),Z2757,Z3882⟩,⟨(R Z896 u114 114),Z1884,Z2907,(R Z4062 u26 26)⟩,⟨(R u70 Z1093 70),(R u57 Z2081 57),Z3335,(R u70 Z1093 70)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1148 71),Z2269,Z3415⟩,⟨(R u42 Z434 42),(R (R Z1477 u89 89) u125 125),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3762⟩,⟨Z686,(R (R Z1744 u106 106) u114 114),Z2812,Z3936⟩,⟨Z947,(R u70 Z1946 70),(R Z3103 u123 123),(R Z4110 u60 60)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1202,Z2363,Z3519⟩,⟨Z516,(R Z1533 u96 96),Z2679,Z3806⟩,⟨(R u71 Z732 71),Z1786,Z2837,Z3976⟩,⟨Z1008,(R u71 Z1988 71),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4158⟩⟩,⟨⟨(R u7 Z296 7),(R Z1345 u59 59),Z2394,Z3620⟩,⟨Z580,Z1576,(R Z2726 u61 61),Z3861⟩,⟨(R u65 Z824 65),Z1847,Z2857,(R Z4045 u60 60)⟩,⟨(R Z1053 u69 69),Z2034,(R (R Z3316 u96 96) u112 112),(R Z1053 u69 69)⟩⟩,⟨⟨Z368,Z1409,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3708⟩,⟨(R Z627 u69 69),(R (R u32 Z1613 32) u64 64),(R u50 Z2764 50),Z3896⟩,⟨Z905,Z1892,Z2911,Z4072⟩,⟨(R u70 Z1102 70),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3352,(R u70 Z1102 70)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u71 Z1155 71),(R (R Z2297 u46 46) u61 61),Z3434⟩,⟨(R Z472 u106 106),Z1481,(R (R Z2615 u52 52) u59 59),Z3778⟩,⟨(R u7 Z700 7),Z1752,Z2817,Z3946⟩,⟨(R Z973 u52 52),(R u70 Z1951 70),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),Z4126⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z1231 57),(R (R Z2381 u106 106) u112 112),Z3555⟩,⟨Z527,(R u32 Z1541 32),Z2683,Z3827⟩,⟨(R u48 (R u32 Z755 32) 48),Z1798,Z2841,Z3986⟩,⟨(R Z1025 u5 5),(R u71 Z1999 71),Z3245,(R Z4162 u60 60)⟩⟩,⟨⟨(R u71 Z310 71),Z1365,Z2401,Z3653⟩,⟨Z599,(R Z1582 u96 96),(R (R Z2747 u113 113) u125 125),Z3874⟩,⟨(R u50 Z849 50),Z1860,(R (R Z2881 u52 52) u64 64),(R Z4051 u26 26)⟩,⟨(R u6 Z1071 6),(R Z2061 u112 112),Z3320,(R u6 Z1071 6)⟩⟩,⟨⟨(R u1 Z379 1),Z1421,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3716⟩,⟨(R u6 Z641 6),(R u1 Z1653 1),Z2782,(R Z3907 u26 26)⟩,⟨Z916,(R Z1904 u69 69),(R u122 (R u121 Z2973 121) 122),Z4078⟩,⟨(R u7 Z1113 7),(R (R Z2191 u44 44) u59 59),Z3376,(R u7 Z1113 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u7 Z1126 7),(R (R Z2219 u105 105) u123 123),Z3385⟩,⟨(R u65 Z396 65),(R Z1451 u61 61),(R u57 Z2499 57),Z3733⟩,⟨(R u70 Z664 70),Z1693,(R Z2805 u114 114),Z3920⟩,⟨Z931,(R u6 Z1921 6),(R u122 Z3090 122),(R Z4087 u60 60)⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u32 Z1172 32),Z2306,Z3454⟩,⟨Z493,(R u32 Z1496 32),Z2639,Z3787⟩,⟨(R u71 Z720 71),Z1769,Z2823,Z3956⟩,⟨Z994,(R u7 Z1968 7),(R u122 Z3196 122),Z4131⟩⟩,⟨⟨Z188,(R u122 Z1308 122),(R u48 Z2386 48),Z3589⟩,⟨Z563,Z1550,(R Z2695 u114 114),Z3833⟩,⟨(R u1 Z795 1),Z1828,Z2847,(R Z4016 u26 26)⟩,⟨Z1037,Z2005,(R (R Z3259 u123 123) u125 125),Z4167⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1375,Z2424,Z3666⟩,⟨Z612,(R u32 Z1590 32),Z2753,Z3879⟩,⟨Z882,Z1880,Z2899,(R Z4059 u26 26)⟩,⟨(R u70 Z1086 70),(R u57 Z2076 57),Z3328,(R u70 Z1086 70)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u71 Z1139 71),Z2257,Z3405⟩,⟨Z421,Z1462,(R u50 Z2551 50),Z3758⟩,⟨(R u70 Z677 70),Z1720,Z2809,Z3932⟩,⟨Z939,(R u70 Z1940 70),(R u122 Z3094 122),Z4107⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1186,(R Z2326 u125 125),Z3491⟩,⟨Z507,Z1514,(R Z2645 u123 123),Z3801⟩,⟨(R u71 Z727 71),Z1778,Z2834,Z3972⟩,⟨Z1002,(R u7 Z1976 7),Z3211,(R Z4155 u60 60)⟩⟩,⟨⟨(R u70 Z278 70),Z1325,(R u48 Z2390 48),Z3614⟩,⟨Z577,Z1572,(R Z2721 u61 61),Z3840⟩,⟨(R u1 Z809 1),Z1839,Z2854,Z4033⟩,⟨Z1045,(R u48 Z2022 48),Z3295,Z1045⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1403,(R Z2432 u112 112),Z3691⟩,⟨Z619,(R (R u32 Z1610 32) u64 64),(R u50 Z2758 50),Z3883⟩,⟨(R Z897 u114 114),Z1886,Z2908,Z4065⟩,⟨(R u70 Z1097 70),(R u57 Z2083 57),Z3337,(R u70 Z1097 70)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1150 71),(R (R Z2272 u106 106) u112 112),Z3417⟩,⟨(R Z442 u26 26),(R Z1478 u125 125),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3763⟩,⟨(R u7 Z691 7),(R (R Z1745 u106 106) u114 114),Z2813,Z3938⟩,⟨Z951,(R u70 Z1947 70),Z3158,Z4111⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1210 u96 96),Z2365,Z3521⟩,⟨Z519,Z1534,Z2680,Z3823⟩,⟨Z739,Z1789,Z2838,Z3978⟩,⟨Z1013,(R u71 Z1991 71),(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z4159 u60 60)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z1347 u59 59),Z2395,Z3642⟩,⟨Z584,Z1578,Z2729,Z3866⟩,⟨(R u65 Z830 65),Z1848,Z2858,Z4047⟩,⟨(R u6 Z1060 6),Z2043,Z3317,(R u6 Z1060 6)⟩⟩,⟨⟨(R u1 Z370 1),Z1410,(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3710⟩,⟨(R Z628 u69 69),(R u1 Z1644 1),(R u50 Z2770 50),Z3897⟩,⟨Z907,Z1895,(R u57 Z2926 57),(R Z4074 u60 60)⟩,⟨(R u70 Z1103 70),(R (R (R u42 Z2142 42) u46 46) u58 58),Z3372,(R u70 Z1103 70)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u71 Z1156 71),(R (R Z2299 u46 46) u61 61),Z3441⟩,⟨Z474,(R u32 Z1484 32),(R (R Z2616 u52 52) u59 59),Z3780⟩,⟨(R u7 Z701 7),Z1754,Z2818,(R Z3947 u26 26)⟩,⟨(R Z976 u52 52),Z1958,(R (R (R Z3182 u46 46) u61 61) u64 64),Z4127⟩⟩,⟨⟨Z141,(R u57 Z1232 57),Z2382,Z3572⟩,⟨Z528,(R u32 Z1543 32),Z2690,Z3828⟩,⟨(R u48 (R u32 Z758 32) 48),Z1799,Z2843,Z4005⟩,⟨(R Z1027 u5 5),(R u71 Z2000 71),Z3246,Z4163⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1370 u89 89) u123 123),Z2419,Z3658⟩,⟨(R Z601 u5 5),(R Z1583 u96 96),(R (R Z2748 u113 113) u125 125),Z3875⟩,⟨(R u50 Z852 50),Z1866,(R (R Z2884 u52 52) u64 64),(R Z4053 u26 26)⟩,⟨(R u6 Z1073 6),(R u57 (R u42 Z2067 42) 57),Z3321,(R u6 Z1073 6)⟩⟩,⟨⟨(R u1 Z382 1),(R Z1427 u96 96),(R u57 (R u50 Z2490 50) 57),Z3718⟩,⟨(R u6 Z644 6),(R u65 Z1670 65),Z2783,(R Z3908 u26 26)⟩,⟨Z925,Z1905,(R u122 (R u121 Z2976 121) 122),Z4080⟩,⟨(R u7 Z1116 7),(R (R Z2193 u44 44) u59 59),Z3378,(R u7 Z1116 7)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
