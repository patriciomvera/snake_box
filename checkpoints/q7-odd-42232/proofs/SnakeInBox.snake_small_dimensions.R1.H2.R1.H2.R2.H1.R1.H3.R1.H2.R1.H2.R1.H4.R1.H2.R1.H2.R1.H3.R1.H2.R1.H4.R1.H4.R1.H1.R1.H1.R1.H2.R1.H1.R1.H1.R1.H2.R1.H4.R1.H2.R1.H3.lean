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
private def s2184186 : Store4 := (node (node (node (node (node (lf 286739) (lf 7449485359) (lf 136903762043081) (lf 3178801)) (node (lf 1812111379) (lf 3825655849) (lf 128108608430249) (lf 3408231)) (node (lf 12684861589) (lf 4228358193) (lf 140203907735727) (lf 13422878792)) (node (lf 127005338427555) (lf 58829174300739) (lf 140203706269886) (lf 128655343566906))) (node (node (lf 303109) (lf 8781505959783715651750) (lf 8523604047) (lf 3350935)) (node (lf 1237015) (lf 1531963) (lf 131407546245323) (lf 3482023)) (node (lf 14966841503) (lf 1613893) (lf 1657386792662171728) (lf 13422362641)) (node (lf 8560118009301034123428) (lf 1062963875027697860) (lf 3416479) (lf 2064602))) (node (node (lf 40134926082057) (lf 3959857203) (lf 843875) (lf 3457353)) (node (lf 118209782210711) (lf 139100906021045) (lf 132507057873069) (lf 3441023)) (node (lf 93469629776035) (lf 98531217785703672605851654) (lf 203416228479026) (lf 139648178307096)) (node (lf 129205167038635) (lf 8781650092566125297862) (lf 3211535) (lf 129205167038635))) (node (node (lf 1433735) (lf 1499191) (lf 1612349146651181094) (lf 3473751)) (node (lf 1269787) (lf 8523341855) (lf 69826572574799) (lf 15704563818)) (node (lf 1368103) (lf 1477224663142154248) (lf 17249050813) (lf 128654940913716)) (node (lf 7315365933) (lf 5570600981) (lf 3195163) (lf 7315365933)))) (node (node (node (lf 1335429) (lf 7449468967) (lf 136354006221000) (lf 3424565)) (node (lf 82814444134824463330082835) (lf 31339638497305) (lf 136904835670185) (lf 3539303)) (node (lf 2080595991) (lf 1441185969377509408) (lf 140203773485263) (lf 15704580202)) (node (lf 8486285992611741450374) (lf 120410282221763) (lf 141304291885304) (lf 139650460008506))) (node (node (lf 1351813) (lf 7583703085) (lf 122610245099727) (lf 3522881)) (node (lf 84022336846697872777953286) (lf 105016045559963) (lf 130857723322538) (lf 3424627)) (node (lf 270361) (lf 918844288368394372) (lf 132507192107241) (lf 2031761)) (node (lf 8560118009301034107016) (lf 5302214727) (lf 3547567) (lf 16913317990))) (node (node (lf 110512261243017) (lf 3691405331) (lf 7181492323) (lf 3195211)) (node (lf 1253401) (lf 1135011022429913260) (lf 139104396091565) (lf 1105925)) (node (lf 29140078370853) (lf 127007486189767) (lf 16913465524) (lf 109962437656616)) (node (lf 129205167022243) (lf 7583965257) (lf 3326223) (lf 129205167022243))) (node (node (lf 1695919) (lf 105015777091735) (lf 128108608413863) (lf 3375457)) (node (lf 120407060603027) (lf 105015911309487) (lf 69826438324303) (lf 2031749)) (node (lf 56628540153895) (lf 114912455614601) (lf 210015244632158) (lf 139650057355316)) (node (lf 12684992683) (lf 1540282755446358086) (lf 3178789) (lf 12684992683)))) (node (node (node (lf 1597575) (lf 12819243183) (lf 14899962010) (lf 3359031)) (node (lf 84672462880915) (lf 136901614297269) (lf 1117020816129196200) (lf 3539307)) (node (lf 10805829787) (lf 5033730115) (lf 9372026984762366017742) (lf 2031751)) (node (lf 10920724719606218129416) (lf 129207314768067) (lf 3162371) (lf 131954818023496))) (node (node (lf 188423) (lf 132503030849709) (lf 140202699612319) (lf 3424579)) (node (lf 100615582834835) (lf 104466222637210) (lf 1941613) (lf 3252619)) (node (lf 2617548835) (lf 1630279) (lf 141303419314353) (lf 98966247473176)) (node (lf 58827831861283) (lf 14027448519) (lf 3227913) (lf 16913350762))) (node (node (lf 147337511043076) (lf 33538661834773) (lf 7315431461) (lf 3375445)) (node (lf 119309428007063) (lf 4228341815) (lf 1135039063399170220) (lf 12080685108)) (node (lf 88253503491431971867082756) (lf 127008023044291) (lf 16712016089) (lf 16644374568)) (node (lf 1053944579064422562) (lf 941365585509941392) (lf 3227927) (lf 1053944579064422562))) (node (node (lf 401425) (lf 104465954168982) (lf 127558852591782) (lf 3514795)) (node (lf 120409073901723) (lf 140200551866527) (lf 132507192090855) (lf 1105937)) (node (lf 88859811084653856798556166) (lf 128106595131529) (lf 1720444884026638398) (lf 128655075131446)) (node (lf 12684992677) (lf 122610110881991) (lf 3457321) (lf 12684992677)))) (node (node (node (lf 873787397950718084) (lf 16040452267) (lf 1826911) (lf 3359035)) (node (lf 3556974613) (lf 136901614182553) (lf 13355938164705535475786) (lf 3375473)) (node (lf 12819095707) (lf 13356277955) (lf 9372026984762097385646) (lf 12080021521)) (node (lf 128105521160357) (lf 13758980293) (lf 3227907) (lf 131955757547606))) (node (node (lf 1237127) (lf 1080961229026328720) (lf 778321) (lf 3342663)) (node (lf 118209782161559) (lf 4094124085) (lf 7584194605) (lf 3416479)) (node (lf 87650737709102135901454371) (lf 56630687899719) (lf 9445818464107209818288) (lf 128653061865496)) (node (lf 102816082665643) (lf 16040714443) (lf 3260685) (lf 139654083887216))) (node (node (lf 918828892453732484) (lf 11363464596172608782356) (lf 1603340847549022244) (lf 3490133)) (node (lf 7969822190145161576596) (lf 4228309039) (lf 62129856929839) (lf 13422862408)) (node (lf 774711505958748292) (lf 8486466157489704943750) (lf 141303956185273) (lf 102266661453876)) (node (lf 4094042157) (lf 680003) (lf 3424537) (lf 4094042157))) (node (node (lf 1450129) (lf 1515577) (lf 132506789404873) (lf 3457381)) (node (lf 10537361557) (lf 1144019321196298414) (lf 140203907735783) (lf 12214255623)) (node (lf 100617059377319) (lf 8560262138234951729288) (lf 140203773386943) (lf 139650191573046)) (node (lf 1433647) (lf 122060287959190) (lf 3244331) (lf 1433647))))) (node (node (node (node (lf 548883) (lf 3154468903) (lf 119311441666201) (lf 3211569)) (node (lf 1812127763) (lf 3825655833) (lf 136905372803273) (lf 3424615)) (node (lf 846764701413228692) (lf 4228259873) (lf 140203773485287) (lf 14362402902)) (node (lf 127005875298467) (lf 181424653688898) (lf 141304359002361) (lf 131953878499386))) (node (node (lf 565253) (lf 3288719401) (lf 8523603999) (lf 3375425)) (node (lf 47832447000599) (lf 11584834534455804051498) (lf 130307900137643) (lf 3539313)) (node (lf 1318945) (lf 565315) (lf 1657386792662171696) (lf 1786001)) (node (lf 8560081976655523119240) (lf 1695823) (lf 3449251) (lf 128658296356966))) (node (node (lf 79790579942186610048679940) (lf 3557187619) (lf 876643) (lf 3490121)) (node (lf 6715326495144419672198) (lf 139100906021037) (lf 139104127639757) (lf 3473791)) (node (lf 1351717) (lf 118210990497987) (lf 2072825) (lf 98967321215016)) (node (lf 102816082649251) (lf 1712209) (lf 3244303) (lf 102816082649251))) (node (node (lf 1695879) (lf 11437260579666835947558) (lf 13208364209366475784230) (lf 3490135)) (node (lf 155033153003538) (lf 69823216705591) (lf 69826572574767) (lf 16107044869)) (node (lf 30239321546787) (lf 1477224663142137864) (lf 140754468831420) (lf 131953475846196)) (node (lf 90673421238059478307651620) (lf 565269) (lf 3244315) (lf 90673421238059478307651620)))) (node (node (node (lf 1597573) (lf 7449600047) (lf 136354006106264) (lf 3473717)) (node (lf 10134659219) (lf 3825541145) (lf 1117024664621465800) (lf 3391851)) (node (lf 6375596059) (lf 1441184869865881632) (lf 140203773485231) (lf 16107044871)) (node (lf 1384489) (lf 129207314784459) (lf 141304291885296) (lf 117661166649416))) (node (node (lf 1613957) (lf 7583703081) (lf 140202699612375) (lf 3547567)) (node (lf 84023517438318590189256710) (lf 103916399583387) (lf 1071986469458493610) (lf 3473779)) (node (lf 88521357631641) (lf 109964384813188) (lf 141303419363561) (lf 2064401)) (node (lf 1400875) (lf 6375989319) (lf 3383707) (lf 139653412798566))) (node (node (lf 6198790635083801870468) (lf 3959840787) (lf 6913024067) (lf 3244363)) (node (lf 10330428900450345598996) (lf 1135011022429913244) (lf 1135039063399416012) (lf 1089543)) (node (lf 3020234789) (lf 127008023060679) (lf 17249018089) (lf 117659019165736)) (node (lf 837765199746654370) (lf 12396716465226540187664) (lf 3391763) (lf 837765199746654370))) (node (node (lf 927837191354318982) (lf 101717107859607) (lf 131407143297191) (lf 3440993)) (node (lf 120409073885339) (lf 105015911309471) (lf 69826438324271) (lf 2064389)) (node (lf 56628540137507) (lf 128107668906183) (lf 210015244632126) (lf 102266795671606)) (node (lf 15906218155) (lf 12617996332616565440534) (lf 3227943) (lf 15906218155)))) (node (node (node (lf 1335443) (lf 16040468655) (lf 122060489179290) (lf 3408183)) (node (lf 1220629) (lf 101717107875993) (lf 1117024664621220008) (lf 3178861)) (node (lf 12819112095) (lf 5033746499) (lf 9372026984762366017710) (lf 2064391)) (node (lf 128104447402149) (lf 981897982156300482) (lf 3187075) (lf 16644636744))) (node (node (lf 319495) (lf 132503030849705) (lf 140202699579599) (lf 3490115)) (node (lf 118207768879251) (lf 103366643761306) (lf 7584194667) (lf 3449251)) (node (lf 2885984291) (lf 56629748359235) (lf 141303419117745) (lf 100065759117336)) (node (lf 10994520702001000833058) (lf 14966989007) (lf 3178765) (lf 139653681234026))) (node (node (lf 1417373) (lf 29140480991253) (lf 195720318304324) (lf 3391829)) (node (lf 119309428007061) (lf 4228341807) (lf 1957999) (lf 12214255621)) (node (lf 95119098552483) (lf 127008023109831) (lf 16712016057) (lf 16912810024)) (node (lf 3288703019) (lf 1080978823360118928) (lf 3277079) (lf 3288703019))) (node (node (lf 663569) (lf 101167352037526) (lf 1071984270166769830) (lf 3375461)) (node (lf 120409073868947) (lf 140200551833775) (lf 140203907735787) (lf 11275395112)) (node (lf 96218610196643) (lf 8560262142083443769540) (lf 141304358887647) (lf 131953610063926)) (node (lf 15906218149) (lf 122610110881943) (lf 3522857) (lf 15906218149)))) (node (node (node (lf 1089541) (lf 12819226791) (lf 6376054863) (lf 3391803)) (node (lf 86321931657363) (lf 1116994424628740264) (lf 13355938164705535475754) (lf 3408241)) (node (lf 14966579355) (lf 13624713411) (lf 1974385) (lf 12080783412)) (node (lf 128105521225897) (lf 15906480331) (lf 3260675) (lf 16644751446))) (node (node (lf 1368199) (lf 1080961229026295952) (lf 778273) (lf 3375433)) (node (lf 100615985488019) (lf 4094124077) (lf 1639371844329750572) (lf 3359103)) (node (lf 11208532131) (lf 56630687883331) (lf 811091) (lf 131951596797976)) (node (lf 129204361732267) (lf 14966972615) (lf 3293453) (lf 2064632))) (node (node (lf 647199) (lf 11363446580124630417428) (lf 195720318058532) (lf 3359063)) (node (lf 7969822186296669536392) (lf 4228309023) (lf 69826572574823) (lf 14362386518)) (node (lf 810740302977712260) (lf 1646665) (lf 141303956054201) (lf 109963242962996)) (node (lf 7315267629) (lf 679955) (lf 3473689) (lf 7315267629))) (node (node (lf 1712273) (lf 3825655861) (lf 132506789404841) (lf 3506533)) (node (lf 12684861595) (lf 1144019321196298398) (lf 132507192058063) (lf 12214919222)) (node (lf 127005338443943) (lf 8560262142083443769480) (lf 140754603065566) (lf 109963645616186)) (node (lf 3288719403) (lf 118761685827734) (lf 3260715) (lf 3288719403))))) (node (node (node (node (lf 9518817198302440767492) (lf 7449468971) (lf 136903762043033) (lf 3375413)) (node (lf 3422740499) (lf 3825639465) (lf 136905372803241) (lf 3457383)) (node (lf 1302559) (lf 1441185969646010416) (lf 131407411994831) (lf 1785991)) (node (lf 127005875364007) (lf 181426532761675) (lf 141304359002353) (lf 16644522042))) (node (node (lf 1122437) (lf 7583703087) (lf 69825364418639) (lf 3408193)) (node (lf 47832446984211) (lf 11584834534455804051482) (lf 131407411765419) (lf 3359091)) (node (lf 2214846489) (lf 598085) (lf 1657386792661942320) (lf 16107044881)) (node (lf 8560118005452542083208) (lf 5436465223) (lf 3482023) (lf 131956831289446))) (node (node (lf 79791760533807327459983364) (lf 3557187603) (lf 811075) (lf 3539273)) (node (lf 7895918115861830975622) (lf 139100906021021) (lf 139104127639725) (lf 3506559)) (node (lf 2751766563) (lf 127007083520195) (lf 2039989) (lf 100066832859176)) (node (lf 129204361715875) (lf 5436465225) (lf 3260687) (lf 129204361715875))) (node (node (lf 1433759) (lf 11437260579666835947542) (lf 1612345298024710182) (lf 3539287)) (node (lf 155035032076315) (lf 69823216705583) (lf 69826438324327) (lf 16107217008)) (node (lf 56627600613411) (lf 128106595147973) (lf 2089087) (lf 16644472884)) (node (lf 11879686315) (lf 186922480205844) (lf 3277083) (lf 11879686315)))) (node (node (node (lf 1204359) (lf 11879702699) (lf 122610245001371) (lf 3506485)) (node (lf 10403094675) (lf 101717107974313) (lf 1117024664621465768) (lf 3441003)) (node (lf 4228112407) (lf 1597507) (lf 140203773452495) (lf 16107233392)) (node (lf 26940786663461) (lf 120410416439491) (lf 141304291852528) (lf 126457259802696))) (node (node (lf 1105927) (lf 91882494582086001678942224) (lf 122610245099679) (lf 3359043)) (node (lf 84023517546408279781031942) (lf 105015911211163) (lf 129758144315562) (lf 3506547)) (node (lf 88521290514576) (lf 112163408068740) (lf 132507192074449) (lf 2064529)) (node (lf 58827831877675) (lf 7449862223) (lf 3178761) (lf 131957099724906))) (node (node (lf 7379382255801213173892) (lf 1482805) (lf 6913024035) (lf 3342667)) (node (lf 10330428900450345582600) (lf 1135011022027194524) (lf 1135039063399415980) (lf 1089553)) (node (lf 3557105701) (lf 118211393151171) (lf 17249018073) (lf 128654135607336)) (node (lf 1053937981860438178) (lf 132505178595529) (lf 3522835) (lf 1053937981860438178))) (node (node (lf 139273) (lf 105015642742935) (lf 130857454854342) (lf 3473761)) (node (lf 102815008776339) (lf 140200551866551) (lf 69826438291535) (lf 2064517)) (node (lf 56628540203047) (lf 128107132035269) (lf 210015244501054) (lf 109963377180726)) (node (lf 11879686309) (lf 1540282755446358038) (lf 3309863) (lf 11879686309)))) (node (node (node (lf 1597587) (lf 11745452199) (lf 14698496154) (lf 3424567)) (node (lf 29138736029715) (lf 136901614297257) (lf 1925227) (lf 3342701)) (node (lf 14966595743) (lf 5570617411) (lf 8855513644349823500462) (lf 2064519)) (node (lf 97318121824393) (lf 1053955576194228418) (lf 3195139) (lf 16913072200))) (node (node (lf 581639) (lf 132503030833321) (lf 140202699579551) (lf 3211591)) (node (lf 100615985504407) (lf 104466155389082) (lf 62129722712109) (lf 3187075)) (node (lf 2886000675) (lf 47834058006599) (lf 9445818464107210014896) (lf 109961363914776)) (node (lf 10994736874783114616866) (lf 13893198023) (lf 3195149) (lf 16644964464))) (node (node (lf 1679517) (lf 31339638464533) (lf 195720318304292) (lf 3424597)) (node (lf 6789122479188201341064) (lf 4228341791) (lf 62129856929895) (lf 12214902838)) (node (lf 99517145063587) (lf 7896134315035445444742) (lf 16711884985) (lf 139649252048936)) (node (lf 3020251173) (lf 1080978823360086160) (lf 3375385) (lf 3020251173))) (node (node (lf 1187977) (lf 855785096552431766) (lf 130857387475110) (lf 3391845)) (node (lf 837756402579759250) (lf 140200551833759) (lf 132507192090831) (lf 12080021511)) (node (lf 100616656707747) (lf 7969930299079227113608) (lf 141304358887615) (lf 16644489270)) (node (lf 15906349229) (lf 122609976533143) (lf 3162411) (lf 15906349229)))) (node (node (node (lf 73733) (lf 16040452263) (lf 8523604055) (lf 3440955)) (node (lf 810733704834072708) (lf 1116994424628740248) (lf 13355938164705535279146) (lf 3441009)) (node (lf 12819095703) (lf 13624729795) (lf 62129856946225) (lf 12215001142)) (node (lf 128104984289417) (lf 14027432133) (lf 3293443) (lf 16913186902))) (node (node (lf 1630343) (lf 1080961228892078224) (lf 663585) (lf 3408201)) (node (lf 118208171532435) (lf 33539064504365) (lf 139104396091627) (lf 3383707)) (node (lf 11476967587) (lf 56630687948871) (lf 811059) (lf 16644243480)) (node (lf 102815948431523) (lf 16040714439) (lf 3326221) (lf 17047683198))) (node (node (lf 9961593105864873607174) (lf 11363464596172608667668) (lf 1892455) (lf 3408215)) (node (lf 7969822190145161576584) (lf 8523341879) (lf 62129856897103) (lf 1785989)) (node (lf 810742502000967812) (lf 44535120437257) (lf 1153058409375531192) (lf 117659824472116)) (node (lf 4094009381) (lf 5839151123) (lf 3490073) (lf 4094009381))) (node (node (lf 1204243) (lf 31339772813353) (lf 136904835915977) (lf 3539301)) (node (lf 10805813397) (lf 1144019321196232862) (lf 132507192058031) (lf 12482723847)) (node (lf 127005875314855) (lf 8560262142083443753096) (lf 140754603065534) (lf 117660227125306)) (node (lf 3288719399) (lf 999917878962077846) (lf 3309867) (lf 3288719399))))) (node (node (node (node (lf 1204357) (lf 4228243495) (lf 136903761928345) (lf 3391797)) (node (lf 5570256915) (lf 3825639449) (lf 132506789159081) (lf 3506535)) (node (lf 2214846491) (lf 1441185969646010400) (lf 131407411994799) (lf 15436144742)) (node (lf 6715398561535624495238) (lf 120410416455883) (lf 141304358969585) (lf 16912957498))) (node (node (lf 1220741) (lf 3288703017) (lf 69825364418591) (lf 3440961)) (node (lf 47832447049751) (lf 11584834533905444192282) (lf 130857723322570) (lf 3391859)) (node (lf 270367) (lf 112713432342723) (lf 1657386792527724592) (lf 2031633)) (node (lf 8560118009301034123400) (lf 6376005711) (lf 3514795) (lf 16644882534))) (node (node (lf 79791760605864921497911300) (lf 3959873587) (lf 811043) (lf 3162443)) (node (lf 7896026205551422750854) (lf 851282596235411612) (lf 139104396091597) (lf 3539327)) (node (lf 3557072931) (lf 118211393167559) (lf 2072757) (lf 102265856147496)) (node (lf 129205167055019) (lf 7583965263) (lf 3293455) (lf 129205167055019))) (node (node (lf 1695903) (lf 11437233557518980268054) (lf 131407277777063) (lf 3318163)) (node (lf 120407194837147) (lf 69823216705567) (lf 61030076833839) (lf 2031621)) (node (lf 56628003282983) (lf 128107132035271) (lf 69826438225983) (lf 16912908340)) (node (lf 11611234469) (lf 1761367) (lf 3522851) (lf 11611234469)))) (node (node (node (lf 1335431) (lf 11879702695) (lf 14899962058) (lf 3522869)) (node (lf 10403111059) (lf 101717107974297) (lf 1080992019110232232) (lf 3457387)) (node (lf 6375858207) (lf 4765294659) (lf 140203773452463) (lf 2031623)) (node (lf 10920724719606218145828) (lf 129207314800843) (lf 141304157634800) (lf 128656283091016))) (node (node (lf 73735) (lf 97318524526761) (lf 140202699612367) (lf 3391811)) (node (lf 87421443301523) (lf 104466222637226) (lf 130857655943338) (lf 3539315)) (node (lf 88521290481808) (lf 112163609419908) (lf 141303419314385) (lf 92369177608216)) (node (lf 58827831894059) (lf 14027448523) (lf 3211529) (lf 16644915306))) (node (node (lf 7379454313395251101828) (lf 31339638579221) (lf 7181459523) (lf 3342673)) (node (lf 119307280507017) (lf 1564735) (lf 1080994218401956012) (lf 11275378728)) (node (lf 3557138469) (lf 127007486173379) (lf 17249018041) (lf 131952670539816)) (node (lf 1053944578930204834) (lf 132505178579145) (lf 3211543) (lf 1053944578930204834))) (node (node (lf 270353) (lf 104465954168998) (lf 130857454854310) (lf 3490145)) (node (lf 120407194820755) (lf 140200551866543) (lf 69826438291503) (lf 17046741118)) (node (lf 88858040197222780681601030) (lf 128107668906181) (lf 1720444884026638398) (lf 126456051843126)) (node (lf 12685025453) (lf 1540278906820018198) (lf 3424553) (lf 12685025453)))) (node (node (node (lf 1597603) (lf 12819226795) (lf 122060489179290) (lf 3522871)) (node (lf 3556941843) (lf 136901614297241) (lf 61030211084331) (lf 3285391)) (node (lf 10671579287) (lf 97322144410151951708749891) (lf 9372026984762365821102) (lf 17046757502)) (node (lf 128105521160359) (lf 14027432139) (lf 3219847) (lf 128657222615126))) (node (node (lf 1122439) (lf 797232803100295312) (lf 1144036915261587614) (lf 3227975)) (node (lf 118208171548823) (lf 1548349) (lf 7315742765) (lf 3219847)) (node (lf 3422904355) (lf 56630151028807) (lf 8892402629997261095088) (lf 126454038577176)) (node (lf 10994736881380318609451) (lf 14966972619) (lf 3244301) (lf 16913399920))) (node (node (lf 1679533) (lf 11363464596172608782372) (lf 195719646969892) (lf 3473749)) (node (lf 7969714099905612644488) (lf 8523341883) (lf 69826572574827) (lf 12482723845)) (node (lf 6641602578041397330052) (lf 8486430125394151096454) (lf 141303956185305) (lf 100067638165556)) (node (lf 3288703013) (lf 712787) (lf 3408153) (lf 3288703013))) (node (node (lf 1319057) (lf 104465886920854) (lf 136905372803303) (lf 3424613)) (node (lf 10805813403) (lf 860289795624386718) (lf 132507192090799) (lf 12080701492)) (node (lf 127004935774371) (lf 8560226109437932765320) (lf 141304358756543) (lf 16912924726)) (node (lf 8707709976289488486564) (lf 122060287959238) (lf 3195179) (lf 8707709976289488486564)))) (node (node (node (lf 172037) (lf 16040583343) (lf 6376054815) (lf 3522875)) (node (lf 810733705035423876) (lf 1116994424494424216) (lf 13355938164155175485482) (lf 3457393)) (node (lf 14966579351) (lf 111063963566275) (lf 62129722499121) (lf 12482723857)) (node (lf 6789194545579406164104) (lf 15906480325) (lf 3350935) (lf 2031834))) (node (node (lf 1122313) (lf 3691421747) (lf 193520355377184) (lf 3424585)) (node (lf 118209782145171) (lf 4094074925) (lf 132507057873101) (lf 3408255)) (node (lf 11476983971) (lf 98530627489893313900199942) (lf 679987) (lf 16912678936)) (node (lf 129204227498147) (lf 16040845519) (lf 3162383) (lf 17047715966))) (node (node (lf 1302663) (lf 846777897163456660) (lf 1612349146651181126) (lf 3424599)) (node (lf 7969822190145161560200) (lf 8523341871) (lf 62129856897071) (lf 15436128358)) (node (lf 810742502202318980) (lf 1477224663142154308) (lf 17249050861) (lf 126455917625396)) (node (lf 7315234853) (lf 679957) (lf 3522841) (lf 7315234853))) (node (node (lf 1543675923) (lf 31339772813337) (lf 136904835915945) (lf 3359079)) (node (lf 12684894365) (lf 1144019320927797406) (lf 140203907735759) (lf 13422362631)) (node (lf 100617059360931) (lf 1663051) (lf 140754602934462) (lf 126456320278586)) (node (lf 4228259887) (lf 122060220711062) (lf 3457325) (lf 4228259887))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x129a3e0c0b907f5 0x170402e47c38636 0x165435b85c08f8b 0x5b43e3c00500ba) (w 0xe3418f47c982d6 0x1f361a583f68f97 0xe3c3e7c42f081d 0x131426180588fa3)) (q (w 0x1f4e35e8610898b 0x1442c886b50b65 0x123ebc0050fab 0x164c04b85918b22) (w 0x1f6e26a84608fb3 0x16d602885970b69 0xe6c02c45c18b82 0x1f7625484af03ea))) (q (q (w 0x1f523efc2c50989 0x9623eac005029e 0x9923f0c5a10c0e 0x169433c47e38146) (w 0x1f9e07984108fcb 0x1f223f4c6a10d09 0x15ea3f5c0a7014a 0x1fbe27f87ed8b0a)) (q (w 0x127a1cdc39b0829 0x161c2bd47f18886 0x1fd610f806a8fe7 0x1fde0bb847f08e1) (w 0x1fe622184b30935 0x1aa3fdc1c9095d 0x1fd23fec50f077a 0x111400247f5877a)))) (q (q (q (w 0x11522cbc5970b2a 0xc9422b47ff8882 0x200e35e867e9003 0x1a5c2fd48058c0a) (w 0x11c2403c5e50bf7 0xa44139480988fa 0x18de35886369017 0x1b02406c34b08e1)) (q (w 0x204632f880f8d66 0xcf41f483ad08bd 0x190e2d386429027 0x7e010801f04b5) (w 0x17aa40ac5ab0c31 0x110422b45eb8d62 0x206621583fe902f 0x182a40dc6bd0d75))) (q (q (w 0x207e22b881d8fca 0xd8c2b5881b0c75 0x194a410c3c909b6 0x19c430646538d72) (w 0x1a8432b48238cb2 0x196232bc3e50cf2 0xae415145a78b4e 0x186630285ab0c32)) (q (w 0xfe2307c5a90c1d 0x168434046598832 0x19e63e986048b43 0x2096214838f082d) (w 0x148a2d2c5a50be1 0x17c635d85ab0d32 0x18142d586bb0ad9 0x178635b85e0904f))))) (q (q (q (q (w 0x20a62b683ad0ad5 0x205a415c12105fd 0x20b635d85ab0ce6 0x20be30886bd0c45) (w 0x1772418c80f0ad5 0x132402c45dd8ce2 0x19d635c86748993 0x1894303c6b90c0d)) (q (w 0x20d6198845e9067 0x175a41bc21b00d5 0x206c33448398c0e 0x20ee1a5846c8cd3) (w 0x15b241ec50d0af5 0x5f4237483f883a 0x110426d84609083 0x2116220845e9087))) (q (q (w 0x131c264484789b6 0x16ac3398456898f 0x19ca264c56b0d76 0x1acc2f748499036) (w 0x212e27685688bdf 0xad22f9c5a90be5 0x150c375484d81e6 0x10f621e8362909f)) (q (w 0x2082428c53f07c9 0x18ea410c023003a 0x1722429c67f0d7a 0x1b9a2cfc05d0b3e) (w 0xce422f45c9909e 0x19ca42ac449109f 0x8ac0c848579006 0x196e35e865a90b3)))) (q (q (q (w 0xfa232fc6b30cbd 0xb742b6485b9022 0x1fca42fc41d10bb 0x58413147f389e6) (w 0x218e198847490c3 0x1902432c4fb08d9 0x5d413946418d42 0x21a60be827290cf)) (q (w 0x11b2435c34b07f5 0x104066486d8692 0xd4c432486f8512 0x13f40c0846e90cb) (w 0x21ce0be81a690e3 0x110c3d384f10f5d 0x14c16448758882 0xe6419642c98596))) (q (q (w 0x1ad432342cb8636 0x21de04c82588c8f 0x164243cc33907d1 0x164e12285918b26) (w 0x200243dc32508a5 0x16cc028487d829a 0x21ee259887a8b67 0x1ca243fc1290195)) (q (w 0xb6c18447298a86 0xe0c24f4881824e 0x221611f82649107 0xc12443c85306bd) (w 0x7760ee888983ae 0x16522e0c5c100b9 0x12cc22945958d6e 0x1852446c4431117)))))) (q (q (q (q (q (w 0x1502447c2631062 0x1af42ea4891848e 0xf6c3eb46118c22 0xb44132489387b2) (w 0x118244bc0a3112b 0xf24293489989ca 0x135c20e85689137 0x227e272845e913b)) (q (w 0x18a2450c3950829 0xe5420745a98b52 0x228e22184548c53 0x10fa452c18308e9) (w 0xa541394125824a 0x22a626b8568914f 0x148a455c65b0c09 0x22ac12c48ad8456))) (q (q (w 0x22c605183ec915f 0x216240bc14d102d 0x1ae43534859829a 0x1a942a048b38cba) (w 0xae415245ab8b56 0x11040b584608d4b 0x22de05c80dc916b 0x53412b881d1001)) (q (w 0x22ee35986829173 0x1acc30a48bd8d82 0x217413186c10c2b 0x168435348bf85ba) (w 0x16860b4854108c2 0x96a460c16908c1 0x12c422948c38132 0x231e3608568918b)))) (q (q (q (w 0x15a22d1c6830b46 0x5343ff48c989b6 0x233611f82569197 0x233e26a844908bd) (w 0x14e2468c14d04ad 0x146425348d38b12 0x235e35e869891ab 0x19c433746bb8d76)) (q (w 0x1a84342845e8cdf 0x23661f486610d0b 0x170c02e48db8672 0x9943f582628b87) (w 0x237e42d856891bb 0x2112470c4b31145 0xb5c2b548e38672 0xce41e4835e91cb))) (q (q (w 0x1a7e350869e91cf 0x1aa2474c17708dd 0x203e2a08569101e 0x15ea475c44109b6) (w 0xd7a476c58509f2 0x185a477c3c9064a 0x1acc31f46178c56 0x1a1634286c28c7f)) (q (w 0x19da2ecc6b30bb1 0x1acc32a46778d66 0x149e11585268cab 0x9da478c5830af5) (w 0x90412b48f385da 0x23de167858091eb 0x2a42e286970ba5 0x22cc1f448f980ba))))) (q (q (q (q (w 0x215c22948fb8a82 0xc6c1ca485788be 0x23fe40e825691fb 0x22c22dfc6b50b7d) (w 0x1e8a448c8911166 0x1aa459c4410886 0x23fc46549018e22 0x240e13d88ff829a)) (q (w 0x2416120823f0ed5 0x241e28082ef0af9 0x150241bc03b106d 0xb4413146a78d4e) (w 0x242e14082471213 0xb1e02a8057058d 0x106c21f83a507d1 0x243617587f4874b))) (q (q (w 0xd541d883bd0a6d 0x1a0e41886828763 0xbe617d806505f1 0xbee02a8053099d) (w 0xa92267c18304ed 0x9ba418c24705c6 0x15c266490f82fa 0x3ec3ee44cb8996)) (q (w 0x1182266c2b5055e 0x235c33f47dd8882 0x160246bc5210cff 0x72415749118856) (w 0x245627285689227 0x245e24484010ab9 0x37248cc5030b01 0xaba48dc049080e)))) (q (q (q (w 0x12406a491d827e 0x248609e815c923f 0x248e04680f90139 0x249624484070ab9) (w 0x12493c1c7055d 0x199c2dd45958b2a 0x82413145bb80a2 0x16fc02e42098416)) (q (w 0x24a60e082ae8b7f 0x24ae25f84c100b1 0x1a2a496c11b0561 0x1acc304468b8d72) (w 0x128e25184148c13 0x1a3a497c04901bd 0x9fc3f1468f8d42 0xe3c28284a69263))) (q (q (w 0x1aee35d856a9267 0xb3249ac38f081d 0xa1c183493780ae 0xac16549398252) (w 0x23f61cc88fc8597 0x55a491c0271245 0xa40ad41578052 0x566014815882b7)) (q (w 0xcba0aec02902b9 0xac194432f8056 0xcb6015832c8653 0x4b20c4c03b0311) (w 0xa40af412d80ee 0x8e603c823882bf 0x31a04fc027013d 0xec0c340c78072))))))) (q (q (q (q (q (q (w 0x31601c80c4830f 0x1fd2061c0390185 0xdc02647f5807a 0x12e01b804a809b) (w 0x8f203bc077025d 0x1e411d412f80f2 0x1e603c82368477 0xf4a013c0270139)) (q (w 0x1ec1e8409d80f6 0x13e01b804e846f 0xd5a015c02b0655 0xf41aa423d807a) (w 0xd5601e83588657 0x248203dc07b07a9 0x74023435783ce 0xd6603983ca808f))) (q (q (w 0x112021c01d0085 0xd41a04045803a 0xcfe01a833e8683 0x5c20b7c03302dd) (w 0xc405441718066 0x2b601880ac8153 0x8b20a8c02102a1 0xc4055422d80e2)) (q (w 0xf2e01e87fc8157 0x24321e8c2991235 0xa6449243d3807a 0x1ff626a885487ab) (w 0x1f221d8c03d0761 0xc43f540338066 0x1fae22088568f93 0x122ccc5990009)))) (q (q (q (w 0x1674002459b8b36 0x16762dc8050800b 0x1422dbc5b700a1 0x171402e40518b7a) (w 0x1762e3805c8b73 0x2222dec5cd0111 0x179c09c40898b96 0x78e2ff81e28273)) (q (w 0xc5a2e2c62d062d 0x18c418b45c78c66 0xc5e31783168b97 0x15022e6c6ab0a81) (w 0x1ab42a045e78d52 0x150635785408bff 0x198a0f1c6a103c5 0x19c42e3462d8ce2))) (q (q (w 0x177e31585de8b8f 0x16f230fc62b0c3d 0x18ac09c45bd8c56 0x171635e85c48273) (w 0x22230dc6b90c35 0x1ae418b40898d72 0x18ae35c86a6862f 0x179a2e5c6b30b95)) (q (w 0x1ad42fa45e78d66 0x17de35b85f68beb 0x16c2317c6b70c91 0x1ac42e845b18d62) (w 0x166635885988ba3 0x16722cdc6970b35 0x1a5c2dc459d8d2e 0x1633380048b73))))) (q (q (q (q (w 0x14202ec66700b9 0xe400c40518c42 0x18e03180188073 0x62310c6c90031) (w 0xdc00c402d805a 0xee01d8018806f 0x6201ec03d0031 0x18400c405f80be)) (q (w 0x18c6378801880c3 0x62319c7050031 0x1c1c00c46498de6 0x199e37b80188cc7) (w 0x62338c7010031 0x1c5c00c46978e12 0x1a9e38880188d43 0x62354c7150031))) (q (q (w 0x1c0c00c46ab8df6 0x6638680188d5b 0x1aa006c00d00d5 0x44035400f801e) (w 0x11e01780468023 0x112021c02f0085 0x1b40234045805e 0x10e0368042808f)) (q (w 0x132022c06d0089 0x94025404d804a 0x13e012804e8097 0x1882014c02906ad) (w 0x1b2c016401b8036 0x960128036805b 0x18ca01bc6cd0c61 0x1b3c324406b8dba)))) (q (q (q (w 0x188636f866286af 0x19c2318c6d10ccd 0x1b8434b46338db2 0x198e37786a08c93) (w 0x1aa2333c6e90d4d 0x1b5435546718dda 0x1a8636d86ac8d2f 0x1ffa00cc6e50031)) (q (w 0x20bc18246a78296 0xa040b482630d53 0x55a355c24705a2 0xa2c185415783ce) (w 0x7ac25746ad8252 0xa1446846af894e 0xa5c3ab46b18482 0x4f40ab46b38e62))) (q (q (w 0x129c35784d082af 0xf401d84748d6b 0x1ae602a80f48d6f 0x1cca35ec0bf04e1) (w 0x1cba364c28b0502 0x1b2636487450506 0x31a027c075009d 0x47c0624075823e)) (q (w 0x18c02f84368d97 0x1b3e03284368d9b 0x114a368c2e30ad9 0x21743b546d58886) (w 0x1b6e08d80f48db3 0x15b236ec4d50931 0x1b6636c86df85ae 0x1ea370c4491131)))))) (q (q (q (q (q (w 0xe41fd407b8766 0x1abc0e546e5807a 0x1abe03483b7095e 0x12a2374c92b094d) (w 0x11d2376c1c91256 0x8740a046ef8302 0xf1c2e046f18432 0x1bce0e484cc878f)) (q (w 0x1bde1d983bb06f5 0x1ac237dc24704c5 0xb5c41386b18572 0x1c0e31586be8e03) (w 0x17442e147058da2 0x1a9e25b86a68e0f 0x178a0f1c4b703c5 0x90431547098b32))) (q (q (w 0x1aae11586aa8e1b 0x44006800f00d5 0x1bc21f47118e46 0xb443bc471580e6) (w 0xd861e483608e2f 0xaec11381ad03c5 0xb942e041e38296 0x1afc2b442e585ce)) (q (w 0x1124272880e85cf 0x8ac14283048e47 0x91c14082628e5f 0x5260a482568ef3) (w 0x2e413842bd857a 0x209e1158304901f 0x1a5242ac0b907f1 0x1d4234ac4bb00a2)))) (q (q (q (w 0x164242bc7530a86 0x1ac244cc3d907b6 0x177c34446798cf2 0x1e842a1879e91a3) (w 0x14ec1f08456921b 0x90415e43e184b6 0x246e2a187bc857b 0x187c36349218f7e)) (q (w 0x24ee278846c924b 0x116a49ec3b711f9 0x1041b1445b829a 0x44006803a927f) (w 0x250e1eb85e69283 0x251615c8127060d 0x12a24a3c3d707d9 0x20cc12c4949837e))) (q (q (w 0x179a4a5c0991272 0x1b82227c3d9089e 0x110c3cb494d82c2 0x38c40381b4929f) (w 0x17ec22781b4900f 0x1c3c2f185e50b32 0x88c099809701c6 0xa9415188f504b2)) (q (w 0xb5c15c8945060a 0x1b1c2d486bf0c36 0x182415e8241003e 0x88e36f801f8d82) (w 0x99410487070155 0x150c0a687508413 0x1b9c38785c0857b 0xc14102806f044e))))) (q (q (q (q (w 0x205431282a3060e 0xaf447a86050c0e 0x15ac11184210846 0xae42a18751003e) (w 0x1eba00fc24105ae 0xd4c4a042238886 0x100c43542278306 0x7e142801e857b)) (q (w 0x1d42227c0b90579 0x252a00fc543003e 0x7c48d45e38572 0x15b40508658803f) (w 0x17ee30986bf04ca 0xfe42fd80b90eed 0x15b43ce8419080a 0x1814303881b107e))) (q (q (w 0x9043dd82d70d62 0x19663a982850ea6 0x104192843d10dd 0x177430586410132) (w 0x1074464443d8c1a 0xf641ed85948bbb 0xa2416b85e28e0f 0x1d4c3df86590e7e)) (q (w 0x251a00fc241003e 0x111c2cb4659883a 0x205623c883a8b2f 0x1d92125c24b0b21) (w 0x7c435c7670a86 0x21be0a38706803f 0x216e212885b1095 0x2152464c7e90b99)))) (q (q (q (w 0x20c1f6491b880a 0xf1421f43dd87ba 0x254627287a6878b 0xd5a4a9c00f0ccd) (w 0x20c0714955801e 0x3c31849578212 0x18c638d800d0022 0x178a11bc397046d)) (q (w 0xd8437f45e38482 0x9ba017c035005e 0x46c20a403582fe 0x1bfe15c893886c3) (w 0x103a38dc3510ccd 0x12e4291436186c2 0x256e36d841492b3 0xb5c397c2b90e5d))) (q (q (w 0x1f3620087cc92bb 0xcc44afc3d707d1 0x178e14385e292c3 0xf1a4b1c65b0c75) (w 0x1a1442543c780e6 0xd7a19bc4ed066e 0x16c42db468592c6 0xc6c1cc832892c7)) (q (w 0x11340b2846092cb 0x209e15c882692cf 0x16ca4b4c49308d9 0x16b402247d98fb2) (w 0xc94446496b8b7e 0x1cc038852492db 0x25c63f285cc92df 0x22a24b9c51d031d)))))))) (q (q (q (q (q (q (q (w 0x25de44689759092 0x230a411c82307c9 0x53447049798512 0x25ee30587e511c3) (w 0x237a43bc28710ed 0x6d246fc4e1066a 0x1c820dac13303aa 0x1b6039806d06c6)) (q (w 0xe20eac4f108dd 0x1f6a390c00f0022 0x91412c47db8892 0x81c1334095812a) (w 0x43c3e2426784ca 0x30a4bec3ab021f 0x90c315497f822e 0x51c3ea4981888e))) (q (q (w 0x111c12185e68fab 0x26164b884529307 0x95a4c3c2ed055d 0x182422a89898a7a) (w 0x25c4470498b8cee 0x19d434d498d8886 0x114c4c8c8ad131f 0x6ca4c9c44309ae)) (q (w 0xad24cac203026a 0x184a4cbc2b103d2 0x184a3f0c2650fc2 0x53c45149998c56) (w 0x266e08a812c9147 0x1f5a4cec11905ed 0x140c2be499f8646 0x262c31383049343)))) (q (q (q (w 0x22c24c5c14d0456 0x22be1eb8099115e 0x208a4d1c22b031d 0xc94400825b0a76) (w 0x10f412d4823829a 0x111c2c8443d829a 0x17a40a849a5888a 0x13c440a49a79132)) (q (w 0x26ae16e82629353 0x237a4d6c1c70951 0x100c1fc4425884a 0x251616a894491bf) (w 0x168626a84490b41 0x3c420b84a50569 0x26c605383ec935f 0x23ea188c3110705))) (q (q (w 0x8540e649b38882 0x13a42df49b5855e 0x61e0c38474936f 0x19c221ec0990879) (w 0x2c00480070a86 0x2c00480070cce 0x262ca897c800f 0x9ec16d80a704c9)) (q (w 0xbbc15a400b847e 0x87c17f40a7838e 0x25f61d5845e8b2b 0xad2021c9630085) (w 0x25c2de4963838e 0x26e60bd84728b7b 0x4e609c82bf036d 0x6de15f888904ad))))) (q (q (q (q (w 0x522444c2ef055d 0xf242924149857e 0x217a4dec22b1377 0x147c185485f8d82) (w 0x9241ed862a8a3f 0x81c0fe83048493 0x27060c48276937f 0x6224e1c16104ed)) (q (w 0xbb42c049c58436 0x1604295857e938f 0x272e10882389393 0x273620783bf094d) (w 0x273e1c784f5094d 0x17024e8c5850afd 0x14cc0d449d385c2 0x14ce272856a8353))) (q (q (w 0x534411853d1001 0x275632f86589047 0x23fa4ebc0c104ed 0x11824ecc2b90482) (w 0x8f41ff49c39386 0x277621683f893b7 0x277e15f814f04b9 0x195e19286571045)) (q (w 0x24e2411c47b1081 0x16142be4939859e 0x26b628389ac93c3 0xf5c4f1c0990cad) (w 0x51c121825a93cb 0x16640f085b693cf 0x97429e824508aa 0x5344f3832304b6)))) (q (q (q (w 0x1f5a12ec3d707ca 0xfb20a2c14b028a 0x1f520a5c3ef0756 0xb842b743ef8646) (w 0x1adc31047d5884e 0x11d24f4c4d309b6 0xe9c08749eb8a06 0x27a600389e8821f)) (q (w 0x3d20f3c1e70395 0x16bc02349ed81f6 0x277c2d7c0cd0b6a 0x1f7a4f7c0990252) (w 0x1c26247df800e 0x1660038058898b 0x24aa263c007098d 0x1c266492b800e))) (q (q (w 0x1ade00386b6899b 0x1b9201ec0070079 0x1c01d46e5800e 0x18e00380628077) (w 0x17a01cc0070071 0x1c374405f800e 0x1b3600386cc8dd3 0x1bca030c00700c1)) (q (w 0x1c37646f3800e 0x250600389408ddb 0x1c82113c007044d 0x8a42e04007800e) (w 0x8fc13d82628e43 0x26ce11f89b293e3 0x27ce3c389090eed 0x3c00680110d2d)))))) (q (q (q (q (q (w 0x5ec237471d8e3a 0x115a4fbc47b13eb 0x262633b86091312 0x12b24fcc2450fad) (w 0x271413849fb8392 0x12cc24c49c584e6 0x37404580c693fb 0x263c229408b81be)) (q (w 0x27fe1e483250a42 0x236a500c0f30829 0x3cc1594a0387ae 0x9dc0cb8270940b) (w 0x281e0ed8304832f 0x10fa504c08f0821 0xe44207451f8a3e 0xe9c1d685209417))) (q (q (w 0x28361128720874f 0xfb2507c4270f89 0x962086c56d021a 0x197c42f4a11847e) (w 0x284e18e823c90bf 0x1aee26b86bb1159 0x251a394c7290e59 0x1182396c6c10cbe)) (q (w 0xb7422081690d06 0x28560af81408d07 0x285e21182e10ad9 0x8b21e2c4210789) (w 0xb8441f41d983b2 0x24fc228889a9433 0x17bc31f869f0322 0xf2421f866b0cda)))) (q (q (q (w 0x10414581290456 0xa2e45e856e8083 0x21ea498c23f1261 0x12cc290869d0cee) (w 0xdf243dc3c90886 0x7fc116493f8912 0xac20ffc3070616 0x5d41374a1b881a)) (q (w 0x287e0e484a8943b 0x212a1bac83506e9 0x5407a48358842 0x288e26f85c09443) (w 0x2332512c2ed04dd 0xb8c37d48cd84f6 0x1efc32c879c944f 0x250600789409453))) (q (q (w 0x1e9a41bc729106d 0x1dd2515c75102fa 0x1ada516c7770a86 0x1ca40068011001e) (w 0x1882436c86d145f 0x1ca4007800d0022 0x25fe047897e8c43 0x284a0f3c13d03cd)) (q (w 0x1cc0874a13876a 0x43e27e89f680e7 0x1aba44fc449113d 0xa140a446af877e) (w 0x276614289d88293 0x22ba4fbc44313f9 0x159400f427f84fe 0xfbe01083ee915f))))) (q (q (q (q (w 0x262a0a2c0210289 0x1a4289498b850a 0x12dc45145118a22 0x9fe11f827e8a27) (w 0x264a451c24d115d 0xa2421e48af8966 0x25063948940887b 0x1240d34993843a)) (q (w 0x15341de83f693fb 0x28c6219857f0b02 0x1b94003855504e5 0x20dc0078011001a) (w 0x28ce39482f505e6 0xcb251ac11d0fe9 0xde61bc837b073a 0x236c00a879506aa))) (q (q (w 0x154c14b804b0d96 0x9bc13b82950aaa 0x1e741eb87a90882 0x155639484190a86) (w 0x3c008800d0ce1 0xf543ca46cb8e52 0x23844b6875311b7 0x28e61ea873e946f)) (q (w 0x27fc2f187530f2a 0x1104176878713b2 0x276616784b309aa 0x4a43f186110195) (w 0x9ec11f80a30132 0x24c451b873e8147 0x15042e686170fca 0x8fc167844107ae)))) (q (q (q (w 0x1f8e1a383f68c23 0x87c28a4a378866 0x28f621587a09477 0x100451b8a3b0af6) (w 0x18443ce89ff0f2a 0x15143b389d9145a 0x12cc3d484d50882 0x18462a187b70f62)) (q (w 0x1d4a4ecca3d0afd 0x9fc39f83d51206 0xae43c34903847e 0x1d9c15b82af146f) (w 0x1e5251fc5430a8a 0x236451f83391206 0x1e742aa83d7145a 0x145410c821d13b2))) (q (q (w 0x15f42bf8419077e 0x1ec426a84b30c22 0x1edc22085450ece 0x21e2308c5430f52) (w 0xce419283c90d0a 0x28e43a9490387ae 0x28e611f88fa93b3 0x2374498827d13b1)) (q (w 0x8fc39587130dd6 0x1b2c21887a093b3 0x15f42858509147f 0x199430b89d9059e) (w 0x5344b988ca93b3 0xf54230875304fa 0x22c44a3873f0f92 0x1f942d287e913b2))))))) (q (q (q (q (q (q (w 0xf5c220872b0dd6 0x173420c89030f2a 0x106451c833d0676 0x22c61eb823f0882) (w 0xc941e4888708bd 0x1d4c1ea87950672 0x28c15c873f0d56 0x142436582f10f0e)) (q (w 0x15ec16784d3043e 0x28e22088b10afe 0x114c22f851d0609 0x191433a88030b52) (w 0x11041af863d0c76 0xcc451e83f68c8b 0x1e5419283c90c8a 0x178c39f840507aa))) (q (q (w 0x15f2322c27b05a2 0x22c617788878a16 0x15fc51884350d95 0x14242bd49738a86) (w 0x19143c344338866 0x25cc36582f10c8b 0x27662a285430ece 0x10cc4ec88b10c89)) (q (w 0x15143b380a30f3a 0x22c451b46458a86 0x1b2c1788a369163 0x150c3b388b112e6) (w 0x1182458c4330a8a 0x16943f4818f0a3a 0x53447f82570c16 0x19143a9816904fa)))) (q (q (q (w 0x8fc051879d1162 0x150c22085450ece 0x15f428589728147 0x221a28ec4331466) (w 0x23d43c3464585e6 0x1a0415a82790c0e 0x46c3ee813f04e2 0x1b2c0b08189023e)) (q (w 0x15fc26985090aaa 0x1ddc322851d0afa 0x18443d487b70146 0x15143b38753029a) (w 0x20cc41348878a86 0x1e1c14288278d62 0x1d4c44382cf05da 0x28c3bb85450ece))) (q (q (w 0x150c3d487b70c22 0x1cfc48188da910f 0x14242bd85e30832 0xbd417686cb0f0e) (w 0x1e742a28767059e 0x22c632285430a3a 0x9c4284811f1325 0x22c42be857f04de)) (q (w 0x247451b48b1852a 0x134c28485550312 0x15143b3857d0afe 0x221c15b86450a3a) (w 0x184405187771162 0x14762a187a90f6e 0x221c28e82ed146d 0x184405187771162))))) (q (q (q (q (w 0x15143b387a90f6e 0x10bc3d040a38a86 0xbcc36584ff0af6 0x1e7228ec54305ea) (w 0x185c46e4555947a 0x23ec2a0833d0676 0x9ec2aa861187ae 0xb3c39587130dd6)) (q (w 0x15562208419047e 0x1b2c08c84110f41 0x15542bd821f09fe 0x150c3b3851d145a) (w 0x140451f451d8a8a 0x14742be857f077e 0x28e2a187a90146 0x51c26a813904ad))) (q (q (w 0x1f242cc85fd0fba 0x251c2e1805d014a 0x197416882d905b6 0xcf419d860f0fd2) (w 0x15042e6862b0c22 0x8fc1eb84411366 0x404166405d84f6 0x1ca40e384cc8273)) (q (w 0x3f402480da85b7 0x28b203bc12d00ee 0x15143b3827100ba 0x106439587130dd6) (w 0x21fa266c5430f6e 0x9ba28ec099050e 0x1f4063855582f2 0x10bc3a985910d96)))) (q (q (q (w 0xc8c3d0825d0b66 0x1bac1f289e713be 0x1e741eb872b0e26 0xfc42c425d823e) (w 0x24c49780df0ea6 0x1bdc365403f84ba 0x1d4c137804902f2 0x24e13d82850eee)) (q (w 0x1e1c22982b90a3d 0x3fc07b82b107c6 0x97401f8123025a 0x19ac28e873f0126) (w 0x181c2d285df0b52 0x199432f86750ca6 0x47c4a3865d0cc2 0x240c3ca84cd0142))) (q (q (w 0x11042a287670f3a 0xfe20c85430f6e 0xfa049c8c9119d 0x153c2a58577147a) (w 0xfe2a185870a9a 0x1f5a12ec2cb081d 0x51c0a780970b8a 0x103c22b83e506fe)) (q (w 0x18f431d86750ca6 0xce419283c906be 0x2721afc3d70882 0x103c04ec3af072e) (w 0x147e0e182ae899b 0x85c36545c585de 0x177e2c084a9023a 0xbbc268805301e9)))))) (q (q (q (q (q (w 0xe5428585810bbe 0x177e08b86cb011e 0x15c07a82cd0b89 0x1b2c01285df00aa) (w 0xfe42088117011e 0x103c1da831d06aa 0x9742a2837306fa 0x152c2a687a1099a)) (q (w 0x28c2c387a9007e 0x284c20740258a86 0xd7c3ce835587ee 0xfc3d080250f2a) (w 0x28c2c3854d0f6e 0x1d9c37587130e56 0x962a185450f52 0x1e394800d000d))) (q (q (w 0x1ca42bf8a350af5 0x28e04780f4807f 0x1d121afc97f0821 0x1d1a1bec27b050a) (w 0x9ec44a454d829a 0x1d6412387568b8b 0x15142a187668bbf 0x21fe1c8832a90b3)) (q (w 0xaba443c1810281 0xb34157489583e2 0x11b41dd88369163 0x15c2464c12108de) (w 0x11ba46dc62b0d7e 0xc943f548dd830a 0x25ce2008a1291ff 0x9c2464c4771191)))) (q (q (q (w 0x17a4d9c11f0242 0x17a4ecc0ef099e 0xebc11b40af815e 0xebe27f857a846f) (w 0x28c64ca85f50b65 0x27f2519c1190821 0x3ac15949fd890e 0x28e60908a32946f)) (q (w 0x1602051c1170145 0x2fc13b4a3d8a1e 0x2036240880c947f 0xe4a520c47f08dd) (w 0x17721c9c3b5063a 0x25622eec7e90d86 0x8640e549598452 0x15ba521c4ad094e))) (q (q (w 0xa2c4214a4585ba 0x22f43ee428b89b6 0xc0412b4a478ade 0x17cc3078263031e) (w 0x115c339867d0fa6 0x9f40b48441029a 0x24b6090892c8603 0x11ba524c3b9081d)) (q (w 0x1ca41398471146a 0x1ca40088954946b 0xffc20180c292ab 0x13142544a4b87ee) (w 0x101c0254a4d8e52 0x1ca423e837706e6 0x294616e87b8949f 0x1ca421784311201))))) (q (q (q (q (w 0x1ca400889529203 0x256143809492a7 0x22da529c293101d 0xf423948b78526) (w 0x25040068011001e 0xd242394a558e52 0x704075805894af 0x296639482af0562)) (q (w 0xce1ec83db0065 0x13123efc7290fbd 0x1ca402c44c58e52 0x1fd639487f480b3) (w 0x12a026c7290099 0x1ca41e5404b8e52 0x131e39484c68797 0xf4a495c7291255))) (q (q (w 0x1ca400843d38e52 0x36394800c8023 0x1ba2007c729001d 0x1ca437946e98e52) (w 0x1bb639486ec8de7 0x32113c729044d 0x32394c4f509ee 0x15f42bf8219077e)) (q (w 0x29760de82ae94b7 0xbfa0f0c1e1140d 0xb0c02c4a078306 0x143c2be4a5f858a) (w 0x298e240832a94c3 0x1b820e2c1c5001d 0xf1a2d1c4e50b46 0xb0c49448819102)))) (q (q (q (w 0xa5c14a804a9253 0xc14419825694cb 0x3ac1c580589067 0x26da533c411081e) (w 0x102406d49b789d6 0x143c0034a69809e 0xbcc1374a6b8a1a 0xa342aa4a6d830a)) (q (w 0x6940f6823894df 0x3c3504239834e 0xf2350c011001a 0x29c61a88353001a) (w 0xffa146c28d121d 0x10d621a80c108d6 0x29ce27d84fd000d 0x29d600680110cc5))) (q (q (w 0x28ba53bc99308e1 0xd4c1e982e905d6 0xa4c02780d687a7 0x275e17a89d694f3) (w 0x129a53dc3510079 0x2d413a4a7d8722 0x5f440640b585ea 0x295e2868a5694ff)) (q (w 0x2ee17a80bb04ed 0x2d252bc48114ad 0x14044f040b58526 0x24b40f481cc93c3) (w 0x26420f4c11b056a 0xa7a540c8e10966 0x4a40214a838162 0x24e2248092950b))))))))) (q (q (q (q (q (q (q (q (w 0x118253ac00f14e9 0x31a543c16709ce 0xbfa544c117011e 0xe2c3744a8b8436) (w 0x4041594a8d80b2 0xb1402c4a8f81d6 0x2a4e217825c9523 0x1edc3df89770f61)) (q (w 0x5040c18a8a952b 0x2a5c09d8474952f 0x5040ba8a8a952f 0x5542a44a8b80ce) (w 0x158a0aac48d1516 0x2a5c0aa8a8b8b1a 0x10541df82ad0552 0xac1b28067081e))) (q (q (w 0x55654980170596 0xf0254bc41d0f35 0x1ea21e0c9fb0a22 0x150c3df87b10b46) (w 0x144620c814102c2 0xab4288854502bd 0x2272288c9fb082a 0x1ec425984531092)) (q (w 0x21263db87bf0f3a 0x11f424485110781 0xac02b839d06ca 0x2a4c00b832d0596) (w 0x17743fe415582aa 0x1efc3ce87b10f52 0x1efc20e879c8783 0xc0611f83008a23)))) (q (q (q (w 0x1ea43a987770ece 0x1e541e087b69527 0x234e03c88d28783 0x1e9c52384e50f5d) (w 0x2a6616781610f7a 0x57c54dc5470f75 0x10642178a990282 0x27ec20a840f055a)) (q (w 0xac02b8479090e 0x55400b832d0596 0x2a76241802a9533 0x5560aa80171532) (w 0x13244a8c9510f5d 0x1b042b644c99166 0xbf421784129533 0xcb4165805501ea))) (q (q (w 0x1a403380170026 0xf5c3cc415582aa 0x1d8c2f1873a8f33 0x11242304a9f8f06) (w 0x37407e80269543 0x22343d84aa381b6 0x7c3c24aa58f6e 0x2aa600f8786954f)) (q (w 0x3a07cc0f901e9 0x1052555c2f505e6 0x104a556c01301ea 0x2ab4557c1210232) (w 0x206c2b687bc955b 0x1545564ab18ce6 0x2ab600b832d0596 0x2ace10f82170951))))) (q (q (q (q (w 0x1ed43a888af0f5d 0x2ad61548414915f 0x10542c682a90ac5 0x151c0a0815f090e) (w 0xbbc0e188370f76 0x1eda55bc121001e 0x2a9255cc7b10966 0x1efc2b686c10cee)) (q (w 0x285255dc419154b 0x12242418abb0a8e 0x20dc0e182ef156e 0x27ec2078121001e) (w 0xcb4165802b00ae 0x55400b82cf0642 0xbc40074155955a 0x70c0a04a1585de))) (q (q (w 0xd9418c802a955b 0x2af61ce8538956f 0xe761b6839d065d 0xac19780150d71) (w 0x1ec444587b6957f 0x120c2bb85889583 0x84410f839d0a72 0x11d2561c065157e)) (q (w 0xf5c2d04ac5956e 0x1ddc3a9879d048e 0x1e1c3d887a90f6e 0x10ac3dd847d0912) (w 0x16860328abf05e6 0x1efc42c88a30f0d 0x1eec564c489158f 0x103c2d08065157e)))) (q (q (q (w 0x3e22d0c2cb082a 0xf5c4c6408d811a 0x103c56185a081f3 0xcb22d0c2cb082a) (w 0x151c16380fb1442 0x288603285770ac6 0x3ec0ac825f154d 0xfec13480a300a6)) (q (w 0x5660468487086e 0x22bc3d9888d0f71 0x222c3da425f9562 0x15b436086770f5e) (w 0x2b1445982698f7a 0x2adc167832102b2 0x106410d821f00d2 0x288417c8abf06de))) (q (q (w 0x55420a85a1081e 0x16842a180650596 0x1ec4221884882b3 0x3435c832c85f3) (w 0x1ae620a85a18022 0x2abc17e82cb0f9e 0x16220acc1590596 0xc8455d85390a96)) (q (w 0x22143ba4589873a 0x222e3de8a990c2a 0x224a446c27b0ee9 0x168c391851302d6) (w 0x1dd43d3823f1562 0x172439387bd0f5e 0x223420c888b0062 0x151c2a1886b08ea)))))) (q (q (q (q (q (w 0x844174840f0b12 0xb3c10f821b05de 0xc60ac82cb156e 0xb2c55787cf0d95) (w 0x152c03c85388b13 0x4402b840f077e 0x120c242802b065e 0x1eec1658aaf073a)) (q (w 0xc84552488b8062 0x11fc0c348af8832 0x222c457825c830f 0x162601882cf0b12) (w 0x1b32445cab50ac5 0x105407988af8dca 0x2886165802b06de 0x1cf454cc28513c9))) (q (q (w 0x35c3c987510f36 0x11ec23a804f04da 0x1e6c2728a0284db 0x1ef43d387af0f26) (w 0x10241368a039166 0x56c0fb426d956e 0xc9c24380591563 0x248c096886b04da)) (q (w 0x10a415682a901d6 0xbfc5108011082a 0x2abc0aa852b0a62 0x15dc20c85470062) (w 0xb2c2c4840f1116 0x15dc2c6403182b2 0x1624018840f1116 0x222c2a581590596)))) (q (q (q (w 0xc616581590b12 0x5663d884e50f51 0xcaa136c08f0189 0xf2298c3650632) (w 0x34372434d869a 0x288621485898022 0x1df43c1841d12ed 0xc6c0314ab58f02)) (q (w 0x1a417b4abb91fa 0x1a9612086a49587 0x1e143b282410549 0x2b1628b8a2e854b) (w 0xffc1fb840512fd 0x341db8a009597 0x1f9c55d840e959b 0x22f645e85329577))) (q (q (w 0x1ae2567c21f094d 0x1abc2074ad18596 0xb2c5578acf15a2 0x32357c1550062) (w 0x1f0c0304acf926a 0x11f428c47c3843e 0xac03186670906 0x129c2bc83bf0022)) (q (w 0x2abc500840f0f86 0x1abc01881550596 0x55623a88b28063 0x1ea43db86ab0ea5) (w 0x15e615c87870eee 0x1e743d487fd0f6d 0x1e72355c7b10f2a 0x47400346af87ae))))) (q (q (q (q (w 0xab615684168f87 0x2882557c42b07ed 0x8440fb4ad1801e 0x120c1944ad3842e) (w 0x1e9427287ac8653 0x136c26b87a28f5b 0x11e401547a38f5a 0x250400382768f5b)) (q (w 0x10c421786b895ab 0x1eec4e489e10596 0x5343b346b98062 0x2b6616b878095af) (w 0x1e1a56dc4e511c9 0xefc4694add85ae 0x46c1fd843700d2 0x105402a80570146))) (q (q (w 0xdb4243832d0596 0x1ae4015836f06ca 0x61413b436d84ba 0x2b7e08d808c91a7) (w 0xfec21b80691381 0x1b6c009811b0146 0xb2c20a832d00aa 0x2b8605183fa9383)) (q (w 0x241413e82e30c21 0x1d443ba87a70f36 0x1b9c38787270f0a 0x1ef457085470eca) (w 0xd9420c80311382 0x11e435c88b3090e 0xcb4165841500aa 0xdb412e802b06de)))) (q (q (q (w 0x177e48285de86db 0x1e743d488790f29 0x21e64a4805e8d73 0x10524a9c00d12a5) (w 0xe24e0c40f15be 0x2a0e13b826f1506 0x39c077887900b1 0x21e6165836081cf)) (q (w 0x12a2521c0131485 0x249415141c5838a 0x2b8e16e876a95bf 0xd8425387290db5) (w 0xb2c02a840f082a 0xaa1b6c36d065a 0x163c2be4729890e 0x2b9e1dc88fc95cb))) (q (q (w 0x103a574c88d0ec9 0x11d2573c58115ce 0x9b2575c50f02f6 0x5e413782770526) (w 0x10641908a9484db 0x9b61368ad4952b 0x12a256ac0ef00bd 0x1dba0ddc50b0376)) (q (w 0x1e0a576c77f0da2 0x2bb426d87730da2 0x129c10c84ac8da3 0x1e6c07c87b495df) (w 0x177c3b287af0ea2 0x73c11081850a8e 0x1204287812f0dde 0xcb401585a100ae))))))) (q (q (q (q (q (q (w 0x10ac47e84150a62 0x9741b68031085e 0x151c55340f98f76 0x1eec0158481025f) (w 0x25dc3b940f981f2 0x1743da45318ee2 0x1c9c3d38a2d0f36 0x1763b286e70e1e)) (q (w 0x172578c27f0e79 0x10bc215826d0a8e 0x270c3d3405d8832 0x1b0417188bb0a62) (w 0x9a43d18569156a 0x17457088b30f7a 0xb2c02a84150146 0x12341b78365065a))) (q (q (w 0xc419080f90916 0x1eec12e841906da 0x105452180f480bb 0xcb4165805500ae) (w 0x1ada02ec87900ba 0x1dca07cca2f0dde 0x1840e5426985a2 0x9da1b6c05301d2)) (q (w 0x6ec02c453182fe 0x14820ddc00d01d2 0x23f20edc52503b6 0x1ade2088415085e) (w 0x15a243cc38f1399 0x45c20946d18da2 0x273654b87bc9387 0x1dfa4e1c11f1385)))) (q (q (q (w 0x1c5c3c44a4385ae 0x1e0c45187628e2f 0x2b862728a42956b 0x9d64a0800704e9) (w 0x2b662b68ae115b1 0x1e52570c2d70ef5 0x1ea43ce87b711ce 0x242e0b4890a91cf)) (q (w 0x135433a869b0a45 0x1d4c3d88ac10456 0x22cc55c87a90f6e 0x53440f86b095e7) (w 0x1ea43a987670882 0xac24487870a8a 0x17240fc05d0642 0x11f40154af58a86))) (q (q (w 0x17457a881f15ef 0x2bbc43c88d480bb 0x235626d8682903f 0x1ea43db87530eee) (w 0x1b3e03486ce95eb 0x1462062c9c30189 0x3a4e1c4a715de 0xb743ba4aad955a)) (q (w 0x3c0bf8aac95f3 0x2bf62a28a9a95f7 0x1dba57fc1c90569 0x29443b94b0185ba) (w 0x18c02f8ac494a3 0x2b5c3a94b0380c2 0x64e0c9822095af 0xa142728989118d))))) (q (q (q (q (w 0x1ebc4e688c7829a 0x1ef43a887650f4e 0x10bc3788514960b 0x1aaa583c57f0afa) (w 0x3e2355c8e710a6 0x10bc3338aad08ce 0x19244bb866288cf 0x60400746638032)) (q (w 0x25dc5284853955a 0x22943d787bd04be 0x198c4298419077e 0x103c0af841908ce) (w 0x15c2408a0106c2 0xcb401582cb156e 0x97e02e8afd0642 0xcb61dd83bf08e9))) (q (q (w 0x119e45484d70be1 0x280212fc7ad04bd 0x17c602e86670596 0xad2331ca010ccd) (w 0x72400787ad81e2 0x97c49989ad0be2 0x1dc212fc05d0062 0x3ac02c45f185ba)) (q (w 0x22a620784110732 0x280e20c84291405 0x17455d893d0cc5 0x1dd4578879a956f) (w 0x2a26544876501ae 0xadc096802704da 0x10bc00781c3055e 0xd945578ae70832)))) (q (q (q (w 0x1234245836f06e2 0x4c12f8afd0062 0x1adc07580f1156e 0xc45734aaf80ba) (w 0x8840bf8a9295cf 0x70c15782cd0462 0x3ac19089010a02 0x2784007417f8d6e)) (q (w 0xc4573842f02fe 0x3c455b825f15fa 0x5fe557805d0d6e 0x70c0b982330441) (w 0x25943e7800f0a02 0x3c4557817f090e 0x2adc02e80310d6e 0xabc16187ba82ff))) (q (q (w 0x15a20dec8a9037a 0x6640a042318f46 0x2ab24b2c17504de 0x25fc0b9892f0332) (w 0x2a2421483fb001e 0xdbc246812d12ca 0xadc20c836506e2 0x122c1b080270556)) (q (w 0x24f420a80eb0026 0x2bf412f8ab7037a 0x1c8a009c05d0062 0x4c545419987ae) (w 0x2adc01881bd152a 0x6f2009c17f00ba 0x6f602e8ab70062 0x1ebc3a888c70f4d)))))) (q (q (q (q (q (w 0xc8415b87bd0eca 0x274c26443658832 0x168c0a68167057e 0x1ebc3a887a7160a) (w 0x1b9c38787270eca 0x55c55683a30852 0xd94157891d0f7a 0x2adc57e80310642)) (q (w 0xd8420c825f02fe 0x1ca402e81bd127a 0x1bc400740138026 0x1f9c0f886670de6) (w 0x103c1c78031055e 0x299c0e0841101e2 0x2420abc01300ba 0xaac2564167823e))) (q (q (w 0x59c566417f882a 0x71c02c81010cce 0x103457f82b50382 0x286c331416782fe) (w 0x244c0ab805d0062 0x6f6009805d0062 0x6f40bf839902cd 0x4c02e803102ae)) (q (w 0x55e50086708027 0xc402e89131436 0x103c1cc8a5882cf 0x174018854302ce) (w 0xb2c0bf41678026 0x55a0b3c16700ba 0x22cc4244157927a 0xeec1df842908ea)))) (q (q (q (w 0x247415781c3001e 0xd841908a9d02ae 0x147c007417f927a 0xd840bf842f0ce2) (w 0x22a20bfc93d1402 0x150c0bf8abb14ba 0x59c009805d0062 0x3ac49b832882ff)) (q (w 0x4c0bf893d082a 0x6f60b3805d15fa 0x15a436086771581 0x6f445987bf0f46) (w 0x59c57b84190642 0x161c48341bd8026 0xac244815e84bf 0x2bdc2a58b0703e2))) (q (q (w 0x6f4217800f04be 0x4c57e803102ae 0x5fc0b3893d06c2 0x974009854300ba) (w 0x21e457780108027 0x2af402c402b86c2 0x1dc202ec1b90432 0xefc29c415790ba)) (q (w 0x6e415741678766 0x176106805c82ff 0x59e008807902cd 0x64e0dc819303ed) (w 0x1b520dec1790441 0x8363d787b512ea 0x124a155c2b703ed 0x20b42b4432995d6))))) (q (q (q (q (w 0x1d443b284e5029a 0x121c3de87af0f4e 0xac20c8321065e 0x4c18d87bb0a8e) (w 0x1664124816e86cb 0x144c0a385b70bd6 0x1b0435f86771002 0x1d9427285a30ad2)) (q (w 0x1ebc3de87a70f26 0x7e4373870f0e4e 0x12440c58a030022 0xc344598365064e) (w 0x151c01583610832 0xc36009831b0f76 0x12cc106436588f2 0x1632106c7af0f6a))) (q (q (w 0xcbc161856306ca 0x105407587bb00b2 0x11d21b2c0130636 0xe662b1852b136a) (w 0x14e21d9c56102cd 0x13f423a820f0ac2 0xc3423d83990766 0xd8418c80170062)) (q (w 0xc6c3dd839d0056 0xc36009836500ae 0xe6610a821908e9 0xe7622184d713fd) (w 0x1ef43c987b50966 0xd94193830d0f5e 0xc36009831b0056 0x8bc2b185730325)))) (q (q (q (w 0x123419380590586 0x1620c9c9e10916 0xdc41938a890556 0x854107818506de) (w 0x11d44cd849302b6 0x27840c9850f15d6 0xc34217842b0022 0x106418c80170062)) (q (w 0x151c00a802706c2 0xc6c20a80eb0f76 0x2b642b441938026 0x16142438aa6841f) (w 0x105455f858d0557 0xae43c2430d86c2 0x9b4193ca890eca 0x6141934365891a))) (q (q (w 0x15cc2d0836508ea 0xaac186842f0856 0x151c55f836f06e2 0x1b6c4f680f70ac6) (w 0x1eec20a83611382 0x5401884190326 0x64e00983190636 0x1ec2155c7e91299)) (q (w 0x64c207430d8886 0x55a0c9c0130636 0x10520abc56909ca 0x97c0084327957e) (w 0x152c0b34365885e 0x59e242843700d2 0x152c2a2805d1161 0xc40b384290022)))))))) (q (q (q (q (q (q (q (w 0xd841b2841501d6 0xcbc02b80130636 0x64c2a181930906 0xcbc02a895a80bb) (w 0x1740c98483002a 0x1ce202ec0130636 0x1d343cb876113ca 0x22cc22941678f1e)) (q (w 0x8c436086771572 0x5c0c387bf0642 0x11fc1e041878632 0xe743ca43658912) (w 0x11f4027436f8f62 0x9c062818901be 0x154c2a2827104de 0x5c00a81870aa2))) (q (q (w 0x10a420a80eb1336 0xc6c1b08011077e 0x4421483650832 0x9ba062c31b06c2) (w 0x37c15780c3042a 0x15141fd8027059a 0x13c02b85510aa6 0x11f45794187865e)) (q (w 0x5419081870313 0x1a421b899b0632 0x2a941b78a50830f 0x155218cc7bf1572) (w 0x61c2448319052a 0x64c0188321018a 0xd8402e84190056 0x4c18d841501d6)))) (q (q (q (w 0x1d4c21e873e818b 0x152c53041878f2a 0xc840c4848f0633 0x122423f86aa86cb) (w 0x10bc215801106ca 0x64c0188321018a 0xc6c1b0805d0056 0x10b400840318026)) (q (w 0x31619082f90852 0x1eda17cc065064d 0xbe2193cab906de 0xac0c980c51592) (w 0xc402e80130636 0x1b6c02a832e818b 0x12240c442f98d6e 0xc8401880c505f2))) (q (q (w 0xc6c0158193002a 0x1d9a015c05d0026 0xac2074031830e 0x4c18d81930a86) (w 0xae18087748027 0x1d243c6890b0ed9 0xe41fe405d8ef6 0xb5c38b40c5807a)) (q (w 0x1d4440b8764830f 0xac3a841898f4e 0x3c420b402b8f4e 0x227c3d741938022) (w 0x7c416642f98f4e 0xc6e1c680108603 0xcbe008800713b5 0xffa16dc4f705b5))))) (q (q (q (q (w 0x2acc16d43659426 0xdc6559892686df 0x103c075838900b1 0xd0c18f438d8822) (w 0x12a410e8518873b 0x27ec0e48141071e 0x2acc09089528767 0xbac174800e8783)) (q (w 0xebe21783ae87fb 0x280221ecacd0fcd 0x2be43de448f872a 0x294426d8b008a3f) (w 0x96229cc56d0ad2 0x3a42084573900a 0xffc1b583f88b43 0x1a7445d889e86d7))) (q (q (w 0x117a1d3c3a70756 0x1a3c36145eb8896 0x2fc1a1803c8cc7 0x164e2c9825a8d57) (w 0x1ade19088c50025 0x2a4236dc38b0741 0xe82378ca591252 0xf3e25e838b079e)) (q (w 0xc22394c00d12a9 0x642038c06f00e2 0xe441ce4045808a 0x1f141ac8124873b) (w 0x49602885b50c9e 0xad421681c70019 0xd6607987e7104a 0xe3c27a82ad0955)))) (q (q (q (w 0xab617582e912a6 0x12ae3798a7d0ccd 0xab415980f10b29 0x281433389131292) (w 0x165653382c30382 0x4ba327c547003d 0x2734009839d0b2a 0xf8c12d412f8832)) (q (w 0x8fc4f886130c0e 0x1dd428f802b02d2 0x1d44142814d0f4e 0xac15686f08057) (w 0x4c1e785470eca 0x254a156c7bb0922 0x1bc409082e9139e 0x151c3b282ad0056))) (q (q (w 0x12443dd8013079e 0xab62a387648057 0x1d4401587850e02 0xae24887bb025e) (w 0x14cc19182450011 0x230c4f382f9150e 0x181c3f4881b0312 0x175c2ed85d50cea)) (q (w 0x2e439e80990a3a 0xa144e6836b0142 0x1dd42a38765029a 0x1c3c37384910d06) (w 0x1eec22087510e4e 0x1e9c01587af09ca 0xf8c2c940098832 0x144c191812f8b66)))))) (q (q (q (q (q (w 0x1d940c4814d050a 0x1c9c38786e70a8e 0x1b0433b86090ea2 0x242d1856902ca) (w 0x1ebc27287bb0ea2 0x1702004c7a70056 0x2a1c1d5802b8846 0x1b0c45d81e305f2)) (q (w 0x1c3c37388e50d82 0x1ebc27284410e4e 0x5963c287510f4e 0x10640b280eb0821) (w 0x1eec00484c7097a 0x19dc46582ac82cb 0x13940b285690d82 0x12c43dd84bd0f5e))) (q (q (w 0x263d387510012 0x64a0b2c0eb082d 0x6261c889cf06de 0x7da0f1c38b13f5) (w 0x7120a9c153037e 0x102c1fb41bf89ee 0x273c0df800e83ef 0x28140a98666837f)) (q (w 0x94c1f241538382 0xeae36f8784873b 0x54a1e7c0e10d49 0x8d425e81890586) (w 0x18ac437845682a7 0x165405141898cea 0x12f42b180fb07fe 0xffa07dc4111416)))) (q (q (q (w 0x39c0df8667011e 0xe2c50980fb0a56 0x121c5058411081e 0x1eec20c84bd0012) (w 0x54c533408f952e 0x1d9416b86a481cf 0x186c20880e10a8e 0x39c3c283ab0d7e)) (q (w 0x39e004808f0f76 0x297c52c89cf0781 0x222c25540fb897a 0x1b6c500852f0a5a) (w 0x12f400980fb0716 0x12ea0a9c3ab01f7 0x51c2f388990d26 0x77c38786e70482))) (q (q (w 0x19dc192880108a6 0x54c36085470eca 0x110407380fb0f0a 0x125404787a70f26) (w 0x1eec00484870a36 0x39e4ca8882811f 0x9040a388930c55 0x147c52981f681f7)) (q (w 0x80c3e24153859e 0x1a2c370849f0b6a 0x1b0435f814f1176 0x1d940a985330992) (w 0x103c1bf8a130a8e 0x22cc4e684210846 0x1394393870f0dce 0x1e4c19287af0f4e))))) (q (q (q (q (w 0xdfc518849e82a7 0x1a2c36a84b7081e 0x168c36086bf0cee 0x22cc1508153122a) (w 0x1e9c27287270dce 0x23c3c983250f5e 0x54e00484870f76 0x18aa0fbcadb0f09)) (q (w 0x5444d385e90496 0x12dc199815181f6 0x1b5417c86e10262 0x1afc33b88bb1002) (w 0x54c3c281f70d82 0x1c3c37388b30316 0xc943d787a70e4e 0x24243808f0f26))) (q (q (w 0x17d432380e682a7 0x1c9c37382a10b66 0x7dc0a8878483ef 0xbe409884b70666) (w 0x22ec34588010daa 0xcdc36086bf0cee 0x54c20c89150b46 0x1b9c459818b064a)) (q (w 0x121c3c987270e1e 0x1ebc3d384e50012 0xf843154009811e 0x104a047c6750c0e) (w 0x9042d5413186fe 0x54e10b82b082a3 0x1a020fbca3701d6 0xf6c1f7424b811e)))) (q (q (q (w 0x115c40e88cc8587 0x2600487bc85f3 0xdd2199c1f106e1 0xf0c22084db0d6e) (w 0x128c51b43758a42 0x1a7c1ba43ab81d6 0x1b0436186771176 0xf062b187ba86eb)) (q (w 0x179c3ff82c308a5 0x90447286c10cee 0x12c426283ab0f0a 0x1c3c3dd858d0782) (w 0x110454d87650e4e 0x243da87a709b6 0xd9c18f86668587 0xe2c0f186db1402))) (q (q (w 0x23320f1c01314be 0x17b42fe816f036a 0x21c09a8203000a 0x211c18a82a50546) (w 0x22ec2f3861b1086 0x239436086bf0c12 0x1b9c3c282d70482 0x136c22087650e1e)) (q (w 0x21c3ef81e2810f 0x1e9c3da82c3056e 0x12340c5848b092a 0x21e54d87bb0012) (w 0x10644e688550a3d 0x1241ba89150a66 0x1e9c3d1848b091a 0x1ed404387af0966))))))) (q (q (q (q (q (q (w 0xfbc3ff416f8012 0x1b043918677048a 0x1e6c106823107ae 0x12cc0b78403152e) (w 0x1e9c3da87650f5e 0x122c043870f0e4e 0x18a0b7ca9b0012 0x1c3417341b581e6)) (q (w 0x114a106c3d703c7 0x8c622087ff07de 0x1ca04ac09507dd 0x15ac29082070b6a) (w 0x1b0c34d85131086 0x1a3c34586771176 0x103c1bf89f70d1a 0x1c9c38786e70832))) (q (q (w 0x16ba039c4b309b6 0x119c36082290bb2 0x1b9c04c8073122a 0x4a414384b30e4e) (w 0x21c3d787a70316 0x2a6c3b2816f0e7a 0x1234245835b0f6a 0x25c1f740098012)) (q (w 0x2600487bc80e7 0x96c44c845107c9 0x148a043c5b313ce 0x1a7c26f87dd03fa) (w 0x10ac2bd416f8fd2 0x81e279857a83fb 0x182161c36d01e9 0xd92173c2ef0de6)))) (q (q (q (w 0x47408c841706d6 0xbd436543158856 0xebc2bd89c90a02 0x140418a832e86cb) (w 0x10ac0fe83af1392 0x28e418d839486cf 0x158c2a382c7081e 0x15ec4e485290a02)) (q (w 0x14043e142c7875e 0x7f41b583af1392 0xdb600a839483fb 0x7f621581fd06cd) (w 0xbcc1b3c3af12a5 0x242c3ba437585ea 0xf06280857c8757 0x81a1f0c92b139d))) (q (q (w 0x161416382078b0a 0x12f455942c78012 0x184413d82ac87c7 0x1dd412382c70832) (w 0x1c3c37382cf06ea 0x1e143d384410e4e 0x1eec2c281fd0f36 0x278448042c78012)) (q (w 0x243dd82c71392 0xbbc1788366858f 0x27821b3c5850afe 0x1eec1b3890105de) (w 0x17a163c009058e 0xeac3d343678fce 0x121e1ba857c8757 0x372248c2c70b1d))))) (q (q (q (q (w 0x22089c113023a 0x1b7208ec4910af6 0xae43b144918892 0x6ec0e282c28947) (w 0x1f4451c84a90716 0x157c20784111416 0x6ee004857b0b02 0xc1c0fd8107100d)) (q (w 0xbcc2c04107860a 0x7ee0338ac2838b 0x472161c9430f35 0x25c3f0411d8376) (w 0x1a9415641bb814a 0xdfc24886910c3e 0x1e9c208840f01c2 0x1eec47b87af0966))) (q (q (w 0xb1c3c287b5023a 0x384098411d8012 0x187c34786a50922 0x4c612085410b9a) (w 0x1dd4255c2d10bc5 0xdac05b80c10e7a 0x12ee163848b0f0a 0xb0c168861d0d49)) (q (w 0x38408b81970eea 0x90425d84111472 0xb1c24687850eca 0x14244a987a70882) (w 0x2608e80090a16 0x65e5058ad50821 0x263dd85470011 0xf1a246c5d70a39)))) (q (q (q (w 0x75c15686a505aa 0x1a6c3ff85230a42 0x1a2c0fc86770c3e 0x124428a868d0d22) (w 0x103c070837f0772 0x1e9c38786e70822 0x1ebc259811d09a6 0x243da87850f76)) (q (w 0x144c2da4009858e 0xb54339833d0f8a 0x4c40a8809305a6 0x24e25984410482) (w 0x254a08eca491475 0x4742bf41318fde 0x213c02e411d8af6 0x17342a087e90c2e))) (q (q (w 0x91c3bb405d87ae 0x1ea4459805d0f0e 0x120c1b284d30f3a 0x161c2bd81fd090a) (w 0x1214563405d8012 0x7a02ec00900ba 0x151400441d78a8a 0xa1412088b883fb)) (q (w 0x75a1b2c74b0eba 0x1e1c02e87f3090a 0x77c511405d8012 0x200c400845311c6) (w 0x107c31e863b0cea 0xc9448188e70836 0x1cac38986eb0f2a 0x75e3ce84410f6e)))))) (q (q (q (q (q (w 0x77e456867f1181 0xc54219821f065d 0x155c2bf811d0af6 0x155c08e431586aa) (w 0x1eca08ec00906aa 0x2aa21e3c7a309aa 0x2b742f144bb83fa 0x1e1c3df873f0ece)) (q (w 0x1edc26d87be898f 0xc9e19387be8993 0x2b2a279cab50f71 0x1426208840f1426) (w 0x75a294c3251309 0x12ec244855106aa 0x25aa25dc05d0012 0xb4c0c888130d5a))) (q (q (w 0x1fa432d862505aa 0x181430388330b4a 0xa1411582b90c16 0x11041eb82410d62) (w 0x1d4c3ce876715ae 0x1e1c389872b0f6e 0x6460eb835b0912 0x191421982f5065d)) (q (w 0x4741aa85570afe 0xbcc01a411d8012 0xfc00380c50ab2 0x3041fb83470686) (w 0x4741b58401017e 0x7f402e81910012 0x75a01ac4bb0012 0x19e44f9403f80ba)))) (q (q (q (w 0x1ddc3b3827d02d2 0xfc24487870ea6 0x7f401a85df0012 0x47618a8008807f) (w 0x12243b385790f0d 0x12ec01a803f023a 0xd60fe805d0012 0xfe19c85dd108d)) (q (w 0x2a8a02ec147020d 0x27c208ec007001a 0xd43d441918d52 0x75e4408526806b) (w 0x22b20fec4b30d75 0x7c3bf43158966 0x2b842f1873486ab 0x2354279436b8eb6))) (q (q (w 0x7c3a3876b06aa 0x10ce5288a9e86ab 0x2600485430069 0xd63a085e30ed1) (w 0xf5c36f870d0d7d 0x14443b384410977 0x15143c387bf0f3a 0x186c1e744f38f52)) (q (w 0x1ddc13d85fb0822 0x178c39f891b080a 0x1efc56e87670482 0xf3e27985450f0e) (w 0x1efc3ce85110419 0xf3e01283ce841b 0x225a144c28913c5 0x1602279c2470506))))) (q (q (q (q (w 0x1c84185452b83f6 0x196c3378625074a 0xb4c302860d0c0e 0xa1c2f1887705aa) (w 0xae412083d70252 0x1bfc417893085a7 0xe9625989fe8617 0x10041fc86ab07ed)) (q (w 0xfe44b983fe8a5b 0x239449286a48a5f 0xbc07d457985ae 0x19dc31f880100da) (w 0x15ac41086c10d7e 0x11044ff84b9064a 0x894015402f89b6 0x4a4292843f078a))) (q (q (w 0x1c64398869f0cde 0xbc36186c50dea 0x12e41e4856b1042 0xb5c26d844113fe) (w 0x150c1e7402b86d6 0xfa2036c7bb005f 0x16440ff833b0876 0x51c2da85b30c06)) (q (w 0x23d41eb86b1029e 0x90415c8259012e 0x1c9c38786e70a36 0x19740a886050c46) (w 0x9043cd83d70c56 0x1e9c3d784490eca 0x16141ba89d081f7 0x7fc44680fa83ff)))) (q (q (q (w 0x1ef207dc02f0eca 0x18ac35f80fb15b6 0x1ebc1eb82410892 0xbc3d3879b0eca) (w 0x107448a40fb80da 0x139c0b68aa086d7 0xbc07d878486eb 0x255c1ee870881f7)) (q (w 0x1964225844d054a 0x1afc32f85e70c36 0xae416b86df0d82 0x1ef44e683d70482) (w 0x1c3c3d3879b0eca 0x3ec10383c58dce 0x1b6017806d01f7 0xf3e16f84ef0add))) (q (q (w 0x1b6017806d0f09 0x1c9c38784b30461 0x24a225c7b50f4e 0x1ed4393870f0dce) (w 0x1e6c3d783d70f4e 0xe12049c02f0eca 0x197c45d85cb1026 0x106c1c2444d8676)) (q (w 0xe1631685c707d2 0x117c4df84dd0f89 0x25141c2868708ca 0x164419d844d0c4e) (w 0xae42d985b50c8e 0x23d40a7814700e6 0xae412083d704b2 0x137c4df8460870b)))))))))) (q (q (q (w 0x113625c85b30b7e 0x18941188813128a 0x181c3f287e90cb6 0xf5c1c2860b0c0a) (w 0x5bc2e043858572 0x1ffa232c14f08a2 0xf944a28465089a 0x196c2d386251026)) (q (w 0x183430387e50fd2 0x25c12c860b0c0a 0x1c9c38786e7070a 0x9043cd83d70f4e) (w 0x113624a87b50572 0x28740ba82f30471 0x1376505866688cb 0x9c417a82f3159d))) (w 0x12423284dd0162 0x9e4142888d0ea2 0x4658eca 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14942159955973048942596),(3,113261375897751),(4,1049465171914481850),(5,1396163716932083743),(6,113261375897747),(7,113261375938718),(8,113262785314974),(9,129758010237125),(12,1080970574069645424),(13,106663500726277),(15,139650057699387),(18,17114800358),(19,98966516703378),(20,12080996517),(21,495232237406276673721644933179),(22,106663500726279),(23,1121522765952409786),(24,9298059832042410147890),(25,255040736181485135105280311300),(26,9371756720948718846011),(27,106663500726289),(28,106663500767378),(29,106663836401810),(30,109414427410578),(31,572019281995948105),(32,508958439838654489),(33,1623493635666748710916),(34,732940295017623062850151153688),(35,145140367032329),(37,11275534473),(38,13423018121),(39,13423149193),(40,224853080801284),(44,13691617436),(46,435579043187403348526470312532576745775122),(47,106663500832914),(48,106664373272722),(49,113812473921682),(53,119859787874450),(54,72846267133974842332102836),(56,175926021652497),(57,2545889393294543290374),(58,1004420376862843026),(59,65289410679062857648423062),(60,97318457409704),(61,131956362322120),(67,462835196501235341673840283950651967324164),(68,126033542186047456325828627),(69,534854781291855223646099546248),(70,102265185853589),(71,15385025941027131113508),(73,4868357730336212428331876307337275),(74,762591920384030601659164000262),(78,16107839691),(79,98966516727957),(81,102265051635863),(83,1148547110146531482),(84,10256632915856673923090),(85,10256777031044749778962),(86,10256777044239291965458),(87,873787398823288983),(90,9408663729243554046105),(93,1148518521434792083),(97,819742003801809042),(98,8191327264457073377426),(99,963870386419851410),(115,492783704000775463913945871446031831760935),(124,71939609590682877617750162),(125,42041866001036290456369945584271261755),(131,53171269920337322818132112625818099730),(134,115465033918152339079446559),(135,132506654728361),(137,7969853728537095381128),(142,534852363440206994885076787336),(146,479136183723361988530399691426934447718404),(150,10805821596),(151,419239341976837531031582107783743003475972),(152,77078356169959120559259806),(156,1135011022027194517),(162,2435154885656556208134),(164,1387137825644060713),(165,1540278906820091926),(168,1860040527677186101),(169,846779546028302490),(170,1071985367463542883),(171,14094366414690983927902),(172,1135035764393893999),(173,98967322140834),(174,98967590576290),(175,98967590600869),(178,999919527357014173),(179,579420623296415721099562401848),(183,1914091971288031279),(184,10847144907794660253730),(191,855787295844196525),(195,1144016572147818555),(196,1032560773341652398944431423492),(200,18740564065547416613814310),(201,67103463590368790980288686),(203,1058467972920918175),(204,4685954936513512529970),(212,636374026533547846395690778760),(218,8080606256072827879579),(219,96725429042773705840017453),(221,215420307399721715249061445651),(222,71938096854073946102120617),(223,8892393622247377756318),(226,1148548761762848943),(234,1085496718383702182),(235,4103772696736829538640845267913785000847261700),(236,11216124833512066236456),(237,1657386792661942317),(238,1441185969377484837),(239,34156213174254881468768297),(240,1441211808303480877),(241,38387453497865138430500917),(243,102266259726501),(244,70730388551099426396192927),(251,986391685037940893),(253,113812272791734),(254,572019282264178729),(255,77078356169959120559628471),(259,1148557009375551710),(260,28317832031714857941190544562782150670487830790150),(262,76776087668372902181822517),(263,14094366441083222614110),(273,16644915299),(275,69823399079013472785457310),(278,11216124826914795126824),(280,107598382906321817697386502),(283,14027415752),(284,72544109294885952004866184),(285,131953275027624),(286,1035941177416278210),(292,229254751510547),(293,13245203628476823126052),(302,14899962053),(303,1148554810351902895),(307,11437233557518980341782),(308,1080963973643755579),(310,64685132263725575039074459),(314,7600914343464887763102),(319,3468379732014017191961),(324,369335305175900185),(325,4685981958111276548134),(326,1040435979809628329),(338,94909827262577441050689562),(341,1914121659377082471),(342,16980574260),(350,1040449724912705686),(353,1896151796926922802),(355,1117025214377279707),(356,138551150198964),(357,1663173),(361,279800745192027065534698799108),(365,1085496715564769455),(370,314460346356524564949032288260),(371,77077802709064273244840082),(380,3615868116210773565476),(381,131957302050973),(384,1135011022027137180),(389,3210012724441643393049),(390,16913350755),(392,181424653688901),(394,1657386792662163497),(395,126034132625999394608021571),(396,9408961002007694917807),(397,986399931912011934),(403,1144052859925250248),(404,631424382291846668308163641519),(405,963883583378350274),(406,127008559980710),(407,69521425950597087592038558),(409,8707921651519423094949),(411,4685936919366223913033),(415,12027664488512367419458),(416,12027736546106405347394),(422,968387732694122642),(426,628946083992490100903961231487),(427,873790697559441448),(428,8670956121172135600275),(431,999919526014550167),(432,14698496159),(434,529892744674572824783478030395),(435,8191340763710613635231),(437,1720444883825385559),(438,1053955576194228371),(439,1085497268340482223),(440,1062978717293699247),(442,1612347497383387183),(444,8560262138234951712904),(446,100066832883765),(450,1260136400556353022696626838345766771718406148),(454,999919526887252140),(457,119860459299015),(460,127006881996971),(461,130306826412186),(462,12544155302678892011557),(466,508967238213845065),(467,38387564223372725196677199),(469,11438098344863561375785),(471,1153061708514418895),(472,596758434119163686108693807280),(473,5152326321881675633140641572356259),(480,1153061708514181295),(482,76775940166535087054553147),(483,76775645036653097404719207),(485,1148549312122773662),(487,1720444883556876335),(488,9187383865151929393302),(489,8523364145387923792055),(490,1153058407294771353),(494,1540282755445907475),(496,1085496717511090332),(497,1139543212648030383),(503,2545889393294341963782),(510,927846539149631651),(530,4685981949314378358857),(537,76775644820453931508498544),(538,77077839584549566758051999),(542,986391134409572499),(549,107603548611752918073647122),(550,5030631863957349616128440593219637),(551,1040449724912951449),(557,1603340845535633449),(562,347129225195586771945456026491865730850873),(563,4685981960860928294960),(579,77380661411839073765253303),(582,228701975552022),(583,70730241049213777948926099),(584,13355951675504417628234),(593,1080962874132111419),(597,32439284441113),(605,4685914399168593879093),(610,139104127639708),(611,1144052856300929176),(612,1144052859924242535),(613,138554573168874),(614,131956295295185),(615,1040435979809480854),(633,1396163717200535577),(644,75264118773204100748738742),(648,139654889914463),(649,195720250826797),(654,153935184863254),(655,139654621216831),(659,1657386792527724585),(660,486442641329299506),(661,9408911456362869244086),(662,9187478466035623321762),(663,9187514498681872670870),(664,855784546259722390),(665,1720444883825385534),(668,115461787800176897257627742),(672,237501088940082),(678,837761893560393765),(682,855785096552505513),(697,13245032491690983047188),(700,572017629775437850),(708,7969961827023786885278),(712,14351864145614343290884),(715,1769969080590188548),(716,14647012050793696116740),(717,14794586003383372529668),(718,220455034290180),(719,15089787958356128956422),(720,122060488810643),(721,572015983461122086),(724,3547457),(725,227055728476210),(728,3252489),(729,213308208709636),(730,216056987779076),(731,217706255220740),(732,14794640053176776130566),(733,222654057545732),(734,130869245478029966314749971),(735,14351918195407746891782),(736,23575750781114927538028548),(737,14610172612439680614406),(738,11437247068318063804438),(740,5),(744,3252503),(748,3449113),(751,102266796671027),(752,3219739),(753,34088820318233),(755,231453774987314),(757,1612349146650951747),(759,3449129),(760,1053942376886517823),(761,3547433),(763,3219755),(765,1030031402612367521627907743794),(767,235302065684530),(771,3416373),(772,3449141),(775,3547445),(776,140212620121136935216862573005727053430788),(778,3449143),(779,3547447),(780,11400367093168550068266),(781,3416379),(783,3547451),(784,1035941175671111782),(788,8634076146023695745218),(789,229254751731762),(790,3514711),(791,3219787),(792,927840490963058740),(793,900826588974825544),(795,3252551),(799,3449161),(800,3481929),(801,3514697),(804,1053948976305422442),(807,139654956646459),(809,3416405),(810,3449173),(811,3025594821651047194644),(812,188025011888150),(813,3383639),(815,3449175),(817,3137899),(820,3137889),(823,3514721),(824,138551485546642),(826,3416421),(827,3449189),(828,170978017976361),(833,572017632728244265),(834,1544778657552711748),(837,3416427),(842,4132561623147392139268),(843,873798394140835894),(847,3481969),(848,963883581633183830),(850,1414164371814653978),(851,1603340298128564265),(854,1441184869328953369),(855,16913186899),(856,169328750534697),(857,9187311813598091051032),(858,9298240007917838893258),(860,103372455772009519513321554),(862,968378385838825619),(868,100066833662009),(869,138552290951326),(870,9371950409822120460434),(871,139652943757487),(872,115461271246282647860666462),(874,195720318378052),(876,1720477324451766366),(879,210015244501051),(880,1612358492768493606),(882,972895730032459922),(884,1085498367852232860),(886,8892402629444485013660),(887,1071983718196175011),(889,1071985916682657955),(891,8560293671679284551816),(893,11437260581316170539046),(897,210563054059570),(898,38387010757986372278476850),(899,1769960285570908164),(902,1878054926186668085),(904,119860593279134),(906,23623090193),(907,1144016572148334655),(909,9150625510284716163218),(910,927841590474686518),(913,4685954936513512489010),(916,927837192025522216),(918,210562785665046),(919,11806425148020826218537),(956,11437260581316103315494),(972,131955757547603),(977,1080992568865448047),(982,986392784549527711),(992,972895730301067417),(994,14462598659850004201478),(995,1582191371073917402547305542893572),(996,2089303614319446410256819423412228),(997,986402131136774339),(998,1121523315708190921),(999,140202431078602),(1000,140203504918735),(1001,3383607),(1002,1720444884026581023),(1003,19948899490252151832231940),(1004,163424105076246702542966276100),(1005,1612350796187099174),(1006,196819964190758),(1009,999917878962151625),(1010,3481957),(1011,122060489056403),(1012,3481959),(1013,495455339551440964),(1014,1148557009375576286),(1015,1148557009375445199),(1016,1630363545428901930),(1018,131404995747998),(1019,1121523314097201315),(1020,1630365194897940522),(1021,1071985917487964323),(1022,13208377722364716834889),(1023,195720318345252),(1024,195719647010852),(1028,1121523314298765478),(1029,1121496924677259414),(1030,1040449724912836774),(1031,968378385838825625),(1032,3137879),(1034,1085498367583903945),(1036,1148538315932745878),(1037,3383679),(1039,76775645045663053291151562),(1041,1085498367583641769),(1043,4169243416274607185961),(1044,210015244378174),(1045,1144036913717887150),(1048,11585127268431583174682),(1049,18740564065546316900859940),(1050,210015244574799),(1051,113262516822174),(1052,2531609),(1053,1071984270166909129),(1054,1153061707843354831),(1055,210015244443710),(1056,1071984270166646953),(1057,1612358493171146790),(1058,196819964190790),(1059,1612358493171146822),(1061,1720444883556876367),(1062,986392784549527699),(1064,186921540542484),(1065,8523323606392395554974),(1066,999917878961954969),(1067,1376296),(1068,2039860),(1069,4685936913318104653894),(1070,210015244501047),(1071,188574767702071),(1072,11437733460926311882802),(1073,130857387212871),(1074,1085495069049020623),(1075,828762948092846230),(1076,1040432681274646678),(1077,1474612),(1078,8781695141206379839646),(1080,1085495069048692899),(1081,70126220762173494508462216),(1082,136355617038435),(1083,1387141674136125465),(1085,62129789821001),(1086,1603335348313038889),(1087,71032472540147332377280711),(1089,896368328881499161191413989418),(1090,11437260579666835972118),(1091,1040427732599865507),(1092,1148521271623278762),(1094,136351656124469),(1095,38387453335714659312222246),(1096,29622150960302523693850649),(1097,3062357693312161333252),(1098,855786745148817573),(1100,1751945887061426180),(1101,1657386792527667248),(1102,1720444884228071511),(1103,1612358492768493638),(1104,8634062628077853753498),(1105,92367500042293),(1106,1071983718196240547),(1107,1121496923871953046),(1109,2810165),(1110,1657386792662171689),(1111,9371950410921632088210),(1113,15705358435),(1114,1612349146650828835),(1115,65289927183393321821347976),(1116,29621376075439943899824169),(1117,3449191),(1118,1616862092395864126),(1119,4685896363877215911974),(1120,13208364209366475661353),(1121,11363446580124630417433),(1124,9187564047074940674239),(1125,1603340847884443689),(1126,1387141674270367780),(1127,1612350796187099206),(1128,2941209),(1129,1040435979809579158),(1131,1616854396015837264),(1132,33249260510085932840009798),(1133,38387453497865138430525490),(1134,1071984270166646959),(1135,999917328266371222),(1136,1603343596931948585),(1138,210015244632123),(1140,1071984270166532259),(1141,4685981958111276711986),(1142,1148557009375518942),(1143,180327490854982),(1144,1148557009912447198),(1145,1148520721598955670),(1146,11363464597822077575204),(1147,140203706269759),(1148,1582161660512826952449269436645382),(1149,3615985224646304251954),(1150,128656686538949),(1151,495455339551465542),(1152,1148554259388391598),(1154,102266795630643),(1156,11437247068867953836070),(1158,218),(1159,1040435979876753577),(1160,1148548761561784510),(1162,1720444883825385566),(1163,9445854480257496055977),(1164,1148547113099706558),(1165,1121518367435841689),(1166,855787295844130979),(1167,60755311598650549368701076),(1168,2080894),(1169,12080865429),(1173,132507057873052),(1174,122608164495519),(1177,1062978720179642575),(1178,129207516225743),(1179,1135019818724262044),(1180,1441256888145977369),(1181,1085496718383702214),(1183,75263602201309745218134152),(1184,113261375971486),(1186,1441184320110108703),(1187,188022797295638),(1189,2287666511907509387289),(1191,128657222557782),(1192,1117021365884412015),(1193,136353267695774),(1195,18924920855),(1196,202317723713581),(1198,11806488226453155913769),(1199,188022797295686),(1200,188029843783767),(1201,1058450378587496602),(1203,1612349146650714147),(1204,74962256325246107747139752),(1206,195720653922377),(1207,202317723713553),(1208,196269402898482),(1211,572019282264440900),(1212,11363433067675876884505),(1213,1391674414445535273),(1214,13208364209366475989071),(1215,100065961246871),(1216,229253677752355),(1217,231452701007907),(1218,486442641329258546),(1219,1148521271623344298),(1220,15532464787827211018276),(1221,4169450583507002105897),(1222,4169446090902021226537),(1223,3023205),(1224,1607847196761096233),(1225,131405465313438),(1226,1342104577746755623),(1227,104466155413658),(1228,170980635459634),(1229,14966595740),(1230,860289795624386715),(1231,20855593854963123713261572),(1232,1153061708111863998),(1233,10920981429183024775204),(1234,1751954682080706564),(1235,205513764180521758627308027908),(1236,1085496718316462281),(1237,11437553313642615029798),(1238,1062978720179380399),(1239,72241988691608263229661343),(1240,12617996332616565317663),(1241,122607896027295),(1243,117572721930475793989894150),(1244,8781695141206178521257),(1245,1657386792661884976),(1246,1657386792661884969),(1247,1441184869865873447),(1248,120410080755861),(1249,76775645045663053291045066),(1250,8486331036854419472534),(1251,1148548761762881719),(1253,131954214576300),(1254,139654621479007),(1256,1148557009375445182),(1258,231455721185302),(1259,1148536114761744543),(1260,571994493996662073095202496662),(1262,986407080079646870),(1263,1387139475112828948),(1264,1148557009375183023),(1267,1387139475112747028),(1268,7158066364011812626543),(1269,1148547113099509926),(1270,851282594758877330),(1271,6247675426109445330642049681195012),(1272,1396149973036736550),(1274,1071984270166581417),(1275,1630365194897940554),(1276,163424105334546162717999284228),(1277,1062978718233223331),(1278,72845197051658138817970329),(1279,508967238280953929),(1282,986391685037899923),(1283,76775312801574203954585758),(1284,122060488761491),(1285,129207516225731),(1286,34155032316881648364863492),(1287,970583377699784130053646974982),(1288,11363464596172743024660),(1289,126457461932231),(1290,1148531167496462499),(1291,25636626463),(1292,210015244443679),(1295,1071986469458370723),(1296,67405695090315589963759774),(1298,1148520721666203814),(1299,11437553315291949621286),(1300,1540370727450624022),(1301,1116993324109840424),(1302,1490998),(1303,1071983718733037726),(1305,122060489089183),(1306,8560329686730864517286),(1307,986391685037899933),(1308,14698406047),(1310,1148544913472209071),(1311,968378385771577491),(1312,1121527164602491046),(1313,1035930177400258623),(1314,1720444884026638391),(1315,4685968447312394436646),(1316,131406539481295),(1317,67103315993896003271114898),(1318,1139541563380416668),(1319,75264155603631956639121576),(1321,968378385771602073),(1322,8781695141206715383966),(1323,9408879922918737649830),(1324,8670956115124821655739),(1325,9445881488109351452819),(1327,139101912670395),(1328,1153061707843092655),(1329,70428452352197786550681769),(1330,136901614297225),(1331,1058467972921122988),(1332,614082944396424383195314831508),(1333,1148549312122437783),(1334,1148544910922014895),(1335,855784546662473897),(1336,8523364145386782736542),(1337,1085498917339250839),(1338,1144027566728003710),(1339,8818588629354134683806),(1340,534850550088384564190698979476),(1341,1040449724778561682),(1343,1040449724912951465),(1344,508967238213476393),(1345,614076899398386931573699428514),(1346,1623493640614551035908),(1350,8892402629446632571036),(1351,986391134141128853),(1353,9298194941131548328004),(1356,391853303312752665),(1357,2031797),(1360,1612349146919657510),(1361,65288783471741156182868104),(1363,1144050657277673640),(1364,1144052856300929192),(1365,1148531167496429731),(1368,584364524697841972512619298978),(1369,129758144225455),(1372,138554573144173),(1378,76775645036653653402173598),(1379,1144052860528836776),(1381,9187478466035421986971),(1384,67405695090315592111341726),(1385,8707723493685574607012),(1387,138550546071589),(1390,138550948388927),(1391,14130485216627722174506),(1393,837769594772381754),(1394,9408974521053518610622),(1396,136351657132089),(1397,1148544911861473449),(1398,115460902113240587350884446),(1402,9298240003516235317375),(1405,7600900832114974679198),(1407,1058450378587398298),(1408,1035927978377003071),(1409,76775645036653652596768914)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2184186,get4 s2184186 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2184186 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24c23284410899 0xf143da82d30e7a 0x1c9c3d3879b0eca 0xbc00486e70e1e) (w 0xa840c3406d80da 0x89e0c28226830f 0xb9a1e3c45d078d 0xf6c2de42e78a16)) (q (w 0x119611f85c4889b 0x7a226eca7901b1 0x7454241e980ca 0x8601089a6803b) (w 0x64226fc33d10b5 0xa1c4a5419184f6 0x49638a812489cf 0x21a277c28713dd))) (q (q (w 0x146c1e340878972 0x1136122844c878f 0x720f4c12103d1 0x10b4510401d80de) (w 0xbc07d878480df 0x25c12a838481f7 0x19d4329880107ca 0x125419288ef0c7a)) (q (w 0x1eec07d87b50126 0xf5c38787270dce 0x93403687930672 0xbc3d3879b0f0a) (w 0x12e40a787fe80db 0x1b207dc5b50127 0x1b601787a70882 0x9563c582b906c9)))) (q (q (q (w 0x150c3ce84bb0f7d 0xce60368419004a 0xce619c85430f0d 0xfa21b2c1b70039) (w 0x3c31943859156 0xe9225dc00d0022 0x4541e843a589aa 0x122437b8437023e)) (q (w 0xf02244c4070092 0xae413f43c18b0e 0x150c22087a884ff 0xf8c4f043398672) (w 0x2234168861087c7 0x14042c284870eea 0x1c3c39386e70832 0xa92243c9010482))) (q (q (w 0x3ec3e282d50212 0x18b4339833d128e 0x17fc2d588fb0c3a 0x1c9c373824d0586) (w 0x1e6c1eb87a70e1e 0x7e43c282b90482 0x121c3da84191202 0x1e9c12683c50f76)) (q (w 0xce43cd878500da 0x1b619c87a70882 0x2162126c9d50d81 0x2a6c3b242d580da) (w 0x1c12036c2d500da 0x72402f42d5848e 0x5c0e643398722 0x104219cc339072a))))) (q (q (q (q (w 0x3fc0fb43c581e2 0x943df40ff825a 0x130453344878a86 0x8fc308459386de) (w 0x1cac28882dd04f6 0x1ea43bb86eb0e26 0x164c45985958f3a 0x9442c84870d96)) (q (w 0x121e0368543078a 0xcec353812f08ad 0x90c46c86770c12 0x15a439182850d82) (w 0x1ec43a98ad707ae 0x1c4c39581590a22 0x9b43ce87a90dd6 0xba42c984111166))) (q (q (w 0xf1424387bf0d96 0x150c012885900da 0x4040488338825f 0x265c20a82cd00aa) (w 0x46c08f8121056a 0x4bc21b86cf125a 0x4be012854300da 0xf8445985950f7d)) (q (w 0x2164036841101d6 0x9b60978543004a 0x5961c7816507c1 0x9c439f82bf1271) (w 0x166453284070b6e 0xcc419d837706e6 0xfa424183cd0142 0x197c2d486b91452)))) (q (q (q (w 0x1b043638243048a 0x1ec41eb89150e46 0x1bac389872b0a22 0x5943df826d0f52) (w 0x94097806d04ba 0x150c3ce854310b2 0xe0c25b849884db 0xcec2cc864b0b6e)) (q (w 0x91432f868b07d2 0x1c8c36086bf0486 0x5643d883d70ad2 0x1ea437587130e56) (w 0x3ac20a43399166 0xe8c036833907c2 0x4bc3df83b70832 0x150c42c802504da))) (q (q (w 0x242097c5430f3a 0x9b649689970272 0x260c2f3809313f1 0x11042b486c10cee) (w 0x16fc4ac85b28673 0x1a7436083cf0faa 0x11041eb88d9067a 0x236419d833886e7)) (q (w 0xf5c22087bf0a22 0x1cac01284c90f6e 0x1e743d486eb0e26 0xe44257412f825e) (w 0xb9e28581c705ce 0xd9c0c9c3910325 0x3c457f80650862 0xb9c07980a68673)))))) (q (q (q (q (q (w 0xb9e1788338814f 0x13ba097c12f0ecd 0x4ba19cc5d90c12 0x235c3fe412f8a86) (w 0x232a1b3c4d50792 0x10e429043cd9322 0x3ee33a80fa87c3 0xdce335871506e5)) (q (w 0x10fc2b783030a49 0xc0e360869d0cd6 0xc0c21184211419 0xc2221cc69d0a4a) (w 0x15fa243ca0d0b52 0xad2290c43105e2 0xcec2f5452581d6 0x3962f280e48b2b))) (q (q (w 0x169616c82250611 0x1c720e6c9970399 0x169e4a0800711e6 0x13422d7c391103d) (w 0x2bd43df439b8736 0x1d4c341877689a3 0x15ba2dec7a90f7e 0x5642de45c58f46)) (q (w 0x151409745bd8f7e 0x171e3968914825f 0x10e431f804306c5 0xc941e489ff0972) (w 0x110426487950087 0x1cac38987b7122e 0x162c3d486eb0f7e 0x62c06482990a86)))) (q (q (q (w 0x173641b82728b97 0x19543048851010d 0xc941e489ff0872 0xf840f085b4810f) (w 0x108416e85a50f8a 0xa5429c8a2d0846 0x245c313869d0d82 0x4a404387950672)) (q (w 0x11042648099050e 0x1cac38987b70e7e 0x1ea43b386eb0f7e 0x62c2e585430b16) (w 0xff44e241e1825e 0x2e414b880f0852 0xba41ac43e19236 0x1004338852d00de))) (q (q (w 0xe3c19985188873 0xecc4fd84a902be 0x4bc2d784390392 0x1cfc04c80870f2a) (w 0xa141e684b107c2 0x13443a984410992 0x1efc39587130f6e 0x150c3d487670dd6)) (q (w 0x1ba043c12f03c2 0x101448d880f05d2 0x78605c886680df 0xb32199c1f50735) (w 0x84c0d341f583ea 0xfe41e280c28427 0xece0f9815e859b 0x21a0f8c1f102bd))))) (q (q (q (q (w 0x25fc20b40878a8a 0xf361fb83f9063a 0x2c042e289150be1 0x147439944398b8a) (w 0x20e428e44c98eae 0xac4080809e89a3 0xf8405f82e90122 0x19a448a40bf81e6)) (q (w 0x9ec4424519887e 0x1dcc1d2876c8a73 0x169645987710ede 0x1d543d983c71501) (w 0xf1e3b487ab0f72 0x16be13d82810e85 0x2b422aac2e90aa9 0x229a2e2c429085a))) (q (q (w 0x10a421683f31282 0x172e094851887e7 0x12cc1d288ad0e91 0x17a614a89168bbb) (w 0x1d9c3db8a810ea5 0x17a41e387a30f62 0x162c0978545064e 0xb321e3c0870a86)) (q (w 0x1b02166c3f91412 0x1cac39f85eb8672 0x10643df84390dd6 0x62c1ea8859059a) (w 0xd6c1e3858b025e 0x16f40438543064e 0xf1e2a18087078e 0x150c1e38401064d)))) (q (q (q (w 0x1dfa043c12f010e 0x290c39b875f0bc6 0x10e64a08238878f 0x67c0f9840d0735) (w 0x84410f8ab3095e 0x2e4026826f042e 0x1b2c193817904e6 0x10b421482950bd2)) (q (w 0x162c0978087005e 0x21c2a18ac70a86 0x10e2208042833f 0x1b5c37e871f0ef6) (w 0x10c3b6421189b6 0x10e26d86f90da6 0x9ec04181dd020d 0x10c23288cd116a))) (q (q (w 0x136c15c85790546 0x7421f404385ae 0xf241b181db03bb 0x25bc021875b064a) (w 0x186c34f866f0b52 0x182430a863f1176 0x1afc36186c50d8e 0x136c10886df0d82)) (q (w 0x26fc3e240438bbe 0x18542d489f1128a 0x1b0435f86c70312 0x110413d8325066e) (w 0x1dcc3c887630dbe 0x128c392870b0dc6 0x177c021878304d2 0x10fc1b283628087))))))) (q (q (q (q (q (q (w 0x182431f866f0b52 0x1b1c13d83250792 0x1e343af86c10d8a 0x2bb452187a50ede) (w 0xc12021c5df0086 0xae43138945141a 0x19bc0ee83628313 0x27fc362863f0972)) (q (w 0xf242208a450606 0x136c3bd876b064a 0x6b4010862a83bb 0x1a2c25987f90ffe) (w 0xf1c01581dc8043 0x1c5c01a402b8866 0x10c3df40358f12 0x3242a28327092a))) (q (q (w 0x151401540438316 0x10640cf80430316 0x1efc2a18087005e 0x150c2c5402b8a86) (w 0x9920d6c3d50087 0xfec05084c905ba 0x177c1e388470662 0x9e4021891683bb)) (q (w 0x176430a88bb03ba 0x10cc01a86d10d82 0xac2008545035a 0x21c0178419025e) (w 0x150c3df402b833e 0x21c2a28354806b 0xae01a802b033e 0xd8c21f818d0039)))) (q (q (q (w 0x26ec192880103b6 0x68a00ec4410792 0x8cc46181610286 0x1d9c365823f13e2) (w 0xb7430a86090e7e 0x1ba021c6c10eee 0x9ba037c29503c2 0x147416785db0556)) (q (w 0x1cfc3b387b10ad6 0x15541f9408782b2 0x14743b3418d852a 0xf14197419f8e7e) (w 0x6342e2416582ca 0xd320c6c2950aaa 0x105c175883701e6 0xffc297827102ea))) (q (q (w 0x5d60c68295114e 0x21c36085d9033d 0x15140c6816500de 0xac14a85550a86) (w 0x1ea409781750142 0x10c42e406f8a86 0x1cfc3b38777050e 0x164c0b24087809a)) (q (w 0x50c15b82f882cb 0x20dc49581a1146e 0xb6c0e3823306de 0x1e543658441064a) (w 0xa64043419f8eee 0x10a421687a9033e 0x4bc42c81650832 0x10a043c4850a86))))) (q (q (q (q (w 0x10a42168569050e 0x139439f87670832 0x121409787b10a12 0x10e3d4804d0056) (w 0x18ac0b5814f1125 0x9ec44785fb011e 0x1c4c0ac82dd047e 0x13637587770e56)) (q (w 0x101442c87a91166 0x150c09780870086 0x1efc2a2806f0056 0x85c50240438a86) (w 0x31405e8359087a 0x492037c3f9079a 0x10641e7856f09da 0x1b0415b82bf00de))) (q (q (w 0xb7419c84e70cd6 0x1ddc3958713047e 0x1ea4375873f0ece 0x304003406f8a36) (w 0x5d42aa87e3010f 0x23e2008295031a 0xb6c119883713f9 0x124214842d023a)) (q (w 0x1f8c1e2811c817b 0xa6402480bd0b26 0x1a05ec4010a8a 0x164c3f183f9078a) (w 0x24ac15b8a36818b 0x8fc0e481bf09ce 0x1cfc3bb806f05ba 0x23c05e80c5085a)))) (q (q (q (w 0xd6c0c5854310b2 0xac02184010a8a 0x5cc4fe406f825e 0x2cc00386e50466) (w 0xfe414c83c50686 0x100416687e307ee 0x2cc5478026817b 0x27f41e880df042a)) (q (w 0x12408e823301fe 0x9e20085450532 0x1cfc39585eb02ad 0x10b401387a90dd6) (w 0x23c05e84190852 0x62c037854310b2 0x4bc015804306b6 0xc945494027806a))) (q (q (w 0x14fc14440438f2a 0xc43b387530f2a 0xba416d40318e7e 0x15142a1803080df) (w 0x10c013812f07c2 0xc601385430a8a 0x181c46581490d29 0x5a44d586130cea)) (q (w 0x1d4c3958777047e 0x10e3d486eb0ece 0x312047c1530565 0x57a037c06f0b8a) (w 0xff457d8029112a 0x100429687e3078a 0xfd429840bd8a8a 0x1cfa062c3790dca)))))) (q (q (q (q (q (w 0x1efc3d487b10b96 0x3141a1837b0786 0x10642e282e9017e 0xf84025806f017a) (w 0x120c0978401004e 0x150c2a2802b0062 0x146c1be80428063 0xc43df85bd092a)) (q (w 0x9c2a188590a8a 0x173440740278056 0xc617e82748057 0x5e413980b9098d) (w 0x10b421482950062 0x15140978027005e 0xa5c01540318a86 0xc4554402b8172))) (q (q (w 0xc62a18545004e 0x10e352805d0545 0x186c2d488f5036e 0x1afc36383db0c12) (w 0xae413d82d50d82 0x1e1c3bb86d90882 0x12543d487bf15ba 0x1343df406f8bbe)) (q (w 0x216403788b30f52 0x150c01884c7080a 0x9c01784190a8a 0xe41ff4027825e) (w 0x94013402f807a 0x1940338192804b 0x1f9c57f805e804f 0x182013c02701e2)))) (q (q (q (w 0x1f9c0e181b9071a 0x1360bf80588063 0x1e40f281ef055d 0x1d4c54c873e80df) (w 0x1e63ce87950ece 0x1c0a05ec5250601 0xe241d040bf847e 0x1d4c0fe87b0818b)) (q (w 0x126a06fc7bf0f6e 0xec238411d8892 0xef423841258656 0xed4236412f88de) (w 0x1fdc09241498772 0x11b2092c47f0656 0x59a0a9c4711326 0x1eb452a41578d92))) (q (q (w 0x5662378181027e 0xcac07c85070d95 0x3e653b80f882cb 0xf43798507001d) (w 0x282c0b2847d01f2 0x9e3f38025004e 0x11c4236821d0a2d 0x150c013832682cf)) (q (w 0xabc180888682d3 0x59c0188345007a 0xf143f38027158a 0x104407585430a8a) (w 0x9e012816908fa 0x141450586f300c5 0xc6c20741698fce 0xc9a0b9c06900ce))))) (q (q (q (q (w 0x150c012802702d2 0x5d60a4840e82d3 0x9c012816908fa 0x29641808852804f) (w 0x1f9c505838b005e 0x104407580f1081e 0xfdc2a8816682d3 0xabc180885314f6)) (q (w 0x3c40b48ac50062 0x10442a2854301d6 0x229401741698fce 0xd4c0b983b91596) (w 0x1f9c207841102d2 0x44007802e82d3 0x940b4802682f3 0x5a61a787ca804f))) (q (q (w 0x94581817f84ba 0x54c18e803c8303 0x62e207841101e2 0xee01d803d08e1) (w 0x1f9c01284770315 0x21c41e2800e8317 0x9423b818b8316 0x1ddc42f83e8831b)) (q (w 0x7d20c9c5110f3a 0x11dc03783b10a8a 0x4fc48e82b501d6 0x11b41a7806302ee) (w 0x1a427d812f10da 0x9423b818d00ce 0x1be01385430fce 0x11dc03788650315)))) (q (q (q (w 0x11d2013c025004e 0x198c2b5406f8436 0x87c28b413f8932 0x20dc3fa846e8317) (w 0x67e1e2818d82a6 0x5920d6c027004a 0x3c40798a0b005e 0x9423e85430822)) (q (w 0x2c0c569838c805f 0x3c407982a9158a 0x11fc2a2815b0822 0x6b401784cb004e) (w 0x26b2017c543004a 0xf1400788530766 0x11fc01780250a8a 0x18a20adc025035a))) (q (q (w 0xf14429815f00ae 0x56c00b80250a8a 0x940d6847f005e 0x24d43f38180805f) (w 0xed44524057805e 0x14143fd415b8772 0xbfc0ad840e82bf 0x1a40338027004a)) (q (w 0x57a017c057005e 0x11dc0cf4057871e 0x57e0178027004a 0x11b420b834f0369) (w 0x11dc0af84fb0292 0x24da0b2c025005e 0x281c097418180aa 0x594438815f00ce)))))))) (q (q (q (q (q (q (q (w 0x940178477004e 0xbe4c68748804f 0x1efc3bb82dd01bd 0x11bc0c582ae81bf) (w 0x12a2097c13b027a 0x1e4209dc1c10982 0x1e6439d874f0512 0x10f4366413d8ec6)) (q (w 0x19c265801302d2 0x22ba0afc42900d2 0x1ad41cf843d02d2 0x19c2a8815f1266) (w 0xefc23683b700d2 0x57e01280270776 0x57c02b818301bd 0xeec236847f065a))) (q (q (w 0x150c0128027077e 0x85410c846e80af 0x21341c8803c82bf 0x59628381c7095e) (w 0x3c409081cd0569 0x9402b8027158a 0x6344268a7a833f 0x67c03286cf02be)) (q (w 0x15c013802502ce 0x47c090826c82cf 0x6b61c88360833f 0x3c40dac19f0076) (w 0x59c0128545004e 0x6341ac8a7a8373 0x59c0dc843702a6 0x59e02b8027004a)))) (q (q (q (w 0x6e621b8a7b02a5 0x23a037c18b00dd 0x71c257840d0666 0xad20c5c9ad0a0e) (w 0x2134030831f081a 0x15c013839900de 0x37404f406f804a 0x154c07f808f0202)) (q (w 0x29ec1fa80f30122 0x10dc562806f07e2 0x13c2a28057004e 0x7a4012847d08fe) (w 0x59c01384cb0026 0x67c0d6805e80df 0x1bc0c586cb01e2 0x942a28057004e))) (q (q (w 0x62c05e812e80df 0x63400788530386 0x2bfc28b8158813f 0x27c03280f10242) (w 0xabc1fe80de813f 0x214c0e1818b03e2 0x1bc04f847f001e 0x9401380570a8a)) (q (w 0x26cc57f80de817b 0x154c05e80f10242 0x1514037809f08fe 0x150c02b8027004a) (w 0xeec1df846c80af 0x1bc00a81b880df 0x57c426409f88ee 0x27c01d800d017b))))) (q (q (q (q (w 0x7a423b806f031a 0x27e012802700ae 0x6d40c6816514a9 0x24ec09d8a8d01d6) (w 0x150c2a2809f09e2 0x9c02b847700de 0x604450409f804a 0x4844968aff0a8a)) (q (w 0x5c438800f01e2 0x11dc2a1806f013e 0x9e013802500ae 0x14e202bc4b31315) (w 0x604247409f8c2a 0x14341a7846c81bf 0x63451e801081ff 0x9c012803b01fe))) (q (q (w 0x248c09680d681ff 0x156c06a40d781d6 0x3c0ba802481ab 0xbbc51e410181fe) (w 0x940bf8062825f 0x140c43d86488277 0x28bc25d801909a6 0x9c097813b0022)) (q (w 0x9423e87e7004a 0x3c2a5883c8277 0x4bc3f381010276 0x11b2080c027004a) (w 0x5962878061068a 0x5940b3c0110075 0x9c080842f004a 0x35c4cd80d482eb)))) (q (q (q (w 0x105403c80eb1246 0x11bc2a2817b009e 0x184236857d063a 0x940b3850f05de) (w 0x10ac0ba80c7085e 0x298206ac0270202 0x3542c1816705de 0x9c080842f004a)) (q (w 0x2854287815881ab 0xbbc05e40d7801e 0x9406b80d5001a 0x2f60138101085e) (w 0x12cc4b6898f0a4d 0xf41e489eb0c92 0x250425d87290032 0x2a8c03c40d58022))) (q (q (w 0x160c2ab85590a8a 0x10bc06a82ef14c2 0x2f423e847f009e 0x40421580c7004a) (w 0x143c3774079804e 0x5e00b800f0656 0x1e400682ef0631 0x10bc05e847d002e)) (q (w 0x9c01281010856 0x169c28788dc80f3 0x9c01280ff085e 0x298205ec07904c2) (w 0x10bc2d38a6d0ab2 0x98401280bd0276 0x2f6013807905da 0x289423785590af9)))))) (q (q (q (q (q (w 0xbb4267818314d6 0x29c14880de81ab 0x296c2d3858314da 0x1f9c42682b1085e) (w 0x35405e801501e6 0x9403c826105da 0x13e452a4079804e 0x11dc2c3825f075e)) (q (w 0x1e6013802500f2 0x9c03c84310789 0xa5451a890e80f3 0xcac0a940bd82fa) (w 0x35e28389f481ab 0x3fe0378149082d 0x84a080c30b0f39 0x1d9a09dc4391326))) (q (q (w 0x5263a98787104e 0x29820acc1d11561 0x1434295416785e6 0x5fe519858082eb) (w 0x356217843101a9 0xe5420880550145 0x25ec35840a3881e 0x11540a687648303)) (q (w 0x14344a941838cee 0x5a60b480108317 0x27d20cfc6a50f0d 0x14c0e741ad8a1e) (w 0x11a420a822101ea 0x1ec20dac015063a 0x6e634587b713ee 0x1d920dfc4f30eed)))) (q (q (q (w 0x71e3d787511502 0x11ca0e6c1ad05ed 0xbcc0be8a55076a 0x6320e6c581039a) (w 0x54a0e8c58102ea 0x3bc20841db8652 0x1ed41b387a681df 0x12cc3c9879b0f5e)) (q (w 0xaba0eec7af0f6a 0x70e00781c3142a 0x5843e482770ee9 0x49c50641e18142) (w 0x67e0cf876683cb 0x104411e81171031 0xb9c4a941e99416 0x68624081a083df))) (q (q (w 0x27d2026c1f70099 0xea418841f18902 0xc6018888883eb 0x1541c4805f01e9) (w 0x6f611981bc83ef 0xb1a108c2f30a61 0x1240d1421388f2 0xbc42c0421582f6)) (q (w 0xbbc2af857c843b 0x13652f804c843f 0xe842068561011d 0x1ec10f8013009a) (w 0xbbc57282ef0afa 0x1d44020873c809b 0x158415740418f26 0xbbc2be858f02be))))) (q (q (q (q (w 0x10ac0ee404d809a 0x7d436a404d809a 0x143c0ee415f893a 0x1cf2026c42b009a) (w 0x1e143cd877504fe 0x674536808b0eca 0x66e24984090336 0x8840cec1eb039d)) (q (w 0x106417d899b0336 0x73e249817b0a1e 0x105402c80f70335 0x6d418e80c5045e) (w 0x73c00984750656 0x1ec20c849302f6 0x10c400b850f009a 0x4f2009c42f0856))) (q (q (w 0x31c14d8aa30082 0x11bc06a8185002a 0x10c428784090832 0x10621581ad009e) (w 0x3d44f682fb0ac5 0xcac18e8015082a 0x10bc215843103b6 0x13402080130aee)) (q (w 0x10ac026806d0a92 0x10624089b88027 0x5841eb886307d1 0x19f432d85f3031e) (w 0x534142822b0ce6 0x7c43a8404d91c2 0x1d943cd804d0a1e 0x10ac20c87af0f6a)))) (q (q (q (w 0x57a009c50f0026 0x16ec32685fd0366 0x112c289800100a2 0x1c9c37386750d16) (w 0x1ed425987a709aa 0x251c0f087da8003 0x1c9c373865d0d02 0x112446c833b067a)) (q (w 0x236400084d507ae 0x1e6c1eb81f90003 0x135422484190856 0xbbc15087b50f4e) (w 0x4c3d7876500da 0x79421f40138856 0xfa41e483351136 0x19d432d866f0d36))) (q (q (w 0x1b9c4b686730cf6 0x1e6c1eb87270e1e 0x1363d787b50966 0x10405281450ea1) (w 0xcc4191894708aa 0x23ec4c2862d0ce6 0x1c3c12385ff0b56 0x4a03dc3d70e4e)) (q (w 0x11fc0d640139536 0x31e0bd8a40818b 0x177c1eb84b30a51 0xbc3ad40d58886) (w 0xbe1eb85df01aa 0x1a6c44d822b0ea5 0x1e5455c896d0cea 0x1df44a7825481ab))))))) (q (q (q (q (q (q (w 0x160c0b3802f0eba 0x11ca017c0c501aa 0x17cc0c7816112c2 0x8ac339867d0cb6) (w 0x15343a38455050a 0x1d6422184b3018a 0x11f428784190efa 0x185c430847281ab)) (q (w 0x16bc47d85410662 0x6043a240f585a2 0x110c07a413d8eae 0xae402b414587ae) (w 0xb440a2875d0e96 0xfaa02bc5df027a 0x237402b413d87ae 0xbc23e80d5018a))) (q (q (w 0x1e42a2850f0832 0xbe00980250856 0x1ec4167858314c1 0xae40a682851066) (w 0x1d3202bc22b0482 0x143c3b08057018e 0x9401785450f02 0x1eda017c01300f2)) (q (w 0x4c01780578a86 0xbe23d81ac8027 0x31617789e10a91 0x29a420a836d00e9) (w 0x4b407b80fd00aa 0x1024218842f0116 0x1cf2027c04f0856 0x1d7202ac3d71122)))) (q (q (q (w 0x1543ba407584aa 0x13c0ab844300ea 0x1e1421584190536 0xbcc4f087ba809f) (w 0x4c01780c5009e 0x278406f808e805f 0x13e00a82ef01e6 0x8840f985770a69)) (q (w 0xa6280802902ba 0xbcc0de819d0a6d 0x68c0d0829d06d2 0x5ec0208029042a) (w 0xa643885010466 0x110c1eb80f50ee9 0x177c3c2879b0f5e 0xbcc54140418a02))) (q (q (w 0x13c0148041030a 0x84c4388165002a 0x10bc2158419005e 0x4a014ca9b0026) (w 0x10ac014806d018a 0x23241e040299536 0x4c2808029004a 0xa62af84a88027)) (q (w 0x2bac0b087790ea1 0xfa4168833113d6 0x196c3e9879b0eea 0xb4439782ac805f) (w 0x120447787928083 0x1043c2404f81ae 0xcc40274055814e 0x18ec02a875115d6))))) (q (q (q (q (w 0x10643ba802f0c46 0x1e6c1eb80a70f0a 0x48c26e402f8856 0x10fc4e0873d0142) (w 0xf241c88877027a 0x904303865b0cda 0x10243c9832b0572 0x1d9431e863b0c82)) (q (w 0x1064146804f0902 0x1e14215879b085e 0xcc423782f3014e 0x4c0c2850b08ea) (w 0x1d941c286b080ab 0xcc402a87510a8e 0x1064017818508ea 0x4c05387850a16))) (q (q (w 0x10ac3cd83d70f6a 0xf8c3dd402f8f76 0x10ac0368013005e 0x21fa017c013014e) (w 0x6344f584af08fa 0x10bc215821b042e 0x156012850b0862 0x52203ac47f01ad)) (q (w 0x1edc03a80a70a8a 0xf0401289a10b06 0x1d4c168828100aa 0x160c05387870eee) (w 0x9403a80551342 0x11ba045c013005e 0x268428581850a96 0xbc045802500aa)))) (q (q (q (w 0x150c48080138026 0x10bc21880130d96 0xbe18e840e8027 0x23ea02ac5a11499) (w 0x1043a8408b8886 0x16a404587af009e 0xfa433086650c82 0x91c47687b507ae)) (q (w 0xbcc3ba812f0f0a 0x1ec3c94041947a 0x1ebc0aa84b3009a 0x1dd4020833113d6) (w 0x143c09787850f6a 0x28f4179821b11da 0x11d2020c3e70026 0xaec182402f805e))) (q (q (w 0x13e0388a0d0b6a 0x50427981430089 0x13c31385ef0c2a 0xa04115870f0dce) (w 0x5c1ad81f10ea2 0x85c167806500c2 0x143c10d82f30eea 0x16c43e2806907ce)) (q (w 0x7e438787270b86 0x1d4200bc41b083e 0x9e4140873d123e 0x25b402784f30f26) (w 0x4b433986230c26 0x23407485ab0c56 0x1543d78a090822 0x91c00b807d0b2e)))))) (q (q (q (q (q (w 0x1e143da87750f8a 0x106c373870f0e4e 0x23b40fc8041083e 0xf5c1798217059e) (w 0x86c032812f005e 0x5e2878013147a 0xc2020c5010fd9 0xf5c00040318582)) (q (w 0x11243da84d50542 0x283429140018f4e 0x106c3e280fb0d36 0x1b9c2598001083e) (w 0x1ed426a87270e1e 0xc43b280018f4e 0x4c05382ef0f5e 0xf9c036801703f2))) (q (q (w 0x1eec0098041002e 0x11620f89b0802f 0x1d3a02ac3431495 0x230409d874d0bba) (w 0x169424580cf01a2 0x20641fb8a4b0186 0x194459845f0662 0x4c05387e7025e)) (q (w 0xbbc48884d300d2 0x15ec10b802880e3 0x28c10880608053 0x1fa4038407b80d2) (w 0x1e9c3cd80410d3e 0x1c6009812f002e 0x284466844d07dd 0x1fac1fc82b70d12)))) (q (q (q (w 0x100c07081c3119e 0x1cf420880610662 0x1e4c27780551496 0x19425983a51502) (w 0x1f9c393870f0dce 0x1ebc26a844900d2 0x1dd43da87a7014e 0x1c42ed860b025e)) (q (w 0x1d9400b879b0082 0x1152038c0130062 0x19d430386d5012a 0x1cf428e85d70966) (w 0x9dc15b80a10172 0x264c10c8071130e 0x1e9c2c087650892 0x4bc17780310f5e))) (q (q (w 0x1c3c0328069014e 0x1ed400b879b0e4e 0x28a018c0130082 0xd2c10d8819005e) (w 0x1c60348a3d0a1e 0x190c045c33111dd 0x25b4051867b1032 0x1c410d8793005e)) (q (w 0x1ebc0348a3d0a1e 0x5600a805480e3 0x185c131816b0041 0x1a2414185e30cea) (w 0x100c467873d0d02 0x28c40c83f90662 0xe940ef8793002a 0x12cc03887a709aa))))) (q (q (q (q (w 0x1c3c03280690886 0x1dd416882470f6a 0x5c3cd87850f5e 0x5601880130082) (w 0x5428580291221 0x5600980170f36 0x8639e85e30559 0x90415c84d110ed)) (q (w 0xddc0258a6f0eca 0x28405c873d0816 0x23f418e881907ee 0x28fc207807b013a) (w 0x142c28789930012 0x1a400a81c505e6 0x10400b879b00ca 0x1eec01887850026))) (q (q (w 0xbcc2a581d08013 0x1942878a3d0af6 0x24012801300f2 0x192443d80188013) (w 0x56008800f0976 0x62a00bc3250f25 0x4c2c08009078a 0xc61da840e8053)) (q (w 0x5cc031817708ea 0xbc407989530083 0x23b401484930822 0x121a025c0090026) (w 0x223420f867d0876 0x1e4c3b2804d12da 0x1c3c393879b0f5e 0xbc452a83a30dce)))) (q (q (q (w 0x4c4768029059e 0x4c47687b50012 0x52025c5470096 0x12c269850d001a) (w 0xbc400988ed0012 0x1204436404b8052 0xafc0eb404d8012 0x60c4c586270d3a)) (q (w 0xa0438786e70eca 0x151c3a8822b0eea 0x1ebc26c84430966 0xbc4025804d059e) (w 0x4c47687b50052 0x12c02681c680ab 0x151c02a802905e2 0x62c00988ed0f6a))) (q (q (w 0xa601482f10012 0x271c28683c50b4d 0x4c004802904c2 0x12641bf83608053) (w 0x179c346817f09a6 0xf5c12384430966 0x1e6c3d787750f0a 0x4c0ba800912a6)) (q (w 0x4c47687b50052 0x1644052814a8097 0x5f452b404d8b7e 0x25b433b818880ab) (w 0x143402a88f70f26 0x1c9c38786e70746 0x2d4169873c80d3 0x1b9c0be806912a6))))))))) (q (q (q (q (q (q (q (q (w 0x2292034c7270e1e 0x2c401c86430116 0x1e4c4b688690cf6 0x254c2868055005e) (w 0x9e4143873d016a 0x6043a88a2b00d2 0x1e1422e80090026 0xa43cd87af055a)) (q (w 0x4c47687b50096 0x8a425a85228053 0x145410e8952805f 0x167407280888073) (w 0x112c04980a5012e 0xf5c3d387270dce 0x11411f86750a36 0x1e6c1eb806d0542))) (q (q (w 0xdd400585c08097 0x1a7c3f48617005e 0x1b9c02586610cca 0x13543cd87270e1e) (w 0x2e15683a30f4e 0x135401783750b81 0xe8c393870f0dce 0x4c004851b0072)) (q (w 0x1ebc3d383d7008a 0x2c32e86810d36 0xe43cd87750f5e 0x24014806d0a36) (w 0x1484098400b8026 0x2c3da80458b0a 0xa4004801300da 0xbb44e885148017)))) (q (q (q (w 0x584512404b938e 0x22ec39e87db0526 0x176c305869d09de 0x8940b787510a46) (w 0x41ad84b31502 0x1e6c39386e703ba 0x1ed417687a70f5e 0x7fc2a3876509a6)) (q (w 0xa40368013138e 0x7343e740018016 0x1eea005c58105ea 0x29413340018002) (w 0x16dc2d98599009a 0x13643d87948053 0x254c17889af0439 0x1f440f740558fa2))) (q (q (w 0x28ba034c0010012 0x1c648c850305ea 0x1d442378a6308e9 0x1894484872f02c2) (w 0xc5a03dc2470c26 0x16444d2817710c6 0x51c03985b3032e 0x1b9c3588751029e)) (q (w 0x95c12c87270e1e 0x1ec0dd82b90c0e 0x1e6c1eb888d0572 0x151c3b28775048e) (w 0x81c20b87b506fe 0x282c16785030f0a 0x1c448c89530232 0x4c03680090f76))))) (q (q (q (q (w 0x449a800100d2 0xf140bc40018026 0x400480130fce 0x1b651c891880d3) (w 0x25a2039c0b711bd 0x1fbc05984030082 0xd4c1fb88190a1a 0x1ee3f38a4a8083)) (q (w 0x22652481fb1221 0x67a046c4ff0b1d 0xf144a940958c36 0xd1c3c9409d86a6) (w 0x2743d38039074a 0x1ed402a87af0886 0x254c020835e8073 0xe9403d87928083))) (q (q (w 0x20641e280410f4e 0x1ebc22187b50072 0x24009804500aa 0x275a01cc7bb0002) (w 0x271c4a9804b086a 0x1064e380551492 0x15fc020808d00d1 0x4c01c82ed138e)) (q (w 0x206201cc0010012 0x1e4c039834b06be 0x1ed426987af10f6 0x28cc48889d10a2a) (w 0x4c000800912a6 0x133c05d871a8083 0x10406084351032 0x28cc48889d10a2a)))) (q (q (q (w 0x4004801312a6 0x206405c80208083 0x244416780890062 0x400980411492) (w 0x254a018c0390f0a 0x28e4488404180da 0x1cc010404592a6 0x1a1c32188ef0f26)) (q (w 0x110402284d308be 0x1e9c4a982070f6a 0x1e1416883310082 0x12ac3b240218eea) (w 0x206405b873d0a8e 0x254c3c287750042 0x9042b984628043 0x58413c82b90132))) (q (q (w 0x151c4eb82710eca 0x11040f480730e7a 0x206419887a70f0a 0xbd448884d30182) (w 0x4c4a9802100e2 0xc401c80010012 0x63dd80310fa2 0x202400a40218a86)) (q (w 0x14341e5800d1282 0x15fc2c0858709a6 0x401280090026 0x340fb8394802b) (w 0xe611d81588063 0x1e4012847f0015 0x151416480388017 0xe1c07480590016)))))) (q (q (q (q (q (w 0x1044207803100c6 0x103a005c4cb00f2 0x2aaa018c4110062 0x5a4207800b02b6) (w 0x84012801304ba 0x5417b85750b0e 0x2e00080790012 0x20f4008800f0061)) (q (w 0x1e401280090026 0x5fa005c00b0002 0x1ec200ac00b0026 0x161c018c7b7009a) (w 0x5426980210002 0x10623f80bc8073 0x11f41a280bd149d 0x28c4ec8410808b))) (q (q (w 0x1cfa022c067008a 0x12e3c3879d037e 0x15142a7892301b1 0x6e4309804b080e) (w 0xd8408b811106fe 0x97426680450822 0x2c03c80250026 0xe401080010b0e)) (q (w 0x5600a857509a6 0x4c00a8a330afd 0x134c01840158016 0x5fc27c80210f9a) (w 0x94009800b002a 0x1824466400b8002 0x8649a8070802b 0x2464010899d0821)))) (q (q (q (w 0x2400980250016 0x39a000c00100f2 0x1cf2004c5f90c96 0xc1a0400b8506) (w 0xf5c4a383e911f2 0x27e2001c59f0c72 0xcfa009c62b1302 0x27c3604021861e)) (q (w 0xac2018c85d05ba 0x1bea01cc9970272 0xc943ca4045830e 0x1c5c0c38ae28097) (w 0x20fc408895e809b 0x2dc5394055883a 0x1f62034c2bd102a 0x179c15f825b088a))) (q (q (w 0x1b0441981630c12 0xb7442e823f117e 0x1b6142822b029a 0x1bc0a9811f07f5) (w 0x10041a5847d07ee 0xfd408f815280df 0x14c0e08a4c80e3 0x1ee000871080a7)) (q (w 0x3e2044c0250e21 0x3401e808908ee 0x92044c00f0022 0x3401e894108e2) (w 0xf6388800f0022 0xf2046c00f0b11 0x26f201ec08d0aa2 0x27a42b486c30d3e))))) (q (q (q (q (w 0x1ac0008a75083a 0x22400c803d0d42 0x1ae007800d0022 0xf4035812506ad) (w 0x3c006801106b6 0x1ec01f8a7480d7 0x22400c806b0c42 0x1a84007800d0022)) (q (w 0x2143eb403f807a 0x18c44c080930c56 0x11843e486971016 0x19dc32f83ed0882) (w 0x15a426f86c10d7e 0x6c01680071282 0x440448019006e 0x165420e800f001a))) (q (q (w 0x1a82003c03d0d42 0x1a00dc03d07ae 0x15a4360801b1176 0xf43508a75083a) (w 0x6e23e803a800f 0x12ec00d80070c41 0x340078011007e 0x29d400d862109b6)) (q (w 0x3400880890032 0x1ec01f84bb001e 0x12449f400792a6 0x15a4105856c801b) (w 0x22dc08a8076801f 0x4602488550172 0x1a00cc28f101d 0x75200dc4fd09f6)))) (q (q (q (w 0x129a016c17d08f6 0x13c425f8537072e 0x18c0308006806f 0x135c3da403b80be) (w 0xfe41a5840a807b 0x141c003403f87fe 0x1c41fb405f8a0a 0x19409d406187f6)) (q (w 0x72415940638472 0xe6491803880cb 0xacc157811905fd 0x1c6174896280d7) (w 0x1bea03bc0bf10b9 0x4a03dc2471332 0x277c12d83230a7e 0x110433a860708ae))) (q (q (w 0x1a009c285029a 0x2272044c4f509ee 0x1acc407408d849a 0x2274356875d0e62) (w 0x1d5c11582af056e 0x1d640fe82cf05ba 0x1a6440d8a810eca 0x1fe40d586a30b52)) (q (w 0x12cc456869b0d16 0x1f341df8060813b 0x27e200847d0696 0x1ea048c0910075) (w 0x9042ff407b85a2 0x29e0bb880c8147 0x1ddc3b384ab0f0d 0xd4423640b18e7e))))))) (q (q (q (q (q (q (w 0x1e1c10687668167 0x9c26340b5861a 0x2ee2a285430002 0xc9a04fc09f1075) (w 0x277205ec0010a86 0x2d4061c405016e 0x134c05e85450036 0x9400080270a86)) (q (w 0x144436c40c58176 0x1efc02680950d7e 0x2540708412812b 0x4236832b063a) (w 0x1abc16a406780ce 0x10643bb830d0f0e 0x150c2a287bf00ce 0x30c062847f004e))) (q (q (w 0x19e00080250176 0x219407f80e10129 0x2f42a285430002 0x9423f8067000e) (w 0x31c4208001004e 0x19e012847f018a 0xd1401d848901dd 0x21b4237846d02ee)) (q (w 0x25623f809f0002 0x151401385430169 0x11fc033809f0002 0x31c04a4027804a) (w 0x2ec033802709a6 0x4840c64027804a 0x29ec1fa84ce80cf 0x2154090802a812b)))) (q (q (q (w 0xae20287c106a6 0x1f0401586bd0129 0xae14b840510aa 0x157204ac8a310b1) (w 0x1414436409f8b16 0x1f401d40b5800e 0x2ee079803a80fb 0xea04dc09b0075)) (q (w 0x8fc0dd403b81da 0x1161308044817b 0x15f2062c5650325 0x17b40b840c78b06) (w 0xa4c2018010819f 0x1e1c2a187848023 0x138c16f856a81a3 0xeb410085be81ab))) (q (q (w 0x212c276897c81af 0x37e213810c81b3 0x39623d817d08e5 0x12a2073c48110e5) (w 0x25406840e989e2 0x3b619286d4812b 0x1ec2077c0010f41 0x1efc02b84d70a86)) (q (w 0x150c07740578a86 0xeec478405780ae 0x3d62a187a081e7 0x19e4788067018d) (w 0x31e17582e9000d 0x11dc0ea40f7855e 0x3ee020802481f3 0x3f638786e70f8d))))) (q (q (q (q (w 0x1caa07fc58b07a9 0x19a086c7270a86 0x140c077846d01e6 0x79c0d4406788fe) (w 0x24ac16584a9001a 0x4ac01c858b0dd2 0x5dc05783d101b6 0x15142a1806708de)) (q (w 0x1d405a811307aa 0x12414c840708fe 0x13c42358062801b 0x1241a28349001a) (w 0x27a006c29908fe 0x31201cc543080a 0x13c401c80638d5e 0x27e1988543006a))) (q (q (w 0x10942cb8225141d 0x1ec0c880bd117e 0x1e7435782b904f6 0x1bac38987770f2a) (w 0x3440268905021a 0x150c42c87a100f2 0xd43db803900f7 0x18c01a40398a86)) (q (w 0xdc1c940638a86 0x37404d81950dd2 0xfe408d81150122 0x29c420280c3016e) (w 0x5dc01c80630166 0x3404f846f02c2 0x19c03a847f0532 0x2c2006c3310082)))) (q (q (q (w 0x150c2a287a100f2 0x3600680378082 0x1343bb81010e7d 0x1e43d0403981a2) (w 0x3fc03d40398072 0x1edc42c80350072 0x10403385431276 0x11fc006847102c2)) (q (w 0x1842028036806b 0x342368505006a 0x150c389400d88fe 0x12c22b40358e1e) (w 0x4342d94037861a 0x10608685b48073 0x142026c10d0b6d 0x4342dd4051821a))) (q (q (w 0x18e086859c80c3 0x19e01a810d0b71 0x1d608680350b7d 0x1ee01a810d0b85) (w 0x27e01a810d0f89 0x1662057c0350b21 0xd42cd40b1806a 0x1601a80048167)) (q (w 0x2d601a810d0411 0x2f6086803505c9 0x1c1a061c0351131 0x4341f740c5806a) (w 0x43401940db806a 0xd408689b68067 0x3ce08684ee81bb 0x3fe08680350461)))))) (q (q (q (q (q (w 0xdca080c10d0671 0x43434a4111806a 0xd408681888227 0x13e01a804e822b) (w 0xa601a810d0051 0x1b6086803500d9 0x45e01a810d133d 0xe01a810d0005)) (q (w 0x4e01a810d0025 0xd6086803501ad 0xe206bc10d01f9 0x2bc01c40fd80ea) (w 0x2ce05985e4821b 0x4664e680010f3d 0xf602b803d0f5d 0x1a2c22f83a90921))) (q (q (w 0x15a436086bf1176 0x15e22484db074e 0x1ea048c26b0121 0x138404f411b8c6e) (w 0x6940f681a6823f 0x46e08d833e824b 0x33a095c5d100f5 0x48441b4005800a)) (q (w 0x48606e8038819f 0x3e2096c02501e9 0x257451387b702c2 0x181418686270fa6) (w 0xae435888b91312 0x1e5407787bf0096 0x3440a6827d047e 0x3e642c812d0eee)))) (q (q (q (w 0x4be1868971006d 0x3e607c807901e9 0x1d4c006802701e9 0x3a2013c12d01f2) (w 0x116c0d587b70962 0x189c3f282a312ba 0x1ac44c4860b0c3a 0x1efc56e82850572)) (q (w 0x1d9c12080250096 0x151456b807901a2 0x3bc01380fb0ea6 0x3a6357812e8097) (w 0x3a401589790e7d 0x12c01b867d0c1e 0x90407d875315ae 0x1e406885450ece))) (q (q (w 0x9e07a8027004a 0xae03c80fb0129 0xc342a2800d003d 0x1444015877705aa) (w 0x9407787bf0d5e 0x3607a807901a2 0x3403780250f41 0x27a006c543004e)) (q (w 0x192a012c0e30bc2 0x8fc13340278162 0x5b416c82628057 0x12e33c83aa806f) (w 0x92037c6010459 0x1a94102810b0102 0x182430d82590546 0xae412086270c4a))))) (q (q (q (q (w 0x1e60a689a2804b 0xe0a040c2450161 0xec1134027804e 0x9dc26780d30122) (w 0xffc1a883d3101e 0x3da01dc0b910aa 0x12b4254806b0772 0x4486406b86e2)) (q (w 0x16e02d80e28003 0x1dd2048c00d0f75 0xa2005c00d0016 0x1e9a014c445088e) (w 0x3439e4095801a 0x3a6006840a81a7 0x1e4a077c00d0f35 0x343da40f5801a))) (q (q (w 0x3e600687ae81ef 0xa7a07dc00d0b19 0x3443a410b801a 0x4be0068a2a825b) (w 0xa92098c00d154d 0x344464139801a 0x4f6006851e8277 0x5a0a0c00d0585)) (q (w 0x341114017801a 0x35e00680d68287 0x46201fc00d007d 0x345744119801a) (w 0x12e006804a828b 0x2b7a006c00d12a1 0x4d408341498572 0xa8c182808303a6)))) (q (q (q (w 0x1b1c30d85a90272 0xae401888bf0d7e 0x3444358a2d0dbe 0x1fe2018c5df028a) (w 0x25407c89150cc6 0x9ca041c7a301ee 0x243a083c0b90526 0x5f407381251396)) (q (w 0x49620b890c81cf 0x41a09cc40f1219 0x39a067ca53019e 0x21a2024c0490902) (w 0x45a073c2930172 0x135c04e40238046 0x44626d8110813b 0x2432014c53d0051))) (q (q (w 0xe4448641178716 0x54e214890c8297 0x24320aac38f1219 0x3c44864157885a) (w 0x3ae075890c81e3 0x243205dc0bb1219 0x105448641598822 0x44620e811082b7)) (q (w 0x3da014c53b0051 0x215a0aec0f90966 0x21ac09d82851046 0x1f740b0810682bf) (w 0x28b40a28a10820f 0x187c153416390d6 0x59e2a3886a82cb 0x6c408641698482)))))))) (q (q (q (q (q (q (w 0xf6c1ec861b0546 0x78c16b82b90d7e 0x248400682a1041e 0x151c43585c901f2) (w 0x110c25b800102d2 0xe2086c09101f2 0x54360416d8186 0xa840a386d90572)) (q (w 0x1b6200ac86b145a 0x28b417182a10292 0x236a0b7c86b0293 0x5bc24b816d82da) (w 0x28b41718547002a 0x248425b84430b92 0x5b62e4816c802b 0x1ac406980e710ad))) (q (q (w 0x110c0b6416f8bc6 0x6c424b8921096e 0x236a0b6c92105ae 0x220a0b8c9210886) (w 0x18c32685e500b6 0x186c34582a700a2 0xf6c1ec85710d7e 0x110c2e482d702e2)) (q (w 0x16e0b68921096e 0x5c616b861902dd 0x2f404f8109054d 0x187431689470082) (w 0x3bc1eb85e70146 0x16c27484eb02e2 0x12dc22185c902da 0x1a00ac0151242)))) (q (q (q (w 0x59a02dc15702a6 0x40b4810d002a 0x3f200ac0f90122 0x3a41fb40a38b92) (w 0x3841bf8124817b 0x3f2070c2a7093e 0x3a607c85c9035e 0x1a34074812101c1)) (q (w 0x38607c85c90c3a 0x1a42074c4eb0145 0x179444180e302ca 0xf6402880630c9a) (w 0x6bc2f3844307b6 0x3840748041013e 0x1064211842105ae 0x110c2e48169002a))) (q (q (w 0x44908091096e 0x28428e401581f2 0x30a028c0d3007e 0x4ec2f383df13ce) (w 0x21f442b40638c12 0x3d401c806301ce 0x19dc22185c900d2 0x114406183e481c3)) (q (w 0xa1c46189e70072 0x38406980c38132 0x12dc2e486550c12 0x285c06e856a81c3) (w 0x9ba06ec5c90072 0x43c17481850216 0x194c30380c281c7 0x16c02885d701d3))))) (q (q (q (q (w 0x1b0406e410981c6 0x3e425b886b01c2 0x3860ae80011242 0x172406981090279) (w 0x16a084c54710d6 0x43601d80b911a6 0x3841678109027a 0x57407c84b70a8e)) (q (w 0x24400a80d10002 0x2864090856881c3 0x4641eb85e70d82 0x110c2e480e101de) (w 0x3e40008921096e 0x34c04c816681c3 0xc4c44f4109889e 0x18bc22187f11106))) (q (q (w 0x4d43704121813e 0x27c2fb81210366 0x1a042f3868d05be 0x108421184430c56) (w 0x3e404a800d0e46 0x179c36085331242 0x5407c84b70886 0x449080e1012a)) (q (w 0xcc45e86e08243 0x108c52341258b92 0x5ac058800882af 0x15c435f868b02ae) (w 0x12dc2e481250846 0x261ec83db0886 0x26543f883a9113d 0x17240b580b10bf2)))) (q (q (q (w 0xf6c006809501f2 0x1a2c523892107b2 0x15c436086bf1176 0x3e425b80090842) (w 0x3840068095002a 0x2609080011242 0x172406980c302cd 0x41c04880f9096e)) (q (w 0x2484070800d012a 0x4841eb80ef0002 0x1fc41d488828187 0x2c42fc864b132a) (w 0x215c4b387dd108a 0x182445d868b0186 0x14cc36086bf0caa 0x25400684b70b92))) (q (q (w 0x4490801501c2 0xf641ed80f90886 0x260048a2d0242 0x5840a6824b0fb9) (w 0x9dc42b886b04f2 0x2e45298019101e 0x20d409580ac8033 0x2642eb86bf0196)) (q (w 0x59c09480e9050e 0xb7c170801901a6 0x24167813d05ba 0x4841ed83d701de) (w 0x17240708095001a 0x449084b70886 0x1fc2004c09101f2 0x17f405781b30702)))))) (q (q (q (q (w 0x1afc34580610072 0x3f427484210ad2 0x90c12282e105be 0x248407c81670b92) (w 0x285c414809e8033 0x242030c56b09d6 0x8c1f2409f82ce 0x93c0118988815f)) (q (w 0x1954057825104a6 0x90c12280dd0d82 0x24425b8019013e 0x5407c80011242) (w 0x662004c0090a7e 0xc7a00ac0ef0232 0x2ec0ac401986a2 0x2be075815a813f))) (q (q (w 0x562058c1170271 0x52c0ad40c381d6 0x3ac03281030136 0x129c08b805880cb) (w 0x32e271811e8137 0x2ea070c14b094d 0x2ee07580e10dda 0x46a074c12d0951)) (q (w 0x47421182030626 0x2a8444f80d90932 0x25400689150892 0x36600480f91242) (w 0x222024c2930091 0x56c044c0bb01e2 0xd7436a40bb822e 0x40e07380d281fb)))) (q (q (q (w 0x12083c0eb0561 0x90c0404005888a 0x26e262809a8103 0x46e07c809d10ad) (w 0x12442b411f81ee 0xa1c09d828501a6 0x1dc05280048093 0x28b429c89f100da)) (q (w 0x161eb85c9027a 0x1b618481d9060d 0x194c315839d08b1 0x53c08940a58cea) (w 0x48609e856a8227 0xa8453f8547023d 0xf4090887b01ea 0x248407c889d01de))) (q (w 0x178c0b3411f81ee 0x34416b844f01a6 0x227409080ef023e 0x248401e887b01ea) (w 0x8a08fc0f701f2 0xf5c046862b010a 0x8d81de 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,255),(1,56826565858343750437265468673963048984),(2,421992341662542884564049676128288814514210),(3,13825851550),(4,1917037),(5,12215058489),(6,128658296529007),(7,210015244501039),(8,968384433085554841),(9,15385048457375194972164),(10,963840146427142194),(11,1638469),(12,1040449724980166851),(13,132507192058014),(14,61151709215533953891821776364190113831),(15,139650057699387),(16,12027664488512367419461),(17,37936104226834),(18,794791056417941131309405896757),(19,2878029881756908404740),(20,6937351637197352241923113588342788),(21,11437233557519181668374),(22,1085496718316200105),(23,1657386792662163501),(24,56221766037640845929988158),(25,31132902365903947156406276),(26,1751961284318208030),(27,11437445227251558137903),(28,26038599684),(29,8523395679381139939481),(30,131957099847791),(31,1040453574142918806),(32,26374144004),(33,3568546644031281003472025078031403714810781714),(34,11438125272444625674278),(35,145140367032329),(36,1080990917651275829),(37,1035927973813198889),(38,26575470596),(39,7971779290015281495431594318741508),(40,10331217134851491823669),(41,1139541563380555949),(42,69824827408446),(43,4685981960860928368719),(44,13691617436),(45,14967038126),(46,435579043187403348526470312532576745775122),(47,131407411994782),(48,1765621069173841982),(49,127253794901038078477352964),(50,8670816494188510814361),(51,220457316237342),(52,1085494518219350169),(53,9372008968161745920170),(54,792373507637284014229966618656),(55,14315177831297999798312),(56,1058448729051619482),(57,999917328266420377),(58,213860246470686),(59,4685914399168258302005),(60,10920981429183830106150),(61,217708537167902),(62,13020446739),(64,1787965339506991108),(65,8855491124145750261802),(67,968387181864665239),(68,1085497268340482203),(69,180333262544969),(70,8458294681447124928407836096299042),(71,103366643802266),(72,252),(73,1603343596663513133),(74,1884262),(77,1139541563380433052),(78,6641399885817702727721),(79,122058811334818),(81,42884040851486),(82,15385071000115095306293),(83,1040449724912836771),(84,10256632915856673923090),(85,10256777031044749778962),(86,10256777044239291965458),(87,13557522589),(88,15772401869),(89,1274554980711415812),(90,421968579764885573702909716409178833223698),(93,1085497268340629691),(94,999917328199631000),(95,1724932538856038453),(97,14899699869),(98,216059605172228),(99,113262516986039),(101,1765480880501809182),(103,8228216244056324645017),(104,1523770),(105,1245208),(106,210015244656687),(107,2877989338365145890834),(108,945895611009718453702929072200),(109,37936708231186),(110,1720444883825049644),(111,14094852773211485650975),(112,130857723322563),(113,72846303869817209302147224),(114,8892402627246200119465),(115,1040449723704877209),(116,1085497268340342883),(117,12550643867),(118,195720318378057),(119,1753174),(120,12550660251),(121,93097618611296036714651652),(122,1638472),(123,1966192),(124,1917034),(125,17249059056),(126,13134568228070265266185),(127,1603340847884443666),(128,15532482798376355831812),(129,1040449723704877080),(131,104466222637213),(132,9335092951021946069013),(133,101716906541208),(134,8523364140439852998809),(135,132506654728361),(136,15495837041198019305476),(137,4132561623147996291076),(138,1039903788032094875304388370436),(139,15772262603),(140,1753183),(141,8633886966796497330234),(142,13355938164705535516714),(143,14094456525723778498791),(144,1720514707847110766),(151,100616521957416),(152,139650460450984),(156,1818826),(158,17047142463),(159,38387453542908282603651134),(160,231461559746610),(161,1917027),(162,12215287865),(164,55010810688831153798266922),(168,1860040527677186101),(169,14967038159),(170,15772278987),(172,1818778),(173,1654938),(175,1085498367583617081),(177,1387208752868327444),(183,93095811474463029625053237),(219,96725429042773705840017453),(283,14027415752),(292,229254751510547),(325,4685981958111276548134),(394,1657386792662163497),(437,1720444883825385559),(494,1540282755445907475),(563,4685981960860928294960),(582,228701975552022),(610,139104127639708),(616,169878103466006),(623,572013783364026447),(652,4685954936513512472608),(665,1720444883825385534),(668,1396149973036736534),(721,572015983461122086),(724,3547457),(725,227055728476210),(739,4685954936513512529942),(740,5),(744,3252503),(748,3449113),(753,34088820318233),(755,231453774987314),(759,3449129),(771,3416373),(772,3449141),(778,3449143),(781,3416379),(789,229254751731762),(799,3449161),(807,139654956646459),(811,3025594821651047194644),(812,188025011888150),(815,3449175),(823,3514721),(826,3416421),(827,3449189),(833,572017632728244265),(834,1544778657552711748),(837,3416427),(847,3481969),(850,1414164371814653978),(874,195720318378052),(879,210015244501051),(902,1878054926186668085),(1001,3383607),(1034,1085498367583903945),(1037,3383679),(1045,1144036913717887150),(1048,11585127268431583174682),(1057,1612358493171146790),(1066,999917878961954969),(1067,1376296),(1077,1474612),(1085,62129789821001),(1095,38387453335714659312222246),(1117,3449191),(1125,1603340847884443689),(1126,1387141674270367780),(1127,1612350796187099206),(1128,2941209),(1132,33249260510085932840009798),(1138,210015244632123),(1140,1071984270166532259),(1141,4685981958111276711986),(1151,495455339551465542),(1162,1720444883825385566),(1168,2080894),(1195,18924920855),(1199,188022797295686),(1211,572019282264440900),(1216,229253677752355),(1217,231452701007907),(1236,1085496718316462281),(1238,1062978720179380399),(1249,76775645045663053291045066),(1263,1387139475112828948),(1267,1387139475112747028),(1272,1396149973036736550),(1289,126457461932231),(1291,25636626463),(1295,1071986469458370723),(1302,1490998),(1327,139101912670395),(1369,129758144225455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2184186 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x64053807d0045 0xbc1908133011a 0x21ec07a86d508aa 0x1a2c24c837f0936) (w 0x19dc34f831510ae 0x47c36086bf0d86 0xf400480f70286 0x23200cc92101f2)) (q (w 0x25dc35f81350452 0xdac2d1808308ce 0x2407b80ef0232 0x1f607c80950892) (w 0x1a3406688d101b1 0x4a408082870132 0x46c023801101a6 0x151c2d6886b013a))) (q (q (w 0x239406a8a1700ea 0x2402b85c90242 0xf443d80f5012a 0x1f41f380f701f2) (w 0x18d2023c9210032 0x233c01780210082 0x19dc45d869f0daa 0xf9c02386c10d86)) (q (w 0x172443d805700fa 0x248401e800901ee 0x6607c8019012a 0x3ac0ac808f00b5) (w 0x86029809b058a 0x141c2828087007d 0x94027402f8076 0x159c01080cb01a2)))) (q (q (q (w 0x134c2e481190846 0x9643580f709c2 0x3440b786090229 0x3dc2e480190042) (w 0x1062b68920807b 0x14c04d82c5020d 0x11e16782d701a2 0x6449084d30082)) (q (w 0x1064908019004a 0x3bc08c868512bd 0xf2423a80e70662 0x5c42b812f01a6) (w 0x124142828701ea 0x21ac04a80f7028a 0x58403c812e8093 0x260c198800508ea))) (q (q (w 0x25407783d700aa 0xc2002c6150bde 0x1254490803d0042 0x3dc002886b0032) (w 0x11c490809510d6 0x12401280410d82 0x136c27084e30a8e 0x3dc00c892109a6)) (q (w 0x34c0738130804b 0xf643580d10bc6 0xb5c068802f0041 0x46420c8019027a) (w 0x24842b5802f9242 0x12940ad4041804a 0x1042b4404f856a 0x172020c0251242))))) (q (q (q (q (w 0x6dc12b82a3012e 0x90415c86a502c6 0x12401080d1007a 0x21ac22e8019092a) (w 0x186c36086090a8e 0x10436385a90d7e 0x3d2017c119005e 0x2dc03983ff0116)) (q (w 0xf402f802e807b 0x3dc20c811900a2 0x17642a3886b0032 0xbe02086c10c7e) (w 0x34c02980650135 0xae4091812901a2 0x8941828309056e 0x21ac07b8921000a))) (q (q (w 0x10436385a90d82 0x151c22e8049005e 0x6449080470032 0x1dc0db8028800b) (w 0x17245168145047e 0x31c027402990d6 0x11e02f850501e2 0xf744ab84450165)) (q (w 0x11c06886a50e1a 0x186c43585c90052 0xa602f810507ae 0x4f416b804701a1) (w 0x19644c180050052 0x6449080ef07ae 0x182435f854710d6 0x16a4360865f0c2a)))) (q (q (q (w 0x1601780410d8e 0x34416b816f0061 0x142014c86b1242 0x141c02f805b007a) (w 0x125400280290042 0x151c43580f70032 0x1b0431f86090bb2 0x23aa002c02f0082)) (q (w 0x19dc049804d0102 0x151c19d886b0222 0x3bc08c83d711b2 0x9407b85c91242) (w 0xa600280950882 0x210c15182030145 0x19dc45d861b0126 0x90415c86c10d7e))) (q (q (w 0x1aa017c2d711ca 0x6426280590382 0x2c4061803d94be 0x151c435802f01a2) (w 0x248420c84210846 0x25401280f70032 0x54c4e1402f800a 0x10626181170162)) (q (w 0xf405784a10ac5 0x3ec010804114be 0x3d2010c0050032 0x1a7c3378011003a) (w 0x1b1406986770c7e 0xa2c01886c10d86 0x4c416b88e50bc6 0x151c435802101a2)))))) (q (q (q (q (q (w 0x3dc00c84951242 0xa40028095004a 0xd4c05e4005805e 0x30400d8007102a) (w 0x6601d803f01c6 0x6408680e300b5 0x9c4072810a8037 0x19644af80a10662)) (q (w 0x1a407680f4803b 0x18140db80dc8043 0x18ac2d586250d7e 0x4f45168145047e) (w 0x5ba012c86b1242 0x34416b81510c0a 0x151c43580250032 0x50c07c8921000a))) (q (q (w 0x1152014c1190832 0x18ac052824501b6 0x1fc32b402f8cea 0x215c06480a90006) (w 0x57c072801d0ba6 0x134c27482cf00ce 0x15a42b6800f0662 0x1afc06f865912be)) (q (w 0x9403b802f0cba 0x14077854710d6 0x277a001c45d1242 0x8c0698109050e) (w 0x2940108245002e 0x19d4303862b1302 0x7608680e2801f 0x15b406882cf0035)))) (q (q (q (w 0x9400786bf0dbe 0x2484001854710d6 0x50c07c80050012 0x1f4c29c40038052) (w 0x14401f85d50142 0x1b0430a802a801f 0x35c2e780610156 0xf5c1ec85c9018a)) (q (w 0x2d4090401b87b6 0x1164339881b0fa6 0x1a400b801b028e 0x1084211800f0192) (w 0xf6c29f89210832 0x28b409e83d701de 0x17240318038801f 0x1b1c30485a9036e))) (q (q (w 0x514007856d0d82 0x21ac29f8921027a 0x7c2f18102801f 0x6e435892105ae) (w 0x54c02d80c70039 0x3c00d80d10032 0xc1eb80ef0a8e 0x50c07c80050012)) (q (w 0xcec09b80268007 0x1a2c4af811d0932 0x21436086bf0cbe 0x542e3836b09be) (w 0x3e2e480ef0232 0x248451680bf0241 0x2b4052848c8033 0x1ec06b85d10646))))) (q (q (q (q (w 0x4e200dc243048a 0x6c16f813f06fe 0x6e21184210832 0xf9400ec32501e5) (w 0x19cc32886051196 0x26431585ab0bae 0x294009801c8043 0x1b0435f85d90c12)) (q (w 0x264010801b122a 0x23fc07a401b8b92 0x21541ff84030662 0x232c42b401d8172) (w 0x24543608677019e 0x34c00e841902a6 0x21ac00c82610036 0x2400783e70a8e))) (q (q (w 0x3404a814301f2 0x180a007c9210006 0xdc036816b018a 0x34c0058129111e) (w 0x2e516853f0b92 0x180c055812700d9 0xdc0b580c50b9e 0x21ac0a2853913e2)) (q (w 0x16a400580c90a8e 0x1a0c36086c70c2a 0x146c09e8a2d0242 0x14fc49085c9000a) (w 0x1342005c3db07ae 0x35c2e989e7015a 0x6604c828700ce 0x6e360867701fd)))) (q (q (q (w 0x62010c2df0a66 0x3ca00cc4210846 0x182400980cd01fa 0x1b0435f86770bb2) (w 0x8400c89150a32 0x172409482870132 0x106400d89148027 0x21ac00980d3003a)) (q (w 0x5400582610a8e 0x14fc1ec83d707b6 0x25407c8009001e 0xe4908003001a) (w 0x297c158882b013d 0x38404489ad143e 0x12f427884a7022e 0x2ba004c003000a))) (q (q (w 0x704003805902aa 0x297c15882b305d6 0x12f404480bb00e2 0x2e016864e800f) (w 0x18542f380330089 0x14dc11a81ca801b 0x7c23d810f11d2 0x12a425380d1046e)) (q (w 0x12f427880091352 0x562004c0050006 0x1ba007c4bd0112 0x239410281d3006a) (w 0x189c36082a3060a 0x12c15c800d0c3a 0x254220800f01a2 0x46421084230012))))))) (q (q (q (q (w 0xc002851b0832 0x51409e89210b92 0x28b42a3886b047e 0x3652f82b08013) (w 0x3c0068ab31055 0xc00284bd0112 0x1400184bd0176 0x20c4124805c801b)) (q (w 0x16a407488cd036e 0x1b1c0d586090c36 0x15b40a486c10d7e 0x2400680d10572) (w 0x151c4358145047e 0x12f424a813d145a 0x2649080050006 0x2e003800b01a1))) (q (q (w 0x100c0058a130271 0x46405c885507fe 0x21ac2f180d30832 0x1c06882d70a8e) (w 0x248400280030012 0x95c1ed8042801b 0x179c30d85a9036e 0x1b0435f86c70c12)) (q (w 0x2c04a856d0882 0x90449082d7092a 0x2e00380d10572 0x5c22b811308a5) (w 0x1b040a086770022 0xb404a856d0882 0x34005828510ae 0x21ac12085e301a6)))) (q (w 0x1c06882d70a8e 0x146c2e489210012 0x40018495000a 0x122) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h32 h42 h44 h46 h48 h50 h52 h58 h59 h61 h64 h114 h122 h123 h125 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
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
  have u110 := (R u46 Z2329 46)
  have u45 := (R u48 (R u46 (R u42 Z2330 42) 46) 48)
  have u38 := (R u48 (R u46 (R u42 Z2340 42) 46) 48)
  have u62 := (R u48 (R u46 (R u42 Z2341 42) 46) 48)
  have u14 := (R u48 (R u46 (R u42 Z2342 42) 46) 48)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2184186 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u7 Z1120 7),Z2257,Z3545⟩,⟨(R u1 Z373 1),(R u32 Z1380 32),Z2683,Z3786⟩,⟨(R u70 Z676 70),(R u32 Z1589 32),Z2841,Z3956⟩,⟨Z937,Z1864,(R (R Z3263 u123 123) u125 125),Z4085⟩⟩,⟨⟨(R u6 (R u1 Z41 1) 6),Z1158,(R u48 Z2390 48),Z3613⟩,⟨Z474,Z1428,Z2729,Z3830⟩,⟨(R u71 Z732 71),Z1693,(R (R Z2880 u52 52) u64 64),Z3991⟩,⟨Z999,(R Z1952 u110 110),Z3331,(R (R Z4138 u45 45) u62 62)⟩⟩,⟨⟨Z161,(R u57 Z1223 57),(R u57 (R u50 Z2490 50) 57),Z3656⟩,⟨Z519,Z1514,Z2783,Z3883⟩,⟨(R (R Z840 u89 89) u113 113),Z1769,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4031⟩,⟨Z1039,Z2005,Z3384,Z1039⟩⟩,⟨⟨(R u71 Z309 71),Z1322,(R (R Z2616 u52 52) u59 59),Z3721⟩,⟨Z580,(R u32 Z1544 32),Z2814,Z3930⟩,⟨Z898,(R (R Z1824 u44 44) u52 52),(R u122 Z3197 122),Z4058⟩,⟨(R u6 Z1077 6),(R u42 Z2126 42),Z3443,(R u6 Z1077 6)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u7 Z1129 7),(R (R Z2270 u106 106) u112 112),Z3566⟩,⟨Z391,Z1389,Z2693,Z3792⟩,⟨(R u7 Z697 7),(R (R u32 Z1612 32) u64 64),Z2846,Z3970⟩,⟨Z947,Z1883,(R (R Z3313 u96 96) u112 112),Z4089⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u32 Z1178 32),Z2419,Z3619⟩,⟨Z495,Z1457,(R (R Z2748 u113 113) u125 125),Z3837⟩,⟨(R u48 (R u32 Z758 32) 48),(R Z1742 u114 114),Z2886,(R Z4010 u60 60)⟩,⟨Z1003,(R u7 Z1971 7),Z3339,(R Z4156 u62 62)⟩⟩,⟨⟨Z187,(R u57 Z1232 57),(R u57 Z2499 57),Z3663⟩,⟨Z527,(R Z1529 u96 96),Z2794,Z3896⟩,⟨Z856,Z1778,(R u122 (R (R Z2998 u106 106) u114 114) 122),Z4036⟩,⟨Z1048,(R u48 Z2028 48),Z3390,Z1048⟩⟩,⟨⟨(R u71 Z313 71),Z1354,Z2630,Z3758⟩,⟨Z613,Z1571,Z2820,(R Z3934 u60 60)⟩,⟨Z907,Z1832,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4062⟩,⟨(R u70 Z1091 70),(R (R Z2191 u44 44) u59 59),Z3488,(R u70 Z1091 70)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u71 Z1144 71),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3572⟩,⟨(R (R Z417 u89 89) u105 105),Z1405,(R Z2697 u114 114),Z3809⟩,⟨(R u71 Z714 71),(R u1 Z1647 1),Z2853,(R Z3974 u60 60)⟩,⟨(R Z977 u52 52),Z1895,Z3317,Z4109⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1193,Z2424,Z3625⟩,⟨Z503,(R (R Z1477 u89 89) u125 125),Z2753,Z3854⟩,⟨(R u1 Z795 1),Z1746,Z2903,Z4016⟩,⟨Z1022,(R u71 Z1991 71),Z3353,(R Z4160 u62 62)⟩⟩,⟨⟨(R (R (R u6 (R Z264 u5 5) 6) u14 14) u38 38),Z1275,(R u50 Z2560 50),Z3707⟩,⟨Z563,(R u32 Z1535 32),(R Z2805 u114 114),Z3908⟩,⟨Z866,Z1786,(R u122 Z3092 122),(R Z4045 u60 60)⟩,⟨(R Z1056 u69 69),(R Z2059 u112 112),Z3425,(R Z1056 u69 69)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z1371 u89 89) u123 123),(R (R Z2644 u113 113) u123 123),Z3763⟩,⟨Z622,Z1576,Z2833,Z3941⟩,⟨Z921,Z1841,(R (R Z3237 u59 59) u61 61),Z4072⟩,⟨(R u70 Z1100 70),Z2201,Z3512,(R u70 Z1100 70)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u71 Z1152 71),Z2382,Z3589⟩,⟨(R u42 Z437 42),Z1421,(R Z2721 u61 61),Z3826⟩,⟨(R u71 Z726 71),(R u65 Z1670 65),Z2857,Z3983⟩,⟨Z992,(R u70 Z1938 70),Z3321,Z4128⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1213 u96 96),(R u48 (R u46 Z2437 46) 48),Z3651⟩,⟨Z510,(R u32 Z1482 32),(R u50 Z2766 50),Z3875⟩,⟨Z814,Z1754,Z2909,Z4027⟩,⟨Z1032,(R u71 Z2000 71),Z3376,Z4164⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R Z1292 u58 58),(R (R u50 Z2566 50) u58 58),Z3713⟩,⟨Z576,(R u32 Z1539 32),Z2810,Z3916⟩,⟨(R Z894 u114 114),Z1798,Z3096,Z4049⟩,⟨(R u6 Z1071 6),(R u57 (R u42 Z2072 42) 57),Z3434,(R u6 Z1071 6)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1375,Z2679,Z3780⟩,⟨(R u70 Z664 70),(R Z1582 u96 96),Z2837,Z3949⟩,⟨Z929,Z1849,Z3257,Z4076⟩,⟨Z1110,(R (R Z2219 u105 105) u123 123),Z3521,Z1110⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u7 Z1122 7),Z2258,Z3546⟩,⟨(R u1 Z379 1),(R u32 Z1381 32),Z2690,Z3787⟩,⟨(R Z682 u110 110),(R u32 Z1595 32),Z2843,Z3960⟩,⟨Z939,(R (R (R Z1874 u5 5) u38 38) u45 45),Z3291,Z4086⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),(R u32 Z1168 32),(R u48 Z2392 48),Z3614⟩,⟨Z484,(R Z1450 u61 61),Z2736,Z3832⟩,⟨Z739,(R u50 (R u42 Z1701 42) 50),(R (R Z2881 u52 52) u64 64),(R Z3998 u45 45)⟩,⟨Z1000,Z1958,Z3333,Z4153⟩⟩,⟨⟨Z162,(R u57 Z1225 57),(R u57 (R u50 Z2493 50) 57),Z3658⟩,⟨Z521,Z1516,Z2787,Z3884⟩,⟨Z845,Z1774,(R u122 (R u121 Z2973 121) 122),Z4032⟩,⟨Z1041,Z2011,Z3385,Z1041⟩⟩,⟨⟨(R u71 Z310 71),(R Z1344 u59 59),(R Z2617 u52 52),Z3722⟩,⟨(R (R (R Z602 u5 5) u14 14) u45 45),Z1547,Z2815,Z3931⟩,⟨Z900,(R (R Z1825 u44 44) u52 52),(R (R Z3208 u110 110) u125 125),Z4059⟩,⟨Z1079,(R u46 (R u42 Z2135 42) 46),Z3445,Z1079⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u7 Z1130 7),(R (R Z2275 u106 106) u112 112),Z3568⟩,⟨(R u65 Z396 65),(R u32 Z1392 32),(R Z2694 u114 114),Z3803⟩,⟨(R u7 Z701 7),(R (R u32 Z1613 32) u64 64),Z2847,Z3971⟩,⟨Z951,Z1886,(R (R Z3314 u96 96) u112 112),Z4103⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u32 Z1181 32),Z2420,Z3620⟩,⟨Z496,Z1462,(R Z2750 u125 125),Z3839⟩,⟨Z766,(R (R Z1743 u106 106) u114 114),Z2890,(R Z4011 u62 62)⟩,⟨Z1004,(R u7 Z1976 7),Z3341,Z4157⟩⟩,⟨⟨Z188,(R u57 Z1235 57),(R u57 Z2502 57),Z3665⟩,⟨(R Z550 u44 44),(R Z1530 u96 96),(R Z2800 u114 114),Z3897⟩,⟨(R u50 Z858 50),Z1780,(R u122 Z3089 122),Z4038⟩,⟨(R Z1051 u69 69),(R Z2034 u38 38),Z3403,(R Z1051 u69 69)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1356,Z2639,Z3760⟩,⟨Z616,Z1572,Z2821,(R Z3935 u62 62)⟩,⟨Z913,Z1833,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4063⟩,⟨(R u70 Z1093 70),(R Z2192 u44 44),Z3501,(R u70 Z1093 70)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1146 71),(R (R Z2326 u110 110) u125 125),Z3574⟩,⟨Z421,Z1409,(R Z2699 u114 114),Z3810⟩,⟨(R u71 Z720 71),(R u1 Z1653 1),Z2854,(R Z3975 u62 62)⟩,⟨Z981,(R Z1900 u69 69),Z3318,(R Z4110 u60 60)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1196,Z2425,Z3629⟩,⟨Z504,(R (R Z1479 u89 89) u125 125),(R u50 Z2754 50),Z3861⟩,⟨(R u1 Z798 1),Z1749,Z2905,Z4017⟩,⟨(R Z1025 u5 5),(R u71 Z1993 71),Z3372,Z4161⟩⟩,⟨⟨(R u70 Z277 70),Z1277,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3708⟩,⟨Z569,(R u32 Z1536 32),Z2806,Z3909⟩,⟨Z872,Z1789,(R u122 Z3093 122),(R Z4046 u62 62)⟩,⟨(R u6 Z1060 6),(R Z2061 u112 112),Z3427,(R u6 Z1060 6)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z1372 u89 89) u123 123),(R Z2645 u123 123),Z3775⟩,⟨Z625,Z1578,Z2834,Z3946⟩,⟨Z925,Z1846,Z3245,Z4073⟩,⟨(R u70 Z1102 70),Z2203,Z3515,(R u70 Z1102 70)⟩⟩⟩,⟨⟨⟨Z35,(R u71 Z1153 71),(R u48 Z2387 48),Z3591⟩,⟨Z448,(R Z1423 u96 96),(R Z2722 u61 61),Z3827⟩,⟨(R u71 Z727 71),(R u65 Z1673 65),Z2859,Z3984⟩,⟨Z995,(R u70 Z1941 70),Z3323,(R Z4129 u60 60)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1214 u96 96),(R u48 (R u46 Z2439 46) 48),Z3652⟩,⟨Z512,(R u32 Z1483 32),(R (R Z2777 u38 38) u62 62),Z3880⟩,⟨(R u65 Z821 65),Z1760,(R u57 Z2926 57),Z4028⟩,⟨Z1034,(R u71 Z2002 71),Z3378,(R (R Z4165 u60 60) u62 62)⟩⟩,⟨⟨(R u7 Z296 7),(R Z1293 u58 58),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3716⟩,⟨Z577,(R u32 Z1540 32),Z2811,Z3920⟩,⟨(R Z895 u114 114),Z1799,Z3097,Z4051⟩,⟨(R u6 Z1073 6),(R u57 (R u42 Z2074 42) 57),Z3436,(R u6 Z1073 6)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u32 Z1376 32),Z2680,Z3782⟩,⟨(R u70 Z667 70),(R Z1583 u96 96),Z2838,Z3950⟩,⟨Z931,Z1850,(R (R Z3258 u123 123) u125 125),Z4078⟩,⟨(R u7 Z1113 7),(R (R Z2220 u105 105) u123 123),Z3522,(R u7 Z1113 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u7 Z1126 7),Z2259,Z3563⟩,⟨(R u1 Z382 1),(R u32 Z1386 32),Z2691,Z3789⟩,⟨Z686,(R (R u32 Z1609 32) u64 64),Z2844,(R Z3962 u45 45)⟩,⟨Z942,(R (R (R Z1876 u5 5) u38 38) u45 45),Z3292,(R Z4087 u60 60)⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u32 Z1172 32),Z2399,Z3615⟩,⟨Z490,(R Z1451 u61 61),Z2742,Z3833⟩,⟨(R u48 Z746 48),(R u50 (R u42 Z1707 42) 50),(R (R Z2884 u52 52) u64 64),Z4007⟩,⟨Z1001,(R u7 Z1965 7),Z3335,Z4154⟩⟩,⟨⟨Z163,(R u57 Z1226 57),(R u57 (R u50 Z2496 50) 57),Z3660⟩,⟨Z522,Z1517,Z2788,Z3885⟩,⟨(R u50 Z849 50),Z1775,(R u122 (R u121 Z2976 121) 122),Z4033⟩,⟨Z1043,(R u48 Z2016 48),Z3386,Z1043⟩⟩,⟨⟨(R u71 Z311 71),(R Z1345 u59 59),(R (R Z2618 u52 52) u59 59),Z3724⟩,⟨(R (R (R Z604 u5 5) u14 14) u45 45),Z1549,Z2817,Z3932⟩,⟨Z902,Z1828,Z3211,(R Z4060 u60 60)⟩,⟨(R u70 Z1086 70),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3446,(R u70 Z1086 70)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u71 Z1139 71),Z2317,Z3569⟩,⟨(R u65 Z399 65),Z1403,(R Z2695 u114 114),Z3805⟩,⟨(R u7 Z703 7),Z1640,Z2849,Z3972⟩,⟨Z952,Z1889,(R (R Z3315 u96 96) u112 112),Z4107⟩⟩,⟨⟨Z88,Z1186,Z2421,Z3621⟩,⟨Z500,Z1468,(R (R Z2751 u113 113) u125 125),Z3840⟩,⟨(R (R Z789 u96 96) u112 112),(R (R Z1744 u106 106) u114 114),Z2891,(R Z4012 u62 62)⟩,⟨Z1013,(R u7 Z1978 7),Z3351,Z4158⟩⟩,⟨⟨Z189,Z1269,(R u57 Z2503 57),Z3670⟩,⟨(R Z553 u44 44),(R Z1533 u96 96),(R Z2801 u114 114),Z3901⟩,⟨(R u50 Z860 50),Z1783,(R u122 Z3090 122),Z4043⟩,⟨(R Z1053 u69 69),Z2043,Z3410,(R Z1053 u69 69)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1365,(R (R Z2641 u113 113) u123 123),Z3761⟩,⟨Z618,Z1573,Z2823,(R Z3936 u62 62)⟩,⟨Z916,Z1837,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4065⟩,⟨(R u70 Z1095 70),(R (R Z2193 u44 44) u59 59),Z3505,(R u70 Z1095 70)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1148 71),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3575⟩,⟨Z424,Z1410,Z2700,Z3817⟩,⟨(R u71 Z721 71),(R u1 Z1655 1),Z2855,(R Z3976 u62 62)⟩,⟨Z983,(R Z1901 u69 69),Z3319,(R Z4111 u62 62)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1202,Z2427,Z3644⟩,⟨Z506,(R (R Z1480 u89 89) u125 125),Z2757,Z3866⟩,⟨(R u1 Z804 1),Z1751,Z2907,Z4020⟩,⟨(R Z1027 u5 5),(R u71 Z1997 71),Z3373,(R Z4162 u60 60)⟩⟩,⟨⟨(R u70 Z278 70),Z1283,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3710⟩,⟨Z574,(R u32 Z1537 32),Z2807,Z3910⟩,⟨Z873,Z1794,(R u122 Z3094 122),Z4047⟩,⟨(R u6 Z1063 6),(R Z2062 u112 112),Z3432,(R u6 Z1063 6)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z1373 u123 123),(R (R Z2646 u113 113) u123 123),Z3776⟩,⟨(R Z627 u69 69),Z1579,Z2835,Z3947⟩,⟨Z926,Z1847,Z3246,(R Z4074 u60 60)⟩,⟨(R u70 Z1103 70),Z2214,Z3517,(R u70 Z1103 70)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u71 Z1155 71),(R u48 Z2388 48),Z3593⟩,⟨(R Z472 u106 106),(R Z1424 u96 96),(R Z2724 u61 61),Z3828⟩,⟨(R u71 Z729 71),(R u65 Z1679 65),Z2863,Z3986⟩,⟨Z996,(R u70 Z1944 70),Z3325,(R Z4130 u62 62)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1215 u96 96),(R u48 (R u46 Z2450 46) 48),Z3653⟩,⟨Z513,Z1486,Z2781,Z3881⟩,⟨(R u65 Z824 65),Z1763,(R u57 Z2927 57),(R Z4029 u60 60)⟩,⟨Z1035,(R u71 Z2003 71),Z3380,(R Z4166 u60 60)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z1295 u58 58),Z2594,Z3718⟩,⟨Z578,(R u32 Z1541 32),Z2812,(R Z3922 u45 45)⟩,⟨(R Z896 u114 114),Z1812,(R Z3103 u123 123),Z4053⟩,⟨(R u6 Z1074 6),(R u57 Z2080 57),Z3437,(R u6 Z1074 6)⟩⟩,⟨⟨Z368,Z1377,Z2681,Z3783⟩,⟨(R u70 Z670 70),(R Z1584 u96 96),Z2839,Z3951⟩,⟨Z933,Z1851,(R (R Z3259 u123 123) u125 125),Z4080⟩,⟨(R u7 Z1116 7),(R Z2221 u123 123),Z3524,(R u7 Z1116 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u7 Z1127 7),Z2269,Z3564⟩,⟨(R u1 Z386 1),(R u32 Z1387 32),Z2692,Z3791⟩,⟨(R u7 Z688 7),(R (R u32 Z1610 32) u64 64),Z2845,Z3968⟩,⟨Z945,Z1880,Z3295,(R Z4088 u62 62)⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u32 Z1174 32),Z2401,Z3616⟩,⟨Z493,(R Z1454 u61 61),(R (R Z2747 u113 113) u125 125),Z3835⟩,⟨(R u48 (R u32 Z749 32) 48),Z1720,(R (R Z2885 u52 52) u64 64),(R Z4009 u60 60)⟩,⟨Z1002,(R u7 Z1967 7),Z3337,(R Z4155 u60 60)⟩⟩,⟨⟨Z164,(R u57 Z1229 57),(R u57 (R u50 Z2497 50) 57),Z3661⟩,⟨Z526,(R Z1528 u96 96),Z2793,Z3886⟩,⟨(R u50 Z854 50),Z1777,(R u122 (R u121 Z2979 121) 122),Z4034⟩,⟨Z1045,(R u48 Z2019 48),Z3388,Z1045⟩⟩,⟨⟨(R u71 Z312 71),(R Z1346 u59 59),Z2627,Z3756⟩,⟨Z610,Z1550,Z2819,(R Z3933 u60 60)⟩,⟨Z905,Z1831,Z3231,(R Z4061 u62 62)⟩,⟨(R u70 Z1089 70),Z2170,Z3486,(R u70 Z1089 70)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u71 Z1142 71),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3570⟩,⟨(R u65 Z405 65),Z1404,(R Z2696 u114 114),Z3806⟩,⟨(R u7 Z706 7),(R u1 Z1644 1),Z2850,(R Z3973 u60 60)⟩,⟨(R Z973 u52 52),Z1892,(R (R Z3316 u96 96) u112 112),Z4108⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1190,Z2422,Z3623⟩,⟨Z501,(R (R Z1476 u89 89) u125 125),(R (R Z2752 u113 113) u125 125),Z3841⟩,⟨(R (R Z790 u96 96) u112 112),(R (R Z1745 u106 106) u114 114),Z2902,Z4015⟩,⟨Z1019,(R u71 Z1988 71),Z3352,(R Z4159 u60 60)⟩⟩,⟨⟨Z190,Z1272,(R u57 Z2505 57),Z3696⟩,⟨Z562,Z1534,(R Z2802 u114 114),Z3906⟩,⟨(R u50 Z863 50),Z1784,(R u122 Z3091 122),Z4044⟩,⟨(R Z1055 u69 69),Z2049,Z3424,(R Z1055 u69 69)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z1370 u89 89) u123 123),(R (R Z2642 u113 113) u123 123),Z3762⟩,⟨Z619,Z1575,Z2824,Z3938⟩,⟨Z919,Z1839,(R (R Z3236 u59 59) u64 64),Z4071⟩,⟨(R u70 Z1097 70),(R (R Z2194 u44 44) u59 59),Z3510,(R u70 Z1097 70)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1150 71),(R (R Z2328 u105 105) u125 125),Z3579⟩,⟨(R u42 Z431 42),Z1411,Z2704,Z3823⟩,⟨(R u71 Z723 71),Z1661,Z2856,Z3978⟩,⟨Z986,(R u70 Z1935 70),Z3320,Z4127⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1210 u96 96),(R Z2433 u112 112),Z3645⟩,⟨Z507,Z1481,(R u50 Z2760 50),Z3868⟩,⟨(R u1 Z809 1),Z1752,Z2908,Z4026⟩,⟨(R Z1028 u5 5),(R u71 Z1999 71),Z3375,(R Z4163 u62 62)⟩⟩,⟨⟨(R u70 Z279 70),(R Z1291 u58 58),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3712⟩,⟨Z575,(R u32 Z1538 32),Z2808,Z3911⟩,⟨Z892,Z1795,Z3095,Z4048⟩,⟨(R u6 Z1069 6),(R u57 (R u42 Z2067 42) 57),Z3433,(R u6 Z1069 6)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z1374 u89 89) u123 123),Z2678,Z3778⟩,⟨(R u70 Z661 70),(R Z1581 u96 96),Z2836,Z3948⟩,⟨Z928,Z1848,Z3247,(R Z4075 u62 62)⟩,⟨Z1105,(R (R Z2217 u105 105) u123 123),Z3519,Z1105⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u71 Z1156 71),(R u48 Z2389 48),Z3596⟩,⟨(R Z473 u106 106),(R Z1427 u96 96),(R Z2726 u61 61),Z3829⟩,⟨(R u71 Z730 71),(R (R Z1687 u105 105) u113 113),Z2875,Z3987⟩,⟨Z998,(R u70 Z1950 70),Z3328,(R (R Z4137 u45 45) u60 60)⟩⟩,⟨⟨Z141,(R u57 Z1220 57),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3654⟩,⟨Z516,(R u32 Z1492 32),Z2782,Z3882⟩,⟨(R u65 Z830 65),Z1768,(R u57 Z2928 57),(R Z4030 u62 62)⟩,⟨Z1037,(R u71 Z2004 71),Z3382,(R Z4167 u62 62)⟩⟩,⟨⟨(R u71 Z308 71),(R Z1316 u89 89),(R (R Z2615 u52 52) u59 59),Z3719⟩,⟨Z579,(R u32 Z1543 32),Z2813,Z3928⟩,⟨(R Z897 u114 114),(R (R Z1820 u44 44) u52 52),(R u122 Z3195 122),Z4057⟩,⟨(R u6 Z1076 6),(R u46 (R u42 Z2124 42) 46),Z3439,(R u6 Z1076 6)⟩⟩,⟨⟨(R u1 Z370 1),Z1378,Z2682,Z3784⟩,⟨(R u70 Z673 70),(R Z1585 u96 96),Z2840,Z3955⟩,⟨Z935,Z1852,(R (R Z3260 u123 123) u125 125),Z4084⟩,⟨(R u7 Z1118 7),(R (R Z2222 u105 105) u123 123),Z3531,(R u7 Z1118 7)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
