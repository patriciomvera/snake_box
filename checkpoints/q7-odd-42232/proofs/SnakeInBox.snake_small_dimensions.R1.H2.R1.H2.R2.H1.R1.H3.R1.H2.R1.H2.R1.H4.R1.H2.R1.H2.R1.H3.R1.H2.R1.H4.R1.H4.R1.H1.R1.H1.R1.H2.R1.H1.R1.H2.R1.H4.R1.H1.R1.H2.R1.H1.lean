import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s2438096 : Store4 := (node (node (node (node (node (lf 286739) (lf 11437233557518980268054) (lf 9445746397716005191840) (lf 3416479)) (node (lf 86871620378770) (lf 516143) (lf 7584211023) (lf 86871620378770)) (node (lf 2885984291) (lf 8560262142083443769540) (lf 3514795) (lf 2885984291)) (node (lf 4094009381) (lf 118761551593620) (lf 3424585) (lf 4094009381))) (node (node (lf 630813) (lf 66524279136297) (lf 1892455) (lf 1376296)) (node (lf 7969822190145161560200) (lf 1441185969646010400) (lf 1657386792662171696) (lf 7969822190145161560200)) (node (lf 10773132750418941878306) (lf 14027432133) (lf 3227927) (lf 10773132750418941878306)) (node (lf 7449468971) (lf 136904298930329) (lf 3424599) (lf 7449468971))) (node (node (lf 3422740499) (lf 136901614297241) (lf 136904835915945) (lf 1490998)) (node (lf 10537361557) (lf 5167980613) (lf 3080313) (lf 10537361557)) (node (lf 100617059377319) (lf 16040714439) (lf 3506473) (lf 100617059377319)) (node (lf 11216124826914795126824) (lf 53332555767837) (lf 3375461) (lf 11216124826914795126824))) (node (node (lf 99516339658901) (lf 4094124085) (lf 13355938164155175485482) (lf 136354475212896)) (node (lf 14966595743) (lf 6912811079) (lf 901214) (lf 14966595743)) (node (lf 128105521160359) (lf 5704933395) (lf 3473719) (lf 128105521160359)) (node (lf 31339638579237) (lf 778319) (lf 3457393) (lf 31339638579237)))) (node (node (node (lf 1335443) (lf 101167352037526) (lf 876643) (lf 102264782405656)) (node (lf 10330428900450345598996) (lf 4228341791) (lf 7449960495) (lf 10330428900450345598996)) (node (lf 11208532131) (lf 12175328519692063703115) (lf 3211529) (lf 11208532131)) (node (lf 12684992683) (lf 188022797254678) (lf 3342667) (lf 12684992683))) (node (node (lf 1679517) (lf 31339638497305) (lf 1612345298024710182) (lf 128654940913716)) (node (lf 87421711769747) (lf 5033746499) (lf 141303419314353) (lf 87421711769747)) (node (lf 94569275629730) (lf 7449747535) (lf 3424537) (lf 94569275629730)) (node (lf 12819243183) (lf 52233044189211) (lf 3359067) (lf 12819243183))) (node (node (lf 10403111059) (lf 136901614182553) (lf 132506789159081) (lf 131953878499386)) (node (lf 12684861589) (lf 117111478853827) (lf 25233924152) (lf 12684861589)) (node (lf 127005338427555) (lf 62128917192777) (lf 3178801) (lf 127005338427555)) (node (lf 131953275027628) (lf 121510733455565) (lf 3506533) (lf 131953275027628))) (node (node (lf 954848893111279762) (lf 33539064504349) (lf 7315742765) (lf 136354877866086)) (node (lf 14966579351) (lf 127007083520195) (lf 17249009904) (lf 14966579351)) (node (lf 8560118009301034123400) (lf 1744981) (lf 3440955) (lf 8560118009301034123400)) (node (lf 11363464596172608782356) (lf 123160269275294) (lf 3473779) (lf 11363464596172608782356)))) (node (node (node (lf 40134926082057) (lf 3825655861) (lf 6913024035) (lf 136349643374616)) (node (lf 88520954929301) (lf 105015844192430) (lf 132507192090855) (lf 88520954929301)) (node (lf 1351717) (lf 7315497035) (lf 3260685) (lf 1351717)) (node (lf 15906250925) (lf 123709622493385) (lf 3375445) (lf 15906250925))) (node (node (lf 1433759) (lf 8120639529) (lf 130857454854310) (lf 102266795671606)) (node (lf 1946378261) (lf 13624713411) (lf 8892402629997261095088) (lf 1946378261)) (node (lf 30239724216359) (lf 7449731143) (lf 3195163) (lf 30239724216359)) (node (lf 16040452263) (lf 12765570287405265141786) (lf 3342685) (lf 16040452263))) (node (node (lf 46732801122323) (lf 1531963) (lf 1080992019110232232) (lf 128656283091016)) (node (lf 6375612447) (lf 116561655931074) (lf 140754200363192) (lf 6375612447)) (node (lf 1035923583082487970) (lf 123709085573321) (lf 3375413) (lf 1035923583082487970)) (node (lf 3557187619) (lf 1826911) (lf 3457383) (lf 3557187619))) (node (node (lf 3691192343) (lf 103916399665309) (lf 132507057873101) (lf 1917034)) (node (lf 2214830105) (lf 1646665) (lf 3187075) (lf 2214830105)) (node (lf 837765199746654370) (lf 1531274456545771540) (lf 3522881) (lf 837765199746654370)) (node (lf 103366442524820) (lf 1585320401457250336) (lf 3408249) (lf 103366442524820)))) (node (node (node (lf 11275534473) (lf 3825655849) (lf 195720318304324) (lf 102265856147496)) (node (lf 119309428007061) (lf 4228259873) (lf 1080995317913796782) (lf 119309428007061)) (node (lf 29140078370853) (lf 6241755205) (lf 3244303) (lf 29140078370853)) (node (lf 8707709976289488486564) (lf 119311307448473) (lf 3490133) (lf 8707709976289488486564))) (node (node (lf 1543675923) (lf 101717107974297) (lf 136905372803303) (lf 126456051843126)) (node (lf 4093878293) (lf 46734412128323) (lf 811091) (lf 4093878293)) (node (lf 56628540137507) (lf 14966989007) (lf 3227943) (lf 56628540137507)) (node (lf 3288719401) (lf 53332555817045) (lf 3440993) (lf 3288719401))) (node (node (lf 46732801187861) (lf 11584834533905444192282) (lf 61030211084363) (lf 123159932829786)) (node (lf 6375596055) (lf 4899528771) (lf 1925339) (lf 6375596055)) (node (lf 10920724715757726105608) (lf 1080978823360118984) (lf 3506485) (lf 10920724715757726105608)) (node (lf 3959840803) (lf 6510338079) (lf 3285391) (lf 3959840803))) (node (node (lf 87421443301523) (lf 1564735) (lf 130307833036972) (lf 87421443301523)) (node (lf 123705863938201) (lf 1477224663142137864) (lf 3326211) (lf 123705863938201)) (node (lf 3020251173) (lf 119311307415701) (lf 3342661) (lf 3020251173)) (node (lf 1499191) (lf 123709890961569) (lf 3506553) (lf 1499191))))) (node (node (node (node (lf 548883) (lf 11437260579666835849238) (lf 9445746397716005126304) (lf 3383707)) (node (lf 100065759912082) (lf 516127) (lf 7584210991) (lf 100065759912082)) (node (lf 3422855203) (lf 8560262142083443769480) (lf 3547567) (lf 3422855203)) (node (lf 7315234853) (lf 120960574849172) (lf 3457353) (lf 7315234853))) (node (node (lf 630829) (lf 3825639465) (lf 61029808365639) (lf 100067638165556)) (node (lf 1269787) (lf 1441184869865881632) (lf 1657386792527724592) (lf 1269787)) (node (lf 99517145063587) (lf 14832738501) (lf 3277079) (lf 99517145063587)) (node (lf 4228243495) (lf 136903761928345) (lf 3473751) (lf 4228243495))) (node (node (lf 5570224147) (lf 101716973658265) (lf 128108608430249) (lf 123157785346106)) (node (lf 12684861595) (lf 5704851525) (lf 25233924152) (lf 12684861595)) (node (lf 127005338443943) (lf 8781650092566125297862) (lf 3522857) (lf 127005338443943)) (node (lf 132503030849705) (lf 12839366271999406604316) (lf 3391845) (lf 132503030849705))) (node (node (lf 117110136316053) (lf 4094124077) (lf 1071986469458493610) (lf 1835104)) (node (lf 10671579287) (lf 6912794691) (lf 901182) (lf 10671579287)) (node (lf 128105521160357) (lf 745555) (lf 3506487) (lf 128105521160357)) (node (lf 33538661834789) (lf 778271) (lf 3482023) (lf 33538661834789)))) (node (node (node (lf 1597587) (lf 855785096552431766) (lf 811075) (lf 119856968712216)) (node (lf 10330428896601853558792) (lf 4228309039) (lf 7449927759) (lf 10330428896601853558792)) (node (lf 11476967587) (lf 120410282221763) (lf 3178765) (lf 11476967587)) (node (lf 15906218155) (lf 188021991850006) (lf 3178833) (lf 15906218155))) (node (node (lf 1679533) (lf 66524279119913) (lf 131407277777063) (lf 131953475846196)) (node (lf 120407194837147) (lf 6644359235) (lf 132506789224625) (lf 120407194837147)) (node (lf 98967590576290) (lf 6375989323) (lf 3473689) (lf 98967590576290)) (node (lf 16040468655) (lf 12765570287955625001034) (lf 3391835) (lf 16040468655))) (node (node (lf 84672462880915) (lf 1116994424628740264) (lf 136904835670185) (lf 136351925076026)) (node (lf 14832607389) (lf 117111747289283) (lf 141303956185305) (lf 14832607389)) (node (lf 127005875298467) (lf 12396644407632502292552) (lf 3211569) (lf 127005875298467)) (node (lf 131953275011240) (lf 121510733455517) (lf 3539301) (lf 131953275011240))) (node (node (lf 1237015) (lf 4094074925) (lf 7584194637) (lf 1884262)) (node (lf 14966841503) (lf 127007486189767) (lf 17249009888) (lf 14966841503)) (node (lf 8560118009301034107016) (lf 46734814781461) (lf 3350935) (lf 8560118009301034107016)) (node (lf 11363446580124630417428) (lf 1843297) (lf 3506547) (lf 11363446580124630417428)))) (node (node (node (lf 145138219417609) (lf 31339772813353) (lf 7315677221) (lf 1245208)) (node (lf 101715094462613) (lf 105015844192414) (lf 132507192058063) (lf 101715094462613)) (node (lf 29139809902627) (lf 5436448837) (lf 3326221) (lf 29139809902627)) (node (lf 12684992677) (lf 136904298930389) (lf 3391829) (lf 12684992677))) (node (node (lf 1695903) (lf 8120639513) (lf 1071984270166769830) (lf 116560447045686)) (node (lf 6241361947) (lf 13624729795) (lf 9445818464107209818288) (lf 6241361947)) (node (lf 56628003282983) (lf 7449862223) (lf 3244315) (lf 56628003282983)) (node (lf 16040583343) (lf 14967070923) (lf 3318163) (lf 16040583343))) (node (node (lf 29139004497941) (lf 11584834534455804051498) (lf 1117020816129196200) (lf 1638472)) (node (lf 4228112411) (lf 116561924366530) (lf 140754200232120) (lf 4228112411)) (node (lf 1035927981128999074) (lf 132505178595529) (lf 3391797) (lf 1035927981128999074)) (node (lf 3557187603) (lf 6510338139) (lf 3539303) (lf 3557187603))) (node (node (lf 3691175955) (lf 103916332548268) (lf 132507057873069) (lf 136355548954736)) (node (lf 6509830173) (lf 40136939708425) (lf 3195139) (lf 6509830173)) (node (lf 1053944578930204834) (lf 1531270608053633044) (lf 3547567) (lf 1053944578930204834)) (node (lf 101167217803412) (lf 141302345490649) (lf 3424633) (lf 101167217803412)))) (node (node (node (lf 13423018121) (lf 3825655833) (lf 195720318304292) (lf 119858042454056)) (node (lf 7969714099905612644488) (lf 4094042145) (lf 1080995317913600174) (lf 7969714099905612644488)) (node (lf 3020234789) (lf 7315497029) (lf 3260687) (lf 3020234789)) (node (lf 3288719403) (lf 136903762026649) (lf 3539285) (lf 3288719403))) (node (node (lf 1812111379) (lf 136901614297269) (lf 132506789404873) (lf 128655075131446)) (node (lf 6241361941) (lf 5167947843) (lf 811059) (lf 6241361941)) (node (lf 10846928735012546469922) (lf 13893198023) (lf 3408169) (lf 10846928735012546469922)) (node (lf 7583703087) (lf 51133398294605) (lf 3473761) (lf 7583703087))) (node (node (lf 99516071190675) (lf 12819341499) (lf 61030211084331) (lf 1785946)) (node (lf 6375858207) (lf 56629748359235) (lf 1925307) (lf 6375858207)) (node (lf 10920724719606218145800) (lf 696403) (lf 3522869) (lf 10920724719606218145800)) (node (lf 3959840787) (lf 778331) (lf 3309935) (lf 3959840787))) (node (node (lf 100615582834835) (lf 4228341815) (lf 1957999) (lf 100615582834835)) (node (lf 88521290514584) (lf 128106595147973) (lf 3350935) (lf 88521290514584)) (node (lf 3288703013) (lf 120960776315076) (lf 3342663) (lf 3288703013)) (node (lf 34638307680279) (lf 141302345474209) (lf 3539321) (lf 34638307680279))))) (node (node (node (node (lf 548899) (lf 104465954168998) (lf 9445746396616225063072) (lf 98966247473176)) (node (lf 100066162565266) (lf 4228341815) (lf 7449960551) (lf 100066162565266)) (node (lf 2886000675) (lf 8560262142083443753096) (lf 3383707) (lf 2886000675)) (node (lf 7315365933) (lf 6376022087) (lf 3490121) (lf 7315365933))) (node (node (lf 147339658756124) (lf 3825639449) (lf 1612349146651181126) (lf 102266661453876)) (node (lf 10404224882845128286226) (lf 4765294659) (lf 141303419347177) (lf 10404224882845128286226)) (node (lf 99517413499043) (lf 15906480325) (lf 3375385) (lf 99517413499043)) (node (lf 7449468967) (lf 1117012018828214424) (lf 3490135) (lf 7449468967))) (node (node (lf 10134659219) (lf 136901614280873) (lf 136905372803273) (lf 126456320278586)) (node (lf 10805813397) (lf 5704884293) (lf 25233924152) (lf 10805813397)) (node (lf 127005875314855) (lf 1712209) (lf 3195179) (lf 127005875314855)) (node (lf 132503030833321) (lf 12839366271999003951132) (lf 3424613) (lf 132503030833321))) (node (node (lf 117110136348821) (lf 4094124061) (lf 7584194667) (lf 128658296356966)) (node (lf 12819095707) (lf 6912860231) (lf 770110) (lf 12819095707)) (node (lf 6789194545579406164104) (lf 680003) (lf 3522871) (lf 6789194545579406164104)) (node (lf 29140480991253) (lf 123710025195727) (lf 3359091) (lf 29140480991253)))) (node (node (node (lf 1597603) (lf 104465886920854) (lf 811043) (lf 128653061865496)) (node (lf 10330428900450345598984) (lf 4228309023) (lf 7449927727) (lf 10330428900450345598984)) (node (lf 11476983971) (lf 1053955576194228418) (lf 3195149) (lf 11476983971)) (node (lf 11879686309) (lf 188022797156374) (lf 3211601) (lf 11879686309))) (node (node (lf 13691617436) (lf 66524279119897) (lf 128108608413863) (lf 136351522422836)) (node (lf 120407194820755) (lf 97322144410151951708749891) (lf 9445818464107210014928) (lf 120407194820755)) (node (lf 1368103) (lf 7449731147) (lf 3490073) (lf 1368103)) (node (lf 11745452199) (lf 12765570287955625000986) (lf 3195229) (lf 11745452199))) (node (node (lf 1220629) (lf 1116994424628641944) (lf 1117024664621465800) (lf 1523770)) (node (lf 1302559) (lf 117111747322053) (lf 141303956185273) (lf 1302559)) (node (lf 127005875364007) (lf 12396716465226540220488) (lf 3195187) (lf 127005875364007)) (node (lf 3691421747) (lf 123709890928845) (lf 3359079) (lf 3691421747))) (node (node (lf 1677910035) (lf 4094074909) (lf 7584194605) (lf 131957099724906)) (node (lf 8191210140627843104918) (lf 127007486173379) (lf 17248944352) (lf 8191210140627843104918)) (node (lf 10994520702001000833058) (lf 51132995510293) (lf 3408193) (lf 10994520702001000833058)) (node (lf 11363464596172608667668) (lf 1585320401457348688) (lf 3252619) (lf 11363464596172608667668)))) (node (node (node (lf 145140366901257) (lf 31339772813337) (lf 6644342821) (lf 98967321215016)) (node (lf 119307280507029) (lf 105015844126878) (lf 132507192058031) (lf 119307280507029)) (node (lf 2751766563) (lf 6241787981) (lf 3162383) (lf 2751766563)) (node (lf 15906218149) (lf 123709622493337) (lf 3424597) (lf 15906218149))) (node (node (lf 1695919) (lf 66524279021593) (lf 127558852591782) (lf 119858981978166)) (node (lf 2214830101) (lf 1613893) (lf 9445818464106941382832) (lf 2214830101)) (node (lf 56628540153895) (lf 14027448523) (lf 3277083) (lf 56628540153895)) (node (lf 8781505959783715651750) (lf 999920078253801626) (lf 3375457) (lf 8781505959783715651750))) (node (node (lf 46731190542357) (lf 11584834534455804051482) (lf 1117024664621220008) (lf 119860995244116)) (node (lf 6375596059) (lf 116561924391109) (lf 136904768684216) (lf 6375596059)) (node (lf 1384489) (lf 132506252353741) (lf 3424565) (lf 1384489)) (node (lf 3959873587) (lf 794719) (lf 3391851) (lf 3959873587))) (node (node (lf 3691241495) (lf 103916332548252) (lf 131957302051020) (lf 1966192)) (node (lf 6509830169) (lf 1477220814650114056) (lf 3219847) (lf 6509830169)) (node (lf 1053944579064422562) (lf 1531274456545656852) (lf 3457347) (lf 1053944579064422562)) (node (lf 103366241058964) (lf 141302345490641) (lf 3449251) (lf 103366241058964)))) (node (node (node (lf 13423149193) (lf 8120639543) (lf 195719646969892) (lf 123156577386536)) (node (lf 7969822186296669536392) (lf 11806195463340117327904) (lf 1974385) (lf 7969822186296669536392)) (node (lf 3557105701) (lf 7315628109) (lf 3293455) (lf 3557105701)) (node (lf 7449485359) (lf 136904298930377) (lf 3359063) (lf 7449485359))) (node (node (lf 3422724115) (lf 101717107875993) (lf 132506789404841) (lf 131953610063926)) (node (lf 6241624093) (lf 5704818755) (lf 679987) (lf 6241624093)) (node (lf 100616656707747) (lf 16040714443) (lf 3424553) (lf 100616656707747)) (node (lf 7583703085) (lf 51133398294557) (lf 3490145) (lf 7583703085))) (node (node (lf 117108525670547) (lf 855787295844155546) (lf 13355938164705535475786) (lf 126458870415456)) (node (lf 10805829787) (lf 5302198343) (lf 1794235) (lf 10805829787)) (node (lf 10920724719606218129416) (lf 6107603027) (lf 3359031) (lf 10920724719606218129416)) (node (lf 92484965266054652776169490) (lf 6376087631) (lf 3408241) (lf 92484965266054652776169490))) (node (node (lf 100615985504407) (lf 516155) (lf 7584211051) (lf 100615985504407)) (node (lf 123156108132508) (lf 128107132035269) (lf 3416479) (lf 123156108132508)) (node (lf 4094042157) (lf 990910679573102740) (lf 3375433) (lf 4094042157)) (node (lf 11437260579666835947558) (lf 9445746397716005191888) (lf 3187075) (lf 11437260579666835947558))))) (node (node (node (node (lf 141841429446674) (lf 104465954168982) (lf 843875) (lf 100065759117336)) (node (lf 1253401) (lf 4228341807) (lf 7449960527) (lf 1253401)) (node (lf 3422871587) (lf 12175256455500821782594) (lf 3178761) (lf 3422871587)) (node (lf 11611234469) (lf 188022797254726) (lf 3195211) (lf 11611234469))) (node (node (lf 1417373) (lf 8120639541) (lf 1612349146651181094) (lf 116560312827956)) (node (lf 10404368998033204142098) (lf 5033730115) (lf 141303419314385) (lf 10404368998033204142098)) (node (lf 99517413531813) (lf 6376005711) (lf 3408153) (lf 99517413531813)) (node (lf 7449600047) (lf 1794139) (lf 3539287) (lf 7449600047))) (node (node (lf 10403094675) (lf 136901614280857) (lf 136905372803241) (lf 128655343566906)) (node (lf 14832378013) (lf 11953868503918762827842) (lf 25233924152) (lf 14832378013)) (node (lf 100617059360931) (lf 53331750412361) (lf 3309867) (lf 100617059360931)) (node (lf 97318457409704) (lf 123709890978005) (lf 3457381) (lf 97318457409704))) (node (node (lf 810733705035423890) (lf 33539064504365) (lf 7315742797) (lf 131956831289446)) (node (lf 12819095703) (lf 12027736546106405347394) (lf 141303956250849) (lf 12819095703)) (node (lf 8560118005452542083208) (lf 679955) (lf 3391803) (lf 8560118005452542083208)) (node (lf 11363464596172608782372) (lf 123710025195679) (lf 3391859) (lf 11363464596172608782372)))) (node (node (node (lf 13020446866) (lf 1515577) (lf 7181492323) (lf 131951596797976)) (node (lf 10330428900450345582600) (lf 105015911309471) (lf 110620845065368920025317422) (lf 10330428900450345582600)) (node (lf 93469629776035) (lf 5167996997) (lf 3244301) (lf 93469629776035)) (node (lf 12685025453) (lf 1540282755110715414) (lf 3342673) (lf 12685025453))) (node (node (lf 148439304618014) (lf 3825541145) (lf 130857454854342) (lf 1474612)) (node (lf 837756402579759250) (lf 13356277955) (lf 9445818464107210014896) (lf 837756402579759250)) (node (lf 56627600613411) (lf 6375989319) (lf 3522841) (lf 56627600613411)) (node (lf 12819226791) (lf 12765561280206010400794) (lf 3277149) (lf 12819226791))) (node (node (lf 46730922074131) (lf 1116994424494424216) (lf 1117024664621465768) (lf 123158724870216)) (node (lf 4228128799) (lf 112163609419970) (lf 140754200363224) (lf 4228128799)) (node (lf 819750800968704162) (lf 12396716473473078771788) (lf 3227955) (lf 819750800968704162)) (node (lf 3959857203) (lf 123709890928797) (lf 3408231) (lf 3959857203))) (node (node (lf 2080579607) (lf 103916399665325) (lf 13429734148749316948012) (lf 136355146301546)) (node (lf 2214846489) (lf 113263121064130) (lf 3162371) (lf 2214846489)) (node (lf 10994736874783114616866) (lf 1531274456545771588) (lf 3440961) (lf 10994736874783114616866)) (node (lf 103366442524836) (lf 1585320401457348640) (lf 3375481) (lf 103366442524836)))) (node (node (node (lf 110512261243017) (lf 66524279136309) (lf 7315431461) (lf 100066832859176)) (node (lf 101715631349909) (lf 4228358193) (lf 1080995317913796814) (lf 101715631349909)) (node (lf 3557072931) (lf 7315529805) (lf 3211535) (lf 3557072931)) (node (lf 15906349229) (lf 136903762026697) (lf 3473749) (lf 15906349229))) (node (node (lf 13825851550) (lf 101717107974313) (lf 130857387475110) (lf 123157516910646)) (node (lf 6241394717) (lf 4899512387) (lf 9445818463007429755056) (lf 6241394717)) (node (lf 56628003266595) (lf 14027448519) (lf 3227941) (lf 56628003266595)) (node (lf 1450033) (lf 1810525) (lf 3408225) (lf 1450033))) (node (node (lf 46732801155093) (lf 11584834534455803985946) (lf 1925227) (lf 1736788)) (node (lf 4228112407) (lf 1630279) (lf 1153058409375531192) (lf 4228112407)) (node (lf 10920724719606218145828) (lf 132506252353737) (lf 3473717) (lf 10920724719606218145828)) (node (lf 3691405331) (lf 6510338127) (lf 3342701) (lf 3691405331))) (node (node (lf 10256632915856673923090) (lf 103916332482716) (lf 131957302050988) (lf 2031736)) (node (lf 123705863954585) (lf 1477224663142154248) (lf 3227907) (lf 123705863954585)) (node (lf 3288703019) (lf 121510599237781) (lf 3227973) (lf 3288703019)) (node (lf 846777897163456660) (lf 141302345474265) (lf 3473785) (lf 846777897163456660)))) (node (node (node (lf 368669) (lf 31339772715033) (lf 195720318058532) (lf 128654135607336)) (node (lf 7969822190145161576584) (lf 1441185969646010416) (lf 1657386792662171728) (lf 7969822190145161576584)) (node (lf 3557138469) (lf 13758980293) (lf 3326223) (lf 3557138469)) (node (lf 4228243499) (lf 123709622395033) (lf 3408215) (lf 4228243499))) (node (node (lf 1812127763) (lf 136901614297257) (lf 136904835915977) (lf 136351656640566)) (node (lf 10805813403) (lf 46734412161093) (lf 203416228479026) (lf 10805813403)) (node (lf 127004935774371) (lf 14966972615) (lf 3457321) (lf 127004935774371)) (node (lf 7583703081) (lf 53332555767885) (lf 3514795) (lf 7583703081))) (node (node (lf 117110136283283) (lf 1548349) (lf 13355938164705535475754) (lf 131956428636256)) (node (lf 10805829783) (lf 56630151028807) (lf 15705260218) (lf 10805829783)) (node (lf 101716168335497) (lf 5704933443) (lf 3408183) (lf 101716168335497)) (node (lf 1482805) (lf 6376087583) (lf 3441009) (lf 1482805))) (node (node (lf 100615985488019) (lf 516151) (lf 7584211047) (lf 100615985488019)) (node (lf 2617548835) (lf 128107668906181) (lf 3482023) (lf 2617548835)) (node (lf 7315267629) (lf 120960776315028) (lf 3408201) (lf 7315267629)) (node (lf 11437260579666835947542) (lf 8302034753247350751392) (lf 3219847) (lf 11437260579666835947542))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19e610e82270c45 0xe0230bc2310c2d 0x180c2f7438180c6 0x19ee25f84c30bca) (w 0x145a33ec517005d 0x1c01784f30bfe 0x1a0614284e28cff 0x17bc2aec6030ab9)) (q (w 0x13bc2fe850a8d07 0x1a342c007004a 0x13d428644ef89de 0x145e28b850d804a) (w 0xdc2343c5050b21 0x7a2344c4fd0b26 0x1672345c4fd0aa6 0x4d40fe468d8d0e))) (q (q (w 0x1a4603881fe8d1f 0x1742349c4ff0b8d 0x18042f846958bc6 0x118234cc5c30d2f) (w 0x6cc01b469b8812 0x1024232845e8d3b 0x1a761a0869c8d3f 0x1a0b6c19b02d9)) (q (w 0x66e27a84f30816 0x107227ac35d097d 0x180c2e646a18586 0x1a9627384ce8d47) (w 0x8ec10446a78872 0x1a5e34b85528d53 0x17dc26446ab898e 0x14042c246ad89fe)))) (q (q (q (w 0x1ab6356853e8b0b 0x1abe1c3833109c1 0x107229cc5ed0a71 0x17d42ef46b1880e) (w 0x11fc27145f38be6 0x155e34985568d67 0x164a35ac24509a9 0x16fc2ac46b78c02)) (q (w 0x178c2cb45598b32 0x1aee1b986b98b8e 0x8222ccc5010b31 0x17c426246bd846e) (w 0x156a35fc59309fa 0xf44272455b8a06 0x1ab635681588d83 0xdea361c3d309c9))) (q (q (w 0x13fc29f46c58596 0x1b1e11d82068a7f 0x109a364c35b06e5 0x1392365c5f70d2a) (w 0x8fc10346cd87b6 0x1b4624084e08d9f 0x14c2369c3d509c9 0xccc27145318bfe)) (q (w 0xb341bd46d589ca 0x14b62df852c8daf 0x15fc36cc6010b85 0x1b6e1e884e08aff) (w 0x13122a9c6010aa5 0x1382280c5010bf2 0x154c2b643298652 0x1b7e11d84d28dbb))))) (q (q (q (q (w 0xfba370c1af006d 0x154c29346e387a6 0x1b9e0a286bc8dcb 0x10c2374c6d90a75) (w 0x11fc21346eb828a 0x101c21446ed880e 0x1bc620384248ddf 0x17d429e46f388fe)) (q (w 0x1bd624584e08a7b 0x13522a1c5030a85 0x18042db46f78476 0x9e410345b78b26) (w 0xbc27d851e8df3 0xc9e193832889f7 0x1702194c2e10849 0x6fc0ae451f8d46))) (q (q (w 0x1676301859c8df7 0x168237ec68d070d 0x9fc27245a18bea 0x1072380c3d50dff) (w 0x13fe2cb84ff0b8e 0x138a2e3c24709a5 0x1adc2f8470384fe 0x1c1e13c84e48e0b)) (q (w 0x160a384c47b09c5 0x17c426045838bc6 0xdcc2c984fd0e17 0x1c3e11384c48e1b) (w 0x10ba388c47b09c1 0x44047471385d6 0xc8c16947158452 0x12540a484308e2f)))) (q (q (q (w 0x1c660a281688293 0x9ce13a802704e5 0x9d6158831f05a5 0x123c28e85b30bb5) (w 0x1ae41b7448f805e 0xdc22edc2c30832 0xe1a35cc5f90b32 0x13c4277471b85c2)) (q (w 0x15c35d841889df 0x1c76161841889e3 0xd6c38fc05706e1 0x142e28580248e43) (w 0x89c0e7826103cd 0x173424283288e47 0x109a194c5ef0a0a 0x15c36445cd890a))) (q (q (w 0x117c18883068d93 0x1c41c5445f88c2 0x5ee0bd829e88c3 0x145c01747258302) (w 0x1c9e13f81fc8a2f 0x1062279c5ff09e5 0x1cae204872988ca 0x7ca396c47b085d)) (q (w 0x1a0c0ff472f809a 0x1cce09a84288e63 0x1cd615b82d905e9 0x1cde23382c10831) (w 0x138a251c3490945 0xf54270473984f2 0x179239ec47d0e77 0xd7427a83730d0e)))))) (q (q (q (q (q (w 0x9ec0ea869089eb 0x1cfe24284248d0f 0x106a281c5030ae1 0x170c20d45718812) (w 0x170e26285f109fa 0x138a3a0c47d09c1 0x52c21a474384fa 0x1d1e1ad867a8e8b)) (q (w 0x13423a4c35b06e1 0xd6c1b7474b848a 0x1d3e161836e8e9b 0x16923a8c1bf0941) (w 0x1d4e1c485018a02 0x1d223aac0710711 0x16742f747578d7e 0x1d6e08e81ea8eb3))) (q (q (w 0x7b23aec1bf02b5 0x1bf43a4475f823a 0xe1c346836e8dfb 0x1a361ad82e10586) (w 0x1d862cf86010bcd 0x141628285e5097d 0x17962d285bf0ac5 0x109a3b1c26104a9)) (q (w 0x13923b2c4070272 0x1ae4263476784fa 0x79c2ab86a08d73 0x11fc2704769823a) (w 0x1db61a483ec8ed7 0x1d3a3b7c05703d5 0x107227ec4fd0b26 0x18c1264593823a)))) (q (q (q (w 0x4740f3424b8496 0x1dce03180a08ee3 0x1d522dac59d0b69 0x16fc2de477586c6) (w 0x1dde24284e08b7b 0x168c2f185d10849 0xba2e8c2e1070e 0x13f42f845198a32)) (q (w 0x17940ff44fd8982 0x86c3aa827f0bcb 0x11942b8477980e2 0x1304382836e8ef7) (w 0x17862f185e08e0b 0x168a3bec2790409 0x15cc2b2477f8d2a 0x73410b87308acb))) (q (q (w 0x16062fa85808e63 0x1712294c5f50a51 0x17d42ca45c58bea 0x13fe27f836e8b2b) (w 0x148a3c0c1cf03cd 0xbc03b851b0bb2 0x12fc3b083868a47 0x109428f84188ec3)) (q (w 0x1e0e158830c8a3f 0x56228ac5fd0a29 0x102433245fd8dd2 0xb0c27f46e9880e) (w 0xd743a74785823a 0x15fe2bf82f48e9f 0x7f22f3c5e7097d 0x176a3c3c1d504f6))))) (q (q (q (q (w 0x32403445db880e 0xa523c4c1f303de 0x44327478b81d6 0x22c04480f50c3a) (w 0x18761f184e48113 0x1d641c6464f851a 0xa423c6c2e10982 0x832148c2930062)) (q (w 0x51410242938296 0x107c20582c68f1f 0xac23b47918836 0x101c213447588ea) (w 0x19561b1865488ef 0x15da3c9c04d03d1 0x13cc00345778bda 0x1e561b1838689e7))) (q (q (w 0xf64272479787b6 0x6940fe4799851a 0x1454017479b834e 0x11c4239802c8a2b) (w 0x11ce30085d488e3 0x2822aac5f50aa9 0x85434845d5802e 0x1e7600b83028beb)) (q (w 0x1e7e07a82250541 0x5b23c1c31f0f05 0x101c28f416d82ee 0x13de27b80068a3f) (w 0x92003c4f9000d 0x143c01244f98a22 0x9628980248a1f 0xba288c51b005d)))) (q (q (q (w 0x153c0ee402f8a3a 0x7762a681dc8a27 0x12fa156c5750559 0x17ac25f451b8bd2) (w 0xab62f182ac897f 0x14ba28ec5bf0b49 0x180c2d4452f8ae6 0x153e30085668a9b)) (q (w 0x179a2b3c6010b55 0x17fc2a245738c02 0x15d62ff85868a8b 0x7722c3c5ff0b59) (w 0x17b429041dd8bfe 0x14de2f685368a43 0x144a27bc5ed09ed 0x176427c45138bda))) (q (q (w 0x14462ec851089f3 0x1a017c5b3005d 0x15ac01240078ad6 0x73c1118770804b) (w 0x169621f84d48ad7 0x64c09445a9872e 0x16b60f981f10b57 0xa405745b380be)) (q (w 0x16ce00485b28b7f 0xfa22ecc0e90101 0xa1427245e38062 0x17a620484188bcf) (w 0x18ea2f5c6ff0c61 0x17b62f3863d0e82 0x17322f5c7670bd5 0x10ec21745cd881e))))))) (q (q (q (q (q (q (w 0x18060ea81fc8bff 0x180e1ea83db0cb1 0x18522b5c2610ad5 0xe2231dc231044e) (w 0x14c433e463d86c6 0x1dc6162836e8cb3 0x196405247a1877e 0xe5c21f84ce8f47)) (q (w 0x1e9e03582068f4b 0x134a3d4c27d0da5 0x1c3a3d5c39b0482 0x130a34bc56b0d2e) (w 0xa1c28b470f8456 0x119c28647ad8512 0xbba3d7c41b0cfa 0x88c14f43418682))) (q (q (w 0x4640f347b1837e 0xa7a133c2670233 0x4bc33f47b3837e 0x942eb41338266) (w 0xd84277446f88de 0xdac20e45d786be 0x99a1b5c1eb0972 0x1ed61158267839e)) (q (w 0x1ede1e083bf0a19 0x1dc23dcc491085d 0x47420f47718776 0x47435587808f77) (w 0x102424487ae8d57 0x1ef600882f88f5f 0xe223dfc05903d1 0x1b740f447c186b6)))) (q (q (q (w 0x107a3e1c0570f3e 0xae41b747c58586 0x14435c42b986be 0x1edc15c84f706c2) (w 0x145428c867d0a16 0xae626285f10d6e 0x5c235cc2610f85 0xd842794171821a)) (q (w 0x1ea4331435f86be 0x1ede1ea87c08f53 0x1a820cdc40d0335 0x15404747c3880e) (w 0x1f261f086f48f8f 0x1aba198c331070d 0x1441b846af87c2 0x8ac355436186c2))) (q (q (w 0xe41b383888d57 0xe1c02180768073 0x1b940474043871a 0x15a62aa856880ef) (w 0xb761a382dd05ed 0x29a063c0c70141 0xd1e129825703b6 0x1b962f885530eb5)) (q (w 0x5ba35cc1cf0d71 0x1b94387475b8a8a 0x130c34186008dcb 0x11c033470f826a) (w 0x51c10240678182 0xfc418a83ee828f 0x9f4130879e8f97 0x1f3601d82588f3f))))) (q (q (q (q (w 0x1ec613e82610f61 0xe1a2d2c3a30b49 0x89435c47cf86b6 0x1f462ce857c8d73) (w 0x1d6a3e9c365070d 0x3540d0867d08fa 0x44e36a84e30226 0x1d6e07980bb07dd)) (q (w 0xb3a16cc2d90fa5 0x109a18fc2b1063e 0x1352097c411025e 0x12e41c344118872) (w 0x9843d947d5884a 0x95408982528f67 0x15542a782670f02 0x1eea089c56f0ada))) (q (q (w 0x138a133c2c508d6 0xb0c395478188fa 0x146e349851a8faf 0x1992089c1130f65) (w 0x1f66270874108fe 0x1dea2acc55906e5 0x66c282477b823a 0x1f761e3837e8fb7)) (q (w 0x44a3edc7db0cf9 0x19d413e82610446 0x12fa089c1cf0ece 0x44c31044bf8b32) (w 0x23429785a68fbf 0x1d4e1ad87528fc3 0x406080817902dd 0xf1c32d416f84a6)))) (q (q (q (w 0x1f8e1ae83ac82f3 0x10c23f2c3dd09c1 0x8fc0b347e78922 0x36c33e47e9828a) (w 0x8ec102432f865e 0x10340e885728fd7 0x1fbe096877c8fdb 0x3ea3f8c51b0831)) (q (w 0x12ec0f340e181c2 0x17723fac41b0fe7 0x10642eec7510db2 0x130a3fbc40908fa) (w 0x157a2f9c49f0be6 0xb9433f468b8d16 0x111418242e385c6 0x23414c82028ff3))) (q (q (w 0x14fc297856502b6 0x4423085a30b4e 0x23609a807105c2 0x11e20adc77f0851) (w 0x7c214cc029004e 0x47c2b8452f80c6 0x168e1ea85ea8ae3 0x169e16282bd0d09)) (q (w 0x1bc099477f80b2 0x16dc1f747fb8852 0x27406f80fc8ffb 0xf6c37f40fd8142) (w 0x100c26583fe8fff 0x200612484d28997 0x1a840f584b90ab1 0x13ba2acc11d0586)))))) (q (q (q (q (q (w 0x53a401c40b081a 0x20162178435092a 0x138a403c11d0b85 0x79a145c28b0f36) (w 0x1b423cdc11f04d6 0xf5c27043e187c2 0x2e43a446d18902 0x2d43a44809817a)) (q (w 0x202640482a1016e 0x202e18983150e99 0x4d411086cb0985 0x203628285ee8d97) (w 0x802407c4090cf5 0xa9c18342018aca 0x158c28e8754860f 0x1d641c5451d87b6))) (q (q (w 0x158e01d80a48717 0xa340ff80d909c9 0x7fe243851481b3 0x1352146c47d0d3d) (w 0x37c04245658882 0x37e13687be810b 0x5ee135817b03cd 0x79a08cc26b0231)) (q (w 0x722083c10701fe 0x34427241c98352 0x11043f440cf819e 0x1a7e03586f881a3) (w 0xe2237cc2db05e9 0x6dc14f475987b6 0xadc205841c836f 0x1fa624284e28f7f)))) (q (q (q (w 0x4742ac84bb0d41 0x1d661b187588ab3 0x1392408c27d0fd1 0x4437c481387be) (w 0xd8c1ed871a8df3 0x9ac08f81ec902b 0x20661ce84ce902f 0x1aee16186bb0ab1)) (q (w 0x1d9a40dc43d0dd5 0x15c35d481d87b6 0x20662228818903f 0x208608b81d103d5) (w 0x208e08d81150d09 0xe22412c48d084d 0x1de2413c06f07c6 0x914094477986b6))) (q (q (w 0x7d2414c1f103ea 0xf6c270482b8252 0x20be06180ae905b 0xe1a406c80d0981) (w 0xa943e945018a02 0x6f60de85168fa7 0x145e0e6821103f9 0x20c626186990e55)) (q (w 0x19f2209c4130fe5 0x138c36a80cf033a 0x15543f9841c9067 0x2cc3d145c58b8a) (w 0x2ce1d883ab01a6 0x66c05281d90ae5 0x146433e853509ee 0xec05881a70a22))))) (q (q (q (q (w 0x1f8c272832d01a6 0x2ba052c5670756 0xed426e80dd017e 0x1a8c2ce87d481a7) (w 0xd941b387fa865b 0xe1c1c6848b0972 0xd96351859d065a 0xb21d8c4410d69)) (q (w 0x9c40164511832e 0x324288453584de 0x1172064c1f303de 0x8fc268445d88ca) (w 0x7aa3d1c4470a23 0xdfa3eac41d0976 0x1cb427047e380c6 0xe361c6872d85ae))) (q (q (w 0x1a6626086990839 0x1fee1068161040d 0x20d60f980450f11 0x1bea41bc27f0d21) (w 0x138a37dc011045e 0x1aba41cc281091a 0xccc19846af8b3a 0x1c2613c87088663)) (q (w 0x6f241dc35b0e09 0xa0c30e41bb8376 0x139406b8388837b 0x18761e986fe8713) (w 0x4a241ec46d0a15 0xa0c272483f8212 0x1c121ecc3d91083 0xe6c2084843858a)))) (q (q (q (w 0x1ef420b84a2908b 0x14f42c085e102ba 0xd241f885b90b76 0x4411780f5037e) (w 0xd260e685f4837f 0x123427181a308ed 0x103407f841a88ef 0x42e085812881ff)) (q (w 0x55a100c2010ba5 0x145a0bec18102fa 0x90c0f9418184fe 0xf5c37a44a380c6) (w 0x145e084843487af 0x576008822f02b9 0x195a2c0c6b70e99 0x1c4c01b45bb8f6e))) (q (q (w 0x5c60d681708ba7 0x4620d6c40f0e7d 0x102422e41198446 0x17d6115880688bb) (w 0x1262046c2190119 0x15c210cc497006a 0x86c41b449788d2 0x15c623287f68933)) (q (w 0x1a7237ac1b1006d 0x1a2c348469d81ce 0x15ac36e87b28d17 0x3d43fe871e8d23) (w 0x1cfe02480ae8e27 0x59a30cc11d0c31 0x1e400747b3827e 0xa140ea85e480f3)))))))) (q (q (q (q (q (q (q (w 0xeac06a85628bcb 0x31407d4563875e 0x1cfe071873e8f6f 0x10c23dec00b0101) (w 0xf3c01647f78882 0xa5c0f343cd879a 0x150c2ad81fd02ae 0x10742e085cb0aba)) (q (w 0x84c09a8407023a 0x7f62fe86b082af 0x82421a869d0861 0x65c0ca81f68bfb) (w 0x64c0658276832b 0xf2c1e4802c8197 0xf26366865a83ef 0x10ec24982eb0865))) (q (q (w 0x138c36a848e8797 0x1a761ed85d0891f 0x92e0f7824b03e9 0x10d2200c4a70801) (w 0x8121a0c4310682 0x3841fe44a7829a 0x87430340e1880a 0x12940cc47fd8466)) (q (w 0xe2c26044a58952 0x12240ff438b86b6 0x12a60e184b083ff 0x20de1ca83cd06fd) (w 0x174a19bc33705dd 0x1ab22e9c431029a 0x4a211ac2350022 0x1e263c48069004e)))) (q (q (q (w 0x143a423c2370f1d 0x6440e345378a6e 0x1f1a0c8c4b5095a 0x1f410544b581e2) (w 0xe0c04a837a8417 0x1dec23285dc8f8f 0x1ece09187b28bbb 0x212608e822302b1)) (q (w 0x1f743dbc7b707fd 0x212e1e3839106ae 0x18ac314821d1061 0x89c418462b8c46) (w 0x18b2426c6750ce2 0x213433b462b8c56 0x213e2048698909b 0x17dc26087810cdd))) (q (q (w 0xf5433048518d26 0x19c439e86628cc3 0x1ddc33648538cea 0xf5432f48558cce) (w 0x19761ea865c8cbf 0x55a42bc3d50cc5 0x1884320862f039a 0x1fa433441578cd6)) (q (w 0x1fa433546698cde 0xed242dc67110b3 0xcc14a485d8d82 0x218626e885f806a) (w 0x1cae33a872b0ce1 0x2ba431c7a90c99 0x3941da48658182 0xf44383486781d6))))) (q (q (q (q (w 0x21ae05783b510d3 0x9d443380290012 0x1972436c00d05a6 0x1394271865f08fe) (w 0x197e3fe84c28cbb 0x119633884650ce9 0x21b22b8c5710ce9 0xa4435486d89ba)) (q (w 0xc40068009059e 0xdfa435c8610f06 0x1e0c43483b510ca 0x21ac17f800910c2) (w 0x21ae26c886d0062 0x3941da84d90f05 0x21ac01b40eb81d6 0x218626e886101d6))) (q (q (w 0x21ae17d82af05a1 0x21b6014802b04ed 0x13ac36080d307fd 0x2c17f82fd0966) (w 0x12ce13a82d305aa 0x1cfc02386bd1055 0xac436885d015e 0x218413c84b30052)) (q (w 0x6cc0d4803104ea 0xc8416a41a9835e 0x6a414844b385fa 0xb5400585be8353) (w 0x15ac31044eb85a2 0x17c42a9864d0c5e 0x16fe334863b0986 0x112435ec4eb10b9)))) (q (q (q (w 0x6a4415c2750b7e 0x6cc21b803104f2 0x19720d4c86b035e 0x9e436084e907fa) (w 0xbfc0d781b3086e 0x10dc25981a9089a 0x6a643581af0366 0x9d413c84450d79)) (q (w 0x1af242ec1a90062 0x1af6018827504f2 0x133406980490411 0xed442983fd07fe) (w 0x19c439486748093 0xbfc36080488e53 0x12cc13a82790d7a 0x6a442e8291035e))) (q (q (w 0x6a602388648093 0x12413a878b0769 0x1af407282948d7b 0x84431f40498092) (w 0x137402440e5844e 0x192c41886488093 0x213431542118c8e 0x1af6242866a8c57)) (q (w 0x10dc42d46c18ce2 0x213601a82ef1063 0x9e442682af1061 0xdfc17f81af0366) (w 0x12602480310352 0x10dc0d7c2af05dd 0x1e0c02483b49063 0xcc0754049806a)))))) (q (q (q (q (q (w 0x20c621d883081d7 0x3ac14a88690091 0x19c42b886208093 0xa5617d81ae81d7) (w 0x21361da81a906fd 0x191c321873d0c91 0x186630c86248e7b 0x1d8a024c4dd0091)) (q (w 0x44c3174625839e 0x122089c64d0c42 0x14d40fa404989b2 0x1ca636c87288a6b) (w 0xedc32b883b0ced 0x20ee02482b50ec7 0x20ec222844b01d5 0x12419182d5056a))) (q (q (w 0x19dc394870a81d7 0x1ca60a284368e17 0x12407583c710c5 0x12e025800e8093) (w 0x19ac33b870f0c41 0x122075c64d0c82 0x8e40f9404989b2 0x1afe35f874c8e1f)) (q (w 0x195a41dc0710c11 0x39c01b485b86b6 0x1c2e374870a90bb 0x18bc32083490c25) (w 0x219622282ce90c3 0x19b2024c4dd0091 0x1992333c667090a 0x1996333847f08fa)))) (q (q (q (w 0x3aa333c0330f05 0x1884320822104f6 0x1c5a075c64d0cee 0x4743174221878e) (w 0x19b613e864684f7 0x19a6325827d0cd1 0x193433588110ce1 0x21a613e864c9023)) (q (w 0x3aa2d1c5a30cc5 0xda075c43b0892 0x5340078343015a 0x114c149842d0856) (w 0x1cfc106820702c2 0xb3c1da80290642 0x9f43224161863e 0x19b434a85cd0527))) (q (q (w 0x8e4261882b0bee 0x81c07d812d041e 0xed439f80dd041a 0x10ec16982750052) (w 0x199c425442b82c2 0xdfc02f87e301a6 0x107413e8618885b 0x18ec26185f10db2)) (q (w 0x19a4215842d0b7e 0x10ec22483ff0dd2 0xad40b082ff05fa 0xffc06e884c8857) (w 0x10242c9442d876a 0x1b6433886210c5e 0x17c426086768b27 0x9340f885938b26))))) (q (q (q (q (w 0x16fc21e88108b7f 0x21b42168379072a 0xc7c16782d10642 0x6d230cc221056a) (w 0x2401b815302e6 0xed4069834301ba 0x54e16982750056 0x88421580eb0c31)) (q (w 0x1a02075c04910c6 0x19ac3388641090a 0xbf41fe43438c9a 0x21404e43fd85fe) (w 0x1902042c0a10b66 0x19b2050c64d050a 0xf4427284e10d7a 0x534418442b8876))) (q (q (w 0x6d2242c037092a 0x176400481730e22 0x70c0a08205047a 0x114c1e887fb006e) (w 0x5ce1f283e7090a 0xac0b983d10bd5 0x3ac4318049059e 0x1dda075c0eb0856)) (q (w 0x1c6c329417387aa 0x136407541b58cd6 0xf443b3873c81d7 0xf9c1f280368857) (w 0xdc0a685ea88a7 0x5361e883e707ca 0xff2242c7a90e79 0x53422a84e989d2)))) (q (q (q (w 0x113c21b8485029b 0x186638b845505f6 0x115442986db09d1 0x186630c847b0e2e) (w 0x113a31dc33d0f05 0x24c2ec414d829a 0x17ac1068205008a 0x10dc31d842d07a2)) (q (w 0x121411087dd029a 0xbf417d82ff089e 0x3ac024861908aa 0xb3c221870a8127) (w 0x9f439e414d8646 0x1f6442a42fb8cba 0xbec227c4e907a2 0x10da274c2d10886))) (q (q (w 0xa54007849b027e 0x213402380330062 0x7d214ac3b506fe 0x18ac43681f102c6) (w 0x13a40b0829506f2 0xb3c15a844d063e 0x110c17d41638856 0x1d9c108416382c6)) (q (w 0x1e3c0b0820f07a2 0x1caa0b0c44d056a 0x84626085f10db2 0x18fc2f4828510a1) (w 0x844325866f0ce6 0x119415a81610423 0x584221844e82c3 0xad4049814d02c6))))))) (q (q (q (q (q (q (w 0x184a049c0eb0092 0x3ae32b862f0d92 0x3a049c4d90125 0x2ec382414d808a) (w 0x14dc09041618e1a 0xbfc17e83fe8243 0xa5606e840282c7 0xbee3a1873b0c85)) (q (w 0xed2215c7410c91 0xed214ac3e7052a 0x1912071c0e901c6 0x3a6323864302e6) (w 0x113632387df0c51 0x10ae2f6842b0c8d 0x1a2227c3950fc5 0x13a60fa81ef048e))) (q (q (w 0x14de266824101c1 0x2132149c7770525 0xce61ac80330672 0xecc01983350f6d) (w 0x11fc34043358f06 0x193433586750c82 0x20fc43681ee86b3 0xac11d87eb0bdb)) (q (w 0x1c5c0a983fe8c33 0x54c1e8842a82a7 0xac0e584d90432 0x12cc02482d30c32) (w 0x112c22282ff10d6 0x54e04982d1087e 0x13b436f84d90685 0x10fc22282ff02a6)))) (q (q (q (w 0x13920a9c09305a2 0xed41e8844d0526 0x14dc26c82070e7e 0x12426c81cb8686) (w 0xa413a84b30e2e 0x112c22282ff05a6 0x54c04982d1087e 0x1b6c216415390c6)) (q (w 0xbf426c8665066a 0xe4c3ee82210fc6 0xd0a10cc09302a6 0xffc2668091040e) (w 0x72c1d9833507fa 0x1f74110804909b2 0x86417e81530726 0xd62048c0930896))) (q (q (w 0xf9c01b800f028e 0x10141ff84cd07ca 0x124048805d018a 0x54c1c987dd0442) (w 0x139202ec09305fa 0x10b4048c3d110d2 0x17418f82cf0642 0x24c0a983930442)) (q (w 0x134c04b80e080bb 0x139c0148321080a 0x1f74110805d10ca 0x17604981530726) (w 0xdc2f58537094d 0x10b41e883e507ce 0xc7c16780290642 0x8841c9805d087e))))) (q (q (q (q (w 0xa604981530092 0x19d4320847f0e05 0xd42f1405d8cd6 0x13643d480e8812f) (w 0x202074c02901c3 0x1364242414781c6 0x24c01480e90872 0x130420783288053)) (q (w 0x19dc33586710ca6 0x7d404c81ee8127 0xa626e80288133 0x1882074c47d0ce9) (w 0x87430b415384f6 0x8661ad871a8397 0x100a048c4dd0121 0x6660cc84a50956))) (q (q (w 0x16fc0fa824f040d 0x51c049843d0252 0x2bc2758027106e 0x137415a882f0352) (w 0x10041ff4221876a 0x187c11a860c849f 0x4b433b884f0ca2 0x6642df8111041a)) (q (w 0x138c0ce829e8333 0x193213ac66d091e 0x102420c845b04ae 0x140c13a886909c6) (w 0x17c42fd86d90a9e 0x16b410786770982 0xb40cc825f04e6 0xad41658379072a)))) (q (q (q (w 0x666127849d001a 0x21b409480990b25 0x66416a83a50056 0x5d40498421087a) (w 0xc406680ab01c6 0x137402482b50442 0xed4051800d09b2 0x2c15880d3049e)) (q (w 0x93c17f80910052 0x2c158809101a6 0x137443140938052 0x842049c0930133) (w 0xdfc1ca81470ff6 0x115423281a909d6 0x119410840ab856a 0x115405580e30ff6))) (q (q (w 0x136426e800b056a 0x34c0b182b1076a 0x19c2055c00b0562 0x137424240cd8812) (w 0x24c055812989b2 0x24e01480490122 0x93a055c7510c41 0x10e407041638726)) (q (w 0x137400580d302c6 0x139c14a40e18562 0x38c0a8820d0b46 0x38427584b30062) (w 0xed422284470872 0x386158800d09ba 0x38e1c9833907fd 0x6a441780271051)))))) (q (q (q (q (q (w 0x38c2424027815e 0x2c06982c90596 0x2be07082b109ba 0x121406984b30995) (w 0x24426e80e1015e 0x2c158809309b2 0x184a014c0490052 0x111416a4049837e)) (q (w 0x24e21f82d48123 0x26601483c70131 0xad404c87630051 0x199443484e2815f) (w 0x2bc04884dd09b2 0x24604c80290646 0x10e404983c70251 0xa41918091015e))) (q (q (w 0x24617086528053 0xbd417b8313069d 0x3a049c4fb0b1e 0x15e4163407b80f6) (w 0x37405f80fa8133 0x2fe1958306815f 0x1062069c1870215 0x162c1a640dd863a)) (q (w 0x122c172842481c3 0x3ee00982f881c7 0xa7a085c1e506e5 0x3ea094c261044e) (w 0xdac2b940fb8a12 0x18ca0a8c6d90aa6 0xe643f1416386b6 0x61e113860482eb)))) (q (q (q (w 0x666335876b0ce9 0x9601285b10785 0x7da0d4c1e50839 0x3e42ea4195832a) (w 0x3e61cf824300c2 0x6fe3a187030c61 0x9520f2c4bd01bd 0x4940fb421183aa)) (q (w 0x7de1c185ad03e6 0x88632b87210c5d 0xb206ec31901b9 0xc32061c1930186) (w 0x424007424f867a 0x91c1cd808484ab 0x1364408408580c6 0x9ce088872e84af))) (q (q (w 0x136433888690f01 0x63c0fa42758cea 0x5342d6427b831a 0xf1c1c9837a829b) (w 0x88611086128527 0x18bc14ac8690d71 0x193432b86630c26 0xb1e23f86748563)) (q (w 0xdba165c2c30fe1 0xbe2167c2c3097e 0x101c16742d18b06 0xb4e12484d4859f) (w 0x11e02380c100d1 0x7c40f9886d0185 0x157c24c40c1808e 0x207a061c1d50ae6))))) (q (q (q (q (w 0x8ec26842298452 0xbf612484d685ab 0xbfe1d0824709ad 0x1a2a17ec3a105f9) (w 0xbba10ac057042a 0xc3c05f4307867e 0xc3e24387ae817f 0x29210ac1cd0429)) (q (w 0x1641b840a586ba 0x1641e083708643 0xe7c1ab879c8647 0xcd636986628653) (w 0xce61d1844b05a5 0x19d219fc35b0df9 0x12fc38f40ab8156 0x19d42ee86208687))) (q (q (w 0x1b1a1a6c6710c5e 0x71a1acc6a90dc2 0x6ae25b84ad0356 0x19aa0e3c4dd04ad) (w 0x5040b442578f86 0x33c15041418386 0x19d43c08670819f 0x139c22382fc8387)) (q (w 0xcf419d842e85fb 0x10d437a842e8677 0x10bc0d8849a86d7 0x1c0432041b1886a) (w 0x70a1c1c66306f3 0x19021d1c64104fe 0x52401b43a584fe 0xece176842e8293)))) (q (q (q (w 0x198a1e0c2470b49 0x12631086530092 0xdaa1e8c7890b59 0x1e3a1b5c33b0566) (w 0x51411f83e58bfa 0x1c4100873287fb 0x8061708135043e 0x80610084bd0119)) (q (w 0xfc2200c39b1001 0xa426a44038b6a 0x6541cd82470702 0xe6c3f18063048e) (w 0x1934348862e832b 0xbbc21743818c42 0x10ae159842e880b 0x10b631785f50c41))) (q (q (w 0x5ae0e2812702d5 0xfb2225c239040d 0x18b2189c3190626 0x19aa072c0e50cf2) (w 0x98c28643ed8de2 0x11360e6874684c7 0x112a22ac2c30e19 0x202c0dd444b80fa)) (q (w 0x11320ddc4a1093e 0x86c3084217842e 0x3341658652889b 0xb2e32b843f08ca) (w 0x17f222dc47d08b9 0x59a22ec78f028a 0xb9a09ec123027a 0x1f041c385230006))))))))) (q (q (q (q (q (q (q (q (w 0x11fe27d857b06b6 0xdca186c33b0619 0x11041fe427384e6 0x121e220845c890b) (w 0x1266277826d0a15 0x196c33183b90cad 0xb6c16f867e8773 0x34084834085bf)) (q (w 0x1286235883c893f 0x972252c4470d69 0xd6c32a425d84e2 0x6462498190894f) (w 0xf6c255c27f0c69 0x1374256c4e309c2 0xa64274819704ee 0x133c1c982d50012))) (q (q (w 0x65e23d843909ce 0x14d413783550355 0xb0c32941ab83ea 0x97213bc37304df) (w 0x6ac02380690e72 0xbfc3a5800909be 0x10e427384cf0726 0x1a406280ec8357)) (q (w 0x20ec1014047808e 0xfe407640698c02 0x1932062c3e7076a 0x1a42af854f0422) (w 0x1a43a1863080d3 0xc3406280a30142 0x11c0fa825f10da 0x6ac1f384dd0522)))) (q (q (q (w 0x1bd4096810d032e 0x10bc21a847b0926 0xb5417f80090106 0x134410784cf0726) (w 0x201421c87b909ce 0x10e4273874b05aa 0xcdc01a8190808f 0xe74402803585de)) (q (w 0x139c16a874b099e 0xd402385170872 0x139c267839d0e96 0x1f4417a40358872) (w 0x195c137801108c2 0x194c30986210c82 0x201416b82ff073a 0xb543a58035001a))) (q (q (w 0x10e427384cf0726 0x139c267839310b6 0x11e2d180358872 0xde4034c6ff0c6d) (w 0xd402384dd0c06 0x20e25584e4808f 0xd02051c47b05f5 0x137417d40c5801a)) (q (w 0x43626e81be81db 0x215c2f3419188f6 0x53400585d8832f 0x1e2c3f586c70296) (w 0xf4204bc23b012e 0x1faa022c5ad008a 0x1140a4814b01ce 0x17b2022c23b0872))))) (q (q (q (q (w 0xf44005830d0056 0xcec02282090296 0x30422e83b509b2 0x11c11d83b909ba) (w 0x25c21c8035076e 0xee426e843908ba 0xae01a80470476 0x11636382790669)) (q (w 0x8ec0f9849f0b59 0x25402240978782 0xac1fe86f7012e 0xae0238439006a) (w 0x11c022c43907f9 0x52c1d9800e812b 0x2041ac82090926 0x2542d98439108a))) (q (q (w 0x25e023823b0056 0x186c044c22f0111 0x224310414d8c16 0x16741c640898c26) (w 0x16b402680890a4a 0x1fac363814b00d6 0x6240f740898476 0xacc23180d302e2)) (q (w 0x137c3dc849108e2 0x52c00785ad00ca 0x180c04485fd051e 0x10e42d48845006a) (w 0xac04a85b3012e 0x1b1a044c0470476 0x3a069c14710ce 0x10c4217814b0566)))) (q (q (q (w 0x22426e80d30146 0x211404a85b3012e 0xedc023823b0056 0x3b2015c0350872) (w 0x1012044c03508f6 0x10e4044842b0676 0xddc0fb40898b52 0x16cc018814f01a6)) (q (w 0x137401383b4812f 0xfa42d981f706ee 0x10c415782ed012e 0xed2013c00d085e) (w 0x7cc26e882f06ee 0xc1c17781ef0066 0x9c218842f04aa 0x432013c5b30b52))) (q (q (w 0x16cc00783410296 0x34c0df40338b52 0x16cc2d6837709ba 0x1254019800d006e) (w 0x224013847b0926 0x10444228439006a 0x1c0407a8606801b 0xe1a013c5b907de)) (q (w 0xd8c01385a10e5a 0x1a430180830c06 0x1340a640278c06 0x52c03585ad0eb2) (w 0x139413c87eb0d8e 0xce2dc85290b42 0xfbc034c0f50c25 0x3401386030066)))))) (q (q (q (q (q (w 0xd401588450b52 0x11401a86630872 0x1d142d5400d808e 0xb5c0f981f10dce) (w 0x16ec3e7804d00d6 0x16e42ca85a10e92 0x190432b80f507de 0x812013c6130cc6)) (q (w 0x1160a580338bfa 0x9a041c3cb006d 0x10e401580350dfe 0x16042cf4027801a) (w 0xeac22c84188113 0x196c066867109c2 0x193416b84dd0f72 0x153434987670f9e))) (q (q (w 0x1d342c885970b3a 0xf0432b885b04de 0x3421c802b004e 0x9e26e865a801b) (w 0x32015c3d30cb5 0x98a006c03510ae 0xe4c3ee403584ca 0x3411d8046812f)) (q (w 0x28e05284e0808f 0x1ee2052c3930705 0xf6c3b540d38872 0xd5c224830281db) (w 0x4cc4128518828f 0x12ec0e881d309ee 0x24e0088092829b 0x1d3a0a7c31306dd)))) (q (q (q (w 0xd7434e41718b6e 0x13840d384e48313 0xe7c00b8146834f 0x6ae1ed865a828f) (w 0x7be24a8493006d 0x7343b785570ab1 0x7c602b811d0426 0x7ce0a2843d0fcd)) (q (w 0xdfa0fac47d0c19 0xc02032c065079e 0x138a0fbc2e90592 0x1c4a101c48d050e) (w 0xaec286420986ba 0xe74276421189e6 0x8fc26884d504ab 0x9b42d3425d8886))) (q (q (w 0x7ac41081ed03a6 0x8f4105425f902e 0x10f411b845c8417 0x51421e83e484c7) (w 0xdec3c183b4850f 0x18603080c68523 0x1c410f85e50ea9 0x205c24c81ec818f)) (q (w 0x1fc00742999042 0x15ac36e879e80ff 0x212417986b08567 0x101c09a8733023a) (w 0x1a5429f855f0db2 0xe842e342bb8ac2 0xb840ad871a85db 0x184c38f865682b7))))) (q (q (q (q (w 0x18bc114862085e7 0x894117861485eb 0xef43448526844b 0xbd432942fb896a) (w 0x139c22842f58cae 0xbd617a861285ff 0x126c127803106d5 0x10ac1864031867a)) (q (w 0x8fc2b240318062 0xc06276874a849f 0xc1e0e380950882 0xed419d82ef0361) (w 0xfcc1ce83f70182 0x25426e800b060e 0x71c1d884410e96 0xc2c018400b848a))) (q (q (w 0xc406083b48063 0xfdc00d87b3001e 0x25426e83f3073a 0x71c1d884410e96) (w 0x11043a584ed048a 0x2e00581c7012a 0x216c317826f09e1 0x119406686570c26)) (q (w 0x7d43a186088063 0x2c01840c18c1e 0x216c06186408063 0x304061c0cd0c9a) (w 0x71c26e803104ba 0x30606186128063 0x1374158839d0d4d 0xc60058031038e)))) (q (q (q (w 0x314061c18d0255 0x8fc0a280d10e32 0x1374018801b0182 0x2e00581c70882) (w 0xc606880c30e31 0x1592060c249090d 0x3040df40c38742 0x2c0e384dd08f6)) (q (w 0x30c26e85a28183 0x2e0058249038e 0x2a061c1430fed 0x71c22080c10dd6) (w 0x30612485648017 0x114c1da40d18736 0xa4c1e38067063e 0xec40688383012e))) (q (q (w 0x30c0058565047e 0xd441a984ec80cf 0xbac219815f0606 0xf1c1f38290812f) (w 0xba400780ad0706 0xdc218842f027e 0x133c03380c3012e 0x2c2b2823f0882)) (q (w 0x159411f810c80cf 0x18da033c06708f6 0x514052409787aa 0xc2056c0670016) (w 0x10c2018c441047e 0x2b406280310322 0x19c1cb801b0882 0xc02018c00b01a2))))))) (q (q (q (q (q (q (w 0x19c1c98031012a 0x1fc2018c00b0882 0x19ac3a0851f070a 0x1ba433886750d82) (w 0xe4c26a406788ca 0x19a04ac8530016 0x7344298293056a 0x91411f862f0c82)) (q (w 0xc60058031012a 0xc4014829310a5 0xb4a014c00b08ea 0x111c35240318736) (w 0x19e00583930052 0xbfa04ac06301f9 0x1ac3ac406780ce 0x1dcc1fd87e2815b))) (q (q (w 0x2b6056809c8187 0x1c3a062c39b09a9 0x7404240fd80c6 0x4ae1ad86ae810b) (w 0x184a0a1c35b0a01 0x19343208621018e 0x1a60348662818f 0x57e026806b0139)) (q (w 0x1904430851d0c25 0x196a0c8c4a70cb6 0x6c633a866b01da 0xd741dd82bf0e09) (w 0x188437d8652837f 0x8d432941f58cea 0x2404042358c42 0x16e02d800e8013)))) (q (q (q (w 0x3a040c0a9001d 0x15417d400f80be 0x2a6203815a80bf 0x12e03f80810095) (w 0x106c20c81170421 0x12f40a8407f8336 0x1440f540818972 0xa04271415183a6)) (q (w 0x47c3fa415b8906 0x1f12108c46d04d6 0x145208dc46d0236 0x210a122c333033a) (w 0x2043f640dd81ba 0x1fbc0544081822e 0x1ac1c740a98da6 0x1aa407380088493))) (q (q (w 0x39c3de4009840a 0x39e11d82050d52 0x2611d814b0011 0x1a9a12ec3c10109) (w 0xd843bf426b8726 0x19ea148c74906de 0xf7c42042b1839a 0xbe402b8012857f)) (q (w 0x142c18e831706ea 0x47c08b85d70a0e 0x12e434c871d023a 0x1eec07d40138586) (w 0x8c18e831500fe 0x180c1dc868c81f7 0xbb632b82ed05a7 0x12c2177c3e30711))))) (q (q (q (q (w 0x8ec00642f983de 0x10f40a28432801b 0xbfe11c852e85f7 0x1092067c283019d) (w 0x272180c429034a 0xc14157805b00f6 0x4f41ab839f0652 0x90c04a407b802e)) (q (w 0x2762c6834e812b 0x70a09ec1b310b9 0x19c20d9c3a509b6 0x19c20e1c675051a) (w 0x7fc3f2428d89b6 0x1c62157c2bf0a2a 0xaf420e43078886 0xb1e163866a8617))) (q (q (w 0x1b6435b82730839 0xc363f0875884e7 0x19c2189c2d70f2d 0x31218ac67508fa) (w 0x2243e7431f8482 0x1bc036867e8113 0xcce27388188653 0x1ac219bc58f0695)) (q (w 0x10e43f3433d8afe 0xb5412a86f68683 0xb560e381aa84ab 0x13841a5c4db0629) (w 0xb5616a87670c9a 0x10fc12a810d0959 0xe941e4410d85aa 0xb5421f8255069f)))) (q (q (q (w 0x436086831509b2 0x76620681d90a09 0x13541bf820f0f25 0xb41e686d684ab) (w 0xd5636083ec86a3 0x20da164c2c906f5 0xd6603184a3024e 0x180c32b826f0111)) (q (w 0x7ec3ed43618772 0x1cc09584e5034e 0x174a039c59d0f82 0x1d5c32b41fb83de) (w 0x334137841c86d7 0x60c09043758cae 0x48616186a10832 0xe0a0c1c39906f9))) (q (q (w 0xde6267837789ce 0xdfa1bec5750cf9 0x139c36f437f801e 0x7d430943898726) (w 0x19e26c806683eb 0x26a10fc21f0d1d 0x4ea03cc0f700f2 0x19f204dc5190a72)) (q (w 0x112403d438d8902 0x59c0c6816880f7 0xbac1a9830282cf 0x636290851882d3) (w 0x5c12180610129 0x25611586e480c3 0x74c20e80070131 0x1a12003c4bb03a2)))))) (q (q (q (q (q (w 0xd3204cc05100b2 0x136c326422b862a 0x137414a864c85d7 0xc0e130864c852b) (w 0x198c1dc802b0ed9 0xa5614a8656869b 0xe9424e81b30701 0x6cc1bb86748367)) (q (w 0x91c1cd84cf041e 0x136c08940c5818a 0x97406284390746 0x97626d80cc8367) (w 0x60422282bb0ca5 0x19ac09a862f00ba 0x1720c0c6210c82 0x3140c08085088a))) (q (q (w 0x136c11540858366 0x13b406180c58226 0xe6c21f8439003a 0x2143d58241063e) (w 0x60613c83c88187 0x3f42d681090fd6 0x214120819500c6 0x11140768674832b)) (q (w 0x139c054866281db 0xd8c076865308a2 0xc7c32d866b0356 0x30c04287ab0482) (w 0x44c27388628153 0x30c26e80a88187 0x21604287ab032a 0x111c19c80670361)))) (q (q (q (w 0x21406884010062 0xc4223840109da 0x1e940244031810a 0x19d4018815509da) (w 0xe0a024c85705aa 0x188422084ed0a22 0xc0a024c2d50092 0x5e4014825509b6)) (q (w 0x157c2a986cd0792 0x19041d281cd0692 0x11041d8824f0c5e 0xe4c16a80310c26) (w 0x13641e440298092 0x19e1d183a50093 0x2ac13c80490629 0x1ac07884a1040e))) (q (q (w 0x56c045808f0a2a 0xf8429685df037a 0x4b43ae85410a7a 0x3c32980e70022) (w 0x8ec2d685a9009a 0x8bc03380c50012 0x188416a80310c26 0xe0a004c6750052)) (q (w 0x7e4014c00904d6 0x4418680268093 0x57414b86d2809b 0x14ac2a9853f03ce) (w 0xc3c27040678a4e 0x125c033871500a6 0x13403784db0ce2 0xacc32688570ca6))))) (q (q (q (q (w 0x55411281530c5e 0x1243208069001a 0x184c004826b0cc6 0x6e433e40678062) (w 0x1d6c0ae81190a1a 0x156c38a82dd0f96 0x14b42c285bd0a86 0x19c00885c90b96)) (q (w 0x215c329804d00de 0x1a40aa822502a6 0x9ac33182b30c9a 0x3431780310c26) (w 0x19e02486410012 0x143c02980770531 0xb0426d8671092e 0x1a43df841d09ee))) (q (q (w 0x19340aa8153044a 0x18bc13586630566 0x240248641001a 0x14e01886130022) (w 0x1abc0d382d90651 0x74402985c10b3a 0x1b412e8067097a 0x8940348653009a)) (q (w 0x18bc159864d02aa 0x215c0248641001a 0x184c004826b0cc6 0x1454070404d8062) (w 0x69c1f887cb00a7 0x17042e486af0b7a 0xd1420187d280cf 0xad418d87f9000e)))) (q (q (q (w 0x6f4033841d0836 0xbc424e84bb097a 0x14e1938052800f 0xc3c2bb846f0f21) (w 0x4640f3826d0a1e 0x14c1f885b90aaa 0x19e1ec84e1034e 0x8c010830f0519)) (q (w 0x127427083d900ce 0x1c17882b30c9a 0x215c026839706d2 0x34317822502a6) (w 0x64024864100d2 0x24135866302aa 0x14a003c0310c26 0x69c1ec83f10f96))) (q (q (w 0xbc400385c90b7a 0x1a424e8857009a 0x24018826b0cc6 0xa62428028800f) (w 0x1e01480070c41 0x1b4c33884db10d1 0xa6003866b02e6 0x122c17b84f30139)) (q (w 0x17442be81d103a6 0x6ac1b183650ec2 0xadc16082930cb6 0x44048833d056a) (w 0x18bc0a986530c42 0x139c1c488190f46 0xc430980290cc6 0x19ac2038009093a)))))))) (q (q (q (q (q (q (q (w 0x2941bc4029800e 0x1260148009088e 0x184c02482010c41 0x1c33584070062) (w 0x1e32980290c82 0x241cb844506f1 0x196a003c0070052 0x19ac0e3840709ea)) (q (w 0x642004c0070cae 0xa600381df074a 0x137432682610429 0xe9400386570052) (w 0xe8a014c6410c26 0x1de2018c04709b2 0x196c17581d507b6 0x18bc02383a30062))) (q (q (w 0x184c00386570052 0x73400440298c82 0x126003865700ae 0x1c9c10f81390241) (w 0x1542af83bb0b82 0x242b982cf0a0a 0xd7433584070436 0x194c02481c70cb6)) (q (w 0x136003865704de 0x188402ac4a500b9 0x184c01480490c5e 0x1c32b826f0c82) (w 0x15f435187328093 0xb4202ec6f905b6 0xdbc2ed8597062e 0x17402f88230776)))) (q (q (q (w 0x124008813503fa 0x196c1ae804d03ae 0xa433581c7080e 0x194c30983a50436) (w 0x1904003865704de 0x139c30e86628053 0x91c2e384d508a2 0x5540ab81c70cb6)) (q (w 0x195c014864104de 0xb6c04c4049800e 0x19d408f81170de6 0xeec2e082fd04ae) (w 0xb3c28285cf0772 0x194c0e680090ae6 0xd74335840704de 0x1c32b81c70cb6))) (q (q (w 0x13402a862e809b 0xa432080490c42 0x1361d3834e8093 0x1561dc81710699) (w 0x75402384d90595 0x216c00384dd0c9a 0x91c26a804d0cb6 0xa432080070c5e)) (q (w 0x4b41a0405d8092 0x15743d887870cea 0x17142a880cd0ade 0x9bc130856b0ed2) (w 0x73432980070cae 0x1904326811d0426 0x195a02ec05d0092 0x146c1ba405580aa))))) (q (q (q (q (w 0x6ac37f4067819a 0x176320805d09ba 0x12402e80c10c41 0x136400540298052) (w 0x1c026865b0017 0x15602a86748093 0x19ac0f880310c5d 0x188442d8653011a)) (q (w 0x195c30986410092 0x1f5c1464031800e 0x1d64063859f0db2 0x19d4018865b0356) (w 0x1c4046866b008e 0x184c0f8862f10b6 0x188432080070cae 0x19a018c6530092))) (q (q (w 0x18bc0a987b9039a 0x19ac02a80470872 0xee41b0868d05ae 0x12432086570cb6) (w 0x215c003885b0ca6 0x12601480310742 0x12426e81970c99 0x190401480310742)) (q (w 0x3426e82748053 0x19a018c029038e 0x2c0a984d910b6 0x1934018862f039e) (w 0x622018c00709ba 0x195c024c66b0d82 0xc432d8653000e 0x1760148485019a)))) (q (q (q (w 0x16643ac815f06e5 0x17241d080678b3a 0x1e141ba83b90b82 0xd74137862f02a6) (w 0x7406680310cb6 0xa4120805d0c42 0x1a632980070cae 0x195c137800d0ae1)) (q (w 0x18843388029000e 0x1a417a406d80ba 0xc432d835d00da 0x12402e80070cae) (w 0x334018865b0ca6 0x2052024c0070cae 0x19ac20382730b3e 0xc432d835d04de))) (q (q (w 0x8ec32980070cae 0x604363405d8052 0x1c018823b106a 0x13c27740698052) (w 0x1efc1b9840d0942 0x1b6435b82730f8a 0x7d4117805f0a76 0x188400880690222)) (q (w 0x17400684850cea 0xd74014826f0476 0x195c30980310cb6 0x6da006c653000e) (w 0x8fc102816504f2 0xa0c0e0829c809f 0x13cc16f854b01de 0x1bbc21382db091a)))))) (q (q (q (q (q (w 0x784027812d0dda 0x74c088811f03c6 0x2412b840703a2 0x1a4c28184850cd6) (w 0x16442cb859b0d46 0xbd4114805706e6 0x184c00d800d0c5e 0xd74014826f0ca6)) (q (w 0x1c32b80310cb6 0x195c17e82d28013 0x240188653000e 0x341638188801b) (w 0x195c242866b080e 0xc432d8653000e 0x19c2e4400d8052 0x1aea00dc35d0b82))) (q (q (w 0x46c20680990446 0x6c133841d0f7e 0x9bc33a80550742 0x195c018865b06ba) (w 0xa40048241000e 0x13e3298621003a 0x6c26b843904ad 0x196c13783a109ce)) (q (w 0xa400482410062 0x17632980070cae 0x22433582d701a5 0x6ac02e83b90d1a) (w 0x1c32b826f0ca6 0x54c02780490062 0x126317800d003a 0x19ac17684e705a5)))) (q (q (q (w 0x194c0038657008e 0x12602480090062 0x1d641d6803f0a45 0x16742a682bf034e) (w 0xfe1ae874d0b22 0x13e15f81a70cf9 0xfc1dd83bd0a1a 0x6ac1f0801b0236)) (q (w 0x12433a80550742 0x9040068621003a 0xc432d8009010e 0x194c137802903f2) (w 0x1932004c0070cae 0x196c3b3882d0696 0xaf4051400d8356 0x167c35b874d06e2))) (q (q (w 0x2c08681128037 0x1c006800909ba 0xe9413c86ce8017 0x6c2dd86d300d6) (w 0xac1dc865b06ba 0x1c32b81c70cc6 0xb94413814c801b 0x164419f86a30b3a)) (q (w 0x184c17980570686 0x90434f40298cae 0x6c32085bb0da6 0x13fc15e80290dfe) (w 0x77c006862102a6 0x196c1ae866b080e 0x71c331802b0772 0xe92006c0070cae))))) (q (q (q (q (w 0x1b4c03582790d8e 0x34317801b0b76 0xd7433183b90056 0x1c32b81c70cb6) (w 0x36004800b0666 0x196c1dc802b0411 0x11c3178657052a 0x198c0058007001a)) (q (w 0x1bfc198847e8053 0x6c41681a705de 0x137432d83b905e2 0x108432b87a90c9a) (w 0x240148007001a 0x1e003885a801b 0xccc00388570019 0x29a003c0090016))) (q (q (w 0x1f404f40098cb2 0xc0404d400b81ee 0x12c2006c4070dde 0x2c4004401b8922) (w 0x18940d080d50076 0x15542a781e904a6 0x9840e7856f0ada 0xe6403081748013)) (q (w 0xae362837e8053 0x12c2018c3670ae5 0xdfa01fc4af07ea 0x102439b40478592) (w 0x13dc0e980de8093 0xdcc18c82bd0a16 0x1c3202ac749102e 0x105c12f405d8352)))) (q (q (q (w 0x1f0202fc16100b2 0x13da030c0d701b6 0x1054386406783a6 0x5dc1a340698972) (w 0x20cc14d85310a1a 0x1422f406d84fa 0xc2002c13b020a 0x1282018c2e303a6)) (q (w 0x17d404a81e70172 0x89c3cd406f823a 0x1f626d846480ef 0x18fa042c4d90cb5) (w 0x22600387fd089a 0x19dc32686970c41 0x1c33b408b800e 0x23e003824c811b))) (q (q (w 0x198204ac0070495 0x1c072409d800e 0x18bc113808c800f 0x59c0e4878e813f) (w 0x632051c145060e 0xcb4021848b091a 0x130417085ef0b3a 0x28c0a080828087)) (q (w 0xed432d40838886 0x5c22180a2814b 0x51400b80828147 0x29e0f7881a8107) (w 0x5c1cf800b0105 0x20e21d81688017 0x1ea054c4c10119 0xe441a8407b8472))))))) (q (q (q (q (q (q (w 0x2e6216808c8157 0x232060c2270421 0xdac04640c3846a 0x31e18c80fa818b) (w 0x137a068c3e70cb5 0xd6401440d3874e 0x37e1ae827681ab 0xc0404d80010a45)) (q (w 0x1adc40540018852 0xca070c4c10be2 0x50c32b40338876 0x30c30940e5811a) (w 0x39e0ff84e28187 0x1a6c22f82a90359 0x3b633e85750812 0x1d9407181370009))) (q (q (w 0xaba002c40f0b9a 0x193c33e40ef834e 0x120c1c640f18256 0x3ee27c85ae81ef) (w 0x139404e821d012d 0xb340c140978142 0x28640e864c813b 0x272015c02b0059)) (q (w 0x12f41d7409d80c6 0x4360ed84f2820b 0x61a051c23d0145 0xaa405941178466) (w 0xb5c00640038006 0x2ce13684a0801b 0x92033c1d100cd 0x1f340cd405f80be)))) (q (q (q (w 0x1f1438e81010976 0x19f428a84a10a8e 0x6f40b0870d005e 0xb0c36a815b06b6) (w 0xf8c03a87528203 0x4661ae877080eb 0x58428a84a10375 0x46e161835b07c2)) (q (w 0x1adc2b9810b0d41 0x14403f410b8db2 0x146428a805500b2 0x120404081bd01ee) (w 0x30435b835b0906 0x13042f886d90aa6 0x1464030880880ab 0xaf40e980670b4e))) (q (q (w 0x941ed80ee80c3 0xaf433f407f8a16 0x3fc059810681df 0x1b6428a806f0136) (w 0x1be26185f10aa6 0x26e18d831d0e99 0x142a059c28b091d 0xa7c0b085e902fe)) (q (w 0x76c27b8035057a 0x7fc40685190cfa 0x17c436c84090912 0x1b5427185fb0a06) (w 0xd626385ef03b2 0xafc2f886b70232 0xc8207bc35d098e 0x169c07fc35d077a))))) (q (q (q (q (w 0x1b6435b8497083a 0x203c2f881d103a6 0x4741ae8409098e 0x9840b78722820f) (w 0xc2c0a6411d839e 0xae41af83228243 0xf6436880810cfa 0x154c06086b702b6)) (q (w 0x79419141358db2 0x11a4392841a826f 0xfc407a85228273 0xf642b980530082) (w 0x3d61df814e80a7 0x204406835f0cf9 0x101c26285f107ae 0x3cc13282a08277))) (q (q (w 0x19c08f830a8283 0x20409d85190572 0x1a542f886d901c6 0x4dc20384c50bee) (w 0x26403481ea8277 0x46403b87ed0816 0x13142f885530d6e 0x169c02e40698976)) (q (w 0x1a43f6880d03a6 0x17c435b80ff0db2 0xf6c039405d898a 0x42c2f840ff8c4e) (w 0x50e1ad86268233 0x1ce1ad879900e5 0x54c075805704bd 0xa04404414f8c26)))) (q (q (q (w 0x205c162806100fe 0x4ac2b980570fda 0x184c42d822101d6 0x154c35b8671019a) (w 0x17ec28185ef0b3a 0x195c08b84c50be2 0x7cc0a740578c5e 0x13142f886b70aa6)) (q (w 0x195c02b862f022e 0xac202bc3eb011a 0x1c32080cd10b6 0x3fc04240618c5e) (w 0x188c26280750bde 0x18400386270286 0x1cc432f400780ae 0x19043098071074a))) (q (q (w 0x1e046800700ae 0x941b680bd0ebd 0x1adc2a98291083a 0x119c23481d10db2) (w 0x41c403880f0be2 0x963108153098e 0x1904005c23d0015 0x4642624057842e)) (q (w 0x9402b826f0ca6 0x33442d809f07d6 0x9631780070ce2 0x124404283130bfd) (w 0x26c0c2846e80c3 0x1a843e280590826 0x167403086530d76 0x17bc36c86b70aa6)))))) (q (q (q (q (q (w 0x18840a984c70be2 0x18622b849d03e6 0x54356813101e1 0x544401819b0a0e) (w 0x17c42f785530ae6 0x7343108153098e 0x15c034808480e3 0x1c04382f100e2)) (q (w 0x18bc11380610c82 0x61420f4057804a 0x31c04c811f0fe6 0xdcc205805900a2) (w 0x154c3f685730b06 0x17c42fb86d90d6e 0x194c13784c50d7e 0x18432081cd00ae))) (q (q (w 0x94003808710b6 0x1e32b862f044e 0x29c40d87090415 0x1c0464025828a) (w 0x19c41c8518800f 0x3ac0718827057a 0x17bc35b86950b3a 0x132433d85f10bee)) (q (w 0x216c335822d080e 0x14631780070c26 0x101c31081530241 0x554006814680af) (w 0x38c17781cd00ae 0x2042b986950b3a 0x17c42fb85ef0db2 0x216c028862f0992)))) (q (q (q (w 0x27c003866b080e 0x42c2f880a8801b 0x194c137866b080e 0x1c317800d10b6) (w 0x35c3c640078cae 0xb8a006c3e309ca 0x6b42e687e90346 0x1e003808c80a3)) (q (w 0xbbc155832908fd 0x1fb42b980730256 0x216c2dd80e5034e 0x17bc2ce85f110ae) (w 0x14a02bc663098a 0x215c2dd81a70256 0x7343d086630b3a 0xbc424e84bb097a))) (q (q (w 0x16f42f886b70bde 0x15c33184c50bf2 0x1084003862f05e2 0x20e41ec813a80af) (w 0x154c35b866b0cc6 0x18bc02b84c50be2 0x15e04f8657000e 0x12ec20580770131)) (q (w 0x4c22a87a10216 0x9bc33181370102 0x154c35b86d90ca6 0x13142fb85830be2) (w 0x27c00380570c5e 0xa42003c08d0cae 0x1adc42d805d00be 0x130c2f880810aa6))))) (q (q (q (q (w 0x154c06083eb08d6 0x130c2f886d90cea 0xcda009c007044e 0x46c2f984fb01c2) (w 0x1adc02a812b037a 0x56c2fb85e10be2 0xfac00984c30bde 0x18bc00382270cea)) (q (w 0x4d431740138cae 0x2a42f886630cea 0x195c04f80070026 0x7fc4164007811a) (w 0xa1406c80b28027 0x15e07d83c480ab 0x16605d80bd03d9 0x4c285405780ae))) (q (q (w 0x19fa009c2bf08de 0xeb4153828107ba 0x12f40e881050542 0x107401e80b1016a) (w 0x9b4209875f03ce 0x154c36c80570026 0x17ec28185f10ace 0xa3202bc4c3057e)) (q (w 0xec27b405d88d2 0x102c2b183af0a66 0x10743ea84b9081a 0x8418d831d0622) (w 0x3cc02c86e28043 0x8402e801300ae 0x1b642a985670b7a 0x22c2f885f904a2)))) (w 0xda431081530986 0x3c62f000e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,59485042142223985770703438355024248855),(1,57491017589530227767362684238569095214),(2,60154828729034836581767337278527832099),(3,54407860533664214149718072),(4,6510928334176216541603665642192949),(5,8523409182483172106393),(6,66527366291487),(7,959373385405841557),(9,4132561614903202643996),(13,72846488553457669969150128),(18,1085494516071604377),(19,1531994),(20,8265100722255575720089),(21,66498890031610685111419036),(23,222656339492894),(24,1032473126219743849127879131166),(25,8892371085555194585254),(26,2454436506902958467823064647663646),(28,188022796754963),(31,72846562344937564032196784),(33,36573806496000217473859608),(34,1044962119492493475),(35,8117540287063193460898),(36,195720251023433),(37,7158160948402228273300),(38,1491035),(39,215510588022862),(40,13208350698563298377746),(41,38094311506554384086511732157574027180447292047383),(42,767556678191054123282117091378),(45,873797844385079445),(50,1013428677709832349),(54,777453548306330980315197325340),(55,164715442923043954983924258824457369739294),(60,557138306830746684840423358600),(61,72846082571938719637774489),(62,16107659373),(65,8892371093803075444872),(66,1925210),(68,12215058489),(69,12483625013),(70,120),(71,101717040758936),(72,13422616647),(73,54500619694765224065958981640206401561),(74,7859159752197920850084),(75,123157786050617),(78,8117526771866264838297),(79,1474617),(80,1523803),(81,8855477597407708258457),(82,999920077112557658),(85,1013427027637010588),(86,103371127399237090972598363),(87,10805797016),(92,98967321673826),(95,1486240109874995269),(97,900812294651691044),(98,116554407018516),(100,1067465274222354596),(101,121508719968421),(102,1917027),(103,175925887434783),(104,123710024704090),(105,15704997979),(106,959377233696596121),(110,13134626769917887266893),(111,1531333830576349204),(113,196819494387791),(115,213862192758814),(116,16107036779),(118,60154828184284701755802040436548517918),(119,25692551669660033990508562),(122,106398016348958336475611213),(123,36573954056448605875036216),(124,8301940156211544694937),(126,959367338091905177),(128,7221315281818841374669343646269499),(134,1769950941400162338),(137,131953879056552),(142,6369439276680262458140135313023022),(148,11806461176817845182512),(149,27716657231),(151,1612349146650714147),(153,31132717844412317951049746),(156,107606204343848211021496365),(158,131405465510039),(160,11806353090426788315165),(163,8892344063958369771673),(164,8892375605648972603550),(166,886396200846176695743599157278),(169,12080971813),(176,544982289659494429),(177,116560447037494),(181,72846340749793457857699976),(182,1342104578082299938),(188,123709890928730),(189,96725429042773705840017453),(190,10920747242002669969446),(204,16108011614),(211,770095),(215,113263121064133),(218,1540357529820446802),(222,31),(223,544985588395778121),(225,199027712671786),(229,100066833408057),(236,227054654545955),(238,118779101842672837326028818),(247,132507192058014),(251,70126220906305177406480579),(253,8892375605648637223070),(257,6912696367),(268,1540287703718469705),(290,1751961284318208030),(292,1540314091997511750),(305,1085494516071702697),(311,13422469189),(317,99517682000020),(323,1085494516138827945),(326,1532010),(342,128451984265228652957433923),(351,745503),(355,16108011631),(369,3800349060048760324114),(373,1925178),(375,22951903263),(380,72846488539946319787458718),(381,8892402627246200119465),(383,959370087005331609),(407,1765463285496799278),(410,1835070),(413,127558852665547),(426,196828286730310),(428,1013427026294808729),(446,181974409265182),(453,66526158307350),(466,1491007),(486,123709890928812),(491,6913007695),(492,794655),(549,855784546662342809),(551,1013430876733087897),(557,199019188805706),(567,4132561623149539852316),(568,132507057873052),(569,3416427),(571,24025817135),(583,4132548110150694977566),(596,72846562344937562890952873),(633,216058464321554),(637,224855362748446),(638,544986138151632969),(641,3547457),(645,213310356422684),(649,119988027662287466500734994),(650,213860246470686),(652,217708537167902),(657,23576045938027306682605586),(668,3252519),(671,3481897),(674,3219755),(679,3416379),(681,3416373),(686,3383607),(691,3416411),(692,2580789),(697,229254751731762),(698,3219787),(705,3481929),(707,3219805),(718,3383639),(726,828761848514101396),(733,188030716223510),(734,3514721),(737,544994935116857380),(798,188022797328406),(830,215509513912350),(833,3088695),(835,1396148323836420121),(842,3481959),(853,544968544220520489),(855,27716632655),(856,195719982514212),(857,7584145470),(859,3416405),(864,15705358447),(865,6510305342),(869,4464607518428148195369),(870,745534),(873,794686),(874,647230),(876,3416421),(883,1040432131384615062),(886,196820165517350),(888,196819964190790),(896,794679),(899,1564766),(910,1603340847549161545),(916,1071983718196240553),(917,195729177788484),(922,180324806451208),(928,7584178270),(929,901179),(934,186923151433796),(937,544987237663047702),(940,22951976982),(947,770107),(954,1540282755714572313),(955,7181492318),(957,1603343596931948585),(958,101167352037439),(960,7584178238),(961,128656686538949),(967,1040435979876753577),(970,188022797328454),(971,22951977030),(979,104465954168855),(982,2878034383708946268188),(985,70126220762172394527023240),(986,11363739317399145783337),(995,990909029164458135),(996,843855),(999,188022797279302),(1011,1085496718383702182),(1023,745527),(1030,66527030820914),(1031,544994384287301682),(1033,6107414559),(1037,1085498367583641769),(1046,901211),(1052,843823),(1059,1040435979809628329),(1067,1835103),(1068,15435915326),(1069,1736787),(1071,13893099706),(1073,1835194),(1076,1523775)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2438096,get4 s2438096 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2438096 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x2e406684db0115 0x922003c0070c5e 0x51417d820d05ae 0x1b3423d8279074a) (w 0x16741b183db105a 0x1c26186750bde 0x18bc013808a800f 0x15a40364021800e)) (q (w 0x70400f802302f6 0xa840ce82450a92 0x1b540048129019e 0x73c13087430ece) (w 0x18bc013864d10d2 0x1e0108155000e 0x21419d878306f5 0x5e41ff80af014a))) (q (q (w 0x44c3bd828c8013 0x17c436c862f0c42 0x7e003849d0986 0x11ec1d282d70e51) (w 0xf6c41686cd070e 0x17bc00f859d06c6 0x21a408e401f8986 0x36c1be40218c9a)) (q (w 0x1e040cf832b017e 0x1cac0e1845b0e82 0x214011c49d0ce2 0x130c2f886d908e6) (w 0x1e003801f0077 0x1aaa00fc4db0045 0x36c018402384d2 0xd5427084e3025e)))) (q (q (q (w 0x19ac20384770d82 0x8c3da846e80af 0xc6c317849d05d6 0x19ac31081530d62) (w 0x534037402388ae 0x1b2c27082a501b6 0xb1c37886b30dda 0x38c02b80230cea)) (q (w 0x154c34a86b108ee 0x2e42f885f70db2 0x54c310862f0986 0x8e003866b080e) (w 0x162427983090559 0xb8c27d867d0f2e 0x15e25e81db05de 0x11cc41680050061))) (q (q (w 0x15d407185190a72 0x138427180db065e 0x17c4360867106aa 0x19ac26185f70d2a) (w 0x151c26d8020800b 0x154c31782bf005e 0x101c07184770a9e 0x1a542f8808508ae)) (q (w 0x11dc00284c30bee 0x55426185f70d2a 0x19ac203862f0046 0x19c2002c08d000e) (w 0x1e33588570eee 0x138407a842300a5 0x16ec38087cf0432 0xf5c35b885710b6))))) (q (q (q (q (w 0x1604f80048043 0x19ac329800d0085 0xa24409402390ae 0xc60ef8004805f) (w 0x49c09183cd0055 0x214360402b800a 0x141c880468087 0x13243418686808f)) (q (w 0x144077805680a7 0x76c17780dd0406 0x764203869501c6 0x1b642b9859d00a3) (w 0x1d0c050804280af 0x1142d640438c9a 0x10ec00580630472 0x9ec00d400b800a))) (q (q (w 0x3c02583cd08e2 0x1f9c0fd814b008e 0xd5c21d839103ee 0x8dc019400f800a) (w 0x52200dc005028a 0x5e4004804701a2 0x34c1c883570876 0x2c00780190106)) (q (w 0xfa005c01b0722 0x7bc08781c50316 0x34401580ab027e 0x5e40048065008e) (w 0xd5c21d839106b2 0x12a401b400f800a 0x63c17c401983de 0xb3404a80c901a2)))) (q (q (q (w 0x2ac092808f0012 0x194023844f06f6 0xd5c21d839102f2 0x2740164009800a) (w 0x1e200dc005079a 0x20c174801900b6 0x90c00b81470f66 0x141ab843b073e)) (q (w 0xc1419284788033 0xe7c121801702d6 0x15200bc00506ae 0x1eb4073402b83aa) (w 0x14c320402d8a16 0x2c00780088067 0x264348043066a 0x19c406680dd0069))) (q (q (w 0x6f42f886d9010a 0x2e32b885b098a 0x284434864d0012 0x4e4024802c8013) (w 0x5040428671019a 0x1d9c33183d307b2 0x98c002400f8daa 0x764086880c805b)) (q (w 0x440498735070a 0x6f433e802d0c42 0x17dc2c1849d0086 0xfac43486d50ece) (w 0x17bc3a186710912 0x113c309864d0986 0x184c019800502f2 0x2140bc80cd089e)))))) (q (q (q (q (q (w 0x284002864d0ca6 0x17c436c8869001e 0x194c26185fb0a06 0x2c007c64d0012) (w 0x1c72005c64d10d2 0x18840be84bb0026 0x68440d829f04b2 0xea432081a5033a)) (q (w 0x13f40b0802b091e 0x6fc017835d01ee 0x3c32b826f0016 0x140c3a1876708f6) (w 0x1b642a7853f0aba 0x17c42fb85ef0bf6 0x21a400486530986 0x127432680430842))) (q (q (w 0x2401d86748013 0x14440640098142 0x3e11886208017 0x101c2fb86950001) (w 0x13043e4800d0716 0x1ec32b86530122 0x19ac119861306b2 0x218c0fc800902aa)) (q (w 0x6004800f000a 0x12006c21d0c81 0x25c004401186b2 0x2241ac81ca8027) (w 0x101c02b402b800a 0x18cc2f885f70bde 0x1304318863902c6 0x4c0158009043a)))) (q (q (q (w 0x3a000c0090002 0x241078001050e 0x6423880168003 0x4e002843d01f2) (w 0x600480010019 0xd6c33584070015 0x16742fb85f10db2 0x8a005c4c10bde)) (q (w 0x7e4043835901aa 0x2c32b4017800a 0x1f1a005c0170c9a 0x1407e82ff0196) (w 0x138c0748100802f 0x193432b86530cea 0x13042f886d90a9e 0x4f421b81af002e))) (q (q (w 0x211c373827910be 0x400580a3028a 0x6004800d000a 0x2400082330c25) (w 0x9c000c009001e 0x2e26d80008013 0xa042ce85bd0041 0x13942f885ef0bf2)) (q (w 0x9433588570982 0x198c0148657093a 0xe9442c4017800a 0x4e002807b0026) (w 0x2400b83a50d85 0x1e3c01140178cc6 0x1b0c13c83a504fe 0x90c0438663002e))))) (q (q (q (q (w 0xa3200bc0050012 0x4e00080170026 0xd7401283db0369 0x13400283590cae) (w 0x4c26085ef0b3a 0x112a009c009002e 0x1421d81fb051e 0x64c138801a802f)) (q (w 0x6600280fd05fe 0x6e0028179089d 0xe9400b84db000d 0x401386630d86) (w 0x1c00c804c800f 0x1b4a00cc001004e 0x3f42d681090efa 0x1433180630472))) (q (q (w 0xe9436180268043 0x4c00086630042 0x1411c80ac8043 0x841ca801b009a) (w 0x16740318019003a 0x4c00784c30bde 0x5b40764019800a 0x19c436082a3025e)) (q (w 0xf0c26d80bd016e 0x17c4239800104a2 0x17ec28185f70d2a 0x19f42c3854507d6) (w 0x6e261866b1072 0x4cc289810302b1 0x3143a6803d057a 0x148a00ec0310cae)))) (q (q (q (w 0x7400d87590082 0x3742b98507002a 0x1abc17785150a32 0x19ac42d8839080e) (w 0x412881f9002e 0x17c435b86d9010e 0x17bc2ce85f70a7e 0x5617886570986)) (q (w 0x5400bc04d0011 0x4c0078621000e 0xe429140078032 0x1b341ed87590502) (w 0x2415f80df0256 0x195c2ce808703f2 0x1adc00c8007002e 0x3c26185f10bde))) (q (q (w 0x8e400240078026 0x5601881dc8027 0x1200bc8470009 0xbfc002401981fa) (w 0x1601480048037 0x6e00d825b002d 0x76000800700f9 0x8a010c707002d)) (q (w 0x400880050036 0x662002c1f9010e 0x4600383db0042 0x444066800f0b85) (w 0x7400c800b000a 0x9e43d38752800b 0x195c00884e5001e 0x4c00483db000a))))))) (q (q (q (w 0x19d436c801e800b 0x3426185f108e6 0x1ffc0008007000a 0x20b2002c0050c82) (w 0x1e00580090d82 0x1b3413c80170749 0x45417880c2801b 0x542bd82e7025a)) (q (w 0x10427d8003041a 0x13c13c83a500d6 0x1e5440786af034e 0xf6c36687750c7a) (w 0xafc006862106c6 0x17c42f785670b3a 0x19c400082510986 0x2400384210016))) (w 0x23400286130466 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h43 h44 h50 h52 h58 h59 h61 h62 h63 h64 h107 h114 h125 h126 h191
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2438096 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z1346 u59 59),Z2484,Z3875⟩,⟨(R (R Z522 u67 67) u107 107),(R u63 (R u32 Z1543 32) 63),(R u63 Z2814 63),(R (R Z522 u67 67) u107 107)⟩,⟨(R u1 Z798 1),Z1846,Z3337,(R u1 Z798 1)⟩,⟨(R u6 Z1074 6),(R (R Z2167 u105 105) u122 122),Z3654,(R u6 Z1074 6)⟩⟩,⟨⟨(R u6 Z262 6),Z1384,Z2594,(R (R Z4046 u62 62) u126 126)⟩,⟨Z579,(R (R u32 Z1610 32) u64 64),(R (R Z2881 u52 52) u64 64),Z579⟩,⟨(R Z866 u2 2),(R u70 Z1944 70),Z3425,(R Z866 u2 2)⟩,⟨(R u7 Z1126 7),Z2268,Z3719,(R u7 Z1126 7)⟩⟩,⟨⟨(R u1 Z382 1),Z1411,Z2682,(R (R Z4075 u62 62) u126 126)⟩,⟨(R u70 Z664 70),(R u50 Z1705 50),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u70 Z664 70)⟩,⟨Z929,(R u71 Z2003 71),Z3514,Z929⟩,⟨(R Z1186 u8 8),Z2342,Z3775,(R Z1186 u8 8)⟩⟩,⟨⟨Z459,(R u32 Z1482 32),(R Z2726 u61 61),Z4144⟩,⟨(R u71 Z721 71),(R u43 Z1754 43),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u71 Z721 71)⟩,⟨Z986,(R u57 Z2074 57),Z3577,Z986⟩,⟨Z1271,(R u63 (R u43 Z2399 43) 63),Z3829,Z1271⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1372 u89 89) u123 123),(R u57 (R u50 Z2493 50) 57),Z4018⟩,⟨(R Z550 u44 44),(R u63 Z1550 63),(R u63 Z2821 63),(R Z550 u44 44)⟩,⟨(R u65 Z821 65),(R Z1876 u5 5),Z3352,(R u65 Z821 65)⟩,⟨(R u70 Z1091 70),(R (R (R u43 Z2193 43) u44 44) u59 59),Z3670,(R u70 Z1091 70)⟩⟩,⟨⟨(R u70 Z278 70),Z1389,(R (R Z2618 u52 52) u59 59),Z4058⟩,⟨Z607,(R u1 Z1653 1),Z2903,Z607⟩,⟨(R (R Z894 u66 66) u114 114),(R u7 Z1968 7),Z3434,(R (R Z894 u66 66) u114 114)⟩,⟨(R u71 Z1144 71),Z2280,Z3733,(R u71 Z1144 71)⟩⟩,⟨⟨(R u65 Z405 65),Z1421,Z2692,Z4086⟩,⟨(R u70 Z676 70),Z1721,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R u70 Z676 70)⟩,⟨Z937,Z2028,Z3545,Z937⟩,⟨(R (R Z1213 u72 72) u96 96),Z2360,Z3782,(R (R Z1213 u72 72) u96 96)⟩⟩,⟨⟨(R Z469 u66 66),Z1487,(R u50 Z2760 50),Z4155⟩,⟨(R u71 Z730 71),Z1775,(R (R (R Z3312 u96 96) u126 126) u127 127),(R u71 Z730 71)⟩,⟨Z1002,Z2117,Z3593,Z1002⟩,⟨(R Z1292 u58 58),(R (R Z2433 u107 107) u127 127),Z3839,(R Z1292 u58 58)⟩⟩⟩,⟨⟨⟨Z161,(R u32 Z1376 32),(R u57 Z2503 57),Z4029⟩,⟨Z554,(R (R Z1582 u96 96) u127 127),Z2833,Z554⟩,⟨Z845,(R u6 Z1915 6),Z3376,Z845⟩,⟨(R u70 Z1099 70),Z2260,Z3707,(R u70 Z1099 70)⟩⟩,⟨⟨(R u71 Z311 71),(R u32 Z1393 32),(R (R Z2642 u113 113) u123 123),Z4063⟩,⟨(R u6 Z638 6),(R u65 Z1673 65),Z2908,(R u6 Z638 6)⟩,⟨Z903,(R u7 Z1977 7),Z3443,Z903⟩,⟨(R u71 Z1155 71),(R Z2302 u61 61),Z3749,(R u71 Z1155 71)⟩⟩,⟨⟨Z431,Z1428,(R Z2696 u114 114),Z4108⟩,⟨(R u7 Z695 7),(R (R Z1743 u66 66) u114 114),(R (R Z3100 u122 122) u123 123),(R u7 Z695 7)⟩,⟨(R Z947 u67 67),Z2042,Z3563,(R Z947 u67 67)⟩,⟨(R u57 Z1225 57),Z2382,Z3789,(R u57 Z1225 57)⟩⟩,⟨⟨(R u43 Z484 43),Z1513,Z2782,(R (R Z4160 u62 62) u126 126)⟩,⟨(R u32 Z751 32),Z1799,Z3318,(R u32 Z751 32)⟩,⟨(R Z1051 u69 69),(R (R Z2140 u44 44) u58 58),Z3619,(R Z1051 u69 69)⟩,⟨(R (R Z1318 u89 89) u122 122),(R (R Z2460 u44 44) u64 64),Z3859,(R (R Z1318 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u32 Z1380 32),(R (R (R u50 Z2562 50) u52 52) u58 58),Z4034⟩,⟨Z569,(R u32 Z1595 32),(R Z2854 u127 127),Z569⟩,⟨Z856,(R u6 Z1923 6),Z3385,Z856⟩,⟨Z1105,Z2264,Z3713,Z1105⟩⟩,⟨⟨(R u1 Z370 1),Z1404,Z2678,Z4071⟩,⟨(R u6 Z650 6),Z1698,(R u57 Z2926 57),(R u6 Z650 6)⟩,⟨Z913,(R u71 Z1993 71),Z3501,Z913⟩,⟨(R u32 Z1168 32),Z2330,Z3760,(R u32 Z1168 32)⟩⟩,⟨⟨Z440,(R Z1454 u61 61),Z2703,Z4132⟩,⟨(R u7 Z704 7),(R u43 Z1748 43),(R u125 (R u121 Z3148 121) 125),(R u7 Z704 7)⟩,⟨(R Z975 u52 52),(R Z2060 u72 72),Z3569,(R Z975 u52 52)⟩,⟨(R u57 Z1234 57),(R u63 Z2392 63),Z3823,(R u57 Z1234 57)⟩⟩,⟨⟨Z501,Z1534,(R (R Z2804 u114 114) u126 126),Z501⟩,⟨Z778,(R (R Z1825 u44 44) u52 52),Z3327,Z778⟩,⟨(R u6 Z1063 6),Z2158,Z3641,(R u6 Z1063 6)⟩,⟨Z1322,Z2474,Z3863,Z1322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z1347 u59 59),Z2485,Z3881⟩,⟨(R (R Z524 u67 67) u107 107),(R u63 (R u32 Z1544 32) 63),(R u63 Z2815 63),(R (R Z524 u67 67) u107 107)⟩,⟨(R u1 Z800 1),Z1850,Z3339,(R u1 Z800 1)⟩,⟨(R u6 Z1076 6),(R (R Z2168 u105 105) u122 122),Z3656,(R u6 Z1076 6)⟩⟩,⟨⟨(R u6 Z263 6),(R u32 Z1386 32),Z2606,Z4048⟩,⟨Z580,(R (R u32 Z1613 32) u64 64),(R (R Z2885 u52 52) u64 64),Z580⟩,⟨Z873,(R u70 Z1949 70),Z3427,Z873⟩,⟨(R u7 Z1127 7),Z2269,Z3721,(R u7 Z1127 7)⟩⟩,⟨⟨(R u1 Z383 1),Z1415,Z2683,Z4082⟩,⟨(R u70 Z667 70),(R u50 Z1707 50),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u70 Z667 70)⟩,⟨Z931,Z2005,Z3515,Z931⟩,⟨Z1196,(R Z2353 u62 62),Z3776,Z1196⟩⟩,⟨⟨Z463,(R u32 Z1483 32),(R Z2749 u113 113),(R (R Z4145 u62 62) u126 126)⟩,⟨(R u71 Z723 71),(R u43 Z1760 43),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u71 Z723 71)⟩,⟨Z992,(R u57 (R u43 Z2076 43) 57),Z3578,Z992⟩,⟨Z1274,(R u63 (R u43 Z2401 43) 63),Z3830,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1373 u123 123),(R u57 (R u50 Z2496 50) 57),Z4023⟩,⟨(R Z551 u44 44),(R u63 Z1552 63),(R u63 Z2823 63),(R Z551 u44 44)⟩,⟨(R u65 Z824 65),Z1883,Z3372,(R u65 Z824 65)⟩,⟨(R u70 Z1093 70),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3689,(R u70 Z1093 70)⟩⟩,⟨⟨(R u70 Z279 70),Z1390,Z2627,Z4059⟩,⟨Z610,(R u1 Z1656 1),Z2904,Z610⟩,⟨(R (R Z896 u66 66) u114 114),(R u7 Z1973 7),Z3436,(R (R Z896 u66 66) u114 114)⟩,⟨(R u71 Z1146 71),(R Z2297 u61 61),Z3735,(R u71 Z1146 71)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z1423 u96 96),Z2693,Z4087⟩,⟨(R u70 Z679 70),Z1724,Z3095,(R u70 Z679 70)⟩,⟨Z939,(R Z2033 u8 8),Z3546,Z939⟩,⟨(R (R Z1215 u72 72) u96 96),Z2362,Z3783,(R (R Z1215 u72 72) u96 96)⟩⟩,⟨⟨Z474,(R u32 Z1492 32),(R u50 Z2765 50),(R (R Z4156 u62 62) u126 126)⟩,⟨(R u71 Z732 71),Z1778,(R (R (R Z3313 u96 96) u126 126) u127 127),(R u71 Z732 71)⟩,⟨Z1003,Z2126,Z3613,Z1003⟩,⟨(R Z1293 u58 58),Z2435,Z3840,(R Z1293 u58 58)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z1377,(R u50 Z2548 50),(R (R Z4030 u62 62) u126 126)⟩,⟨Z556,(R (R Z1583 u96 96) u127 127),Z2838,Z556⟩,⟨Z847,(R u6 Z1918 6),Z3380,Z847⟩,⟨(R u70 Z1100 70),Z2261,Z3708,(R u70 Z1100 70)⟩⟩,⟨⟨(R u71 Z312 71),(R u32 Z1394 32),(R Z2643 u113 113),Z4066⟩,⟨(R u6 Z642 6),(R u65 Z1679 65),Z2909,(R u6 Z642 6)⟩,⟨Z905,(R u7 Z1978 7),Z3445,Z905⟩,⟨(R u71 Z1156 71),(R u125 Z2316 125),Z3756,(R u71 Z1156 71)⟩⟩,⟨⟨Z433,(R Z1450 u61 61),(R Z2697 u114 114),(R (R Z4111 u62 62) u126 126)⟩,⟨(R u7 Z700 7),(R (R Z1744 u66 66) u114 114),(R (R Z3101 u122 122) u123 123),(R u7 Z700 7)⟩,⟨(R Z948 u67 67),Z2043,Z3564,(R Z948 u67 67)⟩,⟨(R u57 Z1226 57),(R u63 Z2385 63),Z3792,(R u57 Z1226 57)⟩⟩,⟨⟨(R u43 Z490 43),(R (R Z1529 u96 96) u126 126),Z2783,Z4162⟩,⟨(R u32 Z755 32),Z1803,Z3319,(R u32 Z755 32)⟩,⟨(R Z1055 u69 69),(R (R Z2141 u44 44) u58 58),Z3620,(R Z1055 u69 69)⟩,⟨(R (R Z1319 u89 89) u122 122),Z2467,Z3860,(R (R Z1319 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u32 Z1381 32),(R (R (R u50 Z2563 50) u52 52) u58 58),Z4039⟩,⟨Z575,(R u32 Z1601 32),(R Z2856 u127 127),Z575⟩,⟨(R u50 Z858 50),(R u6 Z1924 6),Z3386,(R u50 Z858 50)⟩,⟨(R u7 Z1113 7),Z2265,Z3715,(R u7 Z1113 7)⟩⟩,⟨⟨(R u1 Z373 1),Z1405,Z2679,Z4072⟩,⟨(R u6 Z651 6),(R u50 Z1699 50),(R u57 Z2927 57),(R u6 Z651 6)⟩,⟨(R Z919 u3 3),(R u71 Z1997 71),Z3509,(R Z919 u3 3)⟩,⟨(R u32 Z1172 32),Z2334,Z3761,(R u32 Z1172 32)⟩⟩,⟨⟨Z450,(R u125 Z1458 125),Z2704,(R (R Z4138 u62 62) u126 126)⟩,⟨(R u7 Z706 7),Z1749,(R u125 (R u121 Z3149 121) 125),(R u7 Z706 7)⟩,⟨(R Z976 u52 52),(R u57 (R u43 Z2067 43) 57),Z3570,(R Z976 u52 52)⟩,⟨(R u57 Z1235 57),(R u63 (R u43 Z2394 43) 63),Z3824,(R u57 Z1235 57)⟩⟩,⟨⟨Z503,(R u32 Z1535 32),Z2806,Z503⟩,⟨(R (R Z786 u72 72) u96 96),Z1828,Z3328,(R (R Z786 u72 72) u96 96)⟩,⟨(R u6 Z1069 6),(R (R Z2164 u105 105) u122 122),Z3651,(R u6 Z1069 6)⟩,⟨Z1334,Z2477,Z3864,Z1334⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z1370 u89 89) u123 123),Z2487,Z4016⟩,⟨(R (R Z526 u67 67) u107 107),(R u63 Z1547 63),(R u63 Z2817 63),(R (R Z526 u67 67) u107 107)⟩,⟨(R u1 Z804 1),Z1851,Z3341,(R u1 Z804 1)⟩,⟨(R u6 Z1077 6),(R u43 Z2181 43),Z3658,(R u6 Z1077 6)⟩⟩,⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u32 Z1387 32),(R (R Z2615 u52 52) u59 59),Z4049⟩,⟨(R Z601 u5 5),(R u1 Z1644 1),Z2896,(R Z601 u5 5)⟩,⟨Z876,(R u70 Z1950 70),Z3432,Z876⟩,⟨(R u7 Z1129 7),(R Z2273 u107 107),Z3722,(R u7 Z1129 7)⟩⟩,⟨⟨(R u65 Z396 65),Z1416,Z2690,Z4084⟩,⟨(R u70 Z670 70),(R u50 Z1710 50),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u70 Z670 70)⟩,⟨Z933,Z2011,Z3519,Z933⟩,⟨Z1202,(R Z2355 u62 62),Z3778,Z1202⟩⟩,⟨⟨Z466,(R u32 Z1484 32),(R u50 Z2754 50),Z4153⟩,⟨(R u71 Z726 71),(R u43 Z1763 43),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u71 Z726 71)⟩,⟨Z998,(R u57 (R u43 Z2078 43) 57),Z3579,Z998⟩,⟨Z1277,Z2410,Z3833,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1374 u89 89) u123 123),(R u57 (R u50 Z2497 50) 57),Z4027⟩,⟨(R Z552 u44 44),(R u63 Z1553 63),(R u63 Z2824 63),(R Z552 u44 44)⟩,⟨(R u65 Z830 65),(R Z1901 u69 69),Z3373,(R u65 Z830 65)⟩,⟨(R u70 Z1095 70),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3690,(R u70 Z1095 70)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1391,Z2630,Z4060⟩,⟨Z619,Z1661,Z2906,Z619⟩,⟨Z898,(R u7 Z1974 7),Z3437,Z898⟩,⟨(R u71 Z1148 71),(R Z2299 u61 61),Z3743,(R u71 Z1148 71)⟩⟩,⟨⟨Z421,(R Z1426 u96 96),(R Z2694 u114 114),(R (R Z4088 u62 62) u126 126)⟩,⟨Z686,Z1730,Z3096,Z686⟩,⟨Z942,(R Z2034 u8 8),Z3555,Z942⟩,⟨(R u57 Z1220 57),Z2366,Z3784,(R u57 Z1220 57)⟩⟩,⟨⟨(R u43 Z478 43),(R u32 Z1493 32),(R u50 Z2766 50),Z4158⟩,⟨Z735,Z1784,(R (R (R Z3314 u96 96) u126 126) u127 127),Z735⟩,⟨(R Z1025 u5 5),Z2135,Z3615,(R Z1025 u5 5)⟩,⟨(R Z1295 u58 58),(R (R Z2456 u44 44) u64 64),Z3854,(R Z1295 u58 58)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z1378,(R u50 Z2551 50),Z4032⟩,⟨Z557,(R (R Z1584 u96 96) u127 127),Z2839,Z557⟩,⟨(R u50 Z849 50),(R u6 Z1920 6),Z3382,(R u50 Z849 50)⟩,⟨(R u70 Z1102 70),Z2262,Z3710,(R u70 Z1102 70)⟩⟩,⟨⟨(R u71 Z313 71),Z1395,(R (R Z2644 u113 113) u123 123),Z4068⟩,⟨(R u6 Z644 6),Z1693,Z2910,(R u6 Z644 6)⟩,⟨Z907,(R u71 Z1988 71),Z3446,Z907⟩,⟨Z1158,(R Z2324 u105 105),Z3758,Z1158⟩⟩,⟨⟨Z434,(R Z1451 u61 61),(R Z2699 u114 114),Z4114⟩,⟨(R u7 Z701 7),(R (R Z1745 u66 66) u114 114),(R (R Z3102 u122 122) u123 123),(R u7 Z701 7)⟩,⟨Z951,Z2051,Z3566,Z951⟩,⟨(R u57 Z1229 57),(R u63 (R u43 Z2388 43) 63),Z3803,(R u57 Z1229 57)⟩⟩,⟨⟨(R u43 Z493 43),(R (R Z1530 u96 96) u126 126),(R (R Z2800 u114 114) u126 126),(R (R Z4163 u62 62) u126 126)⟩,⟨(R u32 Z758 32),(R (R Z1823 u44 44) u52 52),Z3320,(R u32 Z758 32)⟩,⟨(R Z1056 u69 69),(R (R Z2143 u44 44) u58 58),Z3627,(R Z1056 u69 69)⟩,⟨(R (R Z1320 u89 89) u122 122),Z2469,Z3861,(R (R Z1320 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u32 Z1382 32),(R (R (R u50 Z2565 50) u52 52) u58 58),Z4040⟩,⟨Z577,(R u32 Z1608 32),Z2859,Z577⟩,⟨(R u50 Z860 50),(R u6 Z1925 6),Z3388,(R u50 Z860 50)⟩,⟨(R u7 Z1120 7),Z2266,Z3716,(R u7 Z1120 7)⟩⟩,⟨⟨(R u1 Z376 1),Z1409,Z2680,Z4073⟩,⟨(R u6 Z653 6),(R u50 Z1701 50),(R u57 Z2928 57),(R u6 Z653 6)⟩,⟨Z926,(R u71 Z2000 71),Z3510,Z926⟩,⟨(R u32 Z1178 32),Z2336,Z3762,(R u32 Z1178 32)⟩⟩,⟨⟨Z454,(R Z1475 u89 89),(R Z2721 u61 61),Z4141⟩,⟨(R u71 Z714 71),(R u43 Z1751 43),(R u125 (R u121 Z3150 121) 125),(R u71 Z714 71)⟩,⟨(R Z977 u52 52),(R u57 Z2070 57),Z3572,(R Z977 u52 52)⟩,⟨Z1237,(R u63 Z2396 63),Z3827,Z1237⟩⟩,⟨⟨Z506,(R u63 (R u32 Z1538 32) 63),(R u63 Z2808 63),Z506⟩,⟨(R (R Z789 u72 72) u96 96),Z1837,Z3331,(R (R Z789 u72 72) u96 96)⟩,⟨(R u6 Z1071 6),(R Z2165 u105 105),Z3652,(R u6 Z1071 6)⟩,⟨(R Z1344 u59 59),Z2482,Z3866,(R Z1344 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z1371 u89 89) u123 123),(R u57 (R u50 Z2490 50) 57),Z4017⟩,⟨Z527,(R u63 Z1549 63),(R u63 Z2820 63),Z527⟩,⟨(R u1 Z806 1),(R Z1874 u5 5),Z3351,(R u1 Z806 1)⟩,⟨(R u70 Z1089 70),(R (R (R u43 Z2191 43) u44 44) u59 59),Z3663,(R u70 Z1089 70)⟩⟩,⟨⟨(R u70 Z277 70),(R u32 Z1388 32),(R (R Z2616 u52 52) u59 59),Z4052⟩,⟨(R Z602 u5 5),(R u1 Z1647 1),Z2902,(R Z602 u5 5)⟩,⟨Z882,(R u7 Z1967 7),Z3433,Z882⟩,⟨(R u7 Z1130 7),Z2276,Z3724,(R u7 Z1130 7)⟩⟩,⟨⟨(R u65 Z399 65),Z1417,Z2691,Z4085⟩,⟨(R u70 Z674 70),(R Z1715 u2 2),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R u70 Z674 70)⟩,⟨Z935,Z2016,Z3524,Z935⟩,⟨(R (R Z1210 u72 72) u96 96),Z2356,Z3780,(R (R Z1210 u72 72) u96 96)⟩⟩,⟨⟨(R Z468 u66 66),Z1486,(R u50 Z2759 50),Z4154⟩,⟨(R u71 Z729 71),(R Z1769 u3 3),Z3307,(R u71 Z729 71)⟩,⟨Z1001,(R u57 (R u43 Z2080 43) 57),Z3591,Z1001⟩,⟨(R Z1291 u58 58),Z2412,Z3835,(R Z1291 u58 58)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1375,(R u57 Z2499 57),Z4028⟩,⟨(R Z553 u44 44),Z1572,Z2829,(R Z553 u44 44)⟩,⟨(R (R Z840 u89 89) u113 113),(R u6 Z1912 6),Z3375,(R (R Z840 u89 89) u113 113)⟩,⟨(R u70 Z1097 70),(R (R u43 Z2196 43) u59 59),Z3696,(R u70 Z1097 70)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u32 Z1392 32),(R (R Z2641 u113 113) u123 123),(R (R Z4061 u62 62) u126 126)⟩,⟨(R Z627 u69 69),(R u65 Z1670 65),Z2907,(R Z627 u69 69)⟩,⟨Z902,(R u7 Z1976 7),Z3439,Z902⟩,⟨(R u71 Z1153 71),(R Z2301 u61 61),Z3746,(R u71 Z1153 71)⟩⟩,⟨⟨Z425,(R Z1427 u96 96),(R Z2695 u114 114),Z4105⟩,⟨(R u7 Z694 7),(R (R Z1742 u66 66) u114 114),(R (R Z3099 u122 122) u123 123),(R u7 Z694 7)⟩,⟨(R Z945 u67 67),(R Z2035 u8 8),Z3557,(R Z945 u67 67)⟩,⟨(R u57 Z1223 57),Z2368,Z3786,(R u57 Z1223 57)⟩⟩,⟨⟨(R u43 Z481 43),Z1512,(R Z2777 u62 62),Z4159⟩,⟨(R u32 Z745 32),(R (R Z1794 u67 67) u107 107),Z3317,(R u32 Z745 32)⟩,⟨(R Z1027 u5 5),(R (R Z2138 u44 44) u58 58),Z3616,(R Z1027 u5 5)⟩,⟨(R (R Z1317 u89 89) u122 122),(R (R Z2458 u44 44) u64 64),Z3858,(R (R Z1317 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨Z187,Z1379,(R u50 Z2560 50),Z4033⟩,⟨Z565,(R u32 Z1589 32),(R Z2853 u127 127),Z565⟩,⟨(R u50 Z854 50),(R u6 Z1921 6),Z3384,(R u50 Z854 50)⟩,⟨(R u70 Z1103 70),Z2263,Z3712,(R u70 Z1103 70)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1403,(R (R Z2646 u113 113) u123 123),Z4069⟩,⟨(R u6 Z648 6),(R u50 Z1696 50),Z2911,(R u6 Z648 6)⟩,⟨Z911,(R u71 Z1991 71),Z3491,Z911⟩,⟨Z1163,Z2329,Z3759,Z1163⟩⟩,⟨⟨Z437,(R Z1452 u61 61),Z2700,(R (R Z4121 u62 62) u126 126)⟩,⟨(R u7 Z703 7),Z1746,(R Z3103 u123 123),(R u7 Z703 7)⟩,⟨(R Z973 u52 52),Z2054,Z3568,(R Z973 u52 52)⟩,⟨(R u57 Z1232 57),(R u63 Z2390 63),Z3817,(R u57 Z1232 57)⟩⟩,⟨⟨(R Z495 u3 3),(R (R Z1531 u96 96) u126 126),(R (R Z2801 u114 114) u126 126),(R (R Z4165 u62 62) u126 126)⟩,⟨Z772,(R (R Z1824 u44 44) u52 52),Z3321,Z772⟩,⟨(R u6 Z1060 6),Z2156,Z3635,(R u6 Z1060 6)⟩,⟨(R Z1321 u122 122),Z2473,Z3862,(R Z1321 u122 122)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),Z1383,(R (R (R u50 Z2567 50) u52 52) u58 58),Z4043⟩,⟨Z578,(R (R u32 Z1609 32) u64 64),(R (R Z2880 u52 52) u64 64),Z578⟩,⟨(R u50 Z863 50),(R u70 Z1938 70),Z3390,(R u50 Z863 50)⟩,⟨(R u7 Z1124 7),Z2267,Z3718,(R u7 Z1124 7)⟩⟩,⟨⟨(R u1 Z379 1),Z1410,Z2681,Z4074⟩,⟨(R u70 Z661 70),Z1704,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u70 Z661 70)⟩,⟨Z928,(R u71 Z2002 71),Z3512,Z928⟩,⟨(R u32 Z1181 32),Z2340,Z3763,(R u32 Z1181 32)⟩⟩,⟨⟨Z457,Z1481,(R Z2722 u61 61),Z4143⟩,⟨(R u71 Z717 71),Z1752,(R (R (R u125 Z3155 125) u126 126) u127 127),(R u71 Z717 71)⟩,⟨Z985,(R u57 Z2072 57),Z3574,Z985⟩,⟨Z1269,(R u63 Z2398 63),Z3828,Z1269⟩⟩,⟨⟨Z512,(R u63 (R u32 Z1541 32) 63),(R u63 Z2811 63),Z512⟩,⟨(R u1 Z795 1),Z1839,Z3335,(R u1 Z795 1)⟩,⟨(R u6 Z1073 6),(R (R Z2166 u105 105) u122 122),Z3653,(R u6 Z1073 6)⟩,⟨(R Z1345 u59 59),Z2483,Z3868,(R Z1345 u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
