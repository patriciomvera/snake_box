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
private def s2472306 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 136355146301546) (lf 548869) (lf 548869)) (lf 12819243183) (lf 136903762026697) (lf 3244331)) (node (lf 1433735) (lf 3557105689) (lf 1585320401457250336) (lf 3211631)) (node (lf 972861642219094152) (lf 5704884293) (lf 7315742797) (lf 1187975)) (node (lf 3020234789) (lf 6376005711) (lf 1925339) (lf 98967321215016))) (node (node (lf 172037) (lf 797232803100295312) (lf 14967070923) (lf 3342663)) (node (lf 1812111379) (lf 4094124077) (lf 6913024035) (lf 3375481)) (node (lf 85837127663781805736280084) (lf 127007083520195) (lf 7584211051) (lf 14630838362)) (node (lf 100617059377319) (lf 8781650092566125297862) (lf 17249009888) (lf 123157382692916))) (node (node (lf 79790579942186610048679940) (lf 33538661834773) (lf 123709890977949) (lf 3473749)) (node (lf 46732801122323) (lf 516151) (lf 130857454854310) (lf 57349)) (node (lf 6375858207) (lf 7969930299079227113608) (lf 1080995317913600174) (lf 12214255633)) (node (lf 128104447385737) (lf 6107603027) (lf 3211529) (lf 119859250413626))) (node (node (lf 1417373) (lf 12752183462) (lf 778331) (lf 3490145)) (node (lf 3691192343) (lf 499745) (lf 1080992019110232232) (lf 13422862408)) (node (lf 87046200935750735069642768) (lf 7315497035) (lf 9445818464107210014928) (lf 16107044881)) (node (lf 11879686315) (lf 121510599237781) (lf 3211543) (lf 128657088397396)))) (node (node (node (lf 1204357) (lf 16040452267) (lf 123709622395033) (lf 3424565)) (node (lf 1695919) (lf 991273) (lf 141302345474209) (lf 3375473)) (node (lf 50029725442067) (lf 918844288368394372) (lf 7584194637) (lf 11275395112)) (node (lf 99517145063587) (lf 7449731147) (lf 25502253148) (lf 116559507521576))) (node (node (lf 1220741) (lf 3959857203) (lf 6510321755) (lf 3457353)) (node (lf 3422740499) (lf 499741) (lf 195720318304324) (lf 3473785)) (node (lf 10805813397) (lf 1035941177349128326) (lf 7449960551) (lf 15436144742)) (node (lf 127005338427555) (lf 53331750395977) (lf 3195139) (lf 136351522422836))) (node (node (lf 7379454313395251101828) (lf 11363464594523139899412) (lf 123709890928797) (lf 3408215)) (node (lf 83417800140907063963435012) (lf 4228341807) (lf 136905372803303) (lf 1187973)) (node (lf 14966595743) (lf 8560262142083443753096) (lf 1657386792662171728) (lf 13422362641)) (node (lf 1044931881915941000) (lf 6107586627) (lf 3244301) (lf 131953878499386))) (node (node (lf 253969) (lf 104465886920854) (lf 778271) (lf 3424613)) (node (lf 100615985504407) (lf 5033746499) (lf 61030211084331) (lf 14630821978)) (node (lf 1008894837821505680) (lf 6241755205) (lf 9445818463007429755056) (lf 92369177608216)) (node (lf 12685025453) (lf 990910679573102740) (lf 3195163) (lf 126458467762266)))) (node (node (node (lf 1335431) (lf 8781505959783715651750) (lf 1117015867454455960) (lf 3522875)) (node (lf 270353) (lf 11584834534455804051498) (lf 9445746397716005126304) (lf 3482023)) (node (lf 837756402579759250) (lf 1630279) (lf 132507057873101) (lf 12214919222)) (node (lf 810742502000967812) (lf 14027448523) (lf 208914457788476) (lf 128654135607336))) (node (node (lf 188423) (lf 3691405347) (lf 53332555767885) (lf 3342667)) (node (lf 10134659219) (lf 103916399665309) (lf 195720318058532) (lf 3375485)) (node (lf 14832607389) (lf 1477220814650114056) (lf 7449927727) (lf 16643981319)) (node (lf 8486285992611741450374) (lf 101553901283135817486237712) (lf 3350935) (lf 119858981978166))) (node (node (lf 368669) (lf 12148048020) (lf 1826911) (lf 3359067)) (node (lf 117108525670547) (lf 105015844192430) (lf 136904835915945) (lf 11275378728)) (node (lf 14966579351) (lf 12175328519692063703115) (lf 1657386792527724592) (lf 14630469649)) (node (lf 1053944579064422562) (lf 46734814781461) (lf 3162383) (lf 123158724870216))) (node (node (lf 647175) (lf 450601) (lf 123160269373598) (lf 3408231)) (node (lf 1253401) (lf 13624729795) (lf 1071986469458493610) (lf 15436128358)) (node (lf 3422904355) (lf 13758980293) (lf 2039929) (lf 109961363914776)) (node (lf 8707709976289488486564) (lf 6376022087) (lf 3178785) (lf 126458870415456)))) (node (node (node (lf 1597603) (lf 7583703085) (lf 12765570287955625001034) (lf 3547567)) (node (lf 1319057) (lf 1548349) (lf 876643) (lf 3424627)) (node (lf 4093911069) (lf 6912811079) (lf 130307833036972) (lf 13422878792)) (node (lf 56628540153895) (lf 16040714443) (lf 901182) (lf 102266661453876))) (node (node (lf 1237127) (lf 4094074931) (lf 6241820749) (lf 3342673)) (node (lf 1220629) (lf 103916332482716) (lf 1612345298024710182) (lf 3473789)) (node (lf 2080595991) (lf 128107132035269) (lf 132507192058031) (lf 11274616849)) (node (lf 3288670245) (lf 132506252353737) (lf 3514795) (lf 131953610063926))) (node (node (lf 1417361) (lf 4228309031) (lf 794719) (lf 3318163)) (node (lf 117110136348821) (lf 516157) (lf 132506789159081) (lf 12214902838)) (node (lf 2214830105) (lf 1053955576194228418) (lf 132507057856689) (lf 15435874321)) (node (lf 7315234859) (lf 1531270608053633044) (lf 3293455) (lf 136352864600136))) (node (node (lf 1302673) (lf 8120623129) (lf 53332690051153) (lf 3359083)) (node (lf 119307280507029) (lf 5704818755) (lf 62129722712141) (lf 16643981317)) (node (lf 93469629776035) (lf 14832738501) (lf 17181909224) (lf 126454038577176)) (node (lf 4228243495) (lf 188022797156374) (lf 3227943) (lf 128658296356966))))) (node (node (node (node (node (lf 286739) (lf 136355548954736) (lf 286739) (lf 286739)) (lf 16040468655) (lf 119311307448473) (lf 3309867)) (node (lf 1695879) (lf 8120606761) (lf 1585320401323032608) (lf 3285391)) (node (lf 972865490711134344) (lf 117111478853827) (lf 7315742765) (lf 10200743943)) (node (lf 3557105701) (lf 7449747535) (lf 1925307) (lf 100066832859176))) (node (node (lf 303109) (lf 1080961229026328720) (lf 999920078253801626) (lf 3375433)) (node (lf 3422724115) (lf 4094124061) (lf 7315677253) (lf 3408249)) (node (lf 10805813403) (lf 127007486189767) (lf 7584211047) (lf 15033171975)) (node (lf 127005338443943) (lf 1712209) (lf 17248944352) (lf 126455917625396))) (node (node (lf 110512261243017) (lf 29140480991253) (lf 121510733455565) (lf 3490133)) (node (lf 46731190542357) (lf 516143) (lf 1071984270166769830) (lf 1105925)) (node (lf 10805829787) (lf 8560226109437932765320) (lf 1076488969238724782) (lf 12215001142)) (node (lf 792726454291169416) (lf 745555) (lf 3227913) (lf 123157785346106))) (node (node (lf 1679517) (lf 12752183446) (lf 6376087631) (lf 3514795)) (node (lf 84022336846697872777953286) (lf 1441185969645944864) (lf 1117020816129196200) (lf 14227767301)) (node (lf 123705863954585) (lf 5436448837) (lf 8892402629997261095088) (lf 16107315312)) (node (lf 11611234469) (lf 119311307415701) (lf 3227927) (lf 131955623329876)))) (node (node (node (lf 1335429) (lf 12819226791) (lf 136904298930329) (lf 3359035)) (node (lf 927837191354318982) (lf 991257) (lf 9445746397716005191888) (lf 3408241)) (node (lf 10404224882845128286226) (lf 954873085387358340) (lf 7584194605) (lf 12080021511)) (node (lf 99517413499043) (lf 6375989319) (lf 25502253116) (lf 119858042454056))) (node (node (lf 1351813) (lf 3557187619) (lf 6241869909) (lf 3490121)) (node (lf 5570224147) (lf 4094074925) (lf 195720318304292) (lf 3506553)) (node (lf 12684894365) (lf 1646665) (lf 7449960527) (lf 15704342535)) (node (lf 127005875298467) (lf 62127843418185) (lf 3219847) (lf 102266795671606))) (node (node (lf 237585) (lf 103915996881045) (lf 1008927827197264028) (lf 3424599)) (node (lf 83418980732527781374738436) (lf 4228341791) (lf 132506789404873) (lf 10200743941)) (node (lf 10671579287) (lf 1663051) (lf 1657386792662171696) (lf 13422960712)) (node (lf 1400875) (lf 6107586579) (lf 3260685) (lf 136351925076026))) (node (node (lf 385041) (lf 450613) (lf 123710025195727) (lf 3457381)) (node (lf 100615985488019) (lf 97322144410151951708749891) (lf 59930565173291) (lf 15033171973)) (node (lf 2885984291) (lf 7315497029) (lf 811091) (lf 98966247473176)) (node (lf 12684992677) (lf 120960776315028) (lf 3244315) (lf 128657491050586)))) (node (node (node (lf 1597575) (lf 3288719401) (lf 1794139) (lf 3350935)) (node (lf 401425) (lf 11584834534455804051482) (lf 9445746397715736690848) (lf 3506545)) (node (lf 2214830107) (lf 4899528771) (lf 132507057873069) (lf 12482723847)) (node (lf 1368103) (lf 14027448519) (lf 208914457788476) (lf 131952670539816))) (node (node (lf 319495) (lf 3959840803) (lf 6510321749) (lf 3178833)) (node (lf 10403094675) (lf 851282596235411612) (lf 1892455) (lf 3391869)) (node (lf 2214846491) (lf 1477224663142154248) (lf 110620845065368920025317422) (lf 16644104312)) (node (lf 8486322021408760414342) (lf 101553901350691461298487312) (lf 3416479) (lf 123157516910646))) (node (node (lf 630813) (lf 103366241058964) (lf 6510338139) (lf 3391835)) (node (lf 117110136283283) (lf 105015844192414) (lf 128108608430249) (lf 12080021509)) (node (lf 14966841503) (lf 120410282221763) (lf 141303419363561) (lf 14630920282)) (node (lf 1417261) (lf 51132995510293) (lf 3211535) (lf 126457259802696))) (node (node (lf 385055) (lf 450585) (lf 123160269275294) (lf 3424615)) (node (lf 18143619768341) (lf 111063963566275) (lf 1941613) (lf 15704342533)) (node (lf 6644129827) (lf 15906480331) (lf 3080313) (lf 116558433779736)) (node (lf 4228259887) (lf 188022797254726) (lf 3211553) (lf 128657893703776)))) (node (node (node (lf 873787397950718084) (lf 7583703081) (lf 12765570287955625000986) (lf 3359043)) (node (lf 1450129) (lf 499771) (lf 811075) (lf 3473779)) (node (lf 4093878293) (lf 6912794691) (lf 131957301805228) (lf 14227767303)) (node (lf 88858040197222780681601030) (lf 14966972615) (lf 770110) (lf 109963242962996))) (node (node (lf 1368199) (lf 3557187621) (lf 6241820701) (lf 3375445)) (node (lf 15944596496403) (lf 1564735) (lf 1612349146650951718) (lf 3506557)) (node (lf 4228112411) (lf 128107668906181) (lf 131407411994799) (lf 11275477032)) (node (lf 10920688686960707141640) (lf 8265082710607389065360) (lf 3547567) (lf 136351656640566))) (node (node (lf 1679505) (lf 3691307031) (lf 6510338079) (lf 3375457)) (node (lf 7822122132367603810436) (lf 4228358193) (lf 136904835670185) (lf 12482723845)) (node (lf 53328528777241) (lf 1679437) (lf 141303419314385) (lf 15436226662)) (node (lf 4094009381) (lf 12544200348022960848916) (lf 3326223) (lf 119860995244116))) (node (node (lf 1433745) (lf 434217) (lf 1585320401457348688) (lf 3391851)) (node (lf 720660063086346376) (lf 46734412161093) (lf 893035) (lf 16644087928)) (node (lf 1351717) (lf 15906480325) (lf 17181909208) (lf 128653061865496)) (node (lf 7449468967) (lf 123709622493385) (lf 3408169) (lf 131956831289446))))) (node (node (node (node (lf 548883) (lf 11745452199) (lf 136903762026649) (lf 3375413)) (node (lf 1433759) (lf 8120606745) (lf 141302345490649) (lf 3309935)) (node (lf 972865490711117960) (lf 117111747289283) (lf 925805) (lf 10201653272)) (node (lf 3557138469) (lf 5302214727) (lf 1794235) (lf 102265856147496))) (node (node (lf 565253) (lf 1080961228892078224) (lf 1810525) (lf 3408201)) (node (lf 5570207763) (lf 499765) (lf 7315677221) (lf 3424633)) (node (lf 10537361557) (lf 127007486173379) (lf 7584211023) (lf 15033491552)) (node (lf 127005875314855) (lf 53331750412361) (lf 3162371) (lf 128654940913716))) (node (node (lf 6198790635083801870468) (lf 3557072917) (lf 121510733455517) (lf 3539285)) (node (lf 46732801155093) (lf 516127) (lf 127558852591782) (lf 139269)) (node (lf 10805829783) (lf 8560262138234951729288) (lf 1974385) (lf 12482723857)) (node (lf 1044928033423917192) (lf 680003) (lf 3178765) (lf 126456320278586))) (node (node (lf 1679533) (lf 12282282134) (lf 6376087583) (lf 3375461)) (node (lf 87421443301523) (lf 1597507) (lf 1117024664621220008) (lf 14228168788)) (node (lf 123705863938201) (lf 6241787981) (lf 9445818464107209818288) (lf 16643981329)) (node (lf 12684992683) (lf 121510330671253) (lf 3277079) (lf 136353669906516)))) (node (node (node (lf 1597573) (lf 16040452263) (lf 136903761928345) (lf 3391803)) (node (lf 1187857) (lf 8120508441) (lf 8302034753247350751392) (lf 3441009)) (node (lf 10404368998033204142098) (lf 954875284410613892) (lf 893005) (lf 12080701492)) (node (lf 99517413531813) (lf 7449731143) (lf 25502122044) (lf 123156577386536))) (node (node (lf 1613957) (lf 3557187603) (lf 6241869901) (lf 3162443)) (node (lf 3422773267) (lf 4094074909) (lf 195719646969892) (lf 3187075)) (node (lf 14832378013) (lf 44535120453701) (lf 7449960495) (lf 16107044871)) (node (lf 127005875364007) (lf 62128917192777) (lf 3227907) (lf 109963377180726))) (node (node (lf 368657) (lf 12617949348) (lf 995415378645057692) (lf 3473751)) (node (lf 99516071190675) (lf 105015911309487) (lf 132506789404841) (lf 10201636888)) (node (lf 12819095707) (lf 12175256455500821782594) (lf 13577312605488510795824) (lf 14227767313)) (node (lf 10994736874783114616866) (lf 1744981) (lf 3293453) (lf 116561655005256))) (node (node (lf 647185) (lf 3691421721) (lf 123710025195679) (lf 3506533)) (node (lf 711652314142883974) (lf 13356277955) (lf 13355938164705535475786) (lf 15033475168)) (node (lf 2886000675) (lf 7315628109) (lf 679987) (lf 100065759117336)) (node (lf 15906218149) (lf 118761551593620) (lf 3277083) (lf 131956025983066)))) (node (node (node (lf 1335443) (lf 7583703087) (lf 52233044189259) (lf 3440961)) (node (lf 663569) (lf 11584834534455803985946) (lf 9445746396616225063072) (lf 3359091)) (node (lf 1946378261) (lf 5302198343) (lf 131957302051020) (lf 12483354682)) (node (lf 56627600613411) (lf 14966989007) (lf 7449862207) (lf 136350717116456))) (node (node (lf 581639) (lf 3959840787) (lf 6510321741) (lf 3211601)) (node (lf 10403111059) (lf 103916332548268) (lf 1612349146651181126) (lf 3416479)) (node (lf 4228128799) (lf 1477224663142137864) (lf 132507192090855) (lf 10200743953)) (node (lf 1384489) (lf 114912858317001) (lf 3449251) (lf 126456051843126))) (node (node (lf 9887797121271134814212) (lf 103366241058964) (lf 6510338139) (lf 3490139)) (node (lf 99516339658901) (lf 105015844126878) (lf 136905372803273) (lf 12080685108)) (node (lf 53328528793625) (lf 129206509461699) (lf 141303419347177) (lf 15033171985)) (node (lf 3020251173) (lf 1531274456545771588) (lf 3244303) (lf 128656283091016))) (node (node (lf 647199) (lf 991287) (lf 122610177917086) (lf 3457383)) (node (lf 18143619768329) (lf 1613893) (lf 7584194667) (lf 16107044869)) (node (lf 11208532131) (lf 14027432133) (lf 141303956185305) (lf 119856968712216)) (node (lf 4228243499) (lf 188022797254678) (lf 3277089) (lf 131956428636256)))) (node (node (node (lf 1089541) (lf 132503030849705) (lf 12765561280206010400794) (lf 3457347)) (node (lf 1712273) (lf 33539064504349) (lf 811043) (lf 3506547)) (node (lf 6241361941) (lf 6912860231) (lf 1957999) (lf 14228185172)) (node (lf 100616656707747) (lf 16040714439) (lf 141303956250849) (lf 116560312827956))) (node (node (lf 1630343) (lf 3557187605) (lf 105180088500219139439820828) (lf 3391829)) (node (lf 29138736029715) (lf 4228341815) (lf 131407277777063) (lf 3539325)) (node (lf 6375596059) (lf 128106595131529) (lf 1080995317913796814) (lf 12080021521)) (node (lf 128104447402149) (lf 8855378520966094717072) (lf 3383707) (lf 109963645616186))) (node (node (lf 1286277) (lf 34638307680295) (lf 6510338127) (lf 3408225)) (node (lf 1237015) (lf 4228358177) (lf 1117024664621465800) (lf 12483338298)) (node (lf 6509830173) (lf 5167996997) (lf 141303419314353) (lf 15704342545)) (node (lf 7315234853) (lf 1531274456545656852) (lf 3227925) (lf 123159530176596))) (node (node (lf 1695889) (lf 434201) (lf 1585320401457348640) (lf 3441003)) (node (lf 7969714099905612644488) (lf 5167980613) (lf 7315742797) (lf 139271)) (node (lf 2751766563) (lf 5436465227) (lf 16712007896) (lf 131951596797976)) (node (lf 7449600047) (lf 136904298930389) (lf 3162411) (lf 136354877866086))))) (node (node (node (node (lf 9518817198302440767492) (lf 12819226795) (lf 136904298930377) (lf 3391797)) (node (lf 1695903) (lf 335897) (lf 141302345474265) (lf 3342703)) (node (lf 1269787) (lf 117111747322053) (lf 7584194605) (lf 11274616839)) (node (lf 88253503491431971867082756) (lf 6375989323) (lf 7315628093) (lf 109962437656616))) (node (node (lf 1122437) (lf 3691421747) (lf 53332555817045) (lf 3424585)) (node (lf 1812127763) (lf 499757) (lf 7315431461) (lf 3449251)) (node (lf 12684861595) (lf 927851487757353094) (lf 7584210991) (lf 15435874311)) (node (lf 100617059360931) (lf 62127843434569) (lf 3187075) (lf 131953475846196))) (node (node (lf 7379382255801213173892) (lf 33538661720085) (lf 123709890928845) (lf 3359063)) (node (lf 46732801187861) (lf 4228341815) (lf 130857387475110) (lf 1187845)) (node (lf 12819112095) (lf 8560262142083443769480) (lf 62129856946257) (lf 12483436602)) (node (lf 1044931881915957384) (lf 679955) (lf 3195149) (lf 128655343566906))) (node (node (lf 918828892453732484) (lf 104465886920854) (lf 778319) (lf 3391845)) (node (lf 100615582834835) (lf 5033730115) (lf 1925227) (lf 14630469637)) (node (lf 725166411895472272) (lf 7315529805) (lf 9445818464106941382832) (lf 16644186232)) (node (lf 11879686309) (lf 120960776315076) (lf 3162395) (lf 123159932829786)))) (node (node (node (lf 1204359) (lf 16040583343) (lf 1008925627771322520) (lf 3440955)) (node (lf 139273) (lf 34638710399019) (lf 9445746397716005191840) (lf 3457393)) (node (lf 120407194837147) (lf 954875284611965060) (lf 892973) (lf 12214255623)) (node (lf 774711505958748292) (lf 7449862223) (lf 208914457788476) (lf 126455112319016))) (node (node (lf 73735) (lf 3959873587) (lf 6241869853) (lf 3195211)) (node (lf 5570256915) (lf 103916399665325) (lf 1603340847549022244) (lf 3219847)) (node (lf 12684861589) (lf 1477224663142154308) (lf 7449927759) (lf 16107233392)) (node (lf 6715398561535624495238) (lf 101553310987325458780586000) (lf 3326211) (lf 116560447045686))) (node (node (lf 630801) (lf 12617949332) (lf 1008927826794610844) (lf 3490135)) (node (lf 117108257235091) (lf 105015911309471) (lf 136904835915977) (lf 11274616837)) (node (lf 12819095703) (lf 12175328513094859710530) (lf 1657386792661942320) (lf 14228267092)) (node (lf 1053944578930204834) (lf 51132995624981) (lf 3326221) (lf 119860189937736))) (node (node (lf 385031) (lf 8120623157) (lf 123160269373646) (lf 3359079)) (node (lf 819742003734659206) (lf 13624713411) (lf 13355938164705535475754) (lf 15435874309)) (node (lf 3422871587) (lf 14027432139) (lf 203416228479026) (lf 102264782405656)) (node (lf 15906349229) (lf 120960574849172) (lf 3490077) (lf 136354072559706)))) (node (node (node (lf 1597587) (lf 62125695672361) (lf 51133398278171) (lf 3522881)) (node (lf 1187977) (lf 11584825526706189451290) (lf 843875) (lf 3391859)) (node (lf 6241361947) (lf 56630151028807) (lf 131957302050988) (lf 13422362631)) (node (lf 56628003282983) (lf 13893198023) (lf 901214) (lf 100067638165556))) (node (node (lf 1122439) (lf 1482805) (lf 6510321693) (lf 3260753)) (node (lf 84672462880915) (lf 103916332548252) (lf 1612349146651181094) (lf 3441021)) (node (lf 6375612447) (lf 128106595147973) (lf 132507192058063) (lf 10201735192)) (node (lf 3288670247) (lf 132505178595529) (lf 3482023) (lf 128655075131446))) (node (node (lf 1286289) (lf 1499191) (lf 6510338127) (lf 3277149)) (node (lf 117110136316053) (lf 105015575691422) (lf 136905372803241) (lf 12214255621)) (node (lf 6509830175) (lf 981897982156300482) (lf 132507057856721) (lf 15033573472)) (node (lf 4094009387) (lf 1531274456545771540) (lf 3260687) (lf 131954818023496))) (node (node (lf 9961593105864873607174) (lf 8120623145) (lf 1843297) (lf 3506535)) (node (lf 88520954929301) (lf 4899512387) (lf 7584194667) (lf 16107217008)) (node (lf 11476967587) (lf 14832771277) (lf 140754200363224) (lf 123155503644696)) (node (lf 7449468971) (lf 188021991850006) (lf 3227941) (lf 136354475212896)))) (node (node (node (lf 73733) (lf 132503030833321) (lf 14967087323) (lf 3211591)) (node (lf 1543675923) (lf 4094124085) (lf 7181492323) (lf 3252619)) (node (lf 6241624093) (lf 98531217785703672605851654) (lf 62129856929895) (lf 14630469639)) (node (lf 127004935774371) (lf 16040845519) (lf 17249009904) (lf 119858847760436))) (node (node (lf 40134926082057) (lf 33538661834789) (lf 123709890978005) (lf 3424597)) (node (lf 46730922074131) (lf 516155) (lf 130857454854342) (lf 3383707)) (node (lf 4228112407) (lf 8560262142083443769540) (lf 1080995317913796782) (lf 12080783412)) (node (lf 128104984289445) (lf 696403) (lf 3178761) (lf 116560715481146))) (node (node (lf 1417349) (lf 105015642742935) (lf 6510338079) (lf 3440993)) (node (lf 2080579607) (lf 516129) (lf 1117024664621465768) (lf 13422362629)) (node (lf 6509830169) (lf 6241755211) (lf 132506789224625) (lf 15704662122)) (node (lf 7315365933) (lf 121510599237829) (lf 3277077) (lf 126458065109076))) (node (node (lf 1302663) (lf 991285) (lf 12986944728738600452128) (lf 3162479)) (node (lf 972865490711134356) (lf 5704851525) (lf 7315742765) (lf 1187847)) (node (lf 3557072931) (lf 5436465223) (lf 140754200363224) (lf 136349643374616)) (node (lf 11879702695) (lf 123709622493337) (lf 3195179) (lf 131957099724906))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfb2402c2890f05 0x16d435b480781ae 0x1da405c5891013 0x1abc2e9480d8ba6) (w 0x203e00380770b52 0x162a408c2ff0fa1 0x20562828813854a 0x12d240bc2c70b31)) (q (w 0x1a842b948198cde 0x2076323881b8b7a 0x1542d286ad0b89 0x1a410c007103f) (w 0x147c25b45a58b4a 0x1542d585c69047 0x207a2e9c5d30b8f 0x206240fc007030a))) (q (q (w 0x16f431d48198b7a 0x204640887dc904b 0x19aa412c8250c8d 0x20a625488278b6e) (w 0x19d2415c0b907ad 0x1ad4351482d8d22 0x83c045482f8cce 0x1ac435f86789063)) (q (w 0x126427d84ec8cf3 0x20c61ce88309067 0x16ac2d4849b000d 0x20d61e0856e8b57) (w 0x12b241bc4970955 0x1afc337483985fe 0x20f62ce85769077 0x16e4315483f8992)))) (q (q (q (w 0x165a420c3310c57 0x182a421c3f3071a 0x1a7c2fc460b8b7a 0x211624b84ac8bf3) (w 0x163218bc3170969 0x1a9c34648478852 0x20ec35048498d4a 0x213629185989097)) (q (w 0x18f2427c59d0dea 0x1a4432048518d6a 0x21561ec88538cd6 0x16e43214857895a) (w 0x216e228859a90b3 0x199c25b85b30ce1 0x694132485d8a46 0x218635a86b290bf))) (q (q (w 0xa6c2c648638d46 0x841df83d890cb 0x11842cd4867804a 0x21ae292859690d3) (w 0x17a2436c4590b35 0xe3c2cc45e98d5e 0x136c2be486f8b36 0x179e35685e690e3)) (q (w 0x199a439c5b50d49 0xeb437a48758d6a 0x21e6228859690ef 0x165a303c6b50c0d) (w 0x16e435d43838706 0x197a2dcc6430b1a 0x82c04546438b6a 0x21f60d284c090f7))))) (q (q (q (q (w 0x21fe24b8523096d 0x12e2440c8670dc5 0x1b7c18c8883892e 0x64c0d284db0dde) (w 0x221e24b84b4910b 0x202431f48898a46 0x10cc2dc88669117 0xc6442086768b73)) (q (w 0x136c36f8841910a 0x9940d285790dde 0x9400f82870d9e 0x940118844910b) (w 0x1a8c2d98667108b 0x20e2446c6ef0ae6 0x14bc2cb488f90aa 0x224e28285889123))) (q (q (w 0x225631e86b50cb9 0x98a44bc8450ddd 0xaec43648998576 0x1b7c42086ee9137) (w 0x9400f887109a2 0x226c42786ea9083 0xa1c36781a50dde 0x213e13182650576)) (q (w 0x221244ec29f0525 0x38436b80dd109e 0x1dc2d885da909f 0xe0e1c083828b63) (w 0x162a2edc1a51119 0x223614d88858a0a 0x127c44fc3190969 0x1b3c2ed82649143)))) (q (q (q (w 0x1be407086d7051a 0x225a2edc0dd109e 0x20ec332484f8992 0xb0413186d69147) (w 0x21b437548a58576 0x374452857d0816 0x191a452c5db0d96 0x20941f948a78d7e)) (q (w 0x192e353864a9153 0x21da455c2c10b35 0x11644554877909e 0x22be2028880915b) (w 0x189433588770669 0x18f432085b30b6e 0x102c45786df0dd6 0x51c0b44877881a))) (q (q (w 0x12408181010252 0x1b0c00e859d09aa 0x176c36580dd0d8e 0x133c44b48af8aea) (w 0x22ce45184b89163 0x1b7c24b8319108a 0x1b3c26888710dde 0x22ba12dc25b04e2)) (q (w 0x15d442048af89ae 0x40406b88809083 0x18f433388b10092 0x86c0dd85fb0b66) (w 0x22bc37a88410d9e 0x1b5c13182650326 0x8c00f801d04b6 0x1b2c06e86c70d86)))))) (q (q (q (q (q (w 0x1be445285750bb6 0xa942dc401d8da6 0x101420586e30dd6 0x96e2ed86cb0afa) (w 0x19a42da86b71029 0x135c37786f5108a 0x96c13d86cf09a2 0x21da00ec6f9003a)) (q (w 0x15e42bd8025003e 0x1be400e85db0d96 0x96e1608598803b 0x1a8a2dcc2990b19) (w 0x13ec37945db90a2 0x2106163886c8d87 0x15ca43bc2bb0b35 0x229631485b70d52))) (q (q (w 0x18a2457c51d0b31 0x21cc2b946298d22 0x22d635185729163 0x22e631e88b78b66) (w 0x22e443348bb87b2 0x20bc2b948678dc6 0x22f62b588389173 0x15a245fc323097d)) (q (w 0x16402d809d0a32 0x23061bc830c8ad3 0x230e29c81a90981 0x942462c1a5038d) (w 0x18415a48c782ea 0xdc418642b5856e 0x1ab431642b785de 0x176432c86848c5b)))) (q (q (q (w 0xf52342c0770a66 0x232617f84a910a6 0x1624465c8b70d65 0x233e4058668919b) (w 0x234e17f88d18952 0xf5a46ac2a50b19 0x162246bc6bb10b2 0xc641f948d989f6)) (q (w 0x16962d385a491b7 0x169e18882f50685 0x12a246ec8550951 0x3141eb48df85fe) (w 0x1d0a471c3bf11c3 0x1a92472c1c7034a 0x15cc3b348e79016 0x23ae2e2805491d3))) (q (q (w 0x26c04b84d70391 0x23be294889e91db 0x1d7a478c529096d 0x206c33748f38a52) (w 0x64c47984b71037 0x25c47687670386 0x5ec3af84990136 0x23ce294825a91db)) (q (w 0x26c04b84db0391 0x152440c868891eb 0xff43ab8319075a 0x23d43a582ff0e9e) (w 0x23d60c981c29033 0x1a842de866f096e 0x12a440c87670ae6 0x199c0bd809b012e))))) (q (q (q (q (w 0x23b43b184f50a3e 0x158a40cc75f0932 0x25c0e448ed8a32 0x174c03b48f78136) (w 0x152247cc15d0ba7 0x16a247dc3ad0a42 0xaec13445a98d5e 0x1d0c0d281c291fb)) (q (w 0x5ec04d809704ea 0x12a247fc8190eb6 0x12fa480c49909ea 0x147447649038a3a) (w 0x1d9c26881c891db 0x25c40c875b11fe 0x162a40cc17b0136 0x5ec12688ff8532))) (q (q (w 0x129c0c1873f0d66 0x162a40cc8190e76 0x13ec254490589f6 0x1d7c24c8819120f) (w 0x66425c48198cce 0x242e21985889213 0xcc2486c2991209 0x12a2487c2f70626)) (q (w 0x22dc40c491185fa 0x244e1d68550916f 0x1d6a404c8090cd1 0x135c26887631046) (w 0x25c0e181c90326 0xaec2cc48238136 0x245e22c8596922b 0x202448249198a42)))) (q (q (q (w 0xf6444585909237 0x1d2c1df82ff0866 0x102c206874f0eae 0xa1c39b4591880a) (w 0x2e414c84fb0b22 0x60c39f8251049a 0x22dc3b388230e76 0x5ec40c85b30ce2)) (q (w 0x12ba2c8c75f0932 0x1d3c1df82ff10aa 0x206620383fd0e96 0x12aa411c51d122d) (w 0x1d8a45bc5b50cd2 0x14a425a491d9232 0x16ee2dd8616923f 0x185e46f82ff10a9))) (q (q (w 0x12aa42ac4fb0ebd 0x14842cb49218932 0x249615f85989247 0x6ac26249278a42) (w 0x24ae0d584c69253 0x23be26488ef0eb5 0x1264496c8b90955 0x9e4472492f8ebe)) (q (w 0x1d6a472c09b012e 0x1594264851d113e 0x126404e809b0ad2 0x16c02c85190ebe) (w 0x15a447d87628ad3 0x208c2b149318ebe 0x24c42ba88fb0ec6 0x10cc3a784010e96))))))) (q (q (q (q (q (q (w 0x19bc34586b70b12 0x19a42de85b30b6a 0x26c25586650cce 0x16c02c8519013a) (w 0x12642c888190eae 0xefc1eb46678ebe 0x24bc33387669033 0x199e05c859110aa)) (q (w 0x223a411c8b91071 0x22e624c83bf05fe 0x23bc476c8ed0b2d 0x12ac33285bd0cde) (w 0x1164491876310aa 0x27404d805b00b2 0x1d3c1fe87570932 0x1d2c3af85911172))) (q (q (w 0x1d5c219881890ab 0x22e6200874f080e 0x19ac1f985a7095d 0x19042de85b70c8e) (w 0x25c27d88b90c76 0x16443af8499013a 0x1164200874f077e 0x169e42a84070eae)) (q (w 0x16de04d80971189 0x1d5c2d384d51239 0x169e3af8855080e 0xf5242ac45308f5) (w 0x15a43a548b9877e 0x1094248456989aa 0x14842cb858908a2 0x15a448e87630eae)))) (q (q (q (w 0x16f42da866f0d6e 0x13ec25586650cd2 0x164424c809d0132 0x23b22b4c75f0aea) (w 0x27404d805b00b2 0x1164491876311db 0x93a2b4c75f0ad2 0x19a42da86b7121a)) (q (w 0x1d3c06288390e7e 0x101c1fe87370e96 0x12642b487570816 0x169c33385910ebe) (w 0x169e17f83d48ad3 0xfd22dac21b0a95 0x229c350466781c2 0x1c0408280ec91f7))) (q (q (w 0x243604c809700f2 0x11f248ec15f08f9 0x191e32385bd0cb6 0x24be070815f07ea) (w 0x1a92454c8a91031 0x40c39b46438c86 0x26404b828b1263 0x1e420f84749267)) (q (w 0xc341a1493580fa 0x1c0402d86c90652 0x24de04e809700fa 0x20961f9882507a9) (w 0xefc18c893985fe 0x192435a86969277 0x16f434a856e927b 0x24fe15f859a8d2b))))) (q (q (q (q (w 0x1a9c33949418e8e 0x250e29185968ce7 0x15ca4a2c3ad08f5 0x251e4a286438c86) (w 0x169a4a4c4f30951 0x20da4a5c5b30c7a 0xb7423e494d8306 0x16cc3598892929f)) (q (w 0x254e430865c92a3 0xa944aac47d0b1a 0x248c2c1875e92af 0x256415f874692b3) (w 0x35c08249598b36 0x1a2635f868892b7 0x16224aec50511cd 0x16222d9c5b30d66))) (q (q (w 0x16f633785bd0d62 0x1cdc07380d71219 0x9d414589330e86 0x24ce06e83f4921b) (w 0x164a4afc29f0b19 0x3741fc49618a0a 0x25c202895a92c7 0xd043a549658132)) (q (w 0x1986331866092cf 0x239614688e50e75 0x21b24b4c5290b2d 0x12d24b5c47d05be) (w 0xfcc32686910cea 0x16c225496d8632 0xa2c39b496f80ae 0x11344b9c3ff12e3)))) (q (q (q (w 0x25d64b7805700b6 0x15ca4bbc31907ed 0x175403b497992ba 0x15cc4a586a28bab) (w 0x25ee27a89209297 0x11324bec319110d 0x16c4ba876707fa 0x1cfa4b7c96f00ae)) (q (w 0x176c1ea490d921a 0x1a4434745db8ae6 0x25fe18883f292eb 0x9824c0c5230ec5) (w 0x11844ac49838576 0x1d7a4acc59d0ec6 0x13cc27d85630a6a 0x24324c2c09d0136))) (q (q (w 0x24362ce876704fe 0x24343b1842512f1 0x24d404e80990926 0x25bc02b805b0896) (w 0x24344ac8766921b 0x15c02d844b0926 0x1d4c49a809d0132 0xc0c194444b92de)) (q (w 0x1c0403e83470692 0x1932486c09d012e 0x112c2264959905a 0x19c2225c05700b6) (w 0x141446f444d92a2 0x16043af4951892e 0x261e2c2874692df 0x261a4c4c11908f9)))))) (q (q (q (q (q (w 0x1ad4359844b10ca 0x189a4c5c4250d46 0x16f444446278d4e 0x161416a48898a0a) (w 0x263e290896e931b 0x1a9c33449918ec6 0x16dc2da873a9327 0x1a3c2cc82c10e86)) (q (w 0x162435c86910a42 0x1d7c3b184f7084a 0x1d5c22c88ec932b 0x15a42bb89950b3a) (w 0x1d5c0dc891291db 0x12ac17f874f087e 0x1a44334868f0952 0x162435b86b90d4e))) (q (q (w 0x13d424c844b084a 0x133c39d87630e96 0x1d7c47684d10992 0x6e42c0844a8373) (w 0xf54405863e8373 0x18fa405c2ff0d1f 0x1414405463f8d4e 0x109418c88889017)) (q (w 0x23b60dc875b0ec6 0x1a9c17a86690951 0x162418886b70682 0x1d2c24b85051112) (w 0x121c2ce876311da 0x1d6c04e8097084a 0x135c2b346698372 0x147401f87630e76)))) (q (q (q (w 0x19ac25a833112a2 0x1ad4348866f0c4a 0x18ec31e86410d7e 0x26c24b82ff07aa) (w 0x147c4b7463d813a 0x1d2c18c863c8cd7 0x124c20584070e6e 0x1d3c22783bf0cd2)) (q (w 0x26402b805b084a 0x6e43ad8935013a 0xfdc07a848280af 0x196c311864d0666) (w 0x19bc33a86bf0d22 0xc64335888681eb 0x101439b842501ea 0x112c21f8757075a))) (q (q (w 0x15c200874b0632 0x12d207ac1b90eb6 0x3d42b5866b089a 0x1094200874b0632) (w 0x112c02b81b90eb6 0x1136212889281eb 0x25c188831912cd 0x1acc226444f813a)) (q (w 0x125c25a86710d6a 0x2342226c1b90eb6 0x1414226844f05ea 0x6e43ad80f5092e) (w 0x86c2a840f5884a 0x1d6c33580f4889b 0x243207ac44b0372 0x16f4477463d89aa))))) (q (q (q (q (w 0x14642a184fb0ac6 0x16c24b85810ebe 0x26c03d805900fa 0x18f43a5875b013a) (w 0x112c02b81b9084a 0x15a202bc0f50ec6 0x15e22580570b02 0x179207ac0f31031)) (q (w 0x1dc07185d70d06 0x1714356867e8373 0xe0c0fe80550a66 0x77c28284fb0a1a) (w 0x11f448b886d0232 0x197c2c6858908f6 0x1a9435a86a70d66 0x109422c85730d46))) (q (q (w 0x15c3b3808d0d8e 0x1d8c26589848233 0x1d2c35985890a0a 0x176c35182ff0d6a) (w 0x10fc3a783bf0ae6 0x112c21281190eae 0x4663ad80570ece 0x150e2b7893d07e5)) (q (w 0x15a625a88a30951 0x16f63f784010f9d 0x1a6a2e2c2ef06b1 0x1ab42e846699052) (w 0x125c24c87f88ba3 0xbfc33488348cd7 0x8a411387aa8cd3 0x169e1e085a68ceb)))) (q (q (q (w 0x19fe014802d07d9 0x11ea352c03b10f5 0x1a5c2b746b3865a 0x20a626b85788d2f) (w 0x1f1a41ac4971191 0x4bc06d487b8536 0xb52443c251049a 0x11a42cd488982a6)) (q (w 0x10dc4c4858c9147 0xfe2464c6b70cbe 0x23b618c857311f6 0xb46169808505a1) (w 0xa4a169c1ab04d1 0x982477c22f058e 0x19428b490d834a 0x218434545158a2a))) (q (q (w 0x12da28bc54b0b16 0xf0c3ed44b7892e 0x19be344866e926b 0x1622344c5050a2d) (w 0x141447f493d8852 0x16a62d4800691ff 0x1f6a4b3c8610c91 0x13dc2c5496f8852)) (q (w 0x11841e183f29313 0x15432c85cc932b 0x265e22f859a8b9b 0x266621b82ad0b19) (w 0x19a2e8c5d100ed 0x19ea288c5110a26 0x11843ed45138d6a 0x182635386088cf7)))))))) (q (q (q (q (q (q (q (w 0xd1a4cdc0430209 0xb415b499d8086 0x17161b885c4856f 0x6420c7c02b031d) (w 0xb418741918056 0xc260168308861f 0x6c2186c02d0619 0xec0d941b18076)) (q (w 0x5a604c81688367 0x3ba111c09b0445 0xec0d740ef8072 0x3b601c80ec835f) (w 0x11a418c03d1061 0xdc0224047806e 0x59e04c8166808b 0x882112c09b0449))) (q (q (w 0xa406d42218136 0xef604e83bc81b7 0x1221ddc09d0775 0xb41854037806e) (w 0xc2e01e83268093 0x2302193c03d0651 0x13442db4329805a 0x32601080c89183)) (q (w 0xeca1d8c0950761 0x7c02043b3812a 0x10604a83ae803f 0x66a18fc035063d) (w 0xc4071419b8066 0x61e011818681c7 0x582065c0210195 0x100431e41618122)))) (q (q (q (w 0x15a624b8568875f 0x1a2d6c5ad000d 0x172c02a40078b5e 0x17262e480548b5f) (w 0x1da02ac5cf00a9 0x176403b45cb8bae 0x4862f7812080ef 0xbaa2e7c61b05d5)) (q (w 0x1a6c2b742eb8c3a 0x176634c856e8baf 0xbaa2b7c69d0add 0x198c32742eb8d22) (w 0x186e33186548bdf 0x1842090c6630241 0x1afc32846118c32 0x173e35f85ce8c33))) (q (q (w 0x194a306c6b50c19 0x1ad434b461d8d6a 0x176635385d88c7b 0x17fa2fec6ad0bf9) (w 0x1abc31745ff8d5e 0x170e34f85c28c5f 0x178a2eec69f0bb9 0x1a7c2fb45e38d3e)) (q (w 0x16b634f85ac8bef 0x16ba31bc6830c6d 0x1a0c2e545af8d06 0x1de32c80768b97) (w 0x152003c613000d 0xe400d40558c26 0x20e041801a8073 0x6a01dc03b0035))))) (q (q (q (q (w 0x1fc00d403d807a 0x206040801a80ff 0x6a309c7010035 0x1c5400d464f8e42) (w 0x194e384801a8ca3 0x6a32ac7290035 0x1c3400d46598e0a 0x1a0e38c801a8cc7)) (q (w 0x6a348c7330035 0x1c4400d46978e4a 0x1a6e38e801a8d33 0x22a00dc72f0035) (w 0x44045400f801e 0x4e009808a8023 0x7e047802f003d 0x112023c027008d))) (q (q (w 0x9c01b4045804e 0x22e3648612806f 0x1942309c6e90c9d 0x1b44329464f8dba) (w 0x194e37886548ca3 0x198a32ac6cd0cb1 0x1b8434146598daa 0x1a0e37d86908cc7)) (q (w 0x1a62348c6ed0d2d 0x1b9434d46978db2 0x6e37b801a8d33 0x15f234dc181106d) (w 0x1a7e200869d899e 0x93c353c1eb031d 0x1abe06986ad84a2 0x1ad601e803b098d)))) (q (q (q (w 0x1aba35fc0630221 0x9c43b646af802a 0x9cc3b446c9850e 0xda364c6c90f06) (w 0x5440764037812e 0x20c03f84728d9b 0x11c4043846e8dbb 0xac014825088df)) (q (w 0x1b96042847288e3 0x1ffa374c2c70b35 0x12a2378c50509f6 0x22ac3d547018932) (w 0x1c2633589068e0b 0x1eda28fc51f09d9 0x1c3637487b91246 0x23c2382c93f0e09))) (q (q (w 0x132c25f4711893e 0x6a60d484c68e2b 0x1da238cc4fb0f6d 0x1db213cc27904ee) (w 0x9e613c8783051a 0xd1a38ec0e107f1 0x1f9a390c3950736 0x1e0a392c45908c2)) (q (w 0x1e5a137c78104de 0x9be13782770506 0x9de144827f0f01 0x1f7a394c725127d) (w 0xc041ea472f892e 0x1882478c4310e67 0xd41c2831f000e 0x3c0088612800f)))))) (q (q (q (q (q (w 0x12023a9c7530026 0x15da4cfc0950122 0x268e20089a1899e 0x21b24d2c3ad0665) (w 0x10142bd49a7857e 0x26ae26485789353 0x174a079c0f308f9 0x171a4d6c2cb0592)) (q (w 0x13f6255880d09fa 0xf5a1cec39d0615 0x1f524d7c0c5084e 0x1c424d8c7ff075a) (w 0xea423d49b38332 0x65c0ca880e8753 0x1d6439385d2832b 0x26d6165859a832f))) (q (q (w 0x12b21e5c3cb0b59 0x12fa1e8c56b07a2 0x14b427e49b78a6a 0xfc19a44fd8932) (w 0x4c007803a9373 0x26f61df83f49377 0x12024dfc2ff0961 0xe0c23d49c1865a)) (q (w 0xbfc45e83d49387 0x271624c8800917b 0x250a4e3c2ff07b1 0x14843f949c988b2) (w 0x14a43f949cb8fea 0x273e22c89bc939b 0x1e9a2d5c49d0b55 0x270a4e8c7a50a42)))) (q (q (q (w 0x119c44849c388ba 0xe361c683f293a7 0x2682421c4671085 0x16043f949a1881a) (w 0x275e41685d693ab 0x1e32063c0c70491 0x276615f886d04f6 0xfd24edc13508f9)) (q (w 0x732053c3c7014e 0xe9424044eb89d6 0x277629487fc874b 0x27e04f83c707e9) (w 0x38a4efc8090b15 0x2ae1fc83f30156 0x1a0a1d4c4350751 0x4432849e18022))) (q (q (w 0x10f42d7865693c7 0x4b60968104887b 0x196232bc43312dd 0x1cfc00780130022) (w 0x25be4d387a08e7f 0xa844f2c50f0b15 0xa841b385d293cf 0x16342c4847b1386)) (q (w 0x27a62cd82c90596 0x1a6a4b7c9d912dd 0xb2440649d98a1e 0x269438b49eb8596) (w 0x9824d2c035005e 0xd9423e41a7834e 0x172c2fa49ed8902 0x27be01f83308beb))))) (q (q (q (q (w 0x13e61d584f90a91 0xc224f5c5a913d5 0x174a4f8c2ed066e 0x103434e49f382aa) (w 0x27d61df83f28d3b 0x98a442c29f1109 0x5cc27549f792c6 0x13ae2fa816082e7)) (q (w 0x17d60ae811d08f9 0xc224fcc3c107a9 0x16224fdc2ef06e2 0x3cc4de49fd92a6) (w 0x18fc32586611032 0x18fc07a89bc81e7 0x142c2c540f58c96 0xea447549ff8542))) (q (q (w 0x27ca500c65f1192 0x25141d48481086e 0xa8c2c649f3875a 0x1622502c4371407) (w 0x281447584350a12 0x13242be4a0793fe 0x12d42b583f29413 0x8a414e80c69417)) (q (w 0xa7602a8638818f 0x14842cc4a0d8082 0x28463458548941f 0x1662509c2ff1201) (w 0x285e1648a158a4e 0x286604a80930a9d 0x1fe22ebc8270bad 0x286e2cb89230a46)))) (q (q (q (w 0x271a4bdc18312f5 0x10fc1f54a1d818a 0x2886230878a943f 0x15be1ec88590add) (w 0x1062308c6110d79 0x1662511c6b10c32 0x13a6307829109d2 0x183e35b863f138d)) (q (w 0x7560b581d50399 0x28408a827d0195 0x177c30181d50492 0xa4c09e85cb00ee) (w 0x1ac4304860b0522 0x21bc29088850d6e 0x8a42cd8a170b32 0x28963838739053e))) (q (q (w 0x4341e085ab0bb1 0x75412480c70182 0x1dc40685ed0c06 0xa44149813d0b96) (w 0x1adc35886090c16 0x16644378521110a 0x8a4512859b142e 0x1c1c3678739053e)) (q (w 0x1de13d8793057e 0x165a063c3c10835 0xcd43a4413d88c6 0xf9a304c095011e) (w 0x14d426046cf85ea 0x28962c087ee90df 0x27aa231c4631121 0xe2189c313062a))))))) (q (q (q (q (q (q (w 0x7124f5c0110026 0x5044064a27834a 0x19bc2a54a298716 0x14140fc81f310fe) (w 0x171c514466f8a46 0xd8c22c80409453 0x11e40204a2b8716 0x209c35c858906ca)) (q (w 0x17443198a2b0952 0x125c2828a190a92 0xd42cc866f0282 0x148c2cb838b0632) (w 0x286601a8a288083 0x176412e82610e81 0x47c0ed8a1907e2 0x16242c5819306d2))) (q (q (w 0x20dc254884510fe 0x1a2c4c9867310c2 0x125c28280410d1a 0x166433782bb0b2e) (w 0xb6c2a540418a46 0x19cc430868d0b16 0x166402084b50ce2 0x10628284970a46)) (q (w 0x97624e822b0c79 0x260a155c2ab13c9 0x5fc40f43f18326 0x127411585d88cdf) (w 0x440078690903f 0x175c25446918eae 0x2c416780ec8baf 0x59a4c1c26504c2)))) (q (q (q (w 0xd945064a298292 0x162c2c482a9054e 0x283643a868a86cb 0x14842548a2b8b6a) (w 0x66442e4a2d8932 0xc9a0ccc497129a 0xf044d7432785da 0xc6c18e880e90bb)) (q (w 0x26be26a8348901f 0xfdc4acc9590971 0x18c0308518945f 0x28ce06b824e9463) (w 0x164a0c2c1851241 0x1c122c9c50f054e 0x1a54358492188b2 0xc0417c8820946b))) (q (q (w 0x12e406f8194946f 0x28ee44a847c9473 0x414080814502d1 0x28fe23088aa947b) (w 0x290624885750919 0x88a521c56b07b1 0xac0e281c903fe 0x1692522c05f004e)) (q (w 0xf522d2c49b093a 0x1624428863d0946 0x232c2c54a4790c2 0x21ae233886a9493) (w 0x292e292845d0b2d 0x293608f811b1031 0x1a82165c2cb132d 0x116c4ed49978d2a))))) (q (q (q (q (w 0x276e465858c88b7 0x1622173c2e70699 0x23ec1fb4a4f8872 0x29461b4858891f7) (w 0x131a529c52b0ba1 0x115c1d24a55835e 0x115e13586d8874b 0x3ba36cc4d10af9)) (q (w 0xc541f94145828a 0x10cc46a431588ce 0x2966219895e94af 0x296e1e0842b07ad) (w 0x1b5252ec42b0b19 0xec222bc45708e2 0xe041d84a5f8632 0xdfc1d944838906))) (q (q (w 0x298610581b086ff 0x166a531c2010445 0x1b5209ac135026e 0xfda09bc27f04a2) (w 0xac09b46d5877e 0x134451341378052 0x115c013802b144f 0x6c4a886e094cb)) (q (w 0x194c43a84d709b6 0x34004800b14ca 0x167452b86ec8dc3 0x2423885790cb2) (w 0xd124a8c00d0016 0xc4418c8663080e 0x244e783f70dda 0xb4013800d0016)))) (q (q (q (w 0x2544522402d877e 0xfde09b86fb0dc2 0x19641fb827b0ca1 0x2c004800d08e2) (w 0x51c205816887ef 0x3ee12f80fb0202 0x298a12fc4331171 0xac0e181c509ae)) (q (w 0x1bda015c05f004e 0x194c016887f09ae 0x64c13d86d114ca 0x115c131826101ba) (w 0x2400684710cb2 0x3ec015402d8016 0xa4013827b0da2 0x11c432c845700ba))) (q (q (w 0xb40058009001a 0x192409b86fb004f 0x1952014c3f70ce2 0x1964014802b84fa) (w 0x34005800908e2 0x11c401586588053 0x9c0058009001a 0x19cc43985730df6)) (q (w 0x9e01486b70c96 0x196401584050cfd 0x34005800908e2 0x11c413f86588053) (w 0x9c34c80290d06 0x26006800b0012 0x2e1e1845307e9 0x2262006c2c50ba5)))))) (q (q (q (q (q (w 0x16fc00f402781ba 0xae1c183b28053 0x1662016c46107e9 0xf0c016405d8a52) (w 0x17e020801a805b 0x163207dc4650b35 0x70e1548137885e 0xa421fbc8751071)) (q (w 0x118446d4457846a 0x114c1f944718786 0x195618c86518786 0x21f232cc4070aed) (w 0xa9c2c54663899a 0x24fa34cc50f0cff 0x135c2bf46d188c2 0x196626a86588dc3))) (q (q (w 0xfd2376c17d1041 0x1bb206fc0df08d2 0x19ba34dc8370d36 0x11ea337c30105f2) (w 0x1ad432946ed88b2 0x165a37bc51d0a46 0x2437b46fb88c2 0x21fe09381108def)) (q (w 0x19a44cc9970ae5 0x2444340678012 0x14460048510910f 0xf235ac0090d69) (w 0x2401d403d8012 0x20e00480828077 0x1fa01cc0090071 0x2436e407f8012)))) (q (q (q (w 0x20600480808dbb 0x27aa4a8c0091375 0x8642e940098012 0x26ee0a780ec932f) (w 0x27ae01280230961 0x4400780130d2d 0x14344884a458e86 0x295e0d184c09223)) (q (w 0x29961dc83fb0915 0x16ac08582330c79 0x175440685ed0b5a 0x28408a81fd0b96) (w 0x31c2cd83890276 0x442533c61d0832 0x108c2c281430246 0xf261e483ca8247))) (q (q (w 0xf2e41d88a71415 0x15ac1e283c71471 0xf2c1f983f90a5e 0x23aa505c83b114e) (w 0x16242c685090546 0x7ce0f98a149473 0xabe15782b100cd 0xac61328a6104c5)) (q (w 0x1eaa276c4f509d9 0x1043b14a158536 0xd1c193834894d3 0x166c15f898694d7) (w 0x1f4246845108ea 0x262c04e809900f2 0x35c1f5498b8ae6 0x14c422d85d294db))))) (q (q (q (q (w 0x274c436850f0a1a 0x19844648589122e 0x1a8c355887310c2 0x1bfc04686c70ae6) (w 0x10cc1ea4a6f88b2 0xefc1f9844f05ea 0xec4240444f8e9e 0x203409f813511da)) (q (w 0x14c402a85c70c72 0x232428689d310da 0x12b40ee89170082 0x1bfc04686c70952) (w 0x1a8c43a8873092e 0x1b3c2b986ab0cc2 0x1a8c4288757089e 0x262c2b986a1114e))) (q (q (w 0x4d64c5875708b2 0x262c2128a6f0ead 0xa0c39d4135826a 0x22c0d5873f038e) (w 0x41405880ef01ae 0x1f447287370206 0x26404b807b00f2 0x12343ab408b8136)) (q (w 0x27404c845108b2 0xbb4045830c889f 0x25c02d83470692 0x22e09a875b013a) (w 0x25c06e828d1261 0x22c269873b0132 0x16a2367c1350eb6 0xbd430f84ad02fa)))) (q (q (q (w 0xf142928341063e 0x165c188856b078e 0x229c36783f907ea 0x1d8c35186a110ea) (w 0x134c26585730e76 0xcac08c844f0116 0x1bfc04e80970d8e 0x261a045c1350eb6)) (q (w 0xbd4256817d0626 0x1d2c37f808d0d8e 0x166c351887507ce 0x4d42b98119089e) (w 0x1cec26689908627 0xf1c3a9874f0626 0xfd401689bd0ad6 0x165c35088a707f2))) (q (q (w 0x1f408c844f0ae6 0x4d43ad807b00f2 0x11644a343138116 0x1094225843f0eae) (w 0xc4448185968683 0x113c40e83f90c3f 0x1b3e18981350eb6 0x14742c484f30ac5)) (q (w 0x15cc351859710c2 0xd043ab876308b2 0x1b3c212844b087e 0x22c3a5809d0136) (w 0x464227408b8626 0xefc35088a707ea 0x22c3a781350ae6 0x22c013859a8117))))))))) (q (q (q (q (q (q (q (q (w 0x1d0c09a8119089e 0x4d408c844f1156 0x46611789d68117 0xbfc2a48a0d0951) (w 0x10ac2c44135875a 0xd0627b868e8627 0x1a3e27d88cf0e11 0xec2367c50511a1)) (q (w 0x10b42c4429d853a 0x23962868588903b 0x12b2498c4fb0955 0x11f2417c573105e) (w 0x2c4443415582aa 0xe3c2a4494784a2 0xa6c2c543818702 0x26461df880a9317))) (q (q (w 0xd1c17a83111049 0x15c203844f0692 0x27404b85730ece 0x1043ad444f877e) (w 0x113c2b98767099e 0x113e4ae89910e96 0xb0c412c5310b31 0x2344e9880d12bb)) (q (w 0xa2c3b34a6f8dfe 0x113c3b1859d14e3 0xb14406444f8e6e 0x29ce37f808d0586) (w 0xe32421c8a71085 0xa6c4c3438d871e 0x1d9c2ce8a68871f 0x263c28b498792e2)))) (q (q (q (w 0x10ac3a9838f0a0a 0x1e403d807d089e 0x1d6c460873b0436 0x1d9c2ce8763130e) (w 0x9cc3a1438f92e2 0x11d21c7c737071e 0x1f403c844f8b0a 0x11d624884511282)) (q (w 0xe3c04e809900ae 0x188a1c7c73714e2 0x176a4a0c3191416 0x8544cb4971877e) (w 0x58415382e2842b 0x23436385f111d6 0x216c246498788ee 0x102c02b809d131f))) (q (q (w 0x228a4cbc099071e 0x113c3a34a69858a 0x102c2468997057e 0x26403c807d00ae) (w 0x1d9a02bc38f013a 0xf52227c0570116 0xaa17dc43905f6 0x18a42c583330a16)) (q (w 0x15cc35186a910c2 0x18544c3402b8632 0xaec26687630432 0x15cc48685b710e6) (w 0x7c3a1802b0eb6 0xa9c14482750e76 0x1b1c2df863311d6 0x29a40788477011a))))) (q (q (q (q (w 0x10243a580570ece 0x2792015c38f089e 0x86615386a310c2 0x16da285c05711d1) (w 0x9d439d8743099a 0x1d6c29387630512 0x17445398a6f0b32 0x1b1c01582190b8e)) (q (w 0x210c53486ff011a 0xefc02b87670d42 0x10ec2c6402b8a16 0xaa10cc2a900af) (w 0x218410c885105f6 0x1d2c1df850b0d46 0xae1c7844f0812 0xfd21c7c5b30c91))) (q (q (w 0x142e2cd844f827e 0xac3a7843f0895 0x27404c84750897 0x12fc0d284e488eb) (w 0x25cc04545b7898e 0x1d8c2ce87670b7f 0x1d3c2c1875f0a42 0x1d4a23ac4750056)) (q (w 0x1f42cb84610b0a 0x11d430ac07b00f2 0xac2df874e88eb 0x1d3c1fe898e8b7f) (w 0x264225809d0056 0xae23a8747057e 0xae01585bf0ecd 0x27404d85a10acd)))) (q (q (q (w 0x115445540998056 0x112c2c087528897 0x1d5c03c807b00fa 0x146423ac7430056) (w 0x168202cc05900b6 0x158c2b2875b0992 0x27404d851d0a52 0x283c3b185990056)) (q (w 0x1d0c16084750ebe 0x5d40c7405980b2 0x11d6126826100b7 0xa642b3c17b0499) (w 0x126448284ab0b7f 0x13244c2474389f6 0x1d1a3a9c5050ec6 0x18562cc82bf0c2a))) (q (q (w 0x13f4055815d1381 0x12ac2ea84ff0bc6 0x164424c852b105e 0x1bfc04686c70ebe) (w 0x21d430a805904ae 0x198435088a70d46 0x1d5c22c85730d56 0xb0c162808b0056)) (q (w 0x24fc43687470b06 0x3c4015875708b2 0x264265874b0822 0x22c01586150a3a) (w 0xc442db44fd8ece 0x55c2ea85e30156 0xeb4208848101e2 0x95c37f808d0656)))))) (q (q (q (q (q (w 0x16463b1802b0eae 0x134c2dbc2890e75 0xefc1f98311097e 0x229c39b84030e9e) (w 0x185428e85730d42 0x22c015875708b2 0x149c2c8828b0e96 0x22c27e87630a4a)) (q (w 0x198435088a708b2 0x185428e85730d56 0xac3ab876700b2 0x1646162859a89fb) (w 0xc042ed46c788be 0x1d3c1df84310e8f 0x2ac18c874b0806 0x55c39b85d50bc6))) (q (q (w 0x1bfc04689ed02be 0x1a84453802b0eae 0x10c62b986ab0cc2 0xc643a584d90b6d) (w 0x55c2ea85e30156 0x1d5c37f808d02be 0x297c05545b78056 0x17542d885e30c72)) (q (w 0x120436386ff011a 0x229c04584310b6e 0x1d8c28e80990d42 0x185429785310a46) (w 0x1aac330805904ae 0x1d9c27e875b0ae6 0x1d7e015875708b2 0xec431986c70ba1)))) (q (q (q (w 0x1d7c07884110656 0x22c21885b70902 0x95c37f808d08b2 0x264298852f00b2) (w 0x185428e85230ec6 0x1aac33086a1114e 0x1d9c27e875b0ae6 0x2602045c02b0eae)) (q (w 0x1cea046c75b075e 0x15f439f84d704f6 0x1e403e840512ca 0xc9c1a3407b80f6) (w 0x1d2c20684d5135e 0x1ec3a784331276 0x1f425985230ec6 0x116430a809d012e))) (q (q (w 0x1ee045802b0eae 0xefc219838f07e5 0x1014504407d88b2 0xc4403e874f0133) (w 0x13242b184bf09e6 0xac3ab809d0136 0xe3e2d189a8864f 0x133c25f43af8056)) (q (w 0x1f440583110e96 0x1d3c1df87530866 0x1d6c1938763075e 0x1474015875700f6) (w 0x11f203dc6150116 0xfcc325865f0866 0x116426784bf0622 0xc9e1df802b0eae))))) (q (q (q (q (w 0x641d7c0ed0561 0x1d8c26a8937002e 0xc9c03c875b0a46 0x16430a808b0a3a) (w 0x1d5c03d873702be 0x11f203cc74f0056 0x158c21984f313fa 0x136c3ad85230ec6)) (q (w 0x1d5c04e809b1182 0x1d3c03c851d0056 0x116402c86150116 0x1d5c03d873702be) (w 0x1a7c046402b8056 0xae04586150056 0x12aa03cc2870e75 0x5ec27981931166))) (q (q (w 0x135c47b8563038e 0x148c24b83190ec6 0x26c04b88c10eb6 0x185428e8059013a) (w 0x1e4015874b0116 0x12a2015c07b0e6e 0x166351849710ea 0x14c42cc81f9096d)) (q (w 0x2e414c824e80f3 0xbfc21986ce80f7 0x23628281988117 0x95204bc2991491) (w 0x5dc0c7409b8172 0x5de14f858a813b 0x22420ccc0d704a1 0x3cc35d432788ba)))) (q (q (q (w 0x5415840f38d6e 0x22e2218c887128e 0x10a423d44ab90a2 0x55c47c44fd88aa) (w 0x185600889508b6f 0x1ff2352c02b0d49 0x1ad237fc795034a 0xac00780130022)) (q (w 0x1eb239dc8bf0e6f 0x4c329473f9016 0x194e0158011001e 0xe4e1a283930691) (w 0x247a0b9c1d902e5 0xba400341d9893e 0xba624c84ec800f 0x6520cbc6ef032d))) (q (q (w 0xd440741958066 0x19be011866e89db 0x14fa3a5c49711a5 0x61229ec53d0112) (w 0x139c384418589fe 0x14fe27a8a2c89ff 0x1852384c27b0f1d 0x1d3e10686158056)) (q (w 0x20c21a2c2f50689 0x6841304753829e 0x57c51d88e08eaf 0x1f7421587e68eb7) (w 0x125c25446578cae 0xac00780088ebf 0x1d9e05a81108ec7 0x1e12407c5050f91))))))) (q (q (q (q (q (q (w 0x2343d548318306 0x2363e487850f8a 0x22ce1df8a350b11 0x22fe3cc822f0f2d) (w 0x230626a8407067d 0x762469c3190ad1 0x126448348e18632 0x7f41c4868491d3)) (q (w 0x18642cd85970832 0x15a629485688d0b 0x5c40e648f78632 0x23e60cf81c482e3) (w 0x241e24c843311a1 0x1e6248fc63f13f1 0x3d423e4937924a 0x7860f08220928f))) (q (q (w 0x1fa4a8c0410f4d 0x15ac405496581ca 0x1e924c0c6cf12e7 0x13dc3d249858a52) (w 0x59e0948166930f 0x3b23b3c14b0ecd 0x1344260498f802e 0xe5c1788356932f)) (q (w 0x111c2248066935f 0x1d4c26044478056 0x1d4e0158265098a 0x2706015801313c5) (w 0x17d623d85f50539 0x7b60f781ed04a9 0x7ac098c1310571 0xabe01582ae83df)))) (q (q (q (w 0x2786015801313c1 0x28ca498c4991261 0x110c03349e38256 0x130a221c02b088a) (w 0x279626585370646 0x11a033c02b00cd 0xac02240478056 0x14460158510808b)) (q (w 0x3a009c02b0025 0xac008400f8056 0x2601580088023 0x123a015c25104dd) (w 0xe74262448f8ab6 0x6b4130439d8982 0x1254514848a8ab7 0x27e6145877a892b))) (q (q (w 0x27f614582750ed9 0x136c514c4010af9 0x15742aa81f0945b 0x297e215841c9477) (w 0x116435d866112d5 0xb64436496b8866 0x253e4a7886c94df 0x10cc4b58a6f0b19)) (q (w 0xefc47d857292d7 0x294e2968a5291f7 0x2192537c21d0ac5 0x111c1f5486390c6) (w 0x6b439d444787fe 0x1840c7473b8982 0x88a443c88701b6 0x88e0e381c503ce))))) (q (q (q (q (w 0xcd6198837f0669 0x211a1bfc21b0a2d 0x3a413345178532 0xfbc07c83e6908f) (w 0x1846308829294e3 0x25ee4bd84f51455 0x3ba47cc18911f1 0x1232077c14b016a)) (q (w 0xee450f816782ce 0x1e5a515c43f07f6 0xd02539c7a904ea 0x248c3f143418866) (w 0x12644174a758fc2 0x29e637884b094ef 0x1aa42b98a0f1001 0x11643fb4a7b904e))) (q (q (w 0x1f941a087f694fb 0x1f5a1a0c8031002 0x1ffa53fc7fb0632 0x1fd2540c7fb12d2) (w 0x11643f84a8388b2 0x15a2543c041150b 0x1bc43fd87ff14fe 0x159253fca1b0ad3)) (q (w 0x2002544c2210b42 0x166441789dd93ba 0x1743fe4a8b8cd6 0x216c2114a8d9002) (w 0x2a4604382d4951f 0x2a562c28a938112 0x1f8a54bc3bf0f7d 0x8a444e4a99877e)))) (q (q (q (w 0x1e844e487a6913b 0x4940884a9b8f46 0x2a7e02087c8953b 0x2a8e4b78aa18f8a) (w 0x2a960a9814d0845 0x108c553c45110ed 0x18c00a8aa98222 0x6418682b7154a)) (q (w 0x2ab613d87a89557 0x166454185231509 0x16145554aaf8b36 0x2ac64c989309557) (w 0x5418480631551 0x2a542e280850032 0x108c54e83ea9553 0x5454a85c5154e))) (q (q (w 0x2aac0428aa90676 0x16042e24aa98b02 0x54e0a9814d0846 0x2a540a98aa90021) (w 0xbb40244a958b0a 0x19415c4aa9866e 0x48c2464aab80c6 0x15942d0885b1567)) (q (w 0xc3c00b833b0672 0x99255ac2b7061a 0x2ad40318a8f0ece 0x83c10082b70576) (w 0xdd41874ab58416 0x2ad41684ab78672 0xc3c00b86be956b 0x2a3e54786bf8092)))))) (q (q (q (q (q (w 0x216c2cf848b155d 0x82c10784c70576 0x2aee02088029573 0x2ad426e833b1571) (w 0x82c10784c7156e 0x13545474ab59552 0x2ad404282b70576 0xadc15d8a8e9573)) (q (w 0x168c2bd4a8f810a 0x2afe05a8264957b 0x108c55e848d0246 0x2b0e378858a9583) (w 0x2a3c19d885b1581 0x82c55b82b70576 0x2a1c5414a8f85a2 0x2ad455c8a8e9583))) (q (q (w 0x1f941df8340951f 0x2a760598a9c8683 0x2a3c15b88890845 0x2ae60a682d4956b) (w 0x1eea547ca8f156a 0x295255ac27f04d6 0x16145474a5589a2 0xce41ba83ba951f)) (q (w 0x29ce55a8a728777 0xeec2b285750b41 0x5c0768264958b 0x2b1c55f8080958f) (w 0x2a541688ac507fe 0x804105820f0112 0x2a3c0428a9d07d6 0x1e141418798958b)))) (q (q (q (w 0x262a141c96f0f96 0x2afc01e4ac78d72 0x2afe26e84c705da 0x101413280b501d9) (w 0x2b26176830a816b 0xcec16880b5157d 0x2afe56484c6816b 0x2a741f58ac50169)) (q (w 0x83c10585c50846 0x2a3c54a8089010a 0x54e0438152816b 0x2d2547c4cb157d) (w 0x2d60a982d5154e 0x54e4b784990f8d 0xfaa54ac3371591 0x13ec47b4aa7953a))) (q (q (w 0x20043ec87fd11ef 0x26164c287a2957f 0x1f22553caa70845 0x2b163e387c31232) (w 0x29fa418c8310f31 0x159426e4acb89a2 0x161405a4acd8b42 0x27be18c89ee816b)) (q (w 0x2b3e3e285230f91 0x1cda556caad0f29 0x13a40bb4ad18a82 0x1743e28229053e) (w 0x1fe44f7877a89d3 0x1ff24f7c7d50f22 0x160405a4abb9576 0xa2427f8790816b))))) (q (q (q (q (w 0x7c42dc86b71326 0x16840bd844100ce 0x159454684251516 0xbd455b82bb09b2) (w 0x131c1008207061e 0xde41078aa90416 0x1bc44684207816a 0x19ac17a8425040e)) (q (w 0x83c554820b098e 0x19ac4684207816a 0x81c26a88d18de2 0x1094107820b098e) (w 0xde41878aa905ea 0xac41684207816a 0x641d08013029e 0xaec26584d9115e))) (q (q (w 0x2a0c48087f28563 0x4c0a3859f0926 0x166422c851d0742 0x162435b89930b36) (w 0x109415d82b10de2 0x135426788d08563 0xcec21282070562 0x2aa455b8329061e)) (q (w 0xbd405a8379056e 0x200a103c2bb10b6 0x1bc42d942b18d9e 0x19aa249c2b1116a) (w 0x16842b28493098e 0x16ce100820b041e 0x135426782bb155d 0x109417a83090b66)))) (q (q (q (w 0x2241dd837913e2 0x16ce05a8207087e 0x135c01b8105075d 0x2b341688169157a) (w 0x5c00c8303098e 0x82c10083bb0b66 0x10fc0448085041e 0x81c22283df07ca)) (q (w 0x82e05a837913e2 0x7a410f82530505 0x7a6457856503ce 0x13942a081a5098d) (w 0x168404381e909ba 0xebe15d82d505a2 0xf941d78a910775 0x81c21f820b0886))) (q (q (w 0xebe05a837913e2 0xf9415d85a103d1 0xce405a843f0886 0x1ad20f4c207075e) (w 0x5342a0892b016e 0xb541688087029e 0xebc18181e9155e 0x81c1f2843f0576)) (q (w 0x82c05a837913e2 0x25bc34787c683d3 0xb440a78264875f 0x135c2648a6105aa) (w 0x10fc1848019157a 0x2d41bc820707be 0x2af2105c1e90416 0x7a410582d189aa)))))))) (q (q (q (q (q (q (q (w 0x2d410383df087e 0x1a0c4bc801a816b 0x2d62c080b483d3 0x81e3df8a970bb5) (w 0x124a105c14f0ec5 0x11643f943bb8cd6 0x124e26c8308888b 0x1a2c2a588d90ffd)) (q (w 0x12a441388750d72 0x200424c82b08b67 0x1a0e26a83088563 0x1ffa05ac5850169) (w 0x1fe2347c7fb0a52 0x1a3e34785230a42 0x23462c688d910f5 0x1aa456385730f95))) (q (q (w 0x21c2e249f1904e 0x20040bd802a94c3 0x1adc4c984ff095a 0x2a2e1f2866b11a2) (w 0x2a32548c43f0651 0x2b363e587bb058e 0x9a425e81ad1511 0xdd41bc84230ece)) (q (w 0xc24271806300ca 0x98a569c0b513f6 0x18c56ac4230ece 0x2b6618682b715af) (w 0x13fc56dc2bf0f8d 0x1f2c15f8a8c95bb 0xbd427f89f8951b 0x29b42b986a310ea)))) (q (q (q (w 0x234256fca8d15b2 0x15cc3518ae190c2 0x2a341418adf084a 0x2d4569833b0996) (w 0xdc41bc8ad495a7 0x2d4569849300c6 0x2b6c53b87ca86e3 0x22bc0bd8493857e)) (q (w 0x2a9c0428a89049a 0x124c4574a898506 0x540888087151e 0x94c0bd818f02ea) (w 0xa0c2718a8907c6 0x124e4fd842305ea 0x13fc2c388ef0f8d 0x19ac254871911a2))) (q (q (w 0x1a8c43a88610c1a 0x133456688ef8ae6 0x108c08384931513 0x1941ba83791556) (w 0x27ec184804900c6 0x40a249c37105ea 0x3bc12780cd0246 0xadc555842313fa)) (q (w 0xca2077ca6d061a 0x27f407784251516 0x132c26c8acd0506 0xdc4249833b067a) (w 0x2b5c18440ef85ea 0xafc3e2437193f6 0x48c5308a2a8927 0x9dc1f580d314da))))) (q (q (q (q (w 0x12345468ad91457 0xcec19c84cb09b2 0x50c5534a8b86e2 0x1b22569c423091a) (w 0x41c56983ff1512 0xc24024842306ea 0x2a2654882f513f6 0x3c0d981cf0421)) (q (w 0x48c1d08143002a 0xc3415b80650846 0x154c2ae8a2b0367 0x1364246848b151a) (w 0xcec19b83390996 0x3bc5488a8b1512 0x1c6438040ef816a 0x23a43e341cf8f6e))) (q (q (w 0x1fdc42087ba8423 0x122a2aec2790f96 0x402420c33b0672 0x51608286af028a) (w 0x34c36682d30db9 0x107c1f5828314da 0x9840ba86ac85a7 0xf8c14186dd84a2)) (q (w 0x842141c04905a6 0x21d40e7c1cf058e 0x8462b986a30b36 0xb4e3e586e90f75) (w 0x138c1418a2b8422 0x26b2141c2f508a2 0x1fe43f989d31192 0x77427f872b0f8e)))) (q (q (q (w 0x166c41784a90046 0x21cc43a86290c12 0x19ac2b986a30d52 0x2a26228882f957e) (w 0x2a22108c2111599 0xc241ad8283099a 0x2b742cd428385ea 0x2a342b986a310ea)) (q (w 0xa0c265845105ea 0x2a3a141c0ef016a 0x9a2544c539035a 0x2600780090c2a) (w 0x1d5c3b14a899512 0x11b454484e304c6 0x29b41374a8988d6 0xffc13c4a8b84f2))) (q (q (w 0x1144169c2d31516 0x2a2c26682109517 0x2d417a80491512 0x3bc1418a9108a2) (w 0x2aac23a82768423 0x98a23ac30d00ca 0x9dc3578a6d01da 0x11d6548846d08ea)) (q (w 0x11d440089690ff9 0x132c26c870508a2 0x114414182110676 0x1eba077c0b501de) (w 0x2b6c4364211858e 0x11644b442838fe6 0x19d633a88be88eb 0x1eaa45fc29f052d)))))) (q (q (q (q (q (w 0x16040774a898582 0x2a2e555825281df 0x2a2a566c065031e 0x131c1868acd02ea) (w 0x2b5626f84e5066e 0x108c228870d1589 0x1d9c0814ad7953a 0xcf419d84230246)) (q (w 0x5240814ad9856e 0x6ac56b8ad902a2 0xcf419d86b501b6 0xc3403182b70652) (w 0x2b120a4c337098e 0x108c19ec451127e 0x137c56a81490166 0x52615b832909ca))) (q (q (w 0x2acc236846b0021 0x28aa0d4c6b50352 0x11b42358ad1035a 0x6a4059842308a2) (w 0xcec17a81491516 0x16c15b83290672 0x137c2728337098e 0x2b120a4c30d00ca)) (q (w 0x167c4204a2b92de 0x2ab2545c4e51083 0x11ac39b81ad04de 0x5245158a8b08da) (w 0x139419b84df098e 0x2cc56641498652 0x9a413c8ad9002a 0xbd421187670682)))) (q (q (q (w 0x21e403182b709ca 0x12f428e830d0652 0x2102137c4df0292 0xca4272826f10f2) (w 0x2a2a137c1490a3a 0x14741378a2b10f2 0x1ad20a4c3290292 0x2984211426f9256)) (q (w 0x12f4134876701da 0x364069855d04de 0xaa13cc3eb14da 0xac40f4826f0316) (w 0x794129402b8d5e 0x12f4356818b02f2 0x10941f284430056 0xcec26f82f504f2))) (q (q (w 0xae0a484e5066e 0x157413784bd04c1 0x107c1f58a6d01a6 0xcdc19d84df0056) (w 0x2102015c14909ca 0xcdc19d81a90842 0xe642e241a98672 0x2040c5817883cb)) (q (w 0x2b4c23585410412 0x19c0d484bd03ca 0x2a4450f80d901a6 0xce419d84df0056) (w 0x28ac2728149060e 0x2b440d682d28057 0x2104228846d08d6 0xb4a0bcc4df09ca))))) (q (q (q (q (w 0x794569845104c2 0xac5488179098e 0xce419b833b09be 0x3bc05a814909ca) (w 0xc2426983ba8057 0x2b120a4c42506f2 0x2a020bccaaf057e 0x79622881a99436)) (q (w 0x21020f4c3bf0bad 0x134c0bc825383ca 0x67c263426f8092 0x21454a807f0a82) (w 0xfac55380b3010e 0x2aac127419f8846 0xdc40cf83e314e6 0xc2426e89fb04de))) (q (q (w 0x1043dc419f867a 0x67c269817884f3 0xac648684dc833f 0x47c01181db0879) (w 0x18242c4858b14f2 0x1aa443a88610c52 0xd6c37885730d46 0x1c041638a7a85a7)) (q (w 0x1f2c40088030f76 0xc2415882d3066f 0xf3437882f50826 0x134c12942b188ee) (w 0x524137819f0562 0x3bc05a82f50056 0x194c008805e8057 0x10cc3f8405f801e)))) (q (q (q (w 0xae2c0802a81df 0x1eea0a4c0b10071 0x4742ed419f845e 0x267c3aa42539176) (w 0xcec19c848c84df 0x1eb446d87b48563 0xa4c0fa81cc85a7 0x199c3bc41cd852e)) (q (w 0x50e0a18490852f 0xcf649289170f85 0x108a1a0c9230f91 0xcf20a1c46d0286) (w 0x108a1adc2830a42 0x1efa0a5c1510296 0xdc63e181518866 0x1f1c3e184750f89))) (q (q (w 0x107e31586928777 0x1e9225ec9870f4d 0x1e9a26fc7c700ee 0x1f1a2aec7c900ee) (w 0x152a1a0c70d0682 0x5dc3d1465389ee 0x14a424946678f8a 0x1f82349c59b15b6)) (q (w 0x29b235ac7f304be 0xa1c3bd470d87fe 0x3a43b147378f22 0xa6c15287989083) (w 0xa6c46a87989177 0x218c2b9492b8b1a 0x261e21987f490c7 0x1e8a50dc21b0d11))))))) (q (q (q (q (q (q (w 0x1e62530c78f04f6 0x25a4249408d811a 0x21c1ca8aa694f3 0xe440b34395877a) (w 0x59e2e28421010e 0x1e643e3852312f5 0xe463c287c50f92 0xef63c082710f2d)) (q (w 0xe461c885c580ee 0x29ee02d8aab0499 0x1232540c06504c2 0xd020d9c3290366) (w 0x160429e81b308a2 0xc345408065044a 0xcec5548ab7016a 0x12426784db09aa))) (q (q (w 0x135419d8abd0056 0x166a0d9c02b0092 0x108c22884df14f2 0xe442c082630ece) (w 0xca405a8581044b 0x13541868063056e 0xac02484cf09b6 0x171404640498366)) (q (w 0x59c43c8ad280c7 0x29b419c85810d1e 0x1241fe8a1f1522 0x98c1c8408d8056) (w 0x10840b3848d01ee 0x2a4405a8581044a 0xce402483fd143e 0x59e01584db011a)))) (q (q (q (w 0x17c04081a700c5 0x4a4246846b08da 0x2a4405a816701a2 0xce402483fd143e) (w 0x17e046802b09b6 0x166c24980410ad1 0xdd456984510b02 0xbd402f89fb0612)) (q (w 0xac02483fd1522 0x18e2ce857a80bf 0xac02483fd00be 0x2364c9870080bf) (w 0x2b44068c55b0e09 0x2b4c228846b08da 0x27ec18483750b02 0xff402f84cf0992))) (q (q (w 0xac02480b51522 0x17c2c0817880bf 0x93c1f1857a82cf 0x29fa0bccaab0b46) (w 0x2a120d3c569150e 0xcf414187050a52 0x93402d82610367 0x135c0328aab0b02)) (q (w 0x22437242258d06 0x16044b783ba856f 0x1f0c45687aa861b 0xc321a0c96f0653) (w 0x2d40b384d7044a 0x3b20b3c05f0056 0x13240bc42258296 0x28aa0bcc4cf0612))))) (q (q (q (q (w 0x132426881790b02 0xac024805f02ce 0x17e03c85d28093 0x59e40082890f21) (w 0x1f820bcc91b09fd 0x25044f743918866 0x1fe4379877b0f22 0xeee3ae872b0faa)) (q (w 0x13ba210c5850091 0x261c3f144df8a26 0x1b9616087b48b8b 0x1eda43cc2c10f71) (w 0x27243ff491b8582 0x1eda4a0c7f90fe6 0x9d440249879156 0x261c4918878900b))) (q (q (w 0x248c40148798b36 0x148409a49879002 0x165a09ac4f50932 0x1c0443d46938d26) (w 0x1a8c43a88610b16 0x261e37889870ae6 0x126427d89f10951 0x160417a885b15b6)) (q (w 0x157c248485b8b0a 0x23ba2afc1f11476 0x1b22477ca8d04c6 0x89447784cd04c6) (w 0x44435f8061088e 0x41c2c282f5153a 0x123c24640618846 0x41c17a88ee8223)))) (q (q (q (w 0x1dea247c14b0846 0x23be53b8791051a 0x13ec4988827158d 0x5ec47787cb1002) (w 0x1ab415a455f8abe 0xf8c1ff80670abe 0x44400c82f5060a 0x2a3c13181ae8abf)) (q (w 0x157c55b84910aa6 0x52c0e8848f099a 0x1840438085021e 0x642c08585016a) (w 0x5c17781230846 0x44419d885b0842 0x5c177885b0246 0x23a414140618842))) (q (q (w 0x43e2b986a310ea 0x43c3e58a7d127d 0x16042c282f5021f 0x73c2cc406180c2) (w 0x7462b986a310ea 0x131c0de825114e5 0x98c19b81d10a3a 0x1afc1f583ff044a)) (q (w 0x137427286f1153a 0x93453941d185ea 0x1a8c430858b0532 0x6f437883370ae6) (w 0x98c27284dd098e 0x21c042814b0a82 0x5c17682f503a2 0xbbc21185810b0a)))))) (q (q (q (q (q (w 0x5c17781230562 0x261c1ad8a8283a3 0x7442c0858505ea 0x108405a885b00c2) (w 0x1144264869280c3 0x7462c080610b0a 0xbb400c8a550351 0xcde26881a68563)) (q (w 0x1eba19dc3910fe5 0x4a1adc7b30866 0x28aa1c8c46b08da 0xe7c2a043eb849e) (w 0x26a4366826288d7 0x168c23584e114aa 0x5c17a83031596 0xe4422882ed0032))) (q (q (w 0x18fc38086b488db 0xa642c586b71326 0x28ac032818f049a 0x123e17a86f1061e) (w 0x123c26781b104c1 0x6a2158c0190562 0x11b4158848f89a2 0xe46228839108d6)) (q (w 0x1382235c3fd0af5 0x792068c48f01a2 0xe4422880d1099e 0x10842c08061016a) (w 0x442068c58503a2 0x93c186411187fa 0x135c2118a9d10fe 0x101453641d18992)))) (q (q (q (w 0x6c413481b283cb 0x4440e880850296 0x642c280170246 0x44626484d705de) (w 0xd020a1c59d0285 0x9a40a18aab049a 0x52c03281b1031e 0x1afc1878ab7010a)) (q (w 0x135426b84c90222 0xbbc00c85850846 0xff41ca848c8223 0x2a7443f83ea8287) (w 0x98c52a418f8846 0x2140a585410367 0x63e270818f010e 0x74654e887f049d))) (q (q (w 0xc140a18337031d 0x48c17682f50606 0xbbc00c8585002e 0x2adc52041438222) (w 0x6cc27041238246 0x6ce56081a8831f 0x52c2a0818f09a2 0x52e35f8087010a)) (q (w 0x2b040e880850561 0x136c267853d1546 0x4440a181230296 0x160406884230b0a) (w 0x6417782ed00c2 0x18605a8421002e 0xc3a05ac4d5061d 0x111441740d1899e))))) (q (q (q (q (w 0x21842c4850d09f6 0xc0c55f85730d46 0xbd42c085850056 0xae030843f084a) (w 0x16042c286ad075d 0xbd426b86830032 0x10fc1f28379084a 0x69a015c02b00c2)) (q (w 0x16042c280490606 0x18421f82f50056 0x20044b887e08057 0x44643182068093) (w 0x1f1c3e288f30f55 0x50e15287a88247 0x16142c081111519 0xbd40158061084a))) (q (q (w 0x16cc16d81788223 0x19ac347859915b6 0x16142c084250de2 0xde408880b505ea) (w 0x1ada015c02b00c2 0x1bc40248589011a 0x12617a830f0996 0x1614024843f021d)) (q (w 0xde421282f50b02 0x2af2024c02b00c2 0x132406883df087e 0x1841bc802b0092) (w 0xfbc06b84108093 0x10fc1f3406187ce 0x2d600789e0811b 0x1c32068c96711a9)))) (w 0x10f887e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,30830375736082308503060484),(4,927845989125308574),(5,188022998654998),(6,1582216135013080628428638888443908),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,8053252101),(15,145138219417609),(19,12281438231),(20,213307940339721),(21,1062977620600905925),(22,22951976982),(27,13423149193),(28,106663500767378),(29,106663836401810),(30,109414427410578),(32,925799),(34,11275534473),(35,13423018121),(36,129758010237125),(42,15089778950057228369924),(43,208912914022429),(44,207265190436932),(45,94569275646117),(46,7181492286),(47,59485042092705778777039635222508912644),(48,74961665948361060144152757),(49,136905372737752),(51,13691617436),(59,131952670105653),(60,24025817135),(61,12147204117),(62,59380138156102),(63,106663500832914),(64,106664373272722),(65,113812473921682),(69,508960640472883273),(70,1013430327178862788),(75,12684566636),(76,1121528813870293145),(77,103366241058837),(78,94569476980901),(79,188022796754963),(83,188022796804115),(85,103373414390132628451999768),(90,1117005968963780728),(99,12765570287955625025562),(100,10182836931263069331474),(101,10182981046451145187346),(104,23019094069),(109,954848893111279762),(111,188021991530521),(113,10256632915856673923090),(118,86871620378770),(119,1035951066443391061),(121,14056855885013754486809),(122,15532581899011654688793),(125,6107414559),(135,1013430326977274009),(140,1616846147799179319),(144,129660688624812113319378964),(145,1053968769125630010),(150,8154433744421065490568),(152,121508719968428),(154,508965588275208265),(155,208913316675613),(158,7382720591),(161,136351522422845),(162,534854478986608844492051218568),(164,106663500767381),(168,954865382094250042),(169,8634085135079263502435),(170,12986944728738600050713),(176,10625756950164884652056),(179,136355146694762),(180,123156108132508),(184,10994736877532027912235),(185,1342132618984276011),(187,208914457518133),(188,126451018399804),(194,195720250826797),(195,10773132750418941878306),(200,98967590576290),(202,2089281327771039405301756061679620),(203,569483248557709473859642834972),(204,117110136406169),(205,10846928735012546469922),(207,1116992771199557683),(212,131957100691550),(215,819750800968704162),(216,1035923583082487970),(217,131957100691680),(220,1582161660512826952449269436645382),(225,25502113821),(230,6369414459848786694579663816376346),(231,13135135725060801200191),(232,837769047097696402),(234,1342130966160039973),(236,196819762864198),(240,97318457401512),(242,1121517267789979801),(244,486442641530585138),(246,130304276013204),(247,121508719968421),(249,7583703087),(261,113262516879511),(264,954863182198333499),(266,2292105426830165765949484571869188),(268,25502064669),(272,97318457409704),(273,8855482086162989105288),(274,8117553791811473039506),(297,544982289659494429),(301,901175),(302,229253677752355),(303,186923486978116),(311,193529079644177),(315,12080971897),(316,131953609990198),(321,128657894359146),(331,103371643763927925593358391),(334,2271830445472209030954462866440196),(341,25501802541),(343,112162871140533),(346,12685099188),(347,15034212527),(357,6510043167),(360,1121524415354044617),(361,103371643980144688172253238),(371,12175256455500821782597),(372,1630365194897940554),(373,128451984265228652957433923),(381,1531270608053706825),(388,112163609419970),(389,113263121064130),(393,208914457780309),(394,188021991923785),(395,13208364209366475857993),(399,12027736546106405347394),(403,6913007695),(404,123157786050618),(410,831994842449487004186045874184),(413,1053965472334954589),(414,15033909358),(418,8560262138234951237701),(429,1008922876978110518),(434,940867074396158300518887849988),(440,1008922877246545978),(447,508967238280642601),(448,1657386792527847503),(449,663631),(454,188023938105423),(455,1121528263644717209),(457,8560262141533687939208),(458,39881302545943306615117570471076888762),(462,1044962120566325414),(466,1585320400450560032),(468,1585320401457225801),(472,12396716465226540220488),(473,12396716473473078771788),(477,579425458999640127621552652356),(478,100067639099444),(484,14647124667723489001476),(485,1860047126156525638),(488,1603328202158407701),(504,12281438247),(507,1878054926388109348),(527,3023177),(536,69521056871586679282237592),(542,1947341606001797778061369811271684),(545,121510733455532),(546,128657893703775),(547,1013427025690697876),(549,6510305335),(550,1657386792527724585),(551,1540282755110658079),(555,11584834534455803985939),(557,1585320401322893343),(561,6912958543),(565,140754200305877),(567,15034212570),(568,188023401308233),(570,7181492321),(577,7140240110045289810226628444880928),(585,126456320278591),(586,77379554481080115716653208),(597,229254349103172),(603,196819964190758),(606,1080992565509857332),(623,15385080012813586153514),(628,126951231620962258661130293),(629,1947304454500553425822304321011718),(630,255037108223340089959562477572),(636,13577312605488443662409),(638,193520556793936),(639,195728505659460),(645,188022797254687),(648,132507057873052),(649,3416427),(650,16108069098),(651,208919893647451),(655,109411956125732189210689610),(671,62129588174889),(673,441404446032314418),(685,127006345191599),(686,1080966177231274096),(691,12617949221),(692,8855491124150649356356),(695,3615944689499939160084),(712,770079),(713,25502122029),(722,1751954682080706564),(723,1531274456948449353),(724,14499438098204019703812),(725,1769969080590188548),(726,14647012050793696116740),(727,14794631044877875544068),(728,15089787958356128956422),(730,1657386792662171689),(731,1967586873171628421755029856239620),(732,25502916700),(733,3547457),(734,8043757814362546061384),(735,12147204133),(737,3252489),(738,1080987070099226717),(739,14499483139698522718212),(740,14610163604140780027908),(741,14794640053176776130566),(742,14942204997467551956996),(743,124825206806384765433315395),(744,14351918195407746891782),(745,1582216129875072045039775274549252),(746,14610172612439680614406),(747,486442641329258546),(748,231453774987314),(749,544986138151632964),(750,3252501),(753,3252503),(755,3186971),(756,3219739),(759,3514711),(762,3925083617560566476541310310010591122764726276),(763,3252517),(764,3252519),(766,3186987),(767,3219755),(771,3416373),(772,180333329285137),(773,3383611),(774,3416379),(775,1715918192775864340),(776,14056698240332883968026),(777,981891382267494490),(778,113261375971486),(779,3984938119419493163028),(780,3383643),(781,3514715),(782,3416411),(783,127558851739719),(787,3449161),(788,3481929),(789,3514697),(790,3187019),(791,3219787),(795,3285329),(798,229254751731762),(799,3449173),(801,2891897),(803,1544788004811014176),(805,3449175),(807,873800593164091450),(808,188022998655046),(809,1657386792662163504),(810,1540287703919845449),(811,123159933780061),(812,1153058409979584713),(816,3514721),(817,1085498367583641769),(819,14020561426200216305766),(820,3984938122718229372978),(821,15705358435),(823,210470662604424519479910858758),(825,3449191),(826,102266796671027),(828,3121515),(829,119860995285076),(831,25502253101),(834,562165081495519316631958159016609311752198),(836,62129789435952),(839,131957100691567),(840,8265069193209423577184),(841,128658297012318),(842,227055728476210),(843,873798394140835894),(844,3113005),(845,484580037162635844347011856612615077806084),(846,136904701452441),(847,136904701550793),(850,113262516822174),(851,103915124465826),(854,99517077930132),(855,117110136438931),(857,106389051217826614434390085),(865,15704367109),(867,794655),(868,12215189656),(870,122605748281490),(871,62128984391748),(872,745531),(874,188022193176598),(876,136904701575337),(878,855784546662416532),(880,1153058409979510953),(882,126456051843135),(884,6308716599),(886,193520556802128),(888,16108044397),(891,873787397950546031),(893,901211),(895,9150409311109021220904),(896,195720318378052),(898,12483739742),(900,126455112319029),(904,196819762864166),(906,1085498367583789254),(908,128655075156022),(910,1540282754305286169),(912,8560293671679284551816),(914,15034171487),(916,15034171451),(919,126458065084500),(921,1531274456545771597),(923,128654135984234),(925,8781695141206379913374),(927,60453006104531630144766006),(929,208931101515883),(931,544986138151632973),(933,486445390779555913),(935,131405465313438),(937,1044962119962255526),(939,104465886994601),(941,29319919527918515347955737),(943,195720318345284),(945,113261375897751),(947,102265051635863),(1026,12215189625),(1027,972894630655205529),(1028,3121509),(1029,508957341132669001),(1030,14462598659850004201478),(1031,131953878474810),(1032,1008922878186094661),(1033,25502253109),(1034,25502294069),(1035,7382458423),(1036,186923151433748),(1037,2941049),(1038,208914457780301),(1039,231452701007907),(1040,1541626551262151142884897198227460),(1041,544989436686442532),(1042,6912720943),(1043,3481957),(1044,140754200436905),(1045,1531305793096949842),(1046,3481959),(1048,837768498012176421),(1049,199018987479114),(1050,3984960641266122113097),(1051,195720318345252),(1052,1603335349118509092),(1053,3383655),(1054,1121528813937500376),(1055,1121528813870391512),(1056,927842140230459543),(1057,27716632655),(1058,23891599365),(1059,855784545655709849),(1060,3088753),(1061,3088743),(1062,7584145470),(1063,1603418372716699653),(1064,3416405),(1065,2924885),(1066,1585320401323122768),(1067,3615944689499939045396),(1068,3514709),(1070,12544222869319833788441),(1071,127005875314838),(1072,3416445),(1074,25502122043),(1075,14228070405),(1076,745534),(1077,925775),(1078,794686),(1079,1085496718383702182),(1080,136903694819497),(1081,3449209),(1082,3416421),(1083,1564766),(1084,131957100298334),(1085,128655343566909),(1086,1071984270166646953),(1087,851282594758877330),(1088,22818750469),(1089,196819494158374),(1090,208914793062453),(1091,64079746917623837158973586),(1092,122608365813934),(1093,3121493),(1094,25502294075),(1095,29621818896386251586568212),(1096,6912983119),(1097,25502294108),(1098,2892117),(1099,23892639749),(1100,66527030820914),(1101,1564769),(1102,1414164371814653978),(1103,1612349146651181129),(1104,1612349146919657545),(1105,507935),(1106,2695289),(1107,3383639),(1108,3468402263757861470228),(1109,770103),(1110,794679),(1111,1957950),(1112,3448953),(1113,486442642000486450),(1114,3407993),(1115,231454446207012),(1116,186923151433796),(1117,12483723325),(1118,13135613054937746448420),(1119,11584821019808027197466),(1120,75264524615078472987492548),(1121,1085495069048692899),(1122,8560329682332281020552),(1123,99517010829460),(1124,230903952162845),(1125,3121273),(1126,8121057372),(1127,23958749276),(1128,208922914275420),(1129,495455339551465540),(1130,25502122037),(1131,1715922041267961876),(1132,25502244956),(1133,1540287703718445129),(1134,3984938119419493122068),(1135,1603340847549161545),(1136,196819762864201),(1137,1531274456545533977),(1138,25502122061),(1139,25300926556),(1140,23891632196),(1141,14315015698961427202052),(1142,544992186069491734),(1144,1531277205324841037),(1146,792726454156722215),(1147,58830784897092),(1148,8560329681232299581576),(1149,66526158307350),(1150,100616455241791),(1151,25502916721),(1152,195720653922372),(1153,127558852591727),(1154,25502244924),(1155,486447590138355780),(1156,13208332681418425950249),(1157,208914457829461),(1158,127006345191593),(1159,180324806451208),(1160,195719647043657),(1161,13577312604388260913200),(1162,1564782),(1163,901217),(1164,7584178273),(1165,128655075131455),(1166,1585320401457348633),(1167,1896066026765459524),(1168,12483739745),(1169,7584178270),(1170,901179),(1171,7584178235),(1172,1044962120432017571),(1173,208919693000796),(1174,66527702040612),(1175,3579091739247664095257),(1176,23891632164),(1177,188026622558290),(1178,119860995194963),(1179,102266661879860),(1180,3468402263757861494854),(1181,463922444840378441),(1182,208914457829467),(1183,770107),(1184,1080992568866242666),(1185,7584145502),(1186,12987016787982040137801),(1187,127252429459168459238318105),(1188,195728975347780),(1189,544986138151632969),(1190,1603340847884443689),(1191,1585320401457348669),(1192,131953475772468),(1193,3121505),(1194,436900847075950624),(1195,436900847075893280),(1196,1544791303614152742),(1197,7969952806079697199240),(1198,843823),(1199,208913383776309),(1200,208914793332796),(1201,188026622558278),(1202,873787398823288983),(1204,7181492318),(1205,794709),(1206,4058747620860099182665),(1207,123157383282747),(1208,66526628192324),(1209,508961189893152841),(1210,3481969),(1211,1540287702913064982),(1212,8121098332),(1213,508967238213476393),(1214,196819964190793),(1215,188029843783762),(1216,508957341132595268),(1217,842273746773541013),(1218,1053968768722395188),(1220,208914793455676),(1221,25502253115),(1222,120409342460062),(1223,107212988154007),(1224,62128581681225),(1225,3449189),(1226,22951977030),(1227,1121527164602491046),(1228,208913719271453),(1229,7969898756287098986644),(1230,70125667467947571359850649),(1231,193520556818449),(1232,1153058409308299417),(1233,1153058409308397769),(1234,1477290636524396551),(1235,794683),(1236,140754200207513),(1237,140754200436967),(1238,1582216135013560243774555336785924),(1239,119860459299015),(1240,8855491107651666583633),(1241,1612347497383387177),(1242,6308716575),(1243,1085496718383702214),(1244,12101424440460393652249),(1245,105013562237074),(1246,188022797279254),(1247,1603340846676647972),(1248,7600842277073078861864),(1249,193520556802127),(1250,136355146301539),(1251,1531270608053674004),(1252,7584145505),(1253,1080992568462663776),(1254,1053965465556934752),(1255,188022998605846),(1256,1080992565509873716),(1257,843855),(1258,123160000020576),(1259,197368914526258),(1260,195719982325801),(1261,8120926268),(1262,1117021365884354671),(1263,23958749244),(1265,959366237238042777),(1266,1085494517682479270),(1267,25501851693),(1268,63145469448152770123511419246613676036),(1269,23891640325),(1270,1585320401457225760),(1271,812159396418060002341591793732),(1273,3925084978690034125631330799313099208358150148),(1274,188022797279302),(1275,1540335538447040582),(1276,128653061988458),(1277,13624737989),(1278,12215058553),(1279,208914793062445),(1280,1039986902383313778744964022276),(1281,208913383776285),(1282,208913719320605),(1283,117279824537075137372094468),(1284,136905372786904),(1285,8376890210368572163202278634864644),(1286,3023205),(1287,7584178238),(1288,1873559574775955536),(1289,1603343596932210761),(1290,102266795696182),(1291,7583785007),(1292,1927017100693637863179502787624964),(1293,62129789435945),(1294,12544168821175697711129),(1295,1013430327178862740),(1296,119858042495016),(1297,14056842373115293614154),(1298,136355213410394),(1299,9187518980837935972488),(1300,136904768659657),(1302,136903493492905),(1303,3800470677032324612118),(1304,15906717853),(1305,117110606307481),(1306,209463542431794),(1307,1724175665335251888982071854546948),(1308,960756322607697007355940175876),(1310,8265114208313566986376),(1311,745527),(1313,1531278304836354068),(1314,927841590474686518),(1315,1878051627853299762),(1316,8121057340),(1317,7584096335),(1318,186922681475101),(1319,208914457731149),(1320,208914457665605),(1321,14352066847730554765318),(1323,1071984270166581417),(1324,1711421190419472437),(1325,186923084324884),(1326,208913316880444),(1327,12765556773307848146970),(1328,126455918166118),(1329,131954214576300),(1330,77380144799411771899814089),(1331,4649856474884842979175052307640917295817080836),(1332,31),(1333,70126184012814281074090120),(1334,990910679572979865),(1335,72846562344937562890952873),(1336,990909029164458135),(1337,16644489396),(1338,1080992567657218132),(1341,7564002839268953489575),(1342,136354475212895),(1345,131956428636255),(1346,126458870415455),(1348,102266795712570),(1353,13893099706),(1355,116560715472954),(1356,131955623329875),(1357,1080990369439973428),(1358,102265185853589),(1359,131953878425658),(1360,131956831895610),(1361,8855473106452666024104),(1362,990912328102305951),(1365,13758865594),(1367,131956832206910),(1368,28253708324),(1370,16644489269),(1372,105015844126875),(1373,136355549855864),(1377,208923317321788),(1380,113263121064133),(1383,1080990366889271354),(1385,4564091872698069279833707603640506),(1389,128655343566911),(1392,229263879389276)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2472306,get4 s2472306 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2472306 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcc419983630765 0xa7c11482908223 0x16c431c81108297 0x1a3433981d88223) (w 0xe20c7c3810716 0x100c40340e781ce 0x81e14d837e834f 0xac621d843911d5)) (q (w 0xbbe3e488170f71 0xc163e285290f8d 0xc36144828b0ed1 0x2992187c1831261) (w 0x21843a14337887e 0xd8e45a834190ea 0x76c1b4811f1431 0x24140ec807900ba))) (q (q (w 0x20b449884ff11b2 0x1a8c354887510c2 0xd8e1b1827686f3 0xdfe180850d0951) (w 0xe0621d8a4d0b19 0xe46234880d0b8e 0x161456d438b8716 0x3610c800c875f)) (q (w 0xaa04ec1e30139 0x232015c2f51292 0x10d4472408d87f6 0x59e1b1816683c7) (w 0xe2a02bc2ad00ad 0x165425b84b50066 0x1e4422886110a2 0x21d41bf86a9105a)))) (q (q (q (w 0x12e21b1c4970d46 0x1d7a1c5c0350066 0x218443a850d14a2 0xf7e1b684a88767) (w 0x16320b3c58102cd 0x171c1f2c4370552 0xfae22e845f101a 0x104643083b30019)) (q (w 0xec2210c43b1405 0x28144d6446d8c66 0x124600789c0891f 0x20b434c807907d5) (w 0x1a8c35488610766 0x27644048698896f 0xdfc404890a89c3 0xc7425a44e58a1a))) (q (q (w 0xb0c006431d8a5e 0x24942c287ca801b 0x160440087fd0a52 0x1f120b3c1670a7b) (w 0x5ec04d455390ca 0x157e15588ea8137 0x20e417f824707b9 0x16343ea87e10f4a)) (q (w 0x21d4428886111b2 0x18d400f8334848f 0xa142e385b38b82 0x1f543f082ff0876) (w 0x13ec286875d0de6 0x61c11982908b83 0x20e42fe85f703aa 0x23ac2e4836300f2))))) (q (q (q (q (w 0x1bcc3fc87d50f8e 0x183427d85870eba 0x21d41bf86a9105a 0x1f520c3c43b0d46) (w 0x237c3a487d306f2 0x1a8c43a818713d6 0x1d343718378830f 0x61c148c7df0fc2)) (q (w 0x19ac0da86a315c2 0xde43e94363846e 0x13ec4f588df0e92 0x1bac3aa83788b0f) (w 0x17022fbc7f10fe6 0x1f543d288df0556 0x91e12385870866 0x208c46f81dd06c5))) (q (q (w 0x21d4148866b0faa 0x76c0c343638d46 0xd8c498890511b2 0x21d4148866b036a) (w 0x91c11b86a310c2 0xa4443a88610c52 0x6d42a286a30d52 0x13642c285730cd6)) (q (w 0x220a0c3c58102ce 0x43c023831911ea 0x1f543fc86a9105a 0x117c50285d2848f) (w 0x1e412385f708ba 0x1bcc3fc87c70766 0x1a8c430875d0e56 0x48a123c6a9105a)))) (q (q (q (w 0xa6412641239316 0x21840c68247120a 0x1e92123c1d30d46 0x1654274429184fe) (w 0x7c40e584ef130a 0x24c4482817b0532 0x87c123829109f6 0x1614289886110e6)) (q (w 0x7c626c86a310ea 0x1d0c1f780d713f1 0x110c351886110ea 0x13bc147874486c7) (w 0x144c294837900ba 0x13ec4f58861120a 0xa3e33386a310ea 0x7c41b1829109f6))) (q (q (w 0x21d401588610b0a 0x161412341f18d46 0x1e9414f87c6848f 0x161414742918b0a) (w 0x13cc2c582470522 0x48a123c6a310c2 0xfbc54e814d04c6 0xdcc21185850ece)) (q (w 0x162421282470a32 0x7c427985591462 0x1a8c43a88610056 0x15cc335845109b2) (w 0x48e0c3858102ce 0x205a0a6c1f90b31 0x202415541678a3a 0x48c29e4187830a)))))) (q (q (q (q (q (w 0x7c64f3848e8247 0x91e488856b05f5 0x25404783190665 0xa4649f8798851f) (w 0x21d4430891103e1 0x2ac0ad89ac86c7 0x19742f283a908fa 0x14c41b185cb0c92)) (q (w 0x165c2cd86e90596 0x74c18c84971122 0x162a0adc4250886 0x143c49681d383b6) (w 0x16042c2869283b7 0x11643e841238246 0x1f0c11487a086c7 0x1d3417f860886e7))) (q (q (w 0x1176009869086f3 0x29b2247c3bf0f5d 0x1043f144e98806 0x4a4095824e8a7b) (w 0x249429783908253 0x1d843e4893f13ce 0xe2c02083b300f2 0x2144430882d108a)) (q (w 0x125c35186a910ea 0x48c55d853d0ae6 0xe442cd412b8b0a 0x15242a8852705b6) (w 0x210c34c858b06ca 0xefc428886112ea 0x15cc35186a90d42 0x1f7c37787270eb2)))) (q (q (q (w 0x1f7c4bc84390a0a 0x1374195812b0ff6 0x4ae23b81231576 0x1e8a16dc27f0ed5) (w 0x76c208436584fe 0x166c29185310ec2 0x211443084970b2e 0xce424a41db90ea)) (q (w 0x43c50f83e701b2 0x1e9a087c3fb087e 0xd94020833984fe 0x1374095810f0723) (w 0x43e091859f1576 0x1a8c25b889103b5 0x1bd439687f50ae6 0x25e2095c0410ec2))) (q (q (w 0x3be3fd87df01de 0x43c077812b0a79 0x1df2077c1231576 0x21d4145802b034e) (w 0x15cc02084970d46 0xfaa015c0410672 0x11e421a85490a4e 0x21844ba86990b12)) (q (w 0x15cc28286a30d52 0x1fc437787270eb2 0x149c16281968257 0x292c2cd8435086e) (w 0x218434c85890b2e 0x4ac2b985050d46 0x3bc01587fb0fe2 0x48c55d84dd021e))))) (q (q (q (q (w 0x3be2c0868e8057 0x266a087c1ed0885 0x48e20480d502ca 0x4ae492825b0f55) (w 0x1f2a0d3c4971259 0x19bc25441db924a 0x19f20f6c497106e 0x21943e143399162)) (q (w 0xcec27d898a87f7 0x110a208c8d106e2 0xfbc35682510316 0x125621987de886b) (w 0x16242c6829b101d 0x51c0a78102896f 0x137624f851e828f 0xf7a28fc1650919))) (q (q (w 0x49c033436986d2 0x57c3bd412783d6 0xe641ac43df8fe6 0x1f242da87848ab3) (w 0x262c15e86108b0f 0x22ca15ec22f0536 0x275c48445958866 0x14a43f0459f845e)) (q (w 0x172e29487d48b83 0xc643c8859f0f6d 0x172c1828529077e 0x4644d943058b82) (w 0x1f343de87ad077e 0x166208cc7870faa 0x1efa2cfc66b060a 0x21d40e782ff0422)))) (q (q (q (w 0xc1408c889f0ce2 0x249208cc66b0b3e 0x4620e7c7bd0b96 0x46601584d709aa) (w 0x8463df85c11249 0x13fc332883b11c1 0x9ec4c2430585fe 0x5ec1fb86248b3f)) (q (w 0x15ec205843113de 0x1e4456d85990b3e 0x84433582ff060a 0x135c26a8119039e) (w 0xa6c0bc41198056 0x1fe43ef87d305fe 0xac26a81190f8a 0xf9c2ab80488233))) (q (q (w 0x46421f83fd0916 0x170448b41198056 0x116449d41cf8fba 0xbfc47b87f30676) (w 0x172c1b185968423 0x13540e78211060b 0x241a0e7c1190056 0x1f7c3e984fb05fe)) (q (w 0x13540e787f10ff2 0x1720e7c1190056 0xd04338871107e2 0xd8e294833c8423) (w 0x7c443643f78232 0xeec50582fd0d62 0x1d7439586f30ef6 0x79422c83190f22))))))) (q (q (q (q (q (q (w 0x1164448815b12de 0x1bcc395875d0fe6 0x73c18283f70f8e 0xac26a84d70232) (w 0x1f14542893e82b7 0xa0a08cc11902b6 0xac2ce815b86c6 0x201c3bc41cf8232)) (q (w 0x1e8c17f87df050e 0x1f4c14d827b02f2 0x73c3e2878f0ff2 0x4642ba85550092) (w 0x46601584d709aa 0x223a0e7c1750075 0x93c12680b902f6 0x102c2bd41e585fe))) (q (q (w 0x35c202814483e3 0x4662c08118828b 0xc1602082110ffd 0x14f43eb82ff0ad1) (w 0x52435643638082 0x10fc1fe83e68777 0x4642c0830487ef 0x1a3c02082ee860b)) (q (w 0xbbe08c83050b02 0x46417780410ab9 0x4642c08362860b 0xc16015830509b6) (w 0x1043eb868f1141 0x2a6c0bb86b70ce6 0x1bc402483f71282 0x46454f85810a2a)))) (q (q (q (w 0xd8e015830505de 0x124245c5810a29 0x136c551808d811a 0xc14177811906c6) (w 0x81c3c742ef8056 0x16043fc868f09ee 0xbbc3e281190ff6 0xe9c4d68598860b)) (q (w 0x13e42a4811f0542 0xbfc34581790d9e 0xc1426d87d30682 0x1d6439386ef0cd6) (w 0x1fe434784f70fbe 0x1f1408c87fb0b02 0x1f4a150c02b05de 0x264c509807709b6))) (q (q (w 0x1fec14f89890d6e 0xa843d185810ff2 0x1f7c3e281190056 0xd0450842a185de) (w 0x1f4c3fc868f075a 0xac18284db0b02 0xbbc08c87fb0a0a 0xdec1ca8ad2860b)) (q (w 0xfdc04689fb0092 0x1522046c43f07fa 0x1f4c4ba83ad01de 0x1dc0bb84db0d72) (w 0x2343f883050f46 0x1fec3e2802b0a0a 0x23608c82ef0542 0xa862b6882b049d))))) (q (q (q (q (w 0x2ce059812501b5 0x49a06dc58102b5 0x2cc12782511556 0x36c249886c8167) (w 0x49406d87f0824b 0x496114859481b7 0x15e2045c9730115 0x36c04681278b3a)) (q (w 0x56e253824881b7 0xcfa177c2810edd 0x1f7a182c3110746 0x3bc49243638a7a) (w 0x102c2be40ef81b6 0x36c0778aa0872b 0x3be4d387dc81b7 0x9521d3c9a70eed))) (q (q (w 0x9cc3b5425582f6 0x102c2bf44a784d6 0x13e622c894689ef 0x1ed229ec2ff0f79) (w 0x28d44954297852e 0x155605081cc8a93 0xb9a2abc15708f9 0xe6c18542e786ba)) (q (w 0x15d61dc88c08ad3 0x21522cfc229117d 0x27ac34d45e5884e 0x17d64cf85f48bef) (w 0x27a22fec02114cd 0xf0452f4611933e 0x199e4ff8a388c67 0x17f22fac0210be9)))) (q (q (q (w 0xee44ce45fd8782 0x9f43b6466f8812 0x1a0e4a687928cfb 0xa82348c9531289) (w 0x2144430863d0b72 0x16e622887048543 0x1eba349c5810d25 0x15f234dc7dd115a)) (q (w 0x1afe20686b589aa 0x28ba374c40d10e1 0x1bbe01a80310066 0x2de06680e5016d) (w 0x238a072c3bf1151 0x125c0f2470d8c7e 0xe401d82648eb3 0x1d7e30a82648073))) (q (q (w 0x1d9e13582710f01 0x98a166c2cd0ead 0x12ba352c2650d4a 0x13ec3d244af9012) (w 0x172c12d87ac8eaf 0x114434948098fa6 0x71a06dc58501b6 0x174a0d0c21d0342)) (q (w 0x876379872b0eba 0x1f7a349c67103b1 0x25443d145c18b82 0x9e613c87b49047) (w 0x20ae3bc80410ef9 0x13ba417c4fb1235 0x135c27b44ef893e 0x172c3e944f78b3a)))))) (q (q (q (q (q (w 0x129e253867c8b97 0xe5e1cc8397097d 0x19f6262874f097d 0x15023a7c5210fc1) (w 0x83626284bf041a 0x131241bc9170fe5 0x1f52422c03b007a 0x1f8a42ac7d70a42)) (q (w 0xa043c9474f8e9e 0x824260485b8efa 0x7fc2604205840a 0xe7c25f41ff8406) (w 0x230c00842098736 0xe7e5068a128737 0x5a2431c325097d 0x221c35641298252))) (q (q (w 0xe5c178867c82d3 0x14844c887d48cfb 0x6943a9890c90cb 0x14ee29d8a56910f) (w 0x223e20084db0aed 0x22a63d982730eed 0x101440380490af9 0x101453680d7021e)) (q (w 0x22c613d8768821f 0x12fa459c1a50445 0xbc425f48bf8616 0x230e27d88009183) (w 0x15ca46fc9050f8d 0x6340e4405980b2 0x1141a141c9843e 0x87e33c8832808b)))) (q (q (q (w 0x1f721a1c04314d5 0x134429d46799032 0x20ce01881b88a77 0x1ecc3f984fb0579) (w 0xbfc3ec48e38f86 0xd401888fa91cb 0xd401886d491df 0x23ce07482628dab)) (q (w 0x23d63db822f0f8d 0xac64ff82b10ccd 0x28d2333c4d10af1 0xa6c3cc48f78932) (w 0x14262848a4e91f7 0x4ce099811309d5 0x1dfa275c7630ebd 0x264c509475f84e6))) (q (q (w 0x81c35b87910f0e 0x23943f249079316 0xba629082e891cb 0x36420289e30209) (w 0x28c08d882081b3 0x17241e4843c9043 0xda411f82ad0c7a 0x218424c88d9120a)) (q (w 0x21d4498817f030a 0x6240ce81c482ff 0xefc32b83d6830b 0x8fe02087ec8313) (w 0xab62b9884b1105 0xc7a1e4c72508f9 0x26f41f981b9000a 0x6e62d88621077e))))) (q (q (q (q (w 0x4a218fc39706b1 0x24cc1314129828e 0xf0c229859b0576 0x231c35641478c92) (w 0x188607c86dc86b3 0x221a0a3c341028d 0x35c1ac46dd89a2 0x98406e89cf0fc6)) (q (w 0xdfc1a7435984c6 0x38c2f0862f0b56 0x26f405383850272 0x209c31d88a701ca) (w 0x106420d88190c82 0x2064172863b0c32 0x35c06687e30072 0x1bd439686ad0172))) (q (q (w 0x95c07883c308a6 0xd62053c429028e 0x21b431d82bb114e 0x21dc13040e39032) (w 0x38c05c8251039e 0x5421484530fc6 0x11dc053838f0032 0x9840948104814f)) (q (w 0x6642be81bd0382 0x1fea071c0d7080a 0x38c3f1893b0dba 0x10a405386e90fae) (w 0xd12053c45308ee 0x5d41ce41298622 0x160c48d41398032 0x6f61df8934828f)))) (q (q (q (w 0x22e20e0c2c10f61 0x11840e042e585fe 0x1faa1a2c5990b2e 0xafc544435989f6) (w 0x17862648126870b 0x1f7240cc46113e9 0x34436484b877e 0x1ebc42188f10b26)) (q (w 0x24bc38786d70e82 0x1974430865f0c7e 0x196e0af847d0cb6 0x1eca43bc8d90fc1) (w 0x160c3f948c79156 0xf52497c8d91237 0x166a499c7dd1022 0x147419e49358382))) (q (q (w 0x251e00c839c9283 0x1eaa19ec5850679 0x16624a4c93f0b0a 0x22b43d841c18382) (w 0x254e2c2812a92a3 0x161449049678a3a 0x178445688a892e7 0x10a44a487b092f3)) (q (w 0x1784454897908b2 0x1784219869a9293 0x13242be8949080a 0xcec47b841092f3) (w 0x8bc4bc884b0b02 0x195c2c2837106b6 0x15f44a484050bc2 0x5c36648f78992)))))))) (q (q (q (q (q (q (q (w 0x98413181ab0776 0x5a21ddc2b71112 0x982058c6ad0162 0x2c41cd81ab029e) (w 0x19453d439b8992 0x6ac0b48017063e 0x16041cb839b04ca 0x161405988870846)) (q (w 0x178421288f70cae 0x132444383bb0992 0x178447b86570b0a 0xcec10f841082d3) (w 0xec17884bf0a3a 0x108c05b85810696 0x6b40d5888905aa 0x1614212826504c6))) (q (q (w 0x4e435640b78cae 0x2ae209cc69d04a2 0x99413180b7035a 0x16142be813901f2) (w 0x17840b488870cae 0x221a05bc8f70992 0x4e647b80f98992 0x14dc0d588630075)) (q (w 0x26407686a504ca 0x2dc09c86af0992 0xa1c3c5416991ee 0x1dda10fc775035b) (w 0x87c214878d050e 0x2dc09c80990bc2 0x894552826285ab 0x6ac178803a844b)))) (q (q (q (w 0x250401dc4c1097e 0x5a416a8585044a 0x2dc04c81390d5e 0x1784264842511ee) (w 0x178428e833c816f 0x23041cb88be8273 0x4e634f84c90272 0x6bc11283e10869)) (q (w 0x108a0b4c6af010a 0x10d41f0858503a2 0xc940b484730d5e 0x6425f84c105da) (w 0x21fc1f0842282d3 0x93404382510b0a 0x12fc0e785690616 0x1abc34f81690982))) (q (q (w 0xe740d5895282d3 0x6be34f86af108a 0xf842c282250255 0x6400986af0d5a) (w 0x147429b8539035e 0x13242f0813902d2 0x1db209cca090132 0x5a623e88ad02be)) (q (w 0x187c1f941af8cbe 0x1c941e181af0c96 0x1c944638725126a 0x374016821e835f) (w 0x192c2cd82bb04c6 0x23a41ef41cf8cbe 0xfcc18886b3136e 0x74623e89930c96))))) (q (q (q (q (w 0x87e2c682dd0b35 0x1dd41e181d10d6e 0x73c23e815f0ee2 0x1a7c09c81af0e4a) (w 0x13242f080b70132 0x19f41f182f2839f 0x24a416780390d5a 0xfcc06e831104c6)) (q (w 0xe61e186af005a 0xe432483411235 0x73c3f3893f0f86 0x178409c8725035e) (w 0x282404c84c9016e 0x23640a3403981f2 0x1974430870510da 0x26401c8169016e))) (q (q (w 0xe44548459016e 0x2c201cc5e10132 0x2434130826302ea 0x21b414c82bb049a) (w 0x2dc32e88610b1a 0x226c13140f98072 0x1d4c13041398162 0x1d8a0b4c1ab028f)) (q (w 0xb3416781af93ca 0x4e448681a510be 0x57c49f876f02d2 0xe420780f908fa) (w 0x13242f080b71412 0x123c32d876c81f3 0x2dc01c88ab01f2 0x178405b892e81f3)))) (q (q (q (w 0x37442f86ac8273 0x192c33c89bd0172 0x5a409c86b70c7e 0x1ecc3ee893f0f86) (w 0x2dc2f088ab01f2 0x3207cc0390992 0x10642c4859306c2 0x210c35b87e70b36)) (q (w 0x18ec31f85850c32 0x204449f88b90f86 0x1c8c3aa87dd1096 0x187c07241398dd6) (w 0x93c05c858310ee 0x2dc01c858d0532 0x2a5c49c41cf8992 0x19220e8c7bd0f7e))) (q (q (w 0x24fc0e842258956 0x73c46889b70622 0x2dc01c80f90d3a 0xb040dc41cf8992) (w 0x27d412f86d50d66 0x243431041d188b6 0xaec0e8869b04c6 0x245c436826f03fa)) (q (w 0x18fc32586611386 0x12cc0e786b70d76 0x3e434e813901e2 0x178405b8a090072) (w 0x4e62c187be81f3 0x17840e7c5850e49 0x5401d41d181f2 0x4c444384230d5a)))))) (q (q (q (q (q (w 0x944059824f03d6 0x204428e869d1152 0x19e445c80b9124a 0x1f0c35b863f0e4a) (w 0x116422887dd07f6 0x132405b803903a2 0xd3a01cc5e101f2 0x28431980c7070e)) (q (w 0x28c5234005800a 0x31e2d2863c8077 0x177c01d80c90482 0x46c1b588eb0b5e) (w 0x29742c483d503be 0xee43088510782 0x1f6c17f86571301 0x46e2c187c081f3))) (q (q (w 0xbe4098c5fd0b2d 0x90644588d483a3 0x15ec2be84d70b45 0x109c229893a849b) (w 0x13ac1388a4484df 0x193a16ac8290922 0x36c2c284c302ce 0x167422e844b0c26)) (q (w 0x291401e861505aa 0x44009800f09d6 0x135c1388490807b 0xf601e84eb148a) (w 0x59e2ce83fd0afd 0x96a16ac4611285 0x245413442dd8dee 0x185416e86970dee)))) (q (q (q (w 0x4c01e801b0ec6 0xd1a007c011001e 0x2912008c3b909b2 0x3c05a800904ea) (w 0x2427582d68013 0x10e428085888013 0x4e282893c801f 0x6e4a288950b4d)) (q (w 0x1e2a01ec2ff0ee1 0x134403b40b584f6 0x7f42cd42698992 0x10c00842d78b2e) (w 0x10a44ab40118812 0x1df43fa845302be 0x1c5216ec7ed0f4e 0x14dc00442f38646))) (q (q (w 0x102c41f433d8a72 0x694266886e8697 0x20c040800886d7 0x1484401407f80fe) (w 0x20e37d87ee8103 0x1dea1c3c4550fb9 0x26bc278439b8a42 0x288c49e439d8b02)) (q (w 0xb242cc43bb8852 0x222c52d42c98a62 0xae21fdc31307bf 0x94412786ad0316) (w 0x16742c181a88317 0x1f9c3ad87748573 0x9742d6440f8f3e 0x116e15d890c886b))))) (q (q (q (q (w 0x6e3fd801b0fa5 0x176441c824307b5 0x1fb2121c9930c7e 0x1043e9445d81f2) (w 0x1ec52e44738fae 0x18fc03dc86114b6 0x1e5a248c65f0cba 0x168a255c79f147e)) (q (w 0x130e2bc857d080e 0x288c2c444eb89a6 0xb46168857c8a73 0x4b22b4c4cd110d) (w 0x1b443f640d581aa 0x26ec132412d8f92 0xf43b9457f84c2 0x18f40b784b8807b))) (q (q (w 0x13ec3c844a18942 0x184e45b868c8bfb 0x1e1a30ac4610fd1 0x1f0230fc79111c2) (w 0xf0c3d84621857e 0xe1e1c387da8c67 0x98436680150361 0x28743b4464f84c6)) (q (w 0xc644ac88da8cb7 0x9f414387808cf3 0x1a34458876a8d1b 0x23ec50d87808d2f) (w 0xf7c46a46af8f4e 0x92c15943df8cae 0x19f2097c12f03d6 0xe642a08559010a)))) (q (q (q (w 0x92c460831e8497 0x1ebc3a788168497 0x1df413987b88567 0x1ecc09a87ac863f) (w 0x1ef21ccc7af0f72 0x1efc3e187c9026a 0x4d647a8399045e 0x1eda117c2b30f7d)) (q (w 0x101c02342b38732 0x15062d185788733 0x19f601c855989a2 0xc2c10646b381b6) (w 0x121c0598423072e 0x5c3598485080e 0x13442bc80390b0a 0x92a00bc0db0db2))) (q (q (w 0x2cc211420d86a6 0x11c47c807f041a 0x16142428407090e 0x1b6426885790072) (w 0x13442bc85a301b6 0x5e00b80db0072 0x1dba059c9d1126d 0x9f43be839b124a)) (q (w 0x2ce00b85850166 0x1dbc3bb81250ed5 0x116414841258ee6 0xefc2ec837304fa) (w 0x83407787be841b 0xa0c24c84fb024a 0x20fa077c4110d6e 0x36c2c280ef080e))))))) (q (q (q (q (q (q (w 0x1e5a059c0170166 0x129c077c76b04e6 0x6460f38190824b 0x69451388c5128e) (w 0x13440598047024a 0x231200bc01701b6 0x1f0a059ca270322 0x8bc2ca89cb102e)) (q (w 0x20da09ac1350566 0x1ffc19d87e110ca 0x161437881350932 0x64620586d8826b) (w 0x161428e86dd0255 0x21b4471412b81b6 0x1164425420d870a 0xa0c38284990a92))) (q (q (w 0x41c21184250cea 0xc2c1788107841a 0xe42dc8087097e 0x4ac2688585026a) (w 0x5c06d819101b6 0xe41cb8106810f 0x21c0048191026a 0x36c26880170b0a)) (q (w 0x36c26880090412 0x68c4cb4087810e 0x41c43e8086820f 0x1a7406d84d10256) (w 0x1b6200bc0db002e 0x11643d94087880a 0x21c0d28124820f 0x1344059412b802e)))) (q (q (q (w 0x2cc4b384c08167 0x11c268812b128e 0x5c04386d90802 0x4ae4ef84b08167) (w 0xff405980390a81 0x2ce00b84d10db2 0x5c09ac3fd0af9 0x6ca0d1c0b30366)) (q (w 0x14540d1804907ee 0x23f20d1c0b3002e 0x21b406e87b70326 0x19cc1fc871d0972) (w 0x6ce22c86b70c96 0x24441fc813f0439 0x1742104c9930c96 0x21b41048a01058a))) (q (q (w 0x1bcc3ae872b08b2 0x6cc4cc82ab0413 0x2324104420d8632 0x2632104c4590ce6) (w 0x15fc132826101d6 0x68410484b90326 0x6cc45686990f6e 0x5c08780470ef6)) (q (w 0x14a40d184d70cd6 0x172c18c85310a5e 0x10142be40eb8166 0x2614106877b0367) (w 0x14a4297853101d6 0x68c26b866b002e 0x27da075c0b30b96 0x1adc15d86e50c96))))) (q (q (q (q (w 0x21b2104c8130b36 0x19243da83f9004e 0x8243d18341115a 0x5e2013c45909f6) (w 0xcb41628197054e 0x12041d4886d086e 0xd040af865d08fa 0x82622c810f0ef2)) (q (w 0x19840cb815d0901 0x1aec16282fd065a 0xa94409859b02f2 0x9c1048985030e) (w 0x13ec296852b002e 0x172c059852908b2 0x9e0598017145a 0x14a401381670fe1))) (q (q (w 0x68c26b80b3002e 0x5e626b883c804f 0x61e00b83fd0346 0x36a104c9cd0fe1) (w 0x1004168420d8966 0x92e06b8a3c845f 0x1bc2141c5810345 0x16143e442b38b02)) (q (w 0x102c45687f485a3 0x1f2217ec7b90af6 0x1adc46485850c22 0x214431f87ed0cba) (w 0x1714541825f014e 0x1bd42bd840b0fea 0x26a43f182ff0e5a 0xbf617e89a10fae)))) (q (q (q (w 0x906219824104bd 0x1e9c12081f10fe9 0x1f8c3eb82ff05fa 0x157217ec9a91342) (w 0x1fb420585850db2 0x8dc17e842b0b46 0x6e21a9c3bf07aa 0x1adc358864b1086)) (q (w 0x297416082c50586 0xa941df846110d2 0x1614275855c86e7 0xbfc3eb83730fda) (w 0x3c43b0872d06a6 0x1bc21a9c2370966 0x9ec3c943738b06 0xd4c3f18411810e))) (q (q (w 0x1fb4053814486a7 0x1a74043810f006e 0x171445c44238f4e 0x1f8c34e87d705fe) (w 0x108e1a987f50846 0x62a242c0dd0059 0x1fb4082858502ca 0x22e41ec842b0172)) (q (w 0x1f5c3f18a9905fe 0x108c20586d9006e 0x4161a987a70d3a 0x4144ad848914d9) (w 0x108c20586d9006e 0xbf41a987a70d3a 0x1fb42428100820b 0x1a7408780d7006e)))))) (q (q (q (q (q (w 0x21c082863b114e 0x62c20887a68317 0xacc3f6418b8816 0x1e9c40982a514ba) (w 0xb8a159c7e30d6e 0x17442f9821302c2 0x10e423488eb0b8e 0x12dc15f829b127e)) (q (w 0x1d8439686f50f92 0x1a6410c86450b76 0x1a12109c63f0d6e 0x11842158869058a) (w 0x84c2c287ed0e86 0x210c15986d90f26 0x102c0c587e31532 0x3c43b0872d08ee))) (q (q (w 0x1904413863b0966 0x416082863f0d6e 0x41608285a305f9 0x1f220c5ca83127d) (w 0x36c3f642138da2 0xae2109c1050426 0x1fb42bd82b388c2 0x414109840d01b6)) (q (w 0xbf405387f485fb 0x29e08280db0fda 0x1e4c053827b0f4d 0x96c2c1868e814f) (w 0x29c08287b90426 0x16043f640a78dd2 0x160c3e482bf10d2 0x1bc434788d28427)))) (q (q (q (w 0xbd43eb87fb0426 0x4b2109c105014e 0x1fb423081050572 0x84c4d485a307ee) (w 0x51601b8144825b 0x1f242bd82b30b45 0x41406d87ed057e 0x41406d87ed10d2)) (q (w 0x102c13787f48427 0x1f8c06d87ed0426 0x1fec05387d7025a 0xefc42140a7820a) (w 0x4b64c58370820b 0xfd446d80e10ee1 0x1df2070c29705a6 0x84e05387a704fa))) (q (q (w 0x1df2137c2c10f2d 0x24fc5674297814e 0x27243f442b38b2e 0x29c16e42b98fda) (w 0xb76213855685a7 0xbf63b98a5d0ee9 0x1fa00ac01501d9 0x33c03f40cd819a)) (q (w 0x1fe069807e819f 0x622069c0211041 0x125c33c40ed879a 0x214401d8a5a8313) (w 0x55622f81548077 0xd4e29382c30b31 0x10461a98a690ba5 0xcda02fc3b300bd))))) (q (q (q (q (w 0x166219bc7c108a2 0x3c475800d14a6 0x25fc2ba400f8432 0xec431b85ec8847) (w 0xb7423d810b06fa 0x28408a84230f86 0x1ef4230841b0832 0xf5417a82ff0602)) (q (w 0x192c30c866114b6 0x1adc35886bb0c7e 0x1efc21583c10a8a 0x42c03a834e822b) (w 0xf0420d8419000a 0x197423185f4800b 0x179c31680050c3a 0x236410c859311d6))) (q (q (w 0x1d1447882f9022a 0xf3419585450db6 0x1f0c21483d514b6 0x77c14e40058782) (w 0x16342c4836106fa 0x1adc464841908f6 0x214431f86190cba 0xe43e280050c76)) (q (w 0x10a42a286db0e8a 0x11dc1e0832b0f86 0xf0421383d50a7a 0x141c0c089be800b) (w 0x4561b4874680eb 0x77e33688591171 0x118414ec42b1275 0x1ef435f82b285bb)))) (q (q (q (w 0x1efc3e0846105ba 0x2a7a1b0c7c501b6 0x1ef21b4c40700c6 0x1f043df836905ba) (w 0xaca16ec0db0f8a 0x1e6432f863f000a 0x11540af875b08fa 0x1dbc16e87c3084e)) (q (w 0x36c3e083c106c2 0x9ec3cc40058f7e 0xb7612687848567 0x46415b88890c9d) (w 0x1674159810f0afa 0x6d455080050af6 0x21b41f881888233 0x1f041e1822f0f7a))) (q (q (w 0x16743e184590232 0x2a843e280050af6 0x2a842bd859d05ba 0x280453485d08233) (w 0x8be35b869908b2 0x99215bc27d0f31 0xfe444180dd0326 0x14c4117864b0ce6)) (q (w 0x116418c89171122 0xff420087c30f7a 0x1b6c3a287130232 0x1c1408cc7c5000a) (w 0x21a419b42dd88b2 0x1408c83850e0a 0x2a8416e87c30b3a 0x160427f87c6866f))))))))) (q (q (q (q (q (q (q (q (w 0x11c43e083f705ea 0x19c433b88750bde 0x125c3de83191212 0x1f1400281190f56) (w 0xb743e18785066e 0x1f0c1fe859d0dc2 0x16550800505ba 0x46622986470ca9)) (q (w 0x9f43b742dd8852 0xacc3c243378f32 0x192c06f880c8567 0x149c0c086b70b8e) (w 0x86c344812b0b16 0x1ae434c841081bf 0x149c534880c86c3 0x25d403a85870b8e))) (q (q (w 0x203c4358361104e 0x1d14389843b0872 0x1f0c2f087c90db6 0xda63de8785000a) (w 0xda421582830f81 0xa0e00287c30bc2 0x15f21b4c6d90d91 0xa0c267837d880e)) (q (w 0xf340a880050f86 0xa0e143878482a3 0x22cc48c853b0f8d 0xa0c26888ad0f56) (w 0x1514002876f008e 0x1efc1c787c30656 0x15da1c7c54502a2 0x1420084cf0b46)))) (q (q (q (w 0x1efc1c787bd0a8a 0x13ec257438f82a2 0x22ec0a988df1062 0x221c2c082f50f8e) (w 0x2dc3e184290f82 0x141c787c90992 0xf9c20282ee82a7 0x1094443878502a6)) (q (w 0x1426480b70f32 0x5443df838f0f92 0x2dc135879882a7 0x1eac1c787c9000a) (w 0x1b6415940b782a6 0x5443df80b707fa 0x159c2584153800a 0xd8406f88270532))) (q (q (w 0xf0c217842d10d6 0x14fc3e385810f82 0xf9c53682f50ede 0x109436d87450e26) (w 0x1f2428286d90f0a 0xff40a98005107e 0x2de05b81510f7e 0x99406fc14f0029)) (q (w 0x53c4c7415184c2 0xa0a0a9c26104ca 0xbbe002876f0db2 0x163a1c7c1ab02a1) (w 0x11ec32e8861101e 0x7ac22187c108a6 0xf8412782510532 0xff43e183ad016e))))) (q (q (q (q (w 0x1a7c3de80390f92 0x69414143b1800a 0xe3c1f7807f02a6 0x143b782ef0762) (w 0xa0c20288068507 0x36455580668507 0x664519803703d6 0x2312177c69f010e)) (q (w 0x1a9c268890d14c6 0x93c12881eb071e 0x1a7c17780470072 0xa1c3b743b1800a) (w 0xf8c36c878505de 0xa0e00282830762 0x1414183fd06d1 0xda4141832886d3))) (q (q (w 0xda634e81448653 0x141418329010e 0x1404382b28507 0xa0e14183370506) (w 0xada159c3fd107d 0xade3b780050072 0x2dc00280391255 0xbfc12f863f0d6e)) (q (w 0x102c3e182830f7e 0xada194c7bd056e 0x1215bc329081a 0x202a15bc2b71412) (w 0x2a5c15b87c9016e 0xca614187bf0f7a 0x1f0a19bc0c507bd 0x1a743b787bf09f2)))) (q (q (q (w 0x198435b80050652 0xadc40785890d76 0x133c1be8283016e 0x2972002c0050652) (w 0x11942c840b7854a 0xade29783168507 0x11ec23e83670b6d 0xca627d877a862f)) (q (w 0x271a1d8c5fd050e 0x2e406d87e1037a 0x1f821f0c2510332 0x16c0f588391466) (w 0x21d442883e102f6 0x64c18c84b90ce2 0xf863fc866b04c2 0xf8e06d886906b1))) (q (q (w 0x26a406c859d1479 0xf8a1f8c0d7080a 0x1afc3ea83e10576 0x230c38c87570072) (w 0x13ec144827104f6 0xec62fe83b10de2 0x1f821f0c4fb0fa9 0x11a428543e389f6)) (q (w 0x1d7402f87f88803 0x1fca208c4fb0a1e 0x109e22c842389f6 0x110e27d850f0439) (w 0x1fe201dc42b0075 0xf044a5445389f6 0x198c378445f8856 0x10a406883f288cb)))))) (q (q (q (q (q (w 0x14dc17940d18786 0x1bec1d7835885e7 0x119428e84fb0b32 0x9d438c43af8762) (w 0x9c42fe43f3875e 0x230c1d787190cce 0x22b438c446587e6 0x11942ce8423075e)) (q (w 0xebe37883f31186 0x1b0c20843f388a6 0xebc33583f30716 0x33e06781008823) (w 0x1bc4229c59d1051 0x3441ac44658762 0x108c41b842701d6 0xc6419584fb08ca))) (q (q (w 0x36a068c3b107e6 0x38c01b40eb875e 0xa8419483e307e2 0x10a416e864902be) (w 0x3ac1ac83c30ca2 0x3443ab84650846 0xcac1d7866b0de2 0x21a2068c3f30632)) (q (w 0xd62068c0d1105e 0xfda068c0d101d6 0xa2c00f40e38092 0x6542ea81110b86) (w 0x7ec15b8a69045e 0xa3c1c5889f0972 0x1aa44398629105a 0x15cc18c83c5078e)))) (q (q (q (w 0x19ac36186f10a8a 0xebc06888c307e6 0x12e40fd84b4803f 0xd4417b85ce81d7) (w 0x2034054862f0b52 0x7645348977132a 0x229c14784a101d6 0x22644e98629105a)) (q (w 0x1bbc35186a90d42 0x1b0c28685730632 0x34446183f30cd6 0x40200fc01f075e) (w 0xd2417680cd01ce 0x6141dc84090cde 0x1c643ab80a98086 0xf84378827504fe))) (q (q (w 0xf9422140d1803e 0x218428683270d8e 0xfcc2b9895d0d46 0xa2c068832881d7) (w 0x3461d880eb0846 0xd6414181c30821 0x20b4068802b063a 0x15cc35186a910c2)) (q (w 0x15c41f983af0cd6 0x1bc426a857881a3 0x344461801f07c2 0x11f4150865c81d7) (w 0x108c19b815f0eae 0x1bc423080eb0b3a 0xd641e0842b0cd6 0x230c1d783cd01b6))))) (q (q (q (q (w 0x28b41d840eb81a2 0x3ac1f1801f07c2 0x1bc2075c0d11186 0x7c1f0840d0d6a) (w 0x7e46180eb0652 0x187c3c740d181a2 0x204c35b867304f6 0x245c3d040eb81a2)) (q (w 0xdc1f880eb130a 0x15f435f859d09ae 0x26620289a90132 0x1eda075c4d51451) (w 0x1a4a080c7b508ea 0x1eb43db83190682 0x3ac13d87970f6a 0x3ac01c879681d7))) (q (q (w 0x492075c78304f6 0x1eca04cc0990072 0x135c04c81670202 0x134443e409981d6) (w 0x584028817081d7 0x17c42ff8293052a 0x20343468133124e 0x29a429282e30ba2)) (q (w 0x22ec35782bf0436 0x1af430585bb142e 0x1e0439e870b0d62 0x11dc002855d00ee) (w 0xf6405f85a480a3 0x4064c9863f0952 0x14144b780511315 0x1c02028c55d000a)))) (q (q (q (w 0xbfc27d88b910a6 0x5c6107820a82c3 0x1e920cac5830fd5 0x21743d341c38b06) (w 0x158a105c7ed052e 0x15520f0c20503c2 0x4f2001c0cb0006 0x4f614185d114a6)) (q (w 0x1c02102c4d31189 0x9c43da420f85fe 0xff4071857c852b 0xbb6267868e85bb) (w 0x36620280d90495 0xca63ea832d1329 0x16ac1a781090839 0x8742d8880d0c62))) (q (q (w 0x1d74379872b0506 0x872196c49b0ad6 0x604196842f0506 0xeac19484a90962) (w 0x192c4ba8619089a 0x1adc35c86b11326 0x872194c7ff0faa 0x1a64217842d14d2)) (q (w 0x149429383290b12 0x1bc43ff87910fd6 0xbb426885210653 0x4f4475432d8d1e) (w 0x162434c842f085a 0xe2e3b086f50e5a 0x56408480bb0241 0x23ac2d682a9085e))))))) (q (q (q (q (q (q (w 0x5f40c082f70baa 0x1c044888283027a 0x1adc35d89931262 0x1fb4296852b0716) (w 0x1d8414b87d70f26 0x1bc4196872d0dea 0xbb426883290932 0x115434840bb8d1e)) (q (w 0x1bb2084c4290b12 0x4862c486bb0cc2 0x1984489821713e5 0x56635c86bb12ea) (w 0xcec1f384050e6d 0x11dc4d88121084a 0xbb428a80490de2 0x12605d868f09a2))) (q (q (w 0x27fc2e889ad1145 0x1d4475417d8562 0x5f435b89930202 0x26441df84390876) (w 0x60410e407585fe 0x21ec49f812b08d2 0x1443284390876 0x38c3a7858505fe)) (q (w 0x149c29280490fe6 0x13443ff87d50f22 0x2ec378851505da 0x279c06940498d1e) (w 0x1ae417d890f0b16 0x209c11988590c56 0x237438085d70cda 0x12643a78a9905fe)))) (q (q (q (w 0x34e29087610e5a 0x145406980e30315 0x1e4c01f80bb0de2 0xbb43eb868f09a2) (w 0xb440248521052e 0x12602485210176 0x2ee3f685210fd5 0x2652069c93f0009)) (q (w 0x1242bc40e38622 0x22a080c4770b46 0x1adc485408b8676 0x1bb423e854701ea) (w 0x12409a40f588b2 0x4d629081010fe6 0x2ea0bec2870735 0x101c0d188650856))) (q (q (w 0x1d3c0be87910db2 0x1a3c08087f3026a 0x22c4e540bb8a42 0x1484206840b10aa) (w 0x15f2045c3cd0176 0x22c2be41018092 0x1014080408b8092 0x22e05d808b0e9e)) (q (w 0x12408083fd0a81 0x1ab405c86168177 0xc840758a9910aa 0x1a3c28e8019097e) (w 0x1ffc24c80490e9e 0x2e446e41018116 0xbfc04488b30d5a 0x101c42a80470616))))) (q (q (q (q (w 0x1d3c188807d0fea 0x1ffc24c80490afa 0x2ec54c86f10202 0x22c053868f071e) (w 0x124347851d097e 0x1f6053831e8093 0x2742024c08b0092 0x22c14b804904fa)) (q (w 0x22e11289f48093 0x1205dc59d0cb1 0x2e412741018b06 0x884032839c826b) (w 0x11ec18289f480cb 0x1fa20bec8b905ea 0x2842d541818082 0xd3a050c6cf07b6))) (q (q (w 0x18bc050835d05f2 0xb5c292813b101a 0x1adc31f85970b36 0x28620d85050b12) (w 0x36c0c5c0410c29 0x1434467837e8347 0x68c23087ec842f 0x64c4c141a381b6)) (q (w 0x8962c180488443 0x68c49f80050b2e 0xbb64a9834485a3 0xb4616884cf0985) (w 0x12217bca3f0f5d 0x1242cb42fb8b02 0xc7e13d879e860b 0x210413143298f16)))) (q (q (q (w 0x8cc34a432d8ab6 0x21242a84233893a 0x126c21a433b8ae6 0x8a431e86fd0d8a) (w 0x4340b9859e868b 0x18341a285eb0c02 0x5dc03580690096 0xd16114863d10c2)) (q (w 0xd1406084a50491 0x21840bb86070c7a 0xefc114829f0856 0xcea1a2c86112be) (w 0x105c31e433b8a0a 0x22121bfc49706bb 0x1014126438b90c2 0x135c13e81670e6a))) (q (q (w 0x9fc3b2827b0e72 0x1d82126c3450e9a 0x936430824d102a 0x218413e8815052d) (w 0x1f9c27b82fc868b 0x1604430829f016a 0xf3452c827d14ba 0xc2a17ec861053e)) (q (w 0x15842ce86570d3e 0xbc41ce839706de 0x14d44db84f10b02 0x59c39442f18992) (w 0x29821b7c34509ae 0x8a411b80b506fe 0x344178889d06de 0xafc0a581cb068a)))))) (q (q (q (q (q (w 0x235440984f30c1a 0x204c068858110c2 0xd743ed40b590c2 0x2d43ef80db092e) (w 0xd1406882fd05e2 0x13cc0a5889d0396 0x8a440982bf11aa 0x43205ac60d10c2)) (q (w 0x7540a541cb80e6 0x22740e5817283ab 0x18f4086813b0296 0x183411483cf0182) (w 0x15c14f858d02ee 0x304063417390c2 0x177c3018003079e 0x139c2d785cd11d6))) (q (q (w 0xdb408e80d10556 0x1cb40bb858d050a 0x93430688611006 0x924010838b016a) (w 0x31e3038229053e 0xc0e6842b02e5 0x17342f685df0c06 0x8a4155825d0b5e)) (q (w 0xdb4010824d0c1a 0xa7c2c6811d02ee 0x181c14f824910c2 0x21840bb80d109ce) (w 0x16942af40038452 0xc14280bd0e62 0x8405a824d0c7a 0x163408e817706da)))) (q (q (q (w 0x8a414f824910c2 0xaac2d740038c0e 0x5dc1b6824d0bbe 0x2f6430829f0b1a) (w 0x10f20b9c4171449 0x104c04141cb864e 0xa4c4d6852f0396 0xaac1b587fd02e6)) (q (w 0xa0439887bb0f2a 0x2f4065828504da 0x34400183cf014a 0x8405a824d0c1a) (w 0x4740bb836d018e 0xa7c12488610b1a 0x752001c6070452 0x2bc08680730276))) (q (q (w 0x18341148905039a 0x173430185af0bda 0x16341b6824d0046 0x21840bb81dd053e) (w 0x129431e84170006 0x52c44e816b022e 0xc3068229057e 0x21840bb829f0b1a)) (q (w 0x8e392817c8007 0x11f2039c581030d 0x160c3a240838906 0xde2057c98b014b) (w 0x2ba05ac74907fa 0x14142a8868b10c2 0x24c04a84c90ec2 0x2f61448764815f))))) (q (q (q (q (w 0x229430440af815e 0x1cf2063c74905fe 0x102c39a40cb84f6 0x2be05782870afa) (w 0x4c3a285850ea1 0x15443458861111a 0x1d5401c87610a0a 0x32c0498095015e)) (q (w 0x25419d4013817a 0xe7c2a740af8126 0x1d243a687610092 0x25434e80d70072) (w 0x12c034821d0126 0x134036804f00d6 0x43600982890eca 0x43408bc2870e69))) (q (q (w 0x24c2065c0cb04a2 0x476312810d90ea 0xccc3a4869d022d 0x2542628311023a) (w 0x5ec009821d011e 0x1ac036804b0196 0x64c026804f00d2 0x5ec049808f0376)) (q (w 0x4342fd408f8196 0x5ec009821d011e 0x1ac036804b0196 0x23e026804f00d2) (w 0x12427a86130a99 0x25404784c90ec2 0x1264065817b0126 0x12c0348013043a)))) (q (q (q (w 0x134036804f00d6 0xb644344013817a 0x1adc313828e811f 0x36c3a8808f14ba) (w 0x1d2401b83f10e9a 0x1cf414387350d7e 0x4c0cb81b504f6 0x134036804b009e)) (q (w 0x65a047c06900d6 0x13c00980cb8082 0x1ac026806d0096 0x4e047876100d2) (w 0x2f201bc03701b1 0x190c24040138026 0x634223408f88b2 0x1d3205ec0d70332))) (q (q (w 0x2bc3b040c7818e 0x4c39c80a9015f 0x36426c80ae81b3 0x2f406380130e72) (w 0x1cf2057c0130e72 0x1cd2057c0af04fe 0x1d02057c0af0516 0x23a057c0af04ea)) (q (w 0x2bc3aa8091012a 0x2be10180ea811f 0x1d043aa845b10d9 0x31e009873904d6) (w 0x11c46280af0445 0x31c20584070b3a 0x1d0436c81a50cce 0x23c3b284d104d6)))))))) (q (q (q (q (q (q (w 0x1542057c0130e72 0x101c28280b5083e 0x13442be8093012a 0x2bc39e80390ec2) (w 0x23c3b280130e72 0x1d7416380a48127 0xaec48689230e82 0x24c3aa845910da)) (q (w 0x2bc39e80390ec2 0x4c39c808f0eca 0x12c02780cb0127 0x1a4035804d00da) (w 0x2be0208760814b 0x13c04982d5032d 0x1ac026806d0096 0x6ca05ac76100d2))) (q (q (w 0x1ce4052876109ae 0x31e04787650026 0x10c12f812913e9 0x18fc32584db081a) (w 0x179408c865f0e92 0x4c39c8091012a 0x1b4025804f032e 0x10ac034806b009a)) (q (w 0x36c3a884610e9a 0x1d940498735018e 0x13dc05740c7811e 0x1ce439a80c70eaa) (w 0x65c04787650026 0x1b4025804f0126 0x2be034806b009a 0x4c39c84d70169)))) (q (q (q (w 0x1d8205ac08f0eca 0x1d9405a80a5107a 0xa743a440a5811e 0x2941fe84070e9a) (w 0x65c047876508c2 0x1b4025804f0126 0x296034806b009a 0x3b414c81350e79)) (q (w 0x28b43a6858d10ba 0x46431f88610e92 0x10a423f865f0cba 0x104c052875508b2) (w 0x4c39c8091012a 0x24c0cb808f0eca 0x134036804b009e 0x4e057806900d6))) (q (q (w 0x24c00980db0ea1 0x1cca009c08f0eca 0x9cc3ba404b8872 0x1e82026c42b0f62) (w 0x103c3ed404f88b2 0xd424b8a2e80d3 0x1c7c1e180330062 0x1b613d870680d7)) (q (w 0x1164018803507f1 0xcc01a82ac811f 0xce035820d0e62 0x1b2035c6731105) (w 0x229c36a406d8db2 0xd417f83310c46 0x14ca048c71b005e 0x171c1528681120a))))) (q (q (q (q (w 0xe4464870b0556 0x218432f83a9122e 0x11641fc86490c96 0x1bc01886c1006a) (w 0x1cb4159872300e2 0x4c04880330e4e 0x1b64143870680df 0x244019872707fa)) (q (w 0x1c44d2872280e3 0xd41fc864d0c52 0x1c6037832b0062 0x1c7c391848b05b9) (w 0x244038846108b2 0x1bea038c06f0a8a 0x1c7c1778093844a 0x151413d870b021e))) (q (q (w 0xcc39380870e0e 0x1bc03887030122 0x1c0c206806c80df 0x1c5c019872704fa) (w 0x19f4383406d80de 0x1c2c34e8703050e 0x1c9c037871700da 0x1c5c267837d0066)) (q (w 0x1b6019872700de 0x1c6c03688ef0e61 0x1c619e873a80df 0x1c9c26981a50989) (w 0xa2c39840918066 0x1d4c196409580da 0x24419180950e06 0xcc39381a509a6)))) (q (q (q (w 0x123407b83e88123 0x114438f83ff087e 0x265417a83a30e46 0xcc4199808f07f2) (w 0x1aa43508629114e 0xbc01880350ae6 0xbe037806d0e62 0x1c5c017828b0e05)) (q (w 0x217c03687310122 0x1c1a017c0330e4e 0x1b4398802f0512 0xbc13a870e805f) (w 0x282017c06d0e62 0x162435886191246 0x10ac1e085050a72 0x1f8a018c013005e))) (q (q (w 0x1f2a019c7ed0856 0x7c406f4035833e 0x112036c26504c2 0x4b42c440458812) (w 0x23e14a878e80df 0x2463cd827b0f0d 0x143c30d86bb0019 0x85c1a785390832)) (q (w 0x125c230842b0636 0x192204ac013005e 0x3944fa808b03a2 0xa0c2d88631012a) (w 0x10ac2cd896905ae 0x4c01789d308c2 0x25600988ea8117 0x1722050c0130b8d)))))) (q (q (q (q (q (w 0x4c02a40a58026 0x2be00985ae80ab 0x2d601780130b61 0x31e009802f0ba1) (w 0x32e01780130ba9 0x36601780131019 0x16a206fc02f0b59 0xbc4d640e5805e)) (q (w 0x4c27640eb8026 0x3de0098a0681db 0x436009802f0bed 0x43e01780130d09) (w 0x45e017801314a5 0x446009802f0221 0x466009802f07d5 0x3601780130019))) (q (q (w 0x476009802f03d9 0x4a601780130429 0xac2096c0131065 0x4c09941358026) (w 0xbc0bf4133805e 0x4c51b414b8026 0x4c0dc416b805e 0x4c0984173805e)) (q (w 0x4c0074131805e 0xbc02f400f805e 0xbc117405f8026 0x4c1b041778026) (w 0x4c0ac417d805e 0x4c09e4159805e 0xbc03a413d805e 0x4c18b40758026)))) (q (q (q (w 0x4c01d417f805e 0x62c3f64013805e 0x135c0b3402f88c2 0x37e06f80ca8077) (w 0x59e34c82190129 0x2520c5c4df0d15 0x20020c6c5030a02 0x3442c440818102)) (q (w 0x2060248080833f 0x62c32941b98b02 0x148c50781f303ea 0x41a6418b893e) (w 0x75c1af84150142 0x62c58589023e 0x9640b681b70335 0x19cc4ba87110a96))) (q (q (w 0x13bc00086b70d72 0x18c406c852309ba 0x50406585f9016a 0x248c19c818b109a) (w 0x148c0c785968003 0x1afc01b40018002 0x47e1fe8062806f 0x3f60b1896501f9)) (q (w 0x5b606585f90335 0x20920c5c27d0ee9 0x18fc35b8119001a 0x66e4ae80c6831f) (w 0x63c1ee80c3012a 0xbfc0aa891d074a 0x143c24b84e502be 0x14c406341558e96))))) (q (q (q (q (w 0x59c00686c70b32 0x19743398861063a 0x139428781550cbe 0x1fa43f384970e96) (w 0x1fb441480390b3a 0x9f43cf86e71322 0xa8432e891c801b 0xf340de87e7092e)) (q (w 0x1f3c43884070e4a 0x55613e879f001a 0x1fb428280f30b11 0x1c940aa87e90072) (w 0x1f3c43884070fce 0x3613e879f001a 0x102c079c6d90301 0x1dd40aac4f70fda))) (q (q (w 0xf3407c4181801a 0x1ba43e740f98302 0x3e6006877501f2 0x1fb400686bf0ee9) (w 0x1c9449d418f81f2 0x63e0c0818f0f9e 0x235435b863f05c9 0x63c3f480390f3e)) (q (w 0x8a0dbc0f90fda 0x19840db87cf081a 0x1adc35d863f0c96 0x1fa401c879f11aa) (w 0x3e43f684d7031e 0x6043f3800d0eea 0x8e4e487ec801b 0x1f9c1d685050241)))) (q (q (w 0x343ed8a2d0f9e 0xff407940f98fda 0x343ed87ed01f2 0x93c110888281f3) (w 0x1432f82990ce6 0x24fc23e89550f62 0x1dd40af88ad0632 0x6cc3f387250fd2)) (q (w 0x3e426b803b0072 0x343ed8a2d0f9e 0x1f3c2de88708077 0x57c1e441218ae2) (w 0x1aec33081b30eea 0x135c2ce87e711aa 0x1e7c00687db01f2 0x3e6414803b8076))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,544997684567433319),(1,27984879669),(2,16711630906),(3,30830375736082308503060484),(4,13825851550),(5,188022998654998),(6,9187460426341030772821),(7,114851900849470397674143748),(8,8892344063958369771673),(9,1878051078097010692),(10,89620802109591),(11,1121524964774281385),(13,4868347817744526730097136465829973),(14,8053252101),(15,15704457325),(17,1080983764249354330),(19,9187532511428026949739),(20,213307940339721),(21,136355080093915),(22,22951976982),(23,131956832157791),(24,508958441046974468),(25,1080983771564343389),(26,1116994974384062515),(27,75264524610577620796768409),(28,136905372786869),(29,9482747970052034363482),(30,954873082366435352),(32,925799),(34,574472188312593557670917079208),(35,13423018121),(36,136905305702511),(37,186922681647181),(38,981884784526205013),(39,123157382684724),(40,1121528261094310056),(42,1842014031989407748),(43,208912913965085),(44,66527702081604),(45,94569275646117),(46,7181492286),(47,1032550195425243242723377643524),(48,74961665948361060144152757),(49,136905372737752),(50,589330793994064302261084176552),(51,13691617436),(52,4543799557154812552804748585812050),(53,231454110433318),(54,9445854485753846087843),(55,1711491017931702380),(56,8892375605648637223070),(57,136904298946729),(58,18777536151172514510659565462485147652),(59,131952670105653),(60,24025817135),(61,1878187973737668693),(62,136905305276528),(63,959373385405841557),(64,131957099790447),(65,871611341558262914637089013792),(67,1121523315103834265),(69,463920795103150084),(70,1049465171914481850),(71,126456052383846),(72,109963243749448),(73,136905305317467),(74,1747438439814627332),(75,12684566636),(76,9187564044874709123126),(77,103366240018453),(78,11476992165),(79,188022796754963),(80,1769956437951479812),(82,1783467236833591300),(83,136905305038960),(84,596757224935031098305372561561),(85,103373414390132628451999768),(87,1805985234970443780),(88,7822234731155253559447),(89,1121524965579645097),(90,224855362748446),(91,208913316880437),(93,136905372737737),(94,1013427026294808729),(99,213860246470686),(100,10182836931263069331474),(101,217708537167902),(102,873797844385079445),(103,65289853445952774123733128),(104,1917037),(105,16711630942),(106,8154433757615473500296),(108,215509513912350),(109,16711991515),(111,23576488659887275137712132),(112,103371643980144692064665682),(113,22952861787),(114,1769950939722170372),(115,873798943896707223),(117,23576857671343687828996100),(118,31132459499919444575141892),(119,100067638968372),(121,9187460452184721596506),(122,106389641590200916859592729),(123,14316384831185929854980),(124,9187564036075662573658),(125,6107414559),(126,557138306830746684840423358600),(128,16712032314),(130,27716657231),(131,123157516902454),(132,508966138031071305),(134,881445952768691939758376714258),(135,8376912496917237589239450678476830),(136,6652907677583645515864133500911624),(138,13134626769917887266893),(139,213862461562910),(140,114851531959623820379521028),(141,129207246733370),(142,107598382906339412232339474),(143,136905372737749),(144,9187460450535453966408),(145,8301940156211544694937),(146,12215287960),(147,136905372795105),(148,34155032438489284604035076),(149,59378191794212),(150,23576045938027306682605586),(151,103916332425365),(152,126033985097092148060766229),(153,3542126168214151061528),(154,14316384831185124548612),(155,208913316675613),(156,129206844031034),(158,213862192996398),(161,136351522422845),(162,75263491484806059574755481),(163,127558852468902),(164,106663500767381),(165,15385066495416090402820),(166,7382360103),(168,100616455348376),(169,107214665990296),(170,9187491978481625145434),(172,518609104723691106229524219367723395915780),(173,93091309811315878329204756),(176,58830046797897),(179,1747605568333905924),(180,127558852468899),(181,25692219515670119061798916),(182,23576045938032805247467550),(184,131405465510039),(185,56826565858343145974355661359375695896),(187,15495701913965731102724),(188,1121528813467664553),(190,15643347924149646622724),(191,7139678080733871730044025103024132),(194,8560113508450185797768),(195,1121524965176991913),(196,463922444169191462),(197,119856968712245),(198,1747456585984344068),(200,1121523315909140633),(202,119859317653594),(203,569483248557709473859642834972),(204,117110136406169),(205,213861924454430),(207,25503285340),(208,8892375579258613211272),(209,136905305669727),(211,66527702081572),(212,131957100691550),(214,119858042454041),(215,72846303932862655343345815),(216,1035923583082487970),(217,136904768659609),(220,131956093157487),(222,14631469139),(224,119858982142042),(225,102816417660980),(228,8892375578158967365768),(231,15033917535),(233,208914457403429),(236,196819762864198),(237,136351925076078),(239,196269000269892),(240,596759038729728527849284264104),(241,25502163021),(242,6936790977129120153673),(244,486442641530585138),(247,121508719968421),(248,140754200305817),(255,127558852419759),(258,8523301086196040802440),(259,508967238280634409),(260,1053968771675185248),(261,841874491201748636660444962901),(263,1603340848153141321),(264,100617461522535),(265,136905305260144),(267,53882244472909),(271,208913518264353),(281,227054654545955),(287,131956025909338),(288,53332018757685),(289,1042375135155454510495603130421),(291,1603468390025502793),(293,67707815851225313212309640),(297,544982289659494429),(298,103366240927781),(301,901175),(308,1121524415822520373),(311,100067638239284),(315,12080971897),(316,131956831862838),(321,745503),(328,102266661748788),(331,136905304703000),(343,112162871140533),(345,1121528813870391509),(346,12685099188),(347,1612345298024783945),(348,1080990369036640346),(350,59377587773466),(356,6912696367),(357,6510043167),(358,102816619552937),(360,16712073417),(361,9187559535777859141744),(362,7584145499),(363,770095),(365,98966248038424),(371,1486237360290619461),(372,199019188805706),(373,128451984265228652957433923),(374,1491054),(375,9187518997331751379097),(377,132506654990537),(379,116560447103060),(381,136905305579631),(386,136905305702494),(388,112163609419970),(389,113263121064130),(390,11275534457),(391,195720250826793),(393,208914457780309),(394,188021991923785),(398,196819494387791),(399,119858847760425),(403,6913007695),(404,119858848399450),(406,1040444776372428953),(410,831994842449487004186045874184),(411,67707889633648525634347033),(414,132507192058014),(416,27985879147),(417,574473699432974590558946533529),(421,1121528813870391449),(425,925743),(428,128657491075162),(429,1008922876978110518),(433,131956832108628),(434,126455917781094),(436,75264155626139508274430105),(437,1085496718316200105),(440,1008922877246545978),(441,16107659373),(448,208930026987549),(449,663631),(450,12483739711),(451,1008926177526276180),(454,188023938105423),(455,127005875265688),(456,131956831846521),(457,8560262141533687939208),(458,136904768757913),(460,1121520016837247113),(467,123155503341592),(473,27985240141),(477,3984933620768272171082),(478,100067639099444),(485,1860047126156525638),(488,1603328202158407701),(495,67707889633648525634347028),(509,59379735502868),(512,22951903263),(528,208912914014237),(536,69521056871586679282237592),(546,128657893703775),(547,1013427025690697876),(549,6510305335),(551,1540282755110658079),(553,136905372737705),(555,11584834534455803985939),(557,127005875314751),(558,8855446081558111010889),(559,66526561083465),(561,6912958543),(565,140754200305877),(566,14315177848892333588552),(567,15034212570),(568,188023401308233),(569,131956832010312),(570,7181492321),(578,22952468571),(583,116560447037494),(584,194075949752405),(585,126456320278591),(586,1035944469373657181),(597,119858982715444),(603,208923316928604),(606,1080992565509857332),(624,6912581673),(628,990909029500231833),(635,1121528813467279513),(638,193520556793936),(644,208914793275469),(648,132507057873052),(649,3416427),(651,208919893647451),(655,68010268698602297355378841),(671,62129588174889),(673,441404446032314418),(681,1711494314721067100),(684,1121528264114569385),(686,1080966177231274096),(692,132506654793897),(695,3615944689499939160084),(713,25502122029),(723,1531274456948449353),(729,7951516687150691082033133873594392),(730,1657386792662171689),(733,3547457),(735,12147204133),(736,1053968770869878868),(747,486442641329258546),(748,231453774987314),(749,544986138151632964),(750,3252501),(752,136905372786913),(753,3252503),(756,3219739),(774,3416379),(775,1715918192775864340),(779,3984938119419493163028),(780,3383643),(783,13208922709051281563688),(784,119859250413631),(788,3481929),(789,3514697),(793,119858981920822),(798,229254751731762),(799,3449173),(805,3449175),(811,123159933780061),(813,841850007206675450817648435240),(816,3514721),(817,1085498367583641769),(819,140754200354985),(820,3984938122718229372978),(821,15705358435),(825,3449191),(829,119860995285076),(830,1121523315842130089),(831,25502253101),(833,107603253139523694431625269),(836,62129789435952),(842,227055728476210),(843,12080971928),(844,3113005),(845,123159530881108),(846,136904701452441),(850,113261979877526),(854,99517077930132),(867,794655),(868,12215189656),(871,62128984391748),(872,745531),(876,136904701575337),(878,136904701305001),(880,1153058409979510953),(882,126456051843135),(893,901211),(895,9150409311109021220904),(898,12483739742),(900,126455112319029),(902,1896066026362544153),(904,196819762864166),(912,8560293671679284551816),(914,15034171487),(919,126458065084500),(927,60453006104531630144766006),(940,6936790979877899223113),(943,136349643374647),(947,12080971831),(1026,12215189625),(1028,1053968770065154120),(1029,508957341132669001),(1032,1008922878186094661),(1033,25502253109),(1034,25502294069),(1036,188022595952710),(1037,2941049),(1038,208914457780301),(1039,231452701007907),(1041,131956831846452),(1043,3481957),(1044,140754200436905),(1045,131956831617048),(1046,3481959),(1050,3984960641266122113097),(1053,3383655),(1057,27716632655),(1059,855784545655709849),(1061,123159530176595),(1063,1603418372716699653),(1064,3416405),(1067,3615944689499939045396),(1069,1080956279747117109),(1070,12544222869319833788441),(1071,127005875314838),(1072,3416445),(1075,14228070405),(1076,745534),(1077,925775),(1078,794686),(1081,3449209),(1082,3416421),(1084,131957100298334),(1085,128655343566909),(1088,22818750469),(1089,196819494158374),(1091,127558852468905),(1094,25502294075),(1095,1153058408100339881),(1096,6912983119),(1097,25502294108),(1099,23892639749),(1100,66527030820914),(1101,1564769),(1104,1612349146919657545),(1107,3383639),(1109,770103),(1111,1957950),(1113,72544109506560082629173384),(1114,3407993),(1116,186923151433796),(1117,12483723325),(1118,13135613054937746448420),(1122,8560329682332281020552),(1123,123157516910686),(1124,230903952162845),(1125,3121273),(1126,8121057372),(1130,25502122037),(1131,1715922041267961876),(1138,1117009269243183173),(1139,25300926556),(1142,544992186069491734),(1145,104465886863513),(1148,8560329681232299581576),(1151,25502916721),(1152,195720653922372),(1153,127558852591727),(1155,579416390875153676116215636027),(1158,127006345191593),(1163,901217),(1164,7584178273),(1167,1896066026765459524),(1168,12483739745),(1170,901179),(1171,7584178235),(1174,66527702040612),(1177,102766959763461580337676370),(1181,463922444840378441),(1182,208914457829467),(1183,770107),(1186,12987016787982040137801),(1190,1603340847884443689),(1191,1585320401457348669),(1192,119858982035546),(1194,436900847075950624),(1198,843823),(1199,208913383776309),(1200,208914793332796),(1201,188026622558278),(1202,873787398823288983),(1204,7181492318),(1205,794709),(1206,4058747620860099182665),(1207,123157383282747),(1208,66526628192324),(1209,14698332257),(1213,508967238213476393),(1214,196819964190793),(1218,1053968768722395188),(1221,25502253115),(1223,107212988154007),(1224,62128581681225),(1225,3449189),(1226,22951977030),(1233,1153058409308397769),(1237,140754200436967),(1242,6308716575),(1243,1085496718383702214),(1244,12101424440460393652249),(1247,1603340846676647972),(1250,136355146301539),(1252,7584145505),(1255,188022998605846),(1257,843855),(1258,123160000020576),(1261,8120926268),(1262,1117021365884354671),(1263,23958749244),(1267,25501851693),(1269,23891640325),(1270,1585320401457225760),(1276,128653061988458),(1278,12215058553),(1282,208913719320605),(1290,102266795696182),(1291,7583785007),(1296,119858042495016),(1299,9187518980837935972488),(1302,136903493492905),(1305,117110606307481),(1306,209463542431794),(1311,745527),(1313,1531278304836354068),(1316,8121057340),(1318,186922681475101),(1324,1711421190419472437),(1325,186923084324884),(1326,208913316880444),(1329,131954214576300),(1332,31),(1333,70126184012814281074090120),(1334,990910679572979865),(1335,72846562344937562890952873),(1336,990909029164458135),(1337,16644489396),(1338,1080992567657218132),(1342,136354475212895),(1345,131956428636255),(1353,13893099706),(1360,131956831895610),(1365,13758865594),(1367,131956832206910),(1368,28253708324),(1370,16644489269),(1373,136355549855864),(1377,208923317321788),(1380,113263121064133)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2472306 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x8a0c0c03b0af1 0x60426887e901f2 0x8c23587e68047 0x3600687db0076) (w 0x11ac2ce80f30fd9 0x5da011c7e707fa 0x8a01dc19300d6 0xae4011406b92a2)) (q (w 0x54c298803a81e7 0x1c9403f89171122 0x1b9c07984d7030a 0x484035831908ee) (w 0x1e7c0788a2d008e 0xee3f4802304fa 0x64c23c896304c9 0x229c3158883065e))) (q (q (w 0x12b4332866d1076 0x9440bd83ef05ea 0x1fa424b83190076 0x1e7c090800d084a) (w 0x8e035802304fa 0x243446282011165 0x1ac011803909a2 0x9f43cf8a2d008e)) (q (w 0x135c11f402381e2 0x1dd404381b30fd2 0x114c3f640238046 0x8c00686570082) (w 0x195c27b818a8077 0xe43cf8023001a 0x132035c03b0fd2 0x209c4df817b144e)))) (q (q (q (w 0x1f3c023886b02fa 0x1b9c0aa86d9080e 0x1fa43ed843b0872 0x8c00686570076) (w 0x3603587ed0a0a 0x195c2d1803900d1 0xf342bc8725037a 0x8e34e84cf08ee)) (q (w 0x21b43f585830c41 0x8e01187e908ea 0x11743f480390f3d 0x11dc32b893b0482) (w 0x8c3e782ff079a 0x1faa011c4770e4a 0xb2c063403b9232 0xbbc3ba815901ee))) (q (q (w 0x1c9448b8a170a4a 0x11dc3c586e7000a 0x1fa428280230fb6 0x160c3e7800d0082) (w 0x9ec4d1879f0076 0x151402087e90b46 0x1f6c23b800d0f16 0x8440e0403b8046)) (q (w 0x1fa40ca80478a52 0xc7c01d87ed0072 0x6b2026c00d0f16 0xdc3ba4069801a) (w 0x1f6c23b800d00d2 0x25bc01d87ed0046 0x11dc006804d000a 0x209c35c8812806f))))) (q (q (q (q (w 0x1fac006878b061e 0xd04345403b86b2 0x17843f680490b6a 0x343c580470fd2) (w 0x1fac1ac80370fce 0x162a01dc03b0f3e 0x14143e781bd0c1e 0x7c42ce87ed05a2)) (q (w 0x11e3ed80370fce 0x10c201dc5830075 0x16742f0811f03e2 0x1dd406b8046809b) (w 0x1e2c12880b9050e 0x124103406b801a 0x1fb428d850509e2 0x1b2043c00d0f16))) (q (q (w 0xd5c0b880870b3a 0x1ab402d801904ca 0x1ac04e812f03d6 0x1f9c00682b51556) (w 0x2a4c14c8005006e 0x7ac02d40878076 0xad4043806b04c2 0x16e14c803b001a)) (q (w 0x1e2c02d82710f61 0x21ac03a405b801a 0x14006878b0dce 0x1ae3ed87cf0076) (w 0x1aa03ac54505a1 0xec03a8005142e 0x4ac04d804680d7 0xbfc03587750536)))) (q (q (q (w 0x1f6c19480750f9e 0x16c01d8005001a 0xca417787e8808f 0xee01d800d0082) (w 0x11c01d80690ee9 0x6f43ac403b8a0a 0x2ec3e7805b079a 0xdc3f385e10fd2)) (q (w 0x1f6a023c03b0fda 0xec3f68047023e 0x1e2c18f80370fce 0x1364054400d801a) (w 0xc1c1da8348806f 0x7140f381c68077 0x67407380ce808f 0x19c1c98303008e))) (q (q (w 0xd1a01dc0430076 0x32a02dc323076e 0x35412540678bc6 0x25f43f840698086) (w 0x9d43dc406b8fa2 0x2a0c49389d480eb 0x14392808d0992 0x15e422c81cf08a2)) (q (w 0x25bc01c80da810f 0x161400280870b46 0x11140138924810f 0x21c2c280050b02) (w 0x5d40d840278e4a 0x26e2d1888e810f 0x2761c180c708d9 0x362054c581002d)))))) (q (q (q (q (q (w 0x4c2065c28305ae 0x214445c83d705f2 0x196c3c340cf8c92 0xf0440587d081ab) (w 0x275400640f38856 0x1fd43c680f30a7e 0xf3440880390cfa 0xa0c0cd816681e7)) (q (w 0x24cc31f86b708c6 0x85c1e083cd0dd6 0x1fc40068657092e 0x3ce1e680f301b6) (w 0x19241c6812d0059 0x30416282c10586 0xf7c43480130b2e 0x3de37583cd001a))) (q (q (w 0x3dc069c58501a5 0x1e841e680271096 0x1dda07cc0f101e6 0x3cc3d080f904fa) (w 0x34e01380d281e7 0xe43d0833701ed 0x341e6884b004e 0x1bac04540d381a6)) (q (w 0xf3406d800d1096 0x3ca069c0d30fe2 0x1a069c0d305a2 0xfec35b80c1103e) (w 0x3440cf83bb0956 0x2c188801d136e 0x161400680cf1032 0x15c401c8705077e)))) (q (q (q (w 0x9c16884b30866 0x1e267832b01a6 0x67a005c58301a1 0x34c219801d8b06) (w 0x44c04e847e8183 0x17a4056810b00a6 0x4ec24b80d90bb2 0x106420d86e50712)) (q (w 0x19842cb859b05ae 0x1adc35886bb0c32 0xcac21980050182 0x36c00684550782) (w 0x34c00382d10a8a 0x36c0068455127e 0x1eb2003c0d3000e 0x87c23e40538896))) (q (q (w 0x214431f865d0d6e 0x10cc22a80530b4e 0x14c4b9802280a7 0x1dc2003c00701a6) (w 0x6a011c79b018a 0x6e21984731276 0x98c06e80cf139d 0x10cc55782bb00a7)) (q (w 0x6f40068027000e 0x2b606983cd01b6 0xe3c15d80b104c5 0x124427e40c18b36) (w 0xd5419283a10746 0x1604073800d08de 0x98c130832d0356 0x165c15d851d0092))))) (q (q (q (q (w 0x9c06980c10b36 0x1b741e680ad000e 0x5ca056c007015a 0x1984200894501ea) (w 0x1ac435d88430c96 0x224c2cb82d70d6e 0x6f4259825705a6 0x2b42ac80510b0a)) (q (w 0x9c1e680070866 0x296408040c181a6 0x100416a8172819f 0x192c421820b10ba) (w 0x33c35b86b10c7e 0x6c182832b05ae 0x6f400682571046 0x2b406083cd01b6))) (q (q (w 0x6e00380d3004e 0xe400280a912dd 0x6c1e680db0b0a 0x11541e080528037) (w 0x34c219801b001a 0x11542cd82bb000e 0x1e069801b001a 0xf6a00dc2270f05)) (q (w 0xc2010c0250042 0x1adc31f802108c2 0x8621583c11126 0x1614018c0930019) (w 0x2b603b800480a7 0x30600380bb05a1 0x10ac05b870d0d6d 0x2dc51f876c816f)))) (q (q (q (w 0x9a409340b781de 0x5c00283bd00ee 0x2dc00680db0b0a 0x19a200bc3cd000e) (w 0x2024006827b0036 0xd2c37080db0cd6 0x102c06880c10b3a 0xbb200dc007002e)) (q (w 0x166200dc01b0092 0x261412d40778092 0x1e5c13780770696 0x5e00380170036) (w 0x6e05b85810019 0x1b843b34077802e 0x1e5c2ce80770816 0x4a41714077800e))) (q (q (w 0x149c23481330b76 0x249449f82bd0d7a 0x10e400288bb1316 0x264443585850876) (w 0x1b4c23b80f10956 0x1e5c13780c10f36 0x1c03b82130a0a 0x68c3824077824a)) (q (w 0x49420580ad0db2 0x32056c00700ee 0x84c05685850042 0x1adc17f82428043) (w 0x10ac152858d0122 0x23c00684970782 0x102c1a586e101b6 0x842ce80770182))))))) (q (q (q (q (q (q (w 0x5e00b801b000e 0x7c42ce805300a1 0x10ac4c8401b800e 0x2a436c800d08e6) (w 0x7c42ce80a70036 0x3041e680070816 0x864af81008037 0x296c068863f0d6e)) (q (w 0x208c21580c507f6 0x2a436e800d1056 0x5e00d8017079a 0x1e9a028c80b10b5) (w 0x14421583c11016 0x10ac1e080170036 0x14141fd4051801a 0x3402887d70046))) (q (q (w 0x241a011c0c10036 0x1462c080d10092 0x8c2c280050aba 0x36a00bc0c1002e) (w 0x5c003859d1356 0x28415181008047 0xd9c28783350c6a 0x26e40cf831314ba)) (q (w 0x190431f86290d6e 0x1e0417f803f07aa 0x11dc369879b0ed6 0x20a42a2801b0182) (w 0xf0400b80070b3a 0xfe011800d0856 0x342158021033d 0x14e0c188bc8043)))) (q (q (q (w 0x354029827d0ee1 0x8435b89930c7e 0x1674414801b0182 0x10ac1e08017000e) (w 0x5e01f8023001a 0x6e0b180e90205 0x202441a81610ff1 0x4343e9402181a2)) (q (w 0xbfc05f80c30f0e 0xf5401e82f90602 0xfec35b89930c7e 0x10ac1e083cd0626) (w 0xfe09380068047 0x17643d6823102d5 0xbfc28780bf0186 0xf5c1ea803d0946))) (q (q (w 0xf344c9863f109e 0x3421583c10182 0x1b7c04587d2807b 0x1b9443440538782) (w 0xf0402981e5092e 0xf435b8a5d0532 0x167406d800d03e2 0x1c00b85e10182)) (q (w 0x36c00688290046 0x1c2ce81f10bc2 0x5405840238182 0xf3401f80230d4a) (w 0x5c2ce81f11052 0x560428089000e 0x842c186d10009 0x3421583c10182))))) (q (q (q (q (w 0x8600385e101b6 0x21c132806d0161 0x17841e68021009a 0x5c2ce81f11052) (w 0x1ea003c015000e 0x1f200ac01710a2 0x1244924017800e 0x1c2c280050b02)) (q (w 0x10ac51f873e8043 0xf34010800d037a 0x3200bc0170182 0x12011c8690042) (w 0xf342c280a900a2 0x192201ec0070182 0x3200ac02d002a 0x98c06e8015007a))) (q (q (w 0x5600b80230576 0xc1449d84e7021d 0xcc45c84610c76 0x29a417f8021001a) (w 0xf341df80150fae 0x1f32003c0070182 0xd8c05d801588e2 0x1f6c46a86b70c96)) (q (w 0x5e00387df01b6 0x2541418463018d 0x1b8c3c4895d09c2 0x5c216842f0fbe) (w 0x5e00380db0fb6 0x150c0fd816f02d9 0x274c18c818912da 0x1f340de867b14d2)))) (q (q (q (w 0x125c12b86e1080e 0x1eba010c1b50b3a 0xd8c00b802104d6 0x5e00387df01b6) (w 0x61c00680490df5 0x1c2400b83fd00c6 0x8e4a6861e8043 0x8c05d80410d05)) (q (w 0x204c35b86731326 0x6a2010c02101a2 0x840bc8187005e 0x3200bc01707fa) (w 0x5c2c081010da2 0x860ae8954802f 0x8e06382a70129 0x1eba017c5810131))) (q (q (w 0x9ec3c14033800e 0xfe0d98032807b 0x1ed400b89c90f65 0xf426b86d90f72) (w 0xf601f8033080a 0xfb421282f50d9d 0x1ee43da849714da 0xfc20284d70db2)) (q (w 0x9e2020c03301ae 0x1041b4814509aa 0x1e5a01fc03f0066 0x285201ec03f007a) (w 0x57c31989550b0a 0x11dc013803d0eda 0x192c51680e0807f 0xcc083847d0cbe)))))) (q (q (q (q (q (w 0x1db40af803f08ee 0xbc3dc403f807a 0xcc214800d1392 0x9e2017c7b5007e) (w 0xbc3d983fd02f2 0xff436c402f8066 0xce01780070f5e 0xfe00387af0136)) (q (w 0x42448b82fb0019 0x1ecc282803f0f5a 0x2ca01fc5450066 0x10a400689210b06) (w 0x1e5c152815f12aa 0x41c01f87b90072 0x1db401780330f66 0xf4364402f807a))) (q (q (w 0x14d42b1402f805e 0xf6412980c88067 0x10ec5268960807b 0x1a8c430867e807f) (w 0x10600687ef0ae6 0xd4c5348105018d 0x343f785730d42 0x12c3738041012a)) (q (w 0x2184428803f077e 0x1fbc28285730d46 0x9fc3cf403f801a 0x13a2020c00d0fde) (w 0x17a025c40300d2 0x1fa4026c497063a 0x279c3f582cb06d6 0x21841a0882d140a)))) (q (q (q (w 0x1b9c2b986a30d52 0x10400687e70fde 0x14e145877480a3 0xd043f580510235) (w 0x343f785730d46 0x23fc51940518082 0x1a8c43080530082 0x1fbc02887ed0ae6)) (q (w 0x9d43d84051801a 0x343f7805100c7 0x2e412a83d080a3 0x20a034c3d507ba) (w 0x1a402a82ff0c72 0x163414c82a905c2 0x164c46685050a1a 0x21d442888610cc2))) (q (q (w 0x1b9c2b986a30d56 0x1443ed86570082 0x14600687ef0fce 0x14402ac2890f15) (w 0x1fba028c00d0fde 0x16ca02ac00d00aa 0x218431486990142 0x94c35186a90872)) (q (w 0x1f3c17f857312e2 0x6f401f87ed006e 0x11dc00687ef0dce 0x14402a81b5079a) (w 0x1fbc03180f10082 0x343f78053001a 0x285c0638134807f 0x1dd405e878a80a7))))) (q (q (q (q (w 0x343f782890516 0x104028803f0fb6 0xfe28680a0801b 0x442020c0d11315) (w 0xc64014c0c70052 0x1564f3805e80a3 0x2940b585dd0079 0x23244f68094807b)) (q (w 0x1a600287ca80c7 0x1e843f9897b0f19 0x199c1b1406d8fea 0xe6203bc0070b46) (w 0x1b6426888b3072a 0x1c166807706c6 0xaec242826280ef 0x1ee35b864b0b36))) (q (q (w 0xaa405084630195 0x1ec0f1858d0b26 0x1b8c00687df070e 0x114c3ee85850cae) (w 0x1dc2b4800700ee 0xe42e0859680ef 0x1e2453a827b0f3a 0x161403b80070cf6)) (q (w 0x47c04940778b06 0x3203dc077001a 0xe4018407d8df6 0x1b422a83048063) (w 0x3436e85830092 0x1a5a024c07b0062 0x12426481b30dba 0xb2018c03100ee)))) (q (q (q (w 0x98c35b80dd0c96 0x82415d84290b12 0x34400685970b36 0x1ec0188583004e) (w 0x19ec2cd402d8b0a 0x1262c2800c8063 0x340168a3f005d 0x1604006402d8b0a)) (q (w 0xa5c1438792805f 0x204230802e80db 0x15c410d86890b36 0xb4002829b057e) (w 0x24940dc8a2080ef 0x15c415f80770b36 0x1b6036802d000a 0x3203bc6d10019))) (q (q (w 0x1dc002407b90d2 0x1b60368073005a 0x114404684610019 0xacc2ce8577127e) (w 0xb400283fd00da 0x1ce06d807a80db 0x1415f85810061 0x1f84003806d005a)) (q (w 0x7c42ce87e3124e 0xb400282870ee6 0xc603680070f12 0x5c13e81910ee5) (w 0x5e018800700da 0x166c04085810cf5 0x1e740398039124a 0x15c403682bf002e)))))))) (q (q (q (q (q (q (q (w 0x1e003802d000a 0x1415f80270b35 0xba002c007005a 0x2d434340078da2) (w 0x27f43af87ba802f 0x10245354027800a 0xd0a016c4d90086 0x13a4184403189b2)) (q (w 0xaa4010403987de 0x944b886e28043 0x22ac16b812c80db 0x210c1eb83f5013e) (w 0x57c0ab863f0c96 0x16344aa86b70d62 0x1a2039c3bf0866 0x20e49f807b8b06))) (q (q (w 0x1fdc0418455005d 0x142714083800a 0x21e00287fc810b 0x1ea2044c0050efd) (w 0x143f2408b800a 0x23e00287d8811b 0x200a048c0050b41 0x143dd4093800a)) (q (w 0x26e00288008133 0x1fda04fc0050df1 0x143ca40a1800a 0x29e00286fe814b) (w 0x2ad2054c0051575 0x1403040ad800a 0x2c6002814280c3 0x2392015c0050055)))) (q (q (q (w 0x140ed40b3800a 0x2e600289c4816f 0x29f201ac0050069 0x1453940bb800a) (w 0x1600289dc817f 0x162060c4750f41 0x10241a482f501a2 0xae01580430772)) (q (w 0xac3cd881b1141 0xd9413b89850182 0xae3d2828b0ed6 0xac3d384bd0001) (w 0x1f2000c7a506ca 0x2432000c001130a 0x694102804714c6 0x11e2c080008057))) (q (q (w 0x1da000c5830001 0x60008799008e 0x2ac297853100cd 0xc6435088a70796) (w 0xb3c14840478ae6 0x3a4133827f017e 0x2fc13f828b0ed6 0x2fc0d2800080b3)) (q (w 0x226c133406784ee 0x166a03bc8ed01ba 0x9dc05f807d88b6 0x13c03b87a30157) (w 0x1de03387a1017e 0x217c01581a1035d 0x10c00080c189a6 0x19c02c80770f36))))) (q (q (q (q (w 0x2fc145876b009e 0x134c015400184ee 0x9fc000402b8086 0x69402180c08003) (w 0x16619e8662809f 0x10c204801b009d 0x13e4fc809a8037 0x24a033c867013d)) (q (w 0x132c02d407580ea 0x1de012816a80b7 0x27a022c045067d 0x100c01d406d80da) (w 0x36220800c8077 0x12ea010c4370041 0xa60148531029a 0x360b2800d0919))) (q (q (w 0x239a060c4cb028d 0x292061c5730856 0x22c056827b0cc6 0x32e16b813c818b) (w 0x83a067c02f0101 0x23c04680b303be 0x113a069c01f0136 0x25f404340d58282)) (q (w 0x9d408340db800a 0x3761c2859b0176 0x212070c19d02a1 0x2162b08565037e) (w 0x39e14586d10edd 0x3be03480811249 0xb6a079c46110f1 0x5c29940f58516)))) (q (q (q (w 0x32e23080ca802f 0x29206fc2f901bd 0x2b413d80890056 0x3a402c40ad84fa) (w 0x3d413b805990be 0x3e636887be81ef 0x21d448082e705d1 0x27424041018a26)) (q (w 0x40e1df879c813b 0x41e04680b303d1 0x222084c23d0c2d 0x3d4085c08b04fa) (w 0xc09c87e0821b 0xba001c6a30296 0x3a087c6a30026 0x229c08284010d32))) (q (q (w 0x1b4c35186a110c2 0x3e2b981030f4a 0x3a088c0130d45 0x43c2b9400f84fe) (w 0x1b4c007810d01e2 0x9fc3ce400f84fe 0x9ec052400f801e 0x41a00dc01b021f)) (q (w 0x2fc00d808f0212 0x22c086801f0172 0x6e007808d077e 0x6c05f836b021d) (w 0x69a00dc00f0116 0x100402f850f03a6 0x218441688a70702 0x1a8c35486a110a2)))))) (q (q (q (q (q (w 0x1b4c081857313a6 0x41e08885728207 0x9fc00d81030f45 0x10ac03681068207) (w 0x11dc001857280db 0xe081879d0dc6 0x11a42cd813f11d9 0x1740fc80ec8207)) (q (w 0x235a02ec1d90e22 0x85a02bc0570876 0x8f402b41098872 0x277c08e40578ada) (w 0x215c02b80770a1e 0x8ac2b68497011a 0x8e411e823b045a 0xf4c46a4057810e))) (q (q (w 0x1de24b8245095a 0x15bc058815b0b15 0x1ac4332808b00ee 0x23424b86950c0a) (w 0x2340458057077e 0xe00d8003010e 0x2ec039401b8002 0x23405880578142)) (q (w 0x12a2001c01b0006 0x264c31f82451486 0x205405986b70256 0x23404580b1015a) (w 0x3c00180930a0a 0xe001800f0152 0x100418a81fd002d 0x229c1e188690df6)))) (q (q (q (w 0xee426581e0801f 0x3c08b86fa8037 0x1de01780d080e7 0xf0c03980d510d1) (w 0xb5c00b4073914e 0x118437d88430802 0xbaa00bc8a70786 0x265431880e506a2)) (q (w 0x100407680b501b2 0x3ea049c56d046a 0xc741d9805f01d6 0x2b643089e7092e) (w 0x147a01fc50f007d 0x10c018803b0e42 0x252018c3b909b2 0x232058c18d103a))) (q (q (w 0xee4016405780ae 0x35621487dc805b 0x218450282cb0099 0x3ae151813681cb) (w 0x26a023c103008d 0x24fc034858308ea 0x404380bb0142 0xec22480308003)) (q (w 0xb61ff802d09b2 0x119c314882d0051 0xc6408180470d52 0xc016879b0ae6) (w 0x11dc05f82570a8a 0x3c413f87a30002 0xa607a828904ee 0xc6014800700f5))))) (q (q (q (q (w 0x26c06d814b0ce1 0xf34016808f0062 0x423b80bf0006 0x22c13d80a5013e) (w 0x6014810b0052 0x2da001c0bf01ee 0x29c0448847059e 0x9ec13e851d067a)) (q (w 0x12cc001808b018a 0x26d2000c0bf0002 0x10ac3ee400388d2 0xe42014c93d0b12) (w 0xb600080a90002 0x223408081c30f31 0x29a423080b50c62 0x218443580ab06a6))) (q (q (w 0x9fc3d385730d46 0x1662018c02d0002 0xaec2cd8461019e 0x2fc13d80a5121a) (w 0x401680310116 0x18a016c2370003 0x1b1c0af8119018e 0x1e41d98699064e)) (q (w 0x21843e287c30ede 0x154a018c875112e 0x5fa01dc7f1092a 0x1bc3e183710232) (w 0x17406f8092808f 0x8d420081150592 0x8cc24b882d063a 0x21d431e88a700bb)))) (q (q (q (w 0x1efc10787bc80c7 0x41a087c680f7 0x28cc0f584468117 0x24e00080d70332) (w 0x3e2053c1a50181 0x29bc00440a98856 0x33407e4009867a 0x23e402d83210012)) (q (w 0x132c20480430022 0x1462004c0010772 0x10c0e4834906f6 0x4600083b90812) (w 0x26dc00d81ff00c9 0xee426585350066 0xce26988868037 0x1f32021c42b01a9))) (q (q (w 0x117c3df400f801e 0xa6c03d405b8f7a 0x21d4430858b10f6 0x2b43f8406581a2) (w 0x1b2c193805480f7 0xb2c4308a050ef2 0x1de03b858a80ab 0x1ea055c9e70099)) (q (w 0x1ee43087c301d6 0x220408380150fbd 0x1a8c3508851114e 0x218403b40158ae6) (w 0x28cc14c85730d46 0xe9c3b740778002 0x22d2056c0770516 0x1dda05ac02f00ca))))))) (q (q (q (q (q (q (w 0xc6145803100aa 0x1f74425805d1131 0x1e418e804701ca 0x21d424b850f0a1a) (w 0x1a8445386a9105a 0x214444086ab0cc2 0x15cc351886100de 0x15cc35188610076)) (q (w 0x28ca023c0ad0077 0x225c018807b0a2e 0x21d4430882d0cc2 0x1a8c35486ab10e6) (w 0x11c018c0010ae6 0x6401c403b8076 0x7bc55580d70d5a 0x41868a330332))) (q (q (w 0x1e344b587888073 0xd04017804e808f 0x13e00085730d46 0x13a02ac28b0ef1) (w 0x2f40738001017a 0x132027c0010076 0x1761c0804d94d2 0x1a6442888810f9a)) (q (w 0x29a4028406f90c2 0x125c18e806f08ee 0x1aa4416862912ba 0x115a028c5730d46) (w 0x65c119803d03ee 0xefc082838114d2 0xa6c49289e7048e 0x1f143e987df0926)))) (q (q (q (w 0x1a84306886110ea 0x15cc35188511102 0x3c401b8051005a 0x13c0da803b0a8a) (w 0x279c02e403d8002 0x2204430876f0ee6 0x1aa4416828b10a2 0xf402a85730d46)) (q (w 0xa243c4403d809e 0x262c1c0803e809f 0x25743c2878901b2 0x21444e9828914d2) (w 0xa243c7403f90c2 0x15cc01f86a280a3 0x3201fc05100ce 0x24c01f400d88a2))) (q (q (w 0xee01d803d061a 0x201201ec0bd0001 0xfe0008027017a 0x1aa4350849700c5) (w 0x1b5c24787af0d46 0x9d42b987ab0f6a 0xee01d80dd007e 0x3c03989e70161)) (q (w 0x220407580130f9a 0x1a8c350885110c2 0x12cc2a2805b0ae6 0xa24023400f8076) (w 0x3041848060807f 0x2aac0f780190356 0x35c51981990d5a 0xec2b4830d007e))))) (q (q (q (q (w 0x22bc25f40198002 0xaec07f80cd0642 0x5a4196816301d2 0x132c20482f300e2) (w 0x3c05a403f8002 0x24c078803f001f 0xec2b48019061a 0xa646580288033)) (q (w 0x41bb837500c1 0x3344b280fe807f 0x6406e40478002 0x24288801080a3) (w 0x2600084cd0246 0xf4004828b001d 0xec0288805004e 0x2ac3fd400f8032))) (q (q (w 0x2184082800300a6 0x21842108875112e 0x1a84354882d0d46 0xbc04540038ae6) (w 0x1e2414687728023 0x2f401880768033 0xc1b140318002 0xe018800f1542)) (q (w 0x66451981ef14e1 0x2a401740318002 0x1a8c4308065096e 0x2b24018800f0ae6) (w 0x217c5498171098e 0xc01581a5121a 0x9d450a4003801e 0x3c03a85051492)))) (q (q (q (w 0xa2c41540038006 0x263c18584c68057 0xcc5498171029e 0xac0d2890d10be) (w 0xe0018027001e 0xa243c9402b8072 0x100402980108063 0x218445384b70152)) (q (w 0xefc35186a11086 0x13c018857300ce 0xe00780030056 0x452485bf1259) (w 0x176c0128106801f 0x9602480028023 0x272015c5830005 0x198416f82c50586))) (q (q (w 0x1a8c355859b0766 0x1f743ef857308b2 0x4025869a8063 0x17c08c80208067) (w 0x78c15b86c700f2 0x1f7439787df0d32 0x1aa441688610f9a 0x15cc3518875112e)) (q (w 0xe60688a488043 0x21840cf827506b5 0xc201dc5730d46 0x1514078805900da) (w 0x4012804b0656 0x461e080108063 0x12c02180f10066 0xc601280310002)))))) (q (q (q (q (q (w 0x214416851d00d5 0x276c27986a90852 0xabc524803f0ae6 0x1640cc8a330532) (w 0x82019c0010006 0x16401980430022 0xc4048802501e2 0x10a423088c68043)) (q (w 0x4519829913b6 0xc2c1803a8063 0x8601280210062 0x4c018c2750f5d) (w 0x15cc3518875112e 0x2f4004803701e2 0x4e01080250002 0x2f407880590029))) (q (q (w 0x2f417b40158002 0x10ac00840338002 0x4c07880150066 0x23ca009c0250042) (w 0x562658071059e 0x28cc14c85830071 0xa2010c0010006 0xc01280210016)) (q (w 0x13cc00d80d08017 0x24c215804e8053 0xcc008804e8067 0x4c012809301e2) (w 0xb4064400b8016 0x4e12780008023 0x2016c1990001 0x2c1b9400180fe)))) (q (q (q (w 0x20b402640338006 0x1a8c35482a70552 0x1bd43fd85731492 0x8a01bc0330016) (w 0xefc082840106a6 0x214452686a1114e 0x218428480331492 0xd8c03385730d46)) (q (w 0x1f4010800b006e 0xcc0618461009e 0x30c01880250042 0x2e01280330042) (w 0x9a010c02b01a1 0x19ac00740238016 0xc32007c0210056 0x32c00b40218016))) (q (q (w 0x10bc21682a7012a 0x21d443089eb033e 0x15cc35186a11492 0x151400784b3004a) (w 0x4a018c02b01a2 0xb3c4c78001012e 0xc42f890d01c2 0xc400780f30016)) (q (w 0x84012802b01a2 0x2b0c14c80128003 0xb3c4c781490056 0xc42f890d01c2) (w 0x218401880230016 0xe00785730d46 0x67c012842b0031 0x1a8c43080030056))))) (q (q (q (q (w 0x600580010ae6 0x144924003813e 0x4034802f0002 0x403482bf10d2) (w 0x26a005c049000b 0x14043858312d2 0x16000800b08c2 0x1a415f886d0141)) (q (w 0x3e024800b8002 0x160c35b8ab10135 0x2c016817b003a 0x4050800f0852) (w 0x15a4002400b8126 0x4e0058027001f 0x4c00cc2870149 0x2e000800b0112))) (q (q (w 0x10cc05d894f00ad 0x4e000808d0142 0x10cc0cf86bb0cc2 0x2840058083011a) (w 0xc84481401d8002 0x1a40b18047124a 0x102400a816900e2 0x5600080050996)) (q (w 0x1a4288800d127d 0x10241dc80490036 0x2600080050012 0x1a401a8a350081) (w 0x2402480010172 0x2341df801d002a 0x2ba004c0010016 0x4435c85df0d32)))) (q (q (q (w 0x185c21d88270146 0x34c10785d70212 0xbc04d801f0172 0x23c05983bf01e2) (w 0xc005808d0012 0x3c00c40038002 0x9c00080030112 0x5c31d40038006)) (q (w 0x20c01480b31172 0x151400f84fb06d6 0xc21580050966 0x26000800b011a) (w 0x112006c00b0025 0xbd400683b901c6 0x18fc32586611172 0x10ac2c486b70d76))) (q (q (w 0x29c265800b011a 0x240018001000a 0x162448f86b6800b 0x14059808d0856) (w 0x400580030012 0x26451f8002800b 0x1a2001c001000a 0x162c18001000e)) (w 0x124000800301de 0x1c04086fa800f 0x180050002 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h28 h32 h43 h44 h50 h52 h58 h59 h61 h62 h63 h64 h107 h114 h125 h126 h191
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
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
  have u92 := (R u28 Z1375 28)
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
  have good : Claims4 f s2472306 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4159,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u71 Z1144 71),Z2263,Z3521⟩,⟨(R u71 Z309 71),(R u28 Z1389 28),(R (R Z2460 u44 44) u64 64),Z3820⟩,⟨(R Z577 u92 92),(R u50 Z1710 50),(R u62 Z2761 62),Z3942⟩,⟨(R u50 Z858 50),(R u7 Z1967 7),(R u125 (R u121 Z3148 121) 125),Z4032⟩⟩,⟨⟨(R u6 (R u1 Z40 1) 6),(R Z1210 u96 96),(R u125 Z2316 125),Z3651⟩,⟨(R u1 Z373 1),(R u62 Z1490 62),(R u57 Z2503 57),Z3858⟩,⟨Z656,Z1775,(R u63 Z2808 63),Z3962⟩,⟨Z929,Z2005,(R (R (R Z3313 u96 96) u126 126) u127 127),Z4055⟩⟩,⟨⟨Z162,Z1275,Z2359,Z3712⟩,⟨Z431,(R u63 (R u32 Z1541 32) 63),(R (R Z2642 u113 113) u123 123),Z3895⟩,⟨(R u7 Z706 7),Z1847,(R Z2856 u127 127),Z3985⟩,⟨Z993,(R u57 Z2070 57),Z3352,Z4081⟩⟩,⟨⟨(R u70 Z277 70),(R (R (R Z1370 u89 89) u92 92) u123 123),(R u63 (R u43 Z2394 43) 63),Z3762⟩,⟨(R u43 Z484 43),(R u32 (R u28 Z1599 28) 32),(R Z2696 u114 114),Z3916⟩,⟨Z761,(R u6 Z1915 6),Z2906,Z4007⟩,⟨(R u70 Z1086 70),Z2156,Z3424,Z4118⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u71 Z1152 71),Z2267,Z3566⟩,⟨(R u71 Z313 71),(R u32 (R u28 Z1393 28) 32),Z2477,Z3826⟩,⟨Z587,(R Z1742 u114 114),(R u62 Z2767 62),Z3946⟩,⟨Z873,(R u7 Z1974 7),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z4037⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z1223 57),(R u62 Z2332 62),Z3656⟩,⟨(R u1 Z382 1),(R u62 (R u32 Z1497 32) 62),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3862⟩,⟨(R u70 Z670 70),(R Z1798 u107 107),(R u63 Z2817 63),Z3968⟩,⟨Z937,Z2022,Z3319,Z4060⟩⟩,⟨⟨Z190,(R Z1294 u58 58),Z2368,Z3718⟩,⟨Z442,(R u63 Z1549 63),Z2678,Z3902⟩,⟨(R u71 Z721 71),Z1851,(R (R Z2880 u52 52) u64 64),Z3991⟩,⟨(R Z1003 u92 92),(R u57 Z2081 57),Z3375,Z4086⟩⟩,⟨⟨(R u7 Z285 7),(R (R Z1374 u89 89) u123 123),(R u63 (R u43 Z2401 43) 63),Z3778⟩,⟨Z506,(R u1 Z1653 1),Z2704,Z3922⟩,⟨(R Z789 u96 96),(R u6 Z1923 6),Z2911,Z4015⟩,⟨(R u70 Z1097 70),(R Z2165 u105 105),Z3443,Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1158,(R Z2274 u107 107),Z3596⟩,⟨(R u7 (R u6 Z317 6) 7),(R Z1450 u61 61),Z2485,Z3830⟩,⟨(R Z627 u69 69),Z1746,Z2782,Z3950⟩,⟨(R Z896 u114 114),(R u71 Z1988 71),(R u62 (R (R Z3183 u58 58) u61 61) 62),Z4043⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z1231 57),Z2340,Z3670⟩,⟨(R u65 Z396 65),Z1513,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3873⟩,⟨(R u70 Z679 70),(R (R Z1823 u44 44) u52 52),(R u63 Z2824 63),Z3973⟩,⟨Z947,Z2034,Z3328,Z4068⟩⟩,⟨⟨(R u6 Z261 6),(R (R (R Z1319 u89 89) u92 92) u122 122),Z2382,Z3733⟩,⟨Z454,(R (R Z1582 u96 96) u127 127),Z2682,Z3906⟩,⟨(R u71 Z730 71),(R Z1876 u5 5),(R (R Z2885 u52 52) u64 64),Z3997⟩,⟨(R Z1056 u69 69),Z2126,Z3382,Z4105⟩⟩,⟨⟨(R u7 Z294 7),(R u32 (R u28 Z1380 28) 32),(R (R Z2431 u107 107) u127 127),Z3786⟩,⟨Z527,(R u65 Z1679 65),(R Z2749 u113 113),Z3928⟩,⟨(R u1 Z809 1),(R u70 Z1938 70),Z3052,Z4020⟩,⟨Z1105,(R u43 Z2181 43),Z3469,Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u32 Z1178 32),(R Z2297 u61 61),Z3620⟩,⟨(R u71 (R u70 Z343 70) 71),Z1481,(R u57 (R u50 Z2493 50) 57),Z3837⟩,⟨(R u6 Z647 6),(R u43 Z1754 43),(R (R Z2804 u114 114) u126 126),Z3956⟩,⟨Z907,(R u71 Z2000 71),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z4049⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u28 Z1270 28),(R u62 Z2346 62),Z3696⟩,⟨Z421,(R (R Z1531 u96 96) u126 126),(R (R Z2618 u52 52) u59 59),Z3877⟩,⟨(R u7 Z697 7),Z1837,Z2839,Z3981⟩,⟨(R u28 Z962 28),Z2054,Z3337,Z4073⟩⟩,⟨⟨(R u70 Z272 70),(R u28 Z1327 28),(R u63 (R u43 Z2388 43) 63),Z3756⟩,⟨Z466,(R u32 (R u28 Z1588 28) 32),Z2692,Z3910⟩,⟨(R u32 Z751 32),(R Z1901 u69 69),Z2898,Z4003⟩,⟨(R u6 Z1067 6),(R (R Z2141 u44 44) u58 58),Z3388,Z4110⟩⟩,⟨⟨(R u71 Z301 71),(R u28 Z1385 28),Z2437,Z3801⟩,⟨Z557,(R u50 Z1701 50),Z2756,Z3933⟩,⟨(R (R Z840 u89 89) u113 113),(R u70 Z1949 70),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4026⟩,⟨(R u7 Z1127 7),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3501,Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4162,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1146 71),Z2264,Z3524⟩,⟨(R u71 Z310 71),(R u28 Z1390 28),(R (R Z2461 u44 44) u64 64),Z3823⟩,⟨(R Z578 u92 92),Z1721,(R u62 Z2762 62),Z3943⟩,⟨(R u50 Z860 50),(R u7 Z1968 7),(R u125 (R u121 Z3149 121) 125),Z4033⟩⟩,⟨⟨(R u6 (R u1 Z41 1) 6),(R Z1213 u96 96),(R Z2324 u105 105),Z3652⟩,⟨(R u1 Z376 1),(R u62 Z1491 62),(R u50 Z2547 50),Z3859⟩,⟨(R u70 Z661 70),Z1778,(R u63 Z2811 63),Z3963⟩,⟨Z931,Z2011,(R (R (R Z3314 u96 96) u126 126) u127 127),Z4057⟩⟩,⟨⟨Z187,Z1277,Z2360,Z3713⟩,⟨Z434,(R u63 (R u32 Z1543 32) 63),(R Z2643 u113 113),Z3896⟩,⟨(R u71 Z714 71),Z1848,(R Z2858 u127 127),Z3986⟩,⟨(R Z998 u92 92),(R u57 (R u43 Z2076 43) 57),Z3353,Z4082⟩⟩,⟨⟨(R u70 Z278 70),(R (R (R Z1371 u89 89) u92 92) u123 123),(R u63 Z2396 63),Z3763⟩,⟨Z495,(R (R u32 Z1611 32) u64 64),(R Z2697 u114 114),Z3917⟩,⟨Z772,(R u6 Z1918 6),Z2908,Z4008⟩,⟨(R u70 Z1089 70),Z2158,Z3425,Z4119⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u71 Z1153 71),Z2268,Z3589⟩,⟨(R u71 (R Z314 u69 69) 71),(R u32 (R u28 Z1394 28) 32),Z2482,Z3827⟩,⟨(R Z601 u5 5),(R Z1743 u114 114),(R u62 Z2768 62),Z3947⟩,⟨Z876,(R u7 Z1976 7),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z4039⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z1225 57),(R u62 Z2335 62),Z3658⟩,⟨(R u1 Z383 1),(R u62 Z1499 62),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3863⟩,⟨(R u70 Z673 70),Z1799,(R u63 Z2820 63),Z3969⟩,⟨Z939,Z2023,Z3320,Z4063⟩⟩,⟨⟨(R u6 Z255 6),Z1312,(R Z2379 u126 126),Z3719⟩,⟨Z443,(R u63 Z1550 63),Z2679,Z3903⟩,⟨(R u71 Z723 71),Z1852,(R (R Z2881 u52 52) u64 64),Z3992⟩,⟨Z1004,(R u57 Z2083 57),Z3376,Z4087⟩⟩,⟨⟨(R u7 Z286 7),(R u32 (R u28 Z1376 28) 32),Z2410,Z3780⟩,⟨Z512,Z1661,Z2707,Z3923⟩,⟨(R u1 Z798 1),(R u6 Z1924 6),(R u57 Z2926 57),Z4016⟩,⟨(R u70 Z1100 70),(R (R Z2166 u105 105) u122 122),Z3445,Z4135⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u32 Z1168 32),Z2276,Z3613⟩,⟨(R u7 (R u6 Z318 6) 7),(R Z1451 u61 61),Z2486,Z3831⟩,⟨(R u6 Z635 6),(R u43 Z1748 43),Z2783,Z3951⟩,⟨Z898,(R u71 Z1991 71),(R (R u62 (R Z3184 u58 58) 62) u64 64),Z4044⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z1234 57),(R u62 Z2341 62),Z3689⟩,⟨(R u65 Z399 65),(R Z1528 u96 96),Z2594,Z3874⟩,⟨(R u7 Z688 7),(R (R Z1824 u44 44) u52 52),Z2829,Z3974⟩,⟨Z948,Z2035,Z3331,Z4069⟩⟩,⟨⟨(R u6 Z262 6),(R (R Z1320 u89 89) u122 122),(R u43 Z2383 43),Z3735⟩,⟨Z457,(R (R Z1583 u96 96) u127 127),Z2683,Z3907⟩,⟨(R u71 Z732 71),Z1883,Z2890,Z3998⟩,⟨Z1057,Z2135,Z3384,Z4107⟩⟩,⟨⟨(R u7 Z295 7),(R u32 (R u28 Z1381 28) 32),(R (R Z2433 u107 107) u127 127),Z3787⟩,⟨Z528,(R (R Z1687 u105 105) u113 113),Z2753,Z3929⟩,⟨(R u1 Z811 1),(R u70 Z1941 70),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4021⟩,⟨(R u7 Z1118 7),(R (R (R u43 Z2191 43) u44 44) u59 59),Z3470,Z4142⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u32 Z1181 32),(R Z2299 u61 61),Z3621⟩,⟨(R u71 (R u70 Z344 70) 71),(R u62 (R u32 Z1485 32) 62),(R u57 (R u50 Z2496 50) 57),Z3839⟩,⟨(R u6 Z650 6),(R u43 Z1760 43),(R (R Z2805 u114 114) u126 126),Z3957⟩,⟨Z919,(R u71 Z2002 71),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z4051⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u28 Z1271 28),(R u62 Z2348 62),Z3707⟩,⟨Z422,Z1534,(R (R Z2619 u52 52) u59 59),Z3878⟩,⟨(R u7 Z700 7),Z1839,Z2845,Z3982⟩,⟨(R Z974 u52 52),Z2059,Z3339,Z4074⟩⟩,⟨⟨(R u70 Z273 70),(R u28 Z1330 28),(R u43 Z2389 43),Z3758⟩,⟨Z469,(R u32 Z1589 32),Z2693,Z3911⟩,⟨Z752,Z1905,Z2902,Z4004⟩,⟨(R u6 Z1074 6),(R Z2142 u58 58),Z3390,Z4114⟩⟩,⟨⟨(R u71 Z302 71),(R u32 (R u28 Z1386 28) 32),(R (R Z2456 u44 44) u64 64),Z3803⟩,⟨(R Z574 u92 92),Z1704,(R u62 (R u50 Z2758 50) 62),Z3934⟩,⟨Z845,(R u70 Z1950 70),(R (R (R Z3101 u92 92) u122 122) u123 123),Z4027⟩,⟨(R u7 Z1129 7),Z2260,Z3509,Z4154⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u71 Z1148 71),Z2265,Z3563⟩,⟨(R u71 Z311 71),(R u28 Z1391 28),Z2467,Z3824⟩,⟨(R Z579 u92 92),Z1724,(R u62 (R u50 Z2764 50) 62),Z3944⟩,⟨(R u50 Z863 50),(R u7 Z1971 7),(R u125 (R u121 Z3150 121) 125),Z4034⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),(R Z1215 u96 96),Z2329,Z3653⟩,⟨(R u1 Z377 1),(R u62 (R u32 Z1494 32) 62),(R u50 Z2548 50),Z3860⟩,⟨(R u70 Z664 70),Z1784,(R u63 Z2814 63),Z3964⟩,⟨Z933,Z2016,Z3317,Z4058⟩⟩,⟨⟨Z188,(R u28 Z1283 28),Z2362,Z3715⟩,⟨Z437,(R u63 (R u32 Z1544 32) 63),(R (R Z2644 u113 113) u123 123),Z3899⟩,⟨(R u71 Z717 71),Z1849,Z2859,Z3987⟩,⟨(R Z1001 u92 92),(R u57 (R u43 Z2078 43) 57),Z3372,Z4084⟩⟩,⟨⟨(R u70 Z279 70),(R (R (R Z1372 u89 89) u92 92) u123 123),(R u63 Z2398 63),Z3775⟩,⟨Z501,Z1640,(R Z2699 u114 114),Z3918⟩,⟨Z778,(R u6 Z1920 6),Z2909,Z4009⟩,⟨(R u70 Z1091 70),Z2161,Z3427,Z4120⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u71 Z1155 71),Z2269,Z3591⟩,⟨Z315,(R u28 Z1395 28),Z2483,Z3828⟩,⟨(R Z602 u5 5),(R Z1744 u114 114),(R u62 (R u50 Z2770 50) 62),Z3948⟩,⟨Z882,(R u7 Z1977 7),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),Z4040⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z1226 57),(R u62 Z2337 62),Z3661⟩,⟨(R u1 Z385 1),(R u62 Z1500 62),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3866⟩,⟨(R u70 Z674 70),Z1800,(R u63 Z2821 63),Z3971⟩,⟨Z942,Z2028,Z3321,Z4065⟩⟩,⟨⟨(R u6 Z256 6),(R (R (R Z1317 u89 89) u92 92) u122 122),(R Z2380 u126 126),Z3721⟩,⟨Z450,Z1571,Z2680,Z3904⟩,⟨(R u71 Z726 71),(R Z1874 u5 5),(R Z2882 u52 52),Z3993⟩,⟨(R Z1027 u5 5),Z2117,Z3378,Z4102⟩⟩,⟨⟨(R u7 Z287 7),(R u28 Z1378 28),Z2412,Z3782⟩,⟨(R Z522 u107 107),(R u65 Z1670 65),(R Z2721 u61 61),Z3924⟩,⟨(R u1 Z804 1),(R u6 Z1925 6),(R u57 Z2928 57),Z4017⟩,⟨(R u70 Z1102 70),(R (R Z2167 u105 105) u122 122),Z3446,Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1172 32),Z2278,Z3616⟩,⟨(R u7 (R u6 Z319 6) 7),(R Z1452 u61 61),Z2487,Z3833⟩,⟨(R u6 Z638 6),(R u43 Z1751 43),(R (R Z2800 u114 114) u126 126),Z3952⟩,⟨Z902,(R u71 Z1993 71),(R u63 Z3231 63),Z4045⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z1235 57),(R u62 Z2343 62),Z3690⟩,⟨(R u65 Z405 65),(R (R Z1529 u96 96) u126 126),(R (R Z2615 u52 52) u59 59),Z3875⟩,⟨(R u7 Z694 7),(R (R Z1825 u44 44) u52 52),Z2833,Z3979⟩,⟨Z951,Z2038,Z3333,Z4071⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z1321 u92 92) u122 122),(R u63 Z2385 63),Z3739⟩,⟨Z459,(R (R Z1584 u96 96) u127 127),Z2690,Z3908⟩,⟨Z746,Z1890,Z2896,Z3999⟩,⟨(R u6 Z1063 6),(R (R Z2138 u44 44) u58 58),Z3385,Z4108⟩⟩,⟨⟨(R u7 Z296 7),(R u32 (R u28 Z1382 28) 32),(R (R Z2434 u107 107) u127 127),Z3789⟩,⟨Z532,Z1693,(R u50 Z2754 50),Z3931⟩,⟨(R u65 Z821 65),(R u70 Z1944 70),Z3095,Z4023⟩,⟨(R u7 Z1124 7),(R (R (R u43 Z2193 43) u44 44) u59 59),Z3472,Z4143⟩⟩⟩,⟨⟨⟨Z35,Z1196,(R Z2301 u61 61),Z3627⟩,⟨(R u71 (R u70 Z345 70) 71),Z1487,(R u57 (R u50 Z2497 50) 57),Z3840⟩,⟨(R u6 Z651 6),(R u43 Z1763 43),Z2806,Z3958⟩,⟨Z926,(R u71 Z2003 71),Z3307,Z4052⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u28 Z1272 28),Z2351,Z3708⟩,⟨Z424,(R u32 Z1535 32),Z2627,Z3879⟩,⟨(R u7 Z701 7),Z1841,(R Z2853 u127 127),Z3983⟩,⟨Z981,Z2060,Z3341,Z4078⟩⟩,⟨⟨(R u70 Z274 70),Z1333,(R u63 Z2390 63),Z3759⟩,⟨Z474,(R u32 Z1590 32),(R Z2694 u114 114),Z3912⟩,⟨(R u32 Z755 32),(R u6 Z1912 6),Z2903,Z4005⟩,⟨(R u6 Z1076 6),(R (R Z2143 u44 44) u58 58),Z3415,Z4115⟩⟩,⟨⟨(R u71 Z303 71),(R u32 (R u28 Z1387 28) 32),(R (R Z2458 u44 44) u64 64),Z3805⟩,⟨Z575,(R u50 Z1705 50),(R u50 Z2759 50),Z3939⟩,⟨(R u50 Z849 50),(R u7 Z1962 7),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4028⟩,⟨(R u7 Z1130 7),Z2261,Z3517,Z4155⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u71 Z1150 71),Z2266,Z3564⟩,⟨(R u71 Z312 71),(R u32 (R u28 Z1392 28) 32),Z2473,Z3825⟩,⟨Z580,Z1730,(R u50 Z2766 50),Z3945⟩,⟨Z866,(R u7 Z1973 7),(R u62 Z3178 62),Z4036⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z1220 57),Z2330,Z3654⟩,⟨(R u1 Z379 1),(R u62 (R u32 Z1496 32) 62),(R u50 Z2560 50),Z3861⟩,⟨(R u70 Z667 70),(R Z1794 u107 107),(R u63 Z2815 63),Z3967⟩,⟨Z935,Z2017,Z3318,Z4059⟩⟩,⟨⟨Z189,Z1286,Z2366,Z3716⟩,⟨Z440,(R u63 Z1547 63),(R (R Z2646 u113 113) u123 123),Z3900⟩,⟨(R u71 Z720 71),Z1850,Z2862,Z3988⟩,⟨(R Z1002 u92 92),(R u57 (R u43 Z2080 43) 57),Z3373,Z4085⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z1373 u92 92) u123 123),(R u63 (R u43 Z2399 43) 63),Z3776⟩,⟨Z503,(R u1 Z1647 1),Z2700,Z3921⟩,⟨(R Z786 u96 96),(R u6 Z1921 6),Z2910,Z4010⟩,⟨(R u70 Z1095 70),(R (R Z2164 u105 105) u122 122),Z3441,Z4132⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u71 Z1156 71),(R Z2271 u107 107),Z3593⟩,⟨(R u7 (R u6 Z316 6) 7),Z1430,Z2484,Z3829⟩,⟨Z610,(R Z1745 u114 114),(R u62 (R u50 Z2771 50) 62),Z3949⟩,⟨(R Z894 u114 114),(R u7 Z1978 7),(R (R u62 (R Z3182 u61 61) 62) u64 64),Z4042⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z1229 57),(R u62 Z2339 62),Z3663⟩,⟨(R u1 Z386 1),Z1512,(R (R u50 Z2566 50) u58 58),Z3868⟩,⟨(R u70 Z676 70),(R (R Z1820 u44 44) u52 52),(R u63 Z2823 63),Z3972⟩,⟨Z945,Z2033,Z3327,Z4066⟩⟩,⟨⟨(R u6 Z257 6),(R (R (R Z1318 u89 89) u92 92) u122 122),(R Z2381 u126 126),Z3722⟩,⟨Z451,Z1572,Z2681,Z3905⟩,⟨(R u71 Z729 71),(R Z1875 u5 5),(R (R Z2884 u52 52) u64 64),Z3994⟩,⟨(R Z1055 u69 69),Z2124,Z3380,Z4104⟩⟩,⟨⟨(R u7 Z293 7),(R u28 Z1379 28),(R (R Z2429 u107 107) u127 127),Z3784⟩,⟨(R Z526 u107 107),(R u65 Z1673 65),(R Z2722 u61 61),Z3927⟩,⟨(R u1 Z806 1),(R u70 Z1935 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4018⟩,⟨(R u70 Z1103 70),(R (R Z2168 u105 105) u122 122),Z3456,Z4137⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1176,Z2283,Z3619⟩,⟨(R u71 (R u70 Z342 70) 71),(R Z1453 u61 61),(R u57 (R u50 Z2490 50) 57),Z3835⟩,⟨(R u6 Z642 6),Z1752,(R (R Z2801 u114 114) u126 126),Z3955⟩,⟨Z905,(R u71 Z1997 71),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),Z4048⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1269,(R u62 Z2345 62),Z3692⟩,⟨(R (R Z417 u89 89) u105 105),(R (R Z1530 u96 96) u126 126),(R (R Z2616 u52 52) u59 59),Z3876⟩,⟨(R u7 Z695 7),Z1828,Z2838,Z3980⟩,⟨(R u28 Z956 28),Z2043,Z3335,Z4072⟩⟩,⟨⟨(R u70 Z271 70),Z1322,(R u43 Z2387 43),Z3746⟩,⟨Z463,(R (R Z1585 u96 96) u127 127),Z2691,Z3909⟩,⟨(R u32 Z749 32),(R Z1900 u69 69),Z2897,Z4000⟩,⟨(R u6 Z1065 6),(R (R Z2140 u44 44) u58 58),Z3386,Z4109⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u28 Z1384 28),Z2435,Z3791⟩,⟨Z554,(R u50 Z1696 50),(R u62 Z2755 62),Z3932⟩,⟨(R u65 Z824 65),(R u70 Z1946 70),(R (R Z3099 u122 122) u123 123),Z4024⟩,⟨(R u7 Z1126 7),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3491,Z4144⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1202,(R u125 Z2305 125),Z3644⟩,⟨(R u1 Z370 1),(R u62 Z1488 62),(R u57 Z2499 57),Z3854⟩,⟨(R u6 Z653 6),Z1769,Z2807,Z3961⟩,⟨Z928,(R u71 Z2004 71),(R (R (R Z3312 u96 96) u126 126) u127 127),Z4054⟩⟩,⟨⟨Z161,Z1274,Z2356,Z3710⟩,⟨Z425,(R u63 (R u32 Z1538 32) 63),(R (R Z2641 u113 113) u123 123),Z3881⟩,⟨(R u7 Z703 7),Z1846,(R Z2854 u127 127),Z3984⟩,⟨Z990,(R u57 (R u43 Z2067 43) 57),Z3351,Z4079⟩⟩,⟨⟨(R u70 Z275 70),Z1365,(R u63 Z2392 63),Z3760⟩,⟨(R u43 Z481 43),(R u32 (R u28 Z1593 28) 32),(R Z2695 u114 114),Z3915⟩,⟨(R u32 Z758 32),(R u6 Z1914 6),Z2904,Z4006⟩,⟨(R u6 Z1077 6),Z2154,Z3417,Z4117⟩⟩,⟨⟨(R u71 Z308 71),(R u32 (R u28 Z1388 28) 32),(R Z2459 u64 64),Z3818⟩,⟨(R Z576 u92 92),(R u50 Z1707 50),(R u50 Z2760 50),Z3940⟩,⟨(R u50 Z854 50),(R u7 Z1965 7),(R (R Z3103 u92 92) u123 123),Z4029⟩,⟨(R u71 Z1142 71),Z2262,Z3519,Z4158⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
