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
private def s2473765 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139269) (lf 155653) (lf 155653)) (lf 8486322021408760414342) (lf 8560262138234951729288) (lf 131957302051020)) (node (node (lf 647175) (lf 12080783412) (lf 647175) (lf 647175)) (lf 12819243183) (lf 6107603027) (lf 136904768684216)) (node (node (lf 12282175639) (lf 116560715481146) (lf 12282175639) (lf 12282175639)) (lf 104465886920854) (lf 14967070923) (lf 3211553)) (node (lf 12819112095) (lf 175926021685296) (lf 6913024035) (lf 3211601))) (node (node (node (lf 1089541) (lf 14227767301) (lf 1089541) (lf 1089541)) (lf 128105521225897) (lf 7315497035) (lf 132507192058063)) (node (node (lf 270353) (lf 15704662122) (lf 270353) (lf 270353)) (lf 91882494582086001678942224) (lf 121510330671253) (lf 7382745150)) (node (node (lf 101715631349909) (lf 126458065109076) (lf 101715631349909) (lf 101715631349909)) (lf 34638710399027) (lf 105180088500219139439820828) (lf 3244331)) (node (lf 123705863954585) (lf 46734412128323) (lf 128108608413863) (lf 3440993))) (node (node (node (lf 1368199) (lf 1105937) (lf 1368199) (lf 1368199)) (lf 1053937981860438178) (lf 5436465227) (lf 1657386792527724592)) (node (node (lf 10403094675) (lf 136349643374616) (lf 10403094675) (lf 10403094675)) (lf 1482805) (lf 14564368585) (lf 3547567)) (node (node (lf 981871590655615122) (lf 131957099724906) (lf 981871590655615122) (lf 981871590655615122)) (lf 4094074925) (lf 123710025195679) (lf 3424567)) (node (lf 2751766563) (lf 56629748359235) (lf 136904835670185) (lf 3539303))) (node (node (node (lf 630829) (lf 14630838362) (lf 630829) (lf 630829)) (lf 15906250925) (lf 16040845519) (lf 811059)) (node (node (lf 117110136283283) (lf 119858847760436) (lf 117110136283283) (lf 117110136283283)) (lf 846777897163456660) (lf 123709622395033) (lf 3326223)) (node (lf 14832378013) (lf 516143) (lf 141302345490653) (lf 3178821)) (node (lf 30239724216359) (lf 44535120453641) (lf 7584194667) (lf 3252619)))) (node (node (node (node (lf 548899) (lf 10200743941) (lf 548899) (lf 548899)) (lf 26940786663433) (lf 58829979623499) (lf 7584211051)) (node (node (lf 1302673) (lf 12483436602) (lf 1302673) (lf 1302673)) (lf 16040452267) (lf 6107586579) (lf 1794235)) (node (node (lf 12282224791) (lf 128655343566906) (lf 12282224791) (lf 12282224791)) (lf 101717107875993) (lf 6510321755) (lf 3227941)) (node (lf 12819095703) (lf 175925887369248) (lf 7315431461) (lf 3424597))) (node (node (node (lf 565253) (lf 15033171973) (lf 565253) (lf 565253)) (lf 8560118009301034123400) (lf 6241755205) (lf 1080995317913796814)) (node (node (lf 1319057) (lf 16644186232) (lf 1319057) (lf 1319057)) (lf 1080961229026328720) (lf 118761551593620) (lf 17248944352)) (node (node (lf 7969822186296669536392) (lf 123159932829786) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11584834534455803985946) (lf 123709890928845) (lf 3309873)) (node (lf 2617548835) (lf 5704851525) (lf 1071984270166769830) (lf 3539297))) (node (node (node (lf 79790579942186610048679940) (lf 11275395112) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3020251173) (lf 6375989323) (lf 132507191877809)) (node (node (lf 29138736029715) (lf 109962437656616) (lf 29138736029715) (lf 29138736029715)) (lf 33538661720085) (lf 16711950553) (lf 3227913)) (node (lf 6241361947) (lf 499741) (lf 14967070879) (lf 3391803)) (node (lf 3557105701) (lf 12027736546106338197510) (lf 1117020816129196200) (lf 3342703))) (node (node (node (lf 1679505) (lf 15436144742) (lf 1679505) (lf 1679505)) (lf 1433647) (lf 53331750395977) (lf 3080313)) (node (node (lf 117110136348821) (lf 131953475846196) (lf 117110136348821) (lf 117110136348821)) (lf 1396149973036711958) (lf 1794139) (lf 3227927)) (node (lf 1302559) (lf 4228341791) (lf 141302345474209) (lf 3227975)) (node (lf 88859811084653856798556166) (lf 1477220814650114056) (lf 7315742765) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 12080021509) (lf 1597573) (lf 1597573)) (lf 1333088032240467976) (lf 12175328513094859710530) (lf 7584210991)) (node (node (lf 1433735) (lf 14228267092) (lf 1433735) (lf 1433735)) (lf 8781505959783715651750) (lf 46734814781461) (lf 884796)) (node (node (lf 18143619768329) (lf 119860189937736) (lf 18143619768329) (lf 18143619768329)) (lf 136901614280873) (lf 6241869853) (lf 3375401)) (node (lf 2214846489) (lf 5570617411) (lf 195720318058532) (lf 3359067))) (node (node (node (lf 1613957) (lf 15704342533) (lf 1613957) (lf 1613957)) (lf 10994736874783114616866) (lf 13758980293) (lf 1076488969238724782)) (node (node (lf 1543675923) (lf 102264782405656) (lf 1543675923) (lf 1543675923)) (lf 3557187619) (lf 14564253847) (lf 3219847)) (node (node (lf 50031738740763) (lf 136354072559706) (lf 50031738740763) (lf 50031738740763)) (lf 1548349) (lf 6510338139) (lf 3375413)) (node (lf 3422871587) (lf 117111747289283) (lf 132506789404873) (lf 3457381))) (node (node (node (lf 6198790635083801870468) (lf 12214919222) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4094042157) (lf 7449862223) (lf 141303419314353)) (node (node (lf 29139004497941) (lf 126455112319016) (lf 29139004497941) (lf 29139004497941)) (lf 11363464594523139899412) (lf 16711884953) (lf 3260685)) (node (lf 4093878293) (lf 103916399665309) (lf 53332690051105) (lf 3408193)) (node (lf 99517145063587) (lf 127007486189767) (lf 59930565173291) (lf 3457393))) (node (node (node (lf 1679517) (lf 16107233392) (lf 1679517) (lf 1679517)) (lf 3154468903) (lf 101553901350691461298487312) (lf 3080313)) (node (node (lf 1237015) (lf 116560447045686) (lf 1237015) (lf 1237015)) (lf 105015777091751) (lf 51133398278219) (lf 3473689)) (node (lf 6375612447) (lf 105015911309471) (lf 9445746397716005126304) (lf 3457353)) (node (lf 127005338443943) (lf 128107132035271) (lf 7584194637) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 12482723845) (lf 1335443) (lf 1335443)) (lf 128104447402121) (lf 981897982156300482) (lf 7449927759)) (node (node (lf 1695919) (lf 15033573472) (lf 1695919) (lf 1695919)) (lf 3288703017) (lf 1531270608053633044) (lf 901214)) (node (node (lf 1261025489527685128) (lf 131954818023496) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1116994424628740264) (lf 6510321741) (lf 3506473)) (node (lf 53328528777241) (lf 13624729795) (lf 1612345298024710182) (lf 3244383))) (node (node (node (lf 319495) (lf 16643981317) (lf 319495) (lf 319495)) (lf 129204227498147) (lf 15906513101) (lf 1657386792662171696)) (node (node (lf 3422740499) (lf 123155503644696) (lf 3422740499) (lf 3422740499)) (lf 3691405331) (lf 14497136790) (lf 3416479)) (node (node (lf 87421711769747) (lf 136354475212896) (lf 87421711769747) (lf 87421711769747)) (lf 33539064504349) (lf 6376087583) (lf 3506485)) (node (lf 11476983971) (lf 954873085387358340) (lf 128108608430249) (lf 3408231))) (node (node (node (lf 368657) (lf 13422878792) (lf 368657) (lf 368657)) (lf 7315365933) (lf 13893198023) (lf 9445818464107209818288)) (node (node (lf 83417800140907063963435012) (lf 100067638165556) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 103366442524836) (lf 136903762026697) (lf 3211535)) (node (lf 10537361557) (lf 4228341815) (lf 1585320401457348640) (lf 3522881)) (node (lf 810742502000967812) (lf 15503843527) (lf 13355929156955920744490) (lf 3359091))) (node (node (node (lf 385041) (lf 10201735192) (lf 385041) (lf 385041)) (lf 7449468967) (lf 132506252353737) (lf 136904835801273)) (node (node (lf 10256632915856606773254) (lf 128655075131446) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 104465954168998) (lf 12765570287955625000986) (lf 3195163)) (node (lf 6375596055) (lf 4228358193) (lf 876643) (lf 3195211)) (node (lf 127005875298467) (lf 128106595131529) (lf 893005) (lf 57349))))) (node (node (node (node (node (lf 155655) (lf 1187845) (lf 155655) (lf 155655)) (lf 8486322024707295297670) (lf 8560262142083443769480) (lf 131957302050988)) (node (node (lf 385055) (lf 12214255633) (lf 385055) (lf 385055)) (lf 16040468655) (lf 5704933443) (lf 1153058409375531192)) (node (node (lf 100615985488019) (lf 119859250413626) (lf 100615985488019) (lf 100615985488019)) (lf 101717107974313) (lf 999920078253801626) (lf 3277089)) (node (lf 14966595743) (lf 175926021685280) (lf 7315677253) (lf 3342673))) (node (node (node (lf 73733) (lf 14228168788) (lf 73733) (lf 73733)) (lf 6789194545579406164104) (lf 5436448837) (lf 132507192058031)) (node (node (lf 401425) (lf 16107044881) (lf 401425) (lf 401425)) (lf 132503030849709) (lf 120960776315076) (lf 141303956250849)) (node (node (lf 6789122479188201341064) (lf 128657088397396) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 34638710399019) (lf 123709890978005) (lf 3309867)) (node (lf 725166411895472272) (lf 5704818755) (lf 131407143297191) (lf 3473761))) (node (node (node (lf 1630343) (lf 10200743943) (lf 1630343) (lf 1630343)) (lf 1053944578930204834) (lf 5436465223) (lf 141303419363561)) (node (node (lf 10403111059) (lf 98967321215016) (lf 10403111059) (lf 10403111059)) (lf 33538661834789) (lf 16711885013) (lf 3383707)) (node (node (lf 1286173) (lf 136355146301546) (lf 1286173) (lf 1286173)) (lf 4094074909) (lf 15101321423) (lf 3473719)) (node (lf 3557072931) (lf 56630151028807) (lf 1117024664621465800) (lf 3391851))) (node (node (node (lf 9887797121271134814212) (lf 15033171975) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12684992677) (lf 8781650092566125297862) (lf 679987)) (node (node (lf 99516339658901) (lf 123157382692916) (lf 99516339658901) (lf 99516339658901)) (lf 1499191) (lf 136904298930329) (lf 3227925)) (node (lf 12684861589) (lf 516127) (lf 123710025179345) (lf 3195205)) (node (lf 56628003282983) (lf 44535120437257) (lf 7584194667) (lf 3375481)))) (node (node (node (node (lf 9518817198302440767492) (lf 10201636888) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26940786647049) (lf 58829979639883) (lf 62129856929839)) (node (node (lf 1433745) (lf 13422362641) (lf 1433745) (lf 1433745)) (lf 12819226791) (lf 1744981) (lf 15705260218)) (node (node (lf 6715326495144419672198) (lf 131953878499386) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 136901614297257) (lf 6241869909) (lf 3162407)) (node (lf 14966579351) (lf 1597507) (lf 195720318304324) (lf 3473749))) (node (node (node (lf 1122437) (lf 15033475168) (lf 1122437) (lf 1122437)) (lf 8560118009301034107016) (lf 7315497029) (lf 1080995317913796782)) (node (node (lf 1450129) (lf 92369177608216) (lf 1450129) (lf 1450129)) (lf 1080961228892078224) (lf 120960574849172) (lf 3162371)) (node (node (lf 7969822190145161576584) (lf 126458467762266) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11584825526706189451290) (lf 123709890928797) (lf 3195187)) (node (lf 2885984291) (lf 5704884293) (lf 127558852591782) (lf 3375461))) (node (node (node (lf 79791760533807327459983364) (lf 12080021511) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4094009387) (lf 7449731147) (lf 141303419347177)) (node (node (lf 46730922074131) (lf 116559507521576) (lf 46730922074131) (lf 46730922074131)) (lf 1387141674136125476) (lf 15101272217) (lf 3178765)) (node (lf 2214830101) (lf 4094074925) (lf 1008928926708908190) (lf 3440955)) (node (lf 3557138469) (lf 13490512067) (lf 1117024664621220008) (lf 3375473))) (node (node (node (lf 1286277) (lf 15704342535) (lf 1286277) (lf 1286277)) (lf 3288719399) (lf 62128917192777) (lf 3080313)) (node (node (lf 6641530511650192507012) (lf 136351522422836) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1396146124410372118) (lf 52233044189267) (lf 3375385)) (node (lf 2214846491) (lf 4228309039) (lf 9445746397716005191888) (lf 3342663)) (node (lf 100616656707747) (lf 1477224663142154248) (lf 7315742797) (lf 3473785)))) (node (node (node (node (lf 1204359) (lf 12080685108) (lf 1204359) (lf 1204359)) (lf 1333091880732508168) (lf 12175328519692063703115) (lf 7449960551)) (node (node (lf 1695879) (lf 14630469649) (lf 1695879) (lf 1695879)) (lf 1450033) (lf 51132995510293) (lf 753724)) (node (node (lf 10330320810210796666888) (lf 123158724870216) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 136901614280857) (lf 53332555767885) (lf 3408169)) (node (lf 53328528793625) (lf 97322144410151951708749891) (lf 1892455) (lf 3391835))) (node (node (node (lf 1105927) (lf 15704563818) (lf 1105927) (lf 1105927)) (lf 10994736881380318609451) (lf 14832738507) (lf 1974385)) (node (node (lf 1812111379) (lf 109961363914776) (lf 1812111379) (lf 1812111379)) (lf 3557187603) (lf 14966907031) (lf 3227907)) (node (node (lf 50031738707987) (lf 126458870415456) (lf 50031738707987) (lf 50031738707987)) (lf 4094124085) (lf 6510338127) (lf 3391797)) (node (lf 6644129827) (lf 117111747322053) (lf 132506789404841) (lf 3506533))) (node (node (node (lf 7379382255801213173892) (lf 12482723847) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7315267629) (lf 14027448523) (lf 9445818464107210014928)) (node (node (lf 46731190542357) (lf 128654135607336) (lf 46731190542357) (lf 46731190542357)) (lf 1387141674136010772) (lf 123709622493385) (lf 3293453)) (node (lf 6241361941) (lf 103916332482716) (lf 53332689952801) (lf 3440961)) (node (lf 99517413499043) (lf 15503794375) (lf 61030076801067) (lf 3482023))) (node (node (node (lf 1679533) (lf 16643981319) (lf 1679533) (lf 1679533)) (lf 4228243499) (lf 132505178595529) (lf 3080313)) (node (node (lf 30238650343447) (lf 119858981978166) (lf 30238650343447) (lf 30238650343447)) (lf 105015777091735) (lf 51133398278171) (lf 3490073)) (node (lf 4228112411) (lf 105015844192430) (lf 9445746397715736690848) (lf 3490121)) (node (lf 127005875314855) (lf 128106595147913) (lf 7584194605) (lf 3219847)))) (node (node (node (node (lf 1597587) (lf 12483338298) (lf 1597587) (lf 1597587)) (lf 128104984289445) (lf 1053955576194228418) (lf 7449927727)) (node (node (lf 927837191354318982) (lf 15435874321) (lf 927837191354318982) (lf 927837191354318982)) (lf 62125695672361) (lf 1531274456545656852) (lf 901182)) (node (node (lf 1261025489527668744) (lf 136352864600136) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1116994424628641944) (lf 6510321693) (lf 3522857)) (node (lf 6509830173) (lf 1613893) (lf 1612349146650951718) (lf 3318163))) (node (node (node (lf 581639) (lf 16644087928) (lf 581639) (lf 581639)) (lf 102816082649251) (lf 14832738501) (lf 13577312605488510795824)) (node (node (lf 5570224147) (lf 126454038577176) (lf 5570224147) (lf 5570224147)) (lf 3959840803) (lf 122060287819926) (lf 3449251)) (node (node (lf 102815008776339) (lf 128658296356966) (lf 102815008776339) (lf 102815008776339)) (lf 4094124085) (lf 12913153249393756454942) (lf 3522869)) (node (lf 93469629776035) (lf 954875284410613892) (lf 136905372803273) (lf 3424615))) (node (node (node (lf 630801) (lf 14227767303) (lf 630801) (lf 630801)) (lf 11879686315) (lf 16040714443) (lf 9445818464106941382832)) (node (node (lf 99516071190675) (lf 102266661453876) (lf 99516071190675) (lf 99516071190675)) (lf 103366442524820) (lf 119311307448473) (lf 3244303)) (node (lf 12684861595) (lf 516155) (lf 12986944728738600452128) (lf 3547567)) (node (lf 1368103) (lf 8486430125394151096454) (lf 13355938164155175485482) (lf 3391859))) (node (node (node (lf 647185) (lf 11274616849) (lf 647185) (lf 647185)) (lf 7449600047) (lf 8265082710607389065360) (lf 140754200363224)) (node (node (lf 10268893331) (lf 131953610063926) (lf 10268893331) (lf 10268893331)) (lf 104465954168982) (lf 12765561280206010400794) (lf 3244315)) (node (lf 6375858207) (lf 4228358177) (lf 811075) (lf 3293515)) (node (lf 127005875364007) (lf 8560262142083443769540) (lf 892973) (lf 1105925))))) (node (node (node (node (node (lf 286739) (lf 1089553) (lf 286739) (lf 286739)) (lf 1384489) (lf 8560262142083443753096) (lf 130307833036972)) (node (node (lf 647199) (lf 12215001142) (lf 647199) (lf 647199)) (lf 11745452199) (lf 5704933395) (lf 1925339)) (node (node (lf 10671546515) (lf 123157785346106) (lf 10671546515) (lf 10671546515)) (lf 101717107974297) (lf 1810525) (lf 3326241)) (node (lf 10671579287) (lf 1441185969645944864) (lf 7315677221) (lf 3375445))) (node (node (node (lf 172037) (lf 14630469637) (lf 172037) (lf 172037)) (lf 8560081976655523119240) (lf 6241787981) (lf 131407411994831)) (node (node (lf 663569) (lf 16107315312) (lf 663569) (lf 663569)) (lf 132503030849705) (lf 990910679573102740) (lf 17249009904)) (node (node (lf 7969714099905612644488) (lf 131955623329876) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11584834534455804051498) (lf 121510733455565) (lf 3178801)) (node (lf 1008894837821505680) (lf 46734412161093) (lf 130857454854342) (lf 3490145))) (node (node (node (lf 1122313) (lf 10201653272) (lf 1122313) (lf 1122313)) (lf 1417261) (lf 6376005711) (lf 141303419363537)) (node (node (lf 84672462880915) (lf 100066832859176) (lf 84672462880915) (lf 84672462880915)) (lf 33538661834773) (lf 14564368537) (lf 3178761)) (node (node (lf 2214830107) (lf 136355548954736) (lf 2214830107) (lf 2214830107)) (lf 499765) (lf 15101321375) (lf 3522871)) (node (lf 29140078370853) (lf 56630151012419) (lf 1117024664621465768) (lf 3285391))) (node (node (node (lf 1286289) (lf 15033491552) (lf 1286289) (lf 1286289)) (lf 15906218149) (lf 1712209) (lf 203416228479026)) (node (node (lf 117108525703317) (lf 126455917625396) (lf 117108525703317) (lf 117108525703317)) (lf 34638307680295) (lf 136903761928345) (lf 3277077)) (node (lf 14832345237) (lf 4228341815) (lf 141302345490649) (lf 3162439)) (node (lf 56628540153895) (lf 1477224663142154308) (lf 893035) (lf 3408249)))) (node (node (node (node (lf 1204357) (lf 11274616837) (lf 1204357) (lf 1204357)) (lf 1333091880732508196) (lf 58829979607107) (lf 7584211047)) (node (node (lf 1695889) (lf 13422960712) (lf 1695889) (lf 1695889)) (lf 16040452263) (lf 51132995625029) (lf 7315628093)) (node (node (lf 1253401) (lf 136351925076026) (lf 1253401) (lf 1253401)) (lf 136901614297241) (lf 51133398294557) (lf 3227943)) (node (lf 14966841503) (lf 4765294659) (lf 195720318304292) (lf 3490133))) (node (node (node (lf 1220741) (lf 15435874309) (lf 1220741) (lf 1220741)) (lf 1400875) (lf 7315628109) (lf 1080995317913600174)) (node (node (lf 1712273) (lf 98966247473176) (lf 1712273) (lf 1712273)) (lf 3691421747) (lf 990910679573102740) (lf 3187075)) (node (node (lf 7969822190145161560200) (lf 128657491050586) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11584834533905444192282) (lf 1008927827197264028) (lf 3277107)) (node (lf 3422855203) (lf 97926090784102505085681668) (lf 130857387475110) (lf 3391845))) (node (node (node (lf 79791760605864921497911300) (lf 12080701492) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7315234859) (lf 6375989319) (lf 132507057856721)) (node (node (lf 46731190509587) (lf 119858042454056) (lf 46731190509587) (lf 46731190509587)) (lf 1387141674136125460) (lf 16711885001) (lf 3195149)) (node (lf 4093911069) (lf 4094074909) (lf 1843297) (lf 3350935)) (node (lf 88253503491431971867082756) (lf 127007083520195) (lf 1925227) (lf 3408241))) (node (node (node (lf 1417349) (lf 15704580202) (lf 1417349) (lf 1417349)) (lf 4228259887) (lf 101553310987325458780586000) (lf 3080313)) (node (node (lf 7822122132367603810436) (lf 102266795671606) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1396149973036613654) (lf 52233044189259) (lf 3408153)) (node (lf 2214846487) (lf 4228309023) (lf 8302034753247350751392) (lf 3408201)) (node (lf 127004935774371) (lf 1477224663142137864) (lf 7315742765) (lf 3506553)))) (node (node (node (node (lf 1335431) (lf 12214255621) (lf 1335431) (lf 1335431)) (lf 1333091880732491784) (lf 120410416455883) (lf 7449960527)) (node (node (lf 1433759) (lf 14630920282) (lf 1433759) (lf 1433759)) (lf 3288719401) (lf 1531274456545771588) (lf 7248511036)) (node (node (lf 1261025489527685140) (lf 126457259802696) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 136901614182553) (lf 6510321749) (lf 3424553)) (node (lf 6509830175) (lf 13356277955) (lf 1612349146651181126) (lf 3277149))) (node (node (node (lf 73735) (lf 16107044869) (lf 73735) (lf 73735)) (lf 102816082665643) (lf 14027432133) (lf 62129856946257)) (node (node (lf 3422724115) (lf 116558433779736) (lf 3422724115) (lf 3422724115)) (lf 3959873587) (lf 14899937478) (lf 3252619)) (node (node (lf 10404224882845128286226) (lf 128657893703776) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 499771) (lf 6510338079) (lf 3424565)) (node (lf 87650737709102135901454371) (lf 7822338331541218279556) (lf 136904835915977) (lf 3539301))) (node (node (node (lf 7379454313395251101828) (lf 12483354682) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4094009381) (lf 14027448519) (lf 9445818464107210014896)) (node (node (lf 46732801155093) (lf 131952670539816) (lf 46732801155093) (lf 46732801155093)) (lf 101716973625493) (lf 136904298930389) (lf 3326221)) (node (lf 6241624093) (lf 103915929829532) (lf 53332555735073) (lf 3473729)) (node (lf 99517413531813) (lf 13893165251) (lf 13355938164705535475786) (lf 3506545))) (node (node (node (lf 918828892453732484) (lf 16644104312) (lf 918828892453732484) (lf 918828892453732484)) (lf 7449468971) (lf 132506252353743) (lf 141303956185305)) (node (node (lf 10256524826167014998022) (lf 123157516910646) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 101717107859607) (lf 52232909905947) (lf 3522841)) (node (lf 6375596059) (lf 105015844192414) (lf 9445746396616225063072) (lf 3539273)) (node (lf 100617059360931) (lf 128107132035269) (lf 7584194637) (lf 3416479)))) (node (node (node (node (lf 1597603) (lf 13422362629) (lf 1597603) (lf 1597603)) (lf 128105521160357) (lf 1679437) (lf 110620845065368920025317422)) (node (node (lf 1187857) (lf 15436226662) (lf 1187857) (lf 1187857)) (lf 7583703085) (lf 121510599237829) (lf 770110)) (node (node (lf 88520954929301) (lf 119860995244116) (lf 88520954929301) (lf 88520954929301)) (lf 1116994424494424216) (lf 6241820749) (lf 3162411)) (node (lf 6509830169) (lf 46734143692867) (lf 131407277777095) (lf 3342687))) (node (node (node (lf 1122439) (lf 139271) (lf 1122439) (lf 1122439)) (lf 129204361715875) (lf 15906480325) (lf 13577312605488510795824)) (node (node (lf 5570256915) (lf 128653061865496) (lf 5570256915) (lf 5570256915)) (lf 3959840787) (lf 14899789974) (lf 3482023)) (node (node (lf 120407194820755) (lf 131956831289446) (lf 120407194820755) (lf 120407194820755)) (lf 4094124077) (lf 15101321435) (lf 3359031)) (node (lf 1351717) (lf 954875284611965060) (lf 136905372803241) (lf 3457383))) (node (node (node (lf 237573) (lf 14228185172) (lf 237573) (lf 237573)) (lf 11879686309) (lf 14966972615) (lf 9445818463007429755056)) (node (node (lf 117108257235091) (lf 109963242962996) (lf 117108257235091) (lf 117108257235091)) (lf 101167217803412) (lf 136903762026649) (lf 3260687)) (node (lf 10805813397) (lf 4228309023) (lf 1585320401457250336) (lf 3359043)) (node (lf 30239321546787) (lf 1646665) (lf 1071986469458493610) (lf 3424627))) (node (node (node (lf 253959) (lf 11275477032) (lf 253959) (lf 253959)) (lf 11879702699) (lf 8855378520966094717072) (lf 140754200363192)) (node (node (lf 100615985504407) (lf 136351656640566) (lf 100615985504407) (lf 100615985504407)) (lf 101167352037526) (lf 12765570287405265141786) (lf 3277083)) (node (lf 10805829787) (lf 4228259873) (lf 811043) (lf 3342667)) (node (lf 6715398561535624495238) (lf 7969930299079227113608) (lf 132507057873101) (lf 1089543))))) (node (node (node (node (node (lf 548883) (lf 1187973) (lf 548883) (lf 548883)) (lf 26940786663461) (lf 50032947060803) (lf 1957999)) (node (node (lf 9961593105864873607174) (lf 12482723857) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226795) (lf 6107586627) (lf 1925307)) (node (node (lf 12282159251) (lf 126456320278586) (lf 12282159251) (lf 12282159251)) (lf 136901614297269) (lf 53332555817045) (lf 3457315)) (node (lf 12819095707) (lf 175926021586976) (lf 6644342821) (lf 3391829))) (node (node (node (lf 303109) (lf 14630821978) (lf 303109) (lf 303109)) (lf 8560118005452542083208) (lf 7315529805) (lf 131407411994799)) (node (node (lf 1187977) (lf 16643981329) (lf 1187977) (lf 1187977)) (lf 797232803100295312) (lf 120960776315028) (lf 17249009888)) (node (node (lf 7969822190145161576596) (lf 136353669906516) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11584834534455804051482) (lf 121510733455517) (lf 3211569)) (node (lf 1335331) (lf 5167980613) (lf 130857454854310) (lf 3514795))) (node (node (node (lf 40134926082057) (lf 11274616839) (lf 40134926082057) (lf 40134926082057)) (lf 3288703019) (lf 7449747535) (lf 141303419363505)) (node (node (lf 1220629) (lf 102265856147496) (lf 1220629) (lf 1220629)) (lf 29140480991253) (lf 15101272265) (lf 3211529)) (node (lf 1946378261) (lf 499757) (lf 14967070927) (lf 3359035)) (node (lf 3020234789) (lf 12027628456416746422278) (lf 1080992019110232232) (lf 3309935))) (node (node (node (lf 1417361) (lf 15435874311) (lf 1417361) (lf 1417361)) (lf 15906349229) (lf 53331750412361) (lf 2039929)) (node (node (lf 117110136316053) (lf 128654940913716) (lf 117110136316053) (lf 117110136316053)) (lf 1396149973036711974) (lf 9150593986187708924056) (lf 3162391)) (node (lf 14832607389) (lf 4228341807) (lf 141302345490641) (lf 3211591)) (node (lf 88858040197222780681601030) (lf 12101424440460528091144) (lf 7315742797) (lf 3424633)))) (node (node (node (node (lf 1335429) (lf 11275378728) (lf 1335429) (lf 1335429)) (lf 10920688686960707141640) (lf 12175256455500821782594) (lf 7584211023)) (node (node (lf 1302663) (lf 14227767313) (lf 1302663) (lf 1302663)) (lf 16040583343) (lf 51132995624981) (lf 884828)) (node (node (lf 18143619768341) (lf 116561655005256) (lf 18143619768341) (lf 18143619768341)) (lf 101716973658265) (lf 6241869901) (lf 3309863)) (node (lf 1318945) (lf 5033730115) (lf 195719646969892) (lf 3539285))) (node (node (node (lf 1351813) (lf 15436128358) (lf 1351813) (lf 1351813)) (lf 10994520702001000833058) (lf 14027432139) (lf 1080995317645164718)) (node (node (lf 1204243) (lf 100065759117336) (lf 1204243) (lf 1204243)) (lf 3959857203) (lf 14967054487) (lf 3195139)) (node (node (lf 1269787) (lf 131956025983066) (lf 1269787) (lf 1269787)) (lf 855787295844155546) (lf 1826911) (lf 3309875)) (node (lf 2886000675) (lf 117111478853827) (lf 136905372803303) (lf 3424613))) (node (node (node (lf 110512261243017) (lf 12214255623) (lf 110512261243017) (lf 110512261243017)) (lf 3288703013) (lf 7449731143) (lf 141303419314385)) (node (node (lf 46732801122323) (lf 123156577386536) (lf 46732801122323) (lf 46732801122323)) (lf 1387137825643986964) (lf 14564270233) (lf 3244301)) (node (lf 6241394717) (lf 103916399665325) (lf 53332690051153) (lf 3375425)) (node (lf 95119098552483) (lf 13893181639) (lf 61030211084331) (lf 3441009))) (node (node (node (lf 1417373) (lf 16107044871) (lf 1417373) (lf 1417373)) (lf 7449485359) (lf 101553901283135817486237712) (lf 3080313)) (node (node (lf 7822230220957683957892) (lf 109963377180726) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11437260579116744491030) (lf 52233044189211) (lf 3424537)) (node (lf 4228128799) (lf 105015911309487) (lf 9445746397716005191840) (lf 3424585)) (node (lf 100617059377319) (lf 128106595147973) (lf 925805) (lf 3539321)))) (node (node (node (node (lf 1597575) (lf 12214902838) (lf 1597575) (lf 1597575)) (lf 128105521160359) (lf 120410416439491) (lf 7449960495)) (node (node (lf 1695903) (lf 15033171985) (lf 1695903) (lf 1695903)) (lf 7583703087) (lf 1531274456545771540) (lf 7449862207)) (node (node (lf 1261021641035644936) (lf 128656283091016) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 833265998702641304) (lf 53332555767837) (lf 3457321)) (node (lf 2214830105) (lf 13624713411) (lf 1612349146651181094) (lf 3162463))) (node (node (node (lf 188423) (lf 16107217008) (lf 188423) (lf 188423)) (lf 102815948431523) (lf 14832771277) (lf 1657386792662171728)) (node (node (lf 1812127763) (lf 119856968712216) (lf 1812127763) (lf 1812127763)) (lf 3691405347) (lf 14899937430) (lf 3350935)) (node (node (lf 10404368998033204142098) (lf 131956428636256) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33539064504365) (lf 6376087631) (lf 3473717)) (node (lf 11208532131) (lf 918844288368394372) (lf 136904835915945) (lf 3359079))) (node (node (node (lf 237585) (lf 13422362631) (lf 237585) (lf 237585)) (lf 7315234853) (lf 14966989007) (lf 8892402629997261095088)) (node (node (lf 46732801187861) (lf 136350717116456) (lf 46732801187861) (lf 46732801187861)) (lf 846777897163456660) (lf 123709622493337) (lf 3162383)) (node (lf 10805813403) (lf 1564735) (lf 1585320401457348688) (lf 3506497)) (node (lf 774711505958748292) (lf 15503777987) (lf 13355938164705535475754) (lf 3539313))) (node (node (node (lf 253969) (lf 10200743953) (lf 253969) (lf 253969)) (lf 4228243495) (lf 132506252353741) (lf 141303956185273)) (node (node (lf 10256632912558071889926) (lf 126456051843126) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 105015642742935) (lf 12765570287955625001034) (lf 3162395)) (node (lf 4228112407) (lf 105015844126878) (lf 843875) (lf 3162443)) (node (lf 127005338427555) (lf 128107668906181) (lf 7584194605) (lf 3383707)))) (node (node (node (node (lf 873787397950718084) (lf 13422862408) (lf 873787397950718084) (lf 873787397950718084)) (lf 101716705222793) (lf 5167996997) (lf 132507192090855)) (node (node (lf 139273) (lf 15704342545) (lf 139273) (lf 139273)) (lf 7583703081) (lf 119311307415701) (lf 7382745150)) (node (node (lf 101715094462613) (lf 123159530176596) (lf 101715094462613) (lf 101715094462613)) (lf 1531963) (lf 6241820701) (lf 3195179)) (node (lf 87046200935750735069642768) (lf 4899512387) (lf 131407277777063) (lf 3408225))) (node (node (node (lf 1237127) (lf 1187847) (lf 1237127) (lf 1237127)) (lf 837765199746654370) (lf 1695823) (lf 1657386792661942320)) (node (node (lf 10134659219) (lf 131951596797976) (lf 10134659219) (lf 10134659219)) (lf 92484965266054652776169490) (lf 15101272277) (lf 3514795)) (node (node (lf 837756402579759250) (lf 136354877866086) (lf 837756402579759250) (lf 837756402579759250)) (lf 4094124061) (lf 123710025195727) (lf 3408183)) (node (lf 29139809902627) (lf 1630279) (lf 132506789159081) (lf 3506535))) (node (node (node (lf 630813) (lf 14630469639) (lf 630813) (lf 630813)) (lf 12685025453) (lf 16040714439) (lf 811091)) (node (node (lf 117108525670547) (lf 116560312827956) (lf 117108525670547) (lf 117108525670547)) (lf 103366241058964) (lf 136904298930377) (lf 3293455)) (node (lf 12684894365) (lf 516151) (lf 1585320401323032608) (lf 3490115)) (node (lf 56627600613411) (lf 40136939708425) (lf 1941613) (lf 3506547))) (node (node (node (lf 385031) (lf 12080021521) (lf 385031) (lf 385031)) (lf 11879702695) (lf 8855446076609906966672) (lf 140754200232120)) (node (node (lf 10671562903) (lf 109963645616186) (lf 10671562903) (lf 10671562903)) (lf 855785096552431766) (lf 14967087323) (lf 3178785)) (node (lf 10805829783) (lf 4094042145) (lf 7181492323) (lf 3178833)) (node (lf 8486285992611741450374) (lf 8560226109437932765320) (lf 132507057873069) (lf 1106053))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb724a3c0e70951 0x384254494983a2 0x253608084b89297 0x19ac3ec87f70fc5) (w 0x1b64043494f8cca 0x1abc3f986d892a3 0x244a4a9c00b010e 0xf4c25a49558752)) (q (w 0x25661a2869092af 0xd9434d495b8bde 0x1b5c3f8877e92bb 0x25863fb873c92bf) (w 0x18c35587f10d95 0x1aac00549638016 0x259635680cf0d57 0x18c366c6b10d99))) (q (q (w 0x125a4b4c6d912cf 0xb324b5c6b90f0e 0x247a4b6c6b90e66 0x794173495592aa) (w 0x25c635e87b092df 0x1d0c3dec7d30f79 0x22e406a88e292e7 0x25de3fa87e492eb)) (q (w 0xa3c04d49798f5a 0x25f62f2895892f7 0x25fe2bc85e50ba9 0x26060f685b70b55) (w 0x260e2bc85e10bad 0x12da4bdc45f12f5 0x15ec00549858986 0x1992358c6b10d5e)))) (q (q (q (w 0x15dc2c649878902 0x262e1d4858e9313 0x1cc44c6c7f70f6d 0xab40f282cf0b32) (w 0xabc19d82ca931f 0xf4c2da85aa9323 0x2656351867a9327 0x266626489978b5e)) (q (w 0x1cca4cdc30705f9 0x2676337897792ee 0x12624cfc4c10971 0x1f843b449a18902) (w 0x268e1e985aa8ed3 0x269635e87eb0ce5 0x1c643b9c6bf0ee5 0x26964d28716934f))) (q (q (w 0xb3a4cfc3d3133d 0xabc4d4c027004a 0x26b63f186729357 0xdbc04d49af8d86) (w 0x26c640187fb06e2 0xc943a3c6c30e8d 0x1c363f0870c9367 0x26d63b887d30fd5)) (q (w 0x16524dbc5770b1d 0x142434949b98786 0x26f63f487ce9377 0x25e433749bf8fce) (w 0x16544c687e29383 0x20d4306869a9387 0x25c439b49c58d46 0x27261888680938f))))) (q (q (q (q (w 0x1ce24e5c7f50f0d 0x1e2a4e6c78d0f4e 0x12643d8c7b10fa6 0x27461df84b8939f) (w 0xbf24e9c6bf0f19 0x1ccc16749d58606 0x275e33787e50fea 0x1ae44ecc7e50cd9)) (q (w 0x1b0439d49db8f0e 0x277630d80868e77 0xfa440e46d98db2 0x278625f84b693bf) (w 0x1a724f1c9af0e79 0x279e25b89e58a5e 0x126441089e9897e 0x943f286b90f0e))) (q (q (w 0x11444ee49eb8052 0x20043fc869d0d36 0x27b62a484bc93bb 0x8c4f7c9a50421) (w 0x12da4f8c80d004e 0x27a441449f38a5e 0x14c434e49e9833a 0x165c35c87b893eb)) (q (w 0x126a4fbc60d0f5a 0x258439849f98a2a 0x27f6266867a93f7 0x1cf436187110421) (w 0x28062a284b693ff 0x268601480251341 0x19fa501c1f305f9 0x130c3404a058986)))) (q (q (q (w 0x28261eb84bc940f 0x128a505c2111019 0xc0c4f84a0d8762 0x1cc43fb87d893e3) (w 0x1af438b4a0f8cca 0x284619a86928e2f 0x1be2509c30705f5 0x114434d46f98fe6)) (q (w 0x17044e44a158d3a 0x28663f3866a942f 0x203250dc7530d76 0x20b42e08a1d83ca) (w 0x16f450e882c943f 0x1fa43a94a1d8b5e 0x1fc437b4a218fce 0x288e35d87e68def))) (q (q (w 0x287e0ed8993143d 0x289639e87f70e9d 0x12ea513c3b30945 0x20b42978a2987a6) (w 0x19ea515c9c50d3a 0x1e9c3794a2d8b76 0x46c518c7ed145f 0x28d63fa87ac9467)) (q (w 0x209451bc53d096d 0x14bc34c4a399342 0x28f63fa87329477 0x1bcc35f87ed0cd9) (w 0x8c2e08a0a947f 0x111c34c4a0b804e 0x290e299855d1483 0x19fa522ca3d0ea1)))))) (q (q (q (q (q (w 0x18543504a47860e 0x16bc33d4a498a6e 0x293635d87a09497 0x1562527c28b0135) (w 0x28f43764a518a62 0x8c08d82d314a7 0x275252ac027004a 0xf4c2d249d583e6)) (q (w 0x296651a871294af 0x165a52dc1f30b4d 0x166252ec5770c1a 0x15dc2ca4a5f8aee) (w 0x26da531c60d14c3 0xdda532c029004e 0x26a533c18d0516 0x1fa438a4a019402))) (q (q (w 0x1fec0fd8a0094d3 0x186434c4a019006 0x1c6e360871a94d7 0x26b436187b714bd) (w 0x29b652c8a64935b 0x279a537c3070d01 0xefc25e49e781e2 0x1ae43c389f894e3)) (q (w 0x674539c11b0dda 0x132426188291042 0xa4012802313ce 0x29de2f7868e94eb) (w 0x20a40ce834514a9 0x27cc535882d1402 0x1ad436d8087087e 0x284c37483011022)))) (q (q (q (w 0xd7c1b0881501f2 0x3c440080010ff2 0x27ce53a817706ae 0xb4a53ac39507b5) (w 0x1e341a286bf0e72 0x940118a728e73 0x29c41f34a738052 0x1db434e852f0aa6)) (q (w 0x145424d87870d72 0xa4012802314e6 0x130c41084cd103a 0x12622a9c4c91052) (w 0x1e1c1678a718cc6 0x284c35c88110e66 0xd7c08d88150dda 0x9c0128023033a))) (q (q (w 0x20842a983570052 0x27cc26484c31052 0x1fd43cf455381e2 0x299441649f38f0e) (w 0x29e619d832694e7 0x1ade04386b70dc1 0x114429d82790f3a 0xd7c34d869d05ce)) (q (w 0x27e2370c8010ff2 0x277a4fcc029004a 0xa401183bf07a6 0x20844d086e093bf) (w 0xd7c4f589e90cc6 0x1e1c3f186c30e7a 0x67441487e50d72 0x1fb435f86f30236))))) (q (q (q (q (w 0x1b8601180250cda 0x15c41df846507cd 0x1fc43cb43e7897a 0x3c407986e08f2f) (w 0x27c2370c5531072 0xd5c18082fb03b6 0x150c50049dd93ba 0x12fc1ab84b70602)) (q (w 0x27a60ce882913d2 0x12f24f8c4451481 0x208451c856513be 0x1b6c4ee882d13d2) (w 0x3e441486e90d6a 0x1bcc08d816d033a 0x1af435f87870ee2 0x1f943f587ed0d72))) (q (q (w 0x8c00087f90cda 0x1b8440a80f1004a 0x277e2a988391022 0x209440e853d07cd) (w 0x28e44d08505098e 0x20b44f488210936 0x1ba435a86db13ba 0x5b40ce80f91052)) (q (w 0x1dc4379811b031e 0x1ae435e86bf0f0e 0x19b43f287eb0fda 0x9401180010ff2) (w 0x1b8440a80f10052 0x277c2a988391022 0x9415689d687cf 0x27ac41446b5804e)))) (q (q (q (w 0x46c1bd8663033a 0x1ccc37982d3059e 0x1f943f686b90d7e 0x9c01280230cda) (w 0x3c42a9883907ce 0x154e2f7869087cf 0x271435446bd866a 0x1afe2db85bd105a)) (q (w 0x844370ca6d1059 0x9c0118a1d0b5e 0x1540c7812a8de7 0x1aec3a98a2b070e) (w 0x1aa414f82150e2a 0x1afc40686f3106a 0x1fec01380230042 0x202426880f11006))) (q (q (w 0x29ca379c35f07ce 0x5b40cf49a18b5e 0x1aa414f854d070e 0x1eb43a989a1106a) (w 0x1c4c38a86b90d76 0x8c35f880d0422 0xf9c02e8801004e 0x16d43708a0a80bb)) (q (w 0x1afe4c687aa8d77 0x76c35686ff00b9 0x284c4cd86e706ae 0x1fe4379881501ee) (w 0x19fc34080f10002 0xf9c404831309a2 0x17614f82148003 0x26ea07bc35f0d39))))))) (q (q (q (q (q (q (w 0x14bc07b46e1868a 0x3c41868815096e 0x1bce1f3880909a2 0x26ac40c89b105f5) (w 0x287c17e88148dff 0x205235dc6bb03b6 0x1ccc16786ff055a 0x20741f4876d0d72)) (q (w 0x1a041df845d0d76 0x9401189850972 0x1a4a35dc029004e 0x208437fc3450a2a) (w 0x1ce451c47158d76 0x1aec41087151052 0x9c01284d10de6 0x20441f3880901e2))) (q (q (w 0x1a02000c8390002 0x76c17e46bb89a2 0x1c56189867c8de7 0x169a399c3130cfd) (w 0xd7c34d473983b6 0xe1a4d0c607103b 0x179441849ab84de 0x27160ed85ac9363)) (q (w 0x16924ebc3570d39 0xf3c25d49dd8c42 0x181c34d49df8a86 0x1dc63e9877093d3) (w 0xbf24f5c9db0931 0xa0c3294a0183d6 0x181c34c4a0b8cba 0x287e1e984b8943b)))) (q (q (q (w 0x262a515c4c50971 0xf442d24a398cbe 0x29b6023811a9483 0x7f253dc43b0775) (w 0xf5c2d285ab0c46 0x42404d4a7d803a 0x169425e86230c42 0xed253fc3d714fa)) (q (w 0xf644ee43b58876 0x188c0fb85a693bb 0x2a0e0f982289503 0x2a160db82f505b9) (w 0x2a1e1cb84310775 0x16323bbc7f10eed 0x1e6c3e34a89938e 0x1f1e043861d0dbe))) (q (q (w 0xea42c587b10929 0x2a3606a82cc9517 0x125a547c3450d25 0x1a3a548c7ed13a6) (w 0x1ab43554a938bca 0x1ab61d4858a8d57 0x18a54ac0d5092d 0x16e42d246cb8d96)) (q (w 0x2a660ce8118952f 0x207254dc6130b2d 0xab41744a9d8c26 0x9541278388953f) (w 0x95412783809543 0x25a64b480869547 0xd7c1734aa58336 0x2aa60ce8388954f))))) (q (q (q (q (w 0xc02357c7f30d5d 0x17842c54aab86ae 0x26f43774aad8af2 0x2abe1af82e8937b) (w 0x27406580d312c5 0x1a42558c83f1006 0x31c16e4ab38bca 0x1cf43fb86ea956b)) (q (w 0x1cf6105811a8dd7 0x15e42f383ab0b15 0x120c2428962956f 0x2aee0f285989573) (w 0x2af6282839b0955 0xba255fc5150d1d 0xe9c2c54ac186b2 0x2b1623586409587))) (q (q (w 0xb62563c46b0c6d 0xd5c34d4ac9860e 0x2b361568aa69597 0x1d62567c6130b29) (w 0xd6c4fa46c18d82 0x2b462bc858c8eb3 0x1f9435c87ad0b19 0x182434c47ad8cda)) (q (w 0x2b561ad869a95a7 0x16b256bc1f90b55 0x15e43d64ad983f2 0x2b76188867c95b7) (w 0x2a0a56fc9c11315 0x2ac0538ae18616 0x2b964fd82e895c7 0x18e2573c3a90929)))) (q (q (q (w 0x6742ac4ae9853e 0x2bb614f821295d7 0xb4a577c35f05d9 0xcc43494af18392) (w 0x1f9e52687e695e7 0x29360ce866d0ab2 0x1b0e36187d90cc9 0x19ba3ecc35b0d39)) (q (w 0x271c4c54a919522 0x1eea57ac1c90596 0x1fa43a047bb8fd2 0x2bde30686988e83) (w 0x1a0257cc46b0aad 0x13342014afb899a 0x29c57ec3d30b6a 0x1f9c3344aff815a))) (q (q (w 0x2c062ef858a8fcf 0x1ae635c878715cd 0x26223c3c4d10e65 0xe6c2544b038392) (w 0xc64073831a960b 0x28ae0808a2a8633 0x2742583c2ad0595 0xc3409549d181e2)) (q (w 0x2a405381011613 0x2c36354867a9617 0x152a587c6871141 0x29da588c56109fe) (w 0x2c4432c4b138a0a 0x1a6434786070bbe 0x2b4055808d0112 0x2c4c452852f0a0a)))))) (q (q (q (q (q (w 0x2c56073812c9623 0x1a4a3e5c7f70f95 0x3c41744b178676 0x1e963d387a49633) (w 0x196258dc6130d31 0x14c45754b1d8c0e 0x286650c87e90f42 0x21a4e1c9c30cd1)) (q (w 0x1ae43f246db8db6 0x178456846b98cd2 0x276e4ed8494963f 0x1f42590c4810d71) (w 0x2c3c44447d18fa6 0x14143478a110bca 0x2c8e0f685a6961f 0x2c963518a771149))) (q (q (w 0x1eda58ccb19096d 0x6742af49af935e 0x1ab2594c46b164f 0x12f2595c5770bde) (w 0x2cb600d83d70216 0x1d12597c5ef0c6d 0x1a1445047458eb6 0x1562599c6131663)) (q (w 0x13044ab4b35829a 0x1dbe3f4876e966f 0x1eba377c7e90ddd 0x1fa43c447af8fd2) (w 0x2ce614f86408f13 0x12aa59dc2af0595 0x162a255c02d0062 0x106a35fc5950d7e)))) (q (q (q (w 0x271c1654b3d872e 0x1b5e3f886d6967f 0x24ea52cca590421 0x129a5a0c5770af2) (w 0xab44764b438986 0x294c1664b45855e 0x2d1e2668a2c94a7 0x12a2573c48115cd)) (q (w 0x1f7a5a4c02d0062 0x12543c689870f4e 0x104527478d8902 0x1f6e3ed8664930f) (w 0xb9a527c5bd15b9 0x2a2a5a5c2b506b2 0x10e423d4a8b8aee 0x2d3619a89088873))) (q (q (w 0xb7416c816301d9 0x2d460c68376969f 0x1e8428d8b350d25 0xdd404a8372966b) (w 0x6240c6898486e7 0x2d4e0fc830086eb 0x2d5615a8365064d 0xeb25abc1f305f1)) (q (w 0x2d662c685910af6 0x180a3b2c7f10ec9 0x165a300c60100e6 0x170457d46038aee) (w 0x1ede3e587b696b7 0x1a623e5c5c10d01 0x257c0434b5d8a62 0x2d7e2988b1a92bf))))) (q (q (q (q (w 0x2d862e084cd0d05 0x1a3a5b1c6870481 0xefc2d24b658a12 0x3040ac80ee96cf) (w 0x1d8e3f9876296d3 0x1c9a5b5c0c70599 0x2a366c0630d9a 0x146434746af8d5e)) (q (w 0x2dbe264867e96db 0x162a5b8c5091239 0x1e6c3694b738cbe 0x54c16646d380c6) (w 0x2dde29a869c96eb 0x9e41734b7986da 0xd343494b7b84f6 0x21a5bfc51b16fb))) (q (q (w 0x17fc03a46d78dae 0x1fd43e145ff8bfa 0x1cd63f487348f87 0xf642d64b818596) (w 0x2e1603983549707 0xaa25c3c19d0705 0xc45434b8984b6 0x2cf62188b3c950f)) (q (w 0x75a5b4c02d16d1 0xbc0ec41d7805e 0xef601883bc83b3 0xeea1dbc031076d) (w 0x1040ff43bb8062 0x80e020820283ff 0x692100c0410401 0x2ac15441a58152)))) (q (q (q (w 0x7f602081fc8553 0x25ea085c03f0215 0xf4029497b8086 0x14601e805080a7) (w 0xaaa0d1c0a90345 0x2ac15342ab8156 0x3be01680ee854f 0x3aa076c02d01d9)) (q (w 0x2b423e40eb805a 0x11fe056847e88fb 0x15223dc0ad08f5 0xc41dc4055807a) (w 0xf6e02183da8773 0x2b8a53dc03114f5 0xc41da4ae38b6e 0x29d60218a74876b))) (q (q (w 0x10e2585c4d11615 0x2ac5c44439815a 0x36601280d89713 0x11ba026c0230099) (w 0x294238446f814a 0x126011804888e3 0x11b2025c0230095 0xa41d6446d814a)) (q (w 0xf2601d83c8875b 0x79a1e3c03b078d 0xe40f441e78072 0x3e601b80f883d3) (w 0x67a0e6c0270399 0x28c150419f8142 0x3d601b80f48543 0x29f2596c0171659)))))))) (q (q (q (q (q (q (q (w 0x5c53f4a7d802e 0x1afe2bb86be94ff 0x18a005c6b30015 0x1b3c03146b38da2) (w 0x18e36a80628d9f 0x21a368c6dd010d 0x1c1c0da40878dbe 0x1b5639782be836b)) (q (w 0xafa36ec72b057d 0x1d741c942bf8e5a 0xe4e3af83928dbf 0x1992383c7dd0cc9) (w 0x1f4c0da46658fbe 0xe4e3d38392836b 0x1e4237ac75b0de9 0x1fdc36f472b8fee))) (q (q (w 0x1cb63fa87488dbf 0x1f6a397c7f50f25 0x1fa438347498fea 0x1b9e3f886e68e0f) (w 0x1c72385c7f10e15 0x1fcc38f471d8fe2 0x1d6e3f987788e3f 0x1b2236ec7f30db9)) (q (w 0x1f8437146c98fc2 0x1ba63f086e88dc7 0x2a384c7e10e11 0x1f14359400b8fc2) (w 0x1b463e286d08d67 0x21a3aec79b0ef5 0x1d3438240878f36 0x18e3a680628e0b)))) (q (q (q (w 0x7a01fc03f003d 0x1fec00f40938126 0xce019801e8e9b 0x7a01ec03d003d) (w 0x10c00f40418082 0x23e047801e8087 0x7a048c091003d 0x218400f475f9082)) (q (w 0x1dee42a801e8ef3 0x7a3c8c849003d 0x211400f479390d2 0x1e9e426801e8f37) (w 0x7a3e2c859003d 0x21d400f47d390da 0x1f76432801e8fb7 0x7a3efc851003d))) (q (q (w 0x21c400f47e190ba 0x4e009809a803f 0x26a00ac0150135 0x1ffc04d4017802e) (w 0x13601a804c8137 0x12a024c0350091 0x27c026404b806a 0x12604f8048809b)) (q (w 0x14a025c09f0095 0xac02840538056 0x156015805480a3 0x1d3213ec27d1711) (w 0x1ff4019474d8042 0xf6015803c8067 0x26a3afc8050ebd 0x209c3bc409b900e))))) (q (q (q (q (w 0x1dee40d877a8ef3 0x1e4a3c8c80f0f21 0x202c3cd4793905e 0x1e9e40987a68f37) (w 0x1f4a3e2c81f0f89 0x20ec3ed47d39066 0x1f7641587dc8fb7 0x1f823efc8170fbd)) (q (w 0x20dc00f47e19046 0x1fa60e38988803f 0x7941738a250701 0xe023f8c2b506b2) (w 0x16d434047f386b2 0x75a3fbc4d90feb 0x1fee16e82db04c6 0x23623ffc1c91321))) (q (q (w 0x16b2403c8ad061a 0x4fa413c0430082 0xcec2a9484180e2 0x212608382fa908b) (w 0x213625481650945 0x23aa428c7ff11b1 0x29c02a4855908a 0xff61d783fc80ab)) (q (w 0x2166017802d05b9 0x250242ec3650d39 0x162a430c5ef0bca 0x3dc47648658af2) (w 0x21b62f2858a90d3 0x2b4c47c48719682 0x2e2642e887591f6 0x2a6a434c7d910d1)))) (q (q (q (w 0xfc25c4a9b8afe 0x7dc2d64b8b8086 0xa2414681ba971b 0x2e462f288f8971f) (w 0x2e4e1ac83350701 0x2e5622b845d0805 0x2e5e25483950971 0x25a25ccc2b505cd)) (q (w 0x2e6e2ac8a430a26 0x24825cec5770e91 0xeac24a4b9f8aee 0x1b6a5d1c5131743) (w 0xabc3a44ba58dd2 0x2ea614f87f0974f 0x5c00980150ef1 0x2842ae4895912a))) (q (q (w 0x16d433d4bab814a 0x13f25d7c4d9175b 0xc3433f4bb1816e 0x25a25dac4dd1767) (w 0x125a5dbc36906ce 0x245a5dcc0d50a0e 0x18fa5ddc94108d6 0x79454d4bbd853e)) (q (w 0x7160e282ca977f 0x40417d4337866e 0x2f0e23485569783 0x254a5e2c10101d5) (w 0x12da5e3c1e303be 0x2f2e2628bc98202 0x25a25e6c0471531 0x19ea5e7c89b10ce)))))) (q (q (q (q (q (w 0xe341e44bd18986 0x1b6c37480f897a7 0x1226244800a97ab 0x26125ebc75911c1) (w 0x23325ecc52f01e2 0x2be445f4bdb8eb2 0x2f7e2898bc297bb 0x2f8624184850d55)) (q (w 0x163a378c7710de1 0xb3c248c65f0922 0xcde157833697c7 0x144e28b851312cd) (w 0x1692211c4230abd 0x2f5c4714be58c3e 0x2f9e0e4859097af 0x26760e4899d1675))) (q (q (w 0x179e2bc85e70bad 0x84a5f4c04707d9 0x4c0204beb808e 0x35c1664bed802e) (w 0x2e1c52282cc97df 0x13345d64bf181aa 0x2fd61d4859097e7 0x2fde4428b0b10f1)) (q (w 0x3d25fcc9f10aad 0x3d61748b7b174a 0xe8624183a10929 0x1b2c28983ab0935) (w 0x25a25d2c6d712a2 0x9e41064bfb84ea 0x28e424a4bfd84de 0x15e44a14a398752)))) (q (q (q (w 0x27c051821497ff 0x7e41ec8bec9803 0x287e2678a1e9807 0x7e425e854717d9) (w 0x40450f4c059806 0x30262688bb2980f 0x8425f8c33317e1 0x1aac36481df0096)) (q (w 0x35c06786cb0d9e 0x1cfc4f382e89817 0x6e60dc823e93cf 0x8fe24184850d5d) (w 0x303649b86091269 0x303e35b879d0a75 0x1a740ba827508a2 0x1d1c19383250d36))) (q (q (w 0xccc1ad82af0e62 0x1ac2609c7ff1823 0xf4c2d646b18afa 0x1b2c1d086ae982b) (w 0x2a4260bc0d30196 0x25442898c17047e 0x16c452b4c178dae 0x306e1d483e89833)) (q (w 0xe8c36580cd0d5d 0x8fc54884950756 0x33636b89510a26 0x46a289c3bf07c9) (w 0x18244744c1d81a6 0x18344724c1f91ce 0x15e44734c2191d2 0x2fe62998bf89847))))) (q (q (q (q (w 0x1ffa612c2310655 0x15dc57a4c278e6a 0x30ae34289349853 0x2c5a2e9c5d30461) (w 0x26cc3984c2d8a2a 0x1b2c4d9c337049a 0x2c5c348851d0a3e 0x2854157833b0dae)) (q (w 0x233c44b882910c6 0x30c6613874a985f 0xabc19d8275064a 0x233c6178c338d36) (w 0x5d46188326985f 0x30bc34e82af0676 0x30be1ad8c2d119e 0x1acc05986fd026d))) (q (q (w 0xcde1578337059a 0x30c619d899d114d 0x45a2adc9f10ab5 0xf9e012802307ce) (w 0x2d0a2e8c5d10461 0x14bc5e54c35818e 0x30e6233855c986f 0x2f0a61dc613127d)) (q (w 0x14d419b4bc38a32 0x2dfc193869d0a32 0x1f9451e872d162e 0x26ca61ec2af0676) (w 0x30cc4a849b3855e 0x1a4428c89b312ce 0x14cc29a833b162e 0x208434e8b7f1867)))) (q (q (q (w 0x21ca61fc85b111e 0x30f46198c418cda 0x29545e58808987b 0x14bc2a88c3d14ab) (w 0x30c434e8b170676 0x1ad440a4c4389d2 0x1a7461e88390d6b 0x30c662184e91862)) (q (w 0xc9c08c86ef0e95 0x1bf45e581371086 0x1acc0018037006a 0x14645bf82af1866) (w 0x14bc19d86911366 0x30f658b85510a6a 0x31c0788a530231 0x2f2c5a1898510ee))) (q (q (w 0xcec52a8c3d013e 0x15442978505055e 0x1cb41934a53962e 0x1bf417481370e7e) (w 0x1acc0018037109e 0x14645bf82af1866 0xcec34889b3162e 0x2b9440a40038a6a)) (q (w 0x25b2000c0011352 0x130c5a189e7018e 0x294c00080031106 0x141433382af0676) (w 0x30c4000c69d162e 0xe61f84e916fe 0x2fea4b6c0150fb5 0x2cec192869b04ae))))))) (q (q (q (q (q (q (w 0xabc3f28a3d0e5a 0x1cdc3b883e494a7 0xefc1f782cd1192 0x128c25a80c70736) (w 0x235c2618b4317a2 0x14642a78a530cda 0xcec58b86910a0a 0x211c406887b055e)) (q (w 0x14cc29a852f16fe 0x543c848c98d3a 0xc46488ca94a7 0x1e52001cc2f06b6) (w 0x1d2a290c5210d66 0xc9c3cac2cd0e6a 0x26cc290814902a6 0xcec58b8691085a))) (q (q (w 0x225c41488c9855e 0xc467835b14ab 0xcda001cc2f09d2 0x5bc08c4ae582e6) (w 0x584096417782ee 0x224c619869c97f7 0x2dfc4fa882510be 0x1a72617c00306b6)) (q (w 0x1f94396832709de 0x1a742778b169863 0x1ffc3988747064e 0xcec617892906b6) (w 0x233a617c003055e 0xe0018c2f17b6 0x259a5b8c51516e1 0xd9c5edc9510bf2)))) (q (q (q (w 0x30ce34288e6985f 0x284261ec6990c2a 0x1e9a621c8e30a2a 0x22040098017002a) (w 0x311e19a8b86988b 0x19b43f189611631 0x2f2c46c82b506ca 0x1a4258cc52f098a)) (q (w 0x312e19e8c498bf6 0x2c643ec4c4d92ce 0x22b44758c4311be 0x212c4088c2e9633) (w 0x30be299853510fe 0x84c59b804711b9 0x9bc30d827911ca 0x30bc34d8bdb189f))) (q (q (w 0x1a4c347833d067e 0x1c5c43f884b1022 0x14bc461866d0fd6 0x25425edc5330a6a) (w 0x20441b38c2f989a 0x4da626c87f1096 0x31461928329057a 0x259c19e8691049a)) (q (w 0x1a6c62789510df2 0x2f6c28c851b189a 0x204429785350a66 0x1cb4274887f1096) (w 0x19b43f587170fca 0x109c4b44bdb9186 0x1a3c2ab8bf9067a 0x1a741b383690d26))))) (q (q (q (q (w 0x146461e8c2e989b 0x2cd41b48367189a 0x288c3d28bdb0d3a 0x238c58c866d0fda) (w 0x237c43f884b1022 0x2c6600188eb1886 0x2b025edc35b188d 0x17ec3f44ac1856a)) (q (w 0x45437883e4985f 0xe6c1f788ad11ba 0x3c406383bf023e 0x2d0c25a867f0946) (w 0x153c261898517a2 0x1f64282852f0aa2 0x237c58c88e31422 0xc5eb80031886))) (q (q (w 0x1bc61578bf08007 0x2dd258cc42d12cd 0xfb219cc2af0672 0x2dd602383eb17a6) (w 0x2f4e0ac80c101d5 0x8425ebc1f505f1 0xd401c8bf18392 0x310e0fd85ac987b)) (q (w 0x31362ae84250ab1 0x2e1a627c6d10e05 0x31561ad8c538666 0x106a62bc6a70005) (w 0x1c43428c5988b2 0x2f4c07583950a06 0x316e2618b430946 0x31761ca83ef076d)))) (q (q (q (w 0xf2262fc4cd12ad 0x31865f483eb073a 0x2c2608084d11611 0x295a3fac4e50fe9) (w 0x11c6304c638b6a 0x31960ed8a5c98c3 0x319e19581bf0461 0x1c8c3698685113d)) (q (w 0x316a634c6110462 0x316e4c28b43017e 0x31ae012802705a1 0x31b614d85f70c71) (w 0x1f64298835b0001 0x2b94633400198ae 0x30b461f4ae59322 0x2c5a000c00106b6))) (q (q (w 0x43462d8c3f8a0a 0xe0a633c4c3096a 0x2a3c4b085510e9e 0x22ac61b88c505d2) (w 0x14bc4c280f118ce 0xd6c4fa88cd0d3a 0x419d8c57055e 0x1d3c61688ca8e9f)) (q (w 0xabc57240018002 0x1d3e36987230676 0x1e52455c7350599 0x13bc5a18327018e) (w 0x17423cac2af0a0a 0x1e5458b41b38366 0xcec24587d914aa 0x142c60945d186b6)))))) (q (q (q (q (q (w 0x295644b8863162e 0x247a572cc4f033d 0x446785d114aa 0x1314253400198ae) (w 0x295626084a28ba3 0x304e0cd81530ab1 0x1b3a61bc4810929 0xcec4ce4c4f8d92)) (q (w 0x31be1ad8b8698cf 0x1d8c4b381c716b1 0xe5c21883b696b3 0x165a639c4a318e3) (w 0x305a63ac58103be 0x6741c34c178382 0x31e62fb869098ef 0xcfc3494c7b867a))) (q (q (w 0x1aa40014c7d8a36 0x31fe2d786808007 0xf4c47286131865 0xd6c266869b096a) (w 0x140c22c8a749867 0x39408f813f18fe 0x12d405f8c5b01fe 0x130c5a189850946)) (q (w 0x2844282851511be 0x14bc29888e11866 0x238c62b80030fb2 0x255a001c31f0002) (w 0x132c5e44957898e 0x25964b286ca9867 0x1a6a62bc0630f05 0x2b42b94c818c12)))) (q (q (q (w 0x2c442ba4c838152 0x2c4664180a9015a 0x3002641c15d0ae9 0xea45564c858392) (w 0xd9c308869a990f 0x294051863e9913 0x323656988d29917 0x323e2a2854317d9)) (q (w 0x24ea648c77f08d9 0x324e34c8ad30c1a 0x2c7a64ac9cd0931 0x15e457a4b1f8392) (w 0x326629184a6992f 0x317264dc395076d 0x32765a184a90a52 0x199264fc0471835))) (q (q (w 0x319c4a2466593a6 0x143c2888bb693a7 0x1c742778c2498cf 0x1a5c64586cb0e9e) (w 0xce4157833b18d6 0xcdc63488928e9f 0xc9c34d8c3102ea 0x178c0df874f064a)) (q (w 0xb2c64483390bea 0x2c5c3488c7b18d6 0x1fac51e872d0fa2 0xcec157866b0fca) (w 0x6fe3ec89d310aa 0x28c19bc5ef0c81 0x1e544644339814a 0x228c41a833b162e))))) (q (q (q (q (w 0x25423a7c54d124a 0x1a6c50a817504ea 0x1cc43a38325064e 0x147c4d989670ffe) (w 0xabc58b86910a3a 0x20d4437874f0676 0x9d63ec835b1146 0x9d23a3c0d5022d)) (q (w 0x6fe00181bf108a 0x9260d582490461 0x35433689770599 0x6fc42288d484eb) (w 0x1e5605f80ea8e9f 0x1a6242ac48109f1 0xfb444548c98a6e 0x29d24bbc0a5013e))) (q (q (w 0x274e25c89b388ba 0x12b601680310959 0x29aa612c61f0b4d 0x5c01f4c318a6e) (w 0xe7c4b14c69802a 0x16342c785f90bf6 0x34406486610562 0x1cd43d782d30596)) (q (w 0x5ec4a840c9868a 0x42a635c44d01a3 0x273424b4ca1830a 0x273619d850b059a) (w 0x9b452e87b70c71 0x1ede30685ef04ee 0x328e0aa825112cd 0x31aa652c4bf0945)))) (q (q (q (w 0x5543db8ca792ce 0x1a4434d8255074e 0x26242c58a650d1e 0x15dc2f787cf0f5e) (w 0x1a42654c03b0c1a 0x32a431c869b06f2 0x12d2654c60d0bde 0x19a44538cab8986)) (q (w 0x1ebc5118b2b111e 0x14bc6548c8b0f9e 0x183434c83bf0c1a 0x32b61c683c69953) (w 0x1a3c212854f08d9 0x322c31b86d70efe 0x1a6c3db817b0bde 0x1a642268ca90076))) (q (q (w 0xec6534caf8c1a 0x32c618382f8994f 0xb94161888310fe 0x12143348707114e) (w 0xd5c3b186af075a 0x10a40ed81a91446 0xb943b383c685cb 0x10a40aa8255194e)) (q (w 0x29743478691071a 0x1eec4c4858b14ca 0x113465787cf0f5e 0x15dc2f7803b1952) (w 0x183434d87b70d32 0x1a441bc863885cb 0xb942ca87bb0f9e 0x17bc2bb860d0d36))))))))) (q (q (q (q (q (q (q (q (w 0x15f4158874885cb 0x1ede1a58c4886f3 0x226400a80130fb9 0x297620f83ac8fbb) (w 0xb2a624c1830345 0x1cd42c68ca98cc2 0x2d643c04caf8f5e 0x28d43e64b5988da)) (q (w 0x162c65acae91967 0x32ba65bc5790c12 0x8ba657c3450392 0x19aa0d7c271035e) (w 0x27da138c637137e 0x26fe2bb8b0303ca 0x2ee24fbc7490e7d 0x16ec2024bb98902))) (q (q (w 0x32ee07382da9973 0x72c5684cbd8626 0x32fe25f84a695a3 0x1a562fd83470d29) (w 0x33061d583a312c5 0x1e4c3c88c29103d 0x342d785bd0b76 0x1562614c011001e)) (q (w 0x5fc0d24cc393e6 0x1fca662c12d0252 0x19d42b647f3853e 0x197c24c45718ae2) (w 0x2cae5958792998f 0x19fa59fcb3f17cd 0x332e2688cc9862a 0x262c167865f1929)))) (q (q (q (w 0xaa264ac1c90752 0xbc113822b04fe 0x1aaa666c06d0056 0x2c72667c57b0afa) (w 0x165c2ef829308ca 0x1ef42c5821307da 0x1d0c51a87170ee2 0x15dc0f28b990e7e)) (q (w 0x16ac31181fc963b 0x63c09141fd8b4a 0x334e0e487ac99a3 0x2b6a66ac3d3105d) (w 0x19b43ed4adb8392 0x1d242c1849499af 0x187c60c45839396 0x336e24982ce99b3))) (q (q (w 0x1f822c1c5830d1d 0x3428285150956 0x1a6a66ec011001e 0x1a425bdc36b16f6) (w 0x14cc34c4cdf8676 0xda45bb4ce18c1e 0x338e198869096ef 0x2732672c4bf1691)) (q (w 0x141425549cd81aa 0x273624089cc8957 0x1a3a673c38f081d 0x33ae2fc8ce98a3a) (w 0x1f84676c4c31691 0x46c1f1846e99df 0x11e4263840499e3 0x20aa679c0310056))))) (q (q (q (q (w 0x10941f24cdd99ba 0x3cc17443a7874e 0x1a1c3e943e586da 0x33de214868e99eb) (w 0x1a7267cc5f917ce 0xdb41748cfb82f2 0x12c06a83ac86db 0x1b5a1d6c7610d8a)) (q (w 0x141434947618c2a 0x33fe2f28cf499fb 0x1bae08b86eb05d5 0x16dc00f8b2b103d) (w 0x19ec18b8c290b82 0x44007800d0cfe 0xd1440b82ad0582 0x1a8c4ad801e9657))) (q (q (w 0x1cdc4b88b2b1853 0x434008800f001a 0xb342648b491046 0x35440b82ad068a) (w 0x2cae2648b491046 0x33ba680c5bd062d 0x34595882b0dfe 0x2e1a595c011001e)) (q (w 0x1fbc360834506be 0x2cac3ed88170cda 0x2e1e008800f001a 0x2e1e5c38ce51055) (w 0x9d2672c4bf0949 0x2e1c4118d03868a 0x205c1568b2b0fb6 0x2cae006800f0022)))) (q (q (q (w 0x2e1e34e8a15181d 0x3392682c8050ffa 0x1a02672c031005a 0x28841c14d078b6e) (w 0xd0c5f74d098cda 0x342e1a2838097df 0x25a25cecb9d0e7d 0x10b40a7826f02e2)) (q (w 0x1a7434d8a1504ae 0x2a3c1658d0b0706 0x1d0451e875312b2 0x20143fe80210e7e) (w 0x2c407a4d0d868a 0xb3434d8a1506da 0x63c1c187530e6a 0x343417480f1024a))) (q (q (w 0x1ff4016802b06be 0x132c40b82ad100a 0x2cae1a28b2b1016 0x2d22686c44d0b29) (w 0x313c0244d0f898a 0x337666e86929a23 0x12a2595cb2b068a 0x2d243f04d13898a)) (q (w 0x7161a081c49a2b 0xb7a68bc6890ef5 0x265c41b4d198662 0xe040f2829f105e) (w 0xb7c18883310f22 0x3c006802f05ba 0x204c40b802d0022 0x142c24b4d1b9656)))))) (q (q (q (q (q (w 0x142c34944978902 0x337451b87791a3b 0xb7c1988b491046 0x44007800d005e) (w 0x3c45958813005a 0x12525a4c81705d2 0x162c0e0842d047e 0x25444b383ab136e)) (q (w 0x842cc8597089e 0x15dc68a88050ffa 0x346c3518a4b0f26 0x6740cb88371056) (w 0xa5414f82990322 0x1e443cd83830702 0xb7c18883130662 0x1fbc335883b05ba))) (q (q (w 0x28d44e587bd0ea6 0x1cfc3a187410e8a 0x3c006802f1692 0x2cac409802d0022) (w 0x1d0e1af8816847f 0xad468b423f847e 0x44006800f102e 0x12b4411850b0ef2)) (q (w 0x3c008823f0a0a 0xb7c1988693001a 0x2cac409802d005e 0x8fc2648cdc847f) (w 0xb401782df0662 0x1ab2256cb2b1026 0x258a5a4c3a9198e 0x338c16f439d873a)))) (q (q (q (w 0xb401785ef198f 0x11ba66ecb2b1026 0x3462671c55f088a 0x3456409802d005e) (w 0x343c18d4d179656 0x259c39382a1040a 0x337425688050042 0xbc595881305ba)) (q (w 0x135c4054d1b805a 0x8fc0cd81971056 0x347c1358d1a9a3f 0x347e68b86929a37) (w 0x1554690c44308e1 0x8241d483ed07d2 0x9ac68d82a11046 0x1c9c3f5877119ba))) (q (q (w 0xe0c0a789670f02 0x1b0468b838104a6 0x12b43ed866d0fde 0x1d0c008800f001a) (w 0x201468f842d0042 0xfa422186d684d7 0x734105829507da 0xadc005839f0b1e)) (q (w 0xb9c0b686610572 0x1b2c384826b05da 0x347c0a7842d0d9e 0x20143fe802104a6) (w 0x1dc43f28a351656 0xe043f189610fd6 0x1fbc3608d170706 0x1f6c3a188170cda))))) (q (q (q (q (w 0x44007800d095a 0x1d220b6cd170d22 0x20aa135c2b9090a 0x133c263879b033a) (w 0x8fc008800f001a 0x345c1c1816d0f8a 0x1d0c33687ef0d82 0x3c00684ad0fb6)) (q (w 0x1414347416d8022 0x67406a8114847f 0x155614581fe895b 0x1d0e08084cb146d) (w 0x1a7240bc2810551 0x204a595c16f02e2 0x205c1114cdd85ba 0xe1268bc1f316ae))) (q (q (w 0xac1ab82f719a2 0x5b21c2c16d005a 0x1a143e94cd19782 0x25a268dc3451566) (w 0x12ac5474d1f86c6 0x3400888590f4e 0x1bfc4114d23801e 0x4442c87a71a46)) (q (w 0x20aa692c00f001a 0x1e9c6148d2516de 0x3c006801110b2 0x345a614cd251056) (w 0x5b4036802b005e 0x205c63282229a2f 0x1ef4036802b005e 0x18cc68b87930fd6)))) (q (q (q (w 0x3496008800d001e 0x1e4c6928c6505f1 0x1fac3de816d1a2e 0x3461487db0ce6) (w 0x31963198011001e 0xdbc04d86251705 0x1dec0ed82f906e2 0x2c7c3ff820d0fa6)) (q (w 0x1e442e281c9053e 0x28d40b6863318ca 0x1fac38b87e5147a 0x3461487db0ce6) (w 0x25925c1c011001e 0x10b424c8bef038a 0x197c330857d0af6 0xea44c58a3917ce))) (q (q (w 0x72440287fd0042 0x71406a8c0a92cb 0x20143fe8021059e 0x94c10a41c58392) (w 0x8406a83ad1816 0xeac0e488050ffa 0xd0c36743ad8746 0x2c1d682d30682)) (q (w 0x71415982b10d56 0x2c0c4db83ab0746 0x25943e285b10f26 0x3c010800d0392) (w 0x71640287fd0022 0x2f842168bef0d95 0x8424c849b0cc6 0x28f44e588050ffa))))))) (q (q (q (q (q (q (w 0x302e1e083e8875b 0x1b2c36386ab0092 0x20143fe802112ce 0x1aac362804898cb) (w 0x109c21683a107da 0x33c06a80d718ca 0x262c12b81c3075a 0x1e4c1d485770b16)) (q (w 0x203c2df85b3103e 0x845c18837038a 0x28d469188230ffa 0x1c5c3f28a3d1396) (w 0x1f6c33987eb0ee2 0x44007800d1852 0xe8607e809a838b 0xb401781c519b9))) (q (q (w 0x11c64f88470838b 0x1b403582dd06a9 0x1e6a5c1c02d005e 0x340788101095a) (w 0x12b60b68011001e 0x3342379c0f10de5 0x354164880b070a 0x262c0e181cb075a)) (q (w 0x1e4c14985770d5a 0x203c11381f30456 0x272c51e86c112ca 0x19cc3f287ef146a) (w 0x5b4015802f0752 0x30a43ed8d231046 0x714008800f001a 0xdc41b7809a870b)))) (q (q (q (w 0x28bc256409b82da 0x5b433982fb0fda 0x30a43ed8d231046 0x12b6008800f001a) (w 0x259623983cf07fd 0x33cc41584ad0136 0xb5c3d383850f8a 0x3c006802f1706)) (q (w 0xc4016802b0022 0xac4b2409b838a 0xe0216bc1c50062 0x203c360822b0526) (w 0xd5c336899d0fde 0x30a43ed802b005e 0x21643d38333038a 0x206c007800d0022))) (q (q (w 0x7bc1d0880a8457 0x1ffc166880f01aa 0xbec17c87e5147a 0x1f1416b822b0ce6) (w 0x348c411816d070a 0xccc1578c290fb6 0x3400888590f4e 0x26e04d881b001e)) (q (w 0x181c30685a5105d 0xac1ff8465177a 0x298c66a422b8062 0x1f443de822b077e) (w 0x33343c886730fd6 0x1f6c0e2809b003e 0x44007800d1852 0x207c1c28cdc8137))))) (q (q (q (q (w 0x26e016802f0136 0x8415982b10d55 0x15ec2c741c58ffa 0xa4c32b422b873e) (w 0x1a6a1c2c46505af 0x19844c543a18c26 0x7a1ffc1c9192a 0x42418044ad85ca)) (q (w 0x179467a877a90b3 0x44007800d0ffe 0x298e1ad83a092cb 0x1e9c3c8896519a5) (w 0x3c00687db0aee 0x14e434e49658022 0xe8c0e286ca9707 0x2014010842b1853))) (q (q (w 0x33361a282d298cb 0x33b43cd882301aa 0xb040e48965061a 0x343c8809b02da) (w 0x33fa4b2c011001e 0x33460068011001e 0x1e444b289c71605 0x2596008800f001a)) (q (w 0x33444b28cc71025 0x1a4a4b2c02d005e 0x331e1a48b038a22 0xb4017835305bd) (w 0x33ba668c06d00d6 0x1cc4361883b0902 0x343ff82af133a 0x302a398c011001e)))) (q (q (q (w 0x2594668499d808e 0x206c2bb87311026 0x343c8877912ca 0x3452398c011001e) (w 0x206c3988c0b8666 0x31bc608473192ca 0x1d4427488050ffa 0x5b404d830d0f36)) (q (w 0x44006800f1816 0x28f43f286731076 0x34123fec81b0ffe 0x31bc1c1861b0322) (w 0x1b04605835b15aa 0x1f6c3cd86690fde 0x1ff44098307060a 0x343c8809b1036))) (q (q (w 0x13a40b68011001e 0x1cc639886890e62 0x1ff614c81c70419 0x1e9c6728505151d) (w 0x5b404d87310606 0x206e008800f001a 0x1e9a41dc549096d 0x26c39883031a36)) (q (w 0x44007800d02da 0x1f6c2558a1892cb 0x1e6c40d882b0616 0x26c0b687310612) (w 0x4400789650ef2 0x72c16944ab801a 0x65c08d481b8682 0x71436286cb009a)))))) (q (q (q (q (q (w 0x12641d583a90746 0x35440280210cc6 0x35440d8d03038b 0x272c3f68a2f147a) (w 0x208c10286690fca 0x1f6c184879b0956 0x1cc418187a70616 0x44007816d0136)) (q (w 0xeb45b944ab801a 0xeb64e58a350932 0x10040ce84c71055 0x16e402683d30236) (w 0xea44b387c50d8e 0x2fbc0e183ad0756 0x272c51e81c5059e 0x440078021001a))) (q (q (w 0x35440280310056 0xc2c66b41c5901e 0x3c006816d0136 0x28bc0e243ad8022) (w 0x203c1d687e50fda 0x30a20e2c4ab105e 0xd0c24c87318756 0x28f416782d30cc6)) (q (w 0x203e40280211396 0x1002411c4df0cf5 0xc401583d3099a 0x181c39c49658b6a) (w 0xa7c31f820d0e73 0x2dce0e484ab105e 0x341d489650f89 0x12ac4178011001e)))) (q (q (q (w 0xb040868205063a 0x207a5f7c1c50136 0x1cdc4b28971192a 0x207e0e48663059e) (w 0xffe1d489cf07fd 0xc7440f8bef0931 0x26c160810d040a 0x12ac41780d5038a)) (q (w 0xd0c398858e92cb 0x1cec16782d30cc2 0x25943c5878f12e2 0x201401081c50392) (w 0x2dcc00f402181aa 0x16d4202846508f2 0xffc41587c509be 0xc7414c881f1552))) (q (q (w 0x1d443f283ad0f22 0x1cdc51e87d10e2e 0x3401083411036 0xc40158011001e) (w 0x434255882f0136 0xc72010c0d50582 0x16cc52d402b99da 0x1f4c30f802b0063)) (q (w 0x342f785e5106e 0x25640b68011001e 0xb04255882f0136 0x3c01087e1021a) (w 0x1a42010c00d0022 0xd4a015c5fb068e 0xb401782df0d0e 0x2acc3e9806d00d6))))) (q (q (q (q (w 0x3c00680211026 0x34841f4406b8022 0x1e04036c04717d2 0xbc68c806a838b) (w 0x860108813005a 0x28f44c886870ef5 0xc343ed86730fca 0x1e9c18487910392)) (q (w 0x26c010880b060a 0x34008800f02da 0x35c6328748805b 0x28d42c7880f0922) (w 0xbc68787e0805f 0x20cc2bc8cd30bd2 0x72433987e5005a 0xc243ed87a70f22))) (q (q (w 0x84405830d060a 0x44007800d0136 0x3541ff400d82da 0x462dd8822801f) (w 0x860e182b1059d 0x71c016c1c112c5 0x78c5fe8596805f 0x834129896680d7)) (q (w 0xb204dcbc712a2 0x26a016c9890fd2 0x15dc017802d00d6 0x18344138792805b) (w 0x1114068406b8c0e 0x1ae006806a8137 0xeda068c15b027d 0x3403a416d887a)))) (q (q (q (w 0xd060068b4e80eb 0x209a1a1c00d0bfd 0x3402143ad801a 0x12460068b8a8087) (w 0x24a020c00d0081 0x3401f4093801a 0x23e006808e807f 0x3012048c00d0121)) (q (w 0x345f644ab801a 0x17fe0068c028b2f 0x323a398c00d18d1 0xa744b4400d801a) (w 0x66c28b85588f23 0x1f4e15682e68f4f 0x5400b80130f35 0x181c4e2479b90f2))) (q (q (w 0x1f6e1b2895d05ce 0x201633589791559 0x1642405c5851951 0x2542407c029004e) (w 0x1a6c50a8b2b04de 0x15462a88d089027 0x148c65f481b8d26 0x267c0c5810a903f)) (q (w 0x5c3ef4823966e 0x209e44280150026 0x1564233814d12d1 0x2b0a0a6cbc30aae) (w 0x7c42d3482b8bf2 0x163a419c5b3105f 0xaec3a448379952 0x1bf400586b1026a)))))))) (q (q (q (q (q (q (q (w 0x9ec36886db12a2 0x112c0b980b3028e 0x1cbc27b88550d3a 0x18842a1846292cb) (w 0x5f40ab813e938b 0x12224e7c5030d12 0x130c2514487890e 0xc4418980508913)) (q (w 0x17d419f86ca94b7 0x2722556c68f0d26 0x99c03a4ac38b6e 0xd3c1a88074969f) (w 0xb640b18b4e86a3 0x6c0764b4f85ba 0xbea1dac165076a 0x17522aac2fd0aaa))) (q (q (w 0xc2c33e4b738bc2 0x2a243ff4b8b8b7a 0xcd44764a898392 0x163c33082ce97db) (w 0x300e07384a697df 0x2a405383050255 0x2c462648b10980b 0xea431b8cb30b15)) (q (w 0x142c3474c0b88d6 0x30a662b846e9823 0x1a3a62bc50f0d1d 0x17942c64c658bf2) (w 0x19a44bc858e98d3 0xc0410b82fa98df 0x32561298380991f 0x29c20c9c1930ab1)))) (q (q (q (w 0xd02538c27501aa 0x1d82668c2dd017e 0x311266ac36106c6 0x14f42b64cd78392) (w 0x284a66ec0ad0152 0x114431b4ce586ee 0xd1c1c04ced888a 0x33ce19a869099df)) (q (w 0x2ac267ac0630f39 0x15ec2be851d04aa 0x2d24348868f0b22 0x2cc2558c3a90d5a) (w 0x142c61b4b318bca 0x272c5588b31112a 0xea433987e5146a 0x2342b684c7111a))) (q (q (w 0x2b4054808b0112 0xe8c4b24ab1961e 0x1f944e584950d32 0x142c240866d1522) (w 0x2ac4297853d112a 0x22c0448803011a 0x259643c883f013a 0x22542858b251621)) (q (w 0x22a4264856d0a7a 0x2240468b0f12ca 0x259605680a90116 0x1a6a02ec04700b9) (w 0x2c461b08ab18c36 0x2741b0836312a1 0x94431c4b25907e 0x1a6a2fbc5f70d22))))) (q (q (q (q (w 0x27a2598c61106d6 0xa5c3c84c3786ae 0x1e461a38c78852f 0x15b263cc30d0d01) (w 0x138c58780ad13ca 0x221267fc0a912ca 0x259467f835f1616 0x4b40638a9099ff)) (q (w 0x2d8a681c0a9014e 0x2da4077832f0032 0xc14444812506aa 0x22141ab835b0202) (w 0x120468180f70d3a 0x15b444a852f0a16 0x1940468b0f19ba 0x29c045808900ce))) (q (q (w 0x259424580ad0152 0x12521aaccff1152 0x1a4a1d2c51d074a 0x2da61a48b638a3e) (w 0xd564b284cb06a9 0x7cc43e804715d9 0x143c4b3496583b6 0x259c5924cdd8a22)) (q (w 0xd1c347869d0a1e 0x15b429786910692 0x2a404e8803097e 0x2c3c1aa8891015a) (w 0x225445086150bca 0x22404686890d0e 0x28ec2b64cff8116 0x224405680a9097e)))) (q (q (q (w 0x33fe67f8b0f06aa 0x1f62681c14f0705 0x12fc2b68d058a5e 0x222458780ad0152) (w 0xd561aa889119fe 0x2b405586a70cb5 0x14c407b4cff86aa 0x342434288949a13)) (q (w 0x2264044808b011a 0x1814687c88506aa 0x1a9a302c06700d2 0x195c32c889d0b5e) (w 0x2b405586070c26 0x3204452869b06aa 0x22141af8d0f1142 0x17cc36546058c0a))) (q (q (w 0x22160db81d68be7 0xd4c1bb82d905f2 0x22c044806700ca 0x343e2848a9280cf) (w 0x1a1c34488a1112a 0x22640458089011a 0x6f416c4d1586aa 0x15e4559858d0662)) (q (w 0x2d7444a4d178bca 0x22c044808d0d12 0xd6c44483551132 0xd8c60b4d198d36) (w 0xa7c63b87fd041a 0x76c43e860f0c22 0x16e4452889110f2 0x306426084cf0b5a)))))) (q (q (q (q (q (w 0x27440183d314ae 0x1c5c3f289cb107e 0x19a43f786c10fd6 0xd5444c8d190c0e) (w 0xe0c1d38ca2982f 0x1a5c1df8951070e 0x15742af85ad0a6a 0x183c308846b12ca)) (q (w 0x181c41f809d1006 0x22640ce86051a32 0x2745ea43a786aa 0xd8c34e4965907e) (w 0x2264651c53517ab 0x14cc61c4d1b86aa 0x25941b089aa9873 0x4640588d1b1872))) (q (q (w 0x16cc43e80470236 0x6741d388a519fe 0x1fac3b8871705c6 0x1b043f687a5145e) (w 0x346430386690fde 0x22341aa88990c0a 0xb624b2c8a9182e 0x7241988881060a)) (q (w 0x21f45fe8381037a 0x9bc4528cff0b66 0x1fac38b83610c22 0x181c33487ef0d82) (w 0x21e445486051a32 0x14d436d49ab92ca 0x15f434e8a150016 0x7240678c6f0456)))) (q (q (q (w 0xc141848c4510fa 0x200c04680c70246 0x29c04e808b0112 0x28d4302883f0152) (w 0xd5444c86690fca 0x95c5d241238752 0x1a7450a898b0a6a 0x126c24c85170cbe)) (q (w 0x27440181231692 0x1f944e58a35107e 0xea41aa88990cd2 0x2e6c1be820c8247) (w 0x311443e87fd0392 0xc04182830903b6 0x1a5c1b187a705f6 0x22444d5812306ae))) (q (q (w 0x259443c8101098a 0x200c0468c17111a 0x20fc04e808b0112 0x1fb43d287eb0e2e) (w 0x22a43028d190cd2 0x2222115c3551132 0xa8228bc35b1a2a 0x11c1d387fd84a2)) (q (w 0x46444683870706 0x21e407883d3033a 0x1ca45e484b7096a 0x28542978535010e) (w 0x20fc04e85170d3a 0x28bc3f587710e2e 0x1fbc36087ed0f4a 0xd5444c86050cd2))))) (q (q (q (q (w 0x335a1d3c8a90456 0x21f40808bfd180a 0x33fc0ce85b310f2 0x184413788a5070e) (w 0x1b0411583a706c2 0x19a43f587ef0e2e 0x22640458089011a 0x3464303860506aa)) (q (w 0x724666422b9152 0x31c1848c4510fa 0x234092812b180a 0x2a4053808b0112) (w 0x2a633487e5147a 0x2c943d38bdf12cd 0x1ab409182570d2e 0x1314446889115be))) (q (q (w 0x15dc04e8803099e 0x28d468c861b0c32 0x19a43f687a50fca 0x2264454822b113a) (w 0x2a4302810106aa 0x2a645486050202 0x48e21684270abd 0x49612982590711)) (q (w 0x19621d3cd1b0dad 0x2b405585df0d4e 0x346430688a50c0e 0x145e1aa822b113a) (w 0x6742ae8c1319e1 0x20fc04e8d1b12be 0x346430d86190c1a 0x21e43f687a5145e)))) (q (q (q (w 0x28d428b858b0152 0x226445486690fca 0x8ac44e857706aa 0x1e9c1d386ca8f4f) (w 0x186441f809d1006 0x26245508d190c36 0x6743f28a350a2e 0x1fbc36080a910f2)) (q (w 0x22a4115889d0cd2 0x1cf21d3c3551132 0x1ca436582a102a2 0x21c36b83870706) (w 0x200c1d385350d2e 0x1864306883f013a 0x1fb45178d190c36 0x28d428b89891542))) (q (q (w 0x2a443c819d0fca 0x227433487ef0d82 0xd5444c88a90456 0x2742148422813b) (w 0x21e40ce85170b16 0x1f9451a85770152 0x227433487ed0f4a 0xd5444c88a90456)) (q (w 0x2a63548bb4813b 0x8545f485891589 0x1e8c534876f0fa2 0xa7c235855d0f42) (w 0x2202115c047033a 0x3540788d1519ca 0x1dd437a811b0232 0x2fdc0ce808b0112))))))) (q (q (q (q (q (q (w 0x226430282e3013a 0x16bc2d2408b86aa 0x11ac1df88a5074f 0xea40458be907d2) (w 0x2264631888d008e 0x2fdc68c860706aa 0x108e30282e3013a 0x23425a86850a95)) (q (w 0xefc33a83550112 0x177c1f486590cae 0x11c1d4868f0116 0x2fdc30380ad0156) (w 0x1834452860505c6 0x227428a86131142 0x226404e8d190846 0xe541dd408b86aa))) (q (q (w 0x13342dd8cb90806 0x1834452808b111a 0x1a44488423113a 0x27468c80ad014e) (w 0x152c599889c8117 0x41c1db898515fe 0x22404680690036 0x1a6587848906aa)) (q (w 0x184c450868700cd 0x31fc3544067860e 0xc1c5238067113a 0x2d0c261806901d6) (w 0xd54032887d0116 0x18145858b0f1a32 0x2afc4484065813a 0x195c2ef86810986)))) (q (q (q (w 0x227430688a50b7a 0x2740328ae30616 0x2ac3028d190c0e 0x1961aa8899015a) (w 0xbaa033c01b01d5 0x28d42c5406993fe 0x180a044c7e50aee 0x22e30d869b04ee)) (q (w 0x236063833105b5 0x2762be81a90b19 0xbaa053c51514ed 0x9b415040ab855a) (w 0x26fa056c3830712 0xc3c16e43558bde 0x14cc535442381ce 0x181619a87f28a2f))) (q (q (w 0xd0466880190aa9 0x1e8e00c80ea8e7b 0x1e9e080830505f9 0x1fce29885090aad) (w 0x2c1a401c1951549 0x1bcc108483f868a 0x1bce3778a690232 0x261a2cbc0150b2d)) (q (w 0x541d6487980ca 0x21f60328013002e 0x5c3c948819482 0x1e4e03280150026) (w 0x6e2444c0c31941 0x9340d941b9850a 0x9361c78a5c8367 0x26a446c03b18d5))))) (q (q (q (q (w 0x188c419409b814a 0x15fe2bf8ace9067 0x2f3a448c57916e5 0xabc4e64899905a) (w 0x228601c8bc6913b 0xba3a7c2c10e9d 0x2945ac402f804e 0x18a404c862a914b)) (q (w 0x18ae2f48ad08c53 0x2438c5cd10e1 0x178465b40018582 0x6fe10281be9153) (w 0x165a3edc2b50fb5 0x42425b459780ca 0xa36146859692cb 0xeea4c3c18912f5))) (q (q (w 0x26262008403086a 0x2a524d5c1ef05f1 0x24a24dfc19d1986 0x27365b8891f0a16) (w 0x1cc24ffc5770b15 0x311a520c0650026 0x22b446d835986b2 0x30c09f4a5d91b2)) (q (w 0x2a862f7890a952b 0x231a428c8511189 0xd544764aa58392 0xd5648588c7120e) (w 0x2b1646d82b511b1 0x1afa436c57910d9 0x117443c4acf8c26 0x2b8e0fd85a695a3)))) (q (q (q (w 0x236a57fc4c90969 0xb944744b0b95aa 0x2c9600188da961f 0xbbe1b282b505dd) (w 0x87e032821f00a1 0xe02599c105011d 0x239a14ec347053a 0xf3c25a4b598c26)) (q (w 0x2e6e0ae81a296e7 0x11d61ec84751389 0xc024e2c1851529 0x16e44d14a95820e) (w 0x2e962db85a69347 0x106622c83990831 0x5400980170ef5 0xd7c34f4bc780ca))) (q (q (w 0x14a42958074979f 0x119c1f54bf780ca 0x29644db43c38786 0x26de05f810a88cf) (w 0x261c2d34a59896e 0x261e03282fd0b56 0x294e032801714a5 0x30a2602c5151525)) (q (w 0xb82609c5571826 0xd4a132c26704ca 0xd42133c26302ce 0x1a8c5a342e180ca) (w 0x15cc21b847c86a3 0x79449944378ade 0x5c4b64c1791ea 0xc245e0496d80ca)))))) (q (q (q (q (q (w 0x318e2bc8c68988f 0x1d2634c15f1975 0x149603285270a4a 0x16c431083d10b51) (w 0x1d603280748a4f 0x14a4bdc06512f5 0x194028405380ca 0x29fe0328a7e80a3)) (q (w 0x5a1a1c0650685 0x194009401780ca 0x5603280148027 0x17fa255c0650955) (w 0x19439845ff80ca 0x36032800c8e63 0x296a5a7c065169d 0x774553406580ca))) (q (q (w 0x96464a4a5b856e 0x1a6c50a87c6954f 0xb6418c82de8f8f 0x102620489688633) (w 0x52327c64f0add 0x14444b4423d847a 0x254466e8aac98d7 0x1a7450a85390dae)) (q (w 0x2ab264acc8918f6 0xda463d8c670dae 0x319e30788c8955b 0x2ab66448c95155a) (w 0x144455389671025 0x33cc1c183810a1e 0x325619a835b1422 0xbe263bc29f18ed)))) (q (q (q (w 0x31242b54ca183f6 0xc2c3404c498aea 0xb2a65bc5c109b2 0x2c6265cc381148a) (w 0x2a3c1298813029e 0x1d4c685838312b2 0x142c27d4253868a 0x1d8630b87609633)) (q (w 0x333626b8bf7094d 0x220266bc5b90b51 0x27ba440c5a703f6 0x28c408b49ef808e) (w 0x75a518c0470ce6 0xd061a080ed00de 0x1c40ae847d0ad9 0x339618189aa99bb))) (q (q (w 0x8a4113825d0551 0xfa469083ec99e3 0x345605880f899ff 0xf5c1ec80130085) (w 0x346e1818b569a33 0xa9a690c7090d9d 0x348e32d865304c2 0x349631086231481)) (q (w 0x349e31386251481 0x3072694ca4105f9 0xa6410a4c1d832e 0x115c1fe4aa39546) (w 0x12da1fecb370982 0xf5c2d64d2b820e 0x188431180149a5b 0xd141c14d2f8b5a))))) (q (q (q (q (w 0x34ce1eb80429a63 0x268a17fc0fd05fd 0x15842514d3583e6 0x213407545658aca) (w 0x256c0564d378952 0x2b269cc19d068a 0x13045b94d3b8e52 0x34f60638cbe96e7)) (q (w 0x2a5600981fb1529 0x2c7e58f85e11969 0x344a65ac3d319ad 0x6746884cd781ce) (w 0x13146014d118336 0xaf615e86c29a27 0x15d269fc43508f9 0x180a6a0c4350876))) (q (q (w 0x142c49549af935e 0x35165cd856c9a87 0x148c26984791932 0x352621285209a8f) (w 0x23ac474880511cd 0x35362bc8c6e9a97 0x353e49e8b1b1281 0x31bc61dcc3b1285)) (q (w 0x24fa6a8cb410d36 0x239a6a9c9430742 0x21c444f886b04a6 0x234a6a8cd51004e) (w 0x163c43888e70392 0x140a6abcb411aab 0xfbc25a4d5993ca 0x305c4674d5b87ee)))) (q (q (q (w 0x24dc37888be982f 0x3ba6aec90b11d2 0x3be094812b02ba 0x32aa53cc2af14f1) (w 0x56409f4c5b98b6 0x3586172890a9abf 0x35960018d63920e 0x23aa6b3c52f13ad)) (q (w 0x182440e41bf837e 0x35a649188f1124a 0x2cf26b5c23b0375 0x6340c385030d0a) (w 0xfbc1ca83b89adb 0x1c403983529adf 0xfd421a83bc86a7 0xef400d88409ae3))) (q (w 0x28d46ab48418772 0x35ce6a9866b0fca 0x16fc6acc8411ab1 0x35d61cd8a871ae6) (w 0x25126bbc9e50969 0xd5c6ac4d7985ca 0x1a426acc095150e 0xd7b90c2)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,123156577083445),(1,123157383282747),(5,14647012050793696116740),(6,1013432523383169186),(7,3136315827835799674905),(8,1153058409979584713),(9,113261375897747),(10,113261375938718),(11,113262785314974),(15,1080970574069645424),(16,169328347734036),(21,45),(22,267919925828286292564210884132610034374600720658776068),(23,188186834760201105790816354310),(24,1085498367583641769),(25,106663500726279),(30,106663500726409),(31,106663500767378),(32,106663836401810),(33,109414427410578),(36,145138219417609),(37,145140366901257),(38,145140367032329),(40,11275534473),(41,13423018121),(42,13423149193),(46,10920981438528873594905),(49,15089778950057228369924),(50,136901614280841),(51,878300893853974677),(52,16624574878776999966588936),(53,873787397950546031),(54,6815701749346197538292087801585689),(58,13691617436),(67,14942214005766452543494),(68,207265190436932),(69,24025817135),(70,101167216959509),(71,106663500832914),(72,106664373272722),(73,113812473921682),(77,14462675240287337824262),(78,195720317820963),(83,7584096341),(84,9187559535777523622041),(85,1396146124611698710),(86,96725281694003295951323168),(100,1042367577930015173592267931652),(102,3791291396534409315118354129516423041381351428),(104,851282594758877330),(108,10182836931263069331474),(117,810733705035423890),(118,954848893111279762),(119,534854176828936405283429826696),(122,421968579602586680676597562990033339809798),(123,770103),(124,1252030385236402194),(133,819742003801809042),(145,1585326998728319008),(146,175929175679008),(166,3925063200120050109948091217345804145348624388),(182,130305551278274),(187,1261042532360593416),(201,12986944728738600050713),(207,10625756950164884652056),(209,88521290514584),(210,123156108132508),(215,1342104577746755623),(217,1342132618984276011),(218,128451984121095870547787811),(220,102266125508775),(223,9150666023434606567465),(226,7951516687150691082033133873602585),(230,10773132750418941878306),(235,94569275629730),(236,98967590576290),(243,10846928735012546469922),(244,10847144907794660253730),(254,72846340961471986796920994),(255,1035923583082487970),(256,1035927981128999074),(257,1035927981531652258),(271,101716705083529),(277,4169401061504159391769),(286,1058459173606678686),(287,1810540),(292,1342130966160039973),(294,1459212463790161989),(297,15495544274231052255236),(306,1067454278904684692),(307,121508719968421),(309,1878054926387961875),(312,544997684701659216),(314,4464494904794943995929),(318,16107577515),(326,131405465313438),(331,2292105426830165765949484571869188),(334,175929444253741),(336,11216124826914795126824),(339,97318457409704),(340,131953275027628),(341,131953275011240),(350,1860040527677186067),(351,120894722026998438381764626),(363,8892402629997261094961),(368,112162871140533),(370,925799),(375,1396148323769171990),(383,7010591510957521100953),(396,74961259975859206752632996),(411,202317723467824),(412,24696987665),(416,524942193923181557990164701330),(417,132507057873052),(424,136905372737737),(425,13758865594),(426,72544035516921254399918133),(428,1441205211032379417),(438,170427993702431),(441,12819316918),(442,136903493410975),(444,229253677752355),(450,8892402629997260054577),(457,129660910084843282132140099),(462,115708633899865784369771796588578694283268),(464,7181492286),(466,1531270608053706825),(467,1121528814340202694),(470,1071983717927633042),(474,8154415753665008828565),(475,112163609419970),(476,116561655931074),(477,116561924366530),(478,116561924391109),(481,12101528036446701166600),(483,1468216364308684866),(484,1468229558850871362),(493,1035941177416278210),(498,1396146124410314777),(499,18790686725),(510,69823325328075872181706888),(511,3136315827835799674900),(516,145655974592827369775372087065332959723524),(524,119860459299015),(529,959366237774971033),(539,633897843965326329546490314912),(540,1067476271016558792),(563,3800335546501367627784),(566,12396644407632502292552),(567,12396716465226540220488),(568,1513271053890756684),(570,1085494518890488010),(573,1008921229322191048),(574,1080978823360118984),(575,1080987069898670284),(579,14647124667723489001476),(580,136903963353284),(584,118760276246674),(587,186923084324884),(597,69823546580903520151781526),(598,1080970574069645415),(649,1477290084553793604),(651,6913007695),(656,1947341606001797778061369811271684),(658,121510733455532),(659,1085494517682479270),(680,4464548967234610380860),(681,925756),(682,8486331036854419472534),(685,12986944728738600443936),(690,1157548814259364036),(696,75264229467180991491211424),(703,196819762864198),(705,1878051627853299762),(715,113261375971486),(744,120960574496916),(745,90069069184355891866329122),(755,1630363545428926506),(761,117269973957713831009583108),(763,202317723713581),(767,8523292078996651827358),(768,16108069098),(769,196819964190758),(770,1441214007125401641),(788,131957436268774),(789,195720250826797),(807,596757527166580597898155270304),(818,187473309876274),(842,753709),(853,14351864145614343290884),(854,1603340847549161545),(855,14499438098204019703812),(856,1769969080590188548),(857,14794631044877875544068),(858,100063678734341),(859,15089787958356128956422),(860,544986138151632969),(861,136904768422041),(862,925755),(863,495455339551440964),(864,3547457),(865,227055728476210),(868,3252489),(869,14315015698961427202052),(870,11252856182725641633796),(871,14610163604140780027908),(872,14794640053176776130566),(873,14942204997467551956996),(874,122103647846613067556470802),(875,14351918195407746891782),(876,118478825963331667227705350),(877,14610172612439680614406),(878,118779101842672837326028818),(879,124825206806384765433315395),(880,6510305333),(881,3252501),(883,3186967),(884,3252503),(885,16624574865259053319356424),(887,3449113),(888,3579051190356799823897),(889,1042401130417685462762874150920),(890,3547417),(891,3186971),(892,3219739),(895,6510256181),(898,3350817),(899,231453774987314),(900,3252517),(901,3186983),(902,3252519),(906,1153058409375244441),(907,3481897),(909,3547433),(910,3186987),(911,3219755),(917,3383643),(918,3416379),(919,3416411),(920,927837191354376338),(921,1153058408301502617),(922,3449141),(924,127558851878951),(925,3547445),(926,569516497928940579173858312344),(928,3449143),(929,123709756465305),(930,3547447),(931,10330559516384411435016),(932,229254751731762),(934,106663500726277),(935,131952670105653),(940,6510305339),(941,3219787),(942,3318091),(943,106663500726289),(944,14352066847730554765318),(945,3219781),(946,3187015),(948,3252551),(951,3449161),(952,3481929),(953,3514697),(955,3187019),(956,981891382267494490),(957,873800593164091450),(963,140754199945369),(964,3449173),(966,3615976219646274076722),(968,925741),(969,1035941175671111782),(970,810733705035440277),(971,3187039),(973,927837191354384408),(977,810737553594581141),(978,3514721),(979,100617462005913),(982,66527702040612),(983,3449189),(984,2924885),(987,434221),(989,3449191),(990,3481959),(993,3416427),(994,900826588974825544),(995,277330609097560008754959876102),(997,1121515067961442473),(1000,3481969),(1001,1396149973036736550),(1004,770107),(1005,1396242891365900343),(1006,8265069193209423577184),(1007,873798394140835894),(1008,954869784503271508),(1011,2891897),(1012,1603340847884378153),(1016,3800299527601094262825),(1017,193520556793936),(1018,1121523314298650777),(1019,1121523315104096440),(1021,828761848514101396),(1022,11216124833512066236456),(1023,169328750534697),(1025,1967586873171628421755029856239620),(1026,66528037658692),(1027,9187311813598091051032),(1029,1387168615258095669),(1031,23891640325),(1033,14462526603905435041798),(1035,131954214576300),(1037,544988887601627196),(1038,901175),(1039,123709756711060),(1041,8523355139287576412306),(1043,927841590474686518),(1045,195719647043657),(1047,1071984270166581417),(1049,132506654728361),(1051,13135468926553853173796),(1053,120411020058774),(1055,169328482099236),(1056,7822320315492702863515),(1058,7583785013),(1060,104465954168979),(1062,118761551593629),(1064,11364014103504586498102),(1066,12765570287955625025562),(1068,104465886920863),(1070,6308716599),(1072,16108044397),(1074,195720318378052),(1076,12483739742),(1078,23891632196),(1080,195728505659460),(1082,1080992565643952182),(1084,113262516822174),(1086,1071983718733037726),(1088,8781695141206379913374),(1090,94569275646117),(1092,100065961246871),(1094,14462675234789779685392),(1096,1630365194897940554),(1098,981897980142665818),(1100,569483248557709473859642834972),(1102,409874299294752793),(1104,2089281327771039405301756061679620),(1106,484580037020678788696915828548167222394884),(1108,62129588174889),(1109,1896048432028991508),(1124,7382720591),(1187,972894630655205529),(1188,828761848581218452),(1189,972894630655205523),(1190,118760544854169),(1191,66527030820914),(1192,14462598659850004201478),(1193,1582191371073917402547305542893572),(1194,1008922878186094661),(1195,127008694321353),(1196,884789),(1197,925749),(1198,7382458423),(1199,12433456811741953523718),(1200,3383607),(1201,1541626551262151142884897198227460),(1202,122060287697055),(1203,14499483139698522718212),(1204,1582216129875072045039775274549252),(1205,1878051627853299732),(1206,9150512897751291936888),(1207,11437445230550093021225),(1208,3481957),(1209,2941239),(1210,8264952076524132671509),(1211,180333329285137),(1212,3088741),(1213,131404995747998),(1214,876597),(1215,199018987479114),(1216,1121523314097201315),(1217,1630365194897940522),(1218,136904097570966),(1219,8560329686730864517286),(1220,70125667485961969869537416),(1221,1603335349118509092),(1222,3383655),(1223,255045269358160792482652389396),(1224,169328750534692),(1225,136904701452454),(1226,1121528813937500376),(1227,1121528813870391512),(1228,136905372786913),(1229,1121496924677259414),(1230,99135717566478937183559705),(1231,127007888842902),(1232,1957943),(1233,127007083274406),(1234,2433145),(1235,2695465),(1236,169328347856901),(1237,855785096552505513),(1238,66527366266918),(1239,66527836299302),(1240,15704367109),(1241,1035950523265114309),(1242,3088713),(1243,819742003801809045),(1244,13208364209366475857993),(1245,6510305340),(1246,3023129),(1247,29319919527918515347955737),(1248,2924665),(1249,544996034964373574),(1250,102265051635863),(1251,2924853),(1252,1121523865061073065),(1253,3416405),(1254,123159933780061),(1255,8191345281055142977682),(1256,14496096279),(1257,8486506695383976550550),(1258,1040432131384615062),(1259,1564766),(1260,3407993),(1261,544986138151632964),(1262,132506722296015),(1263,1013428677307342998),(1264,123709958037654),(1265,2547833),(1266,1826878),(1267,1873616196403126322),(1268,1957950),(1269,544982289659494420),(1270,120409812099222),(1271,4464440851153048338457),(1272,663631),(1273,2892117),(1274,6510305342),(1275,170980635459634),(1276,186923486978053),(1277,2548021),(1278,140754200363209),(1279,195720318345284),(1280,828762948092846230),(1281,1040432681274646678),(1282,140754200207544),(1283,136904768659640),(1284,127008492773526),(1285,9445818463007429755055),(1286,990910679573176515),(1287,169881123831858),(1288,753723),(1289,1121500773102297238),(1290,647230),(1291,1121515067961417897),(1292,544988887400538137),(1293,2629753),(1294,1957982),(1295,127007083143318),(1296,3088705),(1297,3449209),(1298,2629943),(1299,990910679573176521),(1300,1040453574210429078),(1301,117111277412505),(1302,1153058409979510985),(1303,3514649),(1304,4464440851152175808532),(1305,1697874653382606856),(1306,3416421),(1307,123709756735638),(1308,13135613054937746448420),(1309,1826926),(1310,3416373),(1311,2302073),(1312,113261375897751),(1313,193520556695584),(1314,2629941),(1315,1153058408301519029),(1316,58829979639870),(1317,1153058409979633880),(1318,544988887534764057),(1319,1153058409979224233),(1320,1585320401323122720),(1321,7600842277073078861864),(1322,120960574890180),(1323,130857454854345),(1324,8191327246312715518101),(1325,170427993628707),(1326,96720928577719852358967348),(1327,196819494158374),(1328,196819964190790),(1329,7181492283),(1330,23891599365),(1331,122608365813927),(1332,3449129),(1333,6912983119),(1334,10330505466592283009044),(1335,1121523865061089461),(1336,102763159162152673310318617),(1337,23892639749),(1338,1035941177416278213),(1339,925788),(1340,1414164371814653978),(1341,121510263562434),(1342,8892375605648234561704),(1343,8892375605650046607528),(1344,1085495069048692899),(1345,70126220762173494508462216),(1346,6752323574330410852500),(1347,14228742341),(1348,486442639785631785),(1349,3984960641266122113097),(1350,11363577188362316300313),(1351,753717),(1352,544986138151632916),(1353,876636),(1354,8523323608042938024083),(1355,1071983718397690025),(1356,1261061223655587848),(1357,196819762864166),(1358,7181492279),(1359,1396149973036736534),(1360,131953878474810),(1361,11807249306751695396872),(1362,837761893560393765),(1363,175929175818285),(1364,1441205211099430937),(1365,100616455241791),(1366,4169374020661116190724),(1367,170427993702422),(1368,6912720943),(1369,876604),(1370,101167217803285),(1371,195720251088973),(1372,1724210337328127398455371941068804),(1373,13208332681418425950249),(1374,117107921231941),(1375,7248552021),(1376,170428262178838),(1377,1121523315305259177),(1378,837769598329061427),(1379,13577312605488510935113),(1380,1121499673590669476),(1381,1564782),(1382,170427993727014),(1383,486447590540886084),(1384,1004412131129745566),(1385,7584178270),(1386,901179),(1387,1044962120432017571),(1388,1071983718196240547),(1389,544994935720812585),(1390,1153058409375244457),(1391,544989436686442532),(1392,75264192600692998406480008),(1393,1071984270166646959),(1394,1947304454500553425822304321011718),(1395,1531274456948449353),(1396,1657386792662171689),(1397,1585320401457348633),(1398,1333127614860410888),(1399,170427993604118),(1400,1387141674136051732),(1401,1548380),(1402,29621818855846707108134953),(1403,7584145502),(1404,12987016787982040137801),(1405,136904768561336),(1406,1121523314768552072),(1407,136904298971334),(1408,195728975347780),(1409,6107398173),(1410,118761551200325),(1411,1387141674270367780),(1412,1121496923267866760),(1413,102266661879860),(1414,1121528264181678296),(1415,131953475772468),(1416,843823),(1417,1810545),(1418,65289853400927223680278664),(1419,6174498869),(1420,12765556773307848146970),(1421,7181492318),(1422,42540184180869501483526750468869267464),(1423,508967238213476393),(1424,544986138554310729),(1425,1071984270166532259),(1426,1008908583193346100),(1427,1585320401323032601),(1428,12987016787981905764377),(1429,270367),(1430,8523395668385687912600),(1431,202317723713616),(1432,7583752239),(1433,106663500832919),(1434,230903952162845),(1435,127008492921033),(1436,1657386792527724585),(1437,1387141674538803236),(1438,128656686538949),(1439,32643506157034130272231460),(1440,15705358435),(1441,136903963353236),(1442,102266795630643),(1443,140754200436937),(1444,13135613063733839470612),(1445,170428262178854),(1446,128655343566909),(1447,1067465274222354596),(1448,122608365813934),(1449,1040435979809480854),(1450,1414163272303042586),(1451,1040435979876753577),(1452,1053941276301123636),(1453,136902688047273),(1454,7382769755),(1455,58830785093723),(1456,1153058407294894249),(1457,5704744989),(1458,7248552027),(1459,130857454854215),(1460,696349),(1461,1387190602873348146),(1462,7248552013),(1463,140754200305848),(1464,119860995301469),(1465,122060086567113),(1466,812187196989004174504354979865),(1467,6510043167),(1468,6510010399),(1469,170427993702447),(1470,6174449693),(1471,6509994013),(1472,1896048432028991524),(1473,6107414559),(1474,112712626897052),(1475,29017540363932835590045702),(1476,1080992565643952187),(1477,1153058409979240617),(1478,1071983718196175011),(1479,131403384914083),(1480,128655075156022),(1481,175925820317744),(1482,8560293671679284551816),(1483,972894630587842708),(1484,1396149973305188390),(1485,88521290481813),(1486,170980971003954),(1487,126458065084500),(1488,1531274456545771597),(1489,1531277205324841037),(1490,1121527164602491046),(1491,1878054926186668085),(1492,4169428064409286533161),(1493,193520556818449),(1494,1153058409308422345),(1495,1153058409308397769),(1496,104575551794423932041486355),(1497,1153058408301519001),(1498,1153058408100192409),(1499,1582216135013560243774555336785924),(1500,12544222869319833788441),(1501,8855491107651666583633),(1502,1657386792661942313),(1503,1612347497383387177),(1504,104465954168985),(1505,1585320401457225801),(1506,6752319064682664206482),(1507,927843789497942074),(1508,122060287697049),(1509,122060086370457),(1510,10330613570576129925142),(1511,7382745143),(1512,140754200363221),(1513,98966449619093),(1514,770079),(1515,855785096552505507),(1516,136903492624407),(1517,175928370487321),(1518,871582328814331690534245572632),(1519,12986944728738130665545),(1520,14351949740946371952644),(1521,107605761522903003248869412),(1522,1085496718383702214),(1523,1603340845535633449),(1524,12101424440460393652249),(1525,10920801280799883444249),(1526,102266795696182),(1527,13135468926553383272468),(1528,1333094629511577608),(1529,140754200355017),(1530,1603340846676647972),(1531,123709890928812),(1532,193520556802127),(1533,66801121355896757796634760),(1534,1333126515751460900),(1535,136355146301539),(1536,162730472669201),(1537,990910679572979865),(1538,7181443157),(1539,127007083389081),(1540,140754199961753),(1541,34156213174252132622835785),(1542,1080992568462663776),(1543,237713202851774099552966148102),(1544,7248502869),(1545,3925083617560566476541310310010591122764726276),(1546,130857387499686),(1547,8486511180289757937703),(1548,132507124949193),(1549,1477227411921223688),(1550,1261054626854281224),(1551,1080992565509873716),(1552,1080990366486618164),(1553,128654940856372),(1554,1085496718383702182),(1555,231451157504041),(1556,2271830445472209030954462866440196),(1557,123160000020576),(1558,53332018683957),(1559,195719982325801),(1560,6912958543),(1561,123709957791897),(1562,136903963353109),(1563,1958079),(1564,1585320400450560032),(1565,1117021365884354671),(1566,162731278016519),(1567,14831542325),(1568,25234964487),(1569,1071983718196240559),(1570,927840490963058740),(1571,104465886945433),(1572,77379554481080115716653208),(1573,483373),(1574,1585320401457225760),(1575,9777116656828877504516),(1576,6369374840931900075437192479227932),(1577,11806353090426788290585),(1578,1441205211032363033),(1579,7248502861),(1580,1053954476615459010),(1581,75263823616291722006790296),(1582,128106796474565),(1583,136904701624521),(1584,6653437517734106673990363271995417),(1585,23891632164),(1586,753741),(1587,7584047183),(1588,7859141737248313286809),(1589,15454121343415196740905966772840087556),(1590,1657386792661655593),(1591,66527030706212),(1592,13624737989),(1593,990910679573160136),(1594,1612349146650714147),(1595,11806425167262480932889),(1596,1121523865061089433),(1597,7583785005),(1598,6510043165),(1599,1121528813870317752),(1600,7584178238),(1601,77379554481080115716661397),(1602,162731278016529),(1603,1603343596932210761),(1604,7583785007),(1605,202317723713553),(1606,1053934679365500968),(1607,1049443179064270998),(1608,14315105791298295660616),(1609,128658296414302),(1610,11806326067176870559748),(1611,32341901949979622751223849),(1612,1013430327178862740),(1613,112163609436357),(1614,75264229467177692486492308),(1615,12101446958458664722457),(1616,1040435979876753583),(1617,794655),(1618,123709823819972),(1619,1927017100693637863179502787624964),(1620,1387163115082653732),(1621,136904097571014),(1622,1468216364308684869),(1623,231454445838377),(1624,1121500773102297254),(1625,3023205),(1626,1071983718397452454),(1627,1121513418693992617),(1628,2287666510258040602660),(1629,959370087072440473),(1630,1121513417821560985),(1631,123709823819924),(1632,1724175665335251888982071854546948),(1633,1535780805556273184),(1634,67707815720607179921850504),(1635,745501),(1636,1153058408301404313),(1637,140754199847065),(1638,1013427025690697876),(1639,1751954682080706564),(1640,7822248249101095469207),(1641,544994935116832809),(1642,14352066847732769357830),(1643,117111143178393),(1644,132506923622601),(1645,93090719587568061463805988),(1646,4868335444997579851766178946195605),(1647,7248240693),(1648,7584096335),(1649,7140240110045289810226628444880928),(1650,855784546662473897),(1651,12175256455500821782597),(1652,7248453709),(1653,696397),(1654,1657386792527847503),(1655,175926021586989),(1656,72544109294885952004866184),(1657,884795),(1658,12949956637506920382468),(1659,7248388165),(1660,195718237560873),(1661,4161003543),(1662,1810492),(1663,831994842449487004186045874184),(1664,75264524651094624347521176),(1665,1441203012210491421),(1666,1826875),(1667,1121523315305283753),(1668,6510305335),(1669,175926021627952),(1670,13208364209366475989071),(1671,7181443163),(1672,240183338835430091899300552708),(1673,120960574726297),(1674,1252030385236402197),(1675,195725419257963),(1676,1040440927007817886),(1677,1040435979809628329),(1678,6107603004),(1679,1582216135013080628428638888443908),(1680,10810134324956612395012),(1681,77380144857964063808143528),(1682,1085498917339250839),(1683,1076489519061254295),(1684,7600887321316763680926),(1685,122060287697043),(1686,130857387450534),(1687,8892371083904719020190),(1688,175926021627936),(1689,127006948999314),(1690,127007083389097),(1691,7969952814327376576658),(1692,96725281626445453250068505),(1693,122113314201720867325804576),(1694,123709823819797),(1695,1080978823360086213),(1696,9445746394416463519904),(1697,1035947767908507733),(1698,557140121178950019935330566293),(1699,596755109204247389549368688792),(1700,1947341606001797800579367948124164),(1701,9150666053125447122996),(1702,66527634685988),(1703,1080992568865325150),(1704,1039977236548304162240472842302),(1705,1117021365884354622),(1706,107603032057855374235811908),(1707,13135135749249923612740),(1708,544759813796511537395968458927),(1709,128108004450501),(1710,594278925565880478108643663934),(1711,837756402512601234),(1712,131953878425658),(1713,131956831895610),(1714,8855473106452666024104),(1715,1827007),(1716,1080992567657939028),(1717,842269348727128227),(1718,8117553794013516521631),(1719,128107333345477),(1720,128107333427397),(1721,74962034928260386518499390),(1722,22655962936968432041120276091351892397410965766206),(1723,14497136702),(1724,136355548954727),(1725,16108044348)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2473765,get4 s2473765 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2473765 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd5c6ac83f71aed 0x3046af4d599ade 0x2a1c5a885029abf 0x61c1bb4d779ab2) (w 0x35663448d591aee 0x35de1fa843508f5 0x242a6bec30f05b5 0x35fe484890d100a)) (q (w 0x35fc6c0c86119bd 0x19d43534d4b9a96 0x26425f8d770cb2 0x357c2538281051e) (w 0x2b6a6bbcd59012a 0x243446388db0bca 0x35fa56dc0031212 0x2d0c1cd886119e6))) (q (q (w 0x2cf42818d771abe 0x2666ac8099012a 0x2626acc0971ad9 0x2666ac83771ace) (w 0x290408383d50085 0x12421eac4b7096a 0x35662a380170026 0x23926b6cd5f094d)) (q (w 0x35b42814b5996b2 0xf5625f83d49adb 0x262552caa511b5 0xf9c40440998d12) (w 0x360e4e285029aef 0x3616483860d1215 0x6fe48681bf11ad 0x12e26c3c62d10f9)))) (q (q (q (w 0x36265a184c3017e 0x2626bccd79127d 0xb8416f40998d0a 0x3636430868e9b17) (w 0xef41fb8d6f0969 0x279404c843b1b1f 0x27044324d9186ae 0x364424e84b49383)) (q (w 0x364604c843b18ba 0x36426c9c6a9148d 0xb7204cc09909fe 0x6245204d91860a) (w 0x365e2dd83b69b2b 0x366649e86131281 0x366430686091275 0x297652e88e29b33))) (q (q (w 0x366e3498a931699 0x1fac67986691219 0x337c4864d9d92e2 0x17944b887eb0cd6) (w 0x25c59e4d9f9aae 0x368e2918a7a9b43 0x271425e85a10601 0x1724038843b0a06)) (q (w 0x27146478c71076e 0x1c4638843b0a06 0xb6a6d2cd5b076e 0x241a6d3cadb0636) (w 0x354434b835b0b2a 0x288c51a87bd10d2 0x2d0433487e50fd6 0x23f41b28d529aa3))))) (q (q (q (q (w 0xb646a88da9921a 0x117c32c821b0442 0x13146d385b307b6 0x12f424f83bf1b4a) (w 0xd4c28189c5096e 0xee403884350876 0x2646ad8c71076e 0x242210dc39b0d4e)) (q (w 0xd6c6a9422186b6 0x2d544844659921a 0x2e446cd88710d1a 0x4a6a8cb410b16) (w 0x7ec0208463027a 0x17245a985a10b3e 0x271418082fb042e 0xedc2818071086a))) (q (q (w 0xd6c483413d98e2 0x8843de8a9b042f 0xc143358d750fd6 0xc0417d81a303b6) (w 0x1c428189c502fa 0x4f42d883bb150e 0x273c6d08d468b3f 0x351e25380e11806)) (q (w 0x28d42c7835b1549 0x351c6b9866b0fca 0x15b45a086590b3e 0xfdc1fa85b10b7e) (w 0x35b209ec39b027a 0x167e281856d02fa 0x28f4428833516a9 0x15e42c748518e5a)))) (q (q (q (w 0x28d44288909154a 0x15e42f28a8890a3 0x24344a188d711d6 0xb6c42887e50cd2) (w 0x1cb46a848518636 0x196433487e5146a 0x127c26b88510b66 0x10d41a9812f0b3e)) (q (w 0x31c41db83b90a06 0xa42097cda30736 0x6400982010486 0x140c4e7846302fa) (w 0x8061dd8a8700e6 0xd6c1108d9f11b5 0x19441008d471ae6 0x16fc2b6856b0c86))) (q (q (w 0xfdc1f783f50b62 0x368c1cd813d025e 0x2192097c0990436 0x242209ec8f91722) (w 0xfd42b5421b90da 0x12cc697424387ee 0x2a5424881f916a6 0x102231c5470a92)) (q (w 0x12bc54a830116a6 0x118c321c5470a92 0x4f41b2821a88c7 0x19a43f2869d146a) (w 0x243442e88fc827b 0x1724231821b827a 0x3aa231c39b0a5e 0x12e4083873119ca)))))) (q (q (q (q (q (w 0x129c2a3854907b6 0x323c62384af09fe 0x194409e8da88ca3 0xee403884630b66) (w 0x118e297839b076e 0x28d434e88710441 0x194632c86690fca 0x118c2d8852f0736)) (q (w 0x1242097c12f0132 0x12e44248a4117ae 0xa42231c5470a92 0xd944784731943a) (w 0x21b65a28ac490a3 0x1242544cd5f05bd 0xcaa562c4b9017e 0xd7c4764b458676))) (q (q (w 0x4be342812e9a5f 0x75c6a3c35305bd 0x6dc6a34d5180e6 0xfbc2d683bb1aa2) (w 0x140a6a3c5c50b96 0x35466af80150a8e 0x2e346a885491ab5 0xfbc5438a7b075a)) (q (w 0xeb400c8ac4875b 0xfbc1fb85c51a8e 0xc6bf43ad8b96 0x4f609e81be9a8f) (w 0x90a0dfc39b1a8d 0x4f26a3c5cb0d4a 0x150429f887d03f6 0xeb40df8d470a5e)))) (q (q (q (w 0xfbc2e2839b0b5a 0x172a09eca7b0b96 0x4f43038a3b1ab6 0x2b1450e8b8c827b) (w 0x14bc27f8a41094e 0x356c25c85490a8e 0x172c1f783f70b8a 0x14f42cf413d827a)) (q (w 0x4f6097813c837f 0x353a1d6c5051b19 0x21f629785c59926 0x16e41fb8d6f096a) (w 0x87416f4b8d8772 0x127c6a5835305b6 0x2e3428189c5096e 0xedc038839b18e2))) (q (q (w 0x323c54a8bc4843b 0x15242a3821b1a36 0x170c253852f00e2 0x2a54321821a952b) (w 0xedc2e1821d0a5e 0x23ea10dcb8d0736 0x14bc328421d85ca 0xfdc1f785b9096a)) (q (w 0x12d210dc39b0436 0x75416c43ef8a7a 0x4f41d6821a8c87 0x23a2097c12f0132) (w 0x6ea09ec90b162e 0x54256421b839e 0x23da1d6c0130f26 0x24ca256c90710ba))))) (q (q (q (q (w 0x1a1409746518a2a 0x2a5605f803e825f 0x276a5c6c2b511f9 0x7325e2c9eb02a6) (w 0x26a44084c8f9a42 0xc9c13982309353 0xc0c16c42318656 0x324e569890a8657)) (q (w 0x34860c581850a05 0x24146a3c5151201 0x30e061803e9a9f 0x3546484874f11cd) (w 0x354e485874f11d1 0x24222b7cb9b0add 0x23925c4cb891926 0x2fa2649c90719be))) (q (q (w 0x11741ed49b5936a 0x88430982169adb 0xe226bac69d1ae7 0x135c6014d7f829e) (w 0x367e1ad88fe89af 0x242449a8bdb1179 0x3696508890a9b43 0x1a4c3478b4d0bc6)) (q (w 0xcd41a288da9b4f 0xcd454788da9b53 0x7945a54dab8d26 0xb6418980ec9b5b) (w 0x145449b4daf85be 0x36ce32889209b63 0x23926dac6bd1b61 0x236a6dbc8d10ffe)))) (q (q (q (w 0x360c25b435586aa 0x19dc1868c489b07 0x36ee58d82169b73 0x151c4db83db0971) (w 0x114c6a24dbd8a92 0x114e59e8501012e 0x236c484860d163d 0x351646389071216)) (q (w 0x23944618ba911b1 0x2ea63a7833511d2 0x36f42814d459a8a 0xd4c16c4dbd97a6) (w 0xc1c6588885910a 0x8042b64dbf80e6 0x14bc5c4420194f6 0xaac34286290402))) (q (q (w 0x2641dd8dbf00e6 0x16ec1fb8d6f1ae2 0x4bc1dc85b50b82 0x36346da8d4e8403) (w 0x1aa452386851ad2 0xee42dd83f70402 0x36ec34e4201825e 0x2714281852f1aa2)) (q (w 0x35146dc868505f6 0x29ec04c86850c53 0xeec0388a871ae2 0x16d42e085bb07ee) (w 0xeee100812f0772 0x35921aacba906a9 0x17042da82010776 0x80609783b90b76))))))) (q (q (q (q (q (q (w 0x36642298a3b0b3d 0x368c60183f50d0a 0x4bc10084d51932 0x47417d8d448773) (w 0x114c121856d0cee 0x26434286290a02 0x80426a8c991b46 0x4bc2e083b907ea)) (q (w 0x2445eb8354823b 0x19dc29f8541075a 0x37c0ae85750ada 0x32646d18099023a) (w 0x17041fa820109aa 0x6fa06fc3b9025e 0x37c63883b7086a 0x4bc10084d51b46))) (q (q (w 0x19fc0908c4881bf 0x1a8c03884350aea 0x32646d180df1b2e 0x37e097820109aa) (w 0x4764348db91941 0x14bc29f85411b0e 0x1c421a86850b3e 0x16d42d78c71076e)) (q (w 0x2646d184d501be 0x356a06fc12f0402 0x1aa452388690a5e 0x48606f812f07ee) (w 0x35920dfc60d1039 0x4bc2e080df0242 0xb6c24f867e8243 0xc44121c3530d52)))) (q (q (q (w 0x36f21aac3b70b8e 0x129c33f830b062a 0xd5435484c30b8e 0x48463883b70876) (w 0x48606f812f0402 0x12e4085830708c5 0x360c2a4854707b6 0xd5665e84a701c2)) (q (w 0xd5424f867905b5 0x10ec0388c7106a6 0x21a21aac5bb1b2e 0x12e46c480eb0202) (w 0x360c2a3852f07b6 0x10ec1aa84c3094e 0x16ec6cb8c7100e2 0x4bc10080990242))) (q (q (w 0x32c43428b888243 0x12442978d8703ee 0x1a146c185490a8e 0x90a1aac4a701c2) (w 0x10ec2d783550cf2 0x16d463883b700e2 0x236c3048b1e8487 0xc6a88d53118e)) (q (w 0x16dc121868506ab 0x80406f81210b5e 0x5206fc12f0132 0x2a7447841219ad6) (w 0x25a2097c9211246 0x19ac4a142018116 0xeb60de85908487 0x37a1dcc5151245))))) (q (q (q (q (w 0x36c449240df8d12 0x114e1af88f68777 0x6ea231c35f11f5 0x7dc00a449f846e) (w 0xd7c47c41218242 0x14fe55989428a03 0x15d6468861311a5 0x23f22cfc0f711f1)) (q (w 0x2b4c231462986be 0x232a4e2c69d0b3e 0x302a51dc8df0392 0x29ee2f085790c12) (w 0x162a543cd750d31 0x8842bc85e51b3a 0x1a24342839b13ca 0x357c40f88409713))) (q (q (w 0x242240fc5030d12 0x193c2b64ba98bca 0x2f5e69089ec8c9f 0x37c1cb8395103e) (w 0x273c32783f71712 0x37c00d83971712 0x3460688a8887ef 0x1f9451a88711b41)) (q (w 0x196433487ef0d82 0x357c42084a7098a 0x19662818bd70736 0x1bc0eb80d115b5) (w 0x19642d98bd7027e 0x1a24281801b072a 0x356c1cb801d0d0a 0x34606f8b8907ee)))) (q (q (q (w 0x13140858d1b1a95 0x12f425a8d211082 0xe541cd85c30b96 0x140c34286890036) (w 0x2e240688d5b072e 0x167a068c0df0132 0x2a1a09fc6990c26 0x344344852f0b5e)) (q (w 0x2f9c46943f78d0a 0x219447345cb90ca 0x2d042c545cb8b96 0xee61dc89348cb3) (w 0x207e47a851511e1 0x5a4e7c4610c59 0x1712544c5470a92 0x28742d64adb8b6e))) (q (q (w 0x21a45c4c1fb143b 0xc2c0854c998b8e 0x3264354867f1992 0xebc29e84c30972) (w 0x25429783950036 0x19e46504c999512 0x171c038811d10d2 0x4766b883bd15b6)) (q (w 0x14bc08e85b510f9 0xd5208ecc991512 0x1c40eb83531b5e 0xd561de8adb00e6) (w 0x4741aa85b50b89 0x7400d80991932 0x14bc06f868501a2 0x32aa04cc68907ee)))))) (q (q (q (q (q (w 0x2f5c420411d872a 0x140c344811d1ab6 0xe5c1ca80d10132 0x34627f809981be) (w 0x37e14482850b59 0x12d208ec7d91209 0x1274068843b18ba 0x317465543558132)) (q (w 0xfde54788e6872f 0x127646581e511e1 0x243a27fc1510d95 0x23b22e2c91f08d6) (w 0x19e64848907153a 0x14fc420c34511d5 0x10ec0688d8e8a7f 0x94a04cc3550132))) (q (q (w 0x34644f886b1062 0x226c433882d04a5 0x1a6c5ac80d10742 0xd561e088a081a3) (w 0x25b243ec5230945 0xdbc00a48a18026 0x1454489496d86e2 0x366434d4a89921e)) (q (w 0x135e29184d695b7 0x4625ebc19712d1 0xabc1924c9982e2 0x5e464c4cbd8676) (w 0x348626d89469933 0x24226a2cad51201 0x4626a5c9070c26 0x25f44724d6581e2)))) (q (q (q (w 0x72424982d29ad7 0x248c1fb8d55068a 0x35be5a088e711a6 0x35bc3448aa518c5) (w 0x19ac3f28a35147a 0x35bc6b5861315aa 0x19ac3f28a3d146a 0x14bc26084b49adf)) (q (w 0x184c2bf8699077e 0x1fac3de85c91ad6 0x12926b5cd6f0cd6 0xe6c16980c70982) (w 0x35541a281c90a0a 0x35ac47388d307ee 0x28d45a085c91ade 0xfde33587e5147a))) (q (q (w 0x5ec066c0cd181d 0x165463a869b089a 0x1ef43f289cb0d32 0x6ba6aac66b0fd6) (w 0x103c2ea85db0bd2 0x68a0d7c6dd000e 0x6ba0abc17d02ae 0x2aca0bec75b0e3e)) (q (w 0x1a2444341af8642 0xe441e3432195aa 0x8bc2f34391889a 0x1d240d7817d00c2) (w 0x1b6c38f87690722 0x11343e18039111a 0xb04274832102f6 0x77c0f281e30d32))))) (q (q (q (q (w 0x15fc3f28613135e 0x19ac1d087eb0f7a 0x6be51a8d1682fb 0x5f65a083dd02f9) (w 0x9542148155194d 0x2acc2bf808b0742 0x1ef463188711526 0xc863f287eb146a)) (q (w 0x1a6443d880d0cd2 0xfdc2e4861302fa 0xe462248ce682fb 0x176430b8335045d) (w 0x1c8c3be839112fe 0x10a40aa86d300c6 0x2a4c55982550382 0x28d43e18c6310e2))) (q (q (w 0x1f942f2882d1136 0x17565a084e90cd2 0x1b2c34c8cd50d39 0x2acc0e3842902aa) (w 0x28d463188711526 0x276441688671136 0x5f60be88d10baa 0x21ac44f86971aa9)) (q (w 0x3322eac9231062 0x79452d82ed02f2 0x22f405a8114819b 0x24d419a8743057e) (w 0x14d40bc87490706 0x1b2c4a88be11656 0x21ac44f86b312ce 0x23e450a8b691062)))) (q (q (q (w 0xeac2fc858a857f 0x77c1e385988bb7 0x1dac06682bf0012 0x2da42ea8063142a) (w 0x20c4435889f09d2 0x1f8c4b08c2f1396 0x1fbc36087ed145e 0x176c3f587bd0116)) (q (w 0xb041ee8a351246 0xafe3448220819b 0xbb41df80f10975 0x1fac3de81e50b32) (w 0x36822eac7e312c2 0x356c25185230d12 0x13042ea88f91796 0xafc3f786c111a6))) (q (q (w 0x1f9446980cd0a5e 0xfdc5a085c90cd2 0x347a066c17d1276 0x30bc2ed82bf96d2) (w 0x21ac44f87e5146a 0x1a6430d8a6b1062 0x2d0433489230d3a 0x2621fbc8d31276)) (q (w 0x21f22eac39b1602 0x2cac2ae45e789a6 0x1e0c4a8846f0dbb 0x3192237c06312ce) (w 0x2cd4237871f8a32 0x30bc2ea85e7126a 0x1fb45118a350f4a 0x21ac44f83dd0fca)))))))) (q (q (q (q (q (q (q (w 0x1a6430d8a6b1062 0x3341fb82431276 0x18cc5a0817d11a6 0xd345b140cd8b92) (w 0x90e14c8cee82fb 0xe41fbc44d181d 0x1a5c0bd86030b2a 0x15dc3f587bd0116)) (q (w 0xec01c85988b93 0x17e467b89fe8bcf 0x340c349477d946a 0x21c63f786c10692) (w 0x33243ec42d0b15 0xd2434940cd8d0a 0x259c580c51b111b 0x2d8e299853512a2))) (q (q (w 0x83266ac0f10229 0x2ff434d826d04ee 0x2e605c8114841b 0x294a136c77d057d) (w 0x28c1c34a538026 0x22c5b14bfd8142 0x1fac3be87bd0056 0xac2374ce78fca)) (q (w 0x14643d286190c36 0x29343f686990a36 0x2dfc4b4446f8cd2 0x33de2fc8abe99df) (w 0x22861b8836f1141 0x94c15fc361057d 0x2b54344890c9a07 0x1a144a1893f0c26)))) (q (q (q (w 0x1652066c0cd1a2f 0x1a5c0bd836107ee 0x14843f588710f7a 0x256454785f90cd6) (w 0x284447f43f78aee 0x35ae50889069aab 0x214c4438ce7120d 0x126a6b7c9051032)) (q (w 0x239c4c583a90592 0x2a4c34989171246 0x33fa6b8ca351396 0x259c36387810092) (w 0x248c1d4851f14e2 0x1a3444f8831122e 0xc92363c5e50bf2 0x1c2412481cd0576))) (q (q (w 0x1724045898b0e3a 0x245c48486cb0d9e 0x1a3444f88311276 0x1fac3de872d0bca) (w 0x147c3f28a350bb6 0x24541908916839b 0x73440786ad1116 0xc820e6c7e5146a)) (q (w 0x2484491888f1042 0x8146cd81cd0b93 0x2452384c2c11682 0x203c356888b0642) (w 0x225c1904a718bca 0x35d649989351052 0x239c35687b70d8d 0x35c45388515122e))))) (q (q (q (q (w 0x1ab412b87088d8f 0x17245a0891715be 0x1c262a687e5146a 0x2acc54982550399) (w 0x8142a6870918c6 0x1f9451a85c91682 0x17ec10041cd8582 0x27e444f886b1276)) (q (w 0x14d463e8c05157e 0x7346b78d750a66 0x176c3f587bd1396 0x2d043f28a350b92) (w 0x28d44e587710d8e 0x18cc3f287eb0b92 0x1a243348b41040a 0x1a1406685bf09d2))) (q (q (w 0x14cc29a8cee839b 0x15341fb45c99aea 0x20c4435889f0916 0x1b1e2918ca487ef) (w 0x14cc29a8c7d12d1 0x1df404586c71aea 0x21ac418893b1212 0x1fac3de87e5113e)) (q (w 0xcac67986788d8f 0xfdc2e4432b8662 0x24ec473877d0116 0x1f9444f886b1062) (w 0x1b1a1fbc7eb0f7a 0xcaa2e4c9091896 0x17946318ab3037a 0xcae3f28a350b92)))) (q (q (q (w 0xfde4848c4b07ed 0xe842eb8323110d 0x2acc3e186130642 0x1f9451a85e5101e) (w 0xcac1fb85e51926 0x28d42ea84e90d12 0x190a190cb410fca 0xc84334432b869e)) (q (w 0x3360e68685019a 0x126c24a80d71571 0xc8613b869a839b 0x345a1fbc60712b9) (w 0xb1c24c40cd819a 0x21c0a78d3a8b93 0x20ac32f83a48cf3 0x1eb412a86908d8f))) (q (q (w 0x53c05647098bf6 0x1a143448a86829f 0xabc47140cd819a 0xccc1c049f9920a) (w 0x2ae616389ea94e3 0x1d22602c01901d9 0x2f8e51a8a3d17c6 0x2c1a3eec0170fb9)) (q (w 0x297a583c58f138e 0xaf43554c93877e 0x136c60142bd97c2 0x2a3c28284a4994b) (w 0x345e24280d899df 0x22c269dc2e51249 0xfc425a4d6f9422 0xb6a1f8c4c70ad6)))))) (q (q (q (q (q (w 0xfc20afc15d02be 0x242c50883f18a0a 0x33435285c305ca 0xfc453b4d718d12) (w 0x1a942e18d71127a 0x1c2413643f1819a 0x1a74306861b1146 0x28d453285770d32)) (q (w 0xfc629e83f084db 0x1f946738a6b04d9 0x20d443789370cd2 0x29da136c2e51146) (w 0x194649e89210ca2 0xfc4328826d1a75 0x22fa136c0cd1af2 0x28d423785d51a42))) (q (q (w 0x15dc1ee87e519ce 0xb9443788351146 0x22c68f446f8cd2 0x94c535802b16fe) (w 0x288c673877d0f7a 0x23a433587e50fd6 0x20d4437893708de 0x2d8a237c2e51146)) (q (w 0x153c28c86370c22 0x1fac3e8802b0d1e 0x219c44d86690bde 0x22622eac933105a) (w 0x146428d861106c6 0x1a3c34c8ce10d3a 0x24cc2ea85ef0056 0xfc4136846f127a)))) (q (q (q (w 0x3360668d790b86 0x24da136c6851b31 0xb1c2c743f185ca 0x996132852488df) (w 0x2f042a3854910f1 0x23b22e1cbc90f4e 0x1eb22eacad5103a 0x97c11146518aee)) (q (w 0x2844482470984c6 0x339e07d803e99c3 0x355268fc55919c1 0x25841764a899512) (w 0x326402382a09a43 0x35c62f28cf29aab 0x35d66cd8d4f0772 0x240424e8b9911e1))) (q (q (w 0x36b44b98aba893b 0x35e653b813c92e7 0x1a3a6c3ccf31215 0xcd45504d899542) (w 0x4aa6c7c68f0d26 0x23926cbc1810312 0x10a443e4d9d8aee 0x98c0ad807490fb)) (q (w 0x24d40ce88bc82b7 0x23ec6d688d49b47 0x184c4914daf927a 0x36d630989169b63) (w 0x42a6dcc8511201 0xea46ab4dbb8036 0x23c44b988ca9aaf 0x17945674dbd9202))))) (q (q (q (q (w 0x234c4b988f8959f 0xea45674dbf9212 0x2b52567cb411b7e 0x2b3c6dac8ff1b6a) (w 0x16ec57f83bf1b7a 0x2b3e0668b410b7a 0x36c64808db115a9 0x26340688d730b29)) (q (w 0x36d2068c7ab0f5e 0x36c45a080d11aae 0x132457f8a47077e 0x3342de85bb159e) (w 0x241c6b8893a81a3 0x262068c0d1159f 0x13542b584a30c9a 0x34606680d10a46))) (q (q (w 0x193602383651639 0x122258ec0d11ae9 0x35c61cd8d57847e 0x35ce2f286130d7e) (w 0x24240018a471b7d 0x130c65583bf1ae6 0x76c1ab8cb09ae7 0x6bc3dc8a9b0742)) (q (w 0x2c745a08d729b63 0x2b3c06685bd01a2 0x128c2828d9a81a3 0x33435186751aea) (w 0x346068864b0132 0x262a326c3a90c99 0x2eca33ac6c30f56 0x1a140684acf89c6)))) (q (q (q (w 0x2ad60de8ab481a3 0x97e12e825f05bd 0x1a141728a631281 0x1fea531c0d11ac2) (w 0x13542514b1d952a 0x7fc6584d738a46 0x24ec2f18cf29b6b 0x241c068893d0d0a)) (q (w 0x17845744a6394c6 0x199633284949b7b 0x24926dfc1070aa9 0xea43324d5d9aba) (w 0x24d454e88f49b83 0x37062bb8dc09b87 0x13446e2c3150d01 0x3040ac80ec9b8f))) (q (q (w 0xb741a9815a8183 0x35d2060c0c105b6 0x36cc6b540ed8d0a 0xd4e455825282b7) (w 0x1c1c12948ab81aa 0xfc61f889329b67 0x27de15a89f71b59 0x19ea6e4c17f0345)) (q (w 0x1a8c5318dcb8992 0x34ec4904a6381da 0xcd415788aa9a77 0x298c1368ad49b9b) (w 0x373e183867c84db 0x9b6531826d1ac5 0x3732531c3130d01 0xc543414dcd86b6))))))) (q (q (q (q (q (q (w 0x31e62718c789ba3 0x374e27183130d05 0x23fa6eac4e31ba1 0x17846054dd78752) (w 0x35761ad8d5c9817 0x244c46e86f11165 0x6542ac46f19b3e 0x2840518388832b)) (q (w 0xed625083b49bb3 0x17fa1c8c41f0721 0xabc5a2441f83f6 0x170e18285c28943) (w 0xff2255c1fb0955 0x59466e43cf879e 0xff60118d1082cb 0x22922ffc0a31025))) (q (q (w 0x2eac0a64813901e 0x22965d58c12829b 0x258cc4811631 0x2841fe40018a9a) (w 0x2d162a48d5887fb 0x22aa5d5c0191b7d 0x9445248ab868a 0x5c00a87c4914b)) (q (w 0x123c16647c58026 0x196c21c8654891f 0x16ec23c8a0a8873 0x16f46e846558d46) (w 0x282e3428a868cb7 0x1a02609c6851af5 0xc3466ec4e50b76 0xab41af8db29a23)))) (q (q (q (w 0x13942e08dc49ab3 0x11ac14b863e9b67 0x249464089229b7f 0x377615c800a9bb7) (w 0xbf26efcb6301ed 0xbf2020c03f0082 0x4045004de190f2 0x1bae06a86ea9403)) (q (w 0x2d124d5c36f1355 0x2d162a38549002a 0x1f2a6b2cd650979 0x21e45094de38616) (w 0x1bc447f4de59336 0x238c1998a8c8de3 0x379e482891f1172 0x242a6f4c3130d75))) (q (q (w 0x10d423f4daf9b5e 0x236223fc4030802 0xab44554deb951e 0x4fc229869c9157) (w 0x1d2424786929bdb 0xd141af89e7147a 0x17941dc4def855a 0x29026f8c6930d22)) (q (w 0x17944734df38212 0x37de2de8dc69beb 0x1a24136852f1415 0x282e0ce8d1e84db) (w 0x347e47a8dad119d 0x282c6b74dad920a 0x7bc1144a0b8a2a 0x37845e042a5854a))))) (q (q (q (q (w 0x12f26b7c101061a 0x25a26f0c043007e 0x37e6418886b113e 0x34a2587cb0f11c9) (w 0x87447b4d298b2e 0x37f66cc881c9bf7 0x2a326ffcb2b0705 0x17942804e01855a)) (q (w 0x381618589aa9c07 0x375635185bd1ba9 0x381e2d3845f0b55 0x116622d84590b49) (w 0xa362d5828d0b49 0x248a22dc30b16ad 0x7c42d54e098c12 0x2fd448b4e0b8b6e))) (q (q (w 0x5c00a8de09c1b 0x383e147862c9bc3 0xa3443c897b0b4d 0x25ee0388b8490f3) (w 0x2e1648c8609122d 0x2bfa706cc631c19 0x38244924e1187b2 0x235400789189c13)) (q (w 0xa242d34e13917e 0x159c33d4289850a 0x9fc2d345638ac6 0x11842d24e158506) (w 0x2a0400a4e1788ba 0x386e3a08a9e9c33 0x302a659ccb3190d 0x57c0d24c0b8af2)))) (q (q (q (w 0x387618987f482bf 0x2e664858b9911f5 0x236a1a0c3410ff5 0x242c4638909163e) (w 0x38864c38b569c3f 0x34aa711c1f30616 0x189c4174d2b8992 0x13642e0867a905f)) (q (w 0x36de6db89069c4b 0x28961748a251a61 0x3322195c3110655 0x136450b4d3189ba) (w 0x251c04c86809c4f 0xc4c13284dd0626 0x99626e8c0301ce 0x129a4a3c0dd0951))) (q (q (w 0x5760d2815d02c2 0x16a2678c1f319e1 0x17944a14e2983e2 0x38b65a588f49c57) (w 0x1f0c6bd897f1699 0x38c655989089c5f 0x3592044c0890cd1 0x21ea1f0c3bf07c2)) (q (w 0xa92642c87f190a 0x24926b2c309009e 0x16e471445c58b8a 0x38b671689049c53) (w 0x2402719cab31245 0x16dc4174e3599e6 0x38e61d4891a9c6f 0x381a71dc3a913d5)))))) (q (q (q (q (q (w 0x314c45a4e0783da 0x3782629c91f11be 0x353c53b4de18026 0x36b44994e3d9216) (w 0x21464288c529b5b 0x33a2629c5b715b9 0x5145724ce98bea 0x1414508414582d6)) (q (w 0x2b9671c892682d7 0x23aa71cc6091121 0x94a71fc90d19be 0x3fc6f04e418e82) (w 0xff42af4e43896e 0x272c3b8879f07da 0x31a409643fd8f16 0x4b6074831309ba))) (q (q (w 0x258e05a815112c5 0x1d2436784870a41 0x2acc43e82c3069a 0x70c31585791526) (w 0x261a161ca3518c6 0x24ba634cb5703e6 0xa545eb4e4585ca 0x106a5ebc3810706)) (q (w 0x16dc711441b88b2 0x39262db8c689c8f 0xd4a33ec5b70cf9 0xfcc02a4353868a) (w 0x392e654898a87e7 0x251a2f8c5f10be5 0x35b425c45f389ba 0x34dc05f801b130a)))) (q (q (q (w 0x29d465549478952 0x393604b818b1adb 0x274e26189d31309 0x238c47a835f153d) (w 0x22bc62a88ec953f 0x2a7e54f8aaf11b2 0x26da62acd990ba9 0x21b454f4e4f8316)) (q (w 0x393672689b6953f 0x1d044348bd9155d 0xd141664aaf8ea6 0x29764368a5d1ca3) (w 0x31c3a987351ca1 0x146461c89689ca3 0xd8c1b0819d16fe 0x22bc47a8deb0f6e))) (q (q (w 0x213c40a888311de 0x1e9472882ad0d3a 0x3dc46c49698eae 0x34e24b4c9691ca3) (w 0x23d42fc851b0d9a 0x2a3c40a8883115e 0x39443db80f712b2 0xeda366c969040a)) (q (w 0x34dc075839500e2 0x14bc6558985017e 0x12d2075c4c30d9a 0xe545cb810b0316) (w 0x12a421d83b70036 0x3ae26180eb094e 0x1b3654f89fb14b9 0x2abc47a853111e5))))) (q (q (q (q (w 0x2d0c62d80c70d9a 0x26140788dab0a0a 0x1b3643688690a5e 0x274c53a8097136d) (w 0x27ee2de89c892d3 0x29762a284c9096d 0x23ca53ac6a31b95 0x17944964a9f86be)) (q (w 0x34be1ad8d2e972f 0x248a69bc6070ba9 0x1a1c49a4d399526 0x39466708dcb9526) (w 0x257a729c999139a 0xfa41f68cff0886 0x264c4898955008e 0x38b41f281db03c2))) (q (q (w 0x225c43187410ede 0x23d448282b51172 0x28540ba8bd687cb 0x1d4c193824310d2) (w 0x394428e83e50e96 0x1a2448282b5066a 0x23d448f835f1ca6 0x218c44b88cf1172)) (q (w 0x26646f486331052 0x1a146f841758b5e 0x1a244cc8d4f066a 0x257e3428d9a87cb) (w 0xfa21f2c68907ca 0x264e517877307c2 0x1a545b18295070d 0xea423489930eae)))) (q (q (q (w 0x119457e8911008e 0x224c412885f033a 0x9bc6ef49938a5e 0x1a3c34a83870bf2) (w 0x264c2af87a90d82 0x217c4128893119a 0x67468480f70d36 0x342448e455f86be)) (q (w 0x157e028855f1327 0x23b434786871721 0x26644e68a110abe 0x22da2afc5af1bd2) (w 0x37a42af88af1a12 0x5d60ba83e50b5e 0x2fa21f2c99311e1 0x130c0ba455f8ede))) (q (q (w 0xa9c4f486569327 0x5b41db8073086a 0x38424888231502 0xd7c53e8b430912) (w 0xc4c2d7899911ea 0x15246c14e2d98fe 0x2a7c34d4d838d12 0x195c3038d831ca7)) (q (w 0x1cc21a8e19054e 0x5b463883b713ba 0x3a424888231502 0x29f45a1848901c2) (w 0x142463f83130b5e 0x14140ba89931c5a 0x273434480ec9047 0x16bc41189c90986))))))))) (q (q (q (q (q (q (q (q (w 0x2fc1a040ed9332 0x62465840bf8ff6 0x16bc05f8e1903f2 0x1cc44240bf860e) (w 0x7e41a0801b0836 0x1a1422c80bf05fa 0x1a240608c690a06 0x14140768307139a)) (q (w 0xbf205fc5af1332 0x2fc25785490956 0xc1c4e685af14de 0x29ba05fc99901da) (w 0x3b42d780bf09a2 0x16bc0768a6f0986 0x1bcc55a811a817f 0x11c2ac87a10dde))) (q (q (w 0xdec34e40c1833a 0x1a1c6d140ed8d26 0x130c63f441b9526 0x12be4c382f88957) (w 0x149c52046f383f2 0x2d5c37981d68a4f 0xb6c16e8a9f069e 0xd020ebc3570d12)) (q (w 0x2d5c6588849150a 0xd5c0eb88691426 0x126c24080c70d3a 0x2a220ebcde9092a) (w 0x2bcc16d43418752 0xea44888497018e 0x13340eb83410d12 0x266405f8c7f0956)))) (q (q (q (w 0x37a420d41d78b5e 0xd062d78999017e 0x15641a08de91415 0x2fc0eb89cb0f3e) (w 0x372a0ebc5af1332 0x4741a0c999017e 0x240208ec99903ae 0x284469c81d78d0e)) (q (w 0x47625580bf023a 0xd043478531172d 0x47405f86890d0e 0x106e05f8a108683) (w 0x12ae05f834112bd 0x12ac298841b1205 0x266408e834119c2 0x2844481411d817e))) (q (q (w 0x22c21a0c8690a62 0xd04670441b8eb2 0x47418380bf1332 0xd0405f895e8683) (w 0x34245cb868e8683 0x12ac5c8868e8957 0xc1c1a086890d0e 0x266472880bf023a)) (q (w 0x1bc2964341817e 0x11ec03982a68957 0x300c21d852c88f7 0x1374096826519ae) (w 0x21542248410825b 0x1e00380b31632 0x1d22132c0b50b05 0x99406c82c5199e))))) (q (q (q (q (w 0x10ac36586b30dca 0x1a3c24a825902a2 0x9964e584811a3a 0x68a162c45f0805) (w 0x5862b5857302c2 0x287c60c80ff1a49 0x117e4e68a768857 0x2c245e0818102bd)) (q (w 0x39c662415f8626 0x208e34389028ae7 0x215608e830702e9 0x2216259818b0519) (w 0x3fc07d8e19007d 0x257e1eb84b701f7 0x10e621c847b1a45 0x1aa223dc4c71451))) (q (q (w 0x33244c3c6810b7a 0xc4408e4993862a 0x261e4c3867e9417 0xd4e1af82ad06a5) (w 0x54009830d0081 0x16bc2d54041802e 0x5c00980430b2e 0xffc3e24a1f802a)) (q (w 0x29042cb899b188a 0x1f8444a848114a6 0x2d1c00a80170026 0x1e6c06a8a1f04da) (w 0x165c4cd8c450082 0x1f84694830b1482 0x10600a80170026 0x10435186ff0fb9)))) (q (q (q (w 0x5c00a80130fc2 0x29042cb899b188a 0x124626184908083 0x4c00a80170082) (w 0x262626689888083 0x2fa430384651a45 0x1e4c3cd81e50c06 0x10441389991ba6)) (q (w 0x4c52987e10752 0x1e144c68017002a 0x20da301c78b0ee2 0x180c62281c9068a) (w 0x1e2c3c789710e76 0x294c1d4850b092a 0x5c00987e10902 0x34243ee4603802a))) (q (q (w 0x180e02088270c06 0x180c3bc81fd04d9 0x5400980410086 0x16ac13641fd802e) (w 0x5c00980430b2e 0x165c2d54603802a 0x5400b80130086 0x141c53a87dc8f1f)) (q (w 0x209c24082ad0cca 0x1e3c3c985770082 0x5400987e10752 0x180e3018895002e) (w 0x7f43018a4f1889 0x16a41fb877a83fb 0x34243bc826d0d12 0x165c0fe86a30fba)))))) (q (q (q (q (q (w 0x4c02088270086 0xb20fec015002e 0x2aec5b485390782 0x26344b8871701ee) (w 0x17e43c2878b0572 0x2a2c24a8dc10c32 0x1d34019850b103a 0x5c00a80130ebe)) (q (w 0x294c24085770752 0x1e4c02088270b7a 0x7f42d7826d112a 0x5400b80130fc2) (w 0x4c00a80170922 0x5c0098490805b 0xf44c44033802a 0x5400b80130086))) (q (q (w 0xcc01687c50b76 0xce035881c805b 0x1ac01ecacb0601 0x29042cb80330fbe) (w 0x4c00b802d003e 0x14bc6f0401f802a 0x1a7455587de805b 0x4c520859701ee)) (q (w 0x4e0168017002a 0xaa200ac25b0449 0x11342cd401784c2 0x259a016ca6b0c32) (w 0x17ac347403399d2 0x12ea021c51d0083 0x1e9c080821907e6 0x1ae6f484d102be)))) (q (q (q (w 0x2b9a0fec5ef16c9 0x11fa10ccaf913e6 0x16d459b825b972a 0xb6a130c4c307a6) (w 0x1ffc46642a9860e 0xfde29786a08783 0x113634c827b0d39 0xdc01c80ab109d)) (q (w 0x11fe6418c488157 0x12d20a6c44d0299 0x1d2248c9dd12be 0x128c25383b301d2) (w 0x166e1828bc08b2f 0x1a3c212c4251671 0x1f242fc877d0c3a 0x180e4a886b712ce))) (q (q (w 0x4a350c00d0979 0x265a311c6230c42 0x1344341474d89c6 0x7cc2d98c248ebf) (w 0x17740dc8c248ef3 0x17f432b842f0d0e 0x4a0dcc61f00e6 0x23e04780930122)) (q (w 0x139a048c6091289 0x24e25e84b707a6 0x139e31286270025 0x247a2fec5311225) (w 0x385c14646258a62 0x1dee30488bc851b 0x1e3e074852b094d 0x12dc3c9c17f0ad9))))) (q (q (q (q (w 0x1f16009879b8a8a 0x1f7625c88850969 0x1cc11b82e1065d 0xedc4a5808e846f) (w 0x12d42a187dc8fbf 0x2e3c2d347e187ae 0x189c14847ff83ee 0x7de00981f7047a)) (q (w 0xf361e683af07f5 0x560e780150435 0x73e34284190bb9 0x86e30d83670d35) (w 0xe9406980cb0739 0xe762408497092a 0x155404a81891b69 0x17143f94189860e))) (q (q (w 0x27f2413c91f123a 0xde400548378b82 0x244e5738918912b 0x86649e82191229) (w 0x1a74610835708b5 0x116e07b88d90d32 0x330a4a5c45f125d 0x2bdc45f8913033a)) (q (w 0x2452489c94b0432 0x244a4afc91905ca 0x1aa45ad8ccb0cfa 0x116e344845b0622) (w 0x1a2422d85311295 0x125c0468d1c88b7 0x129a046c7a10f12 0xca0b3c0e502ce)))) (q (q (q (w 0xce3a9829d16d2 0x244e2bb857d03d1 0x5fe0c0817f0601 0x2f043d38a6700d5) (w 0x16ec354406b861a 0xbfa0c0c6810cfe 0xc0c63442ff8612 0x7cc2d98e2092e3)) (q (w 0x157e2af87a09313 0x2fea12dc25b0969 0x367c64040e381c6 0x166248cc919122e) (w 0x16062c087490362 0x234a4c6c2e511a1 0x350462e49f38bca 0x21c29c839093fb))) (q (q (w 0x112411787230eba 0x317c23087dc8723 0x112626685b507a6 0xfa230caeb11c5) (w 0x314047403f8206 0x40e1ad8902818b 0x1d76470848111bd 0x24aa1f2c3e5123d)) (q (w 0x240c48e88f30c9a 0x193648888cd116e 0x247250fcd091209 0x138c39946258c4a) (w 0x102620584089453 0xccc4288a451675 0x2cb2205c8df1202 0x21464e7862d012e))))))) (q (q (q (q (q (q (w 0x19fa4e7c1ed1345 0x582520c67b1a02 0x294e1ed8455012e 0x3074286896b0dd9) (w 0x1e2434a839c8a1b 0x237429884610f42 0x22b447088e311be 0x273443f884b1022)) (q (w 0x25ae4e68a8e88c3 0x299e2c98c211039 0x25222d2c3d70b49 0xc2c68349498622) (w 0x23d453d88ee94fb 0x23fa542c8f111f6 0x2404482890b14f6 0x242a53dca85056a))) (q (q (w 0x271c6f34a859aba 0x18243788c0b190e 0x271e26f80528de3 0x2a262db86a915b9) (w 0x2b0c264826d1416 0xc2c1144a8b84da 0x268c51b80530216 0x23c0f685b70992)) (q (w 0x1bc41dc410b84da 0x21b42058da7150a 0x14c1128e23037a 0x18b41418a8b0d12) (w 0x16dc70381ed0b4e 0x25408583d304da 0x26042d3862d0506 0x16dc0478e0703da)))) (q (q (q (w 0x7cc428410b84da 0x34cc2d28e0b0b56 0x9b4085801d0b6e 0xa0e3448d748217) (w 0xa2470a8d370521 0x4141b9801303e2 0x14f451b8e111a56 0x16dc34482830992)) (q (w 0x2b52082c10b04da 0x35d2085c9011c12 0x9b408285b714ea 0xc5472441058d12) (w 0x102e2248a568507 0x341a224c6a90ebd 0x3fc41d45ab89c6 0xa0c2ea462d89a2))) (q (q (w 0x41413686890c0e 0x18b631681048507 0x11222d5c3150b55 0x18b400985ab13ba) (w 0x9b42db8105062a 0x4140f88ba4820b 0x341a082c26d0506 0x316a0f8c4dd062a)) (q (w 0x7c4075853d0a46 0x414683830b1586 0x2712141c5b70816 0x188c2d444498a5e) (w 0x41426182828c5b 0x1bc626189868507 0x1d7e29783bf1955 0x316a41dc6a917a1))))) (q (q (q (q (w 0x135429e8dc71392 0x20ec08248518a46 0x15fa428c10510a2 0x355a3afcb1b0ebe) (w 0x1804428809910c2 0x130c4fd4601820a 0x130c6fb894710a3 0x260626e8dc490db)) (q (w 0x414428895916b1 0x268e14185e50c02 0x18044cac5bd1329 0x602542c10509aa) (w 0x16d42054a8b89b2 0x21e60c688788817 0x2aae69984b316a5 0xf645e4818d1add))) (q (q (w 0x2aaa55ac4d1129a 0x2f244a68ab51092 0x295a424c30d09a2 0x30d2555c5b513d2) (w 0x2ad654783530a0a 0x2b2e12983451701 0x1a44492880b1bdd 0x94c1a28735156a)) (q (w 0x228c437883506be 0x212447d88e909a2 0x2cb634389409633 0x2cee6c786871b19) (w 0x1a2448583351825 0x249459d850b125e 0x4b42b48b149677 0x15a618984d11806)))) (q (q (q (w 0x1ccc56180551676 0x2c5620584d11632 0x2b2a3d8c7b117cd 0x1a1c4304b198392) (w 0x69259dc3450d22 0x4ac0948d9701ca 0xfcc35d40e585f6 0x404186894d01ca)) (q (w 0xc9c0a2838281cb 0x186430d872d0ea6 0xad434d873f0e82 0x228c43788fb1b5e) (w 0x4a6485835b127a 0x379425d83f31b2d 0x277c2aa81f516a2 0x4a408087a705f6))) (q (q (w 0x4346f481810a9a 0xc4c19a84e5162a 0x4a6485874f11d2 0x15544b689df0301) (w 0xc3427281010b36 0x23a20a2c129162a 0x51609481451676 0x36620d2c2ad1631)) (q (w 0x4a40fac81d0d0e 0x4a60a28b1511f6 0x4a20a2ce410fa5 0x7945f841299b66) (w 0x12ee26e868087e7 0x274a2aac5651791 0x1aee58a81290202 0x1aa23e9c0e71b21)))))) (q (q (q (q (q (w 0x1aec26e8bb50aaa 0x15a62b487868aab 0x10ec3ef46bb80aa 0x6400d85f31806) (w 0x59c03a45f389ba 0x25240ea808f0762 0xc4c26e84231976 0x4a435d85f301ce)) (q (w 0x4a626e80e70952 0x228c43788351569 0x155447d88e902cf 0x142c54741298252) (w 0x9b449789250aab 0x284a2f9cb150252 0x23a41ab84630202 0x1a1c6d244638be6))) (q (q (w 0x24bc285846315b6 0x2c54094892504da 0x2eac0af80ee8253 0x3be080830d00aa) (w 0x197c347848d0b15 0x12366798d4e88c7 0x17ce45c8531116d 0x23ec1af88ab1249)) (q (w 0x228c09488e9117e 0x23623efc83510de 0x17cc5ee48ab86be 0x22fa2f9c8b31172) (w 0x1f646c248bf8252 0x347445b49498d32 0x640a0496d916a 0x6e00d81408033)))) (q (q (q (w 0x23a057c0af011d 0x37404740db81b6 0x41e083808e81bb 0x23a09dc13b011d) (w 0x38404741398272 0x3865058854811f 0x258a0a0ca0b02e9 0xab45124175804a)) (q (w 0x1436069850c90ab 0x2aba077c84901dd 0x153422d496385c6 0x11542a184b488b7) (w 0x4e4062445588fa 0x198c5f1403f807e 0x33c16741398cbe 0x99424b49df8566))) (q (q (w 0x14d40c942659396 0x65629a81948327 0x287629784b31439 0x242a512c19d1485) (w 0xd8434d4aaf83fa 0x80258cc611156b 0x19e633c82018efa 0x2d1e28f80d31521)) (q (w 0x1c09a80850821 0x1e24084f909ee 0x1cbc3cf8c311149 0x1b2c37b8777000e) (w 0xe8c5498b690d2a 0x18cc40c88871746 0x142424a849707ba 0x30a2003c481120a))))) (q (q (q (q (w 0x1a3c210844104b2 0x2cd427b85570d26 0x272c3c4872b0f3e 0xd0448380070f0a) (w 0x14243198819110e 0x153424083dd120a 0x120428384951bae 0x96c2b38afe800f)) (q (w 0x2fcc57e85b507a6 0x96e2668a1700a2 0x10864808aa11821 0x1e9c61981ef0019) (w 0x114413786d68883 0x70c09c837889ef 0x25c22b856e86f3 0x1a8c077445788fa))) (q (q (w 0x35845d98cdd1bee 0x134448388ed061a 0x1ccc6ac88da88fb 0x214c0df890b0d46) (w 0x241c2bb8819110e 0x1204268847d143e 0x6fe13689011206 0x21a42ea85390db1)) (q (w 0xac2fc89671862 0x214c285868f16d2 0x24041718819110e 0x11f6483826d1206) (w 0x291c27cc50b1b55 0x24042648d610d46 0x23b413689071206 0x1c4a4447d88fa)))) (q (q (q (w 0x156446d87a10f12 0x141c298819d137e 0x6fc458847d120a 0x240413689030902) (w 0x6fe2f2823e800f 0xefc25a852f1635 0x6fc244839b0d7e 0x1a144848d4b0bca)) (q (w 0x6fe00384c3120e 0x1f043a28d2f05d9 0x26141df80f114be 0x794434852f1956) (w 0x8fe4768007120e 0x27ec2de8a750d99 0x231a23ec4c31bee 0x358c003847d047e))) (q (q (w 0x24142848daa847f 0x22c406088fe8acf 0x159c183806b1516 0x1ae48285090a62) (w 0x231c2b3c30b130d 0x31aa035c4c300d6 0x2a3c618836306c2 0x256401582530bf2)) (q (w 0x236c55288b10192 0x291c5da8b8b11fe 0x8fc03586a306a2 0x214c26181bf1206) (w 0x241c0038819110e 0x6f402e40079ac6 0x1ae26880ee80bb 0x387a064c3d307dd)))))))) (q (q (q (q (q (q (q (w 0x388c2d386071a4e 0x41c08481f91c32 0x386c12940ef800e 0x3c407788ed1a5e) (w 0x240c29e8a371c22 0x214c26487e10a16 0x24140038819110e 0x256c46d40ef91b6)) (q (w 0x3bc2d781bf9216 0x22a448440ef800e 0xea428589030d0a 0x231c47f89991216) (w 0x3bc48284c91586 0x32448140ef800e 0x241407784df0a16 0x1b5c2f840ef800e))) (q (q (w 0xa5c6df86410c22 0x14d436e423f88d6 0x122c6a380ee87df 0x137e2db883a81df) (w 0x23b22b7c633000e 0x8ac4588bcf1092 0x231c3078533000e 0x236a115c9050ade)) (q (w 0x7c469786bb1a16 0x15be00380ef1202 0x17c61ee80071092 0x1224655839b0a25) (w 0x22c40ce855d0a5e 0x1b041f782970be2 0x1f543eb876f0f4a 0x206444388530f9e)))) (q (q (q (w 0x8ac482846b0a0a 0x2aa214bc0ef1202 0x144e14f86c10d1a 0x144c3d483ef047d) (w 0x221c42988c71672 0x22c426f846b1032 0x8ac4828633000e 0x144e14b80ef1202)) (q (w 0x1ea436080a90add 0x144c0f888c7053e 0x18cc00380ef1202 0x214c11f40a987ba) (w 0x2a41f78819110e 0x2404235822b052e 0x2c32054c90501de 0x23fc115c5b509b2))) (q (q (w 0x3bc48080070152 0x241428d85190c66 0x2d143118ae28153 0x130c4248c5b0a92) (w 0x16bc07789010a0a 0x14244818007017e 0x8fe48280a91216 0x214c25380c706a5)) (q (w 0x236c2828819110e 0x3bc4808007017e 0x8fc47680a91216 0x2a607789010986) (w 0x1e3c624843508a9 0x96a11fc4d50912 0x1e6a14bc4d5132e 0x14bc52c8e111a7e))))) (q (q (q (q (w 0x32fc26a899710d2 0x141460182970912 0x3bc48080a909aa 0x34f41a943ef800e) (w 0x214c47683ef11b6 0x24042828819110e 0x6fa1f7c0a901de 0x240405484d5132e)) (q (w 0x17720dfc00701de 0x1e6c1bb82871a4e 0x7e421a82f91336 0xc1c04783b702da) (w 0x16d42448c71197e 0x2f1a0b6c4d514de 0x150c2a28d271886 0x5b41ca8cab0972))) (q (q (w 0x12241cd88a91212 0x231c4cb890b0a0a 0xfbc0df800714fa 0x2a4077890109aa) (w 0x74c11c81ba8153 0x3be6b98bf70d16 0xe1a0b6c4c31585 0x1aea0ddc35d0322)) (q (w 0x13544cb41bf9c3a 0x1c1a08daa850f 0x1aa45d640078152 0xd762da8afa85f3) (w 0x362217cc4cd05f1 0x336a054c0a9000e 0xc844d743778b0e 0x14e45ea43218c36)))) (q (q (q (w 0x11561af825287df 0x2532289c6191371 0x354024455d8996 0x10b4213849b07da) (w 0x70c5f086c50d96 0x31bc35681c90396 0x1f922b7c3a90cbe 0x22c3f786c10cf2)) (q (w 0x34322f8c7eb0f7a 0xeda33cca6b0c32 0x109c40146bf8876 0x12d22abc5570ab2) (w 0x24b2366c4bf07b2 0x6a36cc9231822 0x62061c0c3030a 0x22f200cc0c3030a))) (q (q (w 0x179448b40c38bca 0x1b762f28922830b 0x17ec44f82011275 0x179449a472b8bca) (w 0x17942fd8df88f0b 0x1ea63f38bf88f37 0x3ee1eb83d901f5 0x12e425a80ff0519)) (q (w 0x42470c810681ff 0x1f5e1eb828d87b2 0x1f9e31185a5020d 0x414401c0030151) (w 0x229613680e10d12 0x2d0a132c50b04c9 0xc1c08e49498a52 0x26e66fb8860930f)))))) (q (q (q (q (q (w 0x130c340830b08f9 0x30c44e86dd137f 0x21842de831f1372 0x2e5c4df8104913b) (w 0x218418f85bd113a 0x26e62f2893a913b 0x4a000c89d0001 0x2c8244ec5490a8e)) (q (w 0x86c60749bf8a16 0x21ac44f893b1212 0x1454526421b8bca 0x131c26687851c56) (w 0x12f425c86dd0a5e 0xf4c60380c3133e 0x287c08487e6943f 0x21842d883d315ae))) (q (q (w 0xf62d1803c8fcf 0x1a245cb4a1f8c0e 0xe0414a879a949b 0x1f9e3f381849517) (w 0x2d745cb803d13d9 0x218431181090c0e 0x188c0848a1e807b 0x1e142a284bd10c2)) (q (w 0x21843118109007a 0x27b6226879a807b 0x3c40808bcd0185 0x14243d4879a943f) (w 0x2f0c34e8b9706c6 0x14bc44e8b35089a 0x1e9450f84bd1886 0x19ac3f68a23145e)))) (q (q (q (w 0x1ea63f3803d13e6 0x22762d981f30b51 0x1ea6430803d0f52 0xf43d483a71c55) (w 0x34745cb43a790c2 0x11d41bf86dd082e 0x34009821307aa 0x4642d68c4303b6)) (q (w 0x11c0788109020e 0x1c5c56c855d0186 0x19ac3f68a2f0fd6 0xe9c3c289991c56) (w 0xf444e89f30fce 0x1514009400d90c2 0x12f462184178a86 0xf41d38785001a))) (q (q (w 0xbde17b85ac801b 0x261c00380011be9 0x10b46ff879a874f 0x1b046cd8a150d1a) (w 0x11d633587ef10e2 0x218423a85af1c55 0x7ec1b785a708eb 0x15761ab803d04d2)) (q (w 0x14ea3d4c03d0b4d 0x125c50a869d0f32 0x1f9407c89cb0dd2 0x38ac36e866d1462) (w 0x30cc52e84bf0186 0x12dc0b482e30a9a 0xe9c35340f98212 0x31c07c87850872))))) (q (q (q (q (w 0x7e44f980af018a 0xf7443087a903e6 0xd5c1eb803d0fce 0x61c1b8818d0212) (w 0x341ec855d0026 0x366c3468380830f 0x19ac14a87ef0d82 0x16cc71589f308ea)) (q (w 0x4c1b881870b5e 0xf6443083570aba 0x10b45454187801a 0x1b046cd88710d1a) (w 0x19ac50a81690fde 0x42418081f313e6 0x1e120b4ce2b030e 0x31429880c701f2))) (q (q (w 0x5a4344813b172e 0x2bc3f3869d0a5e 0xc040f989f316a6 0x341eb81870212) (w 0x3e63708b96815f 0x1e1400080a90d12 0x5a64c38a5d1bea 0x2be0848861015e)) (q (w 0x32640a5c14b0f35 0x285434e8119084e 0x1fb43b88a2f07d6 0x11c3358a310fd6) (w 0x16cc0618e2b13e6 0x3c43eb81010b5e 0x107c009830104d2 0xefc3f38861015e)))) (q (q (q (w 0x2be0c3800d07b2 0x5dc21389f10295 0x1dc451783eb0232 0x19ac51887eb0fda) (w 0x30c71589f3008e 0x1f5c08085af0b66 0x4c180826901e2 0xefc3f38861083e)) (q (w 0x2bc0c3800d07b2 0x84c1c283ea8297 0x347436e4385808e 0x31434480dd172e) (w 0xd141ad8e310276 0xe14061859b1bea 0x19ac3f587170ee2 0x76c43085df1c56))) (q (q (w 0x21840b481090602 0x2bc1df803d0fce 0x7cc4f985a116a6 0x61c0a581090602) (w 0x2ea2006c00d07ae 0x21ac3e3403d8d12 0x14d43cd80570bca 0x1a742fc88610c66)) (q (w 0x2de44f640af942a 0x2dec05740c58bf2 0x164c33687e312c2 0x2ea415a83650f0a) (w 0x312057c00d1722 0x288c3d28b3517f2 0x31629885090fda 0x293206ecb7f1be9))))))) (q (q (q (q (q (w 0x345c88671018a 0x3142a680ae818b 0x31667a853a815f 0x8241f5838d07d9) (w 0x1aac3c081e908e2 0xe436589670e16 0x52c4ab81848297 0xe1c17682b9056e)) (q (w 0x1e6c595817906da 0x26c42fc88610c66 0x285405787850b26 0x1dc407b852f1c06) (w 0x1b043f189610fd6 0x345c886710fde 0x6141c783ec8297 0x44429d847b09f6))) (q (q (w 0x4d4078868d033e 0xbb41c083870d56 0x198c15a82b9056e 0x1fc5bd827904de) (w 0x2584360814b0106 0x1f8c3f7872f0ee2 0x1e1433887e50fd6 0x14bc7018a150d36)) (q (w 0x1bdc0068b9101ee 0x11c438086cb0f2e 0x2bc4d889670f02 0x1fe2fc88610c66) (w 0x1fc3f786c1154d 0x1fe0068e030ce2 0x1fc03b80790f35 0x3470185f9142a)))) (q (q (q (w 0x2be150838680ff 0x1fc088c8710ce1 0x37d203fc00d1c06 0x38ac000814b8682) (w 0x2182000c86100fe 0x5a603f8e2b1332 0x1b72000c0010f0a 0x1e843c48bb917a2)) (q (w 0x1fc71585af0fe6 0x30c3c28a4d10c2 0x218403f8e2b0296 0x61e26e8a4a8297) (w 0x16bc38a8a8f1be9 0x2734430807f1c56 0x5a40a58187114a 0x194c23280010152))) (q (q (w 0x1fc71585af0bbe 0x34245cb400190c2 0x345c888a50297 0x218400086a30f0a) (w 0x29320b4c07f1c56 0xc4c00180a91a12 0x2e442d781f10976 0x43518785001a)) (q (w 0x1fc715816910c2 0xa0c1a08316830f 0x340c384c30d02 0x1fc71585af02d2) (w 0x1a8c3c2814b10c2 0x345c888610002 0x2e444d0807f1c56 0x1a240544001801a))))) (q (q (w 0xab45078e00801b 0x52e00089b880ff 0x1caa0b4c51116f9 0x2d040a585e71362) (w 0x329c2bf41878002 0xa0e2f68b1b0742 0x2e2a034c1c900d1 0x37dc07543858d46)) (q (w 0x274417640eb90a2 0x2d044f981e51576 0x52c000826d0986 0x380c5c887bb0e82) (w 0x71b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15705366637),(1,123157383282747),(3,136905372418106),(5,14647012050793696116740),(6,16711901242),(7,3136315827835799674905),(8,1153058409979584713),(9,13825851550),(10,8560068465856640999560),(11,131957301584046),(12,119857237680279),(13,981891931754954907),(15,136903023509662),(16,169328347734036),(21,45),(22,196819494232102),(23,188186834760201105790816354310),(24,1085498367583641769),(25,126951710709331490349645828),(30,128657558183994),(31,7158160948402228273300),(32,7181402189),(33,7181344845),(36,145138219417609),(37,145140366901257),(38,145140367032329),(40,11275534473),(41,13423018121),(42,13423149193),(46,10921215647701876940825),(49,15089778950057228369924),(50,136901614280841),(51,878300893853974677),(52,16624685599775488271892488),(53,75263897367228772452204697),(54,6815701749346197538292087801585689),(58,13691617436),(63,29621818896379103888711705),(67,14942214005766452543494),(68,66527702081604),(69,24025817135),(70,1589871835678990421),(71,959373385405841557),(72,1117024657037189227),(73,74961924220797439194628246),(76,129758010237125),(77,14462675240287337824262),(78,195720317820963),(83,7584096341),(84,16711630906),(85,170436516552711),(86,96725281694003295951323168),(87,792373507637284008732274262048),(92,10330406382452208730131),(95,1121528813870030941),(96,3732416507833758236488124531548185),(97,128653061890072),(98,15952663001184121312490168544995180548),(100,1040455223679320265),(102,136355080093915),(104,8892380108699918360762),(108,10182836931263069331474),(109,873797844385079445),(110,1053941276166856733),(111,127006881996971),(112,1121528813870284981),(113,66801121355909952204644488),(114,75263897385250317787267225),(117,75264524610577622071951529),(118,6308986913),(119,5050877131127955086178026041688227),(122,421968579602586680676597562990033339809798),(123,770103),(124,1053962166887784501),(125,8892375605648502759575),(127,1044962121640099993),(129,119859250413631),(130,1121524964774281385),(131,106664910143639),(133,1080992567657971796),(136,8120680477),(142,1121528813870055605),(144,8523323606392395554974),(145,1585326998728319008),(146,175929175679008),(148,136905305038960),(150,9187487472134024011912),(151,1053968770870460500),(156,1878047779428147236),(157,873801142920011931),(158,1080966177230815324),(159,128655075106910),(160,9187564043225374572725),(162,18740379584586532303978500),(165,15704367206),(166,58487999441028387992800640217896763396),(167,792373507637423628017304141853),(171,10805797016),(173,1035951073826127974),(174,1008925078082298014),(175,9187487455641349595272),(176,77379554490087314971410584),(178,594279229125663114352330514581),(179,9187559529723430625333),(180,6107340829),(181,1810491),(182,1121523315103932585),(186,1541626556400713137611967782060038),(187,1261042532360593416),(190,5704687645),(191,100616455331999),(192,1121519467014725816),(194,128656283115592),(195,126043725617484108925222940),(196,75264118597542821405933727),(201,1585320401322631193),(202,193520556802079),(207,10625756950164884652056),(209,88521290514584),(210,18740379584588181571420164),(215,229260523905131),(217,1342132618984276011),(218,128451984121095870547787811),(220,8892389116999288594608),(221,1441182120549802009),(223,9187518997331415728281),(226,7951516687150691082033133873602585),(230,462799306858620840592785710223284575977476),(231,8781713157804114108586),(235,129206844031034),(236,98967590576290),(243,10846928735012546469922),(244,10847144907794660253730),(248,1121523315103834265),(250,131956831903799),(251,71032915225967506482290846),(254,7584096347),(255,1035923583082487970),(256,69293270637966070942842139900697952260),(257,1035927981531652258),(262,162730875363364),(267,126456320278591),(268,4868347817744526730097136465829973),(269,4746653355891634588816232774483998),(270,131953609990198),(271,101716705083529),(272,128655343566911),(277,9187559539626552762569),(280,6369414459848786694579663816376346),(283,7010605020657361379482),(286,1058459173606678686),(287,5192913425218242950527345306804376),(289,175926021562409),(292,1342130966160039973),(294,1459212463790161989),(297,15495544274231052255236),(301,9187559539625008996504),(303,99517682000020),(304,75264487748620720230965384),(306,126033874385065670141329412),(307,121508719968421),(309,1878054926387961875),(310,136904634491092),(312,544997684701659216),(314,4464494904794943995929),(318,16107577515),(321,7261372541378428270942420887273476),(323,1121528813870391509),(324,127558852403371),(326,72846340961472537358164119),(331,75264155680199747575390360),(334,175929444253741),(336,11216124826914795126824),(338,72846340749794557503545480),(339,97318457409704),(340,1121499673590669460),(341,131953275011240),(350,8377598313280522735265044985069572),(351,210473383536185982172463677444),(353,1032474335071835034255357952004),(354,72241877984116177035141256),(363,8892402629997261094961),(368,112162871140533),(370,925799),(375,1396148323769171990),(379,8781690619464139595927),(380,1121528264114569417),(383,7010586999661312336025),(396,74961259975859206752632996),(400,8121016367),(405,1121499123700572329),(411,202317723467824),(412,24696987665),(416,136905372786869),(417,132507057873052),(424,136905372737737),(425,2029380549884491382788),(426,17115392654440582375701934513366106116),(428,1441205211032379417),(430,136904701452472),(438,170427993702431),(441,12819316918),(442,136903493410975),(443,93090940984534540164177970),(444,229253879078947),(450,1121528813467394217),(454,127248630046951149537656941),(456,15786103801519406409080031750452805638),(457,129660910084843282132140099),(459,9187528009480620572869),(462,462799306980337582646228057695931888353284),(464,7181492286),(466,1531270608053706825),(470,195724143591492),(474,995405482033348757),(475,112163609419970),(476,1053965472334954589),(477,1080987070099226717),(478,116561924391109),(480,11364176226488867577909),(481,12101528036446701166600),(483,1468216364308684866),(484,1468229558850871362),(486,70126220906305177406480579),(487,8523355142587386716296),(490,68010268667058955740266654),(493,1035941177416278210),(496,84632998092224476026765337),(498,1008926177526988884),(499,18790686725),(503,745503),(504,131956832206944),(505,10920936392637800587272),(507,14966177854),(510,6916541863021086650841316083466280),(511,3136315827835799674900),(516,17780270328602092265278209970992627716),(517,16711999689),(523,15101321390),(524,119860459299015),(525,837753100084928536),(527,1040440927611838622),(528,1080980471284457530),(529,959366237774971033),(530,13577312604387992510505),(533,132506654941337),(539,633897843965326329546490314912),(544,8301859091418252066969),(548,131957100634294),(550,770095),(553,126456051843135),(554,15495512749033660661764),(555,42540164200561700902258305906750193813),(556,127558852665547),(557,5050914266608091201115400295850036),(559,123159933780081),(560,554663031879339666589400596514),(561,195720318197843),(563,3800335546501367627784),(566,12396644407632502292552),(567,13134523170631635591189),(573,1040455223880523926),(574,9187564033328025092265),(575,77379554481080115716620437),(579,14647124667723489001476),(580,136903963353284),(582,1008922877246668893),(583,93090719587575758514987058),(584,8892375605650046779545),(587,186923084324884),(590,767586904288383888701740711998),(591,842268249215500451),(592,1414162722144469018),(597,1008927827197264045),(598,1035930181091246174),(599,1044962119492493478),(605,1121523864859771033),(619,1013430326977274009),(623,9187559539626552762537),(627,131407411994782),(635,117572131562575955409108998),(636,102266661724245),(639,117268608682462001733173252),(640,128655075131455),(646,3357690272465387986952),(649,1612345298024783945),(651,6913007695),(656,1947341606001797778061369811271684),(658,121510733455532),(659,72846303932862655343345815),(671,136355146793080),(680,4464548967234610380860),(681,925756),(682,6107602997),(683,479135685323750418124969194651433268461572),(685,12986944728738600443936),(687,13023761644145871233049),(689,1121523865665396945),(690,1157548814259364036),(691,1121519467014578345),(692,1121513417351569544),(695,3969995483858265604722155265909893866039853060),(696,75264229467180991491211424),(697,554662427453251290378219495560),(698,1053968767917088808),(703,196819762864198),(704,15386196902770717016099),(705,1878051627853299762),(715,8117540287063193460908),(717,104465887043737),(719,128655075131486),(722,130857454854339),(725,1121523315909140633),(737,986407077932343449),(738,8855446078258770772049),(740,102761830983068566870712357),(741,13135135721761327120452),(744,120960574496916),(745,90069069184355891866329122),(746,12483739758),(749,195719647109197),(755,196819494387719),(760,4203842933539099945571827594511469858682617860),(761,871582331471207830981475794968),(763,202317723713581),(766,1008916274069856328),(767,1765445142078300166),(768,1121528264315855017),(769,38094489911156171706324259306025926593078125182980),(770,1441214007125401641),(785,132507192058014),(786,1008926177526276180),(788,136351656640575),(789,195720250826797),(790,8892375605648435757214),(801,846777897163530409),(806,348489191385908021954627423479973012504666),(807,72846377827951733141864608),(808,66527702081572),(810,9187564045975026213039),(812,1603410125640269892),(813,9445854494552153727129),(818,3615976216347537866802),(826,3615944689500274704420),(828,196819494387791),(830,1153058409308160169),(842,753709),(848,8301926641564237709462),(853,14351864145614343290884),(854,1603340847549161545),(855,14499438098204019703812),(856,1769969080590188548),(857,14794631044877875544068),(858,100063678734341),(859,15089787958356128956422),(860,544986138151632969),(861,9187437925391297478809),(862,925755),(863,121509458256066),(864,3547457),(865,227055728476210),(867,1603468390025502793),(868,3252489),(869,14315015698961427202052),(870,1040455223880622287),(871,14610163604140780027908),(872,14794640053176776130566),(873,14942204997467551956996),(874,122103647846613067556470802),(875,14351918195407746891782),(876,1053962173800087658),(877,14610172612439680614406),(878,128657088421972),(879,124825206806384765433315395),(880,6510305333),(881,3252501),(883,3186967),(885,210466431364114420570983153672),(887,3449113),(888,1121519466813259945),(889,1044962119492493475),(890,3547417),(891,3186971),(892,3219739),(895,6510256181),(898,3350817),(899,231453774987314),(900,6973698017312745242760),(902,3252519),(907,3481897),(909,3547433),(910,3186987),(911,794701),(917,69293270962352302815050031297579761668),(918,3416379),(919,3416411),(920,7010555477762724118622),(921,1153058408301502617),(922,3449141),(924,127558851878951),(925,3547445),(926,569516497928940579173858312344),(928,3449143),(929,123709756465305),(930,3547447),(931,10330559516384411435016),(932,229254751731762),(934,1121528813870391449),(935,131952670105653),(940,6510305339),(941,3219787),(942,981901279079587892),(943,1612425570091360359),(944,14352066847730554765318),(945,3219781),(946,3187015),(948,3252551),(951,3449161),(952,3481929),(953,3514697),(955,3187019),(956,1085496718316200105),(957,1053925883272618008),(958,27985240141),(962,128657893728352),(963,140754199945369),(964,3449173),(966,3615976219646274076722),(967,1013428677709832349),(968,925741),(969,68010268698602297355395223),(970,810733705035440277),(971,3187039),(973,70726182188986430866571292),(977,810737553594581141),(978,3514721),(979,100617462005913),(982,66527702040612),(983,3449189),(984,1535786851125076009),(987,434221),(989,3449191),(990,3481959),(993,3416427),(994,8302025743848535867566),(995,277330609097560008754959876102),(997,1121515067961442473),(1000,3481969),(1001,959367338091905177),(1004,770107),(1005,1396242891365900343),(1006,1044962121640165574),(1007,9187559529178373455984),(1008,1044962122244227267),(1012,1603340847884378153),(1016,3800299527601094262825),(1018,1121523314298650777),(1019,1121523315104096440),(1021,828761848514101396),(1022,11216124833512066236456),(1023,1044962118888358051),(1025,1121519465001287848),(1026,66528037658692),(1027,9187311813598091051032),(1029,1387168615258095669),(1031,23891640325),(1033,59152836550375828698353982977071194140),(1035,131954214576300),(1037,544988887601627196),(1038,901175),(1039,1008922876978110518),(1041,129207246733370),(1043,106394327572168925486055508),(1045,195719647043657),(1047,1058473471284469929),(1049,132506654728361),(1051,140754200109225),(1053,1121528264181678293),(1055,169328482099236),(1056,136351522422845),(1058,7583785013),(1060,136904701304985),(1062,118761551593629),(1064,1121528812662071465),(1066,279253417023766550),(1068,104465886920863),(1070,6308716599),(1072,16108044397),(1074,195720318378052),(1076,12483739742),(1078,75264524637599219836289193),(1080,25300549661),(1082,1080992565643952182),(1084,1044962122109927615),(1086,195719647174733),(1088,8781695141206379913374),(1090,1044962122109927575),(1092,100065961246871),(1094,753693),(1096,1630365194897940554),(1098,1032561981677167196013498253316),(1100,569483248557709473859642834972),(1104,9150512907099087233144),(1108,62129588174889),(1109,100067638239284),(1119,136905304703000),(1124,7382720591),(1161,1324112719359836199),(1164,1080992566852665416),(1187,616563660768700034604783272088),(1188,1121520016569245844),(1189,1080987070502699098),(1190,118760544854169),(1191,66527030820914),(1192,14462598659850004201478),(1193,1582191371073917402547305542893572),(1194,1008922878186094661),(1195,127008694321353),(1196,884789),(1197,925749),(1198,7382458423),(1199,131956832010312),(1200,3383607),(1201,11843931208739218448434),(1202,122060287697055),(1203,14499483139698522718212),(1204,5050889508110016698922446498234517),(1205,123159933780021),(1206,981901277200351256),(1207,11437445230550093021225),(1208,1044962119425368233),(1209,3800470670434516787241),(1210,8264952076524132671509),(1211,180333329285137),(1212,3088741),(1213,13758865588),(1214,876597),(1215,199018987479114),(1216,1121523864859648153),(1217,1630365194897940522),(1218,136904097570966),(1219,1121528813870047413),(1220,1085494516138827945),(1221,1603335349118509092),(1222,126455112409128),(1223,255045269358160792482652389396),(1224,169328750534692),(1225,1121519467014463641),(1226,1121528813467664553),(1227,1121528813870391512),(1228,136905372786913),(1229,1121496924677259414),(1230,99135717566478937183559705),(1231,127007888842902),(1233,9187532511428026949739),(1234,2433145),(1235,2695465),(1236,169336870682629),(1237,842274297670394025),(1238,66527366266918),(1239,66527836299302),(1240,15704367109),(1241,1035950523265114309),(1242,13909205359683929710617),(1243,819742003801809045),(1245,6510305340),(1246,3023129),(1247,66526561083465),(1248,66527702114372),(1249,544996034964373574),(1250,131957100298334),(1251,1121520016837247113),(1252,1121523865061073065),(1253,3416405),(1254,123159933780061),(1255,127007083274403),(1257,9187514493733063663766),(1258,1040432131384615062),(1259,1564766),(1260,3407993),(1261,544986138151632964),(1262,132506722296015),(1263,1387155418031357971),(1264,123709958037654),(1265,2547833),(1266,1826878),(1267,1873616196403126322),(1268,1957950),(1269,544982289659494420),(1271,4464440851153048338457),(1272,663631),(1273,128654135631912),(1274,6510305342),(1275,3800470677031586553897),(1276,1008908583192756275),(1277,1121528812863398057),(1278,77379849651503292602687648),(1279,195720318345284),(1280,828762948092846233),(1281,1040432681274646678),(1282,140754200207544),(1283,136904768659640),(1284,127008492773526),(1285,1121528813870031017),(1286,990910679573176515),(1288,753723),(1289,1121500773102297238),(1290,647230),(1291,1121515067961417897),(1292,544988887400538137),(1293,2629753),(1294,127008559644823),(1296,3088705),(1297,3449209),(1298,193520556695577),(1299,990910679573176521),(1300,1153058408905482393),(1301,117111277412505),(1302,1153058409979510985),(1303,3514649),(1304,4464440851152175808532),(1305,1697874653382606856),(1306,3416421),(1307,123709756735638),(1308,13135613054937746448420),(1309,954862088324022309),(1310,3416373),(1311,2302073),(1312,77380440019371244205277336),(1313,193520556695584),(1314,2629941),(1315,1153058408301519029),(1316,58829979639870),(1317,1153058409979633880),(1318,128655410700378),(1319,1153058409979224233),(1320,1585320401323122720),(1321,5192866378963167584036052075561112),(1322,120960574890180),(1323,130857454854345),(1324,8191327246312715518101),(1325,170427993628707),(1326,136904298455190),(1327,196819494158374),(1328,196819964190790),(1329,1121523865061073049),(1330,23891599365),(1331,1080962873528082484),(1332,3449129),(1333,6912983119),(1334,10330505466592283009044),(1335,1121523865061089461),(1336,1441185969578876976),(1337,23892639749),(1338,136905372795105),(1339,925788),(1340,1414164371814653978),(1341,594278926525201260630483230771),(1342,1121523315305275561),(1343,8892375605650046607528),(1344,1085495069048692899),(1345,70126220762173494508462216),(1346,1121524965176991913),(1347,128658297012318),(1348,9187559539626552500393),(1350,11363577188362316300313),(1351,753717),(1352,544986138151632916),(1354,106663500767381),(1355,1071983718397690025),(1356,1261061223655587848),(1357,196819762864166),(1358,7181492279),(1359,119858981978175),(1361,11807249306751695396872),(1362,837768498012176421),(1363,175929175818285),(1365,136904701452350),(1366,4169374020661116190724),(1367,1080966171660607546),(1368,6912720943),(1369,876604),(1370,901167),(1371,195720251088973),(1372,36573142359167619555549221),(1374,117107921231941),(1375,7248552021),(1376,170428262178838),(1377,1121523315305259177),(1378,972886384183623829),(1379,13577312605488510935113),(1380,1121499673590669476),(1381,18740305784098339072032772),(1382,170427993727014),(1383,1153058408905498777),(1384,1004412131129745566),(1385,7584178270),(1386,901179),(1387,1044962120432017571),(1388,1071983718196240547),(1389,131957100691518),(1390,1153058409375244457),(1391,544989436686442532),(1392,75264192600692998406480008),(1393,1071984270166646959),(1394,1117009269243183173),(1395,1531274456948449353),(1396,1657386792662171689),(1397,1585320401457348633),(1398,1333127614860410888),(1399,170427993604118),(1400,1387141674136051732),(1401,1548380),(1402,29621818855846707108134953),(1403,7584145502),(1404,12987016787982040137801),(1405,136904768561336),(1406,1121523314768552072),(1407,136904298971334),(1408,794653),(1409,6107398173),(1410,118761551200325),(1411,3615868116210773565476),(1412,1121496923267866760),(1413,102266661879860),(1415,131956831846452),(1416,843823),(1417,1810545),(1418,1121528264113987696),(1419,6174498869),(1420,925743),(1421,7181492318),(1422,7158165462447820128407),(1423,508967238213476393),(1425,1071984270166532259),(1426,1008908583193346100),(1427,1585320401323032601),(1428,12987016787981905764377),(1429,270367),(1430,131953945608298),(1431,202317723713616),(1432,7583752239),(1433,106663500832919),(1434,230903952162845),(1435,127008492921033),(1436,1657386792527724585),(1437,16107659317),(1438,128656686538949),(1439,32643506157034130272231460),(1440,15705358435),(1441,136903963353236),(1443,544982289659174937),(1444,13135613063733839470612),(1445,170428262178854),(1446,128655343566909),(1447,1067465274222354596),(1448,122608365813934),(1449,1040435979809480854),(1450,1414163272303042586),(1451,1040435979876753577),(1452,1053968768722395188),(1453,136902688047273),(1454,7382769755),(1455,58830785093723),(1456,1153058407294894249),(1457,240189082413691909750369861636),(1458,7248552027),(1459,130857454854215),(1460,696349),(1461,1387190602873348146),(1462,7248552013),(1463,140754200305848),(1464,119860995301469),(1465,122060086567113),(1466,812187196989004174504354979865),(1467,6510043167),(1468,6510010399),(1469,170427993702447),(1471,6509994013),(1473,6107414559),(1474,1080992566852051016),(1475,29017540363932835590045702),(1476,1040440377856090206),(1477,1153058409979240617),(1478,1116992771199557683),(1480,128655075156022),(1481,175925820317744),(1483,128657491075162),(1484,93700606295058735390244902),(1485,88521290481813),(1486,170980971003954),(1487,126458065084500),(1488,1531274456545771597),(1491,1878054926186668085),(1492,128655343591482),(1495,1153058409308397769),(1496,104575551794423932041486355),(1498,1153058408100192409),(1499,1582216135013560243774555336785924),(1500,12544222869319833788441),(1501,8855491107651666583633),(1502,1657386792661942313),(1503,1612347497383387177),(1506,544982289659494429),(1508,122060287697049),(1509,122060086370457),(1512,140754200363221),(1513,98966449619093),(1515,3568225412492302653364547103683238041672007684),(1516,136903492624407),(1517,175928370487321),(1519,12986944728738130665545),(1520,14351949740946371952644),(1522,1085496718383702214),(1524,12101424440460393652249),(1525,10920801280799883444249),(1526,102266795696182),(1527,13135468926553383272468),(1528,1333094629511577608),(1529,140754200355017),(1530,1603340846676647972),(1531,123709890928812),(1532,193520556802127),(1534,21475344401),(1535,136355146301539),(1536,162730472669201),(1537,990910679572979865),(1538,954852741670437013),(1539,127007083389081),(1540,140754199961753),(1542,1080992568462663776),(1543,237713202851774099552966148102),(1544,7248502869),(1546,130857387499686),(1547,8486511180289757937703),(1548,132507124949193),(1549,1477227411921223688),(1551,1080992565509873716),(1553,128654940856372),(1554,1085496718383702182),(1555,231451157504041),(1557,123160000020576),(1558,53332018683957),(1559,195719982325801),(1560,6912958543),(1561,123709957791897),(1563,1958079),(1564,1585320400450560032),(1565,1117021365884354671),(1566,162731278016519),(1567,14831542325),(1568,25234964487),(1569,1071983718196240559),(1571,104465886945433),(1572,77379554481080115716653208),(1573,483373),(1574,1585320401457225760),(1575,9777116656828877504516),(1576,6369374840931900075437192479227932),(1577,1153058409308135593),(1578,1080992568865931446),(1579,7248502861),(1580,1053954476615459010),(1582,128106796474565),(1584,6653437517734106673990363271995417),(1585,23891632164),(1586,753741),(1587,7584047183),(1590,1657386792661655593),(1591,66527030706212),(1593,990910679573160136),(1594,1612349146650714147),(1595,11806425167262480932889),(1596,1121523865665069209),(1597,7583785005),(1598,6510043165),(1600,7584178238),(1602,162739801882641),(1604,7583785007),(1605,202317723713553),(1606,1053934679365500968),(1607,1541591888941272553707278082113540),(1608,14315105791298295660616),(1609,196825936879654),(1610,11806326067176870559748),(1611,32341901949979622751223849),(1612,1261060124546637832),(1613,112163609436357),(1614,75264229467177692486492308),(1615,12101446958458664722457),(1616,1040435979876753583),(1617,794655),(1618,990909029500231833),(1619,1927017100693637863179502787624964),(1620,1387163115082653732),(1621,136904097571014),(1622,1468216364308684869),(1623,231454445838377),(1624,1121500773102297254),(1625,1661890392088027209),(1626,1071983718397452454),(1627,1121513418693992617),(1628,2287666510258040602660),(1629,959370087072440473),(1630,1414164371814653994),(1631,123709823819924),(1632,1724175665335251888982071854546948),(1635,745501),(1638,1013427025690697876),(1639,1751954682080706564),(1640,7822248249101095469207),(1641,544994935116832809),(1642,1261090910939324436),(1643,117111143178393),(1644,132506923622601),(1646,1121528811856789657),(1647,7248240693),(1648,123157785346140),(1649,7140240110045289810226628444880928),(1650,855784546662473897),(1651,106663500783767),(1652,7583998029),(1653,696397),(1654,1657386792527847503),(1655,972894630654935093),(1656,594281345077744705445953872008),(1657,884795),(1659,6510256205),(1660,195718237560873),(1661,4161003543),(1662,1810492),(1663,831994842449487004186045874184),(1665,8518822506917237719004021730099204),(1666,1826875),(1667,1121523315305283753),(1668,6510305335),(1669,175926021627952),(1671,7181443163),(1672,1121528811856781465),(1673,120960574726297),(1674,1252030385236402197),(1675,83419017873729301931819029),(1676,1040440927007817886),(1677,1040435979809628329),(1678,6107603004),(1679,93700015981226280990015547),(1680,1860020734655774742),(1683,1076489519061254295),(1686,130857387450534),(1687,12483739711),(1688,1153058408100077721),(1690,127007083389097),(1693,131956832108628),(1697,1035947767908507733),(1698,116560715694164),(1700,1947341606001797800579367948124164),(1702,66527634685988),(1703,1008922877246545978),(1704,8855491099960051826794),(1705,1080966177231274096),(1706,50516343191843109119649738976372449305),(1709,128108004450501),(1711,102265185853589),(1713,131956831895610),(1714,72846340826355751168843929),(1715,1827007),(1716,1080992567657939028),(1717,126456320278620),(1718,75264118773200801609875653),(1719,1121509569195131033),(1720,136903492730949),(1721,1121520016971964612),(1722,128657894572218),(1723,18791727109),(1724,131953879056476),(1725,16108044348),(1726,846776247090618516),(1727,1441203012076175389),(1728,131957099290677),(1731,131953878499436),(1733,918837140468826260),(1734,16108044380),(1735,16107651164),(1737,9187559535777724948661),(1738,113262516879511),(1740,131957100691567),(1741,15704997980),(1742,126455917600820),(1744,11806970172644703535210),(1748,12483723325),(1750,93700237531316250761035872),(1752,9187307311656254398567),(1753,136902687924377),(1755,11364230279586041364582),(1756,954865387798429759),(1757,878301993499820183),(1758,1657386792662163497),(1760,3800443657084633423922),(1761,1053965470321664096),(1764,88521156264087),(1766,25691850621316092909371396),(1767,1153058409375260853),(1768,9445854489604351402137),(1770,1121528813467279513),(1772,21475328017),(1773,1080992567657136190),(1774,119988322814695694584037380),(1775,240183339241285489165988839428),(1777,1121515067961434281),(1778,9187406390848056967318),(1780,136904768397465),(1781,100067638476854),(1782,128658296979550),(1783,972831401286492213),(1784,128657894572092),(1785,113261980008599),(1786,128654940938292),(1787,136905372278937),(1788,579387977797812130688010534940),(1789,131956831862838),(1790,131957100691511),(1791,175926021685279),(1793,128655075156031),(1794,1121499123834806441),(1796,1080992567657357396),(1798,13135135732752416677924),(1799,1080995317913600191),(1800,1121523315909574863),(1801,594271671346753880898440675381),(1803,127558852796623),(1804,8892375605648972603550),(1806,1121523314298626201),(1810,1153058408100339881),(1811,1121513418693976233),(1812,8781690621113876734121),(1813,136355146301549),(1815,15385665550039678566474),(1817,128657088217148),(1818,116560715677780),(1819,1121525515335098537),(1820,199019188805706),(1821,544982289659535380),(1822,1080987070099832890),(1823,1116994974249844844),(1825,999917878357901465),(1826,131956025909338),(1827,136904701305001),(1829,107605761522897506160517156),(1830,5050889508110016689906998893011093),(1831,1004402782663532693),(1833,119858982142042)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2473765 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21841c68a8501d5 0xe36000826d07ba 0x29d41d3c0991ae5 0x11c6001800c8873) (w 0x10e42b3847594de 0x130c2ef809910c2 0x377a2aec00104da 0x21ac44f861b154e)) (q (w 0xe341d0869b0ea6 0x17e42ae8b911c06 0x10e43c2814b1362 0x177c430800104da) (w 0x227c30d8b62871b 0x4fc1d0869b10d6 0x52c4d885f91c06 0x21842ef84390f0a))) (q (q (w 0xe342448525048a 0x251a09fc00104da 0x916261830d060e 0x21b426180e5128d) (w 0x32292c00110c2 0x46c377875317b6 0x170c061819d008e 0x27cc063813f0a4a)) (q (w 0x1e141c6886d0952 0x177c13684c30872 0x4fe1ee800110c2 0x14c428480c10185) (w 0x27cc02a878502be 0xc1c52389fb0d46 0x4fc5cb83dd10c2 0x251c2aa86dc8183)))) (q (q (q (w 0x4fc5cb83dd0002 0x35ba0afc0c11bea 0x154095845d0306 0x2f241868101129a) (w 0xf74430815f1bee 0xc1c0468a5082bf 0x27340ce896b1bea 0x132436e80c30f0a)) (q (w 0x4fc5cb84c309a2 0x37d409f80f8871b 0x294a07cc38d0182 0x312221cccab072a) (w 0x117603884770876 0x1d415182350e61 0x94c3778112846b 0x1f41b18191018e))) (q (q (w 0x14ac3cd8b4300ee 0x29ac13482350286 0x27cc00980470d16 0xbcc297854305ea) (w 0x19fc5c580f10212 0x11741de89d30872 0x30c07c87850d46 0x44d885f910c2)) (q (w 0xf740af813f0296 0x3061c680c11bea 0x3045e489b31299 0xf74000838d02be) (w 0x7246fb89f28183 0x2e445a08861160e 0x3e61a280010182 0x1c5c4c783df07e5))))) (q (q (q (q (w 0x12a439b89f3018e 0x162436e883f10da 0x218407c839b0752 0x3045c883dd1682) (w 0x3e60a5800109a2 0x1a8c0a1cd090f09 0x134407c8df50e66 0x2e4409f8b9710c2)) (q (w 0x1dc44ce40f98182 0xadc15c878b0d56 0x21ac44f86cb092a 0x17942fd83a91b82) (w 0x1b74240850b0a1a 0x4fc5cb89b10bf2 0x11c0608b910296 0x57e07c80c313e6))) (q (q (w 0x18646fc853901ed 0x17942fd881d0c36 0x52c09f8b970bf2 0x2bfa11ac0c11722) (w 0x1e144b489d31c9e 0x14142848b430912 0x223411a42a38002 0x30407c815f0546)) (q (w 0x27ec1ee813f172e 0x13240a1415f90c2 0x2e4409f8b9702be 0xa8c54741438182) (w 0x45a0807f0dba 0x2e446fa83450186 0x1b74151869280ff 0x37d41a2807f0902)))) (q (q (q (w 0x2e5c06080f90286 0x1caa03fc3dd027e 0xd242f3867906da 0x1f8c34987bd12c2) (w 0x26c433887e50fd6 0x1fc715814b1682 0xe1a060c6630002 0xd8c0c8869d1aaa)) (q (w 0x259c10083210e4e 0x17e44308633113e 0x1fb451787e51362 0x144c2f387ef0d82) (w 0x2d0433987eb0f7a 0x52c000807f1c56 0x170c06185e501f3 0x9641a483451bea))) (q (q (w 0xc1465d413f8d26 0x52c58d80f88287 0x114429c879a82bf 0xefc2cc859504f2) (w 0x30c0af852f096a 0xd143de8df50286 0x1fac19882590692 0x120436e866b0d26)) (q (w 0x3045c8813f172e 0x38ac0a58b410bf2 0x29b2060c00100fe 0x3e42f8819702a6) (w 0x184c34e85fb06c6 0x218431985130d32 0x179c3f68a2f1362 0x2d040a587eb0f7a)))))) (q (q (q (q (q (w 0x19ac3f786c11bb2 0x1fc715868d0002 0x1a741b1879a827f 0x17e428884eb089a) (w 0x2d042898a4d02bf 0x1fac3de80c10296 0x403f8e2b0cd6 0x206c6ff821a832f)) (q (w 0x144c64a8a8706b6 0x1fac3de85e71362 0x1b046ec8b410296 0x38ac000866b0fde) (w 0x1a340cb8ba900fe 0x2a9c6fc40c18182 0x2a741b68b7b10e2 0x2d042fc8e030a26))) (q (q (w 0x1fac3de86630296 0x1fbc36087e312c2 0x38ac0008b910ce2 0xd8c6ff419780fe) (w 0x4fc6ec8c0f0437 0x1b043c287430186 0x2c440cb85e70fde 0x144c0af8b970d1a)) (q (w 0x2d0433487eb0f7a 0x1fc715814b0002 0x131407c80c282bf 0x146c6f885e50bf6) (w 0x304346815f0a9a 0x30c61987848183 0x1a7407c852f16c6 0x1e6c03b83630506)))) (q (q (q (w 0x30434982590692 0x17e428981971622 0x1fac3de85e71362 0x52c03f8e2b0cd2) (w 0x1652060c0011682 0x30a0afc59904f2 0x12fc6f68bc9027e 0x2e5c3c28c0f0a7a)) (q (w 0x1a4c36e85110a36 0x1e6c02b834916d2 0x1ef428985e70bf2 0x2c440008b410fd6) (w 0x21c407c413f8296 0xd8c2fd814b0742 0x1a3424a40f9827e 0x135c36e83830752))) (q (q (w 0x2e5c3c280f90186 0x1a746fa85390a6a 0x1dc1b18b2b04a6 0x1ef436085e7027e) (w 0x1fac3f78a231396 0x2d044d886690fca 0x403f8e2b0296 0x15144b2407f8182)) (q (w 0x3e62a18b728183 0x1e6a057cb2b015d 0x17e428b8ca31602 0xf209fc14b1622) (w 0x14445cb811106b6 0xb5a01ec3490d26 0x2cac34d83870c0e 0xf433c818706c6))))) (q (q (q (q (w 0x52c0008b410bbe 0x1b043f587bd0fca 0x1e1423c86690fde 0x1fc0c28861027e) (w 0xfbc6638186807b 0xf40668679172e 0x19a43f287eb0f7a 0x199c0a580011682)) (q (w 0x3361878572807b 0x14c46fa8a6f1bd9 0x21842dd878512d6 0x4245826d172e) (w 0x61401e8e2b099a 0xb14318411180fe 0x1a0c32e8653043e 0x44435184790caa))) (q (q (w 0x16ec00085df099a 0x614430803d1c56 0x28b2088c10d00fe 0x218403f818509b2) (w 0x37209fc03d1c56 0x328c28b879b14de 0x42fc844d1bda 0x218401e8e2b0b76)) (q (w 0x3760a5807f030a 0x1e120c3ccb708e9 0xf471584d901ba 0xd6206ec07f030a) (w 0x1a2400382b512c6 0x3742988b971722 0x1b7409f86a30f0a 0xf471588610222)))) (q (q (q (w 0x3742988b97030e 0x136409f86a30f0a 0x38ac2dd81110dba 0x1fc0c28861007a) (w 0x21842dd8a62800f 0x30c03f818509ca 0x37601e8e2b000e 0x37d40d28db313e5)) (q (w 0x6144d8835f01ba 0x179444f886b00fe 0xf471580070186 0x3746888b9081bb) (w 0xf471580070186 0x1e430807f030a 0x1a8c2de84dd01c9 0x13741868bb50d02))) (q (q (w 0x30e4ac88d880ff 0x1fc0038df70d76 0xc4c4ac880680ff 0x1c03f8cdd021a) (w 0x16ec26c868080ff 0x328c058835481bb 0x46c1e18a9b0afe 0x1bb43b687b90232)) (q (w 0x1a8c47a819d035e 0x256446c84c30cfe 0x23bc02388151106 0x2c647b88f901ba) (w 0x2564058811d11b1 0x281a058c8af118a 0x1fc00380b10b7a 0x1c18880c28163))))))) (q (q (q (q (q (q (w 0x35c42c540c38162 0x1ee43af40dd946a 0x15e4088c0dd01cb 0x30c18b834111ee) (w 0x23e403f80070162 0x30e3428c1e8163 0x239a09fc6bd11d1 0x12241cd86871152)) (q (w 0x35448e418591b6 0x142c1ce4187916e 0x87e1478d94832f 0x4a411ac6bd0151) (w 0x1a1c64088e68507 0xa0c147cb3b1156 0x2362151cc790252 0xa3c09442c592b6))) (q (q (w 0xa3e15185c71092 0xb5e054874f027d 0x256c094428f851e 0xa8c14785b7161e) (w 0xa8e5008440851f 0x171c15181f51bf5 0xa0c1478de90626 0xa8e343892c83eb)) (q (w 0x29dc2858a9f1902 0x1a1c6ed42f38d12 0x4a417988f106be 0x7d60fa88490506) (w 0x335c2b08529072d 0x1ccc6f481f51806 0x15c20fac4c9051e 0x13243c789851b92)))) (q (q (q (w 0xdcc0fb868a8507 0x8ec4eb829083ef 0x16742d082ab03ee 0xf6c0098de50b6e) (w 0x14bc2a185450966 0x32fc1d3808f0506 0x1cc2948435087a 0x7de0fa8c5d072a)) (q (w 0x1684047823701dd 0x177211dcbf707ae 0x3154317801704fa 0x75400e82030446) (w 0x8ec2e383db0656 0x296404b809506ea 0x645fb867700a6 0x1064264878f130a))) (q (q (w 0xf5200bcd730a52 0x190c38481ef03d6 0x23c1b780ee812b 0xf5c2d080130476) (w 0x30404a85c70d9a 0x26145fb8019002e 0x15942548d730946 0x7d4029867703ee)) (q (w 0x363a00bc4c90f1e 0x23c52c8375046e 0x26141db80190952 0x148c2b0852917ee) (w 0x29bc3c781f50a0a 0x1f1200cc4c90fc2 0xb5404784350ffe 0x642448cbf076e))))) (q (q (q (q (w 0x5c34087e107b2 0x25a465f40198992 0x284405440958912 0x29bc6fe8dfa812f) (w 0x141404b86870992 0x5c5378019012a 0x41a00bc4c903ea 0x7540e880750762)) (q (w 0x7bc67282810446 0x328410f85ac8033 0x29bc00c85c703f6 0x4c65f89b7060e) (w 0x150c2a285610aca 0x14c00b8aff0972 0x5e264878f03ea 0x26dc6dd83b70951))) (q (q (w 0x132457f84b90a8a 0xb5424f80ee8033 0xf5c2d084a9011e 0x2fdc2e3801918ba) (w 0x8fc52383110a52 0x132400b8bd10cfe 0x337c09f401783ea 0x251c2db8316812b)) (q (w 0x19fc5e8801703ea 0xab443a40ef8992 0x23a209fc1c9059e 0x1ed439d813f030a) (w 0x323446a413f8b96 0xc7c3438861027e 0x1c421a8c48827f 0x7d407783b518ba)))) (q (q (q (w 0x3272077c4c917a2 0x17bc04a41858992 0x122209ec505027a 0xdbc054813d13fa) (w 0x10dc00984b30602 0x171c5cd83d90b42 0x614077830b0182 0x19fc5e8801703ea)) (q (w 0x1e8c56240ef8992 0x28742e3406780ce 0x2f4433f830b05ea 0x3bc57f84c90972) (w 0x644db8948827b 0x2bfc25c8545027a 0x3be0fa84c901de 0xcbc43080950151))) (q (q (w 0x310c06f86271c1e 0xe0204acbd30b8e 0xccc1ad82cd148a 0x2c3c0548293055e) (w 0x16dc4d581ef0446 0x31c0298677012a 0x25043438d52812b 0x2c3c1a28ab312b6)) (q (w 0x25434087dd0616 0x26dc1db801d03b2 0x1c403781630026 0x12e403385430a8a) (w 0x122407784c915fe 0x760fa8017197e 0xbf4180867710f1 0x4fa033c543083e)))))) (q (q (q (q (q (w 0x32fc06384890736 0x14bc52e806705ae 0x1a1c4734067930a 0x274c03380ee80df) (w 0xedc03887a3152a 0xe5465f81f5002e 0x2712033c489003a 0x34640338a7d1c6e)) (q (w 0x26144e98a5d0a5e 0xedc03887a3152a 0x122465f801d072a 0x7600b81f50992) (w 0x32ac3ca8c9b0951 0x1584294852b130a 0x132400b80ef003a 0x22ac34d401d83ea))) (q (q (w 0x238c68488e080cf 0x171c32586a30132 0x130c4a386810cfe 0x299a038c8d9062e) (w 0x136404ac6810b76 0x2364472831700e2 0x2364266809480e3 0x118204ac8e5062e)) (q (w 0x1a0433f85c70d46 0x3424471409984da 0x70404c84c901bf 0x237402383a908ce) (w 0x79418b88ad012a 0x237c46188d911ca 0x1c6038826d11c2 0x237c04ac50b14ed)))) (q (q (q (w 0x26400e80de8133 0x37a04cc35d0c66 0x236404c88e91332 0x11c204cc31700e2) (w 0x26447080c31332 0x13fa038c07100ce 0x2dd408d838308d2 0x1adc607876b033a)) (q (w 0x1a745518c990ec2 0x1c5c3b88a2f0d82 0x19cc3f587ed0fde 0x185460c88dd008e) (w 0x212c4738c1f0c2e 0x164c461887f1022 0x22b4342860711d6 0x1c447080671156))) (q (q (w 0x1c44f188ea8133 0x65c4f088de8187 0x2044425847b11ba 0x101c27d40df90fe) (w 0x259c35781350a1e 0x78436889510dfa 0xba417686630572 0x14bc47180df01e2)) (q (w 0xfbc50a88710486 0x296c64a80f71a12 0x272c39786c11156 0x30c33587e50fde) (w 0x21fc408884b0132 0x23ac45688d91186 0x3cc301409980e2 0x2c44438824305da))))) (q (q (q (q (w 0x22ac0338bbf005a 0x1f443de89610d82 0x1f943f587e30fde 0x21fc408884b0cd6) (w 0x239446c81e5115a 0x230c03888eb0132 0xbd432285a8805b 0x1c64cf83d30806)) (q (w 0x232204ccab31281 0x30e1f786d70ec2 0xaa206fc5b91505 0x4144e640ef8662) (w 0x2fc23889cd0d0a 0x132426189cd04da 0x130c34289cc817f 0x33cc054413d8992))) (q (q (w 0x178c4e6813f8d12 0x2fc1dd813d0772 0x1a3c05fc4c30992 0x4f626489370bde) (w 0x2be443788350299 0x1a3c12c81930a62 0x272c3cf85f30d26 0x209a0a6c481092a)) (q (w 0x22d42e288cb0abe 0x31c077414d829a 0x2ee424b869311ba 0x22cc57587a10f12) (w 0x4f2077c5fd121e 0xea4492416383fa 0x4f4077814d02c6 0x133426884c9017e)))) (q (q (q (w 0x130c4a540ef8986 0x2182077c0ef0992 0x219209ec68f0d0a 0x4f4077414d8752) (w 0x114c0d2413d817e 0x219c44d882d11ee 0x6161838db082c7 0x24da0c9c5b51b31)) (q (w 0x238a0ecc92f16ca 0x18240ec41e192b6 0x7f449a41d990c2 0x7660ec8941125a) (w 0x1b620f5c3ef1bf1 0x18240fbc861003a 0x1b2a101c1d90326 0xac288850f0186))) (q (q (w 0x228c41a886f0d1e 0x2184101892f0c2e 0x64e0ec819303ee 0x4fe0c98861027d) (w 0x64e49786091259 0x38220ecc7590151 0x314c60f86ff17a2 0x15343548d99027e)) (q (w 0x1e945dd8b2683ef 0x31dc3ab8bf3017e 0x307c33d8dcf0a02 0x1aa40fb88d312b6) (w 0x15343048d99027e 0x1a245a641f78ef6 0x17d42878691125a 0x20c40f585208407)))))))) (q (q (q (q (q (q (q (w 0xd246bd41eb913e 0x87c3c881ea843f 0x122c30786110406 0x7ae6c6860903ee) (w 0x2a2101ca8f183d 0x142c49686891b02 0x38243048c1f0406 0x6ec4a8420383d6)) (q (w 0xce14f87530066 0x3cc4968ac10019 0x1e446fc400d8a72 0x2da4674859f001a) (w 0x23e428080330e82 0x20c4435860f0c22 0x1dec0f58e09113e 0x1324537400d8c12))) (q (q (w 0x7dc49a8203001a 0x2b0a006c13f0c12 0x3446980338992 0x36640fb89350406) (w 0x29c606400d8c12 0x341c0ddc00d09c6 0x7ae00683151b32 0x7de09f8a63183d)) (q (w 0x354434485550325 0x340dd81f70582 0x7da0ddc60903d6 0x6ec70484dd12b6) (w 0xd1404c400d801a 0xa5c00e4099801a 0x307c261867b0d52 0x4a46cc813f0132)))) (q (q (q (w 0x391c09e4099801a 0x4f66cc813f14de 0x1ecc3b98b6707d1 0x181c46a80470b16) (w 0x25042bc8861027e 0x96c5c283a9117e 0x382400681291b32 0x116c53d413f8132)) (q (w 0x2fc2408c0d0cca 0xc4468381930992 0x2e141d4813f1346 0x38240948d9904b6) (w 0x15e409e82c10132 0x64a094c00d1282 0xd1448586891a3a 0x228c41a886f1b9a))) (q (q (w 0x3445f8129183e 0x2bb2006c0991c12 0x1afc2544099934e 0x4f618684ba8253) (w 0x2fa459480c71579 0x28bc3b987a50236 0x4fe023819d08d6 0x274a0c9c6870151)) (q (w 0x12245a1811f823e 0x7ae09f87188377 0x1a3a0fbc2e51255 0x9b417285ef1a86) (w 0x223436542039a76 0x142c6328b110dae 0x24f401585390a6e 0x21bc41a88a3125e))))) (q (q (q (q (w 0x80e69d826d0406 0x2a434c86870019 0x96a101c2030fb2 0x1a62101c2031c3a) (w 0x182c117421f801a 0x2c1c788910bb2 0x15e436986cf0e46 0x8be15d86c28447)) (q (w 0x225211dc4930b21 0x1d2441e88010af6 0x6cc250423f855e 0x8fc37d8721026e) (w 0x1e403b80570e5a 0x6ce157874919be 0x6cc067858505a1 0x142c66f8a3d0e92))) (q (q (w 0xabc24782af0676 0x6ce58b8a3d0676 0x8fe66f86850079 0x6cc4478c3f197d) (w 0x8fc44989bb112e 0x13cc3a4423f8676 0x121c390823084b7 0x1d24342889309e6)) (q (w 0x1a4c559803d0b0a 0x20f4400872d19be 0x31c02c82d10386 0x28f419d82af047e) (w 0x14145b58b42847f 0x28f419d82af151e 0x223c11f88a704fb 0x2a3445f41b38366)))) (q (q (q (w 0xcec13e895b124a 0x25b211fc2af147a 0xcec1e089291baa 0x2a3468e8685147a) (w 0xcec157848b185a 0x11f44e64283947a 0x194c15386a30ef2 0x1cc0dc842f04fe)) (q (w 0x2f942ee8685039e 0xc7c2d7861f184a 0x9fe5b584a68373 0x9b42bb825b1239) (w 0xa0c0dc827d1242 0x29e4116823f000e 0xd6c54785df197a 0x6e639682af12b2))) (q (q (w 0x21e211fc685000d 0x20e44a9425b9c2e 0x92465e427d90e6 0xa3e51e89908507) (w 0x4dc04181730505 0xabc5598231017a 0x1c8c35986fd0e5a 0x10b40d980270da6)) (q (w 0x337c12b833b0d26 0x16143a484f3051e 0x32f453c81ab0292 0xa3c39682af06b6) (w 0x2f666f833b0d26 0x32209bc9b50ce5 0x38454440c9898e 0x1d45fb8a268293)))))) (q (q (q (q (q (w 0xd242fc86d282e7 0x1b4a118c6930d1e 0x8c611885110a1e 0xf1a141cce30ab1) (w 0x31d40ef8a5f089e 0x16b469382fc851f 0x16c42f788a28523 0x19bc3f5877112ee)) (q (w 0x2ce445142978b12 0x223c5a4888b0b62 0x28bc08d887701ce 0x1fb451a89cb0fa2) (w 0x29433787e50fd6 0xa5c063809f0142 0x12043428892852f 0x28846ec42a78932))) (q (q (w 0x349a155c3310cd6 0xa5c16f42bb8212 0x321460081bd0556 0x81433587eb0e2e) (w 0x223c1d482a6852f 0x1bd408d887701ce 0x2843b687751396 0x46a153c0c7013e)) (q (w 0x21dc31d82d1937a 0x223c2d686bb0c0e 0xfac1d48589077e 0x29406382a712ee) (w 0x222c051809f0142 0x16bc2a988a2854f 0xa9c16f42d58662 0x81460082d5037a)))) (q (q (q (w 0x229c2da85af1146 0x181c64542a7852e 0x1f3c1f583bf0b5a 0xa9c38c8a690ee6) (w 0x16bc451809f014a 0xa5c45385b51116 0x29a43e78336854f 0x29415381db0426)) (q (w 0x16bc45180a3013e 0x221a153c297114e 0x1f3c19c42d58d0e 0x8141538c8514d2) (w 0xa5c45385af1146 0x84c39c8c8a852f 0x1d4c3aa8a690fa2 0xa9e14b80a3013e))) (q (q (w 0x1774218841917c9 0x3092179c61f0d0a 0x27c10742f5852e 0xb52107c1c90146) (w 0x76c10787130366 0x30920d9c87f05ea 0x32bc3e7420f83b6 0x21fc0d988a30bde)) (q (w 0x6cc45185ef0c82 0xb520d9c0a3014a 0x228c1538dd9066a 0x1a2444942a79332) (w 0x228c35e81fd110e 0x6cc15388970682 0x1c5c10782128367 0x27c14b866b0fd6))))) (q (q (q (q (w 0x83e05181b3114e 0x1f4410783371145 0x28c052866b0fd6 0xb7a0d9c1b3114e) (w 0xcc46ec420f8556 0x220c1af8bfc852f 0x21dc14b82d9060a 0x1fbc51786c10236)) (q (w 0x27c05086690fda 0x21da107c20f018e 0x220a14bc66d1466 0x32cc31f42a786be) (w 0x222c44788a3001a 0xc4c3fa80e7023a 0x1dc6fc80a3014a 0x1ec02d807900ae))) (q (q (w 0x6cc10788a700b2 0x2942f0863c85ab 0x28416842f58146 0xb5443b80c7013e) (w 0x18cc00682f485a3 0x1e402b80771bf2 0xb5602c807b00b6 0xb5616a83411145)) (q (w 0x83c45381b305a2 0x1d543e882d485a3 0xb4416f83311bb2 0x83e0d9820f114e) (w 0x15c03b897d1bf1 0x16403d805b00f2 0x83e0d9820f10fe 0x30043898a3518c5)))) (q (q (q (w 0x1e402b80771bf2 0x6f402c807b00b6 0x128a0d9c1b3041e 0x29a4642420f875e) (w 0xb041a28dd90ea6 0x1e9c43b42d1840a 0xb7407880c70226 0x79444183071336)) (q (w 0x300410981bd03b6 0x2264051809f0142 0x1ec02b805b0366 0x21fc03b807900b2) (w 0xb443a98a690dde 0x1a240ac801a8227 0x62454a8285065e 0x32c450981b703fe))) (q (q (w 0xa9c00dcac90552 0xcc419a8357110e 0x8140898dd917fa 0x44e168887f0366) (w 0x37620acc3570b35 0x60c0ae4189868a 0x57626e8bcb1612 0xb7c18280c7052d)) (q (w 0x30040de80a105b2 0x229c10981e51106 0x2264051809f0226 0x1ec02b805b0366) (w 0xaac03b807900b2 0x44c45382d110fe 0x44e08988a7134a 0x39c21181d51999))))))) (q (q (q (q (q (q (w 0x6ce51f81188307 0x46c06382ab05b5 0x28433987ed145e 0x44c43d8303013e) (w 0x5641c3409f90ee 0x28c05087ef0d82 0x62204fc09f0cda 0x21fc33687ef0d82)) (q (w 0x286c5fe409f813e 0x27e04f888306be 0x223c0a486ff10fd 0x229c089887b0986) (w 0x223a051c54d013e 0x1cd4282851504fe 0x6241a287530d26 0x2724441887f055a))) (q (q (w 0x229c2db80a314fa 0x28e089887b013e 0x13244e48a8f10fd 0x21ec2db80a3112e) (w 0x9fe04f88a70226 0x1a240788d2f10a9 0x9fc2858893146e 0x16dc4e4887f0142)) (q (w 0x225c2648a7d1106 0x229c089887b0146 0x1a1c44f40a1813e 0x25640c489630bc6) (w 0x28444782871146 0x2724441887f055a 0x28c44b84c914fa 0x21ec04f88a70b6e)))) (q (q (q (w 0xff457340a18226 0x16c08980a50a0e 0x228a051c3a900b2 0x2dbc44b40a585ca) (w 0x223c13688930146 0x21ec5b08a051116 0x27c45380a10226 0x226435180a484ff)) (q (w 0x1ec02b805b0142 0x229c03b807900b2 0x21ea02bc27f013e 0x27c453811316b6) (w 0x164051888a80b3 0x229c447826d1126 0x15c44b80a1013e 0x44c43d80570de2))) (q (q (w 0x2d0a02bc09f114e 0x2a34063888f19fa 0x6243a98735059a 0xab418a8877068a) (w 0xc4443f830b1106 0x21ec04f88a700ae 0x313c02640578226 0x257a026c0570046)) (q (w 0x2e8202ccb0f1c4e 0xadc6ee405b8a3a 0x1e65f8884680ef 0x21cc01c803b1359) (w 0x14c4344885e80f7 0x27e56a86990152 0x2fc42780d114dd 0x2844177852f10be))))) (q (q (q (q (w 0x1a1c42987d90eb2 0xe401b87c10e8a 0x184c4358a5f0b26 0x21bc3518863013e) (w 0xe401d884b05ca 0x211c2b3884e813f 0x2a3c5f88acd017e 0x297c3e0871b0e8a)) (q (w 0x1a8c01c80350076 0xb94437409f813e 0x6ca04fc07b013e 0x28601a8037033a) (w 0x1e1c1838a050e79 0x29601b8aee8147 0x215a068c7450072 0x13340de885b1316))) (q (q (w 0xc1c52380a3140a 0x27c2c980d1109e 0x179c3dc8a350f82 0x216a051c07b1096) (w 0x215c068ca051836 0x212c05188370622 0x1ec04f80350076 0x28e2f387bf0ee6)) (q (w 0x27c01a803b01a1 0xc2c05540d180f6 0x2d8406888568157 0x1dcc03d809f0156) (w 0x179c3e087450f7e 0x1c6c05180790146 0xe401a85e70f82 0x348438840798aee)))) (q (q (q (w 0x29bc4278aed06be 0xd401b895b1096 0x2564425407b8072 0x27e03c88671586) (w 0x216c1d4809907d1 0x212c2da801710ae 0x27c423895b00f6 0x1a8c264886f0bde)) (q (w 0x219c01c80350076 0x18cc354801780f2 0x5c370886280f7 0x2564342814a802f) (w 0xd04425801710be 0x1ec437807910ce 0x1ee2db8dd0802f 0xab403d8069108d))) (q (q (w 0x13443c3884f1096 0xe401a80371092 0x1a603c8867002e 0x213c42d82ad0dd5) (w 0x16dc723884b17a2 0xe401a803718a6 0x210c03c8867002e 0x7ac431407b80d2)) (q (w 0x292c437801d15da 0x215c01c80350986 0x1e4433801717e6 0x1a4421807b108e) (w 0x218c4cc886e8133 0x1bd438d8a9915da 0x216c1d483e90eea 0x210c03d88470132)))))) (q (q (q (q (q (w 0x5c5f9885700d2 0xe401a80370076 0x3fa00bc07910ce 0x1a62dc83d3099e) (w 0x1ee01a803b1835 0xe43f189610149 0xbdc4f284bc8133 0x2bb41ec886f0c46)) (q (w 0xd5c1b783710026 0x1e44338039006a 0x347421680c4813f 0xdfc34e86910d26) (w 0x4640698a9906fa 0x27c2cd8843022e 0x20403e80370ff2 0x93c3f68a2f10b6))) (q (q (w 0x1fac38b82110426 0x26442780350072 0x306c42b407d80ae 0x21bc34d86071832) (w 0x216c01d8aed06b6 0x1c5c3b8807910ce 0x214c01a80390fd6 0xdc3a3407d80fa)) (q (w 0x30f44254081806a 0x19ac3f5871700fa 0x220203ec01710e6 0x5c620409f8c46) (w 0x1a403d88568147 0x1e443387eb0ee2 0x28c03e884710b6 0x26604c866c8147)))) (q (q (q (w 0x383a052c01710e6 0x32d414885430c46 0x1ec42b83d312ae 0xc0c4ea8d1b0212) (w 0x212c052884f03e6 0x1fb43b88a2f0102 0x28433688630fd6 0x1f442380a31086)) (q (w 0x21cc03c886710b6 0x34d4433407b802e 0x20cc352407d80f2 0x12cc25881610026) (w 0xfac23283d90212 0x19cc43187eb0ee2 0xec08088430142 0x215c03c8867006a))) (q (q (w 0x20600b887300fa 0x31c03d84bf19dd 0x218c1f481170736 0xd401b803b0142) (w 0x1fb451787eb0ee2 0x21cc03e88570cd6 0xc24501407d802e 0x2754425807d1086)) (q (w 0x20603c88670102 0xd5c051c9e905ed 0x1f442589d51a36 0x1ec0408a2b1086) (w 0x1f4a03ec07910ce 0x30f4108884b037a 0xd433587eb0e2e 0x1ec00b88730072))))) (q (q (q (q (w 0x20603e8039908e 0x21cc04080a11085 0x2e240094081802e 0xf4c59b80f90a5e) (w 0x12fc060807910ce 0x2c141f4407980f6 0x19cc06387eb0ee2 0x210c03c88571462)) (q (w 0x20443184bf0072 0xdc01d807d108e 0x1ec00b8873006a 0xde4f182ec806b) (w 0x21cc01a8099109d 0x150c3664017802e 0xcb412585d2806b 0x2dc391874916aa))) (q (q (w 0x114407a80870176 0xd945608b7b06da 0x1cb415a895d10ba 0x49a01cc057002e) (w 0x243201dc0db19ce 0x134c2cb4079971a 0x10cc0e7407b97ee 0x4347407d8bba)) (q (w 0x206246868e8003 0x266472816311a1 0x259a050c0570d95 0x15c36740a580ae) (w 0x18e02b80628157 0x1aca05bc0570da5 0x15c04340bb80ae 0x15c35b4087802e)))) (q (q (q (w 0x5c36b40c5802e 0x15c36d40d180ae 0x15c4a840d3802e 0x5c3554113802e) (w 0x2e00b800a822f 0x3d600b805701e9 0x2eda093c0570a41 0x1ac20a5c057002e)) (q (w 0x5c5f04161802e 0x62602b8ca682c7 0xba04dc0170135 0x17fa017c01700ae) (w 0x5c55641b3802e 0x15c3b041eb80ae 0x5c6674211802e 0x15c00b82528427))) (q (q (w 0x15c00b87c68497 0x15c00b81cc849f 0x15c00b8b62839b 0x5c02b82be84a7) (w 0x15c00b8c0e84ff 0x5c02b8d02850b 0xa5e00b82bc8523 0xa9e00b80571b99)) (q (w 0xb0a155c057191d 0x2f5a15ec057002e 0xd4a15fc01700ae 0x3302161c01700ae) (w 0x5d2166c01700ae 0x65a0bac01700ae 0x180a0cbc01700ae 0xe42168c01700ae))))))))) (q (q (q (q (q (q (q (q (w 0x2b2a16ac01700ae 0x51216dc057002e 0x6920a2c01700ae 0x8020d2c057002e) (w 0x13da100c057002e 0x102216ec057002e 0x30a177c057002e 0x155a061c01700ae)) (q (w 0x2e1a17ac01700ae 0x99217bc01700ae 0x3522132c01700ae 0x15c22a430d80ae) (w 0x15c2b74315802e 0x5c1114321802e 0x15c13e422380ae 0x15e02b823084fb))) (q (q (w 0x28200bc01700ed 0x45c050407781a2 0xac5b480a08463 0xcb667384b68657) (w 0xcde2f685eb0141 0x1a3a048c0911285 0x5540934339800e 0xd4a1aac25506a7)) (q (w 0x3404843598852 0x188c57180128123 0x1d64463435d93ba 0xdf60688c9086e7) (w 0x12aa1c6c08f094d 0x152c6b6438f80e6 0x31c66a89d28723 0x291a1cbcb430912)))) (q (q (q (w 0x2b421cec4d50d46 0x266c50984b9031a 0x39344e9418d896e 0xe9e3b181128743) (w 0x67454c8d150235 0x16c431088848237 0xebe60c8b37133e 0x79a1d8c2dd0141)) (q (w 0x2b1a0f3c0d30e1a 0x24a4497800d0bc6 0x2f440c343b5925a 0x24ba0c3c8250586) (w 0x2a3c47089fb14ee 0x122c264845e877b 0x9fc55843bd877a 0x2c4406843c184a6))) (q (q (w 0x2bac61c83c08787 0x1a3c2fd8cf7033a 0x1a6c30d80d08783 0x19e4195827f1946) (w 0x17ec1e087a10f76 0x24a42bb868f19ee 0x293c50586a31256 0x238441283bd125e)) (q (w 0x133450b43c1951e 0x2a3c47083c11222 0xb94683892a8783 0x2a3c6f488e087ab) (w 0x24bc2de83c1116e 0x2a3c47043bd877a 0x130c1ea892e8783 0xef448e831110a2))))) (q (q (q (q (w 0x1224426852c877b 0xef41e043d58986 0x19ec2de801c877b 0x23821e0c4d51c4a) (w 0xb944958ac312b2 0xf04351892f0bde 0x23ca1e0c92909aa 0x31c2b383db8586)) (q (w 0x141441284c31686 0xf061e0854d077a 0x5b61e0816d11c1 0xe8624483a11685) (w 0x4341de850502da 0x5b61e088e11c4e 0x238449588511c89 0xa0467843df8782))) (q (q (w 0x282c2db8d1b1506 0x389c029816d07be 0x4341e088e10622 0x24bc0f881f682db) (w 0x5b445b89810b7a 0x1a0c18583da82db 0x22dc47080d5017e 0x16f43518dd515ba)) (q (w 0x247441282e5125e 0x7de0b683bd139a 0x16dc53e818711e5 0xef44e68dd50d46) (w 0x24ac50588e102da 0x5b61de80bf03ee 0x5b60b6895b125d 0x5b447080bf1585)))) (q (q (q (w 0x2fe1de81f71256 0xc1c4958db10545 0x61e0778d9282db 0x2a4183816d023a) (w 0x2fc5478a1111c2 0x5b62a6848b139a 0x64a053c0a7125d 0x1a4c49681f7866a)) (q (w 0x504495881d0c26 0x23cc54788e1014e 0x122c2a689cd02da 0x15e406e87cc814f) (w 0x18cc2a6892d076a 0x183c08941418bde 0x1f3c5bb8ac702db 0x128c1cd83ed0ede))) (q (q (w 0x141428c80a51912 0x11c3478c7b18fa 0x20942618569116e 0x11ac2f780bf119a) (w 0x154053891d0152 0x5043438911017e 0x256c5d788e11222 0x18cc172892b0d52)) (q (w 0x506053891d0a9a 0x61630981851ca5 0x24bc1a0892b0546 0x2e5c4ac42818282) (w 0xa044708687076b 0x146428d80768503 0xef650885330a6a 0x20943ec802b1622)))))) (q (q (q (q (q (w 0xd0449582810152 0x2a40018141125e 0x5062a680bf0502 0x23cc1a9826b0445) (w 0x1a3c18381c110fa 0x1ebc3e181af18c6 0x1f3c3e683470692 0x344548ae90aa6)) (q (w 0x6144958999125e 0x24a405f88cd104a 0x15e45cb831f0282 0x1a1c1da88e1125a) (w 0x88e2648a46830b 0x193211ac1850469 0xd440c2848b0446 0x26643518a29017e))) (q (q (w 0x8d449781411252 0xefc29480188447 0xe7447989730742 0x24ac2bb8223123a) (w 0x2a44668a291332 0x24bc1a886a3030a 0x50449480bf046a 0x72415782da8033)) (q (w 0x2094081801911c2 0x61405480bf119a 0xd1c09286908033 0x49616e8386817f) (w 0xb420a0c8250655 0x3440a080610086 0x1f444128699089a 0x19b43f28b690fd6)))) (q (q (q (w 0x3182030c0191262 0x30643478911084e 0x18c303819f0a3a 0x24ac121869b070e) (w 0x2c441b087050ed2 0xa143ce8799052a 0x1dc441280610a76 0x15343f786c10fd6)) (q (w 0x64498866d16d2 0x2a4408c80d880c3 0xba40b182090572 0x1f8c4b08a5b05da) (w 0x1b041c387ed145e 0x24aa08cc66d0fde 0x24441e385991832 0x240d881ad13de))) (q (q (w 0x198405a86d501b2 0x2a442c180191262 0x19b43f587bd0fca 0x2dc30380191262) (w 0x2ec37280a50ece 0x173c1194141904a 0x32641058209036a 0x198c0b18c33116e)) (q (w 0x46447981410cbe 0x1fb451787eb0d1e 0x14bc1c3869b0106 0x2ec37280a10e3a) (w 0x2cac1c1833519d6 0x288c125869d02f2 0xd8c121882516d2 0x24c433687ef0d82))))) (q (q (q (q (w 0x82c11d41198032 0x30cc45b8c99022a 0x1fb45178a3511e6 0x1a740bc852f0d1a) (w 0x4645958383070e 0x1b041b187e5010a 0x64498866d0fde 0x81c33087ac8283)) (q (w 0x5e40a082ed05d2 0x1a741c383830d1a 0x2141b18b2b0232 0x1fbc36087e312c2) (w 0x18400c89310cda 0x22dc5e588f280c3 0x216298852f123a 0x466113825d0451))) (q (q (w 0x31c2c7839b19dd 0x5061a282d31952 0x6161e884730805 0x3320dac0b70e51) (w 0x336027830f01c6 0x6f433589790b21 0x33c06b823081c7 0x35e1fc84a4819f)) (q (w 0x9b20dbc1b703fd 0x13643e540c98192 0x2bf42da856283ff 0x72103c261166e) (w 0x84c2c742098816 0x84e34281048417 0x88e1f7844d0225 0x89e054800d15a9)))) (q (q (q (w 0x115a114c3f715fd 0x62118c47f086a 0x233c04a88a91856 0x25540708149126e) (w 0xf0c19541498916 0x31944148c3107de 0x9b44998019139a 0x25620a4c48b0292)) (q (w 0xab46f782db0b0a 0x524471882906be 0x23d42b3806a8467 0x1ae24584d10466) (w 0x2a2119c48b12d5 0x22e41198689054e 0x20a40a488e300d6 0x36cc5558c1680d7))) (q (q (w 0xb04161814512ea 0x1ac47a835f1052 0xd7c5ce896e828b 0xc44467893311ea) (w 0x9b400c848115f6 0x16ec0a288e301c2 0x370a0a4c48b00d6 0x122c07089330d0e)) (q (w 0xad4054814511c6 0x620a2c8f50292 0xc1c47181498aaa 0x1ac2dd814515f6) (w 0x514205826c828b 0x1aa0a2c06b0916 0x5141f8814505f2 0x5163438dec80d7))))))) (q (q (q (q (q (q (w 0x200a119c687000d 0x1a1c19c42358d0e 0x1ac12ec5150477 0x6429887d90152) (w 0x1ac245840b04da 0x36a40708d8e84c3 0x122c349826d0d12 0xa0668488ee84d7)) (q (w 0x272c3cf80ed0ab1 0x1454298828115ce 0x3b413580a681db 0x3b6130806b0a2a) (w 0x2ce05981470269 0x145419c86871af1 0x1a14113413580d6 0x1ac29880a70d12))) (q (q (w 0x61c342821e814f 0x3b409a8e47014e 0x3bc2e38a6e814f 0x282077c26d0406) (w 0x20d445f81990d2a 0x2bdc2ac8bdf01a2 0x1a74046836706d2 0x2a44af82190a2e)) (q (w 0x14c4077845b16b6 0xc1c053826d0032 0x122c28a81350582 0xa046c0ed00d6) (w 0x1a2407080a90426 0x236046848b04da 0x14c43ec825d0151 0x1ae035808d0032)))) (q (q (q (w 0x2c3a046c3510405 0x29e00c850b151e 0x122c035808d0d12 0x13e403583510816) (w 0x122c06480190406 0x326035835100d6 0x1f7a070c6a31481 0xb2076c48b14ee)) (q (w 0x1a2408280a90e9e 0x384076850b0032 0x3b6035848b0992 0x1a6a077c00712b1) (w 0x2d6440e4105801a 0x236445581050e9a 0x3b603580ed01de 0x1a8c09ac4c91481))) (q (q (w 0x27dc0c9414780d6 0x23946ce88c30eba 0x138c3a6865b04da 0x3b424586a3028e) (w 0x62076c06b11b2 0x33cc0548689012a 0x122c07687df0bde 0x122c4ad87de812b)) (q (w 0x9b40a440ed812a 0x3b404a848b0e9a 0x3b4351813500d6 0x1a8c0fa409580d6) (w 0x254064806b159e 0x84c72380a681db 0x384a053c0950916 0x29dc474413594ee))))) (q (q (q (q (w 0x3b406481350a16 0x642858481014e 0x4d60038cf2814f 0x29c34480a90d0a) (w 0x122c4cc826c814f 0x64a0a3c0a700d6 0x33fc3c080a5067e 0x304468e84270bf6)) (q (w 0x1e2c3b88be90672 0x230c1d48047092a 0x153440888dd115a 0x2e2c31980ed0192) (w 0x29c04a806b0d46 0x51c00c850b0902 0x2540a38148812b 0x68407e812a812b))) (q (q (w 0x34740fb8338814f 0x9b400c80ed8a16 0x3f603589990916 0x41c15481651809) (w 0x35ec4ae833117da 0x384434283d7001a 0x28dc29e80a9096a 0x3b400c826d0d12)) (q (w 0x122c03584c903ea 0x1ae07e80950192 0x25647380d51179 0x3261f78c3101a1) (w 0x2c4401580ed8142 0x143c28889211042 0x9b448e8a8f01fb 0x32dc00e412b80d6)))) (q (q (q (w 0x2654006881d1bf6 0x13544ca801c828f 0x18340b341498256 0x378c6fd835f0d36) (w 0x4ac26a89950292 0x5243a781928293 0x14140dd414981de 0x19fc16080e1151e)) (q (w 0xd4409584d50d46 0x341405440e18292 0x117462e8687096a 0xd4407782c1128e) (w 0x38456784d50cf6 0x3860a486a30256 0x92a0a4c68701dd 0x1a8c5c58db70e6a))) (q (q (w 0xb040a48217003a 0x596070882d0256 0x5944ad83511279 0x256c49e416581c2) (w 0x3840b28099132a 0x38609584d50582 0xc7c001856710d1 0x146402041658582)) (q (w 0x159c0a4847c8083 0x3842e0867b0d52 0x59e13683e48293 0x3840b281450151) (w 0xe841ca86be828b 0x51429784b5128e 0x1ac2b381670292 0x27020a2c0e10582)))))) (q (q (q (q (q (w 0x77401c41498752 0x1f8c4b087e51696 0x1fb43d2819482cb 0x61e343893a82cf) (w 0x142400c823f12b1 0x24520cac0e11266 0x1294005839f0982 0xb341cd80ab1242)) (q (w 0xacc2c780c702a6 0xb2c65482d30562 0x141441683450bf6 0x1f9451e8a350392) (w 0x31e4ac842d0cd6 0x31e0638195127d 0x6561af855101ed 0x2b5c3f081070971))) (q (q (w 0x2820ccc3d30b62 0x111c34880d1068e 0x9e45f541a18c6a 0x1c5c14f819f0342) (w 0x2820d0c66b0fd6 0x9ec30780d10f22 0x8c01382148377 0x7762fa84248047)) (q (w 0x1c5c01183630375 0x1fac3e881dd053e 0xd246bf41bb8cd6 0x7dc0dd869883ef) (w 0xa7c33587ef0d82 0x9dc5f5846c8407 0x80c3c0809b088a 0x1c041c4816f033e)))) (q (q (q (w 0x2ef457480a50d1a 0x8c5b881bb18da 0x1fac3e881dd0e2e 0x19ac3f786c103ee) (w 0x2cac0d0409b853e 0x1c043c0844708da 0x1a340528ae91672 0x26c1c0829d070e)) (q (w 0x1b0401181dd03ee 0x1fac3f787d10e2e 0x8e5b8866b053e 0x66201bc1e5006d) (w 0x1474052409b898e 0x2920b7c825123a 0x5bc287850b1042 0x7c435d82c482df))) (q (q (w 0x2ce20ccc06b11e2 0x4fe235813f0faa 0x22bc09f84df1189 0x153403588f10332) (w 0x37ec47785ef0c66 0x1a14058413f8c66 0x37aa0ccc06b11e2 0x23d40cc88f30a12)) (q (w 0x12ec189867b0d46 0x1aa403588f109ba 0x23ea0ccc4dd0cf6 0x66435181a192b6) (w 0xc4c46c84dd0cf6 0x6ee03588f08333 0x7762d7895b1629 0x1ccc46c867b01c2))))) (q (q (q (q (w 0x19ea0f8c1bb09ba 0x137439988d903ba 0x7c411a41dd8376 0x7741ee85c700fe) (w 0x137433d87331a62 0x16ec0d0407f8376 0x19ec46c807f11de 0x1fe0dd84dd0e66)) (q (w 0x6ec26e81990d01 0x23ec35182348333 0x1fc4ac895b1722 0x4fc47a41a18582) (w 0x7fc68388fb01c2 0x6ec26e81a10b7a 0x1fe03f81990cee 0x16f447d8b131805))) (q (q (w 0x6860dd819909ba 0x6fc35d85bb1bf5 0x6660cc81bb0342 0x1fe0cc807f11b1) (w 0x389c0a2c14511b1 0x6660dd84c300fe 0x6ec428813f11f5 0x1fc26181450332)) (q (w 0x26546fd41458376 0x6ec0a288f509aa 0x1ac00e88f0828b 0x23c414381998816) (w 0x6ea0d0c14500d6 0x5142db86331076 0x336405841dd8342 0x23c40d0814501d6)))) (q (q (q (w 0x5160ee88fb00d6 0x2c41a082870469 0x5160a2806b11e2 0x23d447d822b027d) (w 0x6640a2806b11e2 0xef43ec413f828a 0x23d40158b110326 0x23dc10e80b1102a)) (q (w 0x23b20a2c1bb027e 0x6ec05886871422 0x2c609f88f7043a 0x6ec05885050741) (w 0x874351801100fe 0x460a2813f11ee 0x195a03fc18b0f25 0xa2412040b18c3e))) (q (q (w 0x2f1406c413f865e 0x8c15540d98932 0x12545e282c90afa 0xea45a486ad04aa) (w 0x122c41283a50d22 0x24c451a84631396 0x104a011c5ef0032 0x1f8c36f8a610896)) (q (w 0x1820a2c7eb0f7a 0x33644958145078a 0x36408b806d1222 0x1d2428a89cd016a) (w 0xaac0b184950932 0x1fac3b887e51396 0x1794245892f0cda 0x24c42c48b970b0a)))))))) (q (q (q (q (q (w 0x1e0405087770032 0x95c05d86e5014a 0x1c9415040d9904a 0x643368930822f) (w 0x27415b82e6828b 0x64e20b8c32813b 0x33626d80cd1949 0x6662bb86790401)) (q (w 0x17bc0118a3517e9 0xe32011c6690fca 0x1ab41aa41bb941a 0x1c19c8ab318c6) (w 0x28d44158825125a 0x64498866b0fca 0x7ec50e830083bb 0x1a1c49686131256))) (q (q (w 0x1a6434e8a9f0206 0x40e20b8d670a5e 0x21920f8c20f0719 0xf419c8ab306b2) (w 0x644988825125a 0x19ac3f28a350056 0x1a1c00c89310a9a 0x5c413782f6807b)) (q (w 0x1fbc36083830702 0xd6c33587d915aa 0x64498854d066a 0x5c401e890282e3) (w 0x2a9c0b781b2807b 0xe0c34883810d26 0x14ec04180ae82df 0x28405287970e4e)))) (q (q (q (w 0x1534412806119d6 0x5bc1a38a1501ee 0x1fbc360835f16d2 0xf4245892f0cda) (w 0xbda041c0191262 0x11bc4f540af86da 0x58c4a782b3059a 0x28f4050880b06f2)) (q (w 0x147c28e85fb146a 0x19b454786910fca 0x64498803d104a 0x40c619416f868a) (w 0x3620b8c08311e6 0x28d456f86ad0352 0x64498866d0fca 0x1a740268c988353))) (q (q (w 0x13613f80d100c2 0x6a4015832b0cf2 0x5bc41289ad02be 0x1fb451787eb0f7a) (w 0x33ac497866d16d2 0x24c40b888b7007a 0x132030c5770032 0xac19586791622)) (q (w 0x1fac3de882507ba 0x19b45b487ed145e 0x22dc01e8ceb125e 0x15dc00c893102e2) (w 0x12f41818cd0809b 0x6f406c81c1119a 0x1344888adf0d5a 0x40c2bb8061077e))))) (q (q (q (w 0x28d40b788e10916 0x24c433687e516d2 0x33ac04188f30032 0x2332026c171007a) (w 0x77406c87790382 0x5bc2a68adf0d5a 0x19b43f28b69146a 0x26c488803d19d6)) (q (w 0x23cc497804d1256 0x18600c89310106 0x1de40b081c51199 0x15e44f5892d0196) (w 0x24441d480610cbe 0x22dc026892b0136 0x15344128ceb02e2 0xf433687eb0ee2))) (q (q (w 0x24c4497808311e6 0x8c01e404d8032 0x244402680191262 0x132011c10312ae) (w 0x8e011892b05ca 0x1a4201ec3d90c59 0x35f2026c5ed067a 0xdfc10a406181ce)) (q (w 0x12e51c82830096 0x28d402581c101b1 0x1fac38b87e51396 0x24a433687ed0f4a) (w 0x1b2400c89310046 0x17e403187830156 0x12e1a388250692 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15705366620),(1,123157383282747),(3,1917037),(5,1787965338231652356),(6,136905305702511),(7,3136315827835799674905),(8,16711598134),(9,13825851550),(10,8560068465856640999560),(11,1787965339641208836),(12,16711893082),(13,616563659809356745633504338088),(14,1121528263711826120),(15,136903023509662),(16,169328347734036),(17,15101280346),(21,45),(22,819754099503464500),(23,2804202359321729925138),(24,1085498367583641769),(25,1121523315909238953),(26,127008694247631),(27,4464575970687882436630),(28,15385980705797535186968),(29,65289152424652422851592345),(30,8892375605649039736990),(31,7158160948402228273300),(32,7181443149),(33,7181344845),(36,145138219417609),(37,36223734784913303702577033658451173400),(38,7181131821),(40,11275534473),(41,13423018121),(42,13423149193),(43,222657211891716),(44,75264487744111070335795252),(45,186922681647181),(46,10921215647701876940825),(48,959370086871015577),(49,1842014031989407748),(50,136901614280841),(51,100067638624308),(52,127007083274393),(53,2039893),(54,6815701749346197538292087801585689),(55,102816417660980),(56,42706337999778904134058982563590365320),(58,13691617436),(59,23576857594774246886965252),(60,1116994974384062515),(61,1013427027637084332),(62,8781713157805254959274),(63,8302025743848535482519),(64,123159530913900),(66,8043217317533659349016),(67,222656339492894),(68,66527702081604),(69,24025817135),(70,1121520016502104245),(71,959373385405841557),(72,131957099790447),(73,74961924220797439194628246),(74,8633886957998994792469),(75,16711630940),(76,1035927981934313574),(77,1085494518890438839),(78,13135477955743474704419),(79,8892375605648637223070),(80,1747438439814627332),(81,8523287579795674816574),(82,1769956437951479812),(83,68010047175525681025196168),(84,16711630906),(85,1783467236833591300),(86,96725281694003295951323168),(87,93695293200353968288841774),(88,72846488553457669969150128),(89,1270046982769172501),(91,1823999633479925764),(92,10330406382452208730131),(93,1805985234970443780),(94,27984879669),(95,21475205152),(96,123709555138719),(97,213862192996398),(98,224855362748446),(99,1035883995629789225),(100,213861924560942),(102,8265100722255575720089),(103,210472778704296257388619669508),(104,213860246470686),(105,217708537167902),(107,70428046532839212619825289),(109,873797844385079445),(110,1878137948106227810),(111,69822882502625414641688712),(112,136904634540085),(113,90717830348868),(114,1873634348478849127),(117,75264524610577622071951529),(118,31133197504796979787694084),(119,1916981),(122,6287821823397080312320553704947730),(123,770103),(124,123709354008777),(125,8892375605648502759575),(126,1035944468769628244),(127,1044962121640099993),(130,136905305702462),(131,106664910143639),(133,1080992567657971796),(136,9187437874808796012642),(137,215509513912350),(139,14315177831297999798312),(140,8560118007651766681736),(141,84635064199607877422489608),(142,1121528813870055605),(143,616563660657961021717364285589),(144,8523323606392395554974),(145,1585326998728319008),(146,117579842373681650954666014),(147,237712598388891330329757057028),(148,8154433775210545561748),(149,136904634433589),(150,9187487472134024011912),(151,1053968770870460500),(154,1916987),(155,4464472393944639283225),(156,1878047779428147236),(157,873801142920011931),(158,1121523864859762841),(159,4746658321255195987923600290365594),(160,13135469007927981285412),(161,959370087005331609),(162,25234718810),(163,75264266383188786046214313),(164,544994935721074761),(165,23576857671343687828996100),(166,1603340848153141321),(167,792373507637423628017304141853),(171,10805797016),(172,100617461899327),(173,1035951073826127974),(174,9187487472134158229640),(176,216060678782980),(177,1751946989861617668),(178,1697889498803019800),(179,207264452149279),(180,6107340829),(181,1810491),(182,1765473183785664542),(185,8302007727800288903324),(186,22972025817643301749407765),(187,1261042532360593416),(190,5704687645),(191,100616455331999),(192,1121519467014725816),(193,1013427026294808729),(194,72846340961481884079562888),(195,126456387420262),(196,235231579674516340720154148868),(198,1121515066753458326),(201,123707340472473),(202,544988887467393079),(203,841826732912730099240088576004),(204,126043725027476820390543364),(207,10625756950164884652056),(208,1121520014488576054),(209,88521290514584),(210,279253417023840260),(215,229260523905131),(217,215508440195105),(218,1373639670742876164),(219,1035923583082487973),(220,229264884981813),(221,8117540287063461896354),(223,9187518997331415728281),(230,6896247071901274332296635362852868),(231,8781713157804114108586),(235,129206844031034),(236,136901680701531),(240,123157382832224),(243,23576045938032805247467550),(244,10847144907794660253730),(245,62128514359300),(248,8117540287063193460898),(250,1121528263711719577),(254,7584096347),(256,1032550195425243242723377643524),(259,9187559539625814466696),(260,1121528264114577621),(261,14353170208199186464772),(262,162730875363364),(264,213862461562910),(267,126456320278591),(269,21475328031),(271,136905305702494),(272,128655343566911),(273,215510588022862),(276,1121520015561834558),(279,1860040527677186083),(280,5192891137763879504665255085277333),(281,1532013),(283,7010605020657361379482),(285,1531996),(286,1058459173606678686),(289,175926021562409),(290,75264118732661257466749111),(292,1342130966160039973),(293,230901603016708),(294,1459212463790161989),(295,4132548110150694977566),(297,3579096234048782434308),(301,127558852796607),(303,99517682000020),(306,1878051078097010692),(307,121508719968421),(310,136904634491092),(312,544997684701659216),(314,4464494904794943995929),(318,614054530138126393590352691218),(319,3136297815087228747780),(321,871611341558262914637089013792),(322,3542202753600092225566),(323,1121528813870391509),(326,72846340961472537358164119),(327,108210888596555718231138339),(328,126940347357351149901807620),(331,1022656044101626310457158811652),(337,119859317653594),(338,72846340749794557503545480),(340,1121499673590669460),(341,188182603630526434778720468996),(349,1076489519061459095),(350,15385066495416090402820),(351,53170702047531346281834648604441255940),(353,30240126697476),(358,25692219515670119061798916),(360,567652134763541396056477119118361571328004),(362,235231277369251942769885536290),(363,1121528261094310056),(365,279252317310844932),(366,1751961284318208030),(368,112162871140533),(370,925799),(375,264946674236686412472698241028),(377,72846488553457669969060010),(378,7139678080733871730044025103024132),(379,432395046411943966),(383,7010586999661312336025),(390,237712598388891333078536126468),(394,230901133254660),(396,74961259975859206752632996),(400,59157542643819236825736690549699870724),(406,999917877552496793),(411,1747456585984344068),(412,1917020),(416,136905372786869),(417,132507057873052),(424,136905372737737),(425,237712598388891330330898038788),(430,1085495069048758430),(438,170427993702431),(441,837761896177950760),(442,136903493410975),(443,93090940984534540164177970),(444,229253879078947),(446,29017208394613598349279262),(450,1121528813467394217),(454,8117540287062723698850),(455,123160135155885),(456,5050889511435226848704674066374814),(457,129660910084843282132140099),(459,693321686118577147545460670489),(462,9187564039926906806453),(464,75264118764193601952333976),(467,178675874381854),(470,195724143591492),(471,132506655039689),(472,274851403513696068247367155716),(475,112163609419970),(476,1053965472334954589),(477,1080987070099226717),(484,1468229558850871362),(486,70126220906305177406480579),(487,8523355142587386716296),(490,9187487474884950982852),(496,84632998092224476026765337),(499,18790686725),(503,745503),(504,131956832206944),(511,3136315827835799674900),(517,16711999689),(523,15101321390),(525,837753100084928536),(527,1040440927611838622),(528,1080980471284457530),(529,959366237774971033),(533,132506654941337),(548,131957100634294),(550,770095),(556,127558852665547),(558,77380144799408472358166680),(561,195720318197843),(573,1040455223880523926),(574,9187564033328025092265),(580,136903963353284),(584,8892375605650046779545),(587,186923084324884),(590,767586904288383888701740711998),(591,842268249215500451),(598,1035930181091246174),(599,1044962119492493478),(627,131407411994782),(640,128655075131455),(649,1612345298024783945),(651,6913007695),(659,72846303932862655343345815),(671,136355146793080),(681,925756),(682,6107602997),(685,12986944728738600443936),(698,1053968767917088808),(704,15386196902770717016099),(705,1878051627853299762),(717,104465887043737),(719,128655075131486),(722,130857454854339),(725,1121523315909140633),(740,102761830983068566870712357),(744,120960574496916),(746,12483739758),(749,195719647109197),(763,202317723713581),(768,1121528264315855017),(770,1441214007125401641),(785,132507192058014),(786,1008926177526276180),(788,136351656640575),(789,195720250826797),(807,72846377827951733141864608),(808,66527702081572),(812,1603410125640269892),(826,3615944689500274704420),(828,196819494387791),(830,1153058409308160169),(842,753709),(848,8301926641564237709462),(854,1603340847549161545),(858,100063678734341),(860,544986138151632969),(861,9187437925391297478809),(862,925755),(864,3547457),(865,227055728476210),(867,1603468390025502793),(874,122103647846613067556470802),(881,3252501),(883,3186967),(887,3449113),(888,1121519466813259945),(889,1044962119492493475),(891,3186971),(892,3219739),(895,6510256181),(899,231453774987314),(902,3252519),(907,3481897),(911,794701),(918,3416379),(919,3416411),(922,3449141),(928,3449143),(932,229254751731762),(940,6510305339),(941,3219787),(946,3187015),(948,3252551),(952,3481929),(955,3187019),(956,1085496718316200105),(958,27985240141),(966,3615976219646274076722),(967,1013428677709832349),(978,3514721),(979,100617462005913),(982,66527702040612),(984,1535786851125076009),(987,434221),(990,3481959),(993,3416427),(1000,3481969),(1001,959367338091905177),(1004,770107),(1005,1396242891365900343),(1006,1044962121640165574),(1008,1044962122244227267),(1012,1603340847884378153),(1016,3800299527601094262825),(1019,1121523315104096440),(1021,828761848514101396),(1022,11216124833512066236456),(1025,1121519465001287848),(1026,66528037658692),(1031,23891640325),(1033,59152836550375828698353982977071194140),(1035,131954214576300),(1037,544988887601627196),(1038,901175),(1039,1008922876978110518),(1041,129207246733370),(1045,195719647043657),(1047,1058473471284469929),(1056,136351522422845),(1058,7583785013),(1068,104465886920863),(1070,6308716599),(1074,195720318378052),(1076,12483739742),(1080,25300549661),(1086,195719647174733),(1092,100065961246871),(1096,1630365194897940554),(1100,569483248557709473859642834972),(1104,9150512907099087233144),(1109,100067638239284),(1119,136905304703000),(1161,1324112719359836199),(1164,1080992566852665416),(1191,66527030820914),(1195,127008694321353),(1196,884789),(1197,925749),(1198,7382458423),(1200,3383607),(1201,11843931208739218448434),(1204,5050889508110016698922446498234517),(1208,1044962119425368233),(1213,13758865588),(1214,876597),(1215,199018987479114),(1217,1630365194897940522),(1218,136904097570966),(1219,1121528813870047413),(1220,1085494516138827945),(1221,1603335349118509092),(1222,126455112409128),(1225,1121519467014463641),(1226,1121528813467664553),(1227,1121528813870391512),(1228,136905372786913),(1231,127007888842902),(1236,169336870682629),(1237,842274297670394025),(1239,66527836299302),(1247,66526561083465),(1248,66527702114372),(1249,544996034964373574),(1251,1121520016837247113),(1253,3416405),(1254,123159933780061),(1255,127007083274403),(1258,1040432131384615062),(1260,3407993),(1261,544986138151632964),(1263,1387155418031357971),(1267,1873616196403126322),(1269,544982289659494420),(1271,4464440851153048338457),(1272,663631),(1274,6510305342),(1276,1008908583192756275),(1277,1121528812863398057),(1279,195720318345284),(1281,1040432681274646678),(1282,140754200207544),(1283,136904768659640),(1284,127008492773526),(1288,753723),(1290,647230),(1292,544988887400538137),(1294,127008559644823),(1297,3449209),(1298,193520556695577),(1300,1153058408905482393),(1303,3514649),(1306,3416421),(1309,954862088324022309),(1310,3416373),(1313,193520556695584),(1315,1153058408301519029),(1316,58829979639870),(1322,120960574890180),(1323,130857454854345),(1324,8191327246312715518101),(1327,196819494158374),(1330,23891599365),(1332,3449129),(1335,1121523865061089461),(1336,1441185969578876976),(1337,23892639749),(1338,136905372795105),(1339,925788),(1342,1121523315305275561),(1343,8892375605650046607528),(1344,1085495069048692899),(1351,753717),(1352,544986138151632916),(1355,1071983718397690025),(1359,119858981978175),(1362,837768498012176421),(1363,175929175818285),(1367,1080966171660607546),(1368,6912720943),(1369,876604),(1370,901167),(1371,195720251088973),(1372,36573142359167619555549221),(1375,7248552021),(1376,170428262178838),(1379,13577312605488510935113),(1385,7584178270),(1386,901179),(1388,1071983718196240547),(1389,131957100691518),(1391,544989436686442532),(1392,75264192600692998406480008),(1393,1071984270166646959),(1394,1117009269243183173),(1396,1657386792662171689),(1400,1387141674136051732),(1401,1548380),(1402,29621818855846707108134953),(1407,136904298971334),(1408,794653),(1409,6107398173),(1413,102266661879860),(1415,131956831846452),(1416,843823),(1420,925743),(1421,7181492318),(1422,7158165462447820128407),(1423,508967238213476393),(1425,1071984270166532259),(1426,1008908583193346100),(1429,270367),(1430,131953945608298),(1431,202317723713616),(1432,7583752239),(1433,106663500832919),(1434,230903952162845),(1435,127008492921033),(1436,1657386792527724585),(1437,16107659317),(1438,128656686538949),(1439,32643506157034130272231460),(1440,15705358435),(1441,136903963353236),(1443,544982289659174937),(1444,13135613063733839470612),(1445,170428262178854),(1446,128655343566909),(1447,1067465274222354596),(1448,122608365813934),(1449,1040435979809480854),(1450,1414163272303042586),(1451,1040435979876753577),(1452,1053968768722395188),(1454,7382769755),(1455,58830785093723),(1458,7248552027),(1460,696349),(1462,7248552013),(1464,119860995301469),(1467,6510043167),(1468,6510010399),(1469,170427993702447),(1471,6509994013),(1473,6107414559),(1481,175925820317744),(1484,93700606295058735390244902),(1487,126458065084500),(1491,1878054926186668085),(1496,104575551794423932041486355),(1506,544982289659494429),(1512,140754200363221),(1516,136903492624407),(1517,175928370487321),(1522,1085496718383702214),(1526,102266795696182),(1527,13135468926553383272468),(1531,123709890928812),(1532,193520556802127),(1535,136355146301539),(1537,990910679572979865),(1539,127007083389081),(1540,140754199961753),(1544,7248502869),(1546,130857387499686),(1551,1080992565509873716),(1553,128654940856372),(1554,1085496718383702182),(1555,231451157504041),(1559,195719982325801),(1560,6912958543),(1561,123709957791897),(1563,1958079),(1565,1117021365884354671),(1569,1071983718196240559),(1571,104465886945433),(1572,77379554481080115716653208),(1573,483373),(1574,1585320401457225760),(1576,6369374840931900075437192479227932),(1579,7248502861),(1580,1053954476615459010),(1582,128106796474565),(1585,23891632164),(1587,7584047183),(1591,66527030706212),(1593,990910679573160136),(1596,1121523865665069209),(1598,6510043165),(1600,7584178238),(1609,196825936879654),(1611,32341901949979622751223849),(1612,1261060124546637832),(1615,12101446958458664722457),(1616,1040435979876753583),(1617,794655),(1621,136904097571014),(1622,1468216364308684869),(1628,2287666510258040602660),(1631,123709823819924),(1635,745501),(1638,1013427025690697876),(1641,544994935116832809),(1643,117111143178393),(1644,132506923622601),(1648,123157785346140),(1653,696397),(1654,1657386792527847503),(1656,594281345077744705445953872008),(1657,884795),(1660,195718237560873),(1661,4161003543),(1663,831994842449487004186045874184),(1666,1826875),(1668,6510305335),(1669,175926021627952),(1671,7181443163),(1673,120960574726297),(1675,83419017873729301931819029),(1676,1040440927007817886),(1677,1040435979809628329),(1678,6107603004),(1679,93700015981226280990015547),(1686,130857387450534),(1687,12483739711),(1693,131956832108628),(1698,116560715694164),(1702,66527634685988),(1703,1008922877246545978),(1709,128108004450501),(1711,102265185853589),(1713,131956831895610),(1714,72846340826355751168843929),(1716,1080992567657939028),(1717,126456320278620),(1722,128657894572218),(1723,18791727109),(1725,16108044348),(1731,131953878499436),(1733,918837140468826260),(1735,16107651164),(1740,131957100691567),(1741,15704997980),(1742,126455917600820),(1744,11806970172644703535210),(1748,12483723325),(1750,93700237531316250761035872),(1756,954865387798429759),(1757,878301993499820183),(1758,1657386792662163497),(1782,128658296979550),(1785,113261980008599),(1794,1121499123834806441),(1796,1080992567657357396),(1798,13135135732752416677924),(1804,8892375605648972603550),(1811,1121513418693976233),(1812,8781690621113876734121),(1813,136355146301549),(1815,15385665550039678566474),(1817,128657088217148),(1818,116560715677780),(1820,199019188805706),(1821,544982289659535380),(1822,1080987070099832890),(1823,1116994974249844844),(1825,999917878357901465),(1827,136904701305001),(1829,107605761522897506160517156)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2473765 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x58c2c181751521 0x1002041c68f0bf2 0x69c267803b0796 0x13c2df818f0106) (w 0xea41d189110506 0x1fb43d2892f0736 0x17e403187830142 0xc3c1a388250692)) (q (w 0x1f94347804b119a 0x29dc01189290cda 0x238408680191262 0x125468b849a8077) (w 0x17e405586e30076 0xd243f289cb0d1e 0x20944e6866d068e 0x644988023123a))) (q (q (w 0x161c4f5403b821a 0x206c34e404b8cbe 0x24c40118929066a 0x3d2031c35b0032) (w 0x285415a8039000a 0x1fec50480da800b 0x91c628403983f2 0x6cc1bf86f9014a)) (q (w 0xec349408386b6 0x1a7201dc023139a 0xec245808502b2 0x43416080231252) (w 0x104151408585c6 0xd1c38b820d04a6 0x51434e86930fd6 0x362c03081bd119a)))) (q (q (q (w 0x335c282843b05c2 0x240c41280e71a26 0x24a40428a9f00c6 0xee160803b0046) (w 0x216129812316d9 0x1e94360838704de 0x206c3f687ef068e 0x6449888250cda)) (q (w 0x1a6c0118929033a 0x36601d88b70d3a 0x36e59a8c4d0141 0x290c05f80d1010a) (w 0x1fbc51187a50d82 0x3641b0866d0fda 0x6449888251946 0x24a401d88b7033a))) (q (q (w 0x25f447040198046 0x18c41140198032 0x243200cc019125a 0x2c7c46740238152) (w 0xee49b88e3126a 0xc2c354867d1a75 0x31e44e3406380d6 0x34ec53e85b719e2)) (q (w 0x1ac702830b00c6 0x294618822280c7 0x1c7c34986950692 0x208400c89210c4a) (w 0xe1448f8689139a 0x18c4c4806b00c6 0x2d7c49040638616 0x1a4c1a288df0682))))) (q (q (q (q (w 0x2b4c492806b123e 0x2734312806b1246 0xb62042c06b0032 0xcc4534830700ba) (w 0x256434887cf11be 0x7d42f188b515d2 0x243c49189251c12 0x38446f405d80d6)) (q (w 0x1ac3518997148e 0x1742058d3a817f 0x1a2404284c9017e 0x1a1c031806b1196) (w 0x18e143820880bb 0xd3c00f836f0035 0x171c060807b01f2 0x38426a8b0f14de))) (q (q (w 0x239a00dc05d00c6 0x6c1ce88e50222 0x18c5a080e1000e 0x18c0a3868700ba) (w 0x6e02e84d50d0e 0x261c031c6a91409 0x1ee00d805d060e 0x3401d8531043d)) (q (w 0x1ec00c8e470d0e 0x25ec09f403b8036 0x12241ea838f010b 0x1cc04240d980ba) (w 0x7e409d80d9076e 0x281c038835d0b4e 0x391c02884c317a2 0x16bc2d2805d027a)))) (q (q (q (w 0xbc401e801e80e3 0x174503837106de 0x168c3ee401f8b5e 0x1c4311862110b2) (w 0x1742d784c3003e 0x1a441a288e2803f 0x7c01d403d96ca 0x7e343801b00f6)) (q (w 0x1c49a81111265 0x1c5b2403b9682 0x174343803b0032 0x6e344801b003e) (w 0x41200fcb5d07e1 0x6c008835f0d0e 0x342448f403b9332 0x6400d80110076))) (q (q (w 0x1aa202ec06b0d12 0x16dc5e8801b01d6 0xa1c00e407180ba 0x176205805d00e2) (w 0x2072038c6890031 0x1a1c0088341001a 0x69446740738036 0xd7c684882911c6)) (q (w 0xec02e801b0022 0x238a01dc07100e6 0x1a1c4ac8b5916ba 0x3424008405d8076) (w 0x1a2400c891f0036 0x27ec69d407380d6 0x132403dc12b11be 0x1ce01d806b00e6)))))) (q (q (q (q (q (w 0x741ee80e100b1 0x1c202cc4c3132a 0x1c26189fb00ba 0xec03980590d0e) (w 0x3401d801e80bb 0x1a1c30080190d0e 0x1cc01d805900ba 0xec00d812e801b)) (q (w 0x4200fc68700d6 0x167a02cc01b103a 0x37439f82ed17b2 0x4430981e50a02) (w 0x7c003801b1682 0x1a1c01d80590aea 0x8dc03a4059801a 0x22241d981f106ea))) (q (q (w 0x300c074896914b2 0x1a3c2828b430912 0x37b429789851956 0x26400f84c3000e) (w 0x1a1c01d801b00b2 0x5c055400d801a 0x122408f83a0802f 0x25a00dc4c3094e)) (q (w 0xe8400fc505001a 0x1aec001403b85c6 0xee00680a90076 0xa1c171801f0035) (w 0x6e3518a0506a2 0x117462e8d050969 0x6c00882451812 0x29d41a886a3140a)))) (q (q (q (w 0x3405484c9050e 0x7e0708b0e8037 0x263202cc00d05ad 0x19410389630c0a) (w 0x1641838011056a 0xafa02ec00d0152 0x33cc6c78619085a 0xe0c121881d0322)) (q (w 0xcd41038963127a 0x19445f883511aa 0xc1c00882b51a5e 0x19600680a900b2) (w 0x192039c6850031 0x2d3c0e7405d80ba 0x2fdc29481d30472 0x356c1e58b1d0912))) (q (q (w 0x181c2978aff130a 0xd6c34d8adb0d3a 0x2a402e87f70d02 0x7402c84d5001a) (w 0x176713801c80b3 0xf4c52b86070451 0x391c2db8d2f003a 0x16402e800d003e)) (q (w 0x154c492401b8036 0x7d43518a28803b 0x17e41f782be803f 0x1d0430c8cf30ea6) (w 0x6424e881d0056 0x2fc13689210022 0xcd41ad88210682 0x22d4264800d0152))))) (q (q (q (q (w 0x1ac465808d003e 0x2a419a801d0036 0x7600d806b001a 0x237c1578a3b05b5) (w 0x6c1ad8821003a 0x7600680a900d6 0x7e560810f0585 0x68453e89c715c1)) (q (w 0xe041c18293003e 0x16dc19a835b021a 0x2a40dc87510e7e 0x16ac45a401f801a) (w 0x6c41080e1003e 0x1ea00fc01d00d6 0x237c01984c900d6 0x1ac00d801d003e))) (q (q (w 0x7600688028037 0xec008401f8036 0x7c00d83070067 0xce00d80328077) (w 0x1660038b4101b9 0x92406881310651 0xe6c1c8858f087e 0x144439184890142)) (q (w 0x2c4419a80570a0a 0x64396801b19c2 0x17e46258a3514ca 0x34054857701ba) (w 0x63400c81090eb2 0x2a402c85cd0d0a 0x2a41ad84c3001a 0x340ec4059801a)))) (q (q (q (w 0x107462e83d480bb 0xfbc29782bf1956 0x1f64015833506b6 0x17441488cf1172) (w 0x368434280191862 0xcc02c875101ca 0x34054803b140e 0x15400d801f025a)) (q (w 0x141437783968067 0x2a45ed8a110ea6 0x24cc45d819d001a 0x6c00f812d0066) (w 0x2dc4508401f80aa 0x2a400f891f04da 0x7e035801b001a 0x1542dd86bd117d))) (q (q (w 0x238c189812d0d02 0x137400680a9017a 0x6c45c806b123e 0xaa413380d68067) (w 0x4b407387d300aa 0x4f426e801b001a 0x16ec0f088be8077 0x1540ae40598036)) (q (w 0x36b409e803b00b2 0x164c00680330e7e 0x6c45c806b123e 0x247c26e89928067) (w 0xee00d88b900d6 0xcc49981bf0039 0x22e4035891f0076 0x211449b401d8036))))))) (q (q (q (q (q (q (w 0x34054831111c6 0x1ac48f847d0036 0xce00d830b001a 0x247a01dc01b0de1) (w 0xcc01d805580d6 0x47403140338036 0xee00d80550036 0x24dc2d78a0700a9)) (q (w 0xccc0e48cb9053e 0x233c01d89f911c6 0x34054835b0066 0x13340c0403b8036) (w 0xcc01d801b003e 0x24d41798488803f 0x8b42e785df0a0a 0x1d2c1928959151e))) (q (q (w 0xd6c035891f066a 0x309c2d7800d0152 0x261201dc00d0152 0x14bc53f8cab051a) (w 0x238c18b803b0d3e 0x4342d7834113f2 0xd6c00f801d119e 0x6c019806b123e)) (q (w 0xafa01dc00d0152 0x33cc30c81910bf2 0x258c34d82990706 0xc1c00882b50fe2) (w 0xd6c01d89330006 0x2a40358335123e 0xcc4678829001a 0xe00f801d0036)))) (q (q (q (w 0x1ac5c98963123d 0x233c0018937053e 0x2a415a801b0066 0x7c1838011001a) (w 0x3442280a88023 0x6c4718003126e 0x1d6400c40038022 0x3405480030d0a)) (q (w 0x3409a80a88007 0x31cc2ee40038006 0xc3528230801b 0x108c17082668023) (w 0x6e66b843b00c2 0x239a00ec0c50f91 0x1f0c2eb88d319a6 0x7e5a0866b0fca))) (q (q (w 0xf2019c0030a7d 0x6c689403b800e 0x33cc5b289048037 0x23c094838c807b) (w 0x16628488e280ab 0x24fa02ec6870045 0xc46040618006 0x19600188ea80c7)) (q (w 0x246a035c003124d 0xc4a2407b8006 0x23600188fc810b 0x20e204bc0031285) (w 0xc49c40998006 0x2fe00188d68153 0xc72062c0030d49 0xc18d40d78006))))) (q (q (q (q (w 0x376001831881b3 0x18a2070c0031081 0xc45040e58006 0x3d60018e2a81d7) (w 0x38fa07cc00315c9 0xc5ff41038006 0x43e001827c820b 0x1e2049c0030125)) (q (w 0xc61d40798006 0x40418482fc8007 0x446619841703de 0x236a08ec5bf161d) (w 0x205c5ab411f8d0e 0x37e0f980df0232 0x280c06f82a50a4d 0x140c00c40df8b72))) (q (q (w 0x7cc02780de8233 0x48e311803081bf 0x13c27080a701bd 0x29e35a8098809f) (w 0x61206fc5bf1ac9 0x9c15541298b62 0x4b601482cc8257 0x5ca067c025019d)) (q (w 0x24147412f89a6 0x4ee20a80188263 0x6209ec5470031 0x14f400c413f8a46) (w 0x51e2a08018828b 0x152a00cc5490031 0x13a4345415989d2 0x57e330837682bb)))) (q (q (q (w 0x5be3d3828b0b35 0x4b20b8c5b1095d 0x2d4401c40cb8196 0x166c0b787a70202) (w 0x4f40094039860a 0xe6462c40198032 0x5ce0388022827b 0x310a0bac22f052d)) (q (w 0xbea0c0c0130c46 0xe9a0c2cca11be6 0x260c676824d04e6 0x15e42f0858b1c72) (w 0x182434d8ad302f6 0x1f0c51a848b07ba 0x5ee3f587d10fca 0x1ca0c6c4cb0fc1))) (q (q (w 0x954095418f8902 0x6862c585910afa 0x5b20d2c4171c85 0x634196416d8c22) (w 0x6920c6c4cb082e 0x142403941a58996 0x6e628580728353 0x103a0dec36b1561)) (q (w 0x6fe2ec85d70c2a 0x19aa03ac1bb00e9 0x23d4467890502ca 0x66c04188b082cb) (w 0x2cac1378285033a 0xe0c34e869b142a 0x28bc3608d770702 0x1f943f687ef0e5a)))))) (q (q (q (q (q (w 0x66e0d6812a8107 0x25a0ddc35b1209 0x307c03341c59902 0x21407281c480cf) (w 0x6cc0b08ba6838b 0x29c41c1813309ea 0x1fbc39686c1064e 0x6ec199866b0fca)) (q (w 0x20a44fc890511c6 0x2392099c8690a62 0x1441e741cf99b2 0x2b6454b8159020e) (w 0x2cdc1e98c070212 0x7430e4159933e 0x1d242e4898a803b 0xdf20ecca351396))) (q (q (w 0x9c440289f10756 0x786297895683bb 0x2b546cc890b0fb2 0xd8c0ee41e59216) (w 0x17843048b191902 0x1f640f08ada83bb 0x7940ee89090442 0x7761ee854d0216)) (q (w 0x38a40f0c41712ad 0x1ff41c141e587a6 0x310c0f041ef870e 0xaec23d41e187a6) (w 0x189c20b41f583c2 0x12d20f0c1e103ea 0x51461941f5828a 0x7fe2bc892283ef)))) (q (q (q (w 0x282101cb7b049d 0x37c0c942078c56 0x17242c740df9176 0x1a6a104c2b3025a) (w 0x29c408420d81ca 0x9c5f78810814f 0x24a012c029004a 0x2b0400280f1021a)) (q (w 0x163f287e312c2 0x12f2049cab7040d 0x1e9c08081db1926 0x17a40e3858c840f) (w 0x262c098420f8af2 0x284017876502c6 0x1fac3de87e5146a 0x3532109c4850906))) (q (q (w 0xacc0968499058e 0x6210cc1630e92 0x86200cc20702de 0x18ac4e5857906f2) (w 0x2b7a049ca350126 0xb3a098c1310382 0x2502103c0cf0096 0x327c46e42199382)) (q (w 0x1210ec8ad1186 0x21744ae83650a5e 0x245c04a8b48800b 0x5bc0db87a6812b) (w 0x87e2698404836f 0x88629986150d31 0x2d1c15882b30259 0x24c04a4223929e))))) (q (q (q (q (w 0x89e1a28e328127 0x88a114c68701e9 0x840b1849902be 0x1f9451e89cb01aa) (w 0x125c03940218cda 0x35433687e51396 0x1c61186ac82bf 0xf241c581068447)) (q (w 0x310c56c87650d42 0xefc221877f0b5a 0x230c10e813700da 0x1b1c11187790c3e) (w 0x1fac51a89cb0ee2 0x23741d486690fca 0x153431988df115a 0x282083c09b0b26))) (q (q (w 0xce46bb80218042 0x272c51780950086 0x1fb41a5834d146a 0x1c33686910fca) (w 0x22f40a488b28087 0x10e04d80070086 0x22c447f8139001d 0x1a1c05e8aa5118e)) (q (w 0x10c3bc866f0fca 0x75c49140438136 0x19b43f282bd017a 0x41c0218821012b) (w 0x5144ab40438a9a 0x88c60888dd0137 0x2f140524107800e 0xf244f78483038e)))) (q (q (q (w 0x1e042d6876503b6 0x1b41df84430efe 0x164c461821d026e 0x23741d488ad1022) (w 0x1a1c5a588da8273 0x4e42d98c2503b6 0x187c66c88dd0d8e 0x272c3b88961020e)) (q (w 0x1f943f587e3146a 0x18cc46f88d90cda 0x24a09cc0430a9a 0x272c608814512ae) (w 0x1a443f2834d146a 0x10c00380a70cda 0x99403940938272 0x52633687e5014f))) (q (q (w 0x24c09c815f1012 0x19b451183148127 0x4e4049882111e2 0x1c408140438086) (w 0x10c03580f51822 0xcec32f8af48127 0x2fc011800f055e 0x1ec03287790d0e)) (q (w 0xb0c046400f99b2 0x18c06a8093001e 0x10c04c806500d6 0x1f9451a8106801f) (w 0xc2402740438cd2 0x18e0a284b6809f 0x10a049c2650fc9 0x4340a4404381de)))))))) (q (q (q (q (q (q (q (w 0x3564088043001e 0x632053c10d014d 0x187c2d9882f1646 0x2a946d48e4a8207) (w 0x10ac081868711fe 0x1f9405e8a3d146a 0x35400780430cde 0x284096820a8087)) (q (w 0x1edc0be8cf913be 0x1f9451a8a3d06f2 0x75a06ac1c90cd6 0x89c33687e5017a) (w 0x10e021810791be 0x48c0188c3705fd 0xd2c59f403183e6 0x16a091c1c90bf6))) (q (q (w 0x4e606785f90f62 0x132c080855500c5 0x25c0708c968293 0x15ec09c415f80ca) (w 0x7241ff86750afa 0x1940af818f0246 0x1e32091c42b00f6 0x3ec08280630a16)) (q (w 0x2fc2d980ff0206 0x23415684cb0246 0x3c21580f90292 0x3e021806b00ca) (w 0x2d642c58cad1385 0x19e43f28a35000e 0x19a43f587bd11ca 0x6e44ed40439b3a)))) (q (q (q (w 0x32c05c812c81f3 0x2cac098804301f2 0x30bc05082010eca 0xf7440888c3168e) (w 0x28bc3f2877d146a 0x1ef447286790fda 0x36744a786690fd6 0x9540c44043915a)) (q (w 0x1a6c34c89c30a3e 0x2d6419c86510d22 0x1df46ce8811000e 0x1fac3de808b0fca) (w 0x66a05cc8e50cd2 0x32e63789ff04ae 0x79c64c81770d39 0x1141df8a5f0b02))) (q (q (w 0x32c1cd840507f6 0x1f943be8a35168e 0x19e404587ed145e 0x253c33487eb0f7a) (w 0x36740218205023a 0xb8c263847911ca 0x10e05c818f115a 0x802022c0930cd1)) (q (w 0x1ef433c83ef16d2 0x1a3c3f287eb0bf6 0x404031850b0cd6 0x23946ce88110086) (w 0x2da40764043898e 0x1cc68e8c1104b2 0x6f43f2877d0172 0x204402188d90cd6))))) (q (q (q (q (w 0xf82021c00f11ca 0x1dfc0a280d11656 0x70409b806d032e 0x20442a688c3043a) (w 0x1dc43f289cb0752 0x19a43f68a2f0fd6 0x7ba031c8ad11ba 0x29410087271656)) (q (w 0x18c102827f16d2 0x17e412b88110c66 0x1b043f283a90112 0x1fac3de808b0fde) (w 0x144c56f88dd0cd2 0x367433487eb0f7a 0x1f9405388e511ba 0x204402186690172))) (q (q (w 0x2ae46374043801e 0x58c4a782b3025a 0x28d40be85db0142 0x18e33487e50f6e) (w 0x16c2c180211175 0x18c32f86610aee 0x1edc4e5817d06f2 0x28d453986690fca)) (q (w 0x10c007866b0fca 0x18e1bc80628043 0x23da036c6730fca 0x43446880df062a) (w 0x1df433c82908113 0x1edc06a80890aee 0x288c51a87bd14e6 0x3c33587e50fd6)))) (q (q (q (w 0x122010c0430042 0x73467f815504ea 0x58c02f86c50efe 0x7643b886630642) (w 0x70c0e58a351396 0x2b7c3f287eb0392 0x1edc06740498cd2 0x28d44e58e3b0d8e)) (q (w 0x1f9432f857d0af6 0x24541d486690092 0x29cc0314049905a 0x19a42bb87e5146a) (w 0x3c02180210092 0x252010c6330a9a 0x8446f88210a9a 0x1edc0be82088043))) (q (q (w 0x28d44e583790e92 0x8c34380328087 0x12603282af0067 0x92c33c85db04fd) (w 0x1b0c38387b90f56 0xa4202fc5770e92 0x1ee416586790e6a 0x2ac00583790386)) (q (w 0x38402f84850906 0x33ac032817d0132 0x12403287b70aee 0x84007806b00c2) (w 0xd2410081ce8017 0x1ef43d2869317f2 0x17ec3f287eb0fda 0x14543368167000e)))))) (q (q (q (q (q (w 0x3e40888e3157e 0x15f42bd805b040d 0x198c02140218cbe 0x10e33687e50cc2) (w 0x10c4d4802100d9 0x28f44e5800f0f6e 0x3e005866d0fca 0x237c11381a9151d)) (q (w 0x3e007800b123e 0x230c5bd877911b1 0x29401788e50226 0x126c5fc81510402) (w 0x1ef44b087a515be 0x198c24284831396 0x17ec2fc86930cbe 0x1f8c3f68167000e))) (q (q (w 0xea435c87e50fd6 0x237428a866d157e 0x82017c81111c6 0x9403640218cc2) (w 0x28f43db8021146a 0x8633687e51396 0x41c005800f005e 0x19437f806a801f)) (q (w 0x2e007800b0152 0x3e679807111b5 0x23a42f78a770a16 0x2492010c0210016) (w 0x2c01088df12b6 0x5b44f88b2e8043 0x256c032402f8226 0x840058043810a)))) (q (q (q (w 0x21f412a81268017 0x236a010c1550b1a 0x9a4343824f06b6 0x12fc01a80c10026) (w 0x1794039859307de 0x1ba024c00b000e 0x30400982690186 0x143c05084bf006a)) (q (w 0x5546d4802b1022 0x1a3c3488da900e2 0x156a024c00b0092 0x1a4c226801d06f6) (w 0x14c45ae89f51a1e 0x328c3f687a500b2 0x1c402cc66b11c6 0x1262c98049164a))) (q (q (w 0x1b0c0df84f10bb1 0x1ddc00481ad0356 0x21f40aa80a10256 0x1c19c8c631566) (w 0x8143bc88e71846 0x28d43e1802b0092 0x204433587e50fc6 0xf8c409404991d2)) (q (w 0xa6c2c88641042a 0x1f443f28a3504aa 0x16e33587eb0e2e 0x28458c83ef01a1) (w 0x319c0fe850f00b6 0x29dc2f7869102aa 0x17e0388b2480b7 0x18e1f780a5005d))))) (q (q (q (q (w 0x2044287802b1632 0x36a2036c7eb0fa2 0x1a440aa806d00e2 0x1242f78a770cd6) (w 0x15e441580a08093 0x2374134824f01a2 0x2854438842b034a 0xac02c83ef006a)) (q (w 0x164c00588ab005a 0x1f9451a80491022 0x80a016c8e90cd6 0x1a036c36506da) (w 0x1cc611406f80e6 0x2c245854d0042 0x1a443478a351022 0x1bc02f866b0fca))) (q (q (w 0x153c186402d805a 0x5540158b3901ee 0x17bc53b805b0d22 0x19ac3f587d1005a) (w 0x2044005848b1186 0x188a016c04911b2 0x7a202fc99f1666 0xbb417482790362)) (q (w 0x14bc38784b701e2 0x3dc34d8057097e 0x1643f189610056 0x236440885930cd6) (w 0x814024800b1156 0x1bc0074057805a 0x1a5c5d8400f80ae 0x104448982e705d6)))) (q (q (q (w 0x34c3ad81610e1a 0x19842bd836d005e 0x318c3d686390cbe 0x28d42f7825504a2) (w 0x1fac3e887e50e5e 0x19ac3f18b3112c2 0x143c0318a770a1e 0x2cc43f587d118ce)) (q (w 0x17bc335869102aa 0x1cc033402f94ee 0x8140078633005e 0x204402488d9005a) (w 0x54c0aa82d2801f 0x16c423c821e805b 0x15e34388c68093 0x1661088ab50185))) (q (q (w 0xb2c059866309f9 0x612031c1c915e2 0x2b40cf810d01ae 0x1a642258063118a) (w 0x1424089843f0a6e 0xfbc18a835706c2 0x1bdc1a2824b151e 0x29405087290e02)) (q (w 0x1b040b48025016e 0x28d451e872f017a 0x19ac3f287ef1446 0x9600785f90bf6) (w 0x256202cc3ef00b1 0x792012c00f004a 0x11e41e689cf00be 0x12da02fc5b309a6))))))) (q (q (q (q (q (q (w 0x2c8c68c84171666 0x1f8430f8be5105e 0x2c25f80ef0b66 0x19e59d890a80c7) (w 0xec3bc86870265 0x1f9405e806700c6 0x963358025001e 0x94007806f12b1)) (q (w 0x116459e84a2804b 0x15b40ab811900e6 0xf4c3ee403b827e 0x315a031c4d3006a) (w 0x256c00740678bea 0xc8c16a400f804a 0x1fa4348897f0d36 0x77c51a87c313fe))) (q (q (w 0x1a6400f87e503c6 0x230c5ac866b135e 0x1c00788e511ce 0x203415e88d2803f) (w 0x2d043358cd30fca 0x2c245801f000e 0xb4200fc00f0a9a 0x2c2c1ad821b10e2)) (q (w 0x7c2e6831f1b52 0x1fbc36087d11022 0x230c3f28a35185e 0x1fac3de86790116) (w 0x3c6ce88e50cd6 0x32466380a0804b 0x7c012811e8113 0x28d40e48140804b)))) (q (q (q (w 0x2c02b84bf147a 0x9433587e5017a 0x52c5c1401f803e 0x15dc33c877d0402) (w 0xcfc58140259896 0x1fac3de87e5004a 0x9542c640578cd6 0x241a049c5fb0d22)) (q (w 0xd1405e8ab3030e 0x2564ec800f11ca 0xd24394814f0d25 0x19e40458199010e) (w 0x6d40f740878aee 0x21c595836310e2 0x28d404987ef0d82 0x22c3f2877d0aee))) (q (q (w 0x29e33587eb0f7a 0x28d45398633040a 0x3c04a866b0fca 0x61c6b1401f803e) (w 0x28d453982bd017a 0x122c2a6866b0fca 0x358c1728b2c812b 0x28d453982bd017a)) (q (w 0x122c2a6866b0fca 0x2c00f8b0f012a 0xd8c125400b801e 0x1fac3de8a230332) (w 0x1f942bb8a350126 0x724016401f8cd6 0x28f41a68693014e 0x18cc00f866b0fca))))) (q (q (q (q (w 0xb65808198803f 0x7c47180931946 0x1ef43f28a350aee 0x28d4539866b0fd6) (w 0x2c007866b0fca 0x226451288ba803f 0x328c1ab8361188e 0x92c46888f70f6e)) (q (w 0x31c28d81950f4a 0x1c7c34987ed1446 0xd1441689330cd6 0x2c007801f11ca) (w 0x1edc5bf8200803f 0xfc42bb86791946 0x29cc3f587bd161e 0x2c33587e5146a))) (q (q (w 0x358a04ac00f003e 0x24f405e81fd00e2 0x2c3c33587e5012a 0x2c007801f07e2) (w 0x7240e581168017 0xb6c10d82dd04de 0x1d4434e8d0b0d36 0xcc15780bd06b6)) (q (w 0x19404c80e10c66 0x2c021400f8016 0x315c050400b801e 0xdc417d400f866e) (w 0x142448f401f8212 0x31f45bb81988067 0x19655789048087 0x19e633806700ed)))) (q (q (q (w 0x2d94347850b123d 0x2b61b48b82812b 0x29a059c2c10015 0x358c48388190c66) (w 0x2f60378cf28173 0x1ef449988290049 0x1f943f585090a22 0x1cc012c66b0d26)) (q (w 0x2e46798335000e 0x6dc3e940c3840a 0x34406d40c78016 0x145c651819d04a6) (w 0x22c4045877d0056 0x28d45398907120a 0x1e9406380bd0193 0x288c3f587bd0fda))) (q (q (w 0x94061866b0fca 0x1e9406380c9066a 0x1fac3f68a230f7a 0x30e061866b0fca) (w 0x344c679842d0105 0x34bc3358a110a0a 0x9400583350186 0x9610280b9066a)) (q (w 0x24146178b790059 0x1ef448388ed118e 0x1f9451a8a730fd6 0x10c68f402d8cd6) (w 0x14cc03b40c79896 0x31f45bb82b516f6 0x24cc47b84ad0e3e 0x1fac3de8c4b018e)))))) (q (q (q (q (q (w 0x28d453987e312c2 0x94016866b0fca 0x4ec09e40258186 0x357c08c8073167a) (w 0xb60a280c103ea 0xe6c03980070cb1 0x1de25f813f0946 0x9433587e5146a)) (q (w 0x31e10280b88187 0x143c55380a50365 0xd6c1c083830a22 0x32619a8a1119e6) (w 0x28d453987ef0d82 0x31c061866b0fca 0x7445fb80748187 0x128a03ac00b03aa))) (q (q (w 0x12fc09f84a7005a 0x22c6178088805b 0x1ef448388c70efa 0x1f9451a8a730fd6) (w 0x1fbc36080c9018f 0x19ac3f28a3514e6 0x326012802d0186 0x35ac19a84ef16a9)) (q (w 0x1dc063805711ee 0x29cc396802510d2 0x30c33587e5146a 0x94c17a40258192) (w 0x1de04089051a9e 0x6ec00c83350105 0x19e403b804300ae 0x1e943f587bd0116)))) (q (q (q (w 0x2042fc85fb0fda 0x56c00585770fca 0x19ac3f28a3514e6 0x118c0ba4019804a) (w 0xcfc1a983a30142 0x1f8c347869113fe 0x1f9451a85770126 0x1be02b806f0cd6)) (q (w 0x45409880b50da9 0x6440bc87690e92 0x2ac05b82131162 0x2da40fb869d05ee) (w 0x240405c808904fe 0x642a682e3004a 0x29cc3f68a2f0efa 0x22c3f28a350126))) (q (q (w 0x19ac3f587bd0cf2 0x29cc03780b30aee 0x19ac3f28a350efa 0xe0200cc0190a9a) (w 0x1f6456a821b0762 0x21c428e86c11896 0xcd43358a110fde 0x85c03bc92100df)) (q (w 0x9400c882d120e 0x36e415a80ae8033 0x33ec0cc408391e2 0x1f943f588710f7a) (w 0x2e4335802b006e 0x34bc483881911da 0x10c0378082806f 0x29cc625808b00ae))))) (q (q (q (q (w 0x1f8c51a87bd12c2 0x9433587e50fd6 0x10e00c80371a5e 0xdc021882d00ed) (w 0x6600c8d2f004a 0x9600584d303e1 0xde40a81eb11f5 0x25740a5804d11f1)) (q (w 0x53447f40438d36 0x4d4482404d9202 0x15e003868f0a12 0x1be00581af1211) (w 0x1f4c0a182631999 0x22e203bc00b01ce 0x1af449b40838836 0x1966c780650a12))) (q (q (w 0x22641a80451249 0x22e45c8abf1169 0x2b0404580f30009 0xce40038d4f103e) (w 0x19b43f189610032 0xc1437987fa800b 0xebc00c408b81ce 0x6466c8d748127)) (q (w 0x13c04540ab8126 0x2c2027c00b0b62 0xfc5fb834304be 0x27c0fc8025011e) (w 0x16c426983cd184a 0x5c201fc00b08f2 0x22e00581f30606 0xec01281471c31)))) (q (q (q (w 0x134c23c85b1027e 0x15b412d8b528077 0x7e470c817f00fe 0x134c23c85b1004a) (w 0x4a40ae803a80ff 0x134c027803f00a2 0x336400c403b8116 0x6404d80aa807f)) (q (w 0x13c2858e34809f 0x24c01f80071b36 0x13e0f58924807f 0x78408484e702b1) (w 0x1f6c01b408b933e 0x1f8c4b080190842 0x6404d8004806f 0x13e0278900800b))) (q (q (w 0x29540bd839b0431 0x1c6bd8b4d00e6 0x19ac6c7850500e6 0x64045808f807e) (w 0xeea045c08f02ba 0x26c6c780810bde 0x206045803f0032 0xfc00c81e100c9)) (q (w 0x15c040408f8102 0x22c04781dd011e 0x1af44764057807e 0x76c4b082ed1732) (w 0x139c3358c150fc6 0x2cdc4cf80f10316 0x6402b8d2f007e 0x363c3ed881e8103))))))))) (q (q (q (q (q (q (q (w 0x38f433587e312c2 0x20402b803f0136 0x19aa045c01907a6 0xfc1e9808b006e) (w 0xde040801900ae 0xfc00c8449166d 0x592040c03700ae 0x42c0868069157e)) (q (w 0x6404d8081000a 0xdc0038057007e 0x1b2002c03702ba 0x23d44828037856a) (w 0x1f8c4b080190b26 0x142c019403f8cd6 0x15e2f7880e8067 0x1b648285091431))) (q (q (w 0xafa040c373119d 0x1a340dd8a150056 0x1fbc36085090a1e 0x1b405680811422) (w 0x1cc01e808307ce 0xf633587ed145e 0x15411e807d0019 0x3041a1818107ae)) (q (w 0x187c25f80350f1e 0xe401e806d8016 0x2c00280190ef2 0x17344fa803e8073) (w 0xe0201ecd2f0c66 0x9bc07882ed17da 0x14bc00e84b704f2 0x17544348a1507de)))) (q (q (q (w 0x2584360803d097e 0x34bc33587e30fde 0x1cc2e685930072 0x240201cc0190c66) (w 0x7201ec8ff137e 0x1f641c0845104de 0x142c3468d4506b6 0x642c98a11015a)) (q (w 0x1fbc36086330b9a 0x19ac01c803d19e6 0x128a00ec073000a 0x12fc6898cbf0022) (w 0x208402740118016 0x363c282850b0022 0x1400e807300ca 0xde01b88f8803b))) (q (q (w 0x88405082110085 0x15e4010887d16ee 0x19ac3f28a3502aa 0x642c98037067a) (w 0x28d440787e312c2 0x74003866b0fca 0x146430b8252806f 0x24142ea88690056)) (q (w 0x1a3c31980368073 0xde00e80070d22 0xe42bc854d0041 0x1a445a68971006e) (w 0x1a3c3f28a35101e 0x122c00e80070cd6 0x6600580190b66 0xb8c05086e70235))))) (q (q (q (q (w 0xac6518041008e 0x231c4588039120a 0x1fb45178cf311fe 0x5545a68a35101e) (w 0x1a3c33587e50d22 0xe600e8007000a 0xb406c803700dd 0x1f942828d130072)) (q (w 0x1c00c866b0d1e 0x574005848b003a 0xd1c0074019803a 0xcd4026402d80b2) (w 0x1c51a8691169a 0x1400c89d9006f 0x13b41864019803a 0x38bc2fb8ac70c6e))) (q (q (w 0x24643048ad30916 0x203c5a680371b0e 0x1f943f58a350fa2 0x35ec335868f02aa) (w 0x7400380050032 0x661f78066800b 0x64a00dc01b0015 0x11200ec00b02de)) (q (w 0x12014c9db0052 0x1a1c002403780e2 0xf602b88348073 0x208401fc05b1195) (w 0x29c03489208083 0x2c06682051042 0x328c58082008087 0x2e7c490802b0a26)))) (q (q (q (w 0x1fac3de890f123e 0x19a43f28a3514e6 0x318c43e812a808b 0xee41af809d0af2) (w 0xce41a48347103e 0x1f943f18a3512c2 0x2cc00386690d22 0x1362658490808f)) (q (w 0x8640781ff0041 0x9544778017129d 0xea41d184930096 0x5540d084631c1a) (w 0x84059851d0d22 0x862408028802f 0x334019810d0086 0xa601b86330016))) (q (q (w 0x6c01980210089 0xa401b810d0062 0x1434380468053 0x6e014801b040a) (w 0x24841f7802b010d 0x1ef43608a7304ca 0x1f943f587ef146a 0x3a014c10d0cd2)) (q (w 0x14bc026400f80b2 0x16cc0c188f101ee 0x142c01040318016 0x43408880290062) (w 0x2c0c182050c66 0x8ea00dc0370036 0x2c07385d10a0a 0x252014c0050043)))))) (q (q (q (q (q (w 0x1401b80290466 0xce28580fc8063 0x1a82021c3ef0331 0x5bc00f81f9083e) (w 0x1401987a70202 0xce0058077060a 0xc140db8af305b1 0x1a1c00040458016)) (q (w 0xdc0028033008a 0x492000c0310036 0x3dc381869b033e 0xfbc05d80a106be) (w 0x143c41088f10056 0x8ec086850b0a22 0xc42a68005006e 0x433587ef0d82))) (q (q (w 0xc0c00540018052 0xce0e8800a8037 0x2a022c1d30015 0x3a4005404785be) (w 0x13668d800a8097 0x2a027c9d50015 0x6bc005405781ba 0x196059812a80b7)) (q (w 0x2a033c78f0015 0x344c005405580aa 0x7600e80308017 0x408685ef0111) (w 0x23c2018c029006e 0x742858821005e 0xa40008089040a 0xc4347810d006e)))) (q (q (q (w 0x142c0208924803b 0xdc018801d0d1e 0x24ea000c0010052 0x1ef4050804300b2) (w 0x143c2888347004e 0x1a443d687e50fd6 0x2d04003866f0d1e 0x24d200ec0370072)) (q (w 0xce45b28511005a 0x1a443f28a35101e 0xdc01c80070cd2 0x127c025812e804f) (w 0xcc0f68331008e 0x1a3c28280250d22 0x19242b54025800a 0x89420b8bf70c8e))) (q (q (w 0x7b45918a81002a 0x1f84033805500ea 0x5602985b3097e 0x740008027004a) (w 0x3a012c039000e 0x203c4678935041e 0x1f943488155146a 0x1a3c01b85090cd6)) (q (w 0x3e01c8007004a 0xe6c03f80e300ad 0x7426980490252 0xcc4347850500a2) (w 0x1c00080250d22 0x2d4a013c00f0072 0x193c1b78055143a 0x4c0d183d7083e))))) (q (q (q (q (w 0x14060818106ba 0x12fc03380350002 0xa41d680568053 0x7425f84a30736) (w 0x1a441988a350a0a 0x94347866b0fca 0x9c0078039000e 0x240d581be801f)) (q (w 0x21f405080650eee 0xee4631857904aa 0x260aa8007101e 0xd1c49180590141) (w 0x55401b850f0a16 0x1f9451a880f0672 0x1c00786690d22 0x2c6400c400f8072))) (q (q (w 0x4c1ec80a28033 0x1344d5801f06ae 0x74002801b009e 0x6600c8936800b) (w 0x19c62483f500c5 0x6425f80110946 0x142451a803d068e 0x35ec3f285050a22)) (q (w 0x4062866b0d1e 0xe4003800f003a 0x26c00b4001806e 0xf43e180090a9a) (w 0x3c6bd8007146a 0x433487e50672 0x142c6b44007803a 0x1401c8339000e)))) (q (q (q (w 0x161028001001e 0xdc285803f1249 0xf400280390672 0x433487e5146a) (w 0x1604c8001801e 0xe000800315a9 0xac288850f01d9 0x1cc50880051622)) (q (w 0x8c00180010046 0x1c4001c00100c2 0x44c29b8b1a800f 0x14288850f014a) (w 0x2429c8b1a8013 0x18434380970672 0xac00380030002 0xe00080611622))) (q (q (w 0x1d6400080bd0045 0x1e00080a90046 0x4011816b0015 0x17c00a40098042) (w 0x33ca005c0030012 0xec011806d01ea 0x3e0008003000e 0x187c282822d0019)) (q (w 0x4d450883250bbe 0xebc4f3872d19e6 0xd6c19a8003097e 0x3c03c8001011a) (w 0x1e0008023000e 0x1c1148b6500e1 0x1a006c0010152 0x36ec25c400f80e2))))))) (q (q (q (q (w 0xebc001401187ae 0x4840228bf6802b 0xc0425980550c9e 0x7ec6218ae31a5a) (w 0x19c31180130346 0xd425f80c101d6 0xc00680070012 0x12d2009c001002a)) (q (w 0x1541eb80110a8a 0x2400184bf075e 0x1eca008c013001a 0xe7c1df88650726) (w 0x14bc08784b5081a 0xfbc33182b90c2e 0x16c4f3820d01ee 0x25c07a81051492))) (q (q (w 0x2c343807b01b2 0x1c00184bf075e 0x24046800f001a 0x440d3801301ca) (w 0x33cc0b940078002 0x26000807301ea 0x172005cc1100d5 0x2428580f51422)) (q (w 0x1a3c000800700d6 0x1c03580090a16 0x404240078002 0x3e2f7800d800e) (w 0xc00080eb0099 0x8c0078cf28023 0x5634380138002 0x5e00a8001012d)))) (q (q (w 0x4401a8b650151 0xe00780010006 0xd243e182ef1121 0x1f341b08363068e) (w 0x2fc6de8c810aa6 0x1400b800d0122 0x1600a8001000e 0x2400280030025)) (q (w 0x3c00080090016 0x1c00a8001038a 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  intro h28 h32 h44 h50 h52 h58 h59 h61 h62 h63 h64 h107 h114 h125 h126 h190 h191
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u190 := negOk (f:=f) (i:=190) (fun eq => h190 ((endpointIff z 61 (by decide)).mp eq))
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
  have good : Claims4 f s2473765 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3899,(R u1 Z5 1),(R u1 Z5 1)⟩,Z948,Z1849,(R (R Z2800 u114 114) u126 126)⟩,⟨⟨(R u7 Z294 7),Z3984,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u71 Z1144 71),(R u57 Z2070 57),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u107 Z510 107),Z4079,(R u107 Z510 107),(R u107 Z510 107)⟩,(R (R Z1374 u89 89) u123 123),(R u125 Z2316 125),Z3470⟩,⟨(R u71 Z720 71),(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u57 Z2503 57),Z3690⟩⟩,⟨⟨⟨Z35,Z3917,Z35,Z35⟩,Z995,(R u6 Z1915 6),Z2838⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4006,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1186,Z2161,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩,⟨⟨Z565,Z4117,Z565,Z565⟩,Z1429,Z2351,Z3521⟩,⟨Z772,Z1698,Z2630,Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3941,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1053 u69 69),(R u7 Z1962 7),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u65 Z399 65),Z4029,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1269,(R u107 Z2251 107),Z3339⟩,⟨⟨(R Z628 u69 69),Z4158,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1492 32),Z2412,Z3575⟩,⟨(R u50 Z849 50),Z1749,Z2693,Z3792⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3962,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1099 70),(R u71 Z2004 71),(R u57 Z2927 57)⟩,⟨⟨Z457,Z4054,Z457,Z457⟩,(R Z1321 u122 122),Z2267,Z3390⟩,⟨(R u70 Z674 70),(R u63 (R u32 Z1543 32) 63),Z2464,Z3632⟩,⟨Z903,Z1806,(R u50 Z2754 50),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3903,(R u1 Z17 1),(R u1 Z17 1)⟩,Z957,Z1860,(R u63 Z2808 63)⟩,⟨⟨(R u71 Z301 71),Z3988,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1152 71),(R u57 Z2083 57),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u107 Z519 107),Z4085,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1409,(R u62 Z2332 62),Z3491⟩,⟨(R u71 Z729 71),(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u50 Z2560 50),Z3710⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3923,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1002,(R u6 Z1923 6),(R Z2853 u127 127)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4010,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1213 u96 96),(R (R Z2167 u105 105) u122 122),(R (R (R Z3314 u96 96) u126 126) u127 127)⟩,⟨⟨Z577,Z4132,Z577,Z577⟩,(R Z1452 u61 61),Z2366,Z3550⟩,⟨(R u1 Z795 1),(R u50 Z1707 50),(R Z2643 u113 113),Z3764⟩⟩,⟨⟨⟨Z162,Z3946,Z162,Z162⟩,(R u6 Z1063 6),(R u7 Z1973 7),Z2895⟩,⟨⟨Z424,Z4036,Z424,Z424⟩,Z1286,(R u107 Z2255 107),Z3353⟩,⟨(R u6 Z642 6),(R u62 (R u32 Z1497 32) 62),(R u107 Z2421 107),Z3591⟩,⟨(R u50 Z860 50),(R Z1772 u43 43),(R Z2697 u114 114),Z3825⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3968,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1110,Z2022,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z466,Z4059,Z466,Z466⟩,(R (R Z1345 u28 28) u59 59),Z2276,Z3425⟩,⟨Z686,(R u63 Z1550 63),Z2477,Z3645⟩,⟨Z921,(R (R Z1823 u44 44) u52 52),(R u50 Z2760 50),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3907,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z975 u28 28) u52 52),(R Z1875 u5 5),(R u63 Z2815 63)⟩,⟨⟨(R u71 Z309 71),Z3994,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1158,Z2126,(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨⟨Z532,Z4104,Z532,Z532⟩,Z1416,(R u62 Z2339 62),Z3508⟩,⟨(R u32 Z745 32),(R u1 Z1655 1),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3733⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3929,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1027 u5 5),(R u70 Z1938 70),(R Z2858 u127 127)⟩,⟨⟨(R u1 Z370 1),Z4018,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1225 57),(R u107 Z2205 107),Z3320⟩,⟨⟨Z596,Z4137,Z596,Z596⟩,Z1481,(R u63 Z2385 63),Z3563⟩,⟨(R u1 Z806 1),Z1724,Z2679,Z3780⟩⟩,⟨⟨⟨Z188,Z3950,Z188,Z188⟩,(R u6 Z1071 6),(R u7 Z1978 7),Z2903⟩,⟨⟨Z433,Z4042,Z433,Z433⟩,(R Z1294 u58 58),(R u107 Z2259 107),Z3376⟩,⟨(R u6 Z650 6),Z1513,Z2439,Z3615⟩,⟨Z873,Z1778,Z2707,Z3829⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3972,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1122 7),Z2035,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z474,Z4066,Z474,Z474⟩,Z1353,Z2281,Z3436⟩,⟨(R u7 Z695 7),Z1572,Z2485,Z3656⟩,⟨Z931,Z1831,(R u50 Z2765 50),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3911,(R u65 Z31 65),(R u65 Z31 65)⟩,Z987,(R Z1900 u69 69),(R u63 Z2823 63)⟩,⟨⟨(R u71 Z313 71),Z4000,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u32 Z1174 32),(R (R Z2141 u44 44) u58 58),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4109,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R Z1423 u96 96),(R u62 Z2343 62),Z3514⟩,⟨Z752,(R u65 Z1679 65),(R (R Z2618 u52 52) u59 59),Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3933,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1037,(R u70 Z1947 70),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u1 Z382 1),Z4024,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u57 Z1232 57),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3331⟩,⟨⟨Z607,Z4144,Z607,Z607⟩,Z1487,(R u63 Z2398 63),Z3569⟩,⟨(R u65 Z830 65),(R Z1743 u114 114),Z2683,Z3786⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3956,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1077 6),(R u71 Z1997 71),Z2909⟩,⟨⟨Z442,Z4048,Z442,Z442⟩,(R (R Z1317 u89 89) u122 122),Z2263,Z3384⟩,⟨(R u70 Z664 70),(R u32 Z1535 32),(R (R Z2458 u44 44) u64 64),Z3619⟩,⟨(R Z896 u114 114),(R u107 Z1789 107),(R Z2725 u61 61),Z3833⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3980,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1129 7),Z2054,Z3098⟩,⟨⟨(R Z500 u43 43),Z4072,(R Z500 u43 43),(R Z500 u43 43)⟩,(R (R Z1370 u89 89) u123 123),(R Z2299 u61 61),Z3443⟩,⟨(R u7 Z704 7),(R u32 Z1589 32),(R u57 (R u50 Z2493 50) 57),Z3663⟩,⟨Z939,Z1841,(R u62 (R u50 Z2770 50) 62),Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3900,(R u1 Z9 1),(R u1 Z9 1)⟩,Z950,Z1850,(R (R Z2801 u114 114) u126 126)⟩,⟨⟨(R u7 Z295 7),Z3985,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1146 71),(R u57 Z2072 57),(R Z3103 u123 123)⟩,⟨⟨Z512,Z4081,Z512,Z512⟩,Z1403,(R Z2324 u105 105),Z3472⟩,⟨(R u71 Z721 71),(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u50 Z2547 50),Z3696⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3918,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z998,(R u6 Z1918 6),Z2839⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4007,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1193,(R (R Z2164 u105 105) u122 122),Z3307⟩,⟨⟨Z574,Z4118,Z574,Z574⟩,Z1430,Z2356,Z3524⟩,⟨(R Z786 u96 96),(R u50 Z1701 50),Z2639,Z3761⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3943,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1055 u69 69),(R u7 Z1965 7),Z2890⟩,⟨⟨(R u65 Z405 65),Z4032,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1274,(R u107 Z2252 107),Z3341⟩,⟨⟨Z633,Z4159,Z633,Z633⟩,(R u32 Z1493 32),(R u107 Z2413 107),Z3577⟩,⟨(R u50 Z854 50),Z1752,(R Z2694 u114 114),Z3803⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3963,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1100 70),Z2005,(R u57 Z2928 57)⟩,⟨⟨Z459,Z4055,Z459,Z459⟩,Z1322,Z2268,Z3415⟩,⟨(R u70 Z676 70),(R u63 (R u32 Z1544 32) 63),Z2466,Z3633⟩,⟨Z905,Z1812,(R u62 Z2755 62),Z3858⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3904,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z963,Z1866,Z2810⟩,⟨⟨(R u71 Z302 71),Z3991,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1153 71),Z2117,(R (R (R u125 Z3155 125) u126 126) u127 127)⟩,⟨⟨Z521,Z4086,Z521,Z521⟩,Z1410,(R u62 Z2335 62),Z3498⟩,⟨(R u71 Z730 71),Z1640,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3712⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3924,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1003,(R u6 Z1924 6),(R Z2854 u127 127)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4015,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1215 u96 96),(R (R Z2168 u105 105) u122 122),Z3317⟩,⟨⟨Z578,Z4134,Z578,Z578⟩,(R Z1453 u61 61),Z2368,Z3555⟩,⟨(R u1 Z798 1),(R u50 Z1710 50),(R (R Z2644 u113 113) u123 123),Z3775⟩⟩,⟨⟨⟨Z163,Z3947,Z163,Z163⟩,(R u6 Z1065 6),(R u7 Z1974 7),Z2896⟩,⟨⟨Z425,Z4037,Z425,Z425⟩,(R (R Z1291 u28 28) u58 58),(R u107 Z2256 107),Z3372⟩,⟨(R u6 Z644 6),(R u62 Z1499 62),(R Z2432 u127 127),Z3593⟩,⟨(R u50 Z863 50),(R u107 Z1774 107),(R Z2699 u114 114),Z3826⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3969,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1116 7),Z2028,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z468,Z4060,Z468,Z468⟩,(R (R Z1346 u28 28) u59 59),Z2277,Z3432⟩,⟨(R u7 Z688 7),(R u63 Z1552 63),Z2482,Z3651⟩,⟨Z926,(R (R Z1824 u44 44) u52 52),(R u62 Z2761 62),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3908,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z976 u28 28) u52 52),(R Z1876 u5 5),(R u63 Z2817 63)⟩,⟨⟨(R u71 Z310 71),Z3997,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1163,Z2135,(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨⟨(R Z548 u28 28),Z4105,(R Z548 u28 28),(R Z548 u28 28)⟩,Z1417,Z2340,Z3509⟩,⟨Z746,Z1661,Z2594,Z3735⟩⟩,⟨⟨⟨Z88,Z3930,Z88,Z88⟩,(R Z1028 u5 5),(R u70 Z1940 70),Z2859⟩,⟨⟨(R u1 Z373 1),Z4020,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1226 57),(R u107 Z2214 107),Z3321⟩,⟨⟨Z599,Z4141,Z599,Z599⟩,(R u32 Z1482 32),(R u63 Z2390 63),Z3564⟩,⟨(R u1 Z811 1),Z1730,Z2680,Z3782⟩⟩,⟨⟨⟨Z189,Z3951,Z189,Z189⟩,(R u6 Z1073 6),(R u71 Z1988 71),Z2906⟩,⟨⟨Z434,Z4043,Z434,Z434⟩,(R (R Z1295 u28 28) u58 58),Z2260,Z3378⟩,⟨(R u6 Z651 6),(R (R Z1531 u96 96) u126 126),Z2444,Z3616⟩,⟨Z876,(R u107 Z1780 107),Z2713,Z3830⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3973,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1124 7),Z2043,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z480,Z4068,Z480,Z480⟩,Z1354,Z2283,Z3437⟩,⟨(R u7 Z700 7),(R (R Z1582 u96 96) u127 127),Z2486,Z3658⟩,⟨Z933,Z1835,(R u50 Z2766 50),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3912,(R u65 Z32 65),(R u65 Z32 65)⟩,Z990,(R Z1901 u69 69),(R u63 Z2824 63)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4003,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1176,(R (R Z2143 u44 44) u58 58),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4110,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R Z1426 u96 96),(R u62 Z2345 62),Z3515⟩,⟨(R u32 Z755 32),Z1693,(R (R Z2619 u52 52) u59 59),Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3934,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1041,(R u70 Z1949 70),(R Z2882 u52 52)⟩,⟨⟨(R u1 Z383 1),Z4026,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u57 Z1234 57),(R (R u107 Z2221 107) u123 123),Z3333⟩,⟨⟨Z618,Z4153,Z618,Z618⟩,(R u62 Z1488 62),(R Z2404 u43 43),Z3570⟩,⟨(R (R Z840 u89 89) u113 113),(R Z1744 u114 114),Z2690,Z3787⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3957,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1086 70),(R u71 Z2000 71),Z2910⟩,⟨⟨Z450,Z4049,Z450,Z450⟩,(R (R Z1318 u89 89) u122 122),Z2264,Z3385⟩,⟨(R u70 Z667 70),(R u63 (R u32 Z1538 32) 63),(R Z2459 u64 64),Z3620⟩,⟨Z898,Z1795,(R Z2726 u61 61),Z3835⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3981,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1130 7),Z2059,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u107 Z504 107),Z4073,(R u107 Z504 107),(R u107 Z504 107)⟩,(R (R Z1371 u89 89) u123 123),(R Z2301 u61 61),Z3445⟩,⟨(R u7 Z706 7),(R u32 Z1590 32),(R u57 (R u50 Z2496 50) 57),Z3668⟩,⟨Z942,Z1846,(R u62 (R u50 Z2771 50) 62),Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3901,(R u1 Z15 1),(R u1 Z15 1)⟩,Z951,Z1851,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R u7 Z296 7),Z3986,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1148 71),(R u57 Z2074 57),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R u107 Z513 107),Z4082,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1404,Z2329,Z3475⟩,⟨(R u71 Z723 71),(R (R u32 Z1611 32) u64 64),(R u50 Z2548 50),Z3707⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3921,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1000,(R u6 Z1920 6),Z2844⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4008,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1196,(R Z2165 u105 105),(R (R (R Z3312 u96 96) u126 126) u127 127)⟩,⟨⟨Z575,Z4119,Z575,Z575⟩,(R Z1450 u61 61),Z2360,Z3545⟩,⟨(R Z789 u96 96),Z1704,(R (R Z2641 u113 113) u123 123),Z3762⟩⟩,⟨⟨⟨Z141,Z3944,Z141,Z141⟩,Z1057,(R u7 Z1967 7),Z2893⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4033,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1275,(R u107 Z2253 107),Z3351⟩,⟨⟨(R u6 Z635 6),Z4162,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u62 (R u32 Z1494 32) 62),(R u107 Z2415 107),Z3579⟩,⟨Z856,Z1758,(R Z2695 u114 114),Z3823⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3964,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1102 70),Z2011,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z460,Z4057,Z460,Z460⟩,Z1333,Z2269,Z3417⟩,⟨(R u70 Z677 70),(R u63 Z1547 63),Z2467,Z3642⟩,⟨Z907,(R (R Z1820 u44 44) u52 52),(R u62 (R u50 Z2758 50) 62),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3905,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z973 u28 28) u52 52),Z1869,(R u63 Z2811 63)⟩,⟨⟨(R u71 Z303 71),Z3992,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1155 71),Z2122,(R u62 Z3178 62)⟩,⟨⟨Z527,Z4087,Z527,Z527⟩,Z1411,Z2336,Z3501⟩,⟨(R u71 Z732 71),(R u1 Z1644 1),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3713⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3927,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1004,(R u6 Z1925 6),(R Z2856 u127 127)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4016,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1220 57),(R Z2169 u122 122),Z3318⟩,⟨⟨Z579,Z4135,Z579,Z579⟩,(R Z1454 u61 61),(R Z2379 u126 126),Z3559⟩,⟨(R u1 Z800 1),Z1715,(R (R Z2646 u113 113) u123 123),Z3776⟩⟩,⟨⟨⟨Z164,Z3948,Z164,Z164⟩,(R u6 Z1067 6),(R u7 Z1976 7),Z2897⟩,⟨⟨Z428,Z4039,Z428,Z428⟩,(R (R Z1292 u28 28) u58 58),(R u107 Z2257 107),Z3373⟩,⟨(R u6 Z647 6),(R u62 Z1500 62),Z2435,Z3613⟩,⟨Z866,Z1775,Z2700,Z3827⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3970,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1118 7),Z2033,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z469,Z4063,Z469,Z469⟩,(R (R Z1347 u28 28) u59 59),Z2278,Z3433⟩,⟨(R u7 Z691 7),(R u63 Z1553 63),Z2483,Z3653⟩,⟨Z928,(R (R Z1825 u44 44) u52 52),(R u62 Z2762 62),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3909,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z977 u28 28) u52 52),Z1880,(R u63 Z2820 63)⟩,⟨⟨(R u71 Z311 71),Z3998,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u32 Z1168 32),(R (R Z2138 u44 44) u58 58),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4107,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1421,(R u62 Z2341 62),Z3510⟩,⟨(R u32 Z749 32),(R u65 Z1670 65),(R (R Z2615 u52 52) u59 59),Z3746⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3931,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1032,(R u70 Z1944 70),Z2862⟩,⟨⟨(R u1 Z376 1),Z4021,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1229 57),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3322⟩,⟨⟨(R Z601 u5 5),Z4142,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u62 (R u32 Z1485 32) 62),(R u63 Z2392 63),Z3566⟩,⟨Z814,Z1741,Z2681,Z3783⟩⟩,⟨⟨⟨Z190,Z3952,Z190,Z190⟩,(R u6 Z1074 6),(R u71 Z1991 71),Z2907⟩,⟨⟨Z437,Z4044,Z437,Z437⟩,Z1309,Z2261,Z3380⟩,⟨(R u6 Z653 6),(R (R Z1533 u96 96) u126 126),Z2450,Z3617⟩,⟨Z882,(R u107 Z1783 107),(R Z2721 u61 61),Z3831⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3974,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1126 7),Z2045,Z3095⟩,⟨⟨(R Z496 u43 43),Z4069,(R Z496 u43 43),(R Z496 u43 43)⟩,Z1356,Z2289,Z3439⟩,⟨(R u7 Z701 7),(R (R Z1583 u96 96) u127 127),Z2487,Z3660⟩,⟨Z935,Z1837,(R u62 Z2767 62),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3915,(R u65 Z33 65),(R u65 Z33 65)⟩,Z992,Z1905,Z2829⟩,⟨⟨Z315,Z4004,Z315,Z315⟩,(R u32 Z1178 32),Z2154,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z554,Z4114,Z554,Z554⟩,(R Z1427 u96 96),(R u62 Z2346 62),Z3517⟩,⟨(R u32 Z758 32),Z1695,Z2626,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3939,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1043,(R u70 Z1950 70),(R Z2883 u64 64)⟩,⟨⟨(R u1 Z386 1),Z4027,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u57 Z1235 57),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3335⟩,⟨⟨Z619,Z4154,Z619,Z619⟩,(R u62 Z1490 62),(R u107 Z2409 107),Z3572⟩,⟨Z845,(R Z1745 u114 114),Z2691,Z3789⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3958,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u70 Z1095 70),(R u71 Z2002 71),Z2911⟩,⟨⟨Z451,Z4051,Z451,Z451⟩,(R (R Z1319 u89 89) u122 122),Z2265,Z3386⟩,⟨(R u70 Z670 70),(R u32 Z1540 32),(R (R Z2460 u44 44) u64 64),Z3621⟩,⟨Z900,Z1799,(R Z2749 u113 113),Z3837⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3982,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u71 Z1139 71),Z2060,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z506,Z4074,Z506,Z506⟩,(R (R Z1372 u89 89) u123 123),(R Z2302 u61 61),Z3446⟩,⟨(R u71 Z714 71),(R u32 Z1595 32),(R u57 (R u50 Z2497 50) 57),Z3670⟩,⟨Z945,Z1847,Z2782,Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3902,(R u1 Z16 1),(R u1 Z16 1)⟩,Z952,Z1857,Z2806⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3987,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1150 71),(R u57 Z2081 57),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R u107 Z516 107),Z4084,(R u107 Z516 107),(R u107 Z516 107)⟩,Z1405,Z2330,Z3483⟩,⟨(R u71 Z726 71),(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u50 Z2551 50),Z3708⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3922,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1001,(R u6 Z1921 6),Z2845⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4009,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1210 u96 96),(R (R Z2166 u105 105) u122 122),(R (R (R Z3313 u96 96) u126 126) u127 127)⟩,⟨⟨Z576,Z4120,Z576,Z576⟩,(R Z1451 u61 61),Z2362,Z3546⟩,⟨Z792,(R u50 Z1705 50),(R (R Z2642 u113 113) u123 123),Z3763⟩⟩,⟨⟨⟨Z161,Z3945,Z161,Z161⟩,(R u6 Z1060 6),(R u7 Z1968 7),Z2894⟩,⟨⟨Z421,Z4034,Z421,Z421⟩,Z1277,(R u107 Z2254 107),Z3352⟩,⟨(R u6 Z638 6),(R u62 (R u32 Z1496 32) 62),(R u107 Z2419 107),Z3589⟩,⟨(R u50 Z858 50),(R Z1768 u43 43),(R Z2696 u114 114),Z3824⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3967,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1103 70),Z2016,Z3052⟩,⟨⟨Z463,Z4058,Z463,Z463⟩,(R (R Z1344 u28 28) u59 59),Z2275,Z3422⟩,⟨(R u70 Z679 70),(R u63 Z1549 63),Z2469,Z3644⟩,⟨Z919,(R Z1821 u44 44),(R u50 Z2759 50),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3906,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z974 u52 52),(R Z1874 u5 5),(R u63 Z2814 63)⟩,⟨⟨(R u71 Z308 71),Z3993,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1156 71),Z2124,(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨⟨Z528,Z4102,Z528,Z528⟩,Z1415,(R u62 Z2337 62),Z3505⟩,⟨Z739,(R u1 Z1647 1),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3715⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3928,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1025 u5 5),(R u70 Z1935 70),(R Z2857 u127 127)⟩,⟨⟨Z368,Z4017,Z368,Z368⟩,(R u57 Z1223 57),(R u107 Z2203 107),Z3319⟩,⟨⟨Z580,Z4136,Z580,Z580⟩,(R Z1475 u89 89),Z2382,Z3560⟩,⟨(R u1 Z804 1),Z1721,Z2678,Z3778⟩⟩,⟨⟨⟨Z187,Z3949,Z187,Z187⟩,(R u6 Z1069 6),(R u7 Z1977 7),Z2902⟩,⟨⟨Z431,Z4040,Z431,Z431⟩,(R (R Z1293 u28 28) u58 58),(R u107 Z2258 107),Z3375⟩,⟨(R u6 Z648 6),Z1512,Z2437,Z3614⟩,⟨Z872,(R u107 Z1777 107),Z2704,Z3828⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3971,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1120 7),Z2034,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z472,Z4065,Z472,Z472⟩,(R Z1348 u59 59),Z2280,Z3434⟩,⟨(R u7 Z694 7),Z1571,Z2484,Z3654⟩,⟨Z929,Z1828,(R u62 (R u50 Z2764 50) 62),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3910,(R u65 Z27 65),(R u65 Z27 65)⟩,Z986,Z1889,(R u63 Z2821 63)⟩,⟨⟨(R u71 Z312 71),Z3999,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u32 Z1172 32),(R (R Z2140 u44 44) u58 58),(R u63 Z3231 63)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4108,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R Z1422 u96 96),Z2342,Z3512⟩,⟨(R u32 Z751 32),(R u65 Z1673 65),(R (R Z2616 u52 52) u59 59),Z3750⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3932,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1035,(R u70 Z1946 70),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u1 Z379 1),Z4023,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1231 57),(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3328⟩,⟨⟨(R Z602 u5 5),Z4143,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1486,(R u63 Z2396 63),Z3568⟩,⟨(R u65 Z821 65),(R Z1742 u114 114),Z2682,Z3784⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3955,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1076 6),(R u71 Z1993 71),Z2908⟩,⟨⟨Z440,Z4045,Z440,Z440⟩,(R Z1316 u89 89),Z2262,Z3382⟩,⟨(R u70 Z661 70),Z1534,(R (R Z2456 u44 44) u64 64),Z3618⟩,⟨(R Z894 u114 114),(R u107 Z1786 107),(R Z2722 u61 61),Z3832⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3979,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1127 7),Z2051,Z3096⟩,⟨⟨(R Z498 u43 43),Z4071,(R Z498 u43 43),(R Z498 u43 43)⟩,Z1365,(R Z2297 u61 61),Z3441⟩,⟨(R u7 Z703 7),(R (R Z1584 u96 96) u127 127),(R u57 (R u50 Z2490 50) 57),Z3661⟩,⟨Z937,Z1839,(R u62 Z2768 62),Z3881⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3916,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z994,(R u6 Z1912 6),Z2833⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4005,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u32 Z1181 32),Z2158,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨⟨Z556,Z4115,Z556,Z556⟩,Z1428,(R u62 Z2348 62),Z3519⟩,⟨Z761,(R u50 Z1696 50),Z2627,Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3940,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1051 u69 69),Z1958,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u65 Z396 65),Z4028,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1237,(R u107 Z2250 107),Z3337⟩,⟨⟨(R Z627 u69 69),Z4155,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u62 Z1491 62),Z2410,Z3574⟩,⟨Z847,Z1746,Z2692,Z3791⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3961,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1097 70),(R u71 Z2003 71),(R u57 Z2926 57)⟩,⟨⟨Z454,Z4052,Z454,Z454⟩,(R (R Z1320 u89 89) u122 122),Z2266,Z3388⟩,⟨(R u70 Z673 70),(R u63 (R u32 Z1541 32) 63),(R (R Z2461 u44 44) u64 64),Z3629⟩,⟨Z902,Z1803,Z2753,Z3840⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3983,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u71 Z1142 71),Z2061,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u107 Z507 107),Z4078,(R u107 Z507 107),(R u107 Z507 107)⟩,(R Z1373 u123 123),(R u125 Z2305 125),Z3469⟩,⟨(R u71 Z717 71),(R u32 Z1601 32),(R u57 Z2499 57),Z3689⟩,⟨Z947,Z1848,Z2783,Z3898⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
