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
private def s2473765 : Store4 := (node (node (node (node (node (lf 286739) (lf 15906349229) (lf 16711885013) (lf 3187075)) (node (lf 401425) (lf 105015777091735) (lf 1008928926708908190) (lf 14227767313)) (node (lf 50031738707987) (lf 13356277955) (lf 486447590205374506) (lf 116561655005256)) (node (lf 99517145063587) (lf 14027432133) (lf 140754200363224) (lf 99517145063587))) (node (node (lf 565253) (lf 16040452267) (lf 136903761928345) (lf 14630821978)) (node (lf 1220629) (lf 136901614182553) (lf 9445746397716005126304) (lf 100065759117336)) (node (lf 12684861595) (lf 117111747322053) (lf 131957302050988) (lf 131956025983066)) (node (lf 127005338443943) (lf 13893198023) (lf 17249009888) (lf 127005338443943))) (node (node (lf 7379382255801213173892) (lf 132503030833321) (lf 6241869853) (lf 12080701492)) (node (lf 117110136348821) (lf 499757) (lf 61029808365607) (lf 123156577386536)) (node (lf 12819112095) (lf 13893165251) (lf 131407411994831) (lf 12819112095)) (node (lf 26391030824968) (lf 132506252353737) (lf 3293455) (lf 26391030824968))) (node (node (lf 253969) (lf 32988906012708) (lf 1008927826794610844) (lf 16107044871)) (node (lf 1253401) (lf 4228341807) (lf 136904835915977) (lf 109963377180726)) (node (lf 87046200935750735069642768) (lf 8560262138234951729288) (lf 141303419314385) (lf 87046200935750735069642768)) (node (lf 102815948431523) (lf 119311307415701) (lf 3227955) (lf 102815948431523)))) (node (node (node (lf 1335429) (lf 7449485359) (lf 15101272217) (lf 1187973)) (node (lf 1450129) (lf 104465954168982) (lf 436900847076114464) (lf 15033171985)) (node (lf 102815008776339) (lf 46734143692867) (lf 7584194667) (lf 128656283091016)) (node (lf 1368103) (lf 15906480325) (lf 1153058409375531192) (lf 1368103))) (node (node (lf 1613957) (lf 8781505959783715651750) (lf 423388948615282762) (lf 15436128358)) (node (lf 46732801122323) (lf 1531963) (lf 876643) (lf 119856968712216)) (node (lf 12684861589) (lf 954875284410613892) (lf 7584211047) (lf 131956428636256)) (node (lf 127005875298467) (lf 16040845519) (lf 3195139) (lf 127005875298467))) (node (node (lf 630801) (lf 3691421747) (lf 6510321741) (lf 12483354682)) (node (lf 1237015) (lf 103916399665325) (lf 131407277777095) (lf 16644374568)) (node (lf 12819095703) (lf 1646665) (lf 1076488969238724782) (lf 12819095703)) (node (lf 101716705222793) (lf 6107603027) (lf 3227927) (lf 101716705222793))) (node (node (lf 1302673) (lf 103366442524836) (lf 6510338127) (lf 10200743953)) (node (lf 13745371906056) (lf 105015911309487) (lf 136905372803241) (lf 126456051843126)) (node (lf 1008894837821472912) (lf 58829979623499) (lf 8892402629997261095088) (lf 1008894837821472912)) (node (lf 1053937981860438178) (lf 120960776315028) (lf 3195211) (lf 1053937981860438178)))) (node (node (node (lf 1597575) (lf 7449468967) (lf 123709622493385) (lf 12214255621)) (node (lf 3422724115) (lf 101717107974297) (lf 141302345490649) (lf 15704342545)) (node (lf 981871590655615122) (lf 5704818755) (lf 7584194637) (lf 123159530176596)) (node (lf 56628003282983) (lf 6375989323) (lf 15705260218) (lf 56628003282983))) (node (node (lf 581639) (lf 7583703087) (lf 14967070923) (lf 2031621)) (node (lf 46732801187861) (lf 855787295844155546) (lf 6913024035) (lf 131951596797976)) (node (lf 4228128799) (lf 56630151028807) (lf 7449960527) (lf 16644882534)) (node (lf 8486322021408760414342) (lf 53331750395977) (lf 3350935) (lf 8486322021408760414342))) (node (node (lf 1286289) (lf 3959873587) (lf 123709890978005) (lf 14228185172)) (node (lf 100615985504407) (lf 1564735) (lf 130857454854342) (lf 116560312827956)) (node (lf 1318945) (lf 43985364631560) (lf 508967238280806448) (lf 1318945)) (node (lf 8560118005452542083208) (lf 6107586579) (lf 3227943) (lf 8560118005452542083208))) (node (node (lf 1433735) (lf 846777897163456660) (lf 12913153249393756454942) (lf 12080021521)) (node (lf 101715631349909) (lf 105015844126878) (lf 1117024664621465768) (lf 109963645616186)) (node (lf 11208532131) (lf 12175328513094859710530) (lf 811091) (lf 11208532131)) (node (lf 4094009381) (lf 14966907031) (lf 3211601) (lf 4094009381)))) (node (node (node (lf 873787397950718084) (lf 12819243183) (lf 136903762026649) (lf 13422862408)) (node (lf 10134659219) (lf 136901614297241) (lf 141302345474209) (lf 2031633)) (node (lf 4093911069) (lf 5704884293) (lf 892973) (lf 16644735060)) (node (lf 88859811084653856798556166) (lf 7449862223) (lf 770110) (lf 88859811084653856798556166))) (node (node (lf 1630343) (lf 7583703081) (lf 53332555817037) (lf 10201653272)) (node (lf 117108525670547) (lf 33539064504349) (lf 6577225764) (lf 102265856147496)) (node (lf 6375596055) (lf 127007083520195) (lf 110620845065368920025317422) (lf 6375596055)) (node (lf 26391030841380) (lf 101553901283135817486237712) (lf 3162383) (lf 26391030841380))) (node (node (lf 1417373) (lf 3959840787) (lf 123709890928797) (lf 15033491552)) (node (lf 10671546515) (lf 516151) (lf 130857387475110) (lf 128654940913716)) (node (lf 2214830105) (lf 128107132035269) (lf 141303419363561) (lf 2214830105)) (node (lf 58827831894059) (lf 46734747664404) (lf 3260715) (lf 58827831894059))) (node (node (lf 1695919) (lf 30239925518358) (lf 15101321423) (lf 12482723857)) (node (lf 7969822190145161560200) (lf 4026925088) (lf 1925227) (lf 126456320278586)) (node (lf 3557072931) (lf 5436448843) (lf 141303956185305) (lf 3557072931)) (node (lf 12685025453) (lf 122060287819926) (lf 3285391) (lf 12685025453))))) (node (node (node (node (lf 548899) (lf 1433647) (lf 14564368537) (lf 3219847)) (node (lf 663569) (lf 101717107859607) (lf 1843297) (lf 14228267092)) (node (lf 10404224882845128286226) (lf 13624713411) (lf 1071986469458493610) (lf 119860189937736)) (node (lf 99517413499043) (lf 14832771277) (lf 140754200363192) (lf 99517413499043))) (node (node (lf 1122437) (lf 12819226791) (lf 9150593986187708924056) (lf 15033171973)) (node (lf 15944596496403) (lf 833265998702641304) (lf 9445746397715736690848) (lf 102264782405656)) (node (lf 10805813397) (lf 7822338331541218279556) (lf 130307833036972) (lf 16644784218)) (node (lf 127005875314855) (lf 16040714443) (lf 17248944352) (lf 127005875314855))) (node (node (lf 7379454313395251101828) (lf 797232803100295312) (lf 53332555767885) (lf 12214255623)) (node (lf 6641530511650192507012) (lf 499741) (lf 60480052543558) (lf 126455112319016)) (node (lf 14966595743) (lf 15503777987) (lf 131407411994799) (lf 14966595743)) (node (lf 128105521160359) (lf 8265082710607389065360) (lf 3326223) (lf 128105521160359))) (node (node (lf 385041) (lf 32988906012692) (lf 1826911) (lf 16107233392)) (node (lf 18143619768341) (lf 4228341791) (lf 136904835915945) (lf 116560447045686)) (node (lf 123705863954585) (lf 8560262142083443769480) (lf 141303419314353) (lf 123705863954585)) (node (lf 129204227498147) (lf 121510330671253) (lf 3195205) (lf 129204227498147)))) (node (node (node (lf 1597573) (lf 4228243499) (lf 16711885001) (lf 10201636888)) (node (lf 1712273) (lf 101167352037526) (lf 53332622835744) (lf 15033573472)) (node (lf 120407194820755) (lf 4899512387) (lf 893035) (lf 131954818023496)) (node (lf 30239321546787) (lf 5436465227) (lf 1925339) (lf 30239321546787))) (node (node (lf 73735) (lf 1450033) (lf 423388948615282714) (lf 15704342533)) (node (lf 29139004497941) (lf 279256166205636650) (lf 811075) (lf 123155503644696)) (node (lf 14832345237) (lf 954875284611965060) (lf 7584211023) (lf 16644833376)) (node (lf 127005875364007) (lf 8781650092566125297862) (lf 3219847) (lf 127005875364007))) (node (node (lf 237573) (lf 3959857203) (lf 6510321693) (lf 13422362631)) (node (lf 30238650343447) (lf 103916399665309) (lf 131407277777063) (lf 100067638165556)) (node (lf 14966579351) (lf 44535120453701) (lf 1974385) (lf 14966579351)) (node (lf 6789194545579406164104) (lf 5704933443) (lf 3195163) (lf 6789194545579406164104))) (node (node (lf 1433745) (lf 103366442524820) (lf 6510338079) (lf 10201735192)) (node (lf 17593863946248) (lf 105015911309471) (lf 132506789159081) (lf 128655075131446)) (node (lf 1335331) (lf 58829979639883) (lf 9445818464107209818288) (lf 1335331)) (node (lf 1053944578930204834) (lf 118761551593620) (lf 3293515) (lf 1053944578930204834)))) (node (node (node (lf 1335443) (lf 7449600047) (lf 136904298930389) (lf 12214902838)) (node (lf 5570207763) (lf 136901614297269) (lf 141302345490641) (lf 15704662122)) (node (lf 1286173) (lf 46734412161093) (lf 7584194605) (lf 126458065109076)) (node (lf 56628540153895) (lf 7449731147) (lf 7449862207) (lf 56628540153895))) (node (node (lf 1122439) (lf 3288703017) (lf 999920078253801626) (lf 2031749)) (node (lf 83417800140907063963435012) (lf 1548349) (lf 7315431461) (lf 16644243480)) (node (lf 6375612447) (lf 12027628456416746422278) (lf 7449960495) (lf 131957099724906)) (node (lf 8486322024707295297670) (lf 62127843418185) (lf 3178765) (lf 8486322024707295297670))) (node (node (lf 1417361) (lf 3691405347) (lf 121510733455565) (lf 14630469639)) (node (lf 10671562903) (lf 4228341815) (lf 130857454854310) (lf 119858847760436)) (node (lf 2214846489) (lf 43985364615176) (lf 508967238280806448) (lf 2214846489)) (node (lf 8560118009301034123400) (lf 1744981) (lf 3309863) (lf 8560118009301034123400))) (node (node (lf 1695879) (lf 1499191) (lf 15101321435) (lf 12080783412)) (node (lf 7969714099905612644488) (lf 4161241136) (lf 1080992019110232232) (lf 116560715481146)) (node (lf 93469629776035) (lf 981897982156300482) (lf 811059) (lf 93469629776035)) (node (lf 11879686315) (lf 14899937478) (lf 3260753) (lf 11879686315)))) (node (node (node (lf 1089541) (lf 16040468655) (lf 136904298930377) (lf 14227767301)) (node (lf 10403094675) (lf 101716973658265) (lf 9445746397716005191888) (lf 2031761)) (node (lf 3394471143134332141588) (lf 97926090784102505085681668) (lf 132507057873101) (lf 123159932829786)) (node (lf 100616656707747) (lf 14027448523) (lf 7382745150) (lf 100616656707747))) (node (node (lf 40134926082057) (lf 91882494582086001678942224) (lf 6510321755) (lf 11274616839)) (node (lf 117110136283283) (lf 4094124085) (lf 59380205125668) (lf 109962437656616)) (node (lf 6375858207) (lf 13893181639) (lf 132507192090855) (lf 6375858207)) (node (lf 216195324652584968) (lf 132505178595529) (lf 3211535) (lf 216195324652584968))) (node (node (lf 1679517) (lf 92484965266054652776169490) (lf 8265136760400524181660) (lf 15435874311)) (node (lf 12282159251) (lf 516143) (lf 136905372803303) (lf 131953475846196)) (node (lf 53328528777241) (lf 128107668906181) (lf 141303419363537) (lf 53328528777241)) (node (lf 10994520702001000833058) (lf 414377900465750036) (lf 3309867) (lf 10994520702001000833058))) (node (node (lf 927837191354318982) (lf 34088551759894) (lf 15101321375) (lf 12483436602)) (node (lf 1269787) (lf 4765294659) (lf 61030076801099) (lf 128655343566906)) (node (lf 3020234789) (lf 5167996997) (lf 141303956185273) (lf 3020234789)) (node (lf 15906250925) (lf 14899789974) (lf 3309935) (lf 15906250925))))) (node (node (node (node (lf 9518817198302440767492) (lf 3288719399) (lf 15101272265) (lf 1089543)) (node (lf 1187977) (lf 105015642742935) (lf 53332622934096) (lf 14630469649)) (node (lf 10404368998033204142098) (lf 13624729795) (lf 1941613) (lf 123158724870216)) (node (lf 99517413531813) (lf 15906513101) (lf 140754200232120) (lf 99517413531813))) (node (node (lf 1220741) (lf 16040452263) (lf 1794139) (lf 15033475168)) (node (lf 29138736029715) (lf 1116994424628641944) (lf 9445746396616225063072) (lf 109961363914776)) (node (lf 12684894365) (lf 918844288368394372) (lf 1957999) (lf 126458870415456)) (node (lf 100617059360931) (lf 14966972615) (lf 3162371) (lf 100617059360931))) (node (node (lf 237585) (lf 1080961229026328720) (lf 6510321749) (lf 12214919222)) (node (lf 7822122132367603810436) (lf 4094074925) (lf 60480052543526) (lf 128654135607336)) (node (lf 10671579287) (lf 15503843527) (lf 1080995317913600174) (lf 10671579287)) (node (lf 128104447402121) (lf 8855378520966094717072) (lf 3195157) (lf 128104447402121))) (node (node (lf 647185) (lf 32988905898004) (lf 53332690034767) (lf 2031623)) (node (lf 18143619768329) (lf 4228309039) (lf 128108608430249) (lf 119858981978166)) (node (lf 725166411895472272) (lf 8560262142083443753096) (lf 9445818464107210014928) (lf 725166411895472272)) (node (lf 102816082649251) (lf 120960776315076) (lf 3227975) (lf 102816082649251)))) (node (node (node (lf 1204359) (lf 7449468971) (lf 14564270233) (lf 11275378728)) (node (lf 1543675923) (lf 104465886920854) (lf 53332488618016) (lf 15435874321)) (node (lf 120409073901723) (lf 46734412128323) (lf 7315742765) (lf 16644636744)) (node (lf 56627600613411) (lf 6376005711) (lf 1925307) (lf 56627600613411))) (node (node (lf 188423) (lf 3288719401) (lf 414381199000682522) (lf 16107044869)) (node (lf 46731190542357) (lf 279256166205636634) (lf 811043) (lf 126454038577176)) (node (lf 14832607389) (lf 1630279) (lf 7584210991) (lf 128658296356966)) (node (lf 6715398561535624495238) (lf 1712209) (lf 3227907) (lf 6715398561535624495238))) (node (node (lf 630813) (lf 3557187619) (lf 6241820749) (lf 13422878792)) (node (lf 10256524826167014998022) (lf 103916332482716) (lf 128108608413863) (lf 102266661453876)) (node (lf 14966841503) (lf 44535120453641) (lf 62129789829200) (lf 14966841503)) (node (lf 8560118009301034123428) (lf 5704933395) (lf 3277083) (lf 8560118009301034123428))) (node (node (lf 1695889) (lf 101167217803412) (lf 6376087631) (lf 11274616849)) (node (lf 17593863929864) (lf 105015844192430) (lf 136904835670185) (lf 131953610063926)) (node (lf 2617548835) (lf 58829979607107) (lf 9445818464106941382832) (lf 2617548835)) (node (lf 3020251173) (lf 120960574849172) (lf 3342667) (lf 3020251173)))) (node (node (node (lf 1597587) (lf 11879702699) (lf 123709622493337) (lf 12482723845)) (node (lf 1812127763) (lf 101717107875993) (lf 141302345490593) (lf 16107044881)) (node (lf 2214830107) (lf 5167980613) (lf 7584194605) (lf 128657088397396)) (node (lf 56628540137507) (lf 6375989319) (lf 901214) (lf 56628540137507))) (node (node (lf 1237127) (lf 62125695672361) (lf 1810525) (lf 1187975)) (node (lf 83418980732527781374738436) (lf 4094124085) (lf 7248560196) (lf 98967321215016)) (node (lf 4228112411) (lf 12027736546106338197510) (lf 7449927759) (lf 16644915306)) (node (lf 1384489) (lf 62128917192777) (lf 3195149) (lf 1384489))) (node (node (lf 1679505) (lf 3691405331) (lf 121510733455517) (lf 14630838362)) (node (lf 12282175639) (lf 516155) (lf 1071984270166769830) (lf 123157382692916)) (node (lf 53328528793625) (lf 128106595147973) (lf 62129789599792) (lf 53328528793625)) (node (lf 8560118009301034107016) (lf 50583239802948) (lf 3162411) (lf 8560118009301034107016))) (node (node (lf 1433759) (lf 34088551858214) (lf 123710025195727) (lf 12214255633)) (node (lf 7969822186296669536392) (lf 4161241120) (lf 1117020816129196200) (lf 119859250413626)) (node (lf 1351717) (lf 1053955576194228418) (lf 679987) (lf 1351717)) (node (lf 12684992683) (lf 14899937430) (lf 3318163) (lf 12684992683)))) (node (node (node (lf 172037) (lf 11745452199) (lf 123709622395033) (lf 14228168788)) (node (lf 10403111059) (lf 136901614280873) (lf 8302034753247350751392) (lf 92369177608216)) (node (lf 10805813403) (lf 117111478853827) (lf 132507057873069) (lf 126458467762266)) (node (lf 127004935774371) (lf 14027448519) (lf 7382745150) (lf 127004935774371))) (node (node (lf 110512261243017) (lf 132503030849709) (lf 53332555816989) (lf 11275395112)) (node (lf 117108525703317) (lf 4094074909) (lf 7248314404) (lf 116559507521576)) (node (lf 10805829787) (lf 127007486189767) (lf 132507192058063) (lf 10805829787)) (node (lf 22542538801160) (lf 132506252353743) (lf 3244303) (lf 22542538801160))) (node (node (lf 1679533) (lf 1482805) (lf 1008927827197264028) (lf 15436144742)) (node (lf 12282224791) (lf 516127) (lf 132506789404873) (lf 16644472884)) (node (lf 6509830173) (lf 128106595131529) (lf 141303419347177) (lf 6509830173)) (node (lf 10994736874783114616866) (lf 50583239688212) (lf 3178801) (lf 10994736874783114616866))) (node (node (lf 139273) (lf 279253416822489110) (lf 14967070927) (lf 13422362641)) (node (lf 50029725442067) (lf 5033730115) (lf 495455339820105802) (lf 131953878499386)) (node (lf 3557105701) (lf 13758980293) (lf 141303956054201) (lf 3557105701)) (node (lf 12684992677) (lf 15101272277) (lf 3342703) (lf 12684992677))))) (node (node (node (node (lf 1204357) (lf 4228259887) (lf 16711950553) (lf 1089553)) (node (lf 1319057) (lf 104465954168998) (lf 53332622934048) (lf 14630920282)) (node (lf 87421711769747) (lf 1613893) (lf 7584194667) (lf 126457259802696)) (node (lf 774711505958748292) (lf 14832738501) (lf 136904768684216) (lf 774711505958748292))) (node (node (lf 1351813) (lf 16040583343) (lf 52232909905947) (lf 15435874309)) (node (lf 46730922074131) (lf 1116994424494424216) (lf 843875) (lf 116558433779736)) (node (lf 14832378013) (lf 954873085387358340) (lf 7584211051) (lf 128657893703776)) (node (lf 127005338427555) (lf 16040714439) (lf 3187075) (lf 127005338427555))) (node (node (lf 368657) (lf 1080961228892078224) (lf 53332555767837) (lf 12482723847)) (node (lf 7822230220957683957892) (lf 4094074909) (lf 56631426072614) (lf 131952670539816)) (node (lf 12819095707) (lf 8486430125394151096454) (lf 1080995317645164718) (lf 12819095707)) (node (lf 128105521160357) (lf 8855446076609906966672) (lf 3227925) (lf 128105521160357))) (node (node (lf 9961593105864873607174) (lf 101716973625493) (lf 6510338139) (lf 2031751)) (node (lf 144128933447761928) (lf 4228309023) (lf 136905372803273) (lf 123157516910646)) (node (lf 1008894837821505680) (lf 1663051) (lf 9445818464107210014896) (lf 1008894837821505680)) (node (lf 129204361715875) (lf 990910679573102740) (lf 3342663) (lf 129204361715875)))) (node (node (node (lf 1335431) (lf 4228243495) (lf 16711884953) (lf 12080685108)) (node (lf 1812111379) (lf 101717107974313) (lf 141302345490653) (lf 15436226662)) (node (lf 837756402579759250) (lf 5167947843) (lf 925805) (lf 119860995244116)) (node (lf 30239724216359) (lf 7449747535) (lf 1794235) (lf 30239724216359))) (node (node (lf 319495) (lf 62125695688745) (lf 14967087323) (lf 16107217008)) (node (lf 46732801155093) (lf 270248416591036442) (lf 7181492323) (lf 128653061865496)) (node (lf 1302559) (lf 56629748359235) (lf 7449960551) (lf 131956831289446)) (node (lf 8486285992611741450374) (lf 53331750412361) (lf 3293443) (lf 8486285992611741450374))) (node (node (lf 9887797121271134814212) (lf 3557187603) (lf 6241820701) (lf 14227767303)) (node (lf 10268893331) (lf 103915929829532) (lf 131407143297191) (lf 109963242962996)) (node (lf 8191210140627843104918) (lf 40136872591368) (lf 62129789829168) (lf 8191210140627843104918)) (node (lf 8560081976655523119240) (lf 6107586627) (lf 3277089) (lf 8560081976655523119240))) (node (node (lf 1302663) (lf 103366241058964) (lf 6376087583) (lf 11275477032)) (node (lf 88520954929301) (lf 105015844192414) (lf 1117024664621465800) (lf 16644489270)) (node (lf 2885984291) (lf 12175256455500821782594) (lf 9445818463007429755056) (lf 2885984291)) (node (lf 3288703013) (lf 14967054487) (lf 3178833) (lf 3288703013)))) (node (node (node (lf 1597603) (lf 11879702695) (lf 136903762026697) (lf 12483338298)) (node (lf 3422773267) (lf 136901614297257) (lf 141302345474265) (lf 16107315312)) (node (lf 1946378261) (lf 5704851525) (lf 893005) (lf 131955623329876)) (node (lf 88858040197222780681601030) (lf 7449731143) (lf 901182) (lf 88858040197222780681601030))) (node (node (lf 1368199) (lf 7583703085) (lf 53332555817045) (lf 10200743943)) (node (lf 117108257235091) (lf 499771) (lf 7248560164) (lf 100066832859176)) (node (lf 6375596059) (lf 13490512067) (lf 7449927727) (lf 16644964464)) (node (lf 26940786663461) (lf 101553310987325458780586000) (lf 3244301) (lf 26940786663461))) (node (node (lf 1286277) (lf 3959840803) (lf 123709890928845) (lf 15033171975)) (node (lf 100615985488019) (lf 4228309023) (lf 127558852591782) (lf 126455917625396)) (node (lf 6509830175) (lf 128106595147913) (lf 62129655382064) (lf 6509830175)) (node (lf 1400875) (lf 50583239802900) (lf 3195179) (lf 1400875))) (node (node (lf 1695903) (lf 34088551858198) (lf 123710025195679) (lf 12215001142)) (node (lf 7969822190145161576584) (lf 4161142816) (lf 1117024664621220008) (lf 123157785346106)) (node (lf 2751766563) (lf 1679437) (lf 6577340466) (lf 2751766563)) (node (lf 11879686309) (lf 14497136790) (lf 3342687) (lf 11879686309)))) (node (node (node (lf 303109) (lf 12819226795) (lf 136904298930329) (lf 14630469637)) (node (lf 84672462880915) (lf 136901614280857) (lf 9445746397716005191840) (lf 98966247473176)) (node (lf 10537361557) (lf 117111747289283) (lf 131957302051020) (lf 128657491050586)) (node (lf 100617059377319) (lf 14966989007) (lf 141303956250849) (lf 100617059377319))) (node (node (lf 6198790635083801870468) (lf 132503030849705) (lf 6241869909) (lf 12080021511)) (node (lf 117110136316053) (lf 499765) (lf 1892455) (lf 119858042454056)) (node (lf 10805829783) (lf 15503794375) (lf 132507192058031) (lf 10805829783)) (node (lf 26391030841352) (lf 132506252353741) (lf 3260687) (lf 26391030841352))) (node (node (lf 918828892453732484) (lf 29140480991253) (lf 995415378645057692) (lf 15704342535)) (node (lf 6715326495144419672198) (lf 4228341815) (lf 132506789404841) (lf 102266795671606)) (node (lf 6509830169) (lf 8560262142083443769540) (lf 132507057856721) (lf 6509830169)) (node (lf 102816082665643) (lf 121510599237829) (lf 3211569) (lf 102816082665643))) (node (node (lf 270353) (lf 105015777091751) (lf 14967070879) (lf 13422960712)) (node (lf 50031738740763) (lf 5570601027) (lf 495455339820105770) (lf 16644522042)) (node (lf 3557138469) (lf 14832738507) (lf 136904835801273) (lf 3557138469)) (node (lf 15906218149) (lf 14564368585) (lf 3252619) (lf 15906218149))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9b239cc0bf07d5 0x2ec1f5473b8302 0x1cfe06a83f68e7b 0x16ea3a0c5bb00cd) (w 0x1403385a90c06 0x1d1618b87048e87 0x165a3a3c33f07e5 0x18042d9474985be)) (q (w 0x1d2e002804f0b4a 0x1694002474d8162 0x13c2d585b48b4b 0x1c423a7c5bb0b6b) (w 0x64c13a47458e8a 0x1aac05786d48ea3 0x1d56113807a8ea7 0x13f6254850b09f9))) (q (q (w 0x1d5e0ce84e309ad 0x1d66254850709fd 0xfd23aac3a70ea9 0x12ac002475b8802) (w 0x15da2d5c5ab0b52 0x129c25b475d8792 0x1d8618b84b88ebf 0x1d8e12582bb04c1)) (q (w 0x17662e685f90bb1 0x136c3b2c59f0b01 0xa2a3b4c4070ecf 0xffc1fb476b8526) (w 0x17962ff85e48edb 0x1db23b7c33f09ad 0x17fc2e8476d867e 0x1dc625384b88ba3)))) (q (q (q (w 0xfda3b9c29d0b0d 0xa3c1454775865a 0x1de623185988eef 0x11fc1fd477b87ea) (w 0x1dfe23385988efb 0xa2a3c0c44507b9 0x10042c247838346 0x1e1e20085868f0b)) (q (w 0xa223c4c31f07c9 0x180c2e5478b8526 0x19c08285bb0b97 0x16641cc85968b77) (w 0x1e3e27687728f1b 0xfd23c8c4e70b01 0x118c2ca479388e6 0x1e5e1c785948f2b))) (q (q (w 0x16723ccc2930b09 0x16023cdc46d0a62 0x88c03d479d89b6 0x1e8623384868f3f) (w 0x13423bbc1a30eed 0x68c26947a3867e 0x129c29484c48f4b 0x1ea625384c68f4f)) (q (w 0x14a43d5c4a70985 0x8400f87708f5b 0x1ebe234859a8ee3 0x1ec60a6822305e1) (w 0x161a3d9c5350b29 0x3243bd47b58526 0x1ede18083468ef7 0x170a3b8c7710c4d))))) (q (q (q (q (w 0x1e022d8c0670b62 0x1e5a2e1c021003a 0x136c3b84781871a 0x1e5e11c81c08ee3) (w 0x118c3dcc2d90b31 0x1ef620785868f77 0x134a3dfc29f0b09 0xb642cb47c18312)) (q (w 0x3da3e2c5250f87 0xb442cc4495892a 0x1f2629e84d08f8f 0x1f2e23c833b07f1) (w 0xa2a3e6c5250b2d 0x86c2b247cf8336 0x14942ca47d18ade 0x1f5619f83f68fa7))) (q (q (w 0x13423ebc5710ec1 0x101c25147d9867a 0x1f6e043808b0d16 0x1c123eec3870651) (w 0x6b23efc40b080e 0xd0c26884d70a7e 0x37403d41ad802e 0x13441fd853f0a7a)) (q (w 0xc8a3f0c343035a 0xd143e44323870e 0x14fc0d384d28f93 0x1f960d181d28fc7) (w 0x1f9e0b8828304d9 0x1fa6181837d0651 0x14e42e085f50bf5 0xc5c25a45fb80ce)))) (q (q (q (w 0x1fb605782628fd7 0xf5a2d2c5a70b49 0x16cc02745a7815e 0x1fbe0af80ea8b67) (w 0x13123f8c2b505e9 0x2ac13147f38a5e 0x1fde29787c28feb 0xbca3fcc24904ed)) (q (w 0x19a0f7c1f103de 0xb6413a41f18e9e 0x1fee0af82f88e9f 0x1ff61da85270a99) (w 0xa322d4c6030b51 0x141c25a47ff85a2 0xb6413b48018952 0xf2c1e6874a9007))) (q (q (w 0x201e0c984c6900b 0xfb621a830707d9 0x12d2404c2d304ed 0xa5c0ea4315862a) (w 0x155a0eac089010a 0xed42a6480b876a 0x203e1498268901b 0x1d3a408c2d10b2d)) (q (w 0x5d413648138492 0x205e29784c2902b 0x12da3bfc2d50efd 0x149c2ca48198952) (w 0x207616a85969037 0x160a40fc1a909ad 0xa5c3f24821853a 0x209604480851047)))))) (q (q (q (q (q (w 0x153a413c31707a9 0x57c24348298472 0x20b611c81be9057 0x144230847308bd) (w 0x36c062482f80aa 0x20c6028860901aa 0x1662419c0d501ed 0x1ee433b483585aa)) (q (w 0x20e60be8260906f 0x121241dc5290b29 0x64c262483d876a 0x21062058586907f) (w 0xcfc270840b06c5 0x211604580851087 0x1d7a423c40f0f7d 0x924130484982fa))) (q (q (w 0x1dd606487749097 0x354426c29901ed 0x1602427c087010a 0x163434948518b46) (w 0x141442448539036 0x160426d856b0d1e 0x120242ac08b0112 0x21542cf8857885e)) (q (w 0xb5433d88530d2e 0x19bc2ca85990a4a 0x1a414982970ce6 0x20bc200846300da) (w 0x1614247885690a7 0x1b4034840110a6 0x3e2417c69b105e 0x118c41b4853817e)))) (q (q (q (w 0x1064429482f905e 0x20de0438085053e 0x20aa42ac52f0b29 0x100434d485788ce) (w 0x116e028805508b6 0x20622dec5bd00cd 0x1f6c34d48598a0e 0x20bc22d8483092e)) (q (w 0x125e168828688b7 0x5cc33b81a30cdd 0x75c0ba82d90472 0x1d6425b85970a9e) (w 0x163434984a90a4e 0xc941f580990032 0x18d402a88450686 0x67426941d78c12))) (q (q (w 0x149411c866f09c6 0x2642cb82f30032 0x19ec1f582d5056e 0x21141a181d7064a) (w 0x143c19687ad0d1e 0x167c3ad869707e6 0x128c30486350d36 0x21c028805508ba)) (q (w 0x117c417808b08b6 0x12320ebc05100aa 0xf7222dc3b502be 0x37c1fd445f862e) (w 0x15322a7c0150686 0x162c34946098a1e 0x19ea3d6c52f0c6b 0x216e16f87db8b1e))))) (q (q (q (q (w 0xbd242ec3ff0e8d 0x163c33d82b705aa 0x213c335868b02be 0x14402a84610802) (w 0x1f6a42fc69b03ae 0xafc05782630496 0x9ac2c782cc8fb7 0x1443ed86730526)) (q (w 0x213c418866b00a6 0x1144203868307ea 0x1a6c0eb882f10be 0x1a5c29386348fb7) (w 0x128c2cf82d90b2e 0x21c028805508c2 0x75c3ed86770116 0xbd231ac82f0d36))) (q (q (w 0x57c2c7867b056e 0x20dc335867710b6 0x1144345869b0fb6 0x1fe231ac1d70c6a) (w 0x20c62c7867b05be 0x19ca41bc2d90ff1 0xfd406486351062 0x1f6c33b81d7105e)) (q (w 0x100420384608c6b 0x18d434d805100aa 0x18d611c855688c3 0x16e2339c30306e9) (w 0x12a439645b98c02 0x10041f447db894e 0x92c12486de9063 0x217e205879090b7)))) (q (q (q (w 0xfaa430c3c9104d 0xf52431c0250052 0xdc3cf48658792 0x219e27488208f3f) (w 0x21a612882d304e9 0xf0a435c4a70fd5 0xadc37d4385870a 0x9a409480c490db)) (q (w 0x534178486f84da 0x8e416a82f290e3 0xbbc03a82ec90e7 0x5240a6875a85db) (w 0x21d60d4828c85df 0xc6a43bc1a3050d 0xc6e25b84bd0956 0x147e28f805d0a41))) (q (q (w 0x161a290c4ed1081 0x119c2ca487989da 0x13b4205858890f7 0x178e30185e290fb) (w 0x16122d4c5a90009 0x10ec387487f880e 0x220e23585989103 0x84413a488585ce)) (q (w 0x16e403342118426 0x146c28e805e8b73 0xb3e02e82ce8a37 0x91228ec15f05e9) (w 0xa43f441f383e6 0x19ce1be86728fd3 0xcaa0c3c027030d 0xa4192432b8052))))))) (q (q (q (q (q (q (w 0xca60148328864b 0x6ca0d7c037035d 0xdc0d841b3806e 0x59e04381668363) (w 0x37a122c0890489 0xe43aa40df806a 0x10601980408eab 0x5a201fc033007d)) (q (w 0x21c0b24169810e 0x91e044824682cb 0x31a121c0890485 0x9406240c7804a) (w 0x30e01280c2818b 0xf1a1e2c08b0789 0x22c1e143c78116 0x10e01980428787))) (q (q (w 0xd1a193c029064d 0xa43ee43478072 0x209627188248fbb 0x1eda014c0290645) (w 0x103c42743238072 0xe1604583848f6f 0x2ca0f9c08903e5 0x20c1dc40b3803a)) (q (w 0xede04183b68773 0xcca19ac0310669 0xbc0cb43338062 0x6660178198832f) (w 0x58205ac01d0169 0x20411d416180fe 0x33601680cc8477 0x6b22a7c0110a9d)))) (q (q (q (w 0x443f041ad8022 0x16b62d680048fc3 0x13a002c5af0009 0x16fc033404f8b6e) (w 0x19e2e080668b5f 0x175212dc5e104b5 0x180c2e245b78c02 0x170630185d68b7f)) (q (w 0x171a2e2c6030bd1 0x17fc2e445c78bfe 0x16b62ff85ac8b93 0x17ca12dc5ff04b5) (w 0x17e42d745d58bf2 0x175e2fa85ea8b5f 0x19a002c5f50009 0xd400c40678bea))) (q (q (w 0x1ce0398018806b 0x62019c0330031 0xe400c4037806e 0x1be03780188073) (w 0x62038c0710031 0x192400c45e18caa 0x17ae31e80188bd3 0x622f9c65d0031)) (q (w 0x190400c45f58c72 0x17fe32680188bf3 0x62300c6670031 0x191400c46038cb2) (w 0x18f632880188c73 0x1ea00cc6630031 0x3c03d400d801a 0x46008807a801f))))) (q (q (q (q (w 0xfa020c0230081 0x8c021403f8046 0x1ee10a81f28087 0x1782019c0230065) (w 0x185c2f441f38c42 0x178630685ea842b 0x17d22f4c6290be5 0x183c2fc45eb8c16)) (q (w 0x17d630c85fe8be7 0x180a2fcc6330c01 0x184c31c45ff8c4a 0x180e30e863c8c03) (w 0x1d7a00cc62f0031 0xb4c3a8461782f6 0xb4c179462184a2 0x18f627085868c73))) (q (q (w 0x7f40c34641882e 0x1d8a322c26d04d6 0xa64365464982fa 0xdc26c464d8d3e) (w 0x16c08746518072 0x196606d82888cab 0x19761f5812b07c9 0x1b72331c6490d95)) (q (w 0x199e36486ff0c92 0x9b2021c0850085 0xfda3afc027004a 0x1d40a585470992) (w 0x1662427c3a90902 0x142c399488785be 0x12a425a48898a1e 0x22363dc86de9117)))) (q (q (q (w 0x223e3ed850b0969 0x221c376881b0dd5 0x223641a888c9123 0xfda3f9c4af0fe5) (w 0x1362449c039006a 0x8940b94895834e 0x142c37548978442 0x226e15b82f29133)) (q (w 0xe941b1489d85a6 0xc041fb489f873e 0x94413a48a187d6 0x110c18c83d49147) (w 0x17262e485bc914b 0x44006800f03e5 0x13842c041f38d0e 0x1612453c4170d0f))) (q (q (w 0x22ae20c88a98532 0xf5a456c22f0aa9 0x1c22457c0af086e 0xa22458c733076a) (w 0x52c24048b381aa 0x21743b687a30752 0x22de1d88484916b 0x1d0a45cc0d50185)) (q (w 0xfd20c8c191031a 0x22f620188bb81aa 0x7c23f7c03b0fdd 0x160245fc68d0cb6) (w 0xbec19a48c18802 0x16f41a883530bca 0xf442d643358076 0x118c064875a87a3)))))) (q (q (q (q (q (w 0x23163bf86be9187 0x1692463c83d0d61 0x16d2464c3cb079a 0x16ea221c4470886) (w 0x233608b88cb841a 0xd4a467c17d0979 0x45c15648d18076 0x3401b48d384c6)) (q (w 0x2c413148d58022 0x236612582b911af 0x12f246dc40b0d0d 0x1edc33548dd862e) (w 0x1e04242466b8cee 0x8442e480cc91bf 0x25415640cd84ee 0xc341ea4095819a))) (q (q (w 0x1f5c1ea430d8796 0x12a439a45c9862e 0x1f404081c08faf 0xf6618b83d891c3) (w 0x238e0d4834511a9 0x23523eac40d0fa9 0x238c0d483fb08fa 0x239e06a87d491cb)) (q (w 0x1472474c40f1151 0x1dec13b48eb856a 0x16cc221830c8ef7 0x16e43a085bd0b5a) (w 0xf2c1e685a8861b 0x1ca429387268887 0x16c42fb847091db 0x16ae25685aa88e3)))) (q (q (q (w 0x1b6a2fbc4dd0f45 0x1b5a477c6d90a4e 0x237a478c6db0a52 0x162c39348df88d2) (w 0xf3405483d691e7 0x23de20788ba91eb 0x92c15d820d0555 0x23ee06a80f491f3)) (q (w 0x23f637188f70d4d 0x122a47fc4631179 0x14bc3984901875e 0x22de22488b69207) (w 0x234a482c40f0ef5 0x1aca469c24b0576 0x17e247fc6ef11fe 0x23c4654907801e))) (q (q (w 0x98c15682ab0b2e 0x92c15d846b08d2 0x1664469863b0cda 0x232e21282d50c92) (w 0x23c47c81370b75 0x165c2cc878d022e 0x92c15d8263055a 0x232c16a86890cae)) (q (w 0x231436045bb884a 0x22022ddc5bb0c92 0x9443bd4881888a 0x23dc20786cb118b) (w 0x234e15b851c9197 0x166423188cb0d3e 0x232e36a86dd05aa 0x202247cc2d511a5))))) (q (q (q (q (w 0x146430b480984a2 0x232e2dd88ca8c2f 0x1232456c52d1159 0x1fd2484c08300fe) (w 0x30a15cc24b0572 0xa1a3fac11f0136 0x5f40de490b834a 0x24360d584d8837b)) (q (w 0x23aa2d7c5af0b9d 0xe841ba45cf85aa 0xc04219805b0b16 0x20c41f287f50186) (w 0xd54192490f8802 0x5540f849118602 0x245620587469227 0x213606a840f1099))) (q (q (w 0x1e8a31ec4210c79 0x264487491789c2 0x1fb2487c75b1062 0x58248cc2bb0496) (w 0x8b43a041618b5e 0xc6a2d7c5b502ae 0xc6e2f185b502f6 0xdf6181837d0649)) (q (w 0x63426245e387ca 0x57c17b44b18962 0x122c22589129237 0x22de1da883d116e) (w 0x1d1a489c4db0b0d 0x102445d4747880a 0x247e2938596923b 0x2486043808b0945)))) (q (q (q (w 0x21c045882f0949 0xc5c400482f9242 0xb8429685969243 0x20c040855485c3) (w 0x11ec23c88d49247 0x206c294872c924b 0x5f442c49278b2a 0xf6605783d890b3)) (q (w 0xc92494c45107d1 0x115c488492b8602 0x772496c83107d6 0x1d8c497c16f03da) (w 0xab409b80670bb6 0x165c3c685270556 0xaec125859905c2 0x1b1c16a863b0cda))) (q (q (w 0x26406149318c92 0x24d623685949267 0x20c03e83530cf9 0x24de1d2832286a7) (w 0x14ec269493987ee 0x24f623687b29277 0x24fe00780110069 0x145c28c830b0e95)) (q (w 0x15cc12684b70972 0x99413080ab014a 0x93c1314941857e 0xa5c0e84943814a) (w 0xaec13149458346 0x1e9e10787a6928f 0x143c2a6834b0969 0xfca1a5c529094e)))))))) (q (q (q (q (q (q (q (w 0xbec19949498802 0x16c42f384b5072a 0x4ec253850f1246 0xd2c01885970f4e) (w 0xbee2948595072a 0x130a1a5c293050d 0xbee253852905f6 0x125e2cb8189092d)) (q (w 0x1a2c007800d0bfd 0x17fe0a181648bcf 0x12dc3d3c57304c1 0xb0c0ac82f89247) (w 0xedc18d85f09297 0x25360be89228637 0xf24457494f857e 0xd96273836492a3))) (q (q (w 0xa7c4a9c0bf04d5 0x20660bf881892ab 0x59a4abc3fd07d1 0xc443a549598286) (w 0x2576058895b8632 0x18e24afc29f0c15 0x15e424e46398472 0x8c47d44a18942)) (q (w 0x253c2f048fb804a 0x6e611c81b892c3 0x17da4b1c2a10b09 0x46417949658a76) (w 0x14ac3d7411985ee 0xb8e17188828f5f 0x218a1b7c2fd06dd 0x220e30188638802)))) (q (q (q (w 0xb9e17380cb04ed 0x98a4b3c5310b71 0x25ae1248969857e 0x1fb24b6c4e90545) (w 0x1c441896f857e 0x184c124800b0012 0x1c004800b0bf2 0x16643c684709107)) (q (w 0x25ce18885ac92e3 0x1fc24bac4e30b0d 0xafc17947f185a6 0x98413a81b712ef) (w 0x3cc0a882f492f3 0x8c16c82770192 0x10243098249004a 0x25ee15f88830c16))) (q (q (w 0x3cc4bec40f0bf1 0x2c00480070192 0x220c30580250046 0xe561ca84c292ff) (w 0x15c0b3897f0ff1 0x130e30982d912f6 0xfd24bfc40307d5 0x9401180f312b2)) (q (w 0x25ec26180d300ae 0x182c4be88830c16 0x2c00480071106 0x18a43b3862e80af) (w 0x178417981930472 0x9b4137829d0566 0x2c0048007004e 0x15c3078613004a))))) (q (q (q (q (w 0xf2421f83d681e7 0xacc28e85ea8987 0x9b41378625053e 0x1c013863301e6) (w 0x183c012800b0012 0x182e309827500ae 0x182e30582d90c25 0x1862317c31107a9)) (q (w 0x16a41e084c7065e 0x3cc3a084a30bd2 0x4cc0a8859f0f3a 0xbcc319820908c6) (w 0x1e342cb859905ea 0x15cc30386050036 0x2c305825304aa 0x184c16c80070012))) (q (q (w 0x94013826f0566 0x183200dc0570c1e 0xbcc3198239053a 0x184c16c80570c1e) (w 0x9bc159801b0032 0x183c012802704da 0x1c004800b00ae 0x18cc0af895e8037)) (q (w 0x9b413782b305ea 0x9c16c801b0c4a 0x15c3078613004a 0x101c28e86248037) (w 0x17ac13782b30036 0x94013826d053e 0x1c00480570c1e 0x6e30982d90016)))) (q (q (q (w 0x17e2012c3090e95 0x2c00480070036 0x83c10282f28037 0x3ce11181ae80af) (w 0x16620a8c2190489 0x2512098c1310266 0x6c011802709c6 0x6c20788fa8047)) (q (w 0x2400385f8804f 0x83e43182058016 0xc264b785750b4d 0x187422280270bd6) (w 0x2c3af85f3041e 0xc22013c009000e 0x8c4b0420f888a 0x1c17d850f0c52))) (q (q (w 0x1892011c00b0012 0x62302c02710fe 0x17cc302859f0046 0x24003800b0ebe) (w 0x1c2fc80270c4a 0x12e2011c00b0012 0x165a013c30b0956 0xbec00c45f38a5e)) (q (w 0xb1c05582648c0b 0x181e06e828c8157 0x992305c2d50be5 0x1874306c0af057e) (w 0x81414c88630bd6 0x1784011801b02fa 0x8160058009000e 0x81430782930bf1)))))) (q (q (q (q (q (w 0x2c00480230036 0x11fc1fa4205800e 0x81414b85f88bc3 0x2c004801b0046) (w 0x106c2c04007800e 0x2e29287c08013 0x162200dc4df0f49 0x22011c29709d2)) (q (w 0x14dc262400989ce 0x14a432885e8840b 0x43a2f5c0070a4a 0xe2419245f98242) (w 0x17e003805e8c1f 0x146a309c00710dd 0x1c328451b800e 0xe600380388c33))) (q (q (w 0xda30ec0071125 0x1c0394037800e 0xd6003803480e7 0x1c2037c00700dd) (w 0x1c4724071800e 0x18a600388d48c4b 0x24fa319c00711c5 0x1c4924651800e)) (q (w 0x1d7e11b81f0800f 0x111e0ae8447090d 0x12f23e0c24904e9 0x255a00fc021003e) (w 0x52c06f486388a2 0xc52437c85d0eda 0x68426943158a2e 0x12e2449c4df1107)))) (q (q (q (w 0x47408747a78f4e 0x2356219858f027a 0xf921e7c3cf07a1 0xa7c01f43d18802) (w 0x138c3b948e3853a 0x23ee100805e91cb 0xb2e16482cb00bd 0x4a447d492584d2)) (q (w 0x31247dc26d04d2 0xa60958029002a 0x3ce14580f30511 0x4ae27482970b05) (w 0xfa249fc2b70dbd 0x101c4174945817e 0x257e28784b492b3 0xa224b0c50b096d))) (q (q (w 0x121a4bdc28d0386 0x264309415582aa 0xe642a6497d84da 0xb04179438d871a) (w 0x260e21f88649303 0x1a3c42288270cfd 0x25642cf869705f6 0x11cc0f9843f0792)) (q (w 0x118434d8407093a 0x21c035806900da 0xec3cb49598116 0x261629b85968f2f) (w 0x8c43af498785b6 0x1d7e14c85868463 0xc4e226831307a9 0x2564341845103ad))))) (q (q (q (q (w 0x1a0c1fe882e83af 0x167c34d482f92b2 0x163434985270d2e 0x1e5424e482f905e) (w 0x1a0c045808707fa 0x20be41781d712b2 0x12744c4c4631069 0x75c045808707fa)) (q (w 0x2564341882f0cf6 0x75e23387b8810f 0x1b40eb858b03e5 0x21c345806900d6) (w 0x154291882f8cee 0x136c2d0452380a6 0x14bc2b4856b0d1e 0x21c04580890a4a))) (q (q (w 0x1a4c48f86970b2e 0x148c33b82d9105e 0x144e28985b28a47 0xa1c33bc171030d) (w 0x14416682f104d2 0x14e035806900a6 0x1b42c7887b03e5 0x21c345806b00d2)) (q (w 0x1ae2cb82d50cf6 0x11ac33dc2dd0b31 0x24062348900905f 0x122a4acc4191225) (w 0x13424c5c15f076a 0xcb434b898d89b6 0xc5c468834f076a 0x1a2c48b867f0076)))) (q (q (q (w 0x19ac0358525010e 0x1a2e29182730d36 0x1b41f9858b0901 0xcb42bc808700d2) (w 0x14141a7856b0ad2 0x22401d83170fd6 0x9cc33585250116 0x14a434b84a70a46)) (q (w 0x1a2c347852f0d26 0xca2335c69b00d6 0x139c1b283630602 0x1a5c335867f0816) (w 0x1a0c345868f0a52 0x1ac045808500aa 0x1eb434740858d36 0xc943ad88450902))) (q (q (w 0x1b402a801501b6 0x11841e8808700d2 0x1a4c2c6805280ab 0x168a029c2930a5e) (w 0x1e64029868f1226 0x100402a80c30526 0x14433780851062 0x1edc230806b010e)) (q (w 0x12da028c69b0a46 0x15a40ea850502ea 0x14a4253869709d2 0x1a6c02888250d1e) (w 0x224291806b0a4a 0x5406140518116 0x156159826a80a7 0x1a6256816d096d))))))) (q (q (q (q (q (q (w 0x184a035c31712bd 0x8ea036c01302e2 0x21617a82f9040e 0xa1a043c50f1091) (w 0xa6c13640898336 0xadc31c408b817e 0x75600980c282db 0xa6e06a82910515)) (q (w 0xd96233843b0909 0x18a2230c2bf1095 0x1443cf4481801e 0x4400786188a47) (w 0x1f64314c051001a 0x19ae41386e08c73 0x3c00680110bd1 0x14fc44945e980a2))) (q (q (w 0x19fe25788168cdf 0x642341c627117d 0x20c18d4191805e 0x143628688188637) (w 0x1b0a345c4f9111d 0x144240468f929e 0x1a4e06e83f48903 0x1d52112c2250901)) (q (w 0xe0419446978292 0x3d234dc36106c6 0x59c0b48123007a 0x1d560cf828682d3) (w 0x1d361e581790e99 0x1c6a3cfc4a700d5 0x1eb64408711087e 0x1ede028800d0ca1)))) (q (q (q (w 0x1b343ecc2d311a5 0x43a40bc6cb0d3e 0x143c37e4819813a 0x198e33186b6904b) (w 0x1be2422c17d0d71 0x21e37e86b9010e 0x212e36682510d95 0x10a410983930bf5)) (q (w 0x134a2fdc5990b2a 0x101c1f9488f8356 0x22fe196867e9127 0x1b6a4c7c50b1115) (w 0x15c4413499185f6 0x265618b899392be 0x9f616f825104f9 0x72602881c9007d))) (q (q (w 0x8de160823705e5 0xfca160c52f0db1 0x48c0b2433b8676 0x20660a28818932f) (w 0x1dba4ccc0db0519 0x138c269476f89ca 0xe8418283729337 0x340088214860b)) (q (w 0x166a10ac051001e 0x116402f437385b2 0xd424cec05108ae 0x37a198c331075e) (w 0x26861fa899f8132 0xa2c26b869709a5 0x7fc138469780a2 0x4b416641ff8402))))) (q (q (q (q (w 0x144165420183fa 0xb2e2cf885e84e3 0x127c25183830789 0x1b9c0c987248707) (w 0x268e285886a90bf 0x241e0288011120d 0x25824d2c2951165 0x4944a949618952)) (q (w 0x1154229805e934f 0xa54419445380a2 0x14f419e84d488ab 0x14402f483389ba) (w 0x106028804080bf 0x1f8201fc051007d 0x14428d47e180a2 0x4602880108a37))) (q (q (w 0x3a006c0510019 0x144312400f80a2 0x18ce02886328c4b 0x1a328c0510ca1) (w 0x144492400780a2 0x23ee02888fa924b 0x1d3a028c05111c5 0x13fa0c5c2530316)) (q (w 0x7c227fc4a90a16 0x158424f436986d2 0x79e0f3800e893f 0xa1a2b0c2391235) (w 0x17fc24d48e38356 0xa5c2c345ff894a 0x165a4d4c4ed082e 0x10b24d5c2d90982)))) (q (q (q (w 0x14cc4b349ad887e 0x10544ce83e892cf 0x26c627284d4935f 0x18e626981ab0c71) (w 0x184c0628059030d 0x26ce14787548c27 0x74c0e881f70489 0xd140068038936b)) (q (w 0x54c0f849b78686 0x26ee14788769373 0x15b42b281fb0485 0x14f429f87b6937b) (w 0x150c2a087b6937f 0x7bc11981c09383 0x7be06d83f48383 0x3a4e1c34309b1))) (q (q (w 0x271626c853d0a7e 0xe24e3c2bf05e9 0x68c3b749c98686 0x124424783e49397) (w 0xfac32e80c28923 0xffe1ff833a939b 0xab24e7c0a112ad 0x6ac4cc49d18576)) (q (w 0xcfc4d84999801a 0x25fe05f897e9363 0xf124e9c2590aed 0x1d341ea49d58702) (w 0x1d363b088f507ba 0x127247ac43f0e39 0xf0449489d7932e 0x1cca4ecc4510822)))))) (q (q (q (q (q (w 0x1cd24edc72f10aa 0x17cc39849039206 0x5f436249dd8e6a 0x1f6c25c868b0db2) (w 0x27863bc843293bf 0x163c03c807705e1 0xd6c1aa83f293c7 0x217e42f86c093cb)) (q (w 0x1b6c39488eb0d61 0x12bc26249e78dfa 0x3dc09180c6895f 0x243c4a440c781ea) (w 0x243e08f810e898b 0x1be44f4c2fb0df9 0x10ca4f6c8cb13d7 0x1f1a4f7c14d028e))) (q (q (w 0x43c21989f188c6 0x27bc02d801313e7 0x163c00b83290fd2 0x27d60f2817293df) (w 0x4c192805b13e5 0x278c3398075002e 0x10cc48783e893e7 0x4c4f1867313e2)) (q (w 0x27bc03a89f306b6 0x27ce2d1858493df 0x19ca4f7c58b13dd 0x5340a384330b16) (w 0x27dc4f7800e93ef 0xc9a4f1c58f13c6 0xb324f7c3550602 0xcaa4fcc05b00ba)))) (q (q (q (w 0x19524fdc3590702 0x1956193832b002a 0x1de41f949e193c2 0x27fe17d873693fb) (w 0x1d43f482d113c1 0x27841ad89fc93c3 0x243a4f0c9ef05a2 0x232c379490f8136)) (q (w 0x1fa4438843293fb 0x51c1784a0193c2 0x51e2c789e11402 0x27861ac83810785) (w 0x1b7442d89d10dfd 0x15ac2bc85a09403 0x89c03c83fd13c2 0x1d448783e90432))) (q (q (w 0x232c37f456b828e 0x15cc4e886d893c3 0x222437f84b51116 0xc0401c809d0eee) (w 0xc1c27784f709b2 0xb44176883101f6 0xfa42b5835b121e 0x88c3398433121e)) (q (w 0x278c03c8075044e 0x1dc4fb4147828e 0xbc44f881468ad7 0x12a437d41478ad6) (w 0xd0401c456b9196 0xfd41f987b701b6 0x44006861c8683 0x243c1f449e388fa))))) (q (q (q (q (w 0xb0616086d693e3 0xd024f8c9f10865 0x2114366434187fa 0x51e2c7814693ef) (w 0x2742501c8190865 0x274637f86dd0496 0xfda314c5450c51 0x281641884010132)) (q (w 0x51a4ffc9ff0e61 0x222425a41478b16 0xd6c4f783f2940f 0x51c1c38a098656) (w 0x1cda505c2d10ef2 0xf7c1f94a0d92be 0x51c1c389111416 0x283e2d187989417))) (q (q (w 0x51e0a3842f1415 0x1362505c29104d9 0x11f42918011044e 0x5243db4a11829a) (w 0x28363ed8a0c9427 0xc92508ca1107e5 0x14bc3994a1589ce 0x149c3964a178e5e)) (q (w 0x1b5250bca170a52 0x1dc3394a19902e 0x287622887dc9437 0x20641fd84cd0519) (w 0x13d402d83870866 0x20644bd837d064a 0x16c1be83870866 0x9aa50fc9e5064a)))) (q (q (q (w 0x2772510c9e1054a 0x288e37f86ef05be 0x287c2018a2109be 0x10cc40c83f507c2) (w 0xc9c02d838713f2 0x51c4f2837d064a 0x288616a86fa943f 0x277637f82d513b9)) (q (w 0xdc1d5810b0019 0x21d426684cb0356 0xa3414481c309ea 0x10cc02d83811032) (w 0x1be2085c37d064a 0x286c4ec41c385aa 0xfa405d894511aa 0x276626e89dc8997))) (q (q (w 0x4f44f84a1b8216 0x199a512c433093a 0x2772152c2a504d6 0xf8420a82a509be) (w 0xc9c1c089f9144a 0xa9650e837d064a 0x340d881eb0451 0x23541d5813d0026)) (q (w 0xca43f4805d0866 0x6c426589de8363 0x127424d85590ac6 0xd541ac84dd09d6) (w 0xc1c50d82a506b6 0x6c60a38a1f143a 0x7ae1ad83590935 0x6a443a83f11389))))))))) (q (q (q (q (q (q (q (q (w 0x11f423f89990c3a 0xa3443a8036854b 0x11f423f83ef1332 0x1bba152c2a5006f) (w 0xa941d5c6ff110e 0x30a152c46309ea 0xfdc06d86511366 0xfa423e847f068e)) (q (w 0x25ec4d283ef085e 0x16c15284df1446 0x51c4ec8325064e 0x242c30e41b18362) (w 0x11fc1fb86590f6e 0x1f4c11442a588fa 0x13d616f86e28997 0x9ba2acc85b1095))) (q (q (w 0x26430e4563921e 0xaec157465187ee 0x216e16c86de9097 0x9ba0d8c58b0361) (w 0x1740c389a593f2 0x27140b889a4938b 0x13dc1aa84d90652 0x11f4219432989e2)) (q (w 0x27924d2c90f001e 0x186444a89a508fe 0x18661aa87e90fba 0xca430c80130ca1) (w 0x13dc1aa835b09e2 0x279427b43298cce 0xca619485250f2a 0xfa432887d31129)))) (q (q (q (w 0x11f4231842f0f6e 0x13c44f283f708fe 0xca427b835506b6 0xd562398a248653) (w 0x2832194c1b10651 0x13c61c3832509ca 0x118c30cc92713b5 0xd6c4f783f30ccf)) (q (w 0x9ba3eec32709ca 0x71e4fc826b038e 0x71c50082d50dfd 0x20641fa83e101f6) (w 0xdf43ee810b0866 0x22e2085c32500b6 0xeac4dd897b1332 0x118c02d847f08fa))) (q (q (w 0xeaa0e3c4ef07d2 0x42c23181c7006e 0xde3ee832509de 0x2772085c2fb0dd9) (w 0xfca01bc03709ca 0x61413441c788e6 0xca427880368757 0xde0d88147060e)) (q (w 0x342f4800f0c09 0xde2c580368363 0x1bba194c0990069 0x82c0ee44f184a2) (w 0x1bf2157c2af055a 0x51421945e99036 0x111437946058296 0xd23f4c6f70fbb))))) (q (q (q (q (w 0x24c436c409d813a 0x24c436d48958df6 0x17a437d48b98dfa 0xe941a345e99122) (w 0x288429781c29123 0xb5437849278b32 0x1c9c47c86ae92f7 0xafc36649998df6)) (q (w 0x22fc1f949a5856e 0x9a414f80c4917f 0x111439449c584de 0x276e32486d693b3) (w 0x21c36649ef8d86 0x280650183f4810f 0x280e2bd82990bfd 0x27c2506c8550385))) (q (q (w 0xe7e1e28077073e 0x11f44cf834707ed 0xe6c4eb49f188fe 0xe6e339843100ee) (w 0x1bf436688590df5 0x188436549d78d72 0x286e49886d70d6a 0x27c42194a1f93ae)) (q (w 0x27e413449f18fea 0x1f6c50346778cee 0x138427383070b16 0x1662193c037064e) (w 0x10cc2318895141a 0x280c2c582891032 0x286c0434819943e 0xe6c3ca8a24810f)))) (q (q (q (w 0x25141ac858b142e 0xc9c2098929143a 0xa2450f4795806e 0x7ac24e857b01de) (w 0x162c40c84310736 0x104c4948a1d028e 0x13b43ca8359064e 0x242c04340ef806e)) (q (w 0x11d423b81b100e2 0x48c252849d0af6 0x28740a380ef0172 0xd6419384131252) (w 0x21e3ca803709da 0xdf4192838106a9 0xc9c2098a1d010e 0x3c42ff4087806e))) (q (q (w 0x16c1c084a50b0a 0x28740438a150b3e 0xdc19384131252 0x223450188e2810f) (w 0x11d423b86290173 0xe042c58a2508c6 0x136c1be832500b6 0x2874209808709c2)) (q (w 0x21e01b8327028e 0x1e64446846313c9 0x21c01b835b0b46 0x3c629487c281df) (w 0x13b404380ef13d9 0xf842c240ef806e 0x6c64fc85a304d6 0x7ae19284f3053a)))))) (q (q (q (q (q (w 0x161414b82a113e1 0x168c20084f307d2 0xdf4192838703d6 0x21c01b832701de) (w 0x37c14982a481df 0x11fc23e834707ee 0x25541f480bb1402 0xf842bf826a83d7)) (q (w 0x16c1be89f903d6 0x7ae2738a15070e 0x281406180d51119 0x11f4231834707ee) (w 0x7ac20083e91402 0x28541be805b070e 0xc9c0a380ef09ce 0x162c2f440ef806e))) (q (q (w 0x118c31481a70696 0x280423f847d0c3a 0x7ae1f480bb0b16 0x136c0f5857f0361) (w 0xdf4192805b070e 0x232c4eb41b189c2 0x138c0d8858b03d7 0xc9c04380ef09b6)) (q (w 0x3a01bc037028e 0x1fdc371408793ea 0x1c52077c7130e2a 0x163c01b41b1888a) (w 0xa960af86ac806f 0x1ba2193c9d90e2d 0xb64376435585b2 0xe6e0f0817286b3)))) (q (q (q (w 0x21e04381a7001d 0x1cd2218c2d90dd5 0x14bc36244758d16 0x1ee437544a58d86) (w 0x18a616c86ee8bd3 0x16642f4881b06b1 0x1b440be86bc8f2b 0x242e49385949033)) (q (w 0x2882493c2d513a1 0x162c1838779131e 0x218c32a47798b1e 0x218e219858f121e) (w 0x1df224fc49f0939 0xc04431890f8c0a 0xd6c3bc80370606 0xc0c3bc88d5093e))) (q (q (w 0x158a1adc037002a 0x1640c389e10bf2 0x277426f890f021e 0x163c21980150602) (w 0xd6c18180170b16 0x1bfa087c0370ef2 0x100c06f89bb124e 0xfec1f986050caa)) (q (w 0x5418084ef09ee 0xc0c21980fb0b1e 0x51c3bc810f13ca 0x14bc2f440fb806e) (w 0x136c485410f8b2a 0x162c07d858f08c6 0x222c46786c486b7 0x13bc44586d889df))))) (q (q (q (q (w 0x6c60d8872689df 0x13de37384450dc5 0x422b1c3a90a89 0x18622fcc47d08fe) (w 0x1f4c26c460589c6 0x13cc44681ab0ef3 0x258c14b80de8fa7 0xfdc3e985a30b0a)) (q (w 0x5418e84730802 0x17e403a84630602 0x22342bf88e28fa7 0x1814279805b0172) (w 0x199a05cc9fb0656 0x17e423180b909c2 0x27140f540b98fa6 0x17402d818713f2))) (q (q (w 0x18620f5c32b0c0a 0x1f4c05c81eb09c2 0x3ec00b8015028e 0xd6c23180370b16) (w 0xc044a440b98b1e 0x27944878654828f 0x2e4219858f028e 0xdc181830101f6)) (q (w 0x136205cc42f006f 0x1bda07dc221043a 0xa942434147906a 0x1c1c31086e083d7) (w 0xfca152c6f10d76 0xf7c05c83871222 0x24444a44303806e 0x1af40c986e286b7)))) (q (q (q (w 0x1c441da870087bf 0x15fe15f86dc885f 0xdc1c380b91411 0x222444540378606) (w 0xc0e19781908173 0x241a197c45107c9 0xba400745f9801a 0x1114382460585d6)) (q (w 0x285c2cb46198e02 0xd6429483548cab 0x7c2333c5990b2a 0x92c15547d382b2) (w 0x22c42a648638576 0x1bea458c7330e4e 0xe2467c6f90a5e 0x12ba46ac0db066e))) (q (q (w 0x3aa24bc52f092e 0x5f44b044af8192 0x4f408e8164920f 0x4f615e82f4823b) (w 0x12d215ec39106dd 0x22ca1b7c3190a2e 0x1044197490f85a2 0x249e098848a865f)) (q (w 0x131a4c0c2331301 0xee24e2c031005e 0x20417b49d18bde 0xba42fc49d780fe) (w 0x163c37f45f985d6 0x1cd4398852f103a 0x4dc23849d98b16 0x278616483aa93bb))))))) (q (q (q (q (q (q (w 0x20124f6c2490ef5 0x20161ee83d50162 0x111443585190e99 0x1d3618b84a706de) (w 0x11c24f8c179055d 0x92c36a44718d12 0x442f349f58dee 0x23244e985a48bcf)) (q (w 0x24c05a48c98b66 0x274e17d87168127 0x496091812504d5 0x1ca24fdc58b142d) (w 0x7fc2294a0385f6 0x11f423f852283ff 0x114e45d829b1166 0x281640e87c30dbd))) (q (q (w 0x72a503c0bd1251 0x1bfa504c1fd03f2 0x1d8c50c4a0d903a 0x285631086ee8ec7) (w 0xaac08b816f1191 0x14642ba83cb055a 0x1d8443583d507ba 0x129c222836f062e)) (q (w 0xf7c45186e282df 0x285439848a38de6 0x5040a480f69193 0x17662ec8104942b) (w 0x4860fe812100bd 0x286e393815f0d5d 0x1cbc37686210d8d 0x1bf441486b8943b)))) (q (q (q (w 0xadc16982ac943f 0x14bc38a42d384a2 0x289e29787089447 0x277a514c01501bd) (w 0x188437549df862e 0x19fc515c6fb0d8a 0x1bc4513881c945b 0x224c1968a2c945f)) (q (w 0x2072516c9d909d2 0x28ba518c6f31446 0x101c3cc8a3113be 0x276427484e7145a) (w 0x28b618b868a93bf 0x1cb43898a338e0e 0x276427389df146b 0xf942af803693bf))) (q (q (w 0x277c22884130936 0x28840b7455f93b2 0x1bec348886d0e4e 0x1dc44e28a2f145a) (w 0x27642738a310fb6 0x222a4efc55f10db 0x277c51a4a21862e 0x28aa4efc9d909ce)) (q (w 0x19fc37d88cb0f32 0x28be2008949065a 0x17cc0c482d10695 0x28bc4ef4a358fe6) (w 0x28be4ec84e90abe 0x276c3df88f90d59 0x1be436187250802 0x13a42af89df145e))))) (q (q (q (q (w 0x22f4515455f93b2 0x2524196867f1332 0x27642cf84e910da 0x1ce4356486d8abe) (w 0x1b5c18b871311f2 0x1cb438386490d16 0x21b437c86c30e4a 0x15e42ae859f006e)) (q (w 0x276427484e70abe 0x15e620f88a88abf 0x9ba2afc58b0abd 0x1cca0fcc1f703f2) (w 0x27a42c582fb0c16 0xca4322426f8abe 0x114420983e48c17 0x276e0d7834a90db))) (q (q (w 0xcbc01b858b0a3d 0x142441486c2865f 0x1cbc2c5872d142e 0x28ca4efc26f0abe) (w 0x1cb438989df09da 0x28ae4ec826f0b16 0x162c3838a171019 0x143c4ec89df09da)) (q (w 0x277e137855f0e5e 0xdc1c4839f1449 0x104c436832f06fa 0x277c392432f88a2) (w 0x9bc51589d9065e 0x141c414426f8abe 0xe7e06d80f2865f 0x1b9a2afc2b702dd)))) (q (q (q (w 0x1b423fbc7270fee 0x17624ecc6a70b9e 0x1d8c29b892f11b2 0x165c15582ad102e) (w 0x15dc1e685f305c6 0x176616a8559056e 0x1c940e188d30d59 0x19a43a647638df2)) (q (w 0x170c4b786370d4a 0x1a8a3a6c9d90496 0x1d363a686f3041e 0x1bcc4fe82a113b1) (w 0xa5c25385d891b3 0x176646c88cb0542 0xa842ac884504c1 0xafc10786a311ee))) (q (q (w 0x176621288d90bb2 0x5ba422c58b1461 0x5be513865f0d22 0x161a46cc40f0ec5) (w 0x277e20789d98542 0x3124fec9dd0559 0x48204dc09b023e 0x26c135826d13f2)) (q (w 0x20742f9816e8137 0x1bea062c2b705aa 0x170c06286f11346 0x161c205858b1462) (w 0x23642c340c584de 0x157a062c26f018a 0x19c436686cf05aa 0x103c2e1874d0c7e)))))) (q (q (q (q (q (w 0x1dec37441218816 0x1f7c516872682df 0x1c4413785870b16 0x188434e40c5818a) (w 0x233a2afc8f90d42 0x157c36f87c30b16 0x157e149829d053e 0x1b3447c88090c99)) (q (w 0x4841fa80c90bb2 0x486062855f108a 0x103c14f855902dd 0x5be0e1876311ee) (w 0x70e149858b0fed 0x232c3f682a10d55 0xadc0e186d513ea 0x5bc09087110dee))) (q (q (w 0x280c39240c5818a 0x94446986a08243 0x70e27a88d282df 0x160227ac13f02c9) (w 0x167c137855f880e 0x274c38940c5818a 0x3144fd881c84df 0x176620f89d88b87)) (q (w 0x27aa3a6c2930b05 0x161a062c0c50b86 0xa842c445c3853e 0x1f7e20f875e8ec7) (w 0x279a422c41f0ec5 0x23541f948d985aa 0x1a9246ac40b07ea 0x25ec38286cf11d6)))) (q (q (q (w 0x25ee0ab848691ef 0x1fe03f808105f1 0xaf2014c3e30051 0x6ac31942bd86f6) (w 0x18ce125884a87c7 0x281a229c29108a5 0x6ac3124415882a 0x212e12589468c4b)) (q (w 0xc6a238c65708e1 0xf244d6431b803e 0x268e1a18a10928f 0x278a2ddc4830b75) (w 0x4c1cf49ad88fe 0x4400785f4873f 0xe142b345f5801a 0xf043e843858ada))) (q (q (w 0x1d8a2b3c59f09ce 0x26ac3a7456d89d2 0x1f462c5890a8ec7 0x242e21084e70b0d) (w 0x9242bb49ab8532 0x108427689d893a7 0x1b8c1ef881293c7 0x9243b189d287bf)) (q (w 0xed411885548ec7 0x1c5c48f87148aab 0x954129897293cf 0xbd2129c57707aa) (w 0x16d40ae89738586 0x27d616c88850e82 0x1f3a4fdc5230515 0x2bc07447cf81aa))))) (q (q (q (q (w 0x1d56174875481d3 0x11f423f800f1359 0x26b625783fa88fb 0x1e2a501c29710f1) (w 0x1c9a291c76b0a46 0x281e39487051242 0x1ef247bc8f70de1 0x287437e4a11853e)) (q (w 0xd841c083c6943b 0x9244b7436186c6 0x43c1aa8598878f 0x289616c877a821f) (w 0x83c3504a2b8492 0x3743db4a2d8d96 0x28c628586d8945f 0x1c1c51387c30dc1))) (q (q (w 0x28de27489de9467 0x163c06284630fa1 0x1b9c31086c0818b 0x67c0e947d18dee) (w 0x27ec4594a39847e 0xfea4fdc0d50532 0x7c251dc039006a 0x7c6315865f0d22)) (q (w 0x1b5a511ca230e25 0x42c37449919322 0x28fe50b87c2947b 0x1ac2520c13105e9) (w 0x1fb2521c6ad05f6 0x142c21847ed8492 0x291e11c86b6948b 0x2112524c2970ea9)))) (q (q (q (w 0x1c1a422c59f09d2 0xe9c26b4a27944e 0xe842684a4b89a6 0x89426843a18746) (w 0xa5c43b422589ae 0x293629387148747 0x293e27181a109ad 0x28ea46ec8dd0e11)) (q (w 0x151251dc011001e 0x16c1674a51844e 0x1c2c2938708859f 0x1b6449086ce94a7) (w 0x237252ac6db0da2 0xd1444948dd92c2 0x2936526871694af 0x88610e822109a5))) (q (q (w 0x85e10d821709a5 0x29661d283a909a1 0x59a52dc7e3001d 0xa7c31e4125824a) (w 0x184e309864494bb 0xa5c52fc69710ed 0x101c0f74a618346 0x220e2a1888283df)) (q (w 0x298e20b84ed0b01 0x1be2532c2bf04c1 0xa744f049ef93de 0x29a620c896294cf) (w 0x29ae2ac8a651431 0x161a536c4170f1d 0x106414f8739006e 0x251405f829f03fe)))))))) (q (q (q (q (q (q (q (w 0x2dc1f541ff8832 0x48c09383e8816f 0x20f4367412382ce 0x26d60d189b494df) (w 0x26b2538c50b0e69 0x1a8a1a6c32d069a 0x1c423fdc6f70ff6 0x10bc38b49ad940e)) (q (w 0x220e2718882885f 0x281e37b82d30dcd 0x292a539c3170e19 0x76c2804a4b833a) (w 0x1b4447586a694eb 0x3451d4a778e22 0x1f463e887249477 0x1aea53cc4e31041))) (q (q (w 0x29ee41486c51242 0x1b72539ca730e31 0x25e253ec6ff1096 0xbca4bcc2bf05b2) (w 0x2a0615f8a7f8472 0xa7c20c89a701f1 0x68c34b40f98182 0xbec39049a790ee)) (q (w 0xbd411687d29507 0xe841ba47d385e6 0x2a162718a6086eb 0x160a543c4e3134d) (w 0xd5c021458389c6 0x5f4287892286af 0x144628885129513 0xfda05bc419016d)))) (q (q (q (w 0x26400a875b1122 0x2522289c3eb139a 0xc8e03b814b0646 0x224620089390eb5) (w 0x24e636a88370dcd 0x1b2c35085cf0dbd 0x200e49c88031517 0x200a49cca171409)) (q (w 0x2a2c37348038ab2 0xc8e191899e9517 0x16e2546c7b90d95 0xb7416d85dd1202) (w 0x1b9c0af851d010a 0x5fc32186e10d42 0x1fc13182650492 0x168c2a581b5057e))) (q (q (w 0x2a3646080a1151a 0x30c180805b0649 0x25243ad8099139a 0x30e2008a8d08c6) (w 0x228406f814b07e5 0xe1c19280150602 0x100406183e907d6 0x1b9c23386e48187)) (q (w 0x1d6c06488029143 0x1dca401c88d08c6 0x101c1fa49cd89d2 0x167c2af4a8d88f6) (w 0x1a8447c86de8abf 0xb643724a8f8dce 0x2a4e285871e9523 0x281242dc2d510b5))))) (q (q (q (q (w 0x1d141ea4a958a4a 0x14942fb8a978e22 0x1eb438d83c90b2e 0x1da437382d90e22) (w 0xb9c10884709533 0x94441a881d0732 0x163c37b82118dce 0x28443558a99084a)) (q (w 0x1a9a173c4db0ed2 0x1bca0e1c4450386 0x252238c6a711f2 0x19a441a81390f1a) (w 0x1d2412888090c6e 0x216c15b8a8f11f2 0xc341e688a4812b 0x260411682c313ea))) (q (q (w 0x22143c6891b05ea 0x1ae4351818b02be 0x185436f86470cf2 0x163c42d8471012a) (w 0xb9c26d87691422 0xc5c1a6834e812b 0xeb442187030076 0x1afc246846302be)) (q (w 0x4e60af81d70f72 0x4e4186c1d70e1d 0x22842434139807e 0x1da43d6815f0272) (w 0x1aa209cc4db1422 0x4e41a6c6a103ae 0xb9c04a84db1422 0x4e618686e2812b)))) (q (q (q (w 0x15a2173c4010129 0x1741c082430f9a 0x21bc3f1860f064a 0x20c41e880bb0c3a) (w 0x1da437382d9035a 0xc36489829f09b6 0x22962c7847f1401 0x2294500ca910b2d)) (q (w 0x296c12185690a4a 0xc943e4805d0702 0x21bc3f1860f06fa 0xf4405d80c10c3a) (w 0xa7c26d81ad1062 0xb9c186843b1226 0x28120d6c435012a 0x2774503430d8b1e))) (q (q (w 0xe640ec86570d12 0x142c27e85010386 0x162c1b381b10952 0x10d4231809b0866) (w 0x1eb42c787e9084a 0x13dc2c787e9110e 0x1dcc4ef84010f5a 0x1da426d81ad053a)) (q (w 0x191404c8612835b 0x6a40a4834a8133 0xa4c26d809914b6 0xdd402e86768133) (w 0xa2c0d48613002a 0x10cc2c583a10132 0x1eb42c7809b134e 0x1da421a81ad0526)))))) (q (q (q (q (q (w 0x1894145409989b6 0x1ed404c83ef08fe 0x6b414987ad09b6 0x103c3da40998ed2) (w 0x10040d684db0132 0x26626d81ad0f6a 0xa1a04dc4011225 0x70e0d481ad8d2e)) (q (w 0x61a0ecc8330f6d 0x2a4416488770386 0xb442c7826b04da 0x19643f3861286cf) (w 0xdd63c588770696 0x16641688367111a 0xf541ee83c90142 0x20ac35243679422))) (q (q (w 0x102c1b3831707df 0x264489809b1422 0xf2454b436789b6 0x2642c7871b0a03) (w 0x51c309c7690136 0x244c3b483670816 0xd9e41586a6828f 0x1da40a387111422)) (q (w 0x51e04d84db0132 0x12ea312c4671525 0xc5c25480a1102a 0x1c3c381871f08be) (w 0x1c42312c62508ce 0x102c2c686250c26 0x244c04c87690b1e 0x1402309c1470136)))) (q (q (q (w 0x1896388871b0816 0x1e34155820d13f9 0x102c54b8575103a 0x109416a86890cae) (w 0x189637b82b70c4a 0x189233bc8f90d4d 0x1da4489814711f2 0x1a5e04d80990c26)) (q (w 0xf3415688cd0555 0xf541ee881d0aea 0x1a5c31b86a5062e 0x109416a82b71212) (w 0x11ac508840b08e2 0x26c0a3862508d2 0x136c3b480991226 0x15417a47e38c26))) (q (q (w 0xb441ba40558b26 0x28402a8a050b2e 0x1a8c378815f08be 0x284420584710fc6) (w 0x1da448981470c4a 0x26c26d80990c26 0x1aa434b86f480ab 0x189402a8a1108ce)) (q (w 0x244c04d81470c26 0x15604c876909b6 0x15414e829305cd 0x119c47c86f48137) (w 0x1dfc3514147911a 0x1b9a0a3c1470d52 0x26c0a386f7118a 0xa4c42d829f0ed2))))) (q (q (q (q (w 0x844355409b80aa 0x216c46941478dee 0x10043bd86a08423 0x5be42d816f0422) (w 0x165c10483b113e9 0x246c4c0848d1202 0x185436f86b902be 0x1a8c37886790c8e)) (q (w 0x26c212814702de 0xa7c04c876910b6 0x15414e8293012a 0x51e50d84868137) (w 0x1ee423184af0eb5 0x1c0c35f815f0076 0x2284415416f83ae 0xa7c3b4834d02de))) (q (q (w 0xa7404a809b0b1e 0x5be04c80550526 0x1d043e982c30b69 0x9ec2b9818f062a) (w 0x1d6c20080c90ef6 0x1ee43c6846308de 0x1c6c16c803b0382 0x1b9c36086ab0e0a)) (q (w 0x5bc31186570d12 0xa7c3b4809b0b1e 0x15414e8293012a 0x1b9c3dd885c8137) (w 0xa4c04a809b0ed2 0x11720b7c055053a 0x20ac350405980b2 0xa4c14f80990f72)))) (q (q (q (w 0x21720b7c16f00aa 0x25404d816f08c6 0x26e02a829d0526 0x5be1e1805d0485) (w 0x1172108c4131251 0x7fc4bf8945070e 0xd8a121c41901f2 0x49c0b242e7874e)) (q (w 0x26fa093c49b0946 0xd363ea85f701a6 0x1c3c18b87ad1325 0x22cc0a0812486eb) (w 0x252092c29f109a 0x1c0a1d3c0550526 0x1a9447b858f12a2 0x8921d8c6cf0906))) (q (q (w 0xd20a5c3f10296 0x33e06980cf14b6 0x5be1c2816f1379 0x168a1e1c3871061) (w 0x258c238c58709d2 0xa7402a448d8542 0x11c623885848937 0x1a6a257c4010c39)) (q (w 0x10fc1ea46138816 0x18961e4861d862e 0xe424084d70189 0x1a5e0078011001a) (w 0xf5421b855f0bcd 0x3430183170792 0x1a5c0f98011001e 0x31431281f28bcf))))))) (q (q (q (q (q (q (w 0x3430185e709b6 0x44257800f0022 0x12ba0f9c00d001e 0x12be0078011001a) (w 0x3401c80330c25 0x17d4273800f0022 0x1f0a019c4af03e6 0x204414640398bd6)) (q (w 0xe430085eb03e7 0xcc00c87b70902 0x66007800d0022 0x28ea019c5250a05) (w 0x1ffc300403988c6 0x1edc24087b90b32 0xe4008800f001a 0x3e0fd8244801b))) (q (q (w 0x16b40c882050b79 0x462b9824d049e 0x3540e2835707f1 0x284420781250536) (w 0x64649086ea8073 0x21740e2c89f06c1 0x7ee200833f09c2 0x1baa102c29304d5)) (q (w 0x1672122c6c5052e 0x404157448188c6 0x1662157c5c10b52 0x5a2109c5950426) (w 0x22ec06a84550286 0xf3c2bb4169807a 0x94413e84c1032a 0xc84060805e832b)))) (q (q (q (w 0x22ca190c3e507d2 0x10ec24344558522 0x14fc29e800c895f 0x14fe20f87668983) (w 0x24ea2b9c40f0b11 0x322cec1a309be 0x1be037807300e2 0x108a038c5270e6d)) (q (w 0x1ce1fd83f5067e 0x108e2a085430019 0x1c422f3c4670e09 0x296411245eb88ce) (w 0x17d629386ae844b 0x1806060845907d1 0x11ec1fa813f0939 0xfca309c00d0c07))) (q (q (w 0xac234bc3f70296 0x78602e81e104e2 0x9c6192873d00dd 0x1a6e1f984790d2d) (w 0x225c269473d8686 0x150c11447b7834e 0x69e00681a703ce 0xce619c831d06bd)) (q (w 0xd7e2c583050a05 0xc4c05680a70049 0x961e484c307aa 0x3cc03a814913b5) (w 0x10bc1b240a78526 0x1d02189c7110e1e 0xaac09b81ed055e 0xb843c6891f055a))))) (q (q (q (q (w 0x1d8412f83da826f 0xdd439041ed8aee 0x1c2c17d870684bf 0x2f409683e8855f) (w 0x16a418785b4825b 0xc3e20d85a285c3 0x5060a0813f0519 0x22cc14d87b10071)) (q (w 0x139c2d140398532 0x1d92217c5870b0a 0x137c52f47078826 0x7141f947b18346) (w 0x1eee28586c4838b 0x175c033846f0579 0xaf61c881db0bb6 0xcfc48a83a90d2d))) (q (q (w 0x1b521c8c40b09c2 0x35c01a45d79056 0x27e04f806e806b 0x1b4206bc2d50de9) (w 0x1c423eac6d30792 0x192437941398272 0x1c723f1c6d10d7a 0x1afc37a86e50c42)) (q (w 0x1fa60eb86f68fcf 0x1ffe35383c90d51 0x205638e83c90e25 0x1efa2f5c5eb0e1d) (w 0xf6434e4833883e 0xda61b5836887b3 0xcd61da87af0669 0x158c2a280770a9d)))) (q (q (q (w 0x1c9445786d68a9f 0x1c022b1c6ad0e3a 0x25b42c243b18762 0x1dc093469d8b02) (w 0x175a3d7c347073a 0x1a7c36986d508ce 0x2bc26145d78f5a 0x221e15f8a8890df)) (q (w 0x58244bc24912f1 0xbdc08c846f0a5a 0xb643dc878d0b2e 0x12fc47887c282c3) (w 0x13461a184d0913f 0x25d239dc29d0e75 0x64437048a5852e 0x236437e48af8dda))) (q (q (w 0x234e20d8040919b 0x236627185a31041 0x239420380c50936 0xa5c0e948f1818a) (w 0x1dbc3c9804101be 0x1bc0ce84e3080e 0x5d453540df818a 0x163c02081cf14c2)) (q (w 0x134c2a2821b11e2 0x3142718a4b033a 0x86c03a80df067e 0x6743ab84d30a8a) (w 0x314271806f1496 0x135c0d1854e81bf 0x138c4e484d1149e 0x37e06280df002e)))))) (q (q (q (q (q (w 0x2934477820f0be9 0x26b41d883b50a9a 0x163c2d188cd11b6 0x8a20cec889018a) (w 0x6841108217152a 0x7bc06c82ed001a 0x101c239879314ae 0x314271858f033a)) (q (w 0x2a2a06cc0df11e2 0x138c0c4855f04ea 0x2a1442d855901b2 0x37e2c780c511e2) (w 0x73c0ba855f14d5 0x31454280d909c6 0x10406f858f11e2 0x157c4bb8a18833b))) (q (q (w 0x364271819d0456 0x3144788a8510b6 0x11fc260419d8b1e 0x37c0ce89151362) (w 0x2a1a06cc0d9018a 0xe443d140df8542 0x73e2d18572833b 0x17820f7c41f12e9)) (q (w 0x281210bc40f01a6 0x3142c7852501be 0x85c06c40df81b2 0x7be15081ee842f) (w 0x340f787c9039d 0x138c06c82a1042e 0x6844cd40d9818a 0x36606280df01b2)))) (q (q (q (w 0x106406fc2a112e9 0x11cc22884c48343 0x23940d084e30186 0x67406c8975052e) (w 0x130426a41cf89c6 0x36420081ce842f 0x86e2008470839f 0xe46231832d1291)) (q (w 0x13121d8c5a31181 0x104c23989df0ee6 0xec406c44d788a2 0x19fa26bc0d909ae) (w 0x1cbc1c8c8550722 0x285c15788b1101a 0xdc43681211112 0x36428f84d709da))) (q (q (w 0x10044e644d7839e 0x100451b85130a8b 0x15ce20c89d88a9f 0x135c2f0c4e90ec9) (w 0x10ba3abc0d90826 0x162c26b4765882e 0x676270819c8edf 0x21d64e483f110e9)) (q (w 0xd1445d814d13f5 0x21d20a6c40f0e7e 0x22ec39f814d0cb2 0x1e8a0a6c299081e) (w 0x289232cc4e10f9a 0x1b6c3e6c249081e 0x1bf243ac14d0dda 0x2e439948b1918a))))) (q (q (q (q (w 0xb64458858d0173 0x5343768717062e 0x214a466c40f0e16 0x103c4a282430932) (w 0x10c4668499853e 0x103c43a87bf11ca 0x16344444853833a 0x233615f892310eb)) (q (w 0x3d450a80bd02cd 0x1ef205ec28901ee 0xa6439f80bd06ae 0xd5c50a40bd81aa) (w 0x694438852307f2 0xa6c14487cb01e6 0x28442178a1d01aa 0x1b6c14f842110a6))) (q (q (w 0x10ba07ac6fd1262 0x115407986050f96 0x59e14c842101aa 0x1d2a0d2c0f510a6) (w 0x10ac214811705fa 0xfe64ae826486af 0x69436d817d1199 0x285a0d2c0f50d8e)) (q (w 0x3d4302c7c30b1a 0x3d60d288530dda 0xbcc1cb815d0b5d 0x185c41f87a905ea) (w 0x3d20d2c4a70326 0x10642c340f593c6 0x1d2e24888ba8b5f 0x214c07a80d51121)))) (q (q (q (w 0x20fe05f8a0a8f97 0x1064455874b0b45 0x1264423474b8f96 0x9c23e5c0430933) (w 0x5405b8945070e 0x17a05bc4190026 0x614037831f025a 0x106404589530e76)) (q (w 0x1f2c05b80bf053e 0x106405f83eb01ea 0xb644f686da816f 0x2dc3a584190dda) (w 0x3d623188ba816f 0x1cbc3b186ed0b32 0x214c06287210792 0xa6448780b70e2e))) (q (q (w 0xf2439787630dda 0x2dc06287210e2e 0x3543c5412d90a6 0x4b436d82d106b2) (w 0x27ec23c88ba84e3 0x115441a86fd05d6 0x1b6c3cc85a301ea 0x65440e40f5825a)) (q (w 0x4b429b85bc825b 0x3242c686fd103a 0x118c236846f07ea 0x1cbc34a86610c5a) (w 0x9c407a86ed0caa 0x214c05b80c50e42 0x20d42c686fc816f 0x214c1388655016e)))))))))) (q (q (q (q (q (w 0xe7c09280c6816f 0x31e06a82990086 0xd8205bc40f016d 0x119c35440f58a82) (w 0xb64365412d8d56 0x1aac09688c6832b 0x2dc358412d8d4a 0xd8621b897a84e3)) (q (w 0x442009c0130221 0x36c0374015802a 0x426084806e81b7 0x1ba083c10700dd) (w 0x126c1d3406f8176 0x25624d80948177 0xd5a063c14d018d 0x11e41f94111803a))) (q (q (w 0x27a1abc3c5073a 0x1a6a01ac035020e 0x9f204fc33f080a 0xb82005c7490016) (w 0x16ac25b84b502f2 0x9f62e98198820f 0x5a614a840d02d1 0x1de20aac46b02a9)) (q (w 0x165a1cec46307e2 0x1bda16dc52d05b6 0x17321cfc4670596 0x40c1c583b90baa) (w 0xb2c37b8361090a 0x10ac214808f022e 0xc5c18c86f1073e 0xf242a584c307aa)))) (q (q (q (w 0x224a1b0c6f3087e 0x138419f81c50926 0x1e3c01f88db1086 0x67c00341c58816) (w 0x16e2003c29b123a 0x1a8a1c5c3990412 0x218437981a110ae 0x1d3a1cfc6ff0876)) (q (w 0xe9e36f85590312 0x138c0e7859d1276 0xee41cf86f48773 0xe9a1cfc6f10dfe) (w 0x1534292899b0f4a 0x138c1cf86fd076a 0x31a1d3c6f10dfe 0x22a44858a370b3e))) (q (q (w 0x1be436f829913d2 0x274c36643b9881e 0x3c437e859f0f7e 0xee43f486f9094e) (w 0x1bcc37a83c9081e 0x14a450240f1818a 0x1bd41b082730dfa 0x1b321b0c6f9018a)) (q (w 0x27a42cf879910de 0x1b321dcc6a30836 0x167c3cc843f03da 0x101c4f483170792) (w 0x1bcc25383b90de2 0x3c406286f90dea 0x215a1b0c3610dbe 0x1a8c1b086f7086e))))) (q (q (q (w 0x1bcc06286f501e2 0xfcc231885481e3 0x1bec46787ab065a 0x3c420086f90b16) (w 0x252419687a886c3 0x1be40c9888d08c6 0x200a1dcc6df01e2 0x28dc4e684e90abe)) (q (w 0xee435c43c58802 0xee64f580f1078a 0x9343d3811104c9 0x98428b8575049e) (w 0x1b344fb89a5129e 0x1bdc21d86790c8e 0x20ac3514485836a 0x119c30b84850072))) (w 0x1cc6f70876 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14942159955973048942596),(3,8301859091418252066969),(4,1153058409979584713),(5,1044962111102836758),(6,13825851550),(7,131957301584046),(8,17115392637103982028462233506803662852),(9,981874339568910491),(10,981891931754954907),(12,136903023509662),(13,1085498367583641769),(15,884741),(17,9445854494552153841833),(18,15287967861272336038591588727120773124),(19,4899495972),(20,995405482033348757),(25,1062978718233084015),(26,7158160948402228273300),(27,129758010237125),(28,616561846273030806916265623593),(31,11275534473),(32,13423018121),(33,13423149193),(39,14610163604140780027908),(40,136901614280841),(41,878300893853974677),(42,1121528813870055605),(43,4026916903),(44,1008927827197264045),(47,13691617436),(51,14942214005766452543494),(52,7248076835),(53,62128984334409),(54,7822248249101296885912),(55,959373385405841557),(56,136355548881003),(57,74961924220797439194628246),(61,16107577515),(63,491537),(66,11216124832961974829088),(67,8523323606392395554974),(68,855785096552456355),(69,959366237774971033),(73,10182981076687983411221),(74,9187564043225374572725),(76,1121528813870030941),(77,136905372786869),(78,106663500800151),(79,127558852813001),(83,75264118597542821405933727),(85,29139474292761),(89,10182836931263069331474),(90,10182981046451145187346),(91,136905305038960),(92,131957099724868),(93,1121528813870284981),(94,75263897385250317787267225),(97,5050894463195199464225045929599128),(98,136904634491092),(99,616561847379966109060521328793),(102,18444620622985982013049774640757604358),(103,72846340961476385648615575),(107,119859250413631),(108,1121524964774281385),(109,106664910143639),(111,1121523315305160857),(116,382835107062530056),(119,1053968770870460500),(120,1121522765281050682),(121,8486331036854419472534),(122,39881687951344693621416600027279179912),(124,9187437914944326279304),(125,127006881996971),(131,7971254385303482668233657216450564),(132,873801142920011931),(133,131953609990198),(135,128658296979550),(136,1048260263363597990835392337158343424559153158),(140,4161142813),(142,10805797016),(144,131956832206944),(145,1008925078082298014),(146,9187487455641349595272),(147,77379554490087314971410584),(149,1153058409979240617),(150,72543814300117452492341272),(152,270367),(155,10322914722920181012257539398915005429650240356356),(156,1008926177526988884),(158,34088417493021),(160,100616455331999),(163,70730425273406252586352732),(165,1044962122109927575),(166,136904701304985),(168,131954214576300),(170,53332488216601),(176,279803466455721839011928604678),(178,88521290514584),(179,616563660215180609456329523353),(180,1008916829731889305),(182,62126366842921),(183,5192893617573409747063214485913768),(195,94569275629730),(197,3691323427),(200,8633895943756363407414),(202,100067638239284),(203,10846928735012546469922),(204,10847144907794660253730),(206,16711999689),(208,1121523315103834265),(210,17115778027647972611106476687072739332),(211,71032915225967506482290846),(214,1044962119492493478),(215,1035923583082487970),(216,1053965472334954589),(217,1035927981531652258),(220,62125158744100),(222,29139809910792),(224,34087880695816),(225,1044962119492493475),(226,9187559539625008996504),(227,123709756735686),(228,101716705083529),(231,1121524965579645097),(234,810737553594581141),(235,6510305335),(236,72846303932862655343345815),(240,7010605020657361379482),(243,1058459173606678686),(245,8486186877131357405276),(246,29622077164319030540533813),(247,1121523315909140633),(248,579387977797812130688010534940),(249,100616455241838),(252,99517682000020),(253,75264487748620720230965384),(255,1121516718034165913),(256,121508719968421),(258,1121499673590669460),(263,53332018634777),(264,1121520016971964564),(265,770095),(266,927843789497942074),(267,8892375605648435757214),(269,1121519466813259945),(272,127558852403371),(274,1044962122109862046),(280,2292105426830165765949484571869188),(283,7583809581),(285,11216124826914795126824),(289,9187487472134024011912),(290,9187532492732100952104),(291,131953275011240),(297,982954013269756257299236700164),(301,119988027662287466500734994),(303,8855446081558111010889),(311,131956832108628),(312,136905304703000),(318,14905428604010761609250),(333,100617462005913),(338,8486403096098664415304),(343,131956832010312),(348,32439150026777),(350,15786103801519406409080031750452805638),(352,1053968768722395188),(357,136905372737737),(359,13758865588),(361,3959873562),(365,925743),(368,7971157823259966379557825250639876),(369,6510043167),(371,72241877984116177035141256),(374,12819316918),(375,136903493410975),(381,925799),(385,17115392654440582375701934513366106116),(386,119860459299015),(388,50583239565337),(390,14698332270),(391,1157562009539780809),(393,8855446081558111912020),(394,6577299529),(397,2190737947072354134568794595860508),(400,8117540287063193460908),(401,5050889508110016689906998893011093),(402,112163609419970),(403,1080987070099226717),(404,106663500767381),(405,116561924391109),(407,62129789820969),(408,463924093235306504),(409,1468216364308684866),(410,153824579472784932702820031887809014005766),(412,70126220906305177406480579),(413,122060287893705),(416,68010268667058955740266654),(419,1035941177416278210),(421,1121500773102297254),(422,132506654941337),(425,13422329873),(426,126456051843135),(427,8855450584058026361032),(428,131953610063935),(429,9187528009480620572869),(431,8781713157804114108586),(432,1121522765750812730),(434,6510305360),(435,7822104087728833134676),(436,17780270328602092265278209970992627716),(439,6577365069),(441,7382745143),(442,8265123246296462475337),(446,13624737989),(449,633897843965326329546490314912),(450,633898146676441619514552549552),(453,117572131562575955409108998),(454,62129655504975),(456,136903492722791),(458,495452590437032015),(461,842268249215500451),(462,127008559644823),(463,596756921781171435318117408826),(464,127558852665547),(465,1121523313560445097),(467,571988751303825954730991689786),(469,846777897163530409),(472,1121528264181678293),(475,12396644407632502292552),(476,1121522763536187450),(481,1121513418962542740),(482,9187564033328025092265),(483,46732935602201),(487,14647124667723489001476),(488,136903963353284),(492,50780492616863886243962920),(495,7822239234750920949813),(497,1040440927611838622),(502,117107921231941),(503,7379382229959803895880),(508,115707470561658533639727972075182512717828),(511,122060086567113),(522,1013430326977077401),(529,131407411994782),(535,1121519467014725816),(536,128655075131455),(545,14499523693536048365572),(547,53332622876701),(553,986407077932343449),(554,104465887043737),(557,508960090381426713),(559,50583239729172),(560,3691421732),(568,1121519467014586537),(570,136355147202628),(574,122610245107886),(576,14966177854),(582,1121519467014463641),(584,1157548814259364036),(586,636369190498259519748537761928),(587,101167351554151),(588,1121513417351569544),(589,1121528813870031017),(591,72846377827951733141864608),(592,75264229467180991491211424),(594,1053968767917088808),(599,53332622925856),(600,60480052076579),(608,132507192058014),(609,6107602964),(610,75263823616291722006790296),(613,7010555477762724118622),(616,130857454854339),(619,1121528264315855017),(631,1053941280126369860),(632,136351656140851),(634,88521156264087),(635,1008922876978110518),(638,7382851658),(639,7382851626),(640,67707668218679194840424533),(646,7181082669),(648,14315182367881767813124),(649,616563660768700034604783272088),(653,132507057873052),(654,53330475188249),(655,16108069098),(656,136902688047273),(657,9187406390848056967318),(671,1121528813870391449),(674,1121528812662071465),(679,75264524637599219836289193),(682,153825908700793101251322232788104696086532),(684,102266796671027),(687,136905372795105),(688,508960088367898649),(689,569520125960764493327401394258),(691,9187564045975026213039),(693,8634085135079263502435),(694,9445854494552153727129),(697,1121523864859648153),(700,1153058408905498777),(703,16644472893),(705,1153058409308160169),(722,14351864145614343290884),(723,414377900465627161),(724,14499438098204019703812),(725,1769969080590188548),(726,14647012050793696116740),(727,1121523864859771033),(728,15089787958356128956422),(729,14315015698961427202052),(730,14499483139698522718212),(731,3186987),(732,14351918195407746891782),(733,92365486776373),(734,14610172612439680614406),(735,3219733),(736,3219755),(737,1121523865061073049),(738,3219787),(739,3252501),(740,50583239729188),(741,3219739),(743,53330273804313),(744,3252519),(747,8265123246300959277108),(748,1121523865664954521),(752,1121528813467664553),(753,990910679573160136),(754,3252551),(755,1008916274069856328),(756,128655075131486),(757,1008926177526276180),(761,7181492286),(762,1053925883272618008),(763,132507124949193),(764,1117005970104869047),(765,18611342128974990463307539328226426886),(767,77379554481080115716653208),(768,1013428677709832349),(769,1013430876934635679),(770,131956831903799),(771,104465886920863),(772,7584202832),(773,7158165462447820128407),(774,46732801245209),(775,130305551278274),(777,8302025743848535867566),(779,6912581673),(780,1008922878186070088),(782,50033483989065),(784,56628808704041),(786,6107603017),(788,16644489279),(791,50583239802947),(793,32439150133274),(794,62129655382057),(796,8781695141206379913374),(798,1121523314298650777),(800,1121523315104096440),(802,828761848514101396),(804,3959857193),(806,9187311813598091051032),(808,972886384183623829),(810,131957100691518),(812,136904701452350),(814,118761551593629),(817,819754099502702646),(819,131956831862878),(821,7379517335199241879606),(823,132506654728361),(825,128656686538949),(827,954846690396504123),(829,770079),(831,7181492294),(833,569483248557709473859642834972),(835,1153058409308422345),(837,15435915332),(839,1035920280520540213),(841,122060287697055),(843,1044962121640165574),(846,77380440019371244205277336),(899,1121528813937500373),(924,972894630655205529),(926,1044962122244227267),(927,118760544854169),(928,14462598659850004201478),(929,1582191371073917402547305542893572),(930,1008922878186094661),(931,127008694321353),(932,7382458423),(934,1153058409375260853),(936,463904850171019305),(937,8264952076524132671509),(938,842274297670394025),(939,1121524965176991913),(940,62129789820970),(941,136904097570966),(942,53882177364018),(943,1121523865061089433),(944,53881774612516),(945,56630352207925),(946,1121519466813399224),(947,1121528813870391512),(948,136905372786913),(949,1121496924677259414),(950,127007888842902),(951,136905305579689),(952,136905372803077),(953,1121523865061073065),(954,14496096279),(955,1040432131384615062),(957,118751416999986),(958,120409812099222),(959,6510305339),(960,663631),(961,1040432681274646678),(962,140754200207544),(963,136904768659640),(964,990910679573176515),(965,1121500773102297238),(966,647230),(967,1121515067961417897),(968,1153058409979510985),(969,123709756735638),(970,131957100298334),(971,508946892819038233),(972,1153058408301519029),(973,58829979639870),(974,1153058409979633880),(975,62129319878729),(976,53332488708128),(977,130857454854345),(979,37387422310436),(980,6912786470),(982,123159933780061),(983,5192866378963167584036052075561112),(984,1085494516138827945),(985,6912983119),(986,1121523865061089461),(987,1044962118888358051),(988,770103),(989,128654135631912),(990,136904768422041),(991,1153058408301502617),(992,34088551882790),(993,901175),(994,1957943),(995,1564766),(996,132506722296015),(997,9187437925391297478809),(998,136899465764917),(999,828762948092846233),(1000,8486511182489721307232),(1001,106180727402950718832180059500200715141124),(1002,981901279079587892),(1003,16644915299),(1004,53330273820697),(1005,15705358435),(1006,954865382094250042),(1007,1121523865665069209),(1008,8892375605650046607528),(1009,954865387664900180),(1010,70126220762173494508462216),(1011,8486484160891957084250),(1013,59380205264969),(1014,382838957366747161),(1015,436889298781020182),(1016,32439284441120),(1017,7181492262),(1018,98966449619093),(1019,1053965470321664096),(1020,34088551882774),(1021,8264979098119480754224),(1022,508966138702209097),(1023,981901277200539672),(1024,7584178244),(1026,15287846144530282596244116079808397316),(1027,463924642386993193),(1028,3959873558),(1029,508966138030923824),(1030,508967238280945737),(1031,1121499673590669476),(1032,1564782),(1033,3691421734),(1034,1035947775290556499),(1035,6863008549518382473268),(1036,954862088324022309),(1037,7584178270),(1038,901179),(1039,1044962120432017571),(1040,1153058409375244457),(1041,75264192600692998406480008),(1042,131953878474810),(1043,50583239802953),(1044,62129789829161),(1045,53332622934041),(1046,62125158744072),(1047,794655),(1048,136903963353236),(1049,1153058408905482393),(1050,770107),(1051,3691421718),(1052,32988906012713),(1053,7584145502),(1054,508960090515800137),(1055,959367338091905177),(1056,136904768561336),(1057,1121523314768552072),(1058,1121528813467279513),(1059,140754199945369),(1060,59380540547113),(1061,3959857172),(1062,1121496923267866760),(1063,72544367770006857094742232),(1064,1121528264181678296),(1065,1121528264113987696),(1066,7181492318),(1067,53332488708121),(1068,62129588052009),(1069,12483739711),(1070,127008492921033),(1071,8486511180289757937703),(1072,50583642480713),(1073,34088820318250),(1074,50583642480708),(1075,1153058409979224233),(1076,3959873574),(1077,59380540809289),(1078,1121520016971964612),(1079,50033483751449),(1081,62126433984553),(1082,16107659373),(1083,1040435979876753577),(1084,1121515067961442473),(1085,7382769755),(1086,1153058407294894249),(1087,140754200305848),(1088,119860995301469),(1089,1121525515335098537),(1090,6510010399),(1091,7583735849),(1092,16108044397),(1093,7248633924),(1094,12483739742),(1095,1071984270166646959),(1096,9187514493733063663766),(1097,136904298971334),(1098,8855491099960051826794),(1099,3691421737),(1100,128655075156022),(1101,4161232944),(1102,3959873584),(1103,1080962873528082484),(1104,1008926175513010230),(1105,64079931448118264283693118),(1106,1121523315305275561),(1107,1153058409308397769),(1109,1153058408100192409),(1110,62127776063529),(1111,8855491107656766758966),(1112,8855410035162194886711),(1113,104465954168985),(1114,8560329704875088322761),(1115,153823748644452721044383326987583305596932),(1116,1080966177231274096),(1117,122060287697049),(1118,122060086370457),(1119,122060287074407),(1120,140754200363221),(1121,136903492624407),(1122,118751417032759),(1124,1117019163639373865),(1125,123157383282747),(1128,360328106927792153),(1129,1121520016837247113),(1130,1121518366496317602),(1131,382838957232504861),(1132,9187559539626552500393),(1133,140754200355017),(1134,1053952271215927332),(1135,6510313551),(1136,2751758353),(1137,1040435979876753583),(1138,1121523315305259177),(1139,127007083389081),(1140,140754199961753),(1141,436883252675256345),(1142,1080992568462663776),(1143,1080992565509873716),(1145,123160000020576),(1146,1035947767908507733),(1148,6510043161),(1149,1067465274222354596),(1150,9187478464378503086104),(1151,1117009811952025624),(1152,53331616145440),(1153,136355147202671),(1154,1121480424015978546),(1155,7181082665),(1157,1121528811856789657),(1158,1071983718196240559),(1160,128106796474565),(1163,136905171460297),(1164,46733204037657),(1166,123709957791897),(1167,7584178238),(1168,62129588314185),(1169,59377654865956),(1170,918837140670292132),(1171,53332622835743),(1173,112163609436357),(1174,75264229467177692486492308),(1175,1342130966160039973),(1176,131952670105653),(1177,810733705035440277),(1178,7382720591),(1179,1035950523265114309),(1180,1080992568865931446),(1181,1085496718383702182),(1182,6912958543),(1183,102266795696182),(1184,22064851724982127205335044),(1185,32988905807891),(1186,990910679572979865),(1187,50033483923482),(1188,136904097571014),(1189,3221463065),(1190,59377654865961),(1191,7248191529),(1192,436899197338689561),(1194,1121513417821560985),(1195,123709823819924),(1196,9187564043225441697945),(1197,1724175665335251888982071854546948),(1199,7584104516),(1200,876580),(1202,132506923622601),(1203,14352066847730554765318),(1204,3557179412),(1205,3691421716),(1207,46732801359897),(1208,29017540363932835590045702),(1209,4161011741),(1210,1121523315305283753),(1211,4161183792),(1214,7822248249101095469207),(1215,117111143178393),(1216,4161118249),(1217,6107603012),(1218,6912720943),(1219,843823),(1220,1826875),(1221,508960090515644441),(1222,1121528814340202694),(1223,876612),(1224,131956831846452),(1226,62128581681225),(1227,88521290481813),(1228,1053965470590500970),(1229,1121527164602491046),(1230,123709890928812),(1231,819742003801809045),(1232,8191327246312715518101),(1233,1040451924942938303),(1234,12483723325),(1236,1121513418693992617),(1237,1121528811856781465),(1238,8855491120852920500320),(1239,1013427025690697876),(1241,855784546662473897),(1242,594281345077744705445953872008),(1243,1040440927007817886),(1244,12961514535936590303646308439838212100),(1245,1040435979809628329),(1248,1076489519061254295),(1249,130857387450534),(1250,6913015815),(1251,4161183776),(1253,127007083389097),(1254,1121528812863398057),(1255,123709823819797),(1256,14315177848892333588552),(1257,53881573138485),(1258,1080978823360086213),(1259,507921),(1263,136904768299161),(1264,842274297536159913),(1265,136902687924377),(1266,128108004450501),(1267,1080992567657136190),(1269,131956831895610),(1271,1035930180957569126),(1272,6044420523312590535692965839675418),(1273,1121528263644741816),(1275,837768498012176421),(1276,13758865594),(1277,1121509569195131033),(1279,16644964582),(1280,119858982142042),(1281,1121515067961434281),(1282,12483739758),(1284,6973698017312745242760),(1286,16644522094),(1287,9187559535777724948661),(1288,136904768397465),(1289,113262516879511),(1291,131957100691567),(1295,8855274917277635280954),(1296,59380809244745),(1297,1053968770869878868),(1299,1053968770064572488),(1300,878301993499820183),(1301,14495965237),(1302,6715425574332597444662),(1303,113261980008599),(1304,128654940938292),(1305,1053968770065154120),(1306,1121496924676776039),(1307,136905372278937),(1308,72846340749794557503545480),(1310,131956831862838),(1311,131957100691511),(1312,4161241119),(1313,131956831617048),(1314,128655075156031),(1315,819747498741907505),(1316,1121499123834806441),(1318,1080992567657357396),(1320,1080995317913600191),(1321,1080992566852051016),(1322,8855491114255045263412),(1323,1121523315909574863),(1325,8892375605648972603550),(1326,1121523314298626201),(1329,1153058408100339881),(1330,3557179428),(1331,1121499123700572329),(1332,1153058408100077721),(1334,1121513418693976233),(1335,60452932317558084689690676),(1336,16644915309),(1337,136353670561861),(1338,6044425489279064998303697939562530),(1339,67707668128637988081483835),(1340,1153058409308135593),(1341,70729539901752157729030229),(1342,136351925567508),(1343,62126568210473),(1344,62126568153129),(1345,131956025909338),(1346,136904701305001),(1350,136904298455190),(1352,119858981978175),(1353,128657491075162)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2473765,get4 s2473765 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2473765 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ae4238c29708e1 0x1a8a01cc4010072 0x1bc436689f71282 0xb2c3cc88ab0256) (w 0x1bd41dc80390b3e 0x19e4323840106c2 0x27ac37c80f10c2a 0x31e20780c68073)) (q (w 0x1832078c33f038d 0x1b320e3c6cd13ee 0x200437d4361910e 0xc5c21f86f50b16) (w 0x1bdc37887690dfa 0x3c437a43b98072 0x1bdc1dc841b087e 0x16e428840f18072))) (q (q (w 0x8c42aa85570a5a 0x11ac49343b9876a 0xf4c3ee80f088d7 0x121627183b081e3) (w 0x1a8c1b9814d0dbd 0x14ac23480391316 0x191c1dc43738dee 0xdcc23586150cf2)) (q (w 0x21421b9c6f7076a 0x1bc41dcc4e1082e 0x3c4379803906e6 0x1bdc22584490a96) (w 0x27dc28584ba86e7 0x162c18386fb0ad6 0x11f4260888e8893 0x10040a684c508fe)))) (q (q (q (w 0x136c07886f3086a 0x10ec37a80390132 0x112e37b83730dfa 0x10d41f480a112d5) (w 0x1bcc01c80990d9a 0x1b7c1b986fd01e2 0x3c437984010896 0x17fc1c0835686e7)) (q (w 0xd5e20983d10c02 0x112e20987670389 0x268452b89d50c05 0x104c3b3888d08c6) (w 0x251422583d112ae 0x1bcc1b98413086a 0x25aa234c03901e2 0x1b7c23486cd139e))) (q (q (w 0xdcc07886f3086a 0x1d9c1b086fc88d3 0x104c23488a50d72 0xe407886f306e6) (w 0x87c4e0850288d7 0xa1c3b5860305e2 0xc9430781a90702 0xdf44ab829300de)) (q (w 0x104c3da84e107a2 0x27044868214843f 0x25241fb847908f6 0x200437d821f0602) (w 0x1bf421a83d1060e 0x11a423580390ece 0xdcc07886f30826 0x1364247884e81e3))))) (q (q (q (q (w 0xa1c1a189a31292 0x1e643da829300aa 0x8540c4882c842b 0x239435c803b0dfa) (w 0x15435186410de2 0x85601c829307ca 0x16440c181e302e5 0xcd20b9c86d133a)) (q (w 0x1bdc4058155045e 0x6a414382d102e6 0xfac412821500de 0x191c47286b907ca) (w 0x1bf407884bf0cf2 0xa4c32086f100aa 0x85620086a30072 0x85610a84190e71))) (q (q (w 0x7f407c89f900bd 0x68441f89550086 0xc9207cc2930c82 0x23940c380170786) (w 0x9b413581fd0c82 0xe410a84010526 0x1bc43cb86fc830f 0x1a8c0ba80390c82)) (q (w 0x15447286b901f2 0xa4c10a818707c2 0x7d401940f98072 0x27e41668a1f11f6) (w 0x20944af84a90df6 0x23941be80f9101e 0xc1c0c383e10182 0x15432086fd042a)))) (q (q (q (w 0x26e2019c0390526 0x18d417b81190766 0x165c295852d0382 0x1ae411c803b104a) (w 0x191c20988e510b6 0x1a8c01986150cf2 0x190437880550dfa 0x164c19a40c18072)) (q (w 0x1bdc42d856081f3 0xcc01c80550dfa 0x2392060c0c10d46 0x30435c81878802) (w 0x116c37840c18072 0x3c401c854b03f6 0x1bf20e0c6a30dee 0x14401c81c10136))) (q (q (w 0x54c17b41c18182 0x210c37841f585ae 0x7ee1d680390766 0xec3a0818f1059) (w 0x26040fd831b0b6a 0x252c1c781f510b6 0x191c4128a1f0c6a 0x1b7c1e986150cf2)) (q (w 0x1bf411c84830d46 0xa7402880330d72 0xe40e087690182 0x14652e87ca8067) (w 0xce01c80330342 0xcc36688970dbd 0x30601c81a10d72 0x1b3437e88870d71)))))) (q (q (q (q (q (w 0x684060829912b2 0x2532060c0330072 0x136c49d86fb0a16 0xe444389a50dfa) (w 0x17ea0c7c0330d9a 0x119c16e842906d2 0x1bdc11682330a3a 0x19e4323859f0ff6)) (q (w 0x3c401c84bf0c2a 0x70637e80c10d46 0x229c0fac9410de1 0x2ac13085750382) (w 0x63c0c481b9134a 0xe430a86790c8e 0x30435c86cd0d46 0x7d2055c03313ee))) (q (q (w 0x63e30a86790c8e 0x63c20b844907d5 0x269413280a10422 0x27dc06086a30d9a) (w 0x2ae05586f50066 0x63e1d3839f1049 0x14740c789a910b5 0x30435180390dee)) (q (w 0x30601989a50156 0x1b7c44688c3106d 0x2ac0608413114a 0xce01986cd0072) (w 0x1b32055c4130ecd 0x1bcc01c809b041e 0x1a8c060c6f70066 0x3020c7c40f080e)))) (q (q (q (w 0x3060c780390ece 0xe426d875f0dbd 0x37c35c41b9831e 0x1a8c0dc818f112e) (w 0x1b32060c0390182 0x30601c80c10136 0x9cc207885b0ef5 0x284436640df8492)) (q (w 0x265437840df81be 0xe41e386cd038a 0x1bf401986f301e2 0x37e06f86a30182) (w 0x1bc40c7c0f1104d 0x1bcc01c80df09c2 0x15c44af41b98066 0x1bc418b80c10dfa))) (q (q (w 0xcc379803909c2 0x1bca06fc0df0372 0x3d20c7c033031e 0x102c19f8917007e) (w 0x63c37884e1029a 0x37c36f8039036a 0x120c25486fb0ae2 0x2a1435c40f58182)) (q (w 0x37c36f803901ea 0x15c407883d481eb 0xcc37986f1062e 0x106c3da836081e3) (w 0x2a1435c80f109c2 0x1bf401c80f50dee 0x257c06f86df0182 0x1bf401986f3062e))))) (q (q (q (q (w 0x1a1a078c6f10182 0xa6431e40f58b46 0x6e62708840831f 0x3c407ac40b01e9) (w 0x71a0e0c0c10072 0x70420d8a030f6a 0x63c35184e10de6 0xe406f86df01e2)) (q (w 0x11bc33d40338066 0x1ecc29a83948073 0x3c61c3832481bf 0x63e1fe834507e5) (w 0x27604e81450029 0x4e04e81450025 0x1c2204ec50b0d5d 0x142c38a41458a16))) (q (q (w 0x71e28587268383 0x7d6285851903e1 0x33a0fdc0d50f05 0x892067c343068a) (w 0x34e1fb83f301a6 0x36a0fdc29503f5 0xd0c1a280dd14b6 0x130426880da83fb)) (q (w 0x85646580328423 0x31405d858f01b2 0x8b622b8830843f 0x2222117c29300a9) (w 0xa5c1e24233946e 0x24640e084010b0e 0x13a41548233013a 0x142c39642339112)))) (q (q (q (w 0x8ce11985ba84d7 0xcfc1fb840b14e1 0x9b406e821084db 0x222426e833f103e) (w 0x7ce26781f28423 0x163c549426d8a4a 0x8461088144850f 0x21ec54981f30ef9)) (q (w 0x222426080dd0a4a 0x130406e826c83e7 0x71c23d83fb1112 0x222426080dd03e6) (w 0x7cc4c68a7083e7 0x11ec006426d9112 0xa1426c42d788f2 0x3041198a30850b))) (q (q (w 0x136c538431b845e 0x6ac2698889066b 0x7cc269436183e6 0x3745468a7086d3) (w 0x5bc18d85a086e7 0xda40d18373038e 0x7cc10883491112 0xd141b0800d05d6)) (q (w 0xc6e444833504da 0xf8c146833503f9 0x7f618d826d1112 0xfd45498463095d) (w 0x57c2be80330b1e 0x28c40e3816f0466 0x5341178a8d013a 0x8441a4888914e2))))))) (q (q (q (q (q (q (w 0xa2403a834503e6 0x37414681a3099a 0x5be136831b03fa 0x29c4119809b1461) (w 0x1da444441f39112 0x7cc0e381fd94e2 0x71c1b2828683e7 0xeb40f9803303fa)) (q (w 0x29c426d85050aca 0x75c54941f39112 0x5bc44c821f03fb 0x22240f9859f038e) (w 0x75c143421194e2 0x16bc14f88cb0066 0x5bc44c84db0342 0x22240f9859f038e))) (q (q (w 0xa8a10fca710422 0x10042c381cf0136 0x136c108816f043e 0x71c0fe888914e2) (w 0x226444481f30b3e 0x22643e28a7102de 0x163c019416f82de 0x7f60b7826a83e7)) (q (w 0x30a108c59f0255 0x30e2748545146e 0x64c403877504f5 0x31420087db0f76) (w 0x291444c81fd02de 0x87c3ab80c2843f 0x5bc06283491112 0x8ce01b886c843f)))) (q (q (q (w 0x232c0f9426b8abe 0x11c4143c7b504db 0x141401b888904d6 0x87c0b780c50802) (w 0xa6414985128637 0x2f428943358802 0x5bc444854f0802 0x57c01d80ec86c3)) (q (w 0x87c1b08453013a 0x153c1f587bb0142 0x100413581c70636 0x5bc4448505018a) (w 0x20ac04e421f8692 0x71c09284670876 0x1e644e6859f0086 0x87c54983491112))) (q (q (w 0x144c43781c084d7 0x2a4c1a4816f013a 0x9ae1358a31043e 0x3dc1d2814313f5) (w 0xa6406a873f0086 0x22241358a371176 0x1eb442b426b8692 0x103c203809d038e)) (q (w 0xc6e10f8a930802 0x87c549843b10ad 0x252418087ae86c3 0xefc1c385fe86d3) (w 0x77c265437380b6 0x39a0efc05f047a 0x7d441881530142 0x80c0ef811308b2))))) (q (q (q (q (w 0x3401d85910f66 0x118c23c82830f76 0x4ac06480dd0502 0xcac44883690b0a) (w 0xd840e3859f06e6 0x5bc28b8889013a 0xd24135821f03fa 0x24dc39f40e78636)) (q (w 0xc6c13580e71176 0x1eea073c34902de 0x222425c817d146e 0x1182089c16f0fb6) (w 0x39c44c81130966 0x167c0eb81c68227 0x103c0898a310f7e 0x226410f8a931112))) (q (q (w 0x11bc3dc411381ce 0x1f0c29b853503e2 0x2a4c28b850b0a32 0x39c44c81fd043e) (w 0x56452282f483bf 0x44c04e81df0586 0xb7452040e781ce 0x39e0738a708227)) (q (w 0xffa0efc47b0d25 0x1ed408741f588f2 0x71c43784671462 0x314549888909ce) (w 0x29c4205816f07a6 0x1522101c0e7028a 0x15bc2b281c905ce 0x167c1e085670b12)))) (q (q (q (w 0x5bc282840b0406 0x5144448a7109ce 0x1e420e4c0e101ce 0x22240738145082e) (w 0x26a4143420394e2 0x2a4c0878417043f 0x71c0b784870876 0x514538888909ce)) (q (w 0x1f64060416f81ce 0x119c54988990b1e 0x167c0e3815f02de 0x22240e481c10406) (w 0x119c549821f14e2 0x167c0e3815f02de 0x7240e084170406 0x5144448a7109ce))) (q (q (w 0x139c2e140c181ce 0x39c0a284211112 0x5be53880c1013a 0x28c444b89e30f75) (w 0x274073814502de 0x22620b7ca710182 0x30404e816f1356 0x2224073814514e2)) (q (w 0x13a420c80bc813b 0xa6445585870b3e 0x253c36540bd8832 0x27451b87cb0d6e) (w 0x253c32640c1817a 0x384150829f0d6e 0x2f4060890b01cf 0x105c2c340bd813a)))))) (q (q (q (q (q (w 0x23418140c189ce 0xcc43f9867f105e 0x1b9c0af80eb01da 0x19d420085850b3e) (w 0x304370803b0c22 0x1b2a060c6e90dd6 0x1adc4a780c100aa 0x13a43c340c18d42)) (q (w 0x30605e809d0182 0x41c17e82b914e9 0x177c10385b70b4a 0x147404282f90bba) (w 0x248c25a894302f2 0xafc254815f0a1a 0x21438386e6810b 0x6d4274829d0d96))) (q (q (w 0x19d4375854b013a 0x2f435086430c22 0x118c4a440858182 0x26c1c886e8828b) (w 0x2f406080850546 0x269443940858dd6 0x30615486db0d6a 0x1c3a0b7c58b11dd)) (q (w 0x920e0c6a9015e 0x28a41a34025887e 0x128c09f83f4838f 0x7261138a12827f) (w 0x198a101c49507e9 0xcc2ac885b0ef6 0x87e48f86d8840f 0x39c51581950b1a)))) (q (q (q (w 0x2dc4ef820710ea 0x39e20385870fbe 0x1b2a103ca2b043d 0x81a10fc6b7110e) (w 0x87c20382d90b1a 0x39c279814d016e 0xcc49880c0840f 0x27ea103c207044f)) (q (w 0x28f40ef891d08f2 0x138c4c884071456 0x80a073c0e7040e 0x226a101c8090192) (w 0x80c35b420790b6 0x2dc20382070472 0x10c0a684e30066 0x101c3df829f09c6))) (q (q (w 0x1a101c0e71422 0x4dc25e40078f9e 0x143c25684ab0cce 0x189c346871d062e) (w 0x1ac2cb85290cb6 0x2dc15782d5056e 0x28f4128826f018a 0xa7c50884f3000e)) (q (w 0x1ae019820301ce 0x13cc00386051479 0x1ac0738a11053e 0x197c11c8160800f) (w 0x1634362871f0d22 0x4de24182d9123e 0x4dc370858d0321 0x163438f41378b1e))))) (q (q (q (q (w 0xb642c689e682c3 0x2dc07081370dc6 0x39c50884e300d6 0xd6a003c007029a) (w 0x25144bf848f08ae 0x39c3df8a11000e 0x13d42504007880e 0x1ae20386010eb6)) (q (w 0x39e17681a70b21 0x39c0f287c70451 0x138c26484cd048e 0xfc41a3800d0a46) (w 0x1ac231847908f6 0xe244ab823300de 0xc0402e84570702 0x5ca035c0071222))) (q (q (w 0xd0c266806f03c2 0x1ec28140e7933a 0x72c49c8547001e 0x299c0c280170366) (w 0xbbc07384f3068e 0x1044d0807700ea 0x1d6c009899d0af6 0x115c18284070c02)) (q (w 0x66c1a0400f90da 0x5e1d58a09033e 0x39c03782e902e5 0x63c1a184cd001a) (w 0x3c0ef801709e6 0xf943ad899d0026 0x1ac24883eb10da 0x180400380410af6)))) (q (q (q (w 0x24fc179400f880e 0x22c437640178016 0x5c0058a4680d7 0x784019885b00d6) (w 0xfac03789a105de 0x1d6c19280c90026 0x11442478457133a 0x1dcc3da8601000e)) (q (w 0x184a005c4070e7a 0x99c03783810f6e 0x2c1e88957064a 0x3c2c3873d068a) (w 0x216c462400b880e 0x5e51e80330027 0x101c3da8a3f1479 0x1ed400580170b1a))) (q (q (w 0x36a005c407001e 0x6140c0805f063e 0x67c4d982190396 0x238c0e484d8801f) (w 0x1ed400784f30356 0x344ab899f0526 0x11e423d848f0922 0x104005889307ee)) (q (w 0x2e2038601000e 0x267c514832507d5 0x101c44983f708f6 0x99c1cd8172801f) (w 0xd0c26683eb00de 0x2674279800f1222 0xd5c3cc829d08ae 0x101c00588c10b0a)))))))) (q (q (q (q (q (q (q (w 0x212c060400b800e 0x144c27182a2802f 0x1614460800b000e 0x2224277406b880e) (w 0xe042ff40778b1a 0x1ac014891100b6 0xa620388c1000e 0xca035c4071259)) (q (w 0xa341748017802e 0x13341c1800d07e2 0x77c2798997068a 0x1ac0508029052e) (w 0x1614460800b000e 0x7543284029880e 0xe74279405380a6 0x23042c282970506))) (q (q (w 0xa4449840707ee 0x3c4cf822c80d7 0x224c1fb847b00d6 0x3e00384070052) (w 0x150c52882b1002d 0x284279890d01f6 0x212c01940178fea 0x5c27187551322)) (q (w 0x1b0a00bc0a10af6 0x22e2014c2fb110e 0x1a2c01487330b1a 0x161c34b82971322) (w 0x4a4006899f002e 0xfdc029847908f6 0xc1c00784071126 0x1c005895707a2)))) (q (q (q (w 0xf441838076802f 0x1e52029c00b044e 0x26dc02988a51106 0x1d6c4488a8d08c6) (w 0xc9402d81d50652 0xf444ab80170602 0x5e0058007080e 0x2524499892b07d5)) (q (w 0x123c22b84590eb6 0x101c005800f002e 0x254436d400b800e 0x165a007c72104e2) (w 0x75c3694017832a 0x15742cf80370daa 0x144c2c3858509e6 0x14e36582a30802))) (q (q (w 0x16e2c384e7113d 0x1b5c1518053082e 0x102c02d40538d96 0x16e36b82a30d96) (w 0x1614279859f0bad 0x1b52035c0c50b0e 0x1ac203807783ae 0x1b4c36582a300b6)) (q (w 0x1872029c053018a 0x1b3c368805b8faa 0x1da035c4250372 0x6e42a5806b0016) (w 0x1b6c3b4807680d7 0xa8c02986cb00d6 0x5bc3b4826c80d7 0x14c00b806b0da6))))) (q (q (q (q (w 0xa0c2ad84d4802f 0x14e3b6833f06c6 0xa5c45284970e5d 0x284132817d0d8e) (w 0x27425a830707d6 0x1ae39984a90826 0xe42dc89671269 0x1ee27287e480ef)) (q (w 0x11143d6858f0fc5 0x162c3fe81b08183 0x30411787170a1e 0x3142058619150a) (w 0x111420384010f5a 0x162c06c87ac8183 0x162c0e740e78f5a 0x264073826c81f7))) (q (q (w 0x101c20087ad018a 0x10042c587ac8133 0x1d2427b4129880e 0x4de3d6858f0066) (w 0x30407388290d81 0x6c42848527026e 0x101c04c83270252 0x102c4d640998802)) (q (w 0x1c42060c4070802 0x162c38d40e78a02 0x26420580c101ce 0xc4a060c4070802) (w 0x179c1f740e790ca 0x4de1da83648253 0x101c04c80c10252 0x1c5a0b7c40b081e)))) (q (q (q (w 0x4a4073816f062e 0x103c20380990182 0x97a060c4010816 0x102c38184070802) (w 0x225c37440c18182 0x104c119858681cf 0x4a6149851f13e6 0x18d20b7c4e1142d)) (q (w 0x230c2434173876a 0x1fac21d871701d6 0x1ca40af803b0952 0x9c438586c70e42) (w 0x1b0444386d481d7 0x5bc29380ea8323 0x3ae50b888909c6 0x1c2436281730e4d))) (q (q (w 0x138c0b780eb0e66 0x1c52075ca171112 0x5ce38483170016 0x16ac1b880fd0859) (w 0x7c42d887410bda 0x1a44315865f0072 0x7c20d3c4ab0ae2 0x5ec0d384410072)) (q (w 0xecc0b984b5097a 0x14b439987090c6a 0x1ccc362871f0a56 0x138c29381739112) (w 0x69e50b80eb02de 0x56407e80a30235 0x16cc2d682c30882 0x5dc0bd830b0b7a)))))) (q (q (q (q (q (w 0x222c18a803900ee 0x1c84299853112c2 0x1a54138870b0d8e 0x22240d386610c5a) (w 0x5bc27181730952 0x225203bca1701d6 0x265438a81ff0b1e 0x55407c40a38e66)) (q (w 0x197c05185f5107a 0x1ccc29686c50d22 0x10d41e881b08147 0xdc25f84830146) (w 0x138c0b787090a3e 0xd3a051c077142e 0xec2398893065a 0x3ae38483170d8a))) (q (q (w 0x293407580070d5d 0x138c05187270466 0x285c03b851f02de 0x16e40ad85b28147) (w 0x284376888501da 0x100447683eb0252 0x5ec18b87170466 0x258444583150db6)) (q (w 0x1c2c363803b120e 0x1984316869504e2 0x5bc29385330a62 0x147c01b888909c6) (w 0x285c03b80a30952 0x1c84293871e806f 0x28e3bf803280ef 0x23bc10788c11499)))) (q (q (q (w 0x168c50b803714f2 0x221c36240eb8906 0x158207cc52701d6 0x3e4477874d0862) (w 0xdc2d180eb0d8a 0x2652075c4830a4e 0x145440540f98362 0x3ac2fa40fd846a)) (q (w 0x4a642581f281d7 0x54e16e8153138d 0x20b413d80e505ed 0x17d429284d30312) (w 0x8e414986eb0862 0x104c2c3829d0d8a 0x285c29380eb0e4e 0x221c47740e5806e))) (q (q (w 0x38c4e3415b81ca 0x5ce4b587f902df 0x23bc0ad824505b2 0xdc209858701ca) (w 0x149c07587270bea 0x293418485f481cb 0x1c7a0adc8ef01ca 0x2bc0ad843f0252)) (q (w 0x293429385f511de 0x714384412981ca 0xcc2c78077004a 0x10c40c5816d046e) (w 0x1a442fa80e5149a 0x4a4375865f0c56 0x1ed2072ca170a4e 0x1c9c09480e5080e))))) (q (q (q (q (w 0x39601b852701d6 0x1b140adc40711c9 0x3ac393812901ca 0x294a072c527142e) (w 0x149c210841f01f2 0x25d4075c3d301ca 0x3e607282a1142e 0x4a601b85c311dd)) (q (w 0x1b1414c84311501 0x3e407280eb0252 0xdc07585870a4e 0x1b14443812881d7) (w 0x3ac52681a10832 0x39650b852701ca 0x97405b806b0545 0x161c2c085a3057e))) (q (q (w 0x1bb2035c0e5006e 0x161c03582971456 0x1ae20080e5006e 0x16042d1844b0015) (w 0xdc03588ef0802 0xde07280b7142e 0x71452983170171 0x293407280b7142e)) (q (w 0x130c03b406b806e 0x2bc48c86fd0b1e 0x394138806b11de 0xfaa01bc037149a) (w 0xa642d7406b81e2 0x116c05083ec80ef 0x57c1da80ed11a2 0x163401940b98076)))) (q (q (q (w 0x9341fc87a681cb 0x253c1308519049e 0x1ed2075c17d057e 0x1ca2076c74d061e) (w 0x1c7207cc72108ce 0x3e4233812985f6 0x23c2d540f98242 0xdc20bbc95f07b6)) (q (w 0x17140bb837b0622 0x84c29581350e82 0x5ee21585950b32 0x59c03688110695) (w 0x2074019829311aa 0x251c40a817682cf 0x17bc1db831906f2 0x18d429685b90e82))) (q (q (w 0x11bc236850f1052 0x1c74313868d0cb6 0xd2417d88f50d86 0x5de13780c50906) (w 0x59a0d3c15912e5 0x16cc0d383590b26 0x11b41b789870b72 0x1cbc30b84a708de)) (q (w 0x1a5436382710e42 0x118c0bb86610c5a 0xda0b3c26f018a 0x20d401985950b1a) (w 0x1634446416782ce 0x59c52e81c482ef 0xc342c5803682cf 0x3b606284e101da))))))) (q (q (q (q (q (q (w 0x199a0d8c0370b29 0x102c46d879901f2 0x3b60b385a301da 0x6ac006840903bd) (w 0x15da06ac0d5051a 0x1d0a0b3c4ad04ae 0x23620d9c6650c62 0xe5c19941b98176)) (q (w 0x636258818d0f52 0xcb426c85250aa1 0x20c1a983510966 0x238433e808100fa) (w 0x1a6427084db0d2a 0x7240c481be8393 0x6fe49d808100fa 0x5f4040807d0375))) (q (q (w 0x1f633881bf0312 0x155a0ddc1891275 0x1f40dfc6950a1e 0x6fa03ec0810106) (w 0x1f404080830136 0xb6433a407d8d32 0x20c2838552837f 0x7c42a580370102)) (q (w 0x124031804500c2 0x1a52040c04700ca 0x1a6403e80810136 0x20615f807e80fb) (w 0x1f603e80838ce2 0x520e4c31d07c9 0x874158858f023e 0x5c40d780a70652)))) (q (q (q (w 0x203c102834b0f16 0xb4433c81bf002b 0x1fc4eb82b3056e 0x204338807d036a) (w 0x21340a1812280fb 0x90a03fc419117a 0x1f434c40818086 0x22c0c289ae80fb)) (q (w 0x83c338408b817e 0x100433486810372 0x1a6403e866d081e 0x1dcc04140a78906) (w 0x19b434c84e3014e 0x28ac33840a780fa 0x101c45287730cea 0x1a6427180a70d12))) (q (q (w 0x2182053c07d0cda 0xbec34a411f886e 0x47c43f86888247 0x19f434080c50d0a) (w 0x1f4336887d0f0a 0x48a0a1c699014e 0x12405386830b3e 0x18c0238065008a)) (q (w 0x1160a1869900c2 0x1a6403e85210cd9 0x11c08f867c808f 0x1a6434080c50d0a) (w 0x86c0228689014e 0x1a6403e866d008a 0x11414e8082808b 0x11603e866d0d32))))) (q (q (q (q (w 0x11e4c88a6d055d 0x2472024c1bd0c75 0x129c4e2406188f2 0xbc015882c80c7) (w 0x190c41b863e80cb 0x196c01688a511ca 0xc5c1a7407d80c6 0x19431d40838c9e)) (q (w 0x167c203866100fa 0x1f62a585a300cb 0x1ee432188a50091 0x196c017802b08ce) (w 0x126032865700c6 0x194c4a7858b03f9 0x196c04d863f0092 0x3ec31d40a780c6))) (q (q (w 0x18fc0248653014e 0x196c03e86610136 0x83c31f404980c6 0x196c4ca86610136) (w 0x192c327844500c6 0x1004207840b0c6e 0x12603286570092 0x190c31f824904f1)) (q (w 0xbc016814d108e 0x196031865b0092 0x18fc46080e90c9d 0xac0168a7909c6) (w 0x18dc031865b0092 0x20b4330402d80ca 0xbc01584010f3a 0x18ec031865b0092)))) (q (q (q (w 0x236c3258083005a 0x196c01580310092 0x1034069402b80c6 0x18e2016c4e5067e) (w 0xac332402f8982 0xc623c818e8057 0xf24214881b02f5 0x126022802b087e)) (q (w 0xc82031c4f10dfd 0xd7a032c99d0822 0x1b0a03ec50306fe 0x1b82041c6d701ce) (w 0x29e36786bb112e 0x16d2073c0450b65 0x11402740e9808a 0xac0228066809f))) (q (q (w 0xac02285b080cf 0x11401585b881f7 0xac02285bc823f 0xac02287408247) (w 0x5c601585a48287 0x16a20bdc02b0b59 0xac002418f8056 0xac02280cc800b)) (q (w 0x6be01585aa819b 0x22da0dac02b0885 0xf3a0dcc02b008a 0x1142fd41bd8056) (w 0x1144b341bf8056 0xac40241cf8056 0x11411841d5808a 0xac12941e18056)))))) (q (q (q (q (q (w 0xac02287d283cb 0xac022895a83e3 0x114015801083e7 0xac02280248023) (w 0x11401582e0804b 0xac02282bc83fb 0x11401581a483ff 0xac0228110834b)) (q (w 0x114015838a8223 0x11401581068407 0x11401580ea820f 0xac022897081d7) (w 0x11602281b28057 0x39a0d9c11f01cd 0x1c439a417182e2 0x189c297862a80e3))) (q (q (w 0x1c601b8070840f 0x1f24260888f0019 0x8a603783e8843b 0x20202cc05d00b1) (w 0x167c3cc40819216 0xc8c448422d8826 0x137429e814a8463 0x52e2fb885d0eda)) (q (w 0x65e09185d1032d 0x7064b588c10381 0x2394390879f0e39 0x8d618486d3139a) (w 0x8d41e9840706e9 0x39c4c3811e846b 0x55448083dd015a 0x129c1b7815f062e)))) (q (q (q (w 0x1c7438d886b0a32 0x1c84433849b0b3e 0xc24369861f046a 0x8d6205878e82ab) (w 0xc2436981550e06 0xbec4ba871c82ab 0x1c8420f82a1047b 0x9160aa86a9108a)) (q (w 0x91612283d306e9 0x1aa412289e30e05 0x2654381424582aa 0x94e51586e4848f) (w 0x55435482a11215 0x75212fc2450e42 0x75618b876102f2 0x145c0ea8a110da5))) (q (q (w 0x97c381886b0a32 0x554354861f094e 0x756122872109d2 0x1aa4207814d04a5) (w 0x1c7424d86d302aa 0x556122872103aa 0x1514200823d0e41 0x7560aa870f053a)) (q (w 0x10041e8865d08b9 0x91624185a2847b 0x22943728a9102e5 0x1aa4122871b0826) (w 0x1c3c541871d0342 0x5ce0ea86d302aa 0x147454882970f0d 0x1c6c15f85730d52))))) (q (q (q (q (w 0x1c3c0b984e90b3e 0x5ce0ea86d302aa 0x1c3c0b984e91181 0x116c39041d582aa) (w 0x1aa4531870303aa 0x554387817314d2 0x914005871a848b 0x1c3c0b98a6303aa)) (q (w 0x13a4005415582aa 0x5ce2098a630b02 0x20dc06582db0055 0x229436986e51522) (w 0x1c8417d871d11ca 0x1c6c20981730b3e 0x5ce4b586e48197 0x100441880a108e2))) (q (q (w 0x32c2418155086a 0x2840c386d28143 0xf4411888308197 0x55421a80cb030f) (w 0x2843698a6d01c2 0x1c742a28a828197 0x26d20eac0a10da6 0x138c4dd87e50432)) (q (w 0x10406581d50936 0x284369829d14da 0x68409440a181c2 0x1aa42b984e90e42) (w 0xa5c0b940a18142 0x1b4c05780990b12 0x167c42288210d52 0x1c3c17d872109d2)))) (q (q (q (w 0x32e05081550f5a 0x138c45281c10dc9 0x5543d688450b3e 0x1c7424d86d30142) (w 0x4a60aa80990196 0xe8c16d82d10055 0x1aa43f681530dca 0x32c38e870f1102)) (q (w 0x1c840508155057e 0x1c7427185d90252 0x2840aa87ad0196 0x1b4c04c88e48057) (w 0x554065871d0056 0x1c8427380c68057 0xa643de871d05f6 0x58204cc02b029a))) (q (q (w 0x283a050c71d146a 0x28402a80c18182 0x23e436980330526 0x26435487ad0612) (w 0x91a04cc48307a6 0x1eb4015872101da 0x392050c3d30906 0x14bc0d2871f056e)) (q (w 0x1c7425387c306de 0x225c36980a1012a 0xac35f861f1522 0x2561e980990dca) (w 0xcb41cb81450371 0xd4440680fd115a 0x50a01dc03b076a 0xec35440998a56))))))))) (q (q (q (q (q (q (q (q (w 0xac35f861f0932 0x10c04a870f0a1e 0x229c36987030056 0xbec38e85a3110e) (w 0x120c01586bf0a96 0x280201dc0950e1e 0x584050c52f146a 0xec390809b0e3a)) (q (w 0x1634549894e8197 0xac35f80cb0da6 0x3f647c80328197 0xa7c04041298196) (w 0x120c01581290d52 0xec39080950e1e 0xac06580331196 0x241c35f403b8906))) (q (q (w 0x20a2040c71f0056 0x1c743b48721006e 0x1c6c01586bf0142 0x1b4c38f8a930076) (w 0x1e62040c58d0102 0xadc53f40a1880e 0xac35f80d70197 0x1f9a06bc0810066)) (q (w 0x167c01580810142 0x1c8401d871b0ed2 0x1924369403b81ae 0xcc01586bf0076) (w 0x7dc0e9402b8102 0xeec1b1403b83a2 0x11fc1124081867a 0x1aea050c85d067e)))) (q (q (q (w 0x9f206bc829101a 0x109c2bb4005800a 0x2c40b8412985a6 0xd741f341458152) (w 0x5562e0814282a7 0x21e20b0c4210ebd 0x6740054171882e 0x1e0408f89d082e7)) (q (w 0x3662c580d8834b 0x6e601c82130285 0x70601980371039 0x1b8a0e8c4811125) (w 0x74e37586e11442 0x1c120eac3d90d75 0x10fc0fbc3c9104e 0x2004479802a844b))) (q (q (w 0x1d1405d8729044a 0x1eb40fb422587a6 0xf4c11280c50056 0x7dc51586d483ef) (w 0x1b9c23880c6844b 0x8961e9840f044a 0xca118c4c30055 0x1d4c118858f1232)) (q (w 0x7dc36a82250d56 0x278c32c885e83ef 0x9744b587c10ea6 0x8960fb86e705b2) (w 0x1c9437382d90ea1 0x2ec420829d0d82 0x7dc27382250daa 0x16343fb423187a6))))) (q (q (q (q (w 0x1b541e980bb0e4a 0x8c41288033044a 0x5f430642258dce 0x1b5414c86ab0463) (w 0x11c436088410526 0x7dc20584e7044a 0x9160ce80c4844b 0x48411280f503ed)) (q (w 0x75c51641f7844a 0x75c365422584ba 0x91401581f7046a 0x91404a423587a6) (w 0x7dc1e9888d08ce 0x7dc0168224848b 0x9142c7802b046a 0x8962c6810e805b))) (q (q (w 0x9142c7802b08ce 0x852016c02d03ee 0x169c52142358b1a 0x122122c3c9088a) (w 0x91405b82fb0c4e 0xac23380ed1322 0x1222024c3d3018a 0x40c0268115034a)) (q (w 0x50c2bb85cb012e 0xd541c98135094e 0x166410984290856 0xf241a484450b2a) (w 0xf4c062802b08ce 0xb40ce80490a96 0xac233883503ee 0x7dc1e9819d018a)))) (q (q (q (w 0x21840eb86e0805b 0x172c0a14049888a 0xaac08b820d020a 0x15d41e682b7055a) (w 0x281417183d507ba 0x216c019831711be 0xb402480950b1e 0x1a92026c1f7088a)) (q (w 0x1b8412887d9120a 0x1342c7885b0066 0xb40fb8049012a 0x1264308a26805b) (w 0x13604781170205 0x4b4233895114dd 0x314082c02b001e 0x20f208ac3d3150a))) (q (q (w 0x2dc3b782af01f2 0x158a08ac115029a 0x148408a412d9076 0xb40fb8445052e) (w 0x4b42d188e8822b 0xac00783c908ce 0xb40fb83d3018a 0x1b3c05786a4801f)) (q (w 0x3d41368104825b 0x111408a800f029a 0x702007c02d03ee 0x25407ac58f0b16) (w 0x6c204ac1f708ce 0x3c04a80c10b16 0x364465400f805a 0x3142c780bb0066)))))) (q (q (q (q (q (w 0x22ca04ac00f07a6 0x20ac139869f0c9a 0x111404a802b08ce 0x40a05dc02d03ee) (w 0x9342e5818f0096 0xdac2bb8143049e 0x10a421584fb06da 0xe416880bb037e)) (q (w 0x12fc43d85990426 0x20d41e4800f0a96 0x111404a802b08ce 0x2154357404b83ee) (w 0x12427381610d5a 0x3c2d385950b1a 0x119c41a80330792 0x7dc22280950056))) (q (q (w 0x1a7a024c04b005a 0x218441586cf1356 0x3c01684450092 0x7dc04a802b08ce) (w 0x111c04780b2801f 0xf241eb842b1056 0xe446f81230b8e 0x97423384450426)) (q (w 0x7dc04a802b001e 0xdc04e80d6801f 0x92435b402d89c6 0x8400e83da8093) (w 0x1e3c16580ec8097 0x8c4363408f8836 0x264401480b70d62 0x6741e9800f011e)))) (q (q (q (w 0x27e276809e812b 0x278c51e87ed1485 0x27c4c882bf1406 0x3c047841b012a) (w 0x23e00782cb07a6 0x74a04ac59f0d39 0x23c203809d1456 0x23c52a800f07a6)) (q (w 0x3c203809507a6 0x253c024875c813f 0x15b406287db0056 0x2741e9859f0a7e) (w 0x1c007809f083e 0x12604f808f001e 0x1f0a059c0370b2d 0x654059853f0582))) (q (q (w 0x3c04f80490d96 0x27e203869c8093 0x39205bc00f0b3e 0x15b436b86b50c42) (w 0x167c05b841f0a7e 0x12600786cb0092 0x3c024808f000d 0x14940c4899a816f)) (q (w 0x35e40e88690177 0xcc2c7805b0055 0x264405b801701ae 0xf4c36786cb0092) (w 0x28ac3354017811e 0xac1e4843f080e 0x1a82024c08f001e 0x2ec498405b92de))))) (q (q (q (q (w 0x216c02d82750e92 0x3142c780330ab2 0x3c00383d30092 0x7b2024c017011e) (w 0xf2421f80a7062e 0x314041802b094e 0xf4c20f853f0ada 0x1242cf8017011e)) (q (w 0x1242cf809f001e 0x167c0034017801e 0x5c047800f0af2 0x290c43789908093) (w 0xf4c06c8a850056 0xaa02dc049002e 0x4b4261409f8c4a 0x23c024802b013e))) (q (q (w 0x27401b8a7a813f 0x27c2c788b90b16 0x31202dc08f00b6 0x16c00783d30ed2) (w 0x23c41386ce813f 0x27c015843f0792 0x2ee0be85c8816f 0x5f405d860d0d49)) (q (w 0x4ac024808f03aa 0x16c00b800f0b3e 0x27c015843f0792 0x34407b4017816e) (w 0x5dc087404982c6 0x224c0e383f480b7 0x101c3cc805b08c6 0x1da42cf8833011e)))) (q (q (q (w 0x1d403c8017001e 0x3423c812680b7 0x1d423d813e80eb 0x5c007859f1066) (w 0x944350407580b6 0x146425380250aee 0x23c01982a502ce 0xf4c062802b0792)) (q (w 0x152c07d85fd0a72 0x167c41988670ed2 0x27427c800f002e 0x82444e86e880f3) (w 0x3c3b480790a6e 0x216c3c68a050066 0x9203cc09d0b1a 0x1adc37481670c2e))) (q (q (w 0xa9446283c90d42 0x219c047803310b6 0x1e642c087711066 0x1da4062802b0b3e) (w 0x9600783d3002e 0x16343ed87eb1465 0x4bc3b88079004a 0x1e6403a83bd001a)) (q (w 0x3c2cf87690b02 0x101c02d808f002e 0x23413b4025801e 0x1d641382ae80b7) (w 0x47c07482dd046d 0xc641db85ef0be2 0x252c296852b1306 0x143c11c88290c6a))))))) (q (q (q (q (q (q (w 0x1894352870b0d76 0x1d4472804b0906 0x5c00783c9087e 0x1c203808f004a) (w 0x12e0478025001e 0x25f41498809115d 0x23c1e988dd02ea 0x2740648025002e)) (q (w 0x163c3c980330b16 0x101c003804b0056 0x1e012808f001e 0xb64422816f0ffd) (w 0xf7c3b1883712d6 0x42007c0070dc6 0x1af440c8261004e 0x1c04203800f0046))) (q (q (w 0x24f4137859f0596 0xafc30d825d0072 0x1c38980c50e1e 0x37c01c8010801f) (w 0x46253802704c2 0x39c01c893d023d 0x28f44d4800a802f 0x252011c0370f86)) (q (w 0x8c2cf88450256 0x1a3c007841304ba 0xe443624025813a 0x9404e800f1092) (w 0x8e2f08022804b 0x960078413004a 0x3c20985e10015 0x280c5158a3c804f)))) (q (q (q (w 0x3c20985e1004e 0x9c49880e4804f 0x105428d404b804a 0x104c2cf85810466) (w 0x1adc0be801080eb 0x9740538a2b0ee2 0x25403a802b057e 0x167c2c0802504ba)) (q (w 0x12c165800f0826 0x26240194011804e 0xdcc488858d07e6 0xb2c012825d0a26) (w 0x442bc84130b02 0x46025859f001e 0x27ba012c58d0049 0x94005859f0256))) (q (q (w 0x96008800f04ba 0x280c01482cb0e5d 0x440078413004a 0x20dc4618666804b) (w 0x9404186e90bc2 0x3c209825d0022 0x232c238888c8023 0x212012c25d0552)) (q (w 0x11c41e2858d1456 0x4427685810b46 0xa60628138804f 0x4401282250065) (w 0x61c18080f0804b 0x9423183f30a26 0x1c2388029004e 0x40a012c01104ba))))) (q (q (q (q (w 0x10ac0268263049e 0x6e409185cb037a 0x166416e8213057e 0x98c41580b4804f) (w 0xafc0138001049a 0xfda000c1b90b7e 0x137440f873d01b6 0x11543684027867e)) (q (w 0x9e20280268053 0x87a025c44d01d1 0x1c37181a10f96 0x2e424286b6809b) (w 0x1c371804d0d42 0x28f4370854b0906 0x13a42b9404d8a96 0x1b8c2c5808480eb))) (q (q (w 0x4441324079800e 0x15d4126824f0f4e 0x1b94450843b04c2 0x248c28c851700f2) (w 0x1b9c03a86b702fa 0x1b2c15f85810b3e 0x1b8c20c85af053e 0x10642c085a3000e)) (q (w 0x20e44386ec80f3 0x10642c080790b3e 0xa8435b829f0d96 0x23600386e280f3) (w 0x23e26d888710a5 0x29a435b85810022 0x23420c87bf0d96 0x1adc0478580812b)))) (q (q (q (w 0x10643df86cb14d2 0x25411a408f811a 0x23c1a484f3017a 0x10642c087bf14d2) (w 0x139c041408f811a 0x1adc365808f0dc2 0x106453487bf0b02 0x1e42c34083811a)) (q (w 0x8d203cc08d0832 0x221c44c86ed0b3e 0x1adc12e8083129e 0x4402686e6811f) (w 0x13a40b889750dda 0x15ec0468419011e 0x257a047c08300f2 0x1ba425383eb060e))) (q (q (w 0x106427489750dda 0x2fc04180790af6 0x139c51e4083811a 0x23404180510f96) (w 0x23c365407980f2 0x94365407980f2 0x100403c8a6d0107 0x134376408f811a)) (q (w 0x20c047808d0a8a 0x20e04680790802 0x1b9c20985e11479 0x1b8a041c08d0106) (w 0x23e0ce80070016 0x20c00386e30156 0x152c1d8808c812b 0x27e04a808309c6)))))) (q (q (q (q (q (w 0x20c06189650109 0x1bb400386e3012a 0x2ac11a4083813e 0x1c37180850136) (w 0xee4026409f8106 0x1c37186e70dda 0x13604f808f013e 0x1a8437388f901c9)) (q (w 0x1ba4085808500f2 0x7c2047c08d009a 0xbd429a8133062a 0x216c41a881d127e) (w 0x184430b858d0dbe 0x1adc25380790d42 0x1b8404680850106 0x1ba4085859f0012))) (q (q (w 0x15a2004c08f009a 0x8840f4404d8a76 0x177411d40798562 0xae01587228107) (w 0x2472034c0690331 0x1e24114408585ae 0x23e28b80e8811b 0x85a04fc1c90451)) (q (w 0x24402d40a7868a 0xa2c03680f280b7 0x24601986fe80db 0x2d60ab82dd05e9) (w 0x1b5439388590d81 0x160c13740b78e52 0x2e600382970b46 0x138c4da87df11a5)))) (q (q (q (w 0xa5c05c826f114a 0x205cc0071492 0x1654243853502ba 0x57c01486a68003) (w 0x42cc848705a2 0xac15487130bd6 0x1c442c787ad0c36 0x1ec400380b90422)) (q (w 0x1652000c2970172 0x31c1b340299446 0xa205cc0070e22 0x17ac00380b9033a) (w 0xcba014c0070f5a 0x1c38a8717149a 0x1e6400886d08173 0x2ee003859f0ece))) (q (q (w 0x163c01484070172 0x163400080070d7a 0xa605581728003 0xb2400c82e90029) (w 0x13cc0ef806503ea 0x4420989910f6a 0x1b6200ac0010052 0x5411686d70722)) (q (w 0x163400080290022 0x104c2c680290046 0x168c3c240158002 0x4149822f0047) (w 0x119c0d84029802a 0xac542858d016e 0x1e2032c0150052 0x8f402c8079859e))))) (q (q (q (q (w 0x1e202cc00107a2 0x42402c832500ba 0x14c10e84d30352 0xfc20088c10f0e) (w 0x13440008077150a 0x29c00c405389b6 0x1e1c17582e904fe 0x1a5a00cc4db0002)) (q (w 0x130429e8607099e 0x136c200801900a6 0x5401480650002 0xe4439240198b1a) (w 0x21540f540298e4e 0x10ec0a3802b0876 0xa423380538056 0x4139858d017a))) (q (q (w 0xa600a80190056 0x168c455858d00a5 0x6401480f90242 0x62c78001002a) (w 0x50a00ac87b0241 0x1634059401983fa 0x1da4000800905b2 0xa40eb87108053)) (q (w 0x163c01580010012 0x30c2d14053800e 0x14c27188c10002 0x164055800a80b3) (w 0xaa029c19d00a6 0xdc3e140598b1e 0x42c680090136 0x1b5444b86c080bb)))) (q (q (q (w 0x14c000800903ae 0xa602c805d0052 0x28ac160887b0da9 0x4200858d0012) (w 0x75c00440538052 0x163c01587110002 0x2734137405d800e 0x101c007c00f0da2)) (q (w 0x176014800700ba 0x2c1a48011008d 0x162023c4010bc2 0x11c20089cd00a6) (w 0x52029c02900ba 0xac2c680370052 0x11c029858d09ae 0x3ba00ac05d0052))) (q (q (w 0x163400380290002 0x43e18008806f 0x9ec46185e8808f 0x2429781930862) (w 0x11c25280370002 0x14e00a858d0052 0xbdc08c81310031 0x9ec25b84b5036e)) (q (w 0x954231875b0192 0x1dec0c58981021e 0xdc200809d0fb6 0x14c42998355040e) (w 0x400480530e5a 0x16340148047094a 0x5540ed4001802a 0x6616f877a802b)))))))) (q (q (q (q (q (q (w 0x401982510802 0x6612880188053 0xde0008033080e 0xdcc488898907e5) (w 0xdc004833511d2 0x157c165859f0f0a 0x401984070156 0x11e0088990806f)) (q (w 0x1dea029c001044d 0x24128885b0826 0x401980530526 0x1962c5802a80bb) (w 0x60c0f188fb06bd 0x182c1e8899d08ae 0x224c3ad89e5066e 0x19542cc852508c6))) (q (q (w 0x19042c382d50b2e 0x104c000803300ba 0x2a029c00b00a6 0x14940e8405d94da) (w 0x216c005833f0f46 0x40238a8509c6 0x2e01b805300ba 0x1c4a01bca7f0e2d)) (q (w 0xb5404d80bb1146 0x1c20380010066 0xadc16a80370016 0x1c35e80010066) (w 0x206453240378016 0x2c01b86d10496 0xde0008033000e 0x11e40480e312d5)))) (q (q (q (w 0x25445288d31045 0xbcc17a822b008e 0x138c15b82d501c2 0x1a9a029c0010066) (w 0x2c008805303de 0x3a008c037000e 0x1b440ad8407000e 0x1c00580370022)) (q (w 0x3e00082148017 0xa400440118016 0x28a014c0110526 0x244411e40378002) (w 0x118c0f8894906ee 0x185c15b82d50072 0x188c36086ab106a 0x162c015893d006e))) (q (q (w 0xa43c383911332 0x4412180010066 0x3f2014c0430016 0xa439286ad0002) (w 0x10c00580110486 0x1a9c06487ee8023 0x24092829300da 0x1c0432486210da2)) (q (w 0x4438886bd0e26 0x10c00580010066 0x8040a94011800e 0x2fc41f8043040a) (w 0x106400580010486 0x644138402980ee 0x1fa029c00b09ce 0x1dc01480530086))))) (q (q (q (q (w 0x1c4425f80010fa2 0xa600586ab000e 0x1c38884190919 0x3a021c00b0d56) (w 0x10c014872500a2 0x2c35580070e22 0xa402387f08053 0xa7436a82970012)) (q (w 0xa600580010066 0x1c42021c00b0435 0xa40218047800e 0x15401140298016) (w 0x8e00580470016 0x1ca426d8787008d 0x1b5415a82f30472 0xb5401486c10046))) (q (q (w 0x8e00580010066 0x2c008840b085d 0xca011c0290046 0x1b54023c0010c92) (w 0x2c01486c10136 0xa4c310800880a3 0xcc02887251196 0x2c01486c10002)) (q (w 0x5b439440518046 0x2c01486c100a2 0xa4c00480010066 0x11c36040238046) (w 0xa4011800b0daa 0x297404d81c48047 0x168c46086768053 0x8c00580010066)))) (q (q (q (w 0x11e508809b000e 0x8c01584671119 0x14604d80f50002 0x1e1438b858b0059) (w 0x1c01180c10b46 0x11c00580510526 0xaa014c0290136 0xdc015402d8efe)) (q (w 0xcc0168022806f 0x31401b402d8002 0x4c00440378046 0x31420b87650526) (w 0xa400580010066 0x4e0148011005a 0xa74016c043006d 0x3c009c0290026))) (q (q (w 0x1004238400f8016 0x9440b40298016 0x3c03a80290802 0x40098023006e) (w 0x2a1400083c4804b 0x1f3447e4025804a 0x29dc2e7883508c6 0x8c01286d105aa)) (q (w 0x1c00080330026 0x4c00588cb0016 0x3a003c0010066 0xa5c0168025950a) (w 0x232a008c0250022 0xcc008840b1406 0x6009800b0002 0x1c0eb876f0055)))))) (q (q (w 0x3c01180010012 0x1e2f185028003 0x8a2004c00108e9 0x242005c06f00d6) (w 0x192007c8350b1a 0x4395800f08ce 0x460008730801f 0x1b72009c0010d65)) (w 0x438c40238002 0xa6000870c804b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,249),(2,252559716987521837669936152580),(3,589330793994158899296353190058),(4,15705358404),(5,7969952816527339593890),(6,13825851550),(7,1925344),(8,1884262),(9,1245208),(10,23576193511987594215571486),(11,31133197504796979787694084),(12,14495998007),(13,1085498367583641769),(15,884741),(17,1474612),(18,1736788),(19,1085494518890438839),(20,1638472),(21,1785946),(23,8892375605648637223070),(24,127008694247631),(26,7158160948402228273300),(28,745503),(29,8560118007651766681736),(31,11275534473),(32,13423018121),(34,74956278805445373977673746),(36,68010047175525681025196168),(37,14499559723433250226180),(38,72846488553457669969150128),(39,1783467236833591300),(43,4026916903),(44,1531994),(45,34088551620627),(47,13691617436),(48,123708951158937),(49,136351925583923),(50,1925210),(51,222656339492894),(52,10847171960179152715815),(55,959373385405841557),(56,16108044399),(57,74961924220797439194628246),(61,69822882502625414641688712),(62,8781713157805254959274),(64,72846340961481884079562888),(65,14315177831297999798312),(66,123707340472473),(67,8523323606392395554974),(68,855785096552456355),(69,1013427026294808729),(70,8117540287063461896354),(71,1769974579893338116),(72,1523770),(73,10182981076687983411221),(76,1765473183785664542),(78,1917037),(79,8117540287063193460898),(80,1044962121841549513),(83,8892375605649039736990),(90,6510051359),(101,62126568202281),(102,274846265062480896905806282770),(103,8892375605648502759575),(105,1044962121640099993),(106,8523409185232421052569),(109,106664910143639),(111,6913015887),(115,1747438439814627332),(116,1769956437951479812),(117,46732801286148),(131,118780946512572209063673860),(137,491551),(142,10805797016),(145,217708537167902),(148,3615989730443411251250),(155,62128917274697),(158,34088417493021),(160,100616455331999),(161,215509513912350),(162,210472778704296257388619669508),(165,132506655039689),(168,131954214576300),(178,88521290514584),(180,1008916829731889305),(189,1787965338231652356),(198,12027741046407094935587),(199,1769950939722170372),(203,23576045938032805247467550),(211,4160987161),(214,1044962119492493478),(215,216060678782980),(217,23576857594774246886965252),(218,1769961388371099652),(221,1085496718383702055),(225,1044962119492493475),(231,213862461562910),(236,72846303932862655343345815),(239,123709555138719),(240,34155032438489284604035076),(242,119989503572968293127348228),(243,1058459173606678686),(248,1582216134711365682366193227472900),(249,25692219515670119061798916),(252,99517682000020),(253,127005875314841),(255,235231277369251942769885536290),(257,1751961284318208030),(263,53332018634777),(301,119988027662287466500734994),(322,8781690619464139595927),(333,100617462005913),(348,32439150026777),(361,3959873562),(363,15101321390),(365,925743),(369,6510043167),(381,925799),(394,6577299529),(407,62129789820969),(412,70126220906305177406480579),(413,122060287893705),(416,68010268667058955740266654),(422,132506654941337),(439,6577365069),(450,633898146676441619514552549552),(454,62129655504975),(464,127558852665547),(529,131407411994782),(554,104465887043737),(557,508960090381426713),(559,50583239729172),(591,72846377827951733141864608),(608,132507192058014),(609,6107602964),(638,7382851658),(639,7382851626),(646,7181082669),(653,132507057873052),(703,16644472893),(736,3219755),(739,3252501),(744,3252519),(754,3252551),(761,7181492286),(763,132507124949193),(764,1117005970104869047),(768,1013428677709832349),(772,7584202832),(779,6912581673),(788,16644489279),(791,50583239802947),(793,32439150133274),(802,828761848514101396),(823,132506654728361),(825,128656686538949),(931,127008694321353),(932,7382458423),(938,842274297670394025),(940,62129789820970),(942,53882177364018),(955,1040432131384615062),(957,118751416999986),(959,6510305339),(960,663631),(961,1040432681274646678),(966,647230),(973,58829979639870),(976,53332488708128),(988,770103),(993,901175),(1003,16644915299),(1008,8892375605650046607528),(1017,7181492262),(1030,508967238280945737),(1033,3691421734),(1037,7584178270),(1038,901179),(1039,1044962120432017571),(1043,50583239802953),(1045,53332622934041),(1047,794655),(1050,770107),(1052,32988906012713),(1060,59380540547113),(1066,7181492318),(1070,127008492921033),(1073,34088820318250),(1077,59380540809289),(1083,1040435979876753577),(1091,7583735849),(1093,7248633924),(1094,12483739742),(1095,1071984270166646959),(1099,3691421737),(1114,8560329704875088322761),(1119,122060287074407),(1124,1117019163639373865),(1131,382838957232504861),(1137,1040435979876753583),(1139,127007083389081),(1141,436883252675256345),(1148,6510043161),(1151,1117009811952025624),(1153,136355147202671),(1158,1071983718196240559),(1167,7584178238),(1168,62129588314185),(1169,59377654865956),(1170,918837140670292132),(1175,1342130966160039973),(1181,1085496718383702182),(1182,6912958543),(1191,7248191529),(1204,3557179412),(1205,3691421716),(1211,4161183792),(1215,117111143178393),(1217,6107603012),(1218,6912720943),(1219,843823),(1223,876612),(1230,123709890928812),(1245,1040435979809628329),(1249,130857387450534),(1253,127007083389097),(1257,53881573138485),(1264,842274297536159913),(1272,6044420523312590535692965839675418),(1279,16644964582),(1286,16644522094),(1296,59380809244745),(1300,878301993499820183),(1303,113261980008599),(1308,72846340749794557503545480),(1325,8892375605648972603550),(1330,3557179428),(1337,136353670561861),(1342,136351925567508)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2473765 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1cda016c0010b41 0x437740338002 0x10e0008734806f 0x1caa023c0010c61) (w 0x436440518002 0x15600082a680a7 0x27fa02ec00111fd 0x42bf406b8002)) (q (w 0x1d6000862880db 0x17e203bc0011191 0x453940798002 0x2560008a7c80ff) (w 0x1f5a04dc0011419 0x402240a38002 0x1ce0008072808b 0x240a031c00100c5))) (q (q (w 0x54443b40018002 0xee0d1807b0076 0x1e0c01d8a3903b1 0x10cc015403b89ca) (w 0x68c01e803a80f7 0xee01e841d0092 0xd0201ec4dd0101 0x840f9404985ae)) (q (w 0x7600e81448043 0x41a040c0a11169 0xc0c6401f803e 0x286228802a8007) (w 0xaa055c4730055 0x11fc01540b388ee 0xae086802a816f 0x115205cc4250b21)))) (q (q (q (w 0x3205dc29b0446 0x2f620282d70676 0x29e26f81a3014d 0x782060c4dd0359) (w 0x6ca061c439087a 0x20aa062c15d02ae 0x73c2cb40c7886e 0x4f407340c9905e)) (q (w 0x1e340648533018a 0x31601180470b2e 0x24200ac20b0029 0x130448640c980b2) (w 0x28bc14440d1801a 0x14b404c40d791c6 0x36617289848133 0x72c0e684eb0081))) (q (q (w 0x18403c80d481c7 0x52410c82f080c3 0x66c044828b0396 0x23402f40898302) (w 0x244038881c80bf 0xebc232848a811b 0x5600a875881ab 0xcc03a891f0085)) (q (w 0x1602b800481cb 0xbe202bc23f0709 0x3540af845b0186 0x4c0af80470052) (w 0x4ec00a40c380a2 0x206c48f8527071a 0x3560d78098802b 0x165a00dc5250035))))) (q (q (q (q (w 0x288401440e780ea 0x31c01240ed869a 0x139404040c780a2 0x3be05587468103) (w 0x2bc26180590129 0x2be00980250046 0xfd201dc2950075 0x3ac02940ab8156)) (q (w 0x20e2075c04703f6 0x2aa078c02300da 0x137c06980cf1306 0x2ae20480f100a6) (w 0x2aa067c897006d 0x1fc07580370492 0x9401180af069a 0x2442c680088157))) (q (q (w 0xf5a057c0230496 0xc64010801d089e 0x93c12680af0622 0x248a00ec0230aea) (w 0x1464010c2c502fe 0x76011801d015f 0x15da069c2c711ad 0x5e413040eb894e)) (q (w 0xf341e5804f02f6 0x34c023806d01d6 0x2bc253836f0046 0x94008801d0046) (w 0x274076401d8156 0x83c009800f0086 0x740288023004a 0xa40b48052809f)))) (q (q (q (w 0x4435884901ce 0x3c04e804f0022 0x8c012820f0026 0x182200ec01d00a2) (w 0x13e0a180990f02 0x7c18c80a907b5 0x63a025c04b01d2 0x34c1ed824f0622)) (q (w 0x6d4025844f0162 0xb6c089804e8097 0x5e40bf804b009f 0x8c023806d1246) (w 0x74019850f004a 0xbac0a0814e803b 0xae01580dd016e 0x1941d0867307c9))) (q (q (w 0x28424e811d00f6 0x29c02b800c8097 0x137c0d1802b0982 0x15e28c808e8057) (w 0x248c052817f003d 0x11c15c8057012a 0x7e01180910576 0x98c130811713e1)) (q (w 0xaec125851900ae 0x18cc08b809280f7 0x254491892f0aee 0x171c2ed801f00f6) (w 0xb8c09180670286 0x92c15d80df130e 0x129c01180470122 0xb8c0bc8196803f)))))) (q (q (q (q (q (w 0x248c06f87f3130e 0x129c15d87491092 0x24400f850b0a5e 0x7fc42a401f8046) (w 0x13f427f8179130e 0x400489230a1a 0x1634004c09d0086 0xf4c008801f0552)) (q (w 0x7e0368023003a 0x25a402e805b0199 0xb5441a839911d6 0x19e417824b103a) (w 0x1ee42ca801b006d 0xc5403a80c48037 0x119c42e80290056 0x1434029801b08c6))) (q (q (w 0x27402180a3129e 0x7403380910b1a 0x144016801f0046 0x7e2c680428037) (w 0xdc0fd80c300c9 0x48c2e880691026 0x204014880d0a56 0xbec03380150086)) (q (w 0x14405a888700a6 0x248c0bc802105b6 0x1b401180330a1e 0x6e00d806b003a) (w 0x8240be817f0105 0x165c53281130406 0x92c16a859912ee 0x1b400480228057)))) (q (q (q (w 0xac048858d0022 0x26011806d0a96 0x35c006866f00a9 0xc403081df00f2) (w 0xac048800907fa 0x6c011806d0a96 0x6ec409401b803a 0x274c17f8004803b)) (q (w 0x7404e80a3096a 0x299426f817900b6 0x924409896b00a6 0x6c01b8075019e) (w 0x8c0238009097e 0x247c0ee400580da 0x2616d82d510c6 0x240488015003d))) (q (q (w 0x248c0bc804f0b82 0xcc287802100da 0x974002c0050046 0x6044ce805e8013) (w 0x27a00ac005030a 0x191200dc0050822 0xec05f82910386 0x13200ec00509ba)) (q (w 0xd44ce851b03f2 0xbc0d4801b00de 0x137420883391276 0x30200fc0050782) (w 0x8600281a3051e 0x12c00d80b314b5 0x10441e084dd0142 0x7c01f803d0172))))) (q (q (q (q (w 0x6e0108411003a 0x2c0f3807d000d 0x77c28d80d10686 0x14ec1fe80310c02) (w 0x22406d4007800a 0x1ddc0fd89c30082 0x76002828f0346 0x38c0cd819f0091)) (q (w 0x5413482cd0482 0x22c1fe81df0c02 0x2ec042401f800a 0xefc24e4023800a) (w 0xb614780048057 0x96a017c1830009 0x249400240098012 0xee4dd8004806b))) (q (q (w 0x1201ec97f0009 0x2784002403f8eee 0x12630080048083 0x1652002c00b0009) (w 0x209c014400b8002 0x440e404b804a 0x1dfc027c065009b 0x24202ac09100a2)) (q (w 0xb400f404f809e 0x18c094888c803f 0x44253801f006e 0x7e027809100aa) (w 0x14dc237862f0089 0x95c04d88350a6a 0x1d7421f83c904b2 0x13c0128091094e)))) (q (q (q (w 0x14a00fc011003e 0x154048802300ee 0x6dc263405b803e 0x15c19682f3096e) (w 0x11bc0ac83f30286 0x20d417a853508c6 0x129c1fe80650136 0x261c04882d5056e)) (q (w 0x7c202bc0470026 0x26c41a853508de 0x15c012836f009e 0x13416a82b7094e) (w 0x14c30b80550122 0x16c0098011003e 0x13602c801f808e 0x163401b80010f85))) (q (q (w 0x119c2c6800a8003 0x13e00f8051009a 0x1d42c685f30085 0x13c011800080ab) (w 0xf240254001803e 0x12e012843f0047 0xb40ef87550179 0x7940914057880a)) (q (w 0x364023843f0792 0xdc3dc846f08da 0x129c012804b00ae 0x267416b802a80b7) (w 0x1043aa803502ca 0x12400a802d03be 0x4402d805507fa 0x1340278001003e))))))) (q (q (q (q (q (w 0x2c23188be802b 0xff42c680430022 0x22005c04f003e 0x46c22f80970006) (w 0x15dc1618159015a 0x50c09180e90bca 0x11c30b84a705ba 0x260d380168007)) (q (w 0xdbc4c386170006 0x129c1e4843f127a 0xb640044003808e 0x2c012836f0006) (w 0x540298617130e 0x129c0008013009a 0x11c00f82a90022 0x9cc02e88348003))) (q (q (w 0x62001c09101c2 0xc01b80910806 0x10c04e888a8007 0xf42c683070013) (w 0x23e402840038006 0x2e04880030026 0xc1c1f280b90141 0xff404e80a3096a)) (q (w 0x4005801b000e 0xb541fe877a800f 0x2c0038063006e 0x10ec3d040078122) (w 0x4c003815f00b2 0x1a005c0510006 0x28a41fb401180b2 0x52c00040158686)))) (q (q (q (w 0x21c017899c802f 0xa341f88005093e 0x6ac486888f1386 0x124260800d02ca) (w 0xc41fe81df00f2 0x400580070006 0x11ec1f9400d802e 0x52c0028343002a)) (q (w 0x2c001800107fa 0xc2c4454003801a 0xe412a8533008a 0x2743cd877b01ce) (w 0x52c2c680290086 0x2c003800107fa 0x3403a80370022 0x263a001c00302d6))) (q (q (w 0x10c000834d00fe 0x322002c003001e 0x144002801311f2 0x1fc0328008800b) (w 0xc002800101de 0x1cc3f080da800b 0x4c40f80c708c6 0xc4738027067e)) (q (w 0x401084dd000a 0x1e00180050096 0x165c29285f70045 0x94002843f0002) (w 0x600380750006 0x403540038066 0x1403c803a800b 0x524211801c800f))))) (q (q (q (w 0x144e5803f0076 0x40406a81288013 0x2074169883501fe 0xdc0318003008e) (w 0x163404880650012 0x14c16a80ca8013 0x163400180910012 0x232005c0430013)) (q (w 0x164006c0010012 0xea442e8028801f 0xd140288285026e 0xfc01d80070062) (w 0x14a003c003000a 0x2c0018071065e 0x32008c0090002 0x1e0078011000e))) (q (q (w 0xa4233805700a1 0x1c01289210b36 0x3c008803b05a2 0xc005800d00e2) (w 0x3940008009000a 0x10012 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have u190 := posOk (f:=f) (i:=190) ((endpointIff z 61 (by decide)).mpr h190)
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
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u209 := (R u210 Z3333 210)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u148 := (R Z3509 u208 208)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s2473765 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u70 Z1103 70),(R u107 Z2252 107),Z3866⟩,⟨(R u7 (R u6 Z318 6) 7),Z1354,(R Z2432 u127 127),Z3993⟩,⟨Z599,(R u65 Z1670 65),(R (R Z2725 u61 61) u181 181),Z4102⟩,⟨Z873,(R u70 Z1944 70),(R (R Z3099 u122 122) u123 123),Z873⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),(R u71 Z1152 71),Z2269,Z3922⟩,⟨Z421,Z1421,Z2485,Z4017⟩,⟨(R u70 Z667 70),Z1730,(R (R Z2801 u114 114) u126 126),Z4136⟩,⟨Z931,(R u71 Z1997 71),(R (R (R Z3313 u96 96) u126 126) u127 127),Z931⟩⟩,⟨⟨Z189,Z1202,(R u62 Z2339 62),Z3948⟩,⟨Z466,(R u62 (R u32 Z1496 32) 62),Z2607,Z4040⟩,⟨(R u71 Z720 71),(R u107 Z1783 107),Z2844,(R u71 Z720 71)⟩,⟨(R (R (R Z977 u28 28) u52 52) u148 148),Z2054,Z3388,(R (R (R Z977 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u7 Z285 7),(R (R (R Z1291 u28 28) u58 58) u154 154),(R Z2381 u126 126),Z3971⟩,⟨Z527,(R u63 Z1549 63),Z2681,Z4065⟩,⟨Z761,Z1849,Z2902,Z761⟩,⟨Z1035,Z2158,Z3557,Z1035⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u7 Z1120 7),(R u107 Z2256 107),Z3902⟩,⟨(R u71 (R u70 Z344 70) 71),(R (R Z1371 u89 89) u123 123),(R (R Z2459 u64 64) u176 176),Z3999⟩,⟨Z618,Z1695,(R u62 Z2755 62),Z4108⟩,⟨Z898,(R u70 Z1950 70),(R Z3103 u123 123),Z898⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1158,(R (R Z2297 u61 61) u173 173),Z3928⟩,⟨Z431,Z1428,(R u57 (R u50 Z2493 50) 57),Z4023⟩,⟨(R u70 Z676 70),(R Z1744 u114 114),(R u63 Z2811 63),Z4143⟩,⟨Z939,(R u71 Z2004 71),Z3319,Z939⟩⟩,⟨⟨(R u6 Z257 6),(R u57 Z1220 57),(R u62 Z2343 62),Z3952⟩,⟨Z474,Z1512,Z2626,(R Z4045 u60 60)⟩,⟨(R u71 Z729 71),Z1799,(R Z2858 u127 127),(R u71 Z729 71)⟩,⟨Z994,(R u57 Z2070 57),Z3425,Z994⟩⟩,⟨⟨(R u71 Z301 71),(R (R Z1317 u89 89) u122 122),(R u63 Z2390 63),Z3979⟩,⟨(R (R (R Z551 u28 28) u44 44) u140 140),Z1571,Z2691,Z4071⟩,⟨(R Z790 u96 96),Z1860,Z2908,(R Z790 u96 96)⟩,⟨(R Z1053 u69 69),(R (R Z2166 u105 105) u122 122),Z3663,(R Z1053 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u7 Z1129 7),Z2260,Z3909⟩,⟨(R u1 Z376 1),Z1404,Z2467,Z4005⟩,⟨(R Z628 u69 69),(R u50 Z1701 50),(R u50 Z2765 50),Z4115⟩,⟨Z905,(R u7 Z1973 7),(R (R (R u125 Z3155 125) u126 126) u127 127),Z905⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u32 Z1172 32),(R u125 Z2316 125),(R Z3933 u60 60)⟩,⟨Z440,(R Z1475 u89 89),(R u57 Z2503 57),Z4028⟩,⟨(R u7 Z694 7),Z1752,(R u63 Z2820 63),(R Z4155 u60 60)⟩,⟨Z948,Z2022,Z3328,Z948⟩⟩,⟨⟨(R u70 Z271 70),(R u57 Z1229 57),Z2356,Z3958⟩,⟨Z506,Z1534,(R (R Z2641 u113 113) u123 123),Z4052⟩,⟨Z739,(R (R (R Z1824 u44 44) u52 52) u164 164),(R (R Z2882 u52 52) u184 184),Z739⟩,⟨Z1001,(R u57 Z2083 57),Z3501,Z1001⟩⟩,⟨⟨(R u71 Z309 71),(R Z1321 u122 122),(R Z2404 u43 43),Z3983⟩,⟨Z565,(R (R Z1584 u96 96) u127 127),(R Z2695 u114 114),Z4078⟩,⟨(R u65 Z821 65),(R Z1875 u5 5),(R u57 Z2926 57),(R u65 Z821 65)⟩,⟨(R u6 Z1074 6),(R u107 Z2214 107),Z3690,(R u6 Z1074 6)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u71 Z1144 71),Z2265,Z3916⟩,⟨(R u65 Z396 65),Z1411,Z2477,(R Z4009 u60 60)⟩,⟨(R u6 Z647 6),(R u50 Z1710 50),(R u62 (R u50 Z2771 50) 62),(R Z4120 u60 60)⟩,⟨Z921,(R u7 Z1978 7),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z921⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u32 Z1181 32),Z2331,Z3944⟩,⟨Z454,Z1487,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z4034⟩,⟨(R u7 Z704 7),Z1775,Z2829,(R u7 Z704 7)⟩,⟨(R (R (R Z973 u28 28) u52 52) u148 148),Z2034,Z3382,(R (R (R Z973 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u70 Z277 70),(R u57 Z1235 57),Z2368,Z3964⟩,⟨(R u107 Z513 107),(R u63 (R u32 Z1541 32) 63),(R (R Z2646 u113 113) u123 123),Z4058⟩,⟨(R u32 Z751 32),Z1837,Z2890,(R u32 Z751 32)⟩,⟨Z1019,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3522,Z1019⟩⟩,⟨⟨(R u71 Z313 71),(R (R (R Z1346 u28 28) u59 59) u155 155),(R u107 Z2413 107),Z3987⟩,⟨Z579,(R (R (R u32 (R Z1613 u28 28) 32) u64 64) u160 160),Z2700,Z4084⟩,⟨(R u50 Z854 50),(R u6 Z1909 6),Z3095,(R u50 Z854 50)⟩,⟨(R u70 Z1097 70),(R (R u107 Z2221 107) u123 123),Z3823,(R u70 Z1097 70)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1110,(R u107 Z2253 107),Z3868⟩,⟨(R u7 (R u6 Z319 6) 7),Z1356,Z2435,Z3994⟩,⟨(R Z601 u5 5),(R u65 Z1673 65),(R Z2749 u113 113),Z4104⟩,⟨Z876,(R u70 Z1946 70),(R (R Z3100 u122 122) u123 123),Z876⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u71 Z1153 71),Z2275,Z3923⟩,⟨Z422,(R Z1422 u96 96),Z2486,Z4018⟩,⟨(R u70 Z670 70),Z1741,(R (R Z2804 u114 114) u126 126),(R Z4137 u60 60)⟩,⟨Z933,(R u71 Z2000 71),(R (R (R Z3314 u96 96) u126 126) u127 127),Z933⟩⟩,⟨⟨Z190,(R Z1210 u96 96),Z2340,Z3949⟩,⟨Z468,(R u62 (R u32 Z1497 32) 62),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4042⟩,⟨(R u71 Z721 71),(R u107 Z1786 107),Z2845,(R u71 Z721 71)⟩,⟨Z986,Z2059,Z3390,Z986⟩⟩,⟨⟨(R u7 Z286 7),(R (R (R Z1292 u28 28) u58 58) u154 154),Z2382,Z3972⟩,⟨Z528,(R u63 Z1550 63),Z2682,Z4066⟩,⟨Z772,Z1850,Z2903,Z772⟩,⟨Z1037,Z2161,Z3633,Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u7 Z1124 7),(R u107 Z2257 107),Z3904⟩,⟨(R u71 (R u70 Z345 70) 71),(R (R Z1372 u89 89) u123 123),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4000⟩,⟨Z619,(R u50 Z1696 50),(R u62 (R u50 Z2758 50) 62),Z4109⟩,⟨Z900,(R u7 Z1962 7),(R u125 (R u121 Z3148 121) 125),Z900⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1163,(R (R Z2299 u61 61) u173 173),Z3929⟩,⟨Z433,(R (R Z1450 u61 61) u157 157),(R u57 (R u50 Z2496 50) 57),Z4024⟩,⟨(R u70 Z677 70),(R Z1745 u114 114),(R u63 Z2814 63),(R Z4144 u60 60)⟩,⟨Z942,Z2005,Z3320,Z942⟩⟩,⟨⟨(R u6 Z258 6),(R u57 Z1223 57),(R u62 Z2345 62),Z3955⟩,⟨Z480,Z1513,Z2627,Z4048⟩,⟨(R u71 Z730 71),Z1800,Z2859,(R u71 Z730 71)⟩,⟨Z998,(R u57 Z2072 57),Z3443,Z998⟩⟩,⟨⟨(R u71 Z302 71),(R (R Z1318 u89 89) u122 122),(R u63 Z2392 63),Z3980⟩,⟨(R (R (R Z552 u28 28) u44 44) u140 140),Z1572,Z2692,Z4072⟩,⟨Z792,Z1866,Z2909,Z792⟩,⟨(R Z1055 u69 69),(R (R Z2167 u105 105) u122 122),Z3668,(R Z1055 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u7 Z1130 7),Z2261,Z3910⟩,⟨(R u1 Z377 1),Z1405,Z2469,Z4006⟩,⟨Z633,Z1704,(R u50 Z2766 50),Z4117⟩,⟨Z907,(R u7 Z1974 7),(R u63 Z3231 63),Z907⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u32 Z1174 32),(R Z2324 u105 105),(R Z3934 u60 60)⟩,⟨Z442,Z1481,(R u50 Z2560 50),(R Z4029 u60 60)⟩,⟨(R u7 Z695 7),(R Z1768 u43 43),(R u63 Z2821 63),Z4158⟩,⟨Z950,Z2023,Z3372,Z950⟩⟩,⟨⟨(R u70 Z272 70),(R u57 Z1231 57),Z2360,Z3961⟩,⟨(R u107 Z507 107),(R u32 Z1535 32),(R (R Z2642 u113 113) u123 123),Z4054⟩,⟨(R u32 Z745 32),(R (R (R Z1825 u44 44) u52 52) u164 164),(R (R Z2883 u64 64) u184 184),(R u32 Z745 32)⟩,⟨Z1002,Z2117,Z3505,Z1002⟩⟩,⟨⟨(R u71 Z310 71),Z1322,(R u107 Z2409 107),Z3984⟩,⟨Z575,(R (R (R u32 (R Z1609 u28 28) 32) u64 64) u160 160),(R Z2696 u114 114),Z4079⟩,⟨(R (R Z840 u89 89) u113 113),(R Z1900 u69 69),(R u57 Z2927 57),(R (R Z840 u89 89) u113 113)⟩,⟨(R u70 Z1086 70),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3692,(R u70 Z1086 70)⟩⟩⟩,⟨⟨⟨Z35,(R u71 Z1146 71),Z2266,Z3917⟩,⟨(R u65 Z399 65),Z1415,Z2482,(R Z4010 u60 60)⟩,⟨(R Z656 u142 142),Z1715,Z2782,Z4132⟩,⟨Z926,(R u71 Z1988 71),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z926⟩⟩,⟨⟨Z161,Z1186,(R u62 Z2332 62),Z3945⟩,⟨Z457,(R u62 Z1488 62),(R (R (R u50 Z2566 50) u58 58) u178 178),Z4036⟩,⟨(R u7 Z706 7),(R u107 Z1777 107),Z2833,(R u7 Z706 7)⟩,⟨(R (R Z974 u52 52) u148 148),Z2043,Z3384,(R (R Z974 u52 52) u148 148)⟩⟩,⟨⟨(R u70 Z278 70),Z1237,Z2377,Z3967⟩,⟨(R u107 Z516 107),(R u63 (R u32 Z1543 32) 63),Z2678,Z4059⟩,⟨Z752,Z1839,Z2893,Z752⟩,⟨(R Z1025 u5 5),(R (R Z2142 u58 58) u170 170),Z3524,(R Z1025 u5 5)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R (R Z1347 u28 28) u59 59) u155 155),(R u107 Z2415 107),Z3988⟩,⟨Z580,(R u1 Z1644 1),Z2712,Z4085⟩,⟨(R u50 Z858 50),(R u6 Z1912 6),Z3096,(R u50 Z858 50)⟩,⟨(R u70 Z1099 70),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3824,(R u70 Z1099 70)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u7 Z1116 7),(R u107 Z2254 107),Z3897⟩,⟨(R u71 (R u70 Z342 70) 71),Z1365,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3997⟩,⟨(R Z602 u5 5),(R u65 Z1679 65),Z2753,Z4105⟩,⟨Z882,(R u70 Z1947 70),(R (R Z3101 u122 122) u123 123),Z882⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u71 Z1155 71),Z2276,Z3924⟩,⟨Z424,(R Z1426 u96 96),Z2487,Z4020⟩,⟨(R u70 Z673 70),(R Z1742 u114 114),Z2806,Z4141⟩,⟨Z935,(R u71 Z2002 71),Z3317,Z935⟩⟩,⟨⟨(R u6 Z255 6),(R Z1213 u96 96),(R u62 Z2341 62),Z3950⟩,⟨Z469,(R u62 Z1499 62),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4043⟩,⟨(R u71 Z723 71),(R u107 Z1789 107),(R Z2856 u127 127),(R u71 Z723 71)⟩,⟨Z987,Z2060,Z3413,Z987⟩⟩,⟨⟨(R u7 Z287 7),(R (R (R Z1295 u28 28) u58 58) u154 154),Z2384,(R Z3973 u60 60)⟩,⟨Z532,(R u63 Z1552 63),Z2683,Z4068⟩,⟨(R Z786 u96 96),Z1851,Z2906,(R Z786 u96 96)⟩,⟨Z1041,(R (R Z2164 u105 105) u122 122),Z3645,Z1041⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u7 Z1126 7),(R u107 Z2258 107),Z3906⟩,⟨(R u1 Z370 1),(R (R Z1374 u89 89) u123 123),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4003⟩,⟨Z622,Z1698,(R u50 Z2760 50),(R Z4110 u60 60)⟩,⟨Z902,(R u7 Z1967 7),(R u125 (R u121 Z3149 121) 125),Z902⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u32 Z1168 32),(R (R Z2301 u61 61) u173 173),Z3931⟩,⟨Z434,(R (R Z1451 u61 61) u157 157),(R u57 (R u50 Z2497 50) 57),Z4026⟩,⟨(R u70 Z679 70),Z1746,(R u63 Z2815 63),Z4153⟩,⟨Z945,Z2011,Z3321,Z945⟩⟩,⟨⟨(R u6 Z262 6),(R u57 Z1225 57),(R u62 Z2346 62),Z3956⟩,⟨(R Z496 u43 43),(R (R Z1531 u96 96) u126 126),Z2630,Z4049⟩,⟨(R u71 Z732 71),Z1806,(R (R (R Z2880 u52 52) u64 64) u184 184),(R u71 Z732 71)⟩,⟨Z999,(R u57 Z2074 57),Z3446,Z999⟩⟩,⟨⟨(R u71 Z303 71),(R (R Z1319 u89 89) u122 122),(R u63 Z2396 63),Z3981⟩,⟨(R (R (R Z553 u28 28) u44 44) u140 140),(R (R Z1582 u96 96) u127 127),Z2693,Z4073⟩,⟨(R u1 Z795 1),Z1869,Z2910,(R u1 Z795 1)⟩,⟨(R u6 Z1063 6),(R (R Z2168 u105 105) u122 122),Z3670,(R u6 Z1063 6)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1139 71),Z2262,Z3911⟩,⟨(R u1 Z379 1),Z1409,Z2471,Z4007⟩,⟨(R u6 Z635 6),(R u50 Z1705 50),(R u62 Z2768 62),Z4118⟩,⟨Z913,(R u7 Z1976 7),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),Z913⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1176,Z2329,Z3942⟩,⟨Z443,(R u32 Z1482 32),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z4032⟩,⟨(R u7 Z700 7),(R Z1772 u43 43),(R u63 Z2823 63),(R Z4159 u60 60)⟩,⟨Z951,Z2028,Z3373,Z951⟩⟩,⟨⟨(R u70 Z273 70),(R u57 Z1232 57),Z2362,Z3962⟩,⟨(R u107 Z510 107),(R u63 (R u32 Z1538 32) 63),(R Z2643 u113 113),Z4055⟩,⟨Z746,Z1828,(R (R (R Z2884 u52 52) u64 64) u184 184),Z746⟩,⟨Z1003,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3517,Z1003⟩⟩,⟨⟨(R u71 Z311 71),(R (R (R Z1344 u28 28) u59 59) u155 155),Z2410,Z3985⟩,⟨Z577,(R (R (R u32 (R Z1610 u28 28) 32) u64 64) u160 160),(R Z2697 u114 114),Z4081⟩,⟨Z845,(R Z1901 u69 69),(R u57 Z2928 57),Z845⟩,⟨(R u70 Z1091 70),(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3756,(R u70 Z1091 70)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u71 Z1148 71),Z2267,Z3918⟩,⟨(R u65 Z405 65),Z1416,Z2483,Z4015⟩,⟨(R u70 Z661 70),Z1721,Z2783,Z4134⟩,⟨Z928,(R u71 Z1991 71),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),Z928⟩⟩,⟨⟨Z187,Z1193,Z2333,Z3946⟩,⟨Z460,(R u32 Z1493 32),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z4037⟩,⟨(R u71 Z714 71),Z1778,Z2838,(R u71 Z714 71)⟩,⟨(R (R (R Z975 u28 28) u52 52) u148 148),Z2045,Z3385,(R (R (R Z975 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u70 Z279 70),Z1269,(R Z2379 u126 126),Z3968⟩,⟨(R u107 Z519 107),(R u63 (R u32 Z1544 32) 63),Z2679,(R Z4060 u60 60)⟩,⟨(R u32 Z755 32),Z1841,Z2896,(R u32 Z755 32)⟩,⟨(R Z1027 u5 5),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3545,(R Z1027 u5 5)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z1348 u59 59) u155 155),(R u107 Z2419 107),Z3991⟩,⟨Z587,(R u1 Z1647 1),(R (R Z2721 u61 61) u181 181),Z4086⟩,⟨(R u50 Z860 50),(R u70 Z1938 70),Z3097,(R u50 Z860 50)⟩,⟨(R u70 Z1100 70),(R u107 Z2250 107),Z3825,(R u70 Z1100 70)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u7 Z1118 7),(R u107 Z2255 107),Z3901⟩,⟨(R u71 (R u70 Z343 70) 71),(R (R Z1370 u89 89) u123 123),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3998⟩,⟨Z607,Z1693,(R u50 Z2754 50),Z4107⟩,⟨(R Z894 u114 114),(R u70 Z1949 70),(R (R Z3102 u122 122) u123 123),(R Z894 u114 114)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u71 Z1156 71),Z2289,Z3927⟩,⟨Z425,(R Z1427 u96 96),(R u57 (R u50 Z2490 50) 57),Z4021⟩,⟨(R u70 Z674 70),(R Z1743 u114 114),(R u63 Z2808 63),Z4142⟩,⟨Z937,(R u71 Z2003 71),Z3318,Z937⟩⟩,⟨⟨(R u6 Z256 6),(R Z1215 u96 96),Z2342,Z3951⟩,⟨Z472,(R u62 Z1500 62),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4044⟩,⟨(R u71 Z726 71),Z1795,(R Z2857 u127 127),(R u71 Z726 71)⟩,⟨Z992,Z2061,Z3415,Z992⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1309,(R u63 Z2385 63),(R Z3974 u60 60)⟩,⟨(R (R Z548 u28 28) u140 140),(R u63 Z1553 63),Z2690,Z4069⟩,⟨(R Z789 u96 96),Z1852,Z2907,(R Z789 u96 96)⟩,⟨Z1043,(R Z2165 u105 105),Z3651,Z1043⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u7 Z1127 7),(R u107 Z2259 107),Z3908⟩,⟨(R u1 Z373 1),Z1403,Z2464,Z4004⟩,⟨(R Z627 u69 69),(R u50 Z1699 50),(R u62 (R u50 Z2764 50) 62),Z4114⟩,⟨Z903,(R u7 Z1968 7),(R u125 (R u121 Z3150 121) 125),Z903⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1170,(R u125 Z2305 125),Z3932⟩,⟨Z437,(R (R Z1453 u61 61) u157 157),(R u57 Z2499 57),Z4027⟩,⟨Z686,Z1749,(R u63 Z2817 63),Z4154⟩,⟨Z947,Z2016,Z3325,Z947⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u57 Z1226 57),(R u62 Z2348 62),Z3957⟩,⟨(R u107 Z504 107),(R (R Z1533 u96 96) u126 126),Z2639,Z4051⟩,⟨Z735,(R (R (R Z1823 u44 44) u52 52) u164 164),(R (R (R Z2881 u52 52) u64 64) u184 184),Z735⟩,⟨Z1000,(R u57 Z2081 57),Z3472,Z1000⟩⟩,⟨⟨(R u71 Z308 71),(R (R Z1320 u89 89) u122 122),(R u63 Z2398 63),Z3982⟩,⟨Z554,(R (R Z1583 u96 96) u127 127),(R Z2694 u114 114),(R Z4074 u60 60)⟩,⟨(R u1 Z798 1),(R Z1874 u5 5),Z2911,(R u1 Z798 1)⟩,⟨(R u6 Z1069 6),(R u107 Z2203 107),Z3689,(R u6 Z1069 6)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1142 71),Z2263,Z3912⟩,⟨(R u1 Z385 1),Z1410,Z2473,Z4008⟩,⟨(R u6 Z638 6),(R u50 Z1707 50),(R u62 (R u50 Z2770 50) 62),Z4119⟩,⟨Z919,(R u7 Z1977 7),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z919⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u32 Z1178 32),Z2330,Z3943⟩,⟨Z451,(R u62 (R u32 Z1485 32) 62),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z4033⟩,⟨(R u7 Z701 7),(R u107 Z1774 107),(R u63 Z2824 63),(R Z4162 u60 60)⟩,⟨Z952,Z2033,Z3375,Z952⟩⟩,⟨⟨(R u70 Z274 70),(R u57 Z1234 57),Z2366,Z3963⟩,⟨Z512,(R u32 Z1540 32),(R (R Z2644 u113 113) u123 123),Z4057⟩,⟨(R u32 Z749 32),Z1835,(R (R (R Z2885 u52 52) u64 64) u184 184),(R u32 Z749 32)⟩,⟨Z1004,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3519,Z1004⟩⟩,⟨⟨(R u71 Z312 71),(R (R (R Z1345 u28 28) u59 59) u155 155),Z2412,Z3986⟩,⟨Z578,(R (R (R u32 (R Z1612 u28 28) 32) u64 64) u160 160),(R Z2699 u114 114),Z4082⟩,⟨(R u50 Z849 50),Z1905,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u50 Z849 50)⟩,⟨(R u70 Z1095 70),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3757,(R u70 Z1095 70)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u71 Z1150 71),Z2268,Z3921⟩,⟨(R (R Z417 u89 89) u105 105),Z1417,Z2484,Z4016⟩,⟨(R u70 Z664 70),Z1724,(R (R Z2800 u114 114) u126 126),Z4135⟩,⟨Z929,(R u71 Z1993 71),Z3307,Z929⟩⟩,⟨⟨Z188,Z1196,(R u62 Z2335 62),Z3947⟩,⟨Z463,(R u62 (R u32 Z1494 32) 62),Z2594,Z4039⟩,⟨(R u71 Z717 71),(R u107 Z1780 107),Z2839,(R u71 Z717 71)⟩,⟨(R (R (R Z976 u28 28) u52 52) u148 148),Z2051,Z3386,(R (R (R Z976 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1277,(R Z2380 u126 126),Z3969⟩,⟨Z521,(R u63 Z1547 63),Z2680,Z4063⟩,⟨(R u32 Z758 32),Z1846,Z2897,(R u32 Z758 32)⟩,⟨Z1032,Z2154,Z3546,Z1032⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1353,(R u107 Z2421 107),Z3992⟩,⟨Z596,(R u1 Z1649 1),(R (R Z2722 u61 61) u181 181),(R Z4087 u60 60)⟩,⟨(R u50 Z863 50),(R u70 Z1940 70),Z3098,(R u50 Z863 50)⟩,⟨(R u70 Z1102 70),(R u107 Z2251 107),Z3854,(R u70 Z1102 70)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
