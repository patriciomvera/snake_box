import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2467024 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 13422461000) (lf 286739) (lf 286739)) (lf 7315267629) (lf 1695823) (lf 17114734817)) (node (lf 1695903) (lf 270246767524986900) (lf 50583642390554) (lf 3277119)) (node (lf 4093878299) (lf 855787295844155546) (lf 60480052543526) (lf 16107217008)) (node (lf 3557105701) (lf 5033746499) (lf 69826572574767) (lf 16643981329))) (node (node (node (lf 1105927) (lf 17046683732) (lf 1105927) (lf 1105927)) (lf 4228259887) (lf 14966972615) (lf 3260675)) (node (lf 225194276496244755) (lf 279253966913945622) (lf 68725987057693) (lf 3178833)) (node (lf 1302559) (lf 12685107357) (lf 136905372803241) (lf 12214255623)) (node (lf 88859811120685952352403462) (lf 1630279) (lf 131407411994831) (lf 131951596797976))) (node (node (node (lf 7379382255801213173892) (lf 136354877866086) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040583343) (lf 132505178595529) (lf 3293455)) (node (lf 30238247673875) (lf 66524279119913) (lf 12913153249393756454942) (lf 3342703)) (node (lf 12819095703) (lf 69823216705567) (lf 130857655943338) (lf 16107044871)) (node (lf 26940786663461) (lf 128106595147973) (lf 62129789599792) (lf 102266661453876))) (node (node (lf 1679533) (lf 3959873587) (lf 14966907031) (lf 3227943)) (node (lf 84122774184073) (lf 12416524441) (lf 876643) (lf 12214255621)) (node (lf 2617548835) (lf 140200551833775) (lf 110016824881924623630434348) (lf 12482723857)) (node (lf 10994736874783114616866) (lf 5436448837) (lf 68726725247036) (lf 126456051843126)))) (node (node (node (node (lf 1335429) (lf 128656283091016) (lf 1335429) (lf 1335429)) (lf 11879686315) (lf 6375989323) (lf 2072825)) (node (lf 139273) (lf 103915996881045) (lf 53332555817037) (lf 3195205)) (node (lf 6241394717) (lf 33539064504365) (lf 128108608413863) (lf 16912523388)) (node (lf 99517413499043) (lf 4899512387) (lf 69826438291535) (lf 17046683665))) (node (node (node (lf 581639) (lf 16107044954) (lf 581639) (lf 581639)) (lf 7449468971) (lf 1712209) (lf 3227913)) (node (lf 46732801122323) (lf 104465954168998) (lf 105181121531399715726917660) (lf 3178845)) (node (lf 2080595991) (lf 139100906021045) (lf 1117024664621465768) (lf 13422362631)) (node (lf 100617059377319) (lf 13893181639) (lf 140203773452495) (lf 98967321215016))) (node (node (node (lf 630801) (lf 136355146301546) (lf 630801) (lf 630801)) (lf 11215841098488869093392) (lf 8265082710607389065360) (lf 3211543)) (node (lf 100615985504407) (lf 12416639157) (lf 17114587343) (lf 1105925)) (node (lf 1318945) (lf 12819325111) (lf 8389501035) (lf 16912449543)) (node (lf 252227970163589128) (lf 8560226109437932765320) (lf 16175177905) (lf 123157382692916))) (node (node (lf 647185) (lf 3959840787) (lf 15101272217) (lf 3309867)) (node (lf 7969822186296669536392) (lf 9150418326558640242840) (lf 6913024067) (lf 13422862408)) (node (lf 3422871587) (lf 1564857) (lf 139104127639757) (lf 688145)) (node (lf 129205167055019) (lf 7315497029) (lf 69826438225983) (lf 138550679928886)))) (node (node (node (node (lf 73733) (lf 139651399532616) (lf 73733) (lf 73733)) (lf 11879686309) (lf 7449862223) (lf 2040033)) (node (lf 1187977) (lf 101167217803412) (lf 68725718605909) (lf 3211591)) (node (lf 10805813403) (lf 68723570860061) (lf 127558852591782) (lf 1105937)) (node (lf 30239321546787) (lf 46734412161093) (lf 110621361574202983892762670) (lf 100065759117336))) (node (node (node (lf 1630343) (lf 126458870415456) (lf 1630343) (lf 1630343)) (lf 11879702699) (lf 62127843418185) (lf 3244301)) (node (lf 46732801187861) (lf 104465886920854) (lf 1826911) (lf 3318163)) (node (lf 6375596055) (lf 16980091061) (lf 59930565173291) (lf 737287)) (node (lf 127005338427555) (lf 1646665) (lf 9372026984762097385646) (lf 11275026472))) (node (node (node (lf 1286289) (lf 138554572243056) (lf 1286289) (lf 1286289)) (lf 11879686313) (lf 6174711828) (lf 3244315)) (node (lf 819742003801809030) (lf 12416639129) (lf 53332555735073) (lf 1089553)) (node (lf 10625756950164884652048) (lf 12819292335) (lf 68726792478765) (lf 10200743953)) (node (lf 128104984289447) (lf 1663051) (lf 802866) (lf 136351522422836))) (node (node (lf 9961593105864873607174) (lf 33538661834789) (lf 123709622395033) (lf 3260721)) (node (lf 50031738724379) (lf 34638576115755) (lf 6644342821) (lf 1089626)) (node (lf 11476983971) (lf 1548473) (lf 1957999) (lf 15033171985)) (node (lf 1053944579064430763) (lf 14832738507) (lf 69826371108926) (lf 12482986042)))) (node (node (node (node (lf 1122437) (lf 15704342612) (lf 1122437) (lf 1122437)) (lf 8707709976289488486564) (lf 16040730831) (lf 3187075)) (node (lf 1543675923) (lf 34638441930791) (lf 53332555767885) (lf 3195211)) (node (lf 10805813397) (lf 11658900734477227950124) (lf 132506789404841) (lf 11274616839)) (node (lf 56628540137507) (lf 97926090784102505085681668) (lf 132507192058063) (lf 10201284632))) (node (node (node (lf 79791760533807327459983364) (lf 138553498501216) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12819226795) (lf 101553901283135817486237712) (lf 3162383)) (node (lf 99516339658901) (lf 66524279136309) (lf 69825498701903) (lf 3211631)) (node (lf 12819112095) (lf 1564735) (lf 486447590205374506) (lf 15435874311)) (node (lf 8486285992611741450374) (lf 43985364631620) (lf 62129856716849) (lf 136350717116456))) (node (node (node (lf 1417349) (lf 139654889193596) (lf 1417349) (lf 1417349)) (lf 3691421747) (lf 14967054487) (lf 3277089)) (node (lf 252215324504653832) (lf 12416622745) (lf 53332488618016) (lf 11274616837)) (node (lf 15100813469) (lf 17114325151) (lf 68727060930637) (lf 12080021521)) (node (lf 8560118009301034123400) (lf 13826097355) (lf 68726792364093) (lf 109963377180726))) (node (node (lf 1302663) (lf 33538930286613) (lf 52233044189211) (lf 3277117)) (node (lf 10604478619) (lf 270248416591036442) (lf 6577225764) (lf 15436128358)) (node (lf 2751766563) (lf 855787295642878112) (lf 62129856929839) (lf 15704342545)) (node (lf 4094009387) (lf 15906513101) (lf 140203706269886) (lf 131953878499386))))) (node (node (node (node (node (lf 548883) (lf 13422510152) (lf 548883) (lf 548883)) (lf 4094009381) (lf 5436465223) (lf 2089201)) (node (lf 1695919) (lf 252230719546621972) (lf 51683154018330) (lf 3309887)) (node (lf 6241361947) (lf 103366643761306) (lf 56631426072614) (lf 16643981317)) (node (lf 3557138469) (lf 441393450110713923) (lf 69826438324327) (lf 16644186232))) (node (node (node (lf 73735) (lf 15033172058) (lf 73735) (lf 73735)) (lf 7449485359) (lf 16040714439) (lf 3350935)) (node (lf 1220629) (lf 252231819058266134) (lf 68725718556749) (lf 3211601)) (node (lf 2214846487) (lf 16980091067) (lf 132506789159081) (lf 12214919222)) (node (lf 96218610196643) (lf 12027628456416746422278) (lf 131407411994799) (lf 136349643374616))) (node (node (node (lf 7379454313395251101828) (lf 138553901154406) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8781505959783715651750) (lf 123709085556937) (lf 3326223)) (node (lf 30238650343447) (lf 66524279119897) (lf 15101321423) (lf 3252619)) (node (lf 14966579351) (lf 69823216672815) (lf 1941613) (lf 16107233392)) (node (lf 2066251531580122365960) (lf 128107132035269) (lf 62129655382064) (lf 109963242962996))) (node (node (lf 918828892453732484) (lf 3691405347) (lf 122060287819926) (lf 3309863)) (node (lf 88520954912905) (lf 16711622825) (lf 811075) (lf 12214902838)) (node (lf 2885984291) (lf 140200551833759) (lf 139104396091627) (lf 12483436602)) (node (lf 129205167038635) (lf 6241787981) (lf 16980484317) (lf 128655075131446)))) (node (node (node (node (lf 1335431) (lf 131954818023496) (lf 1335431) (lf 1335431)) (lf 11611234469) (lf 7449731147) (lf 2072817)) (node (lf 270353) (lf 846777897163456660) (lf 68725987057755) (lf 3227973)) (node (lf 4093878293) (lf 33539064504349) (lf 131407143297191) (lf 17046683653)) (node (lf 774711505958748292) (lf 46734412128323) (lf 69826438291503) (lf 17046839422))) (node (node (node (lf 1122439) (lf 16643981402) (lf 1122439) (lf 1122439)) (lf 4228243495) (lf 62127843434569) (lf 3293449)) (node (lf 29139004497941) (lf 104465954168982) (lf 105181121517887267174711324) (lf 3195229)) (node (lf 4228112411) (lf 139100906021037) (lf 1117024664621220008) (lf 13422878792)) (node (lf 127005338443943) (lf 127007486189767) (lf 140203773452463) (lf 100066832859176))) (node (node (node (lf 630813) (lf 138554169589866) (lf 630813) (lf 630813)) (lf 11216124826914795126800) (lf 8855446076609906966672) (lf 3227927)) (node (lf 10671562903) (lf 101717107974313) (lf 17114587295) (lf 1089543)) (node (lf 53328528793625) (lf 12819325103) (lf 7315742797) (lf 16912539772)) (node (lf 252227970163572744) (lf 8560262138234951729288) (lf 16175145137) (lf 126455917625396))) (node (node (lf 385055) (lf 1482805) (lf 16711885001) (lf 3178801)) (node (lf 7969822190145161576584) (lf 1531963) (lf 6913024035) (lf 688133)) (node (lf 6644129827) (lf 12819243169) (lf 139104127639725) (lf 1187924)) (node (lf 129205167022243) (lf 7315628109) (lf 8523726942) (lf 139650191573046)))) (node (node (node (node (lf 172037) (lf 737364) (lf 172037) (lf 172037)) (lf 12684992677) (lf 14027448523) (lf 1974497)) (node (lf 1319057) (lf 103366241058964) (lf 51133398294557) (lf 3227975)) (node (lf 10537361557) (lf 68723570810925) (lf 130857387475110) (lf 1187975)) (node (lf 56627600613411) (lf 5167980613) (lf 132507192090855) (lf 102264782405656))) (node (node (node (lf 1122313) (lf 128657893703776) (lf 1122313) (lf 1122313)) (lf 11879702695) (lf 62128917192781) (lf 3260685)) (node (lf 83417800140907063963435012) (lf 1515577) (lf 53332690034767) (lf 3342687)) (node (lf 6375858207) (lf 16980091037) (lf 61030076801067) (lf 1106010)) (node (lf 127005875298467) (lf 44535120453701) (lf 1974385) (lf 123156577386536))) (node (node (node (lf 1417361) (lf 139654083887216) (lf 1417361) (lf 1417361)) (lf 132503030833321) (lf 5704810516) (lf 3277083)) (node (lf 1253401) (lf 16711622839) (lf 53332622934096) (lf 1187973)) (node (lf 10805829785) (lf 12819292319) (lf 8389533805) (lf 10201735192)) (node (lf 6789194545579406164104) (lf 58829979623499) (lf 2039929) (lf 138550545711156))) (node (node (lf 1302673) (lf 33538661834773) (lf 136904298930329) (lf 3309873)) (node (lf 50031738707987) (lf 34638576115739) (lf 7315431461) (lf 15033171973)) (node (lf 93469629776035) (lf 1548465) (lf 62129856929895) (lf 15033573472)) (node (lf 1417261) (lf 15906480331) (lf 17114718431) (lf 123157785346106)))) (node (node (node (node (lf 1220741) (lf 16107044948) (lf 1220741) (lf 1220741)) (lf 1433647) (lf 13893198023) (lf 3195139)) (node (lf 1812111379) (lf 34638307680295) (lf 68725987057749) (lf 3244363)) (node (lf 12684894365) (lf 11658900734477227884572) (lf 136904835915977) (lf 11275395112)) (node (lf 56628540203047) (lf 13423386756) (lf 132507192058031) (lf 123155503644696))) (node (node (node (lf 79791760605864921497911300) (lf 139653010145376) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040452267) (lf 101553901350691461298487312) (lf 3211535)) (node (lf 85772108734596) (lf 66524279136297) (lf 69825498701855) (lf 3244399)) (node (lf 10671579287) (lf 34638576148527) (lf 130857723322570) (lf 15436144742)) (node (lf 8486322021408760414342) (lf 40136872591368) (lf 62129789829200) (lf 138549740404776))) (node (node (lf 1679493) (lf 3959857203) (lf 1827015) (lf 3195173)) (node (lf 252219172996694024) (lf 16711622837) (lf 15101321425) (lf 11275378728)) (node (lf 15100813465) (lf 105015911309487) (lf 68727060930605) (lf 12080783412)) (node (lf 8560118009301034107016) (lf 1679437) (lf 8389492828) (lf 12214501430))) (node (node (lf 1433735) (lf 31339638464533) (lf 51683221266506) (lf 3309885)) (node (lf 12483526811) (lf 279255615845777434) (lf 7248314404) (lf 15704342533)) (node (lf 3557072931) (lf 4765294659) (lf 69826572574823) (lf 15704662122)) (node (lf 7315234859) (lf 14832738501) (lf 17114833121) (lf 136351925076026))))) (node (node (node (node (node (lf 548899) (lf 123158724870216) (lf 548899) (lf 548899)) (lf 7315234853) (lf 6376005711) (lf 2089185)) (node (lf 927837191354318982) (lf 270245118056103956) (lf 1810525) (lf 3350935)) (node (lf 2214830101) (lf 104466155389082) (lf 60480052314150) (lf 16644087928)) (node (lf 88253503491431971867082756) (lf 1613893) (lf 69826438324303) (lf 16912449553))) (node (node (node (lf 188423) (lf 15435874394) (lf 188423) (lf 188423)) (lf 3154468903) (lf 16040845519) (lf 3178761)) (node (lf 29138736029715) (lf 279253966913847318) (lf 68725718556701) (lf 3244369)) (node (lf 4228128799) (lf 103916399665325) (lf 136904835670185) (lf 12482723847)) (node (lf 100616656707747) (lf 12027736546106405347334) (lf 140203773485263) (lf 138548666662936))) (node (node (node (lf 237585) (lf 139653412798566) (lf 237585) (lf 237585)) (lf 1450033) (lf 132505178579145) (lf 3227925)) (node (lf 10256524826167014998022) (lf 66524279021593) (lf 17114603743) (lf 3187075)) (node (lf 14966841503) (lf 69823216672799) (lf 7584194667) (lf 16643981319)) (node (lf 252227970163589156) (lf 8560262142083443769540) (lf 16175194289) (lf 12080283700))) (node (node (lf 253969) (lf 3691405331) (lf 15101272265) (lf 3162411)) (node (lf 6789122479188201341064) (lf 16711622809) (lf 811043) (lf 12482723845)) (node (lf 3422855203) (lf 9371806279240076607646) (lf 132507057873101) (lf 13422362641)) (node (lf 102816082649251) (lf 7315529805) (lf 139104060407996) (lf 131953610063926)))) (node (node (node (node (lf 10872733828) (lf 136352864600136) (lf 10872733828) (lf 10872733828)) (lf 12684992683) (lf 6375989319) (lf 2072801)) (node (lf 401425) (lf 103366442524836) (lf 53332555816989) (lf 3342661)) (node (lf 6241361941) (lf 68723570860085) (lf 130857454854342) (lf 17046741118)) (node (lf 810742502000967812) (lf 5167947843) (lf 110620845065368920025317422) (lf 92369177608216))) (node (node (node (lf 1237127) (lf 16912449626) (lf 1237127) (lf 1237127)) (lf 7449468967) (lf 62128917192783) (lf 3178765)) (node (lf 46731190542357) (lf 101167352037526) (lf 123160135041180) (lf 3277149)) (node (lf 6375596059) (lf 12685058221) (lf 1925227) (lf 688135)) (node (lf 127005875314855) (lf 15503794375) (lf 8855513644349823500462) (lf 102265856147496))) (node (node (node (lf 630829) (lf 139653681234026) (lf 630829) (lf 630829)) (lf 11216124826914660876304) (lf 51132995510293) (lf 3277079)) (node (lf 12282175639) (lf 101717107974297) (lf 1144037465621381278) (lf 1106053)) (node (lf 53328528777241) (lf 12819325087) (lf 7315742765) (lf 17046683655)) (node (lf 97318121824421) (lf 8560262142083443769480) (lf 8892402629997261095088) (lf 128654940913716))) (node (node (lf 647199) (lf 33538930286643) (lf 14564270233) (lf 3211569)) (node (lf 7969822190145161560200) (lf 34638710399003) (lf 7315677253) (lf 1089620)) (node (lf 11208532131) (lf 1564849) (lf 1080994218401956012) (lf 737297)) (node (lf 837765199746654370) (lf 14027432139) (lf 8523726910) (lf 109963645616186)))) (node (node (node (node (lf 303109) (lf 15033172052) (lf 303109) (lf 303109)) (lf 15906218149) (lf 14027448519) (lf 1144052860462170336)) (node (lf 1450129) (lf 846777897163456660) (lf 68725718605901) (lf 3342663)) (node (lf 12684861595) (lf 68723570810909) (lf 136905372803303) (lf 10200743943)) (node (lf 56628003282983) (lf 5704851525) (lf 132507192090831) (lf 109961363914776))) (node (node (node (lf 40134926082057) (lf 131956428636256) (lf 40134926082057) (lf 40134926082057)) (lf 16040468655) (lf 62128917192777) (lf 3293453)) (node (lf 83418980732527781374738436) (lf 31339772813353) (lf 69825498701915) (lf 3244397)) (node (lf 10805829787) (lf 139100905971885) (lf 495455339820105802) (lf 15033171975)) (node (lf 127005875364007) (lf 44535120453641) (lf 62129856946257) (lf 128654135607336))) (node (node (node (lf 1679505) (lf 138555109113976) (lf 1679505) (lf 1679505)) (lf 16174686377) (lf 50583239688212) (lf 3178785)) (node (lf 18143619768329) (lf 136901614297257) (lf 53332622934048) (lf 10200743941)) (node (lf 15100813471) (lf 17114325175) (lf 7584194637) (lf 11274616849)) (node (lf 8560118009301034123428) (lf 12175256455500821782594) (lf 136904768684216) (lf 139650057355316))) (node (node (lf 1433745) (lf 29140480991253) (lf 136903761928345) (lf 3178809)) (node (lf 10404224882845128286226) (lf 279256166205636650) (lf 7248560196) (lf 15033475168)) (node (lf 1351717) (lf 1548449) (lf 69826572574827) (lf 15435874321)) (node (lf 3288703019) (lf 14027432133) (lf 17114718399) (lf 126456320278586)))) (node (node (node (node (lf 1351813) (lf 16643981396) (lf 1351813) (lf 1351813)) (lf 3288719403) (lf 14966972619) (lf 3219847)) (node (lf 3422724115) (lf 30239992635415) (lf 53332555767837) (lf 3293515)) (node (lf 12684861589) (lf 12685107381) (lf 136904835915945) (lf 12080021511)) (node (lf 88858040197222780681601030) (lf 13691822212) (lf 140203907735759) (lf 126454038577176))) (node (node (node (lf 110512261243017) (lf 128658296356966) (lf 110512261243017) (lf 110512261243017)) (lf 12819226791) (lf 114912858317001) (lf 3244303)) (node (lf 98966516703364) (lf 66524279136281) (lf 69825364451407) (lf 3285391)) (node (lf 12819095707) (lf 69823216705591) (lf 130857723322538) (lf 15704342535)) (node (lf 8486322024707295297670) (lf 43985364631560) (lf 62129789829168) (lf 139649252048936))) (node (node (lf 1417373) (lf 3557187619) (lf 1826967) (lf 3227941)) (node (lf 252219172996677640) (lf 101716973658265) (lf 8302034753247350751392) (lf 12080021509)) (node (lf 8264866511433774596240) (lf 105015911309471) (lf 8389501005) (lf 12214255633)) (node (lf 1400875) (lf 5167996997) (lf 8389492796) (lf 12214550582))) (node (node (lf 1695879) (lf 33538661720085) (lf 51683221266458) (lf 3162431)) (node (lf 2214830107) (lf 104466222637226) (lf 1892455) (lf 15704563818)) (node (lf 29140078370853) (lf 5033730115) (lf 62129856897071) (lf 16107044881)) (node (lf 3288703013) (lf 15906480325) (lf 2089213) (lf 138550948364346))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126457259802696) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315365933) (lf 7449747535) (lf 16980582641)) (node (lf 1187857) (lf 270246767524872212) (lf 53332555817045) (lf 3178821)) (node (lf 4093911069) (lf 1548349) (lf 131407277777063) (lf 16912449541)) (node (lf 99517145063587) (lf 46734143692867) (lf 69826438324271) (lf 16912621692))) (node (node (node (lf 319495) (lf 15704342618) (lf 319495) (lf 319495)) (lf 4228243499) (lf 8781650092566125297862) (lf 3211529)) (node (lf 46730922074131) (lf 279253416822489110) (lf 105180088500219139439820828) (lf 3342673)) (node (lf 6375612447) (lf 103916399665309) (lf 1117024664621465800) (lf 12483354682)) (node (lf 127004935774371) (lf 12027736546106338197510) (lf 140203773485231) (lf 139648178307096))) (node (node (node (lf 368657) (lf 131957099724906) (lf 368657) (lf 368657)) (lf 62125695672361) (lf 132506252353737) (lf 3277077)) (node (lf 10256632915856606773254) (lf 11511025036863824265240) (lf 15101321375) (lf 3219847)) (node (lf 8191210140627843104918) (lf 11732412989545260630046) (lf 68727060930667) (lf 16644104312)) (node (lf 252224121671548936) (lf 7969930299079227113608) (lf 16175177961) (lf 12080332852))) (node (node (lf 385041) (lf 3959840803) (lf 16711950553) (lf 3195179)) (node (lf 7969714099905612644488) (lf 136901614182553) (lf 7181492323) (lf 12483338298)) (node (lf 2886000675) (lf 1564861) (lf 132507057873069) (lf 13422960712)) (node (lf 129204361715875) (lf 6241755205) (lf 2089087) (lf 136351656640566)))) (node (node (node (node (lf 1089541) (lf 138551887888456) (lf 1089541) (lf 1089541)) (lf 15906218155) (lf 7449731143) (lf 2040049)) (node (lf 663569) (lf 103366442524820) (lf 51133398294605) (lf 3162439)) (node (lf 6241624093) (lf 68723570860077) (lf 130857454854310) (lf 1187847)) (node (lf 1368103) (lf 5704818755) (lf 110621361578709332567638062) (lf 98966247473176))) (node (node (node (lf 1368199) (lf 17046683738) (lf 1368199) (lf 1368199)) (lf 7449600047) (lf 53331750395977) (lf 3195149)) (node (lf 46732801155093) (lf 855785096552431766) (lf 138553297830044) (lf 3277151)) (node (lf 4228112407) (lf 12685058205) (lf 61030211084331) (lf 1106004)) (node (lf 100617059360931) (lf 15503843527) (lf 9372026984762365821102) (lf 11274977320))) (node (node (node (lf 9887797121271134814212) (lf 136355548954736) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11879702697) (lf 6174711876) (lf 3195163)) (node (lf 12282224791) (lf 12416639145) (lf 1843297) (lf 1187845)) (node (lf 10625473221738958618640) (lf 17114325179) (lf 68726792478797) (lf 17046757502)) (node (lf 101716168335525) (lf 8560262142083443753096) (lf 811059) (lf 131953475846196))) (node (node (lf 647215) (lf 31339638579221) (lf 16711884953) (lf 3244337)) (node (lf 1269787) (lf 33539064487963) (lf 7315677221) (lf 737285)) (node (lf 11476967587) (lf 1564833) (lf 1135039063399170220) (lf 1187930)) (node (lf 1053937981860438178) (lf 13758980293) (lf 8523595838) (lf 12482936890)))) (node (node (node (node (lf 565253) (lf 15435874388) (lf 565253) (lf 565253)) (lf 15906349229) (lf 14966989007) (lf 3162371)) (node (lf 1712273) (lf 1499191) (lf 68725718605853) (lf 3162443)) (node (lf 14832345243) (lf 11658617006051033448476) (lf 132506789404873) (lf 10201653272)) (node (lf 56628540153895) (lf 5704884293) (lf 140203907735783) (lf 10201235480))) (node (node (node (lf 79790579942186610048679940) (lf 136354475212896) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11745452199) (lf 101553310987325458780586000) (lf 3326221)) (node (lf 83418980840616371454885892) (lf 31339772813337) (lf 53332690034719) (lf 3342701)) (node (lf 10805829783) (lf 139100905971869) (lf 495455339820105770) (lf 15033491552)) (node (lf 6715398561535624495238) (lf 44535120437257) (lf 62129856946225) (lf 131952670539816))) (node (node (node (lf 1286277) (lf 139654620758136) (lf 1286277) (lf 1286277)) (lf 8855234388183685070992) (lf 50583239688212) (lf 3211553)) (node (lf 18143619751945) (lf 12416622761) (lf 53332622835744) (lf 10201636888)) (node (lf 10805813401) (lf 17114325167) (lf 7584194605) (lf 11275477032)) (node (lf 8560118005452542083208) (lf 12175328513094859710530) (lf 2072701) (lf 102266795671606))) (node (node (lf 1695889) (lf 33538930286629) (lf 52233044189259) (lf 3178813)) (node (lf 10404368998033204142098) (lf 279256166205636634) (lf 7248560164) (lf 15435874309)) (node (lf 29139809902627) (lf 1450145) (lf 62129856929871) (lf 15436226662)) (node (lf 3020251173) (lf 14832771277) (lf 17114587327) (lf 128655343566906)))) (node (node (node (node (lf 1613957) (lf 16912449620) (lf 1613957) (lf 1613957)) (lf 3288719399) (lf 16040714443) (lf 3227907)) (node (lf 1812127763) (lf 279253966913945638) (lf 68725987057741) (lf 3342667)) (node (lf 14832345237) (lf 12685107373) (lf 128108608430249) (lf 12080701492)) (node (lf 88859811084653856798556166) (lf 112163609419908) (lf 140203773485287) (lf 128653061865496))) (node (node (node (lf 6198790635083801870468) (lf 131956831289446) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16040452263) (lf 123709085573321) (lf 3260687)) (node (lf 1237015) (lf 31339638497305) (lf 69825364451359) (lf 3309935)) (node (lf 14966579355) (lf 69823216705583) (lf 129758144315562) (lf 15704580202)) (node (lf 1384489) (lf 43985364615176) (lf 508967238280806448) (lf 100067638165556))) (node (node (lf 1679517) (lf 3557187603) (lf 1630359) (lf 3211559)) (node (lf 88520954929301) (lf 136901614280873) (lf 843875) (lf 12080685108)) (node (lf 1335331) (lf 140200551866551) (lf 8389500973) (lf 12215001142)) (node (lf 10994520702001000833058) (lf 7315497035) (lf 8389361724) (lf 123157516910646))) (node (node (lf 1433759) (lf 270246767524986916) (lf 423388948615217178) (lf 3244351)) (node (lf 1946378261) (lf 104466222637210) (lf 60480052543558) (lf 16107044869)) (node (lf 3020234789) (lf 6644342851) (lf 69826572574799) (lf 16107315312)) (node (lf 4094042157) (lf 15906611405) (lf 2089209) (lf 139650460008506))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x144242dc1870521 0x18ec038485d834e 0x186c363863a90bf 0x2012430c00700e2) (w 0xcf42f64863872a 0x219e18e82fe90cb 0x15a62b5856900c5 0x21a631c86c50d41)) (q (w 0x13c30b86c50c59 0x1a436c00710d7 0x186405486178c2e 0x21c630e862e90df) (w 0x21d631d8873809e 0x150410b83f300c5 0x60c43542178a7a 0x186c003486b800e))) (q (q (w 0x218e431881490ef 0x114243cc197053d 0x2bc3e4487b8146 0xe1427c487d8f36) (w 0x2206120808490ff 0x220e27085450a6d 0x77a211c4231101 0x138c003421d843a)) (q (w 0x13a440c61d0c36 0x13da442c5590ab6 0xe5427c488789be 0x96415a82829113) (w 0x96c186827e9117 0x1a4e3618692911b 0x223e00a80110395 0xa0a448c3ad0a21)))) (q (q (q (w 0x96c449c0150026 0x19863618660912b 0x5444bc4df09f1 0x226e37b8899802e) (w 0x17b244ec48b0bbd 0xb7c2ea489f8af6 0x228621a83be85bf 0x1b72451c2cb0559)) (q (w 0xb2415548a59126 0x22a625a85ee914f 0xa0a455c34f10cd 0x22b600a801304b2) (w 0x114a457c4b10bdd 0xa0a458c0170026 0x22c437548b384b6 0x22de19482fe916b))) (q (q (w 0xbfa45cc32305fd 0x154c44348bb86e2 0x193e363864e917b 0x22fe03880f70c76) (w 0x23062f784110bd9 0x118a16fc52505bd 0x101c2f548c3875a 0x231e25c84d7118b)) (q (w 0x228a464c23d0109 0x162c2f648a3835a 0x23361d6850c9197 0xaaa467c1ad0a1d) (w 0x15ec28048d18692 0x137c28148d389be 0x235e26f84fe91ab 0xd5445348d98af6))))) (q (q (q (q (w 0x237625c85f091b7 0x17aa46fc5890bd5 0x154c2ed48e18af6 0x239621a84d691c7) (w 0x190a473c30d05ed 0xde2311c0710c46 0xa32321c2d704aa 0x93c1bc48e9863a)) (q (w 0x23b60f5800c91d7 0x101446248ef85fa 0x23c62a985dc918b 0xd1c31f86bd0d01) (w 0x63c287468180e2 0x23d62a486fa91e7 0x144a47bc1b30559 0x15c42f548f9831e))) (q (q (w 0x23f60ad80ea91f7 0x130c47fc3a908c5 0x240e2b885ec9203 0xa32482c1a50559) (w 0x68c0eb490782da 0x242e23688fc9213 0x1432456c2b91159 0xcc4147490d8756)) (q (w 0x23f617088fc921f 0x244615f803501b9 0x143a489c2cf0551 0x76248ac59b0362) (w 0xe7248bc2cf035a 0x1b1434b43ef87de 0x190435886be8d2f 0x13d248cc0710b1a)))) (q (q (q (w 0x151c2ed491b872a 0x247e0578280923b 0x185a490c5490bb5 0xce417e46178c32) (w 0x248e24d85da8c33 0x13a492c0af08a1 0xb5c3ad49278c5a 0x24ae05582809253)) (q (w 0x24a2496c25f0ba1 0xde2494c2a304b2 0x21d4038492f860e 0x18741c7887690eb) (w 0x21de15989288c3b 0x186a494c1a70019 0x151427a461b8d8e 0x15242ee493189c2))) (q (q (w 0x24d6198828c9267 0x140a49bc0a308a5 0xcc41494939832e 0x24f62a185e49277) (w 0x140249fc39309e9 0x6b40e949418b06 0x16ea4a1c0950122 0xe544504945886a)) (q (w 0x251e27084f69143 0x14424a4c5750bd5 0x6cc289494b8366 0x253e0a584d6929b) (w 0x113a4a8c3390bdd 0x150c27b4953872a 0x255e0c0828292ab 0x177a4acc181050d)))))) (q (q (q (q (q (w 0x9642e8495b860e 0x257e06680ea92bb 0x258606682d101d5 0x134a4b1c18109f5) (w 0x65c2804965886a 0xa0a4b4c4df12cf 0x11ac2ea496b815e 0x25be0c0888692db)) (q (w 0x17524b8c25904fd 0xd243b1497385a6 0x25de18685de92eb 0xa8249cc4df1271) (w 0x151427b4979817e 0x25f619e85ee92f7 0x53a4bfc5830bd5 0x1c431f86bd0cb2))) (q (q (w 0x18f631e80709303 0x71a4c1c545128d 0x164c3bd4985806a 0x2542a185490b9a) (w 0x137c2e84987812e 0x12b430684ae9313 0x17b202ac05100aa 0xe541dc498b8672)) (q (w 0x244a4c6c4350773 0x154c48d498f831e 0x16ea4c9c4df1323 0x17e42b889958aa6) (w 0x266608384d4932f 0x222a4cdc33912f1 0x13da445c0af0302 0xd7c158499d8aae)))) (q (q (q (w 0x268612d827e933f 0x18e24d1c517130d 0x138441e49a58d8a 0x9643eb49a789be) (w 0xbc46449a984b6 0xd4c06482aa9193 0xa3408e80ba9357 0x26642ef411d8522)) (q (w 0x1742b649998942 0x6cc158456d80be 0x98419e82f6935b 0x26c60d682a8935f) (w 0x13dc27d84e30731 0x1a3e362868e9367 0x92403889a50cd5 0x17942e3856c936b))) (q (q (w 0x150c29e45c7823e 0x26e618e8378936f 0xc1417e8115042d 0x26f626f85009377) (w 0x18c2a184450b99 0xc8418f881f0bba 0x1bb41bc860b060e 0x154c40d49bf8ed6)) (q (w 0xaa40d2800c9383 0x270e39786ed059e 0x17724e2c52512d9 0x77444149c7860e) (w 0x242e01e890a9393 0x4d609a811102b9 0x204c4e5c48b11c5 0x18144e7c815139b))))) (q (q (q (q (w 0x17f440f86031036 0x9140c781d293a3 0x13dc2de850102ea 0xf42a989d389be) (w 0x3b24eac8210af6 0x3e40eb85c702ae 0x340f5817102de 0x1cbc37682fd05fe)) (q (w 0xc8c01e846d0196 0x171e4e889d5103e 0x3243fc87f0795 0x148c0ed81d902da) (w 0xf42e3881b04aa 0x17422e3c72f0dda 0x275e2f689d58536 0x1f6c26f857b11a6))) (q (q (w 0x3424ecc8211386 0x5d40ea49db826e 0x1f140c7829b04fe 0xc1c18e85010bda) (w 0x1f6c4df83790ae2 0x276c29182551386 0x1e5c15e89d91036 0x208426f872f0b8e)) (q (w 0x1f6c4e2881d13a2 0x273440f45c79386 0x9224e6c5fd137f 0x10a436185c10cde) (w 0xdec1cc83c70d16 0x74c0ba84f9070a 0x23640c7819b0742 0x274c2aa855711a6)))) (q (q (q (w 0x15ec26f83b1037e 0x1bac40d89cd1042 0x20544e187db0ed2 0xf407583771216) (w 0xe8443f466f88da 0x63c0ba84df0a06 0x19bc29181d903b6 0x11b401e80eb06ee)) (q (w 0x4d41bc45c78b8e 0x273c40f466f85fe 0x206c2fe86050d17 0x275c3ed487f8a46) (w 0xbf2485c8211386 0x12d42f549cd83d6 0x274e4778818939f 0x242c46949d78a8a))) (q (q (w 0x206c43f88210af6 0x206a43fc4df0a46 0x1834337468b8d16 0x13dc2a9881f0646) (w 0x242e3b581d502ea 0x9141b989d70b79 0x15ec469818f1216 0x242e26f872f0dda)) (q (w 0x21a621c886900e1 0x177c4ebc48b1025 0x207c3b5866f060e 0x206c30988150c16) (w 0x2084485881b04aa 0x171e2e3887f13a2 0x32337c18f0545 0x205c1d6851f10ba))))))) (q (q (q (q (q (q (w 0x1bb439785c710ff 0x242e2cf85f88b8f 0x14324e8c48b0bb5 0x5c417e49d98742) (w 0x271e2a989c693b7 0x1a224eec16f0319 0x28c14046898d8e 0x7a417e49df860e)) (q (w 0x278e4e7881293c3 0x1f144f2c2591311 0x171c4e187db05ae 0x88410f829e8b8f) (w 0x27a64f1881493cf 0x21c602788710cd9 0xe8423149eb8492 0x186c00349ed817e))) (q (q (w 0xeb428f850c8c37 0x1bb42e3887e93df 0x24a428745c78e5e 0x206c2bd88170a3a) (w 0x1bb42ff860f1042 0x265243fc5710e5e 0x9142e04929886a 0x207c4948814932b)) (q (w 0x183c30486111036 0x21fe43f85c71002 0x16f42ee83130491 0x12c44eb89649253) (w 0x200440a8435132e 0x151c2ee49978b8e 0x18144cb881e93e3 0x23b410b49978bfa)))) (q (q (q (w 0x1cbc3b586ed0642 0x15c42ba881911de 0xbfa476c72f0dda 0x5640aa89f381f2) (w 0x16cc30a89c706f2 0x56643f89970bae 0x56412285530b79 0x5664cb882111da)) (q (w 0x18d602786b10c69 0xc54189843110e1 0x21c62ee85bb1252 0x206439786ed11dd) (w 0x278c19188ed8aea 0x56440f860d102a 0x234a0acc9971042 0x278a477c5ed0532))) (q (q (w 0xa02494c81511da 0x265c41049c7821a 0x2ac18a8280932f 0x92421585c08157) (w 0x1b1c31c866d00e2 0x2214316862f0d8a 0xd14438855b0156 0x207c47685ed0686)) (q (w 0x1bac39689290c1a 0xdc415981bf0ed2 0x1f6c16b87c504b2 0x56417087971386) (w 0x2ae4cb85c71002 0x56640a89d70bb5 0xc740ac854913a5 0x17ba0acc72f0dda))))) (q (q (q (q (w 0x10ae1a283718976 0x21c6117822d053d 0xc54189849f009d 0x177a442c5dd0bb6) (w 0x13a476c4a1062a 0x2214494c55d0abe 0x1c431d86c70c5e 0x1da4375872d118e)) (q (w 0x96415c88710856 0x35c1de499791da 0x1964038814f081e 0x18cc36286bd0c72) (w 0x1344102804f0c5a 0x177c140827f093e 0x5241bc83070bba 0xae443888ed132e))) (q (q (w 0x1cb40ac87c504b2 0x10ac12a87690dd6 0x182c40f85c71002 0x180c4108613102a) (w 0x21fc40e80ab1036 0x9fa4e9c9c30fb6 0x127c2ec804f040a 0x27d60a484d893c7)) (q (w 0x13c18383e506f2 0x22144f185df0626 0x1f1412c82b911da 0x18ec363862f02b2) (w 0x17ac1a184b900e2 0x1bac39689d30bda 0x207c21582550ed2 0x208430988150c16)))) (q (q (q (w 0x2074055881b0c06 0x5664e187db10fe 0x146406a866f0a1d 0x16242078817077a) (w 0x265c43884d100e2 0x964215872d0ae2 0x18b436286390bb6 0x13463758769110a)) (q (w 0x17ac1a184b900e1 0x1b1431c84d10bda 0x1bac39688850c5a 0x24a2268c42b0ed2) (w 0x1c431d86c70c5e 0x1da4375872d0c5b 0x18e612c887111da 0xef42ec80d70501))) (q (q (w 0x12e4203840f09a6 0x96421589970c72 0xd0c25c862c81af 0x1cb406b85ed0bd6) (w 0x23b421587690dd6 0xb5c3cb87c509a2 0x20540ac82b305c2 0x182c3098821103e)) (q (w 0x2004055881b0c06 0x1f6c43f881d0b8e 0x83c0f740ab9386 0x5664d2807081af) (w 0x18a0f1c1e305f9 0x13a203c5650ace 0x18bc44285510a9e 0x1614038863b0d8e)))))) (q (q (q (q (q (w 0xf407644d191da 0x206c2bd898a8acf 0x205c055834f1042 0x17bc25a88128b8f) (w 0xce42e38613102a 0x171e055834f1042 0x32316c3e30b75 0x69c317c72f0dda)) (q (w 0xd3404283af0a26 0x2ac397876b0696 0xce42f685710b8e 0x2ae055834f1042) (w 0x144a2e3c18f053d 0xf40754639875e 0xfbe00f83ee8c77 0x62a09ac0930269))) (q (q (w 0x740c6418b803a 0xe7e00f839e831b 0x6e21cec01f0739 0xbc0de41b9805e) (w 0x6ee01781ba837b 0x3420dbc02f036d 0xc421140d1805a 0x576049815c8847)) (q (w 0x1020fac1f50439 0xac01f40418056 0x87604a8256807f 0x2ea05ec01b0179) (w 0x25c22540bb8036 0x112604b844884af 0xe6a021c02b0085 0xb6c474439b803e)))) (q (q (q (w 0x19be10589dc8897 0xea059c0130165 0x23c21c403b8022 0x10ee047843a8873) (w 0xe201bc011006d 0x23c21b40398022 0xe6600b8398886f 0xe9a1d2c0290749)) (q (w 0xa41d143a78052 0x68601381a08747 0x67a0cec0270339 0x94063419f804e) (w 0x61600a8184818f 0x2da124c08d0491 0x4c05a40b78026 0x5460458150816b))) (q (q (w 0x9320a7c08b029d 0x234125424d811a 0x31601280c48497 0x1742397c2d11355) (w 0x187c003487f89c2 0x1e31080068c3f 0x13a310c633009d 0x18dc02746318c62)) (q (w 0x18ce31f8070809f 0x1992038c64100e1 0x1b1433e46378d8a 0x1906363865a8c7f) (w 0x1a6232dc6c70ccd 0x1b1c35546658d8e 0x18a636186288ccf 0x192a322c6c30c89))))) (q (q (q (q (w 0x1b0c32e464b8d86 0x187e361861e8cbb 0x1a338c6bd0ce1 0x1af431040078d7a) (w 0x18ce35e86328c43 0x1a72315c6b10c55 0x1ac4038467d8d62 0x13e342804e80e3)) (q (w 0x32016c02d0019 0x1b24006407d80fa 0x86010800c8d0b 0x32015c02b0019) (w 0xc4006402f805e 0x1e603c800c8063 0x3203dc07b0019 0x1c4c00646998e22))) (q (q (w 0x1aae399800c8d3b 0x32358c7270019 0x1cec00646bd8e36 0x1b1638b800c8d87) (w 0x32363c71f0019 0x1cfc00646c98e56 0x1c4e3a7800c8e23 0x3238bc7470019)) (q (w 0x1d2c006471b8e6e 0x1c8e391800c8e3f 0x212006c7430019 0x1b34042400b8016) (w 0xee011803a810b 0xe201bc023006d 0x22401d40398046 0xde04480368077)))) (q (q (q (w 0x10201cc0890071 0x6401f40418032 0x10e00c8042807f 0x1a12337c01d0cdd) (w 0x1b2c0104685801e 0xae00c802a8043 0x1a7234cc6d10d31 0x1b4c042469d8da6)) (q (w 0x1b361a488b8810b 0x1ac2355c6f10d55 0x1b6c35e46b18dce 0x1b0e37c86c28d7b) (w 0x1b1a362c6d70d89 0x1ba436446c78dbe 0x1b4e37e87108d93 0x1c5a378c70d0e25))) (q (q (w 0x1bd438d46fd8e0a 0x1c26384871e8e23 0x32389c6e30e45 0x5fc443400d8e02) (w 0x14ec10785408e2f 0x1c7e28d85d48e37 0xa4414782130315 0x1c9e0c0888c8e47)) (q (w 0x1cae018802f0a25 0x1cce355848b0e21 0x1ee43fd87270fa1 0x1cee04880428e6f) (w 0x1cfe00e801b0521 0x1ef442289390fd5 0x154c2a488468e87 0x1d2e27084f48e8f)))))))) (q (q (q (q (q (q (q (w 0x25243f1474f909a 0x2132442c97d0fca 0x1d3e3a788b98a92 0x24a6419848b104d) (w 0x14f24a0c4e71281 0x144a203c1eb080e 0x8fc0b9498b8362 0x122c41749978476)) (q (w 0xd40e549a59076 0x15243f149ab858a 0xaf415d878c9387 0x1eac162879093a7) (w 0x10b443a49d393a6 0x7ac4dd49dd8866 0x105c21083cc9377 0x27de130829e93c7))) (q (q (w 0x27e63d482b90f55 0x27e415d82c10f7d 0x231c24c887493f3 0x193c42f49fb89aa) (w 0x53c07e847c93fb 0x135446286330cb2 0x53a07ec48709a6 0x2bc4ab49ff8caa)) (q (w 0x280e26f88169403 0x1264502c397089d 0xc2430b8927140f 0x138c27280b10152) (w 0x96c2e882831342 0x53c31086589413 0x192e325863c9417 0x17424fec9fd01e9)))) (q (q (q (w 0x2c3554a0d84b6 0x22c26b476f8ede 0x10d41de4a0f811e 0xd0419f88749423) (w 0x285620a84489427 0xa8250bc575139d 0x121c2284a19867a 0x250250ec0af1437)) (q (w 0x5840d04a1f832e 0x9fa510c1cb0392 0xaaa511c30902fa 0x10bc2694a25819a) (w 0x6540c98860944f 0x1dd439c88749453 0x158402786b69457 0x217c1f488728d6f))) (q (q (w 0x121c4a94a2d89f2 0x28c650e80fc945f 0x21ca519c57b10c9 0x96c5114a358912) (w 0x21ca51bc2c11447 0x20d251cc49d0932 0x219251dc8310af6 0x164c2864a3d8aea)) (q (w 0x29062478a04947f 0x2c40548617124e 0x28dc14184e309ca 0x1cd412d81810ba2) (w 0x290e16087710de6 0x22fa179c2f308f9 0x6044d048bf8452 0x28b2523c307148b))))) (q (q (q (q (w 0x60426f896f0b16 0x155421985ba945b 0x292e01a83be9493 0x78417c809b01ed) (w 0xa02526c64f0cb6 0x293e12d830b0162 0x134a528c39509f5 0x56451c8a53918a)) (q (w 0x31252ac6550cae 0x192e15088710c96 0x11421c5c38b089d 0x6045044a578152) (w 0xe2c52b861e9413 0x18f442f89271472 0xe5c22b4a5982b2 0x56442f89271472))) (q (q (w 0xdfe1bf85d094b7 0x2976111822d0389 0x72a52fc4e11091 0x70a530c089011a) (w 0x10cc0b380390496 0x3dc26c82fb085e 0x249c3278a39029e 0x217c31286550cd6)) (q (w 0x12e452e8a5902b2 0x224c2f685ef0976 0x2bc0548a23149e 0x27ea0e1c25b0506) (w 0x114a217ca55029e 0x6cc01749fb872a 0x298e0b881ec94ab 0x60415f80af1165)))) (q (q (q (w 0x20d42ba88329167 0x299e27281a094cb 0x2202534c2d11449 0x99c30e488189ca) (w 0x187644085d109f2 0x2332535c3ad0a25 0xe2c30d4a6d8a2e 0x114405680a7124e)) (q (w 0xe2e0ac885f1472 0xeea537c4df1111 0x15d42f64a71872a 0x1f342ba87ce94e7) (w 0x1f3c2bd87ca94eb 0x29e627087cc94ef 0x25da529c4b914a5 0x78417c4a7b8936))) (q (q (w 0x14ce29981e094fb 0x135a522c2c11489 0x195c42f88c5029e 0x26c32980f694ff) (w 0x96c51182810c42 0x217c25c8a7e9503 0xcfc1a08a2310e6 0x2a0e06680e894ff)) (q (w 0x135a298c53103c1 0x294c462849f1416 0x2a16439885f0972 0x1b82513c49f144d) (w 0x2c37e48ad915a 0x2a2600586bc950f 0x129e25386210d59 0x36a356c12b1501)))))) (q (q (q (q (q (w 0x3da540c12f024a 0x206a094c129013e 0x25da545c8170af6 0x4144ff4a8d8916) (w 0x283c52984d502b2 0x2a3e248897693ff 0x2a4617b84790bdd 0x275a546ca8d0f61)) (q (w 0x2c36349d78936 0xfb4224475b8eb6 0x2a4e2af85dc8893 0x217c4398a95861e) (w 0x1d6438e86dd067e 0xc3c1f28874952f 0x177c2ed84d314a6 0x2a662f7833f0682))) (q (q (w 0x1c5a50cc2611431 0x103c1de4a9b8abe 0xcfc42f4a9d918a 0x7ec17a4a9f8682) (w 0x293a550c30f0bba 0x6040e14aa38582 0x22c26c41c38582 0x10cc4394aa5811e)) (q (w 0x53c30586570e82 0x10bc26a84d30e92 0xb0451b8aa3112a 0x10be2f7833f0682) (w 0x10ce12d830b1255 0xbea44ac1770505 0xef43b2492b83c2 0x8a451c885e954f)))) (q (q (q (w 0x8a617d82f703f2 0x2aa60a789dd09ad 0x13624e3c30b138d 0x182c0a7882913ba) (w 0x2a7c3198a390cb2 0x28dc55181c3067e 0x20b4409882b1166 0x1bbc398876d0f62)) (q (w 0x70e25a84bb0972 0x3f2217ca0f085d 0x10bc41587450f02 0x10be2f7833f0682) (w 0x1db441582c114fd 0x127424c86ef0e62 0x10be2f7842f090e 0x2aa44ff830b0501))) (q (q (w 0x15fc319865904b6 0x17bc19f83410bd6 0xc2e39687690dd6 0x28dc185848d1469) (w 0x182c40d857f153e 0x1cb440e88130582 0x10bc40f86eb0ed2 0x134a185c5ef0bd6)) (q (w 0x2a7c43989dd0912 0x28dc40d857f0866 0x1cb440e88130c16 0x22cc40f86eb0ed2) (w 0xd042f5830b057e 0x1eba185c5ef067e 0x1d5438c87b11462 0x17bc1a0833f0616))))) (q (q (q (q (w 0x1abc26041c38386 0x4b445f430b8c66 0xa0417b82f50152 0x290c411442f84b6) (w 0x70c41b88150f66 0x122612d89c68387 0x1ca2357c60b0fc9 0x22ce01480231422)) (q (w 0x16ec2e082010491 0x6040e348bf886a 0x2a724e3c023004e 0xf8c26a49ff806a) (w 0x2940634a1189ae 0x31e01a891101b6 0x70c54687270385 0x28d41608a8c946b))) (q (q (w 0x29143d94a358386 0x28d60e1830d146a 0x28d440e8a7b106d 0x105412b41c38386) (w 0x10cc5118872882b 0xe1c1d34a35857e 0x1c7e23a871e870f 0x17bc1a0833f1461)) (q (w 0x290e172871e9463 0x12d43c287491461 0x70c304881f105a 0x29fe18688f09463) (w 0x2a3617c817703c1 0x1de2551c08f13b9 0x78433486350a7a 0x2aa60ee85710b02)))) (q (q (q (w 0x2aae00980150509 0x2ab6123855b0b79 0x1ab644686ad1519 0x25dc2ee849b1381) (w 0x28c40e1860f061a 0x2a3612485c29463 0x182441a8a7f1071 0x1ab2518c1c31462)) (q (w 0x18d4334830d04b6 0x5ae0b585308d5b 0x70e0e1860f1461 0x215c1608a091041) (w 0x1e243a6870b1076 0x18c2298c1c30f7a 0x18242984a098c52 0x2912298c1c310b2))) (q (q (w 0x23c44294a31861a 0xc3451888570c1e 0x14c60e187bd0a62 0x1a24439817f1365) (w 0x71453384f68d13 0x26ce123855702fe 0x139426985b509ed 0x26cc1c58a3902f2)) (q (w 0x15fc42f863d0cc2 0x17ac1a0833f0af6 0x1c7436e897d0bde 0x14021c5c7a90eb2) (w 0x1f1a0c9c4eb0326 0x1f3c1c589b3896a 0x1f143ea87d30c16 0x17ba1c5c5310f92))))))) (q (q (q (q (q (q (w 0x3f43e34a459366 0xcfc1a087590e3a 0xe2c07eca451366 0x14c43e487c50faa) (w 0xe2c16280fc8717 0x1f243e287a90faa 0x114207ec5310fa2 0x192c04c809f0452)) (q (w 0x3f2114c2610542 0x3f629887d30c12 0x1f2c28b85711199 0x162454a8a128717) (w 0x266454c849f0716 0x1f243ac871d0dba 0x2a54542438b8f86 0xe2e1c585ea948b))) (q (q (w 0x17ac1a089ff152d 0x289c5228999144e 0x1f243d4838b1332 0xd043ac871d0dba) (w 0x17bc3e489b3067e 0x1f543e486151366 0xe2e07e85d70a62 0x17724d9c49b11c5)) (q (w 0x27fe187855b8ab6 0x238c24f84a11425 0x1d642bf86dd13fe 0x1f2407e87cf0e3a) (w 0x1f542f585310faa 0x14c43ea85ef0a62 0x291618885de944f 0x15642ed4a678942)))) (q (q (q (w 0x299c4938a97893e 0xcfc557c15913fe 0x12ec3ac871d0dba 0x16042f64ab18972) (w 0x12e45588aaf1567 0x1f243e78a270976 0x1f543ac871d0dba 0xe2c30780fd0a62)) (q (w 0x13dc052888081fb 0xe2e0c085550506 0x1e143a4825b146a 0xde2513c2c10e0e) (w 0xb445108245148e 0x289c3d2803902b6 0x2a7c31e86290cc2 0x1fa4160857b0afe))) (q (q (w 0x1d243c2885510a2 0xd0419c83b10c1a 0x17bc2f5833f067a 0x28d625e882c944f) (w 0x28d454f838b1425 0x1c1c3c2874904b6 0xe2e1608433146e 0x1fa41c58a690f49)) (q (w 0x207a1c5c339067a 0x2806160825b1402 0x63c06689f70fd1 0x11c41d6851308c6) (w 0x15ec4218a010f4a 0xb041c585ed0ae2 0x12c4306885510a2 0x31a1c5c0fd144e))))) (q (q (q (q (w 0x31e160843302a2 0x56c168846912bd 0x196406387a512bf 0x1fa42bf86330c9a) (w 0x25f42f58341067e 0x1d2439d84cf0bde 0x203c42888550f0a 0x16ec1f48a4a818f)) (q (w 0x19362f48a130862 0x2806462840d0779 0x49c319865902a1 0x160440f80af1222) (w 0x10cc500864d0bda 0x1e143a484cf006a 0x18ce1608a230e0e 0x192c334809f1255))) (q (q (w 0x4c4116857500e2 0x27dc43281911182 0x25843f4833d0542 0x18cc3d2815b08d2) (w 0x203c1608a23018e 0x1d243c2885510a2 0x31e39d825b0c1a 0x18ce1c8848f089d)) (q (w 0x31e07e838b018d 0x293c141886f124d 0x21b21c5c25b1446 0x11ec07980f1091e) (w 0x13c35340f18906 0x71c10f824a81e7 0x257c3f3421f8396 0x193615f82b50f46)))) (q (q (q (w 0x24c232cc18114c1 0xcfc559486f872a 0x23c04685c09223 0x1eec30680fc9257) (w 0x2bc22940c7818e 0x260a500c39512c3 0x30430e4a278302 0x31c30880fc8c3b)) (q (w 0x28c6518884e818f 0x28d6044808d0391 0xa044bb84891499 0x68432f825b061a) (w 0x22340bb8a23146a 0x28d65478768911b 0x28de24a84971425 0x284c33080231441))) (q (q (w 0x12242ac85b70c62 0xcf418689770bba 0x288c12d8893067e 0x22322dbc57f0af6) (w 0x25242bd85b7146a 0xcfc19e83410bd6 0x1f9c51287a28b6f 0x16dc15982c1057e)) (q (w 0x28c42f78339067a 0x11a43d145b7818e 0x17b2446c727057e 0x29f2297c2f50a5e) (w 0x249c356863708f2 0xc3455585e91256 0x17b231bc48904b6 0x5dc31b82f51552)))))) (q (q (q (q (q (w 0x12242a185590a8e 0x27fc555827f1222 0x96c16089770bba 0xbac39b4177861a) (w 0x2a31bca3102ee 0xd4423186fd0752 0x2894066804306a6 0xad43d187e70c9a)) (q (w 0x12c431b82b3057e 0x10e51881770f06 0x28c402181771119 0x10e06380fd0b6e) (w 0x23c04685530b85 0x3f4308804282ef 0x10c53f87b68087 0x12f42f540c7818e))) (q (q (w 0x2241df87648b6f 0x184c07e4637811e 0x164c287464d818e 0x1cde25e88de8d5b) (w 0xb2446c15b01d9 0x97c14048938016 0xb540eb4a23814a 0x8ac15142d5835a)) (q (w 0x4cc42f4a318542 0x291e09d80d0946b 0x293626485a90bf1 0x234a530c2d911d1) (w 0xecc27a4a7d8456 0x15ec26f85530b76 0x2a3e1bd83a28767 0x188c34a84f5081a)))) (q (q (q (w 0x4cc26f85531256 0xecc01485ed14fa 0x13fc2bd85eb081a 0x17421d9c4df0af6) (w 0x2a4a34ac4e504ba 0x5ec4354a7d8626 0x1dcc005871090d7 0x2aa62e7827e9527)) (q (w 0x1a2621b86890d45 0x83617f820d0609 0x177a555c183128d 0x154c0064ab18936) (w 0xe5c1c7886c956b 0xf2c20a83ce956f 0x105600f801900b6 0x223255cc3b30d85))) (q (q (w 0x146c37c4abb88e6 0x11bc17285d4957b 0x2afe55c800c88df 0x2a0e00d80191505) (w 0x185a560c8e30019 0x6da561c4e309ca 0x2b1628685110b36 0x13da563c25503b5)) (q (w 0x745634ac98302 0x6044a34ac78032 0x1744276844e9597 0x2b3e2c98a6c959b) (w 0x604568c44d0505 0x13c42294ad392c6 0x176a56bc5d115ab 0x13240424ad9959a))))) (q (q (q (q (w 0x2b760f4853c95b7 0x2b7e1a188710bd9 0x2b8e4398ae190be 0x1772572c01912bd) (w 0x12e42f54ae7861a 0x11c40734ae98afe 0x39e00d801902b6 0x247a46ec57f11b9)) (q (w 0xd041b84aeb8586 0x2bb628f86c886e3 0xbf2577c2350439 0xb6c1484af1863a) (w 0x6c00e893a95e7 0x2bde19182fc95eb 0x2bce00d801d15e5 0x1c24006873311c5))) (q (q (w 0x18142fe8af98c06 0x19e418b4afb8012 0x29ec3174afd8c42 0xf561be83d494f7) (w 0x127c493822502b1 0xbd421588c1053e 0xc1c2ef8a671542 0x7414882930566)) (q (w 0x1b44365801b001e 0x1b9c371833d04c2 0x1b1a112cafb0e1a 0x2437a822514f6) (w 0x2aec38242258dce 0xacc15b82b90dae 0x223253dc01b0032 0x129a446c01b0032)))) (q (q (q (w 0x2a4424483eb085e 0x2a842f6897d1182 0x1b2c00785dd12ee 0xc3419e82610da2) (w 0x10be267870d14f6 0xbd40c8852f03c1 0xb5c18386bd0bba 0x2400e82910526)) (q (w 0x98419e8aa10036 0x14be25185da8913 0x4c403886690911 0x2304150829f10e2) (w 0x1b4436585ed12fa 0x2232244c33d04c2 0xacc15e86d708d2 0x10bc36f870d0912))) (q (q (w 0x1c12244c6e315f6 0x10bc36f848915e6 0x1b9c57d86e3044a 0x10be004862e844b) (w 0x1c22244c2e51119 0x241128a7b8c12 0x2a8650e862e9523 0x30442f88810ba1)) (q (w 0x2304150813110e2 0x1b2c007897d0bda 0xaf419e82610da2 0x2aee00486fd0e1a) (w 0xdc42f688c10451 0xcf436886cb001e 0x254c1f584fa8453 0x138c374838b072a))))))))) (q (q (q (q (q (q (q (q (w 0x2fc0c885d101ce 0x3c0c082a1053e 0xcf413086d10d96 0xae421782290dea) (w 0x1c3437e8af50d8e 0x243848abb0dae 0xb844bc80e481cf 0x1bd40ad80e70db6)) (q (w 0xae436b842f0452 0x1bf457a86c71576 0xcf411287091522 0x6400486e704c2) (w 0x1b8c57d870d0036 0x64609d80f881cf 0x2fc150833905fe 0x1b8c15c825900ae))) (q (q (w 0x27ca112c0e70646 0x74c0c7829f0672 0x1b8c02b8019003a 0x27ca114c0e70646) (w 0x3940a9822906d6 0x15c00d8019044a 0xc8c37182b904b2 0x19e2112c2e101ce)) (q (w 0xf9c114c31b0c42 0x3c4928453021e 0xea1b5c0af0da2 0xe2e26c80dd086a) (w 0x247c141820306d5 0x1bf615c8259015e 0x11f419c80ef05fd 0x18ba4bcc4b50bde)))) (q (q (q (w 0x1b1400482eb0dfa 0x39c0048709044a 0x2456042258dc6 0xc4c2ae8ae28dfb) (w 0x176c476842b14a6 0x1b44365800f0bbe 0x1bd24f9c2b904b2 0x1bf44f98a918c26)) (q (w 0x89457d870d0dc6 0x111c23283ce8dfb 0x148c399801f0032 0x2439943cf8012) (w 0x2aee170888c93e7 0x241e583ad1571 0x2ae2571c01f0032 0x27cc2328ae30a3e))) (q (q (w 0xf3e00483cf001a 0x30e1a280c30541 0x18ba2adc3130ab5 0x2455d86c51402) (w 0x1b5a4f9c3cf0dd2 0x1bb45008ab988d2 0x8944f983cf0dd2 0x1ccc37e8afb0e1a)) (q (w 0x89600482250dfa 0x242ec8ad30c5d 0xae40c0825904fe 0x176c566842e879f) (w 0x26c07a442f84b2 0xf3e1e7842e8dfb 0x258c217c3e70bb5 0x4c42f749f38aba))))) (q (q (q (q (w 0x18ba55dc3450542 0x6041418009015e 0x1554305870095c7 0x81c18d867b0c6a) (w 0x2438486d1001e 0x2a43174af38216 0x2b2427284e30c2e 0x3c141827f15e6)) (q (w 0x60415c82590d96 0x106c28946cb8012 0x158c2c9853b07b2 0xedc21b4af380b6) (w 0x2bcc00685c3118a 0xe62579c009099e 0x1a1c3128039015e 0x135c25a84aa8d0f))) (q (q (w 0xe541db814f09b2 0x2bcc37a86871356 0x138c37c86d31576 0x258c4b78aab031e) (w 0x81c0e581c51592 0x42c18d804d03fe 0xae412c828304fe 0x195400487090302)) (q (w 0x1b2c35486a10cee 0x5621e7c2eb079e 0xf3c35e44ab8b0a 0x2bec3868009044a) (w 0x220a112c0e70dc6 0xc7414943cf8aea 0x6c00e82250dbe 0x1484563422581ce)))) (q (q (q (w 0x1c0444586db05c6 0x184437a45218766 0x342a985db0936 0x24171851d158e) (w 0x161444586bc8b0b 0x2bec38685210df2 0x894382844b0d8e 0x1b8c004801d01ce)) (q (w 0x10541d98abc81cf 0x11d4244860f001a 0x11cc244444b8012 0x1ba44a9849b0dea) (w 0x1c3407386d70896 0x18bc112870515f6 0x182438240e78012 0x240738709044a))) (q (q (w 0x17bc460830a81cf 0x112e28e85d4844b 0x13fa239c4e30c3d 0x12442284489881a) (w 0x161624885de8a43 0xa4a32ac38f089d 0x101421c46878652 0x100c21d46a989b2)) (q (w 0x10ee13285d08807 0xde20aac15509b9 0x6e2365c2d102b6 0xd7c2fc46db847a) (w 0x1be606688d08dc7 0x49c2f7470185a2 0x11c444649ab824a 0x2af657280e6911b)))))) (q (q (q (q (q (w 0xb0c148c2910dbd 0x2400e8abd0d8a 0x2ac255ec2b30036 0x2bd41458709060e) (w 0x2400e82c30dbe 0x39a572c2b30036 0x12d43554af3944a 0x1c3457fc5ef15f7)) (q (w 0x39c004833906aa 0x1b5c1598af31603 0x2af655e86f515ca 0x6400e851d05a9) (w 0x9ec22942d581ce 0x222439f86c704f7 0xacc29286e9072a 0x2416a86c309be))) (q (q (w 0xafc06686d685ab 0x14761598ac6857f 0x147400683b314f5 0x244d882d50d86) (w 0x39c55e87050566 0xb5415f86bc85ab 0x1cfc36380e70556 0x1aaa15fc0090566)) (q (w 0x182438489770922 0x1b1c07383490dce 0xacc55e87050e7e 0x1c3215fc2bf0012) (w 0x2af438282bf0bfe 0xb5658086f4857f 0xafe00482bf0c5d 0x14762fc814315b5)))) (q (q (q (w 0xe261c484e309f1 0x1c1621482450b99 0x222253dc5830bd9 0x2af60c089570b9e) (w 0x1aac56dc491089d 0x2bc55c4ae58012 0x1aac25a84530dea 0x2b943848af50d8e)) (q (w 0xce41aa870d0bde 0x1bb41ca800901ce 0x280414846f58dd2 0x1b1400d801d0523) (w 0x39c37a82ab019a 0x1bd637486ed0012 0x1bd454182910d89 0x24073801b003a))) (q (q (w 0x2892148c6e90dda 0xa4444680e705aa 0xd4c06782aa85ab 0x74449746e981ce) (w 0x1bb612d80fd123e 0x8dc30581d10439 0x16419182fd06f2 0x1b9c376862e83a3)) (q (w 0x1b1c07382a903a2 0x17f400486c515ea 0x1b0a02bc05702ba 0x148c28f800d113e) (w 0xce41a486e701fa 0xb5430686e900ae 0x2bd414882bf01ce 0x15e2fe870d0012))))) (q (q (q (q (w 0x6b40e8c8d30d85 0xde4305821d001a 0x8dc0c7860d026a 0x1b3419182fd0552) (w 0xb5407380590692 0x16600485fd0e1a 0x6b40c781d10019 0x2400e81d7158e)) (q (w 0x1af20e8c0e70032 0x1b9c12d81d115c6 0x15c16a86c500b2 0x2bd436385fd0e1a) (w 0x15e15f80090e12 0x92c11182210bd9 0x23b40e286350ce6 0x3c0c089f314fa))) (q (q (w 0xaa40c78a910da2 0x1b1c39386b10692 0xafc07385b30e7e 0x16600486bd00ae) (w 0x138c3468ad30731 0x2b244b1804f0b9e 0xa2c3638a7d13e6 0x238c2ee8307021e)) (q (w 0x1b4400d800f003a 0x154c14883b1057e 0x1af402c800d00ae 0x147c55f400f8012) (w 0x2400781d10a46 0x1472007c0570522 0x14042b880e70352 0x137c154818f0556)))) (q (q (q (w 0x1c341aa89b10d86 0x6e00480e7001e 0x17e40a18a4d0109 0x180c29481b50a0e) (w 0x6c2ff82ab0552 0x39c007870d06aa 0x15e12b83c8803b 0x11642fc850b0b52)) (q (w 0x105400f801900b6 0x20c1d0805680b3 0x16436181b911aa 0x2402d86030c0a) (w 0x39c1aa801f0032 0xaa400d801d031e 0x3c38683550556 0x17ba007c0e70522))) (q (q (w 0x125c2ef4019897e 0x81c2ec836a8037 0x173c12d84f708a2 0x1af40c08283050e) (w 0x39c00480af059e 0x24317800f057e 0x292c20183ba8013 0xb2436f401d806a)) (q (w 0x26073800f0012 0x1b5a00fc5a315b9 0x39c007800905a2 0x3e16782ae8013) (w 0x15e0bd825d0505 0x96c389899f0d61 0x24017802d04b2 0xb3c1a489b080b3))))))) (q (q (q (q (q (q (w 0x2160bc886c80b7 0x297428040e782fe 0x8044394143832a 0x746514885f038a) (w 0x21644387170109 0x39c042814303a1 0xe3c435408589be 0x59c0cf41d1872e)) (q (w 0x17b2145c2fb02cf 0x2403d80d70c32 0x1b0c57681d88523 0x13ec443836d072a) (w 0x5d40c5862f116e 0xac14788e90226 0xafe0048337005e 0xa4c0898369116d))) (q (q (w 0xcdc15f82d70316 0x15ec28986c2857f 0x1ac416ac8650ae2 0x240178031057e) (w 0x1c4c16482ac857f 0x24017802d057e 0x1cac36142bf8de2 0xafa19bc5710af6)) (q (w 0x15ac2b1800d0bfa 0x2434e85690a86 0xdae2cf8512857f 0x17421ddc2f10ba1) (w 0x186c0fa826984d2 0x89c038885f0cd2 0x220c2de816306fa 0x231427b84f50a6a)))) (q (q (q (w 0x25242f681330b76 0x8434c868509c2 0x3436985750a86 0xf262028a3483eb) (w 0x3e2201c2b912e1 0xc416a4117822e 0x45a16ac009005e 0x45e00488b700f2)) (q (w 0xbf42f282bf01ad 0x1c4c16a86b1022e 0xcc403d82c906d2 0x17f4378860b001a) (w 0x15d436940d78012 0x22da08bc2bf0522 0xce457f429181f2 0x45c2f2811f0522))) (q (q (w 0x7d208bc00900f2 0x45c147411f857e 0x1c44305800d0662 0x35c2fe86f10c1a) (w 0x1bc4305811e822f 0x35c146411f8bfa 0x2419b41f58662 0x7b610581ec8523)) (q (w 0x1bc429e857110c9 0xb5451e86d285ab 0x1ac408f81f503da 0x3403d8713022e) (w 0x242fe86f10c16 0xbc01680d7055a 0x242b440d78012 0x47e0048216822f))))) (q (q (q (q (w 0x472031c00900c5 0x24395411d8012 0xc6004803083db 0x1f2017c009005d) (w 0x24016407d8012 0x1e60048078805b 0x26ea03dc00900f5 0x2420341f58012)) (q (w 0xb560048a54842f 0x1b12004c0091125 0x23e219bc7530016 0xcf4432829f0ae2) (w 0x10562778aa8880f 0x116621d82630c3d 0x141e00b801509f5 0x142e3af800b0e25))) (q (q (w 0xc4c1a3863f124d 0x157449f451d861a 0x15a60d5850e8ac7 0x11ec095810313f9) (w 0x8bc43441038906 0x17bc52984d30256 0x113c1cb839508fa 0x17422b5c4b5139e)) (q (w 0x13bc2e8463f84ce 0x1564188892689df 0x2aca34ec5db0bbe 0x12d423f46bd8442) (w 0x188c360447f8916 0xc9419380628d8b 0xab436d82aa864b 0x1ffc50f87f68d8f)))) (q (q (q (w 0x151429a46d18fae 0x1b7e19482fc8daf 0xde2373c333022d 0x5c4088818b039a) (w 0xa5415482fd05fe 0x44602e83490592 0xd24088811310cd 0x25404989b88223)) (q (w 0x13e42e78282839b 0x1bb612e88948dd3 0x96412d89750ebd 0x1c3624885da8deb) (w 0x13da079c0f30871 0x15742ed47178a92 0x1cae32280b28e4f 0x101620284110b75))) (q (q (w 0x1c3239fc0bb0525 0x1dfc3b788698aa6 0x1d403980770c26 0x26c2435c60d0f0e) (w 0xd0c2f6488d859e 0xe4422748938b02 0x12942ef43918946 0x7361a481cc912b)) (q (w 0x21ca435c86b0ed5 0x63245bc497092a 0x23e60ed81d902da 0x62a48fc557124d) (w 0x122c490492f82da 0x1dfc28a8986927f 0x183c3bf49718aa6 0x18243c349758766)))))) (q (q (q (q (q (w 0x25c4491497592ea 0x25d43bb86090f0e 0x25c63b5886b0ee6 0x13d24bac0551279) (w 0xeb41e3499f89be 0x1d9c1c2877708da 0x2444fd84fb110e 0x5d4051893d012e)) (q (w 0x15416c828d051e 0x13da04bc76b0662 0x2ec147493d82ea 0x25c198805106d2) (w 0xa8430e885e86d3 0x219419e89110afe 0x173c17e842b0ec6 0x5d40c584f702de))) (q (q (w 0x1c3c04380530d9e 0x1d7c16b80970ea6 0xacc305877f0592 0xcc404a836906f2) (w 0x21ac3b9876b0126 0x14439f43698a86 0x17941988369012e 0x1dba04bc0550662)) (q (w 0x299c54c8369896a 0x1d403986cf00ee 0x21ac3b9870f010e 0x1e1c3b9849b0ec6) (w 0x73230ec86b012e 0xda42f741cd8592 0x1cc03b83698672 0x1cfe435877300ea)))) (q (q (q (w 0x1dc1e8847f0edd 0x21ac3b9807500e6 0x25a43bb447f81de 0x11fc29d85710b26) (w 0x24842a1877b10ce 0x1cfc32187570bb6 0x187418e81cd0ebe 0x126c471877f0126)) (q (w 0x21ac3b980970f0e 0x266c07240978ed6 0xa0c18380a306f2 0x25404980910806) (w 0x29a43af41cd84b2 0x39223fc6f504b2 0x14416880cd017a 0x14604b80930122))) (q (q (w 0x2fc1bc89df01c9 0x63c14f82a30672 0x5d40c0875703a6 0x2540498091039a) (w 0x25c3ad82b908fe 0x1e0c03b807500e6 0x231c42f40e592e2 0x195c062814f1462)) (q (w 0x2a42e888810c92 0x1d5c0c082830162 0xae421580e505c2 0x21c36780510ebe) (w 0x1e0c43587730e1e 0x11fc3b580d312e2 0x1d403980970eb6 0xd241bc405180ee))))) (q (q (q (q (w 0x39604a8093059e 0x16ea0a7c96b0ed5 0x26d20e6c42d0afe 0x11fe387808713ce) (w 0x41c08786290715 0x170c43889dd0c7a 0x25d40e6847f0b7a 0x1b3c14182810306)) (q (w 0x21ac3b9870f010e 0x1443a982c30186 0x1d6c12c89710f06 0x1dc03a8073012e) (w 0x734057876a839b 0x3943af860b0efe 0x1d6c02887530646 0x1dc03a8073012e))) (q (q (w 0x16cc30a41cd837e 0xe2e4b8886b0bce 0x30e12c80c315c1 0x127c07288730ebe) (w 0x1b3c2ee85db060e 0x23b4161870f010e 0x30a23fc86b0ee6 0x30e161870f010e)) (q (w 0x162c2f6822b1379 0x140c0bd819c8c3b 0x2a041db83b509f2 0x12ec26b85ef0872) (w 0x105430e885f0296 0x3944d883070eee 0x30c3af82cf0692 0x18d443986a70cc6)))) (q (q (q (w 0xe2c23f855d009e 0x6fc38780870d9e 0x7343c38a7d11da 0x1dcc02887530586) (w 0x1cc04b875b10d6 0x25c43c1807700ea 0x2a7406a88768187 0xde42878767031e)) (q (w 0x261c2ee8307119a 0x1dfc3418519068e 0x1ddc2b8857f0c6a 0x237c2f58339093e) (w 0x12e446088c714a6 0x29f4061806d00de 0x1d8c0e6878711da 0x25404980870d9e))) (q (q (w 0x1443a9886b0ee6 0x1d403980970eb6 0x14643bf409380ee 0x1ddc3af857f122e) (w 0x12e446f897d0bd6 0x21ac3b980950122 0x244405288608187 0x1dfc141838902be)) (q (w 0x14640ba818d0ece 0xb3c48b89430a3e 0x24404380530d9e 0x1d4c161870f012a) (w 0x25c3ad825b00a2 0xdc403b807500e6 0x25c43c180930186 0xa2a029c86b0ee6)))))))) (q (q (q (q (q (q (q (w 0x18f432786610252 0x27dc25a887110be 0xcf44be88650542 0x21c3bb80530ebe) (w 0xdc412d81bf0e1e 0x25c3ad82c30866 0x1d4c03b807500e6 0x1e0c04980c300a2)) (q (w 0x2624435877312e2 0x25c3ad809304b6 0x14e03b807500e6 0x10e40a584bb09ad) (w 0xe2427f8589145a 0x97c30b86a706f6 0x1a542e88927009e 0x1b3c4768a7d0766))) (q (q (w 0x21ac3b9870f010e 0xfa426f80510ea6 0x1d5c4b78181112e 0x1cc04b875b00a6) (w 0x1792048c07700ea 0x2443c380550646 0x1d8c3ab896f0a86 0x21ac2f380530a62)) (q (w 0x1d403980970eb6 0x25d4564405580ee 0x1d8c19187570b9e 0x21ac2f380530a62) (w 0x1d403980970eb6 0x1d4c161814f00ee 0x14c3ab818100a2 0x1d403980970eb6)))) (q (q (q (w 0x2464b8878300ee 0xa0c2e880a508e5 0x18c434a81810e1e 0x23b4029875713e6) (w 0xb0c048878714fa 0x21ac3b980510ea6 0x1d403980970eb6 0x21c4b8878300ee)) (q (w 0x268c3b340518d9e 0x187c2a983890efe 0x1442e7825f1592 0x29f44f986950c62) (w 0x1b3c048878711da 0x21ac3b9870f010e 0x1d6c02987570302 0x1dc03a8073012e))) (q (q (w 0x244a028c0550eee 0x15142dd405386aa 0x1b142c84055886a 0x13940b084f680e7) (w 0x1de12c82a280eb 0x1daa043c16d0239 0x24643587730936 0x1dfa049c1a50551)) (q (w 0x256028878b0c06 0x2543c3809111c5 0x146028878b0bfa 0x62a048c3290bc9) (w 0xd54154409582de 0x30e25c88de812f 0x35606682cd0559 0x134a072c35f0551))))) (q (q (q (q (w 0x27da0a7c4b50916 0xb2404b4161867a 0x69613082a2812f 0x23220e6c00b005d) (w 0x2c0f6428b80a2 0x11ce486838b80a2 0x11fe028800b0d85 0x5aa298c23714c5)) (q (w 0x23c1e4416b83f6 0xf2627086d683f7 0x26022c8c6f71455 0x9ac06346438116) (w 0x74600a81d0818f 0x10a073c01501cd 0x6fc32640438bce 0x147618a851c8c9b))) (q (q (w 0x1a2222cc5cf08b1 0x15345554689811e 0x31e2f380c68d87 0x1932021c1bf0085) (w 0x984203464d84d6 0x1b164eb85da880f 0xbc367c02d0561 0x144265800b0a16)) (q (w 0x73602881cc8daf 0xf40ec46f5847e 0x1cfe01e81da8e1f 0xe723a9c1410845) (w 0xe761e583cd07ea 0x1d5e028800b0e11 0x208a3afc1a90551 0x1d8e4eb88150922)))) (q (q (q (w 0x1fe2004c0510011 0x6043d647678aa6 0x1f0413087be8ed7 0x8bc20589188ee7) (w 0x102e2f785eb08f6 0x75a3bbc49b1241 0x6a4489477b834e 0x1e0e1d987ce8eff)) (q (w 0xa9e19e8261054d 0x1bf2209c4130891 0x4b6240847b025a 0x1c3a224c2bd0f7d) (w 0x15ec2b546fd8a46 0x17e22b5c9cf090e 0x147c448470f8b56 0x14443a9850e8f0f))) (q (q (w 0x2a223a9c051055a 0x45c29e478b80a2 0xb64147486180a2 0x144192486b8172) (w 0x21de0288a86864b 0x632448c11501f1 0x138438b48c78426 0x221c103827e8e2f)) (q (w 0x81c57e48c98306 0x45e0288116921b 0x18a08fc051023d 0x144211406380a2) (w 0x10602880408847 0x2a01fc051007d 0x1440fa400b80a2 0x85e028821683eb)))))) (q (q (q (q (q (w 0x2462028c0510dcd 0x144a373c5ed1182 0x24662d485f90842 0xc7e190831f00c5) (w 0x250e181813d01f1 0xcd60c483350525 0x2a4b8c3391151 0x22dc34e41e783ce)) (q (w 0x230425f815910be 0x22de48889ff0bde 0x27fc51b81590d39 0x15fc2db49758682) (w 0x244445b89750b6f 0x25d60c3828c916f 0x78a387c3610e1d 0xcb403141e38656))) (q (q (w 0x1244240432b865e 0x1cbc480828a9303 0x11c406a80cd144a 0x261e0d682ac9203) (w 0x12aa4cdc0b9051d 0x16c3d744ab8b0e 0x268e3f787db102e 0x26d605c818b0529)) (q (w 0x26e62d485ab0011 0x2612108c2110439 0xd406c4985858a 0x1740c549bb858a) (w 0x17e24ebc11d0176 0xfc1e649dd8b4a 0x2c2d4863893bf 0xb2c4d845a98366)))) (q (q (q (w 0x197632e86309363 0x279e2d185a10011 0xab24fec00b0061 0xa2c16483510012) (w 0x1d4c4464a0186a6 0x28a61a482fe943f 0x27f24c3c2cf130d 0x27f61d7835306a2)) (q (w 0x28ae06783530561 0x144c2cc859b0015 0x28d606789b8945b 0xaba0e9c24f03a5) (w 0x1f41c542d185a2 0xd841b185f50b52 0x26b401782b08beb 0x17d42fc8a35146f))) (q (q (w 0x1b3c230898a8beb 0x1b5c230c1b50562 0x17d426485f70be6 0x189e31380368beb) (w 0x1dea367c59f1199 0xcac4cd477b830e 0x14640ec499b80c6 0x154c27b4a3584aa)) (q (w 0x1bc600586f09497 0x36a526c4c70986 0x29560a584d50262 0x298e42184911049) (w 0x2a0e0a0813b0609 0x2a1e2ae820710e9 0x1eba544c25910f1 0x24c44254a91944e))))) (q (q (q (q (w 0x138427c4a9d90a2 0xa4c16e80ba9557 0x260c4254ab3851a 0x1edc56587ce9573) (w 0x1d3c42c4abf908e 0x2b1e164828c8e9f 0x139c4b34ad38656 0x1fa4421857315bb)) (q (w 0x2b86428884b0f76 0x2f2571c4e70a01 0x2f607480eb0232 0x13d2473c25b11cd) (w 0x3f43fe4ae58e8e 0x2bce1d987f895db 0x2bb407e87ff0fea 0x21343bb883a95db))) (q (q (w 0x1f4257ac8591042 0x8e429e40438086 0x15144284aff8482 0x5ca580c7471096) (w 0xf041cd4b0383ca 0xf0c1fa839e8737 0x214c2708990873f 0x2084426881110b2)) (q (w 0xb7616e828e8783 0xf0e42585831085 0x1f524c8c5491595 0x1f02565c7eb0572) (w 0x29d43ea476b8ed6 0x215c02187b894eb 0x1b443d640438ff6 0xc9414946d18fea)))) (q (q (q (w 0x2c160418364864b 0xa3a583c2c9051d 0x2bfc1b24b098656 0x2c160408b0486cb) (w 0x1fbc41080c70f89 0x2c3607e87fe9617 0x211a587c2bb10f1 0x20f22c1c83f0b06)) (q (w 0x160e2c1857b0aea 0x1fa2588c1810fa5 0x1f6a589c7fd067a 0x6bc0044b15867a) (w 0x2c5e15582a9005a 0x21e23b9c9a90ee5 0xecc3f24879867a 0x55e0ab85669353))) (q (q (w 0x2c663fa897d0fc1 0x1f9458dc97d0ff1 0x1e4258ecb190af6 0x14fa58fc2b90586) (w 0x20c211dc53b0476 0x262c0f64b218936 0x43422741ed8716 0x19740c24b2388a6)) (q (w 0xbdc11381e08cbb 0x8042dd41e185f2 0xbc00742018b82 0xaec43c400f805a) (w 0x25243fc42f784c2 0x21e658e85ea85f3 0x1ff43f9849b0fdd 0x1fdc06387cc963b))))))) (q (q (q (q (q (q (w 0x1fe406387ce964b 0x221417c87f6964f 0x22162a385bc85f3 0xabe0e68009055d) (w 0x210a064c0c90011 0x6d41544b219642 0x14ec11d85b09653 0x16c6581800a8477)) (q (w 0x1eea581c61d10e9 0x289c3d54b119622 0x108421285128f57 0x2cb614885ea9657) (w 0x1eba597c5830bd5 0x1f6a598c7c50302 0x13844254b338576 0x1f7c24d87da966b))) (q (q (w 0xc40168462966f 0xb461a482d09673 0x1c4a57fcaff13c1 0xb644cd4b3b8562) (w 0xdd61ba84dc9337 0x2cf6400849b1009 0x1f5a59fc5830bd9 0x36a5a0c7ad0576)) (q (w 0xb143c74b43824e 0x96c17a4b458582 0x4c45a14b47861a 0x1ec16482ae9687) (w 0xae43ed42af80f2 0xae43ec4b498f8a 0x128c4934b4b8f86 0x28041554b4d894a)))) (q (q (q (w 0x2d4616482a8969f 0x13d25a9c40907a9 0x2525aac3970aba 0x127c39340958416) (w 0x225618a88948e4f 0x140a5abc2c10cb1 0x267a5acc029004e 0x13d2217c55d085e)) (q (w 0x162c4de4b5b87d6 0x280458b4b5d832a 0x2d7e16483a9162f 0x13625b0c10709b1) (w 0x8ac0e24b638872 0x297652e85ed0442 0x10e2522c4a51489 0x63c5a84b658d42))) (q (q (w 0x217c21c894e96cf 0x1a9e02788730d4e 0x114a4a7ca7d124d 0x80c2ee4b6984ea) (w 0xbfa5b5c55f09ee 0x9a430b42398472 0x206c1d9881e84d3 0x46408d828e85ff)) (q (w 0x205c59088e28237 0x74a590c83f1086 0xecc41a41d38346 0x2dbe470884296db) (w 0x17745b8c2710ba1 0xb7405c811696e7 0x269c49e42dd8bca 0x2dd619c8b3e927b))))) (q (q (q (q (w 0x2dde11b81710379 0x2de63e082c30f25 0x2f25bdc0a903a1 0x2f601e82e108da) (w 0x1742494c9291095 0x214214ec503053a 0x9441bc4ab99572 0x4f609e85f896fb)) (q (w 0xa52584c2d71611 0x2ad25bfc2d7030e 0x5040754ab58016 0x2c042ed41398272) (w 0x2e061aa85f88283 0x1fe040807f0b59 0x2d6a2d6c4df0f95 0x2c45bd4b5b87ce))) (q (q (w 0xad615a87d096f7 0x1d2a58acb150fdd 0x5b40174b83872a 0x2bce57987fe805f) (w 0x2e1641083951021 0x2e1e2c185731099 0x21621ffc3ff0add 0x6f25c4c8510af6)) (q (w 0x15143e64b8b847a 0x2e3e4a98810971b 0x17525c8c87b051d 0x44c05d45d585ce) (w 0x20c45b6883a9727 0xbfc4104b6d9072 0x2e564d385d085ff 0x1cfa5cbc09b03c1)))) (q (q (q (w 0xf741ea473f85c2 0x29362628a4c87ab 0x2d4a5ccc2c9121d 0xb0437643dd87ba) (w 0x2d4e27e8b868ddb 0xaba480c2cd1201 0x132436b42af80fa 0x11862d584608daf)) (q (w 0x19322d5c2c9162d 0x141c344464d8bce 0x1a9e50786a68d13 0x44254cca0f1531) (w 0x16cc5a94111864e 0x21ae197886a864f 0x1a72230c36108c1 0x161c268469d93fe))) (q (q (w 0x155c0c1888689a3 0x2c5e05884508b0f 0x281c2c388731472 0x2c424e845096a7) (w 0x1b2600586c8970f 0x2e425cdcaf30ff9 0x26a43f44b9192b6 0xce42b881f49353)) (q (w 0x17520fac5ef0bd6 0x1352292c4750a4a 0x72a0a6c49d029a 0x1894493803902fa) (w 0x83610681ee8bab 0x241217fc2ff102d 0x2e343e74905819a 0x1d7e1ad875e971b)))))) (q (q (q (q (q (w 0x20d4402886f1065 0xf2c1fa8256973b 0x33c0044257879a 0xfd62a487cc8797) (w 0x210a11cc2390605 0xadc4b54a6f94de 0x1cf43bc8874973f 0x1742b746fb8df6)) (q (w 0x1e0c3e9456f80be 0x1f823c1c7cb0faa 0x1e8243ac7eb1352 0x1fd25d0c79d0766) (w 0x139c29b4b9b9736 0x2e9641f88471747 0xbf25d0cba10f49 0x264c4294ba78462))) (q (q (w 0x144437a850c9753 0x1bd6532883a8a23 0x16ba532c5751031 0x108c28742418482) (w 0x2532145c5110516 0x202220dc41f0836 0x206a211c80b0aea 0x8cc287451194ca)) (q (w 0x8341824235846a 0x245648a800a841b 0x15a2391c9d70e45 0x152442a45698b46) (w 0x73c10c49d79092 0x17320e7c25106f2 0x86612981db042a 0x134a03fc07f0279)))) (q (q (q (w 0x2a8a09ec3e707c2 0x8241bc414b8296 0x94e170863a84a3 0x112658f84490f1d) (w 0x210a029c1a900a5 0x19643aa41a991ae 0x6bc158463b8eb2 0x2e7440a41af86c2)) (q (w 0x1f2451387b28cb3 0x187c35d478f9066 0x61632081848d77 0x1fb2320c2611729) (w 0x235e3f787f3131a 0x2032532c98d0f85 0x28c3434b1f872a 0xe54444845302ea))) (q (q (w 0x2e7612385bc972b 0x7ba5d5c19b1379 0xae43e74bad8416 0x5b40de4baf8fca) (w 0x5c40db41bd8e7e 0x2ece13089889763 0x1a722bec57d1755 0x238a34ec9ff169a)) (q (w 0x2d363fc87fd163a 0x206a46bc8d70ff1 0xa7a5d5c81f11c6 0x175c0a048f391e6) (w 0x14be2ac852e976b 0x20722acc00b0da5 0x48c15046d3963e 0x15d41e44123824a))))) (q (q (q (q (w 0x274085886c8543 0x13845b8893290db 0x2941414b718e2e 0x2c825dbc2c304be) (w 0x93c0ec4bb9937a 0x2df403141ab8356 0x1dec03c424f8656 0x1dee28f82e1007a)) (q (w 0xeac1e684191199 0x147c0d5877b0012 0xeae23682e1007a 0x242400583a90739) (w 0xb8401e802d030e 0x2aca20cc0cb08da 0x238a3bdc1870662 0x242641a88390ec6))) (q (q (w 0x15c40b9818f1771 0x27742138a6103e2 0xbfa0b9c6050992 0x240b981f188a6) (w 0x184016818703a6 0x159c05180b9049e 0x148c23682e1007a 0xe7c1c283ab0196)) (q (w 0x5ce20c83ef0736 0x5cc06f885b0059 0xcac146417385c2 0x241d483c7087a) (w 0x5cc016818703a6 0x32c23682e1007a 0xb8405c815682e7 0xd9c4ba802c82af)))) (q (q (q (w 0xb20b9c17305c2 0x11b40ab81730ef6 0x5ce3bd80d6805b 0x148c560415782ae) (w 0x1c44384849b073a 0xf401688fd0c5e 0x74c005424f82ae 0x54c12781d3830e)) (q (w 0xf4170802d04a6 0xf417081d30062 0x93e016825302a6 0xf1c1c284c903e1) (w 0x108420b85230a3e 0x3a4051824f13c6 0x55c016803d05c2 0x3a401688fe81d3))) (q (q (w 0x55c0e98b3882af 0xf4129815301d2 0x762016c02d05c2 0x3a6170803d037a) (w 0x6320abc46d0059 0xb8451a873f034e 0x63601e815704aa 0x84c0e7846d0271)) (q (w 0x54c0c682150416 0x95451a873f039a 0x4e601e82e10356 0x20b441c8487103d) (w 0x6b43c3418d8ec6 0x6f62aa891e8357 0x73e3fc88d90fe9 0x74e3ef84b50fb9)))))))))) (q (q (w 0x7c642c8b890bd5 0x114c105c395101d 0x152441342138a42 0x22e442c424f905a) (w 0xe7e4e187e88737 0x20541d5c863089d 0x106659b87e8882f 0x108642c84b51059)) (q (w 0x1fac213c57b139d 0x10241eb443d8fc2 0xc04d898108fa 0x27604e8ad88007) (w 0x2cc1398ac30ba1 0x249c3108647013a 0x113c103810b07d2 0x4ec5850bb6))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,6693504686254801415542853827993619),(3,14794586003383372529668),(4,113261375897751),(5,113261375938718),(6,16107454576),(7,104465886945442),(12,69825095778335),(13,68725584134173),(14,831929559864841930209755471897),(15,1062978720179380399),(16,1327111),(21,1327241),(22,972888032578707609),(23,1368229),(24,1630370),(27,145138219417609),(28,145140366901257),(29,145140367032329),(31,11275534473),(32,13423018121),(33,76775940211555689762717816),(39,15089778950057228369924),(40,139104127639741),(41,140200014897321),(42,508967238213836873),(43,30789882634260),(44,140198604611635),(45,127006143865001),(49,13691617436),(56,14942214005766452543494),(57,2555858464789129534723152861593606),(58,7248076835),(59,252231819259592726),(60,1327263),(61,1433762),(62,1695906),(63,77077876491556762013655195),(66,1148594558451811162241908863297452767048679428),(67,828761848447000728),(72,1139540462862295221),(73,855785096552456355),(74,11476992165),(75,140200014946470),(78,2535529008929885763787269200723972),(85,12550742100),(90,10182981046451145187346),(91,10182981059645553156114),(93,10470228117),(94,905322492490621078),(97,69825901371471),(98,1252017190694215698),(99,1080956278068961333),(100,927842140230459543),(104,100066162573463),(106,100617462005913),(107,16980025506),(114,1148520721666203814),(115,188186834760201105790816354310),(116,574473698879455158262861996185),(120,127961291654912967065942293135012451631108),(121,2271830445472209030954462866440196),(126,1144037462735388731),(129,15620274842887707389361493037923041286),(136,102816619602077),(139,139104127639708),(141,101167217778845),(142,101167217803416),(143,1071985916615409820),(145,252231819058225183),(148,1270064574820999191),(150,85232664893609171287769109),(154,123156108107928),(156,72846340961476386118508697),(158,53332622811205),(160,1135039063197196380),(161,3800470662737129971748),(165,18777313034753681551416683047986184196),(166,436900846605934617),(167,572025878663094352),(168,1297089471455674396),(170,8302034753247350751391),(171,110513066680473),(172,14351918195407746891782),(174,1008894837821505688),(176,571989592027619366),(179,10847144907794861588519),(181,1342132618984276011),(185,139100369002652),(187,8389533713),(194,14499375053308271304738),(197,94569275629730),(198,16913268829),(200,10470252695),(201,60480052076579),(206,10846928735012546469922),(207,10847144907794660253730),(208,10847144912193109418018),(210,265743168031735830),(212,1135033558256959558),(213,127007083389097),(215,1148518522038804630),(219,819750800968704162),(220,1035923583082487970),(221,1035927981128999074),(222,14315182367881767813124),(225,1008898684031033397),(230,113261375971486),(231,8855473085557984772154),(232,210470662604424519479910858758),(233,1008906380612722742),(240,737844302162181460226912567322),(241,1139539911093215405),(243,1058459173606678686),(246,1071983718733234334),(248,9372081028500267262046),(250,1058448727709048926),(253,14462675240287337824262),(256,62129789599789),(261,1135017065582338117),(262,8633932013241286017178),(264,1080961229026295973),(265,1135017063367745556),(267,8892402629444485013660),(268,596759038582046463027678879880),(270,1080961229026328744),(271,91882494613610099357548552),(274,314465787518850522659967598598),(276,307032101584110996091390001156),(282,127558852419759),(284,103366643802266),(285,76775645045663053291045066),(288,9372026984762365821119),(292,1369121227842879528),(293,1369155862660497452),(294,1369155862660481064),(295,138554169466970),(296,7010609525906256257184),(297,7969898756287098986646),(299,594281344819634416248291901576),(308,117571651816631147593515012),(317,382843355547476005),(325,1044962120968954014),(328,89068965601391),(334,463924642386993175),(336,69826572542026),(339,571989591960371222),(343,104465887043746),(346,9150395774467387613225),(351,1139541013624692898),(360,842273746773549206),(362,15503646887),(366,76473229051235223052034201),(367,1121515067961417897),(377,3468402267055121195059),(379,4686017986905946644521),(380,8855491099960185708638),(383,1144052859925217364),(389,237713202851774099552966148102),(399,13691756731),(402,918837140468826260),(403,1144042955796766823),(405,13691756725),(410,1139510223138218132),(411,927837191354384408),(434,76775497467182671778463902),(436,7600918841565278888033),(437,1148547113099509926),(440,69825498406943),(442,8302034753247350751421),(447,4631060530),(451,98531217817232168666587205),(452,4899495972),(453,1071983718733037726),(456,68725181620297),(460,11953868503918762827842),(461,1144052859521712237),(462,1044953874296258696),(463,1135035761172521014),(465,1468216364308684866),(466,1468229558850879559),(467,1468229558850871362),(469,1008916274136973397),(473,69827377897575),(476,46734613487686),(477,53880298102827),(480,9372081028507650031742),(481,9298212981914779746415),(484,62129789821002),(485,113261980008599),(487,69826572541994),(490,1486237360290619461),(494,1486240109874995269),(503,1663173),(506,1053941277240696884),(511,1135039063399309484),(513,544968543952085028),(514,62129655504975),(515,8523287544602980450359),(517,21103766325435267874738477549570097158),(521,123159329726664),(522,490946789235949621),(523,123158724870236),(524,1135030263614251062),(525,1040445327000658083),(528,1144052852139499615),(529,8855491107653075984456),(531,572019281996030043),(533,69825498374175),(535,8389451853),(537,265743167897444377),(539,12396644407632502292552),(540,12396716465226540220488),(541,6577119251),(542,76775275867520120086290486),(548,819754098429468729),(549,1121523315305283753),(556,14647012062340782800900),(560,1148544913539260591),(567,16712007833),(569,8781695141206379839646),(575,1035941175671111782),(580,495452590437032015),(595,1947341606001797778061369811271684),(597,117572721930475793989894150),(616,21104030009141027007087100420042047492),(631,7315275813),(643,884741),(645,927841590474686518),(648,1080992561953103956),(654,20770729053268071102268319071845089284),(656,68725584338964),(658,136902687924377),(663,68727060734029),(664,102266125508775),(665,90069069184355891866329122),(684,1053955574180593770),(685,68727060471853),(689,68726054035529),(692,1058473471284469929),(693,38387195238942857802940422),(694,131957302050973),(695,138554573168797),(702,62129319632943),(705,1080992568865448047),(706,68725584339004),(707,62129319616557),(712,569483248557709473859642834972),(724,9408879909722786128030),(725,113261980065950),(726,126455917600820),(728,7600900822769125843102),(731,69826572410959),(739,752135226389880882),(746,528130862587728608763308392004059899494404),(762,140203236188214),(779,14351864145614343290884),(780,103366643761215),(781,14499438098204019703812),(782,8523669551),(783,14647012050793696116740),(784,14794631044877875544068),(785,15089787958356128956422),(787,215506963595273),(788,3252489),(789,3318025),(790,508967238280912973),(791,1327188),(792,14610163604140780027908),(793,50033483948105),(794,14942204997467551956996),(795,13422329873),(796,130857387548838),(797,98967321247761),(798,14610172612439680614406),(799,6577152035),(800,128658295971895),(801,23575750731575332442406918),(802,3252501),(805,151098332143503642042877495923767377002502),(806,69822948220969),(807,3219739),(810,6174711875),(812,1080992568463392864),(813,3219755),(814,1541591888941272553707278082113540),(816,3252519),(818,3219787),(819,3219805),(823,12080996517),(824,3285297),(830,3318091),(832,193137688850243785514731831302),(834,1327109),(835,1139513522209980564),(836,2190737947072354134568794595860508),(837,138554573062228),(839,3187015),(841,3252551),(842,434211),(843,3187019),(844,1327121),(846,117270416697590948431003652),(851,1248973776296091386660318682958286283830509572),(852,831929559901820997195992203296),(853,1327194),(854,1085496718383702182),(855,139100435644470),(856,12483575866),(859,2515296122368746694291070814126084),(861,13540207406371123019780),(862,69826572066863),(865,7181082669),(866,8389492833),(867,8486331036854419472534),(868,927851486079336520),(869,8301890620464873996441),(870,139100771770522),(871,1148547113166889161),(872,76775423657685629755785274),(873,136352864600133),(875,1148540513278083126),(877,1035932928931324066),(879,1139515171880214698),(881,1148548761762881719),(883,2576143350272859703850055873200134),(884,306275564543836180),(886,544964694721716244),(888,1144027566728003710),(890,9372026982012914884704),(892,102816686727321),(893,579387977797812130688010534940),(894,72845197051658138817970329),(896,12550856857),(898,8892402629997260054577),(900,16912760956),(902,68726725238869),(903,1148544913472151727),(905,12215140406),(907,8389484580),(909,130857655943341),(911,1121523314298650777),(913,828761848514101400),(915,8389402701),(917,14646948997100780822546),(919,12282224793),(921,123156174970973),(923,69825901322319),(925,13423149193),(927,8560194570494699405465),(929,9371981917425580884038),(931,131957099831405),(933,7248633924),(935,1144052859521712196),(937,8560329686730864517286),(939,1135020367473262716),(941,927840490963058740),(943,842274297670394025),(945,15033409629),(947,1080966173539803194),(949,837768498012176421),(951,113261375897690),(953,102266796671027),(955,68726658179157),(959,104465886994601),(961,9372081028507381432372),(963,127007083274406),(965,927837192025522216),(967,8634085131779922862176),(981,6715371509697263091765),(1070,1044962120431902883),(1071,14462598659850004201478),(1072,1139541563380416668),(1073,123158724870213),(1074,69826370822199),(1075,104466155479194),(1076,68727060783189),(1077,12147990681),(1078,12629004750034642023317240070635831300),(1079,62129588314185),(1080,499930348655099951),(1081,14499483139698522718212),(1082,9372081028507381448758),(1083,1117005968963780728),(1084,8855473085561676226654),(1085,9999974485),(1086,8264952076524132671509),(1087,876594),(1088,1769969080590188548),(1089,62129789820970),(1090,563012083211132976),(1091,7248601124),(1092,53881774612516),(1093,382836208453361689),(1094,127006345191593),(1095,30789547139077),(1096,12684869787),(1097,69826572116015),(1098,68725181423645),(1099,6912770084),(1100,843781),(1101,1884165),(1102,68725987041340),(1103,69826572509246),(1104,508960089911664648),(1105,1040432131384615062),(1106,98959805005829),(1107,104465887043734),(1108,69825498669118),(1109,140200283381914),(1110,100063678734341),(1111,14966317118),(1112,696325),(1113,109958746873863),(1114,5),(1115,314474553079723567647203311620),(1117,104466155511962),(1118,68727060881444),(1119,91882531750321765860360232),(1120,8523472958),(1121,1040453574210429078),(1122,8523489359),(1123,103915929772194),(1124,463901551501918253),(1125,69825901084719),(1126,130857454854345),(1127,1071984270166646953),(1128,102816686727318),(1129,69826572509222),(1130,6912786470),(1131,8855446071660761366586),(1133,140200014946454),(1134,572019281593229374),(1135,69825901346895),(1136,69826572509278),(1137,8389533788),(1138,508960090515644448),(1139,562984042241630234),(1140,102816686710948),(1141,7010609525906390458528),(1142,68725986730013),(1143,4685981961960171184183),(1144,8389533756),(1145,71939646596686239668559922),(1146,128651249950725),(1147,1040432681274597526),(1148,70124486750212318741995656),(1149,16040058974),(1152,1013420429359358105),(1153,16040058942),(1154,828762948092846233),(1155,846777897163481251),(1156,138554573062240),(1157,1148547113099706558),(1158,269893900405549592242462785540),(1159,139100570427540),(1160,69826572148783),(1161,104465886945446),(1162,8892375605648972603550),(1163,8560329682332281020552),(1164,1148544912465576102),(1165,59380205264969),(1166,68727060914268),(1168,8389484636),(1169,68726725288021),(1170,50583239565337),(1171,14315015698961427202052),(1172,1135035763991068765),(1173,7584202769),(1174,6577102867),(1175,94569275646117),(1176,7584178244),(1177,8389484604),(1178,139100570427556),(1179,9999917124),(1180,56629546901545),(1181,139100368961684),(1182,128658296840300),(1183,68726658179163),(1184,69826169856038),(1185,860290895471526044),(1186,508967238280945737),(1187,7248633892),(1188,69826572542046),(1189,1044962120432017571),(1190,1071983718196240547),(1191,117270416530940167951876100),(1192,12818833502),(1193,6174711881),(1194,15905603620),(1195,252230719546662932),(1196,270246767524913172),(1197,12684599388),(1198,6577119285),(1199,123707340300424),(1200,46733808017433),(1201,59378191736873),(1202,508960090515800137),(1203,495452590436704297),(1204,60480052191273),(1205,3136198723250170396697),(1206,136904768561336),(1207,59380540547113),(1208,105011884073051),(1209,136904768684215),(1211,68725651234869),(1212,6936818014670608367707),(1213,62129588420644),(1214,69825297080375),(1215,69826169856094),(1216,562999986905235482),(1217,7584178212),(1218,4464440851153048338457),(1219,127005875314838),(1220,843826),(1221,1071983718196175011),(1222,508960089911664710),(1223,104465886945319),(1224,68726657818665),(1225,563012082741190729),(1226,97314363261008),(1227,131403384914083),(1228,68725987065885),(1229,112162334146713),(1230,62128984006692),(1231,7248601156),(1232,270248416993779748),(1233,459413345372913704),(1234,1144037459111157853),(1235,15705358435),(1236,9298239977124264730678),(1237,8523096095),(1238,1040435979809480854),(1239,571990141984759834),(1240,1040435979809628329),(1241,68727060832341),(1242,465521072037501322492722258073),(1243,130857655681133),(1244,1148549312122437783),(1245,4464440851152175808532),(1246,7382818854),(1247,138546049196116),(1248,131949784834132),(1250,136902688047273),(1251,30789882683399),(1252,94015828377707),(1253,68727060832347),(1254,1058450378654703779),(1255,69826371133531),(1256,68726725288027),(1257,819747501359702073),(1258,53880298070055),(1259,1135043461243666541),(1260,130857454854215),(1261,855787295844130979),(1262,1148547112495603902),(1263,70125667467947571359842456),(1264,1058450378654703791),(1265,8560293671679284551816),(1266,6912663605),(1267,1076489519061254295),(1268,123153826037844),(1269,188181697009966716149051817988),(1270,122060286779415),(1271,130857387499689),(1272,68727060914236),(1273,68724644552745),(1274,88517196349520),(1275,279255616248537126),(1276,819754099503210553),(1277,5704851476),(1278,127006949236919),(1279,68727060521005),(1280,113262516953269),(1281,15435849812),(1282,6174711885),(1283,6510256205),(1284,9777116656828877504516),(1285,188180185373013794954013704196),(1286,6577152053),(1287,6510329873),(1288,53332622811168),(1289,21103076649220553042591711637287256068),(1290,1008921229187940551),(1291,572019282264465499),(1292,571989592027619350),(1293,53332421550100),(1294,436899197338689561),(1295,8560329682882506596518),(1296,727939572774482331711354249224),(1297,270246767524782099),(1298,104465954168985),(1299,62129588052009),(1300,103366643867802),(1301,12282282143),(1302,8892371083904719020190),(1303,53332421550153),(1304,252231819058339862),(1305,572019281995718711),(1306,8892371076208338976904),(1307,127006345191574),(1308,118780540864369113610452996),(1309,8855473106448706035808),(1310,572019282264154167),(1311,1085496718383702214),(1312,6107603021),(1313,136904701452441),(1314,68725181472797),(1315,100065961246871),(1316,62129789739085),(1317,68727060840484),(1318,123710024827006),(1319,382838407678042141),(1320,59379332751396),(1321,69825498677327),(1322,3579082712253777256456),(1323,50583239565331),(1324,1081701851094536381957766235719026983231864836),(1325,132043682994921191422674445203847115751428),(1326,571987942156083236),(1327,136355146301539),(1328,102816485245081),(1329,1135033556780425301),(1330,60452932317558084085530676),(1331,68725986779165),(1332,12752183449),(1333,130857387499686),(1334,132507124949193),(1335,9298194909239335002148),(1336,46734143701000),(1337,69826572542014),(1338,9372026982009962094644),(1339,8855473082259450224692),(1340,128654940856372),(1341,69826169856062),(1342,8389042221),(1343,68727060521013),(1344,283757564930498568),(1345,102815747006615),(1346,1416267477408586064645015188729272055726391300),(1347,20771398409923192490702219710784651268),(1348,3800308533151081603113),(1349,1080990362929848404),(1350,91882531741305218944827432),(1351,1468216364308684869),(1352,756666866986549301),(1353,1008919577906888800),(1354,8389091373),(1355,68727060832333),(1356,2576175533993503016814243766910980),(1357,68726389317673),(1358,1135039063197188164),(1359,118479416146543790858043398),(1360,729636472055308313),(1361,2292152470062705267505270049783812),(1362,6510313489),(1363,900763910636969992),(1364,445889352217042980),(1365,7181205540),(1366,563012083210625065),(1367,20771479586608467004649132729946914820),(1368,68725986992188),(1370,8855364992571938938989),(1371,1724175665335251888982071854546948),(1372,1135039063197188132),(1373,571987942693027871),(1374,3136275286093304504340),(1375,8855491096660711178348),(1377,1751954682080706564),(1378,72846340961471986796920994),(1379,103366375415972),(1380,59380205002793),(1381,9371765743541136859193),(1382,59929558425650),(1383,132506923622601),(1384,28110661563311823107014692),(1385,112162468438180),(1386,54431530131476),(1387,46732599926804),(1388,68725651447858),(1389,68725584339012),(1390,495454789795504169),(1391,571987942693027887),(1392,76171182126845787448344700),(1393,60480321019942),(1394,1080992561818779716),(1395,68726724976693),(1396,69826572460111),(1397,4464494904794943995929),(1398,628949711139082007739427618984),(1399,1080995314088116392),(1400,104466155479210),(1401,9372026955617991974970),(1402,1144052859522515070),(1403,139100973129898),(1404,140204645810338),(1405,89068965470303),(1406,188185324230183448801647394820),(1407,1062978717293699247),(1408,138554573144173),(1409,21103583714416332946942206356913963012),(1410,1144028117624897718),(1411,103366375415956),(1412,112162334122132),(1413,9372026955621683494996),(1414,9371954898027645567102),(1415,4464575970687882510377),(1416,1135006073419169829),(1417,9297996782744386895935),(1418,837769594772553791),(1419,50583239565341),(1420,8486340043501166444638),(1421,8855274894737781014583),(1422,1135030263882686522),(1423,1117002666804420677),(1424,1135039062929571942),(1425,5704810525),(1426,72544183090872744565268586),(1427,8855274923878597517424),(1428,1040435979876753583),(1429,127008559980710),(1430,89068965601374),(1431,1080992568865448030),(1432,98967321477157),(1433,819721658272522281),(1434,138554169589859),(1435,1008906380478488630),(1437,855775199538364470),(1438,1008916276083138632),(1439,1080992568865447998),(1440,6863008542919232012345),(1441,427872753006354440),(1442,810731503931039785),(1443,562984042241630250),(1444,819754096348790841),(1445,7379517383580169338937),(1446,1135039062526607418),(1447,927842690590482582),(1448,104465887043750),(1449,973055026833179184425720741892),(1450,68726054101069),(1451,66524010586129),(1452,6913015815),(1453,6577430605),(1454,69825900961833),(1455,905332938790838430),(1456,436899746759024669),(1457,831929559901807478700528697376),(1458,14315177848892333588552),(1459,104465887043623),(1460,382843355279024165),(1461,8389410861),(1462,9372081028507381792864),(1463,9298194910891220017246),(1464,8389484597),(1465,563009333626314789),(1466,1080992568865972351),(1467,126456052408487),(1468,6862999526923884249145),(1469,25692219556204164505796614),(1470,7010609525906256240800),(1471,846776247090700436),(1472,140203706269879),(1473,59380809244745),(1474,139651399532613),(1475,53332018634781),(1476,9372081028500267327591),(1477,1035932929870848162),(1478,1080992565509857332),(1479,1144024264971354197),(1480,828761845627846741),(1481,10403119253),(1482,9334894773939731079241),(1483,6044420523312590522178867751460883),(1484,139100503318676),(1485,9372081028507381481530),(1486,508967238280519721),(1487,3136194219650543026201),(1488,9298240003514221715480),(1489,495455339820146730),(1490,72544183288993740881756202),(1491,855787295844212911),(1492,76775644550206612616945737),(1493,138554571980884),(1494,1053937981793280162),(1495,8855256909476933795897),(1496,819750801170038951),(1497,6912696375),(1498,131957099831388),(1499,544964694386090003)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2467024,get4 s2467024 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2467024 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x254a059c6031051 0x159e4098273831a 0x1142388c21106f1 0xeb41ce477b815a) (w 0x22e623288c290b7 0x248c2ef8a53150d 0x17bc21583431332 0x1a14010862f0e66)) (q (w 0x1cce267800b0d32 0x1d6a461c49112a5 0x1bc246cc5d100b2 0x12c4307800d165a) (w 0x2c018800908c6 0x28bc3b748fd8bfe 0x11ac364800b0c5e 0x119e47e84671526))) (q (q (w 0xf3247ec8db0e25 0x321e6c4470a46 0x1e1c23f83cd11c2 0x119423184b1149a) (w 0xc40158009039a 0x2b6c3ab402b8016 0x18bc306876f072a 0xae01586c90016)) (q (w 0x2a4c0058a2f0c5d 0x2f21e6c76f0056 0xf34364800902ae 0x242368252817b) (w 0x1d6c06b8af884a7 0x94c19b862f143a 0x1dbc0158a930016 0x1d6a129c3cd0d92)))) (q (q (q (w 0x464584862f143a 0x2c19b815d00be 0x2f43b7802b1526 0x35c46c40bd84a6) (w 0x94e0058aa08233 0xf36529864309a9 0x236625a848b11da 0x1c2430582910019)) (q (w 0x96455d825311b2 0xce4117800f0a16 0x8425a88a90bd6 0x2a4c05e86f10016) (w 0x45c2f242538056 0x1d6c12986aa8523 0xda400742538016 0x2a4c05e86f10016))) (q (q (w 0xae4389800f8056 0x21dc005875b04a6 0x1ccc285425388ce 0x1bc406b8757001e) (w 0x94c0158a93017a 0x2f43788afb0016 0x3e005802b1526 0xae00584df0231)) (q (w 0xe3c279886d0bc1 0x12442908b55089e 0x1a1401081790c5e 0x3c3c58a9b0d32) (w 0x1dbc01587570ba2 0x163a05ec00b09be 0x2354207837b0d76 0x259c13282630286))))) (q (q (q (q (w 0x23f426f82bb032e 0x2f438b8897117a 0x1e2c34280210012 0x1643ad85e7001e) (w 0x137c01587570ba2 0xae005846710ee 0x141202cc3490561 0x2f646f8589081a)) (q (w 0x162c31e84bf0d55 0x4662f685ef1182 0x1bc400586990042 0x2f431e41438056) (w 0x142c0cb8343068a 0x1a640108339055e 0x1bc4007878b0016 0x1a6401081190056))) (q (q (w 0x46601586f10016 0x1e2c005864d0d61 0x1c4a129c75b001e 0x18f41a2805980b2) (w 0x240e685890b16 0x94c0a186990042 0xac378800b0232 0xd1c0cb80bc86d3)) (q (w 0x2492207c67f0c7a 0x5f419b86310946 0x88438981c505a2 0x4cc20781950686) (w 0xbac0a183690bd6 0x1d6c160889504a6 0x8400481cd0232 0xac37886990d0a)))) (q (q (q (w 0x119c43b800f0f16 0x1bc208cc00b0c5e 0x3c3c5802b16ba 0x240e680588287) (w 0x126c260417d8016 0x2642908451032b 0x188c151861f0d66 0x259c05e85cf09d2)) (q (w 0x50c0be82bb032e 0x842f481330326 0xac37886990d0a 0x119c43b800f0f16) (w 0x2f608c800b0c5e 0x187c04c85210d55 0x173c27584e90546 0x50e31786850042))) (q (q (w 0x11641c081030d55 0x1a6434280210ba2 0x140c2f5858b11be 0x1bc4005843b032e) (w 0x50c007878b0056 0x65c15d82eb0232 0x3c3c580bd0016 0x73402c846710ee)) (q (w 0x65205ec00b0012 0x188c22786b30922 0x116414e813106f6 0x65c58782a50b9e) (w 0x23042c5817d0576 0x8405e85ed0bde 0xac37886990d0a 0x119c43b800f0f16)))))) (q (q (q (q (q (w 0x2f608c800b0c5e 0x94c17b85ab0e25 0x21dc00580bd0d62 0x1bc4007878b08ce) (w 0x96c4c4402b8056 0xac38480d70eb6 0x273c3b740bd8016 0x262412c8b3a8207)) (q (w 0x1d6c00481cd0672 0x2c015870901ae 0x46454480588233 0x1d6c1608009039a) (w 0x21dc007878b01ae 0x1c2405e86b108ce 0x113a015c00b0056 0xe2c23f40bd827a))) (q (q (w 0x50e2b881198056 0x9fc08582070451 0x40c549417d8506 0xe2a081c1430c1a) (w 0xac23f85ed0ae2 0x1d6c15787128327 0x64c19c864d067a 0x3c3c5800b0d62)) (q (w 0x43c0bf8afc832b 0x248438b84e10ac6 0x2b1428b86c91266 0x1a6434285590b5e) (w 0x11fc007878b0062 0x2c15782eb0056 0xf8c57e41978eb6 0x238c2ee85bb021e)))) (q (q (q (w 0xbac34c8685156a 0x65c2c9800d155a 0x2c2f381950672 0x3c3c5802b08fe) (w 0x40c3ab81190ae2 0x2c25e86aa8233 0x46608c8192832f 0x18bc44a852f10e5)) (q (w 0x342ad819710be 0x1641c583430b26 0x50c2f685eb0266 0x1a140108009039a) (w 0xac23f800b0d32 0x4640ca81030eae 0x862a785da8013 0x1662a883130bb9))) (q (q (w 0x46400489910ab1 0x40c3ab800f0f16 0x11fc2cb838a8013 0x40e00486f10056) (w 0x3451380d70eb5 0x1bc41b585590206 0xac23f81cd0012 0x3c3c5800b0062)) (q (w 0x2484248862e801b 0xdac2ac800d0eae 0xc4015847f039a 0x24378800b0ede) (w 0x2e24389648013 0x1b7a006c9e304ad 0x25943ec400f9286 0x3e194800e81af))))) (q (q (q (q (w 0x22081c3950f29 0x8bc2f7411986c6 0x1dc39041438bd6 0x15020c9c025004e) (w 0x5b40db41958a62 0x7362cb8a6c832f 0x1eda110c2cd1449 0x94e41f87e512d2)) (q (w 0x2214ec2090439 0x20ba157c59b0b32 0x1ab2168c8210922 0x14ea17bc1ad0a32) (w 0x164c2b285cd07da 0xd8e2ed8858866f 0x1e403e807b0011 0x146412a81d480f3))) (q (q (w 0x209c4c1882880f7 0x7562ba884e80fb 0xda619882d7051d 0xb5c1468187057d) (w 0x15b405d42bf8662 0x182c15f82d7121e 0x1f9415e87a08177 0xdee0c38078857f)) (q (w 0xe0619882d7051a 0xe2e3d382bd0fd5 0xa3c05d80b902e5 0x2205dc2d70662) (w 0x168c0044173869a 0xd3417e43ed8b42 0x119e2b38802881f 0x11fe41485211035)))) (q (q (q (w 0xdaa260c4b51029 0x62a0cac59f032a 0x265c287450b842a 0x131c0aa41b18362) (w 0xd641ab802a82ab 0x153e27485d08057 0x15463ef897d0fe5 0xcfe2c5833f0bd9)) (q (w 0x5722acc1eb0605 0x7c4421411b8236 0x7c625d8aae82bb 0x222b3c259173d) (w 0x254c405456d8996 0x203c1d988068b17 0x12d4233458f9016 0x165c4b2858a8b2f))) (q (q (w 0x166e4e5880e8b2f 0x23422d5c487105d 0xfcc1ec45af859e 0x18e21ecc53d0a82) (w 0x107c29f45e18b42 0x13940cf441f8a7a 0x43c55b462f89be 0x15c2798bb7050e)) (q (w 0x155c22980af0586 0x26405b4057815e 0xa3a04cc0db01ba 0x34205bc0b9059a) (w 0x3412b84630102 0x13540a584d2801b 0x34608187968103 0xd243de80c70f59))))))) (q (q (q (q (q (q (w 0x2e9c10e40c786aa 0x40c10482fc8207 0x28943c6410386f2 0xb0c30980c70297) (w 0x31e3d482b313f2 0x7ba104c5490f69 0x95e59482a90366 0xacc3d482c30295)) (q (w 0xc020a5c9f90692 0x177c23e830701de 0x3f41aa8a688603 0x1e344fc814b0f5a) (w 0x31e06387a90586 0x19f403884bf07b9 0x52e20481df0cd2 0x1a1c1818113001d))) (q (q (w 0x2c54410400f8652 0x1026260881287bb 0x20d2260c5ab1041 0x7b22d5c8330a8a) (w 0x7b622d84cb0be6 0x16962d285a70011 0x79e03c81e707b1 0xbf231ccba10f4d)) (q (w 0x1e7a326c3051122 0x2a33ec7b51116 0x218c229400b896a 0x1e6c33fc0af102a) (w 0x184448446858f92 0x165a34cc6090c1e 0x202a2cbc4cf031a 0x133c23385970b36)))) (q (q (q (w 0x119c4df881a88cf 0x119c5c7882088cf 0x133c30485ff031a 0xb8c22544678d32) (w 0x112e50e881a85c7 0x206c3d08a1d1051 0x166e243858a8b2f 0xb9c4e2881b1052)) (q (w 0x252c03c42e78b2e 0x1c7c2334597875a 0x1b42c6446785ca 0xb9c41a406d80d6) (w 0x184457642e78c22 0xb9430480cd11a2 0xb9e23382e704d6 0x28943638367120d))) (q (q (w 0x1f3c29280cd01aa 0xb9423385ff05ce 0xb9e5308b1a85cb 0x3e20ddc16d0375) (w 0x25418e8303081e 0x25f4579886b05ce 0x18444288835096a 0x1f94233883f0c12)) (q (w 0x214c3e7802d05ca 0x1f92016c4750bfe 0x119c41f82e513ca 0x162a016c829005a) (w 0x20a440d88510922 0x2e62016c609005a 0x21c42f842e58172 0x1c6c0ca42e78686))))) (q (q (q (q (w 0x95c2c18ba4832b 0x150c0ee82590fca 0x273403c420f841e 0xc8c2f2820f04af) (w 0x17f4429834915ee 0x96c3fc82590fca 0x20a425a847c841f 0x20d4429820f090a)) (q (w 0x1b34077860d0bfa 0x96c12c87f90fca 0x243c242887a841f 0xd9e40d820f0f9e) (w 0x5d42e789550bc9 0x1f3c1988367051a 0x1684239420f841e 0x11c426e43678012))) (q (q (w 0x15a41b3446782b6 0x21645c485ec86cf 0x11ce531881688e3 0x1e8223ac4b51049) (w 0x10840ae4525805a 0x10fc1d483c482bb 0xea42368462887f 0x6562cf81948ad3)) (q (w 0x1fa2c5c2970be9 0x4c436407f827e 0x20e421a88508be3 0x1aae2b98ba28beb) (w 0x1ab612f80a90505 0x2aac35b82070829 0x1056160896309f2 0x2adc2e782071591)))) (q (q (q (w 0xb043768283050e 0x27604e85208d63 0x1ace25d89ab09a9 0x2c0a35bc9cb0ff1) (w 0x12943bd46bb885e 0x131c06588b88d8f 0xfc28d885a8d93 0x1c3216fc46b05be)) (q (w 0x2942376c7ef0ece 0x562378c55702fe 0x25142e184050446 0x2d6c5024709886a) (w 0x2bcc30487fc8e27 0x254c3f6471b8c1e 0x17fc38d87f48e3f 0x1a6424387f08e37))) (q (q (w 0x1fbc34cc9530fde 0xb8c01f47338fda 0x11ac1d68611001a 0x183c38d8733001b) (w 0x1fb201fc46f052e 0x1c6c01f851b0d32 0x146c4b9403f8fde 0x1ccc34cc46b05c7)) (q (w 0xfe38d803f0fae 0x1e4a38dc4f115a1 0xaf45a087c102ae 0xa5c01f87fb0572) (w 0x173430984128e67 0x2aea209c51904aa 0x13e23abc2b904b2 0x26ac0a8417b82f6)))))) (q (q (q (q (q (w 0x1d6e3a982a882a3 0x122646f85890911 0x249c0de818309f5 0x23440c888668b13) (w 0x44608882c90692 0x8823b7c5490f3d 0x2804110478b86aa 0xd441a980088f1b)) (q (w 0x216e2a48808900f 0x20ca436c5491031 0xb5406a48778a92 0x15242af86fa9123) (w 0x217642e8078912f 0x1e203dc18700f5 0x23461d780cf122a 0x20f204ec4910139))) (q (q (w 0x230c436483d8a92 0x165a436c5d7049e 0x216c3a385978a2e 0x1e440389ac91b3) (w 0x166415780cf11bf 0x6044c248fd8e8e 0x1dbc0c782d313ae 0x1cbc51582ab0412)) (q (w 0xfd446c85d7130e 0x253403c42d3914e 0x225a47fc8fd07eb 0x131c00449078286) (w 0x27f447f49098986 0x245406782d2922b 0x416082889685a7 0x17bc06d83e51686)))) (q (q (q (w 0xd44dd83bd1182 0x14643b789d70412 0x234406682b30a2a 0xac4154821b017e) (w 0x175c16982d50012 0xebc1d088d90e8e 0x412169c91511fe 0x36c54083e5118a)) (q (w 0x82401a89bb077a 0x145428c876f13ae 0x2fc46880cd0566 0x2415882a90436) (w 0x23643a385d705aa 0x245447f83af0742 0x1c141de410585a6 0x1dba0e4c0350392))) (q (q (w 0x1d1c2a181c90e5e 0xac40c782ab0566 0xe8447e88d9019e 0xac40d682090a12) (w 0x23fc48a8105019e 0xa5c23086d6820b 0x2454082839b0bf2 0x216a082c8fd0bae)) (q (w 0x10ac48341c990da 0x122c4cc8a530aba 0x175c082839f096a 0xe6a082c5d7049e) (w 0x1d1c2eb81050c06 0x4143098876820b 0x184c3a341058e8e 0x93e082883c8413))))) (q (q (q (q (w 0x1d1a169c4c90ad9 0x3cc26b439f8c06 0x1a845b140f39332 0x12ec35d81590942) (w 0x3ce30e80c301e6 0x1aec25081070bbd 0x157c3bc80f31356 0x15743a385b30a92)) (q (w 0x93c06183b111ea 0x21dc2eb839f0736 0x4144d38b590412 0x241403c40f3849e) (w 0x722127c2cf0413 0x8b427f40f381e6 0x1c343e341c98a06 0x8b63e785530f8a))) (q (q (w 0xe6e3cc80af1025 0x212a1cfc25910fd 0x17821e7c851079e 0x2e5a152c2a5031e) (w 0x53a05ac0b50002 0xe5440d414f886a 0x20ec37a886488c3 0x21940e745038fbe)) (q (w 0x2e2442141cf8e86 0x14564d288e28a13 0x210c42885731095 0x15cc2ff88448adb) (w 0x213236bc51b0b06 0x146c2c186d70bfe 0x1c162ff88528daf 0x1b5e28d85830dae)))) (q (q (q (w 0x2082193c3271089 0x1b5c408885310de 0x202c230874a8e5f 0x2c0436b872f0aea) (w 0x124440c44618bfe 0x212c423882711c6 0x209a230c60908c2 0x25b236bc8290aea)) (q (w 0x1c34413472f85b6 0x18244258511020a 0x2b923a3c5830aea 0x108c1ca884709c2) (w 0x1d1c016858305be 0x2bc23f42df8a22 0x14942f382df14ea 0x214216fc5110e8e))) (q (q (w 0xb7e3a382df0c12 0x17fc19344238e0a 0xf02193c2df0846 0x233430482df0bfe) (w 0xb7e19384610ae2 0xbf41ae835b0011 0xd6e28a8858864f 0x183c42986110a29)) (q (w 0x214a1aec60910b2 0x12d441a435b86b6 0x2e440ae43c19052 0x182417f8b6d031a) (w 0xb6e16d872f0a36 0xecc2a98a630bb5 0xb6e30882da8847 0x32659480c90555)))))))) (q (q (q (q (q (q (q (w 0x26740ff8ac30ba9 0x8a60c082c10452 0xf2429c857903bd 0x18c4334861f06fa) (w 0x18fa1e4c4e10c6a 0xb243f5446189ca 0x1c2c3a68459051a 0x1e2438586310ba2)) (q (w 0x1f5419884f702ea 0x11fe27a8821071e 0x5fc3de82d70519 0xcc427b817508fe) (w 0x74223fc35b0faa 0x1d3423f8821125a 0x11fe27a84f70f12 0x1fac13280c10545))) (q (q (w 0x7043ea861f15a6 0x9245648179058a 0x190c31e80710ce6 0x170c20281270446) (w 0xf84524813d09b2 0x1341ed83e7071a 0x1e24385874d08fe 0x13dc0ba84f51076)) (q (w 0x20ba093c85310ae 0x2dec228413d891a 0x7063c4874d1042 0x2082111c2d90519) (w 0xcc411187a70ef6 0x4f40e087d506b6 0x13dc27a8175024e 0x6b450f41279076)))) (q (q (q (w 0x130441d413d8a3e 0x10b425984d28383 0x1fac15d87bc871b 0x113c5c38ab687b7) (w 0x1b6c51243e194ae 0x4b422a43e781aa 0xf7e43983df07d2 0x10b6030805d095d)) (q (w 0x25dc23fc4910ed9 0x6344bb448d8ed2 0x3da257c6110bae 0x161440d406b80d6) (w 0x96c27744c19052 0x1ac0b544ef95ce 0x3dc0958b4711ce 0x2b9c12d80a90ba2))) (q (q (w 0x2d40f08491112a 0x18d432986470cd2 0x96c53e86950c42 0x2b9c1f58013091a) (w 0xa1418685df021a 0x2b9c079852d061a 0x2b0c4a7406b84b6 0x1ac16180a50e8a)) (q (w 0x2684257848d0ba2 0x43457383eb0026 0x96c18682850bbe 0xae430987de80d7) (w 0x1ae277806a814b 0x197205ac6a909a9 0x221c188830f08c2 0x1af412440f78bba))))) (q (q (q (q (w 0x144c4f382ac821b 0x37416c875082d7 0xa1606789e683c3 0xc362ed847f0ed1) (w 0xc342a986130ef9 0x11fe1ca83be861b 0x1db2246c30d0f09 0x1dc4257caa50916)) (q (w 0x123428ac78509df 0x14963c08609091b 0x18da29ccb570f01 0x2a922c1c765072a) (w 0x150c19885e5090a 0x23404785c30c76 0x1dc4305877d037e 0xfc429f45e78c1a))) (q (q (w 0xa441468095095a 0x1d641728331022e 0xaec16087510eba 0x18342f382b3058a) (w 0x18243c042e5837e 0xc3427742e585ca 0xb96172848c861b 0x1e12246c0f30bb5)) (q (w 0x3cc2ee44ef9276 0x13bc1728293060e 0x179e159893489df 0x3743a883310445) (w 0x13bc05180890116 0xacc0f040dd8bce 0xa3405180890116 0x13bc37d8933060e)))) (q (q (q (w 0x11417280dd0f0a 0x124032806700d2 0x15142df40dd808e 0x16cc16f808d011e) (w 0x19c02280650df6 0x78602380690092 0x23c3be82df0b7d 0x152430782e5011a)) (q (w 0x19c02280650df6 0xb9402380690092 0x1df417281e08447 0x14e411187850c0e) (w 0x1bea06ec0dd0eb2 0x3740ba82e50e2e 0x1940338069008a 0x1e120f0c0470092))) (q (q (w 0x1df20f0c1e10c16 0x5d427081e112f6 0x19417286fb01ba 0x1a40248067008a) (w 0x15ec49540dd808e 0x88e25a8b2e83c3 0x1df4172c6030f11 0x14e61988ac689df)) (q (w 0x2a9a2c1c5830ed1 0x144c46783a10a3e 0x23c2bd8775035a 0x15c406e87550112) (w 0x5dc30687848113 0x14522dfc6130efa 0x1db228ac5bf0c16 0x17f43c485bf896a)))))) (q (q (q (q (q (w 0x24aa2f3c785141e 0xe043ac40898112 0x1e24044875d0572 0x1df418687850bfa) (w 0xc3606e87550a2a 0x179a1c0c37b0239 0x18143b844af895e 0x2243be4515895e)) (q (w 0x1e2425787710c26 0xb8437e40898a2a 0x1df40f08788895f 0x135a0f0c60b0bfa) (w 0x180c3b887890b7e 0x1e140bb877d0c26 0x22e045808f03c2 0x1dd20bbc255095d))) (q (q (w 0x3743aa808b0f0e 0x2ddc29e408b8b06 0x15c4045808909fa 0x69c03c41e19256) (w 0x22c06e8755095f 0x15143bc81e10eea 0x23404785c30a86 0x22c0d38030811b)) (q (w 0x3743aa8519147e 0xbf2047c08d0efa 0x22c047808916ee 0x784190811e83c3) (w 0x26f42b8808916ee 0x22c0c7808f0b22 0x1940338069008a 0x2dfa0f0c0470092)))) (q (q (q (w 0xc843ac83030226 0x2e2c14f821704b2 0x3743aa81e10672 0x2ddc046877d0eba) (w 0x16444de85710112 0xc34045818f011e 0x1940338069008a 0xb92047c0470092)) (q (w 0x1d74047876102c2 0xc34045818f0112 0x13ba044c08d0efa 0x12bc3ba408d811a) (w 0x22437d808d1282 0x1940338069008a 0x1d540c780470092 0x116292808b01ba))) (q (q (w 0x1140088a090075 0x11e2518a048023 0x7640ed81a7118d 0x1960f580788093) (w 0x1fbc3fe85850fe1 0x26c4165875280cf 0x193c1ef4069835a 0x24841eb4089808a)) (q (w 0x40422a848106fa 0x1994044804b0216 0x1614103849110be 0x11425e84bf0e1a) (w 0x9c01488d48113 0x1c5411087208117 0x23e3078740811b 0x37605180d90e29))))) (q (q (q (q (w 0x23616282bb0119 0x146c52182e30019 0x1844459873483c3 0x16cc045873903c2) (w 0x126c4a9408f811e 0x1ca43a4872d042f 0x184439a808f08d6 0x17ec3a4408f8c12)) (q (w 0x1cc424384910e6a 0xb8e1d6885c8597 0x29c439442e58a3e 0x1ce4011802905ca) (w 0x64a014c72d0116 0x22c39c82c10b16 0xa438c808f0e8a 0x1cb416589528327))) (q (q (w 0x1e406785a8861b 0xc8626288b90e1e 0x23c3a283550119 0xf7e49d8748811b) (w 0x1cc4367873d127e 0x22c39c83210e6a 0x1d044e583de895f 0x114405184af0a2e)) (q (w 0x71c0ba82cb0e62 0xc3439483210e6a 0x234396808b0e72 0x1c6401181930e3a) (w 0x1d22046c0270052 0x98439286870bb6 0x114415184f30146 0x940e38175089e)))) (q (q (q (w 0x1c7416580270046 0x23439082bb0326 0x23c3a280290e32 0x298406e408d8e5a) (w 0xc7401180250526 0x1dc38e81750e4a 0x2343a68025054e 0x960118027038e)) (q (w 0x1614183887b0529 0x1d24398872d0922 0x71c0ba82c90a72 0x943908023004e) (w 0x8c4e3871c8047 0x1c54448871c8047 0xaec16282c10e42 0x1d1404587390046))) (q (q (w 0xa438c4023811e 0x3cc4e840238046 0x1ebc50d87b0804b 0x1ecc30687ba804f) (w 0x1ec43d780270a42 0x1b6404e87b0804f 0x34c02280230f5e 0x55c013402982ae)) (q (w 0xa43dd890f0146 0x1f72013c15705b2 0x18343f487db10d2 0x9c15d86130fca) (w 0x1de051890e8053 0x34c04e84510fd2 0x1f7c24386e105b2 0x9c15d87db0052))))))) (q (q (q (q (q (q (w 0xaec3ee80450046 0x18343ef4027804e 0x28c3ed8a1b0053 0x22e16c87dd121e) (w 0x1b84069809d0fb9 0x1fa402280230fb6 0x26541bc408b8116 0x4a2046c3390bd2)) (q (w 0x23e17a82fb0202 0x376410886910a5 0x204a080c82f10b2 0xf32094c45112f2) (w 0x64e01181431332 0x71e198886b0521 0xa8e2e885df1669 0x3e2118c2310539))) (q (q (w 0x144c294429d82a6 0x3842b482cb884a 0xea40cb83c5078e 0xde2186c46d0106) (w 0xc8657782418482 0x24bc04a85130a7e 0xcc40ab82d9075a 0x11b429483c4878f)) (q (w 0x2cbc25a807c879b 0x8ec1e683a10e86 0xf360ba81570ba6 0x20c441986f515b9) (w 0xf1c11d83cd0f66 0xfdc1fd83f1061a 0xa3405c84ad00c2 0xb642e985e5121e)))) (q (q (q (w 0x55c2fe83310116 0xeb419085128477 0xff41fc830d127a 0xa3410a899b125e) (w 0x17f419885d3121e 0xb642f181c70a86 0x2c14388430d82ae 0xc3411d43218106)) (q (w 0x90c2b881ce8477 0x6ec03c816f0dbe 0xe841d6836f06ee 0x22c266800908c6) (w 0x54c0ab85fd08da 0x243c06f8331051a 0x278a0ddc23b05b2 0xea42b481970596))) (q (q (w 0x38c06f81bb0106 0xb642e9890f051a 0x8ec198846d02ae 0x37c14741bb8c16) (w 0x14ca06fc46d08c6 0x17444d782fb03f2 0x192c038809f0cd2 0x286456f8abb0822)) (q (w 0x984432897d067a 0x1eb204fc0450046 0x192a0e7c7f51272 0x27c55d84110002) (w 0x984432897d067a 0x1140118743039e 0x90e1e283a10477 0xb2e1d083ad0475))))) (q (q (q (q (w 0xc36368809f15e9 0xde21b7c9b500c5 0x2bbc2fc43778b96 0xa340c4899a878f) (w 0xc321e6c2d900f2 0x10742128b2b0a82 0x7b429443df899a 0xc0c1ef84c90c06)) (q (w 0x54c07180f9073a 0x57c23680d30ba6 0x2b82071c45b00f2 0x7b40f381418282) (w 0x132426586030be6 0xc0c1ef41e7831a 0xc321efc15f01f2 0x17242e28a6d0a7a))) (q (q (w 0x51420783790c2a 0x174c07181e707be 0x5b40b7815f01a6 0xb2c23140e380f2) (w 0x11b406980cb081e 0xddc2b2836483cf 0x118c070839d0a52 0x34c186823b0742)) (q (w 0x1852165c5d308da 0xc0c16583ad145a 0x17c2e981e701f2 0x79e0b6816f02be) (w 0xeb428989b908c5 0x15a4070839c8597 0xde2070c46d0752 0x2c84070802b078e)))) (q (q (q (w 0x174c16586030a52 0x3ec0a3402b88da 0xac1ac80cb081e 0x5bc030805f03ce) (w 0x169c320402b82da 0x8ec1ab85f9039e 0xeb41d483030012 0x54c06f80f90742)) (q (w 0xa3c0b780e30056 0xb640698079051a 0x6ec045802702ae 0x2c82015c3cd00be) (w 0x2ecc42140619312 0x37e0c685df00ce 0x118c25885eb0e9d 0x29b42b882af0196))) (q (q (w 0x2b3c1e28385039a 0x111406f83ad0a2e 0x14c408f40df88da 0x27c1b1836b0b3e) (w 0x207c1518461159a 0x984183818d0bbe 0x19c1308061075a 0xcb418380d301be)) (q (w 0xac195831d065e 0xae04580270376 0x1ff44218a3310b1 0x14a4121406190a2) (w 0x11b40ab80d307f6 0xac22186050ba6 0x2c3a06fc0270116 0xb4423e826105da)))))) (q (q (q (q (q (w 0x1ef441787ff108a 0x21e416840e190f2 0x137425880e10bbe 0x110c302806101be) (w 0x56c236808b02ae 0x11ca06fc02b0c1a 0x130403382d11466 0x266a033c0610bbe)) (q (w 0x3842588467085a 0x18406f815700ce 0x22c015860d0c0a 0x8ec4f68a1880c3) (w 0x136c30281011736 0x9c0ab80d300c2 0xac306846d0116 0x240f4861880c3))) (q (q (w 0x131c2618b2f0bde 0x94417e40678962 0x17bc0fa833906de 0x37e18e82d9165e) (w 0x23604685e904a5 0x20a441f8b5d0111 0x108c01186ff0f6e 0x37c04685ed0a12)) (q (w 0xbfc03384670852 0xbac0ad81570202 0x184c030831d0c0a 0x226015860d05b2) (w 0x216416882310601 0xd2c0338379105e 0x137425884c30012 0x55c044844302aa)))) (q (q (q (w 0xc74302815b08da 0x183416c861300c2 0xfbc29d40678056 0x17b40048571087e) (w 0x8741bc8339069a 0x4041ff814115fe 0x19c242842d0a52 0x174c030831d0c0a)) (q (w 0x18340ad846d02ae 0x18616c802b0c26 0xc8457789e70481 0x25449783030a26) (w 0xa34435818901f2 0x56c0ab88b900f2 0xeb436482d90c26 0x1e447d898a80cf))) (q (q (w 0x130c00481010962 0x1b2430980670113 0xac030860d075a 0x2261d6808880cf) (w 0x4042ef8a190ff9 0x22e41ba80bf090a 0xcac18e84430112 0x22c0138067060e)) (q (w 0x18436486130c1a 0x1814013c02b08da 0x21943f8402b8056 0x1862f589cf03a6) (w 0x1840e988650fe5 0x147c1b340618bd6 0x211426f812680cf 0x22e58c88448113))))) (q (q (q (q (w 0x1342046c1050bb5 0x249a05fc0450046 0x11443940df808a 0x38e022863081c3) (w 0x18d2027c045009d 0x11431040f9808a 0x8c022807081f7 0x8c022862280e3)) (q (w 0x11401181588203 0x8c022863c820b 0x8c022885e823f 0x5060118616824f) (w 0x186a0a3c0230c3d 0x8c00341538046 0x8c022864a800f 0x5660118a9882ab))) (q (q (w 0x190a0ddc0231545 0x11454241cd8046 0x11425341cf8046 0x1140118a1283a7) (w 0x8c0228a9e83cf 0x1140118a5a843b 0x8c0228a588477 0x90e01188808483)) (q (w 0x3c2128c0451471 0x7ea078c023008a 0x8c04241fb8046 0x1140e84085808a) (w 0x11407341d18046 0x11428e40e78046 0x114011856a84a7 0x8c022840a851b)))) (q (q (q (w 0xabe022890c8547 0xb2e0228023116d 0xb4601180450955 0x1b9a176c0231585) (w 0xc2a180c0450046 0x1a9a185c0450046 0x11457e430d8046 0x1140118b7a8643)) (q (w 0x9a601182688657 0x27aa196c0450ba9 0x11434e432f808a 0xd660228b5286af) (w 0x5f21b1c0450cb9 0x11455b417d808a 0x8c03943658046 0x1142f84073808a))) (q (q (w 0x1140f843678046 0x8c04041f18046 0x6f602281bc8103 0x15e011804500ad) (w 0x52e01180450295 0xdbe02280230d75 0xdd601180450d01 0xdde02280230d61)) (q (w 0x1c221c2c0450829 0x8921cec023008a 0x1622112c023008a 0x11404e43a9808a) (w 0x8c114409d8046 0x8c1e44229808a 0x11450543c5808a 0x8c02283e0878f))))))))) (q (q (q (q (q (q (q (q (w 0x11602280f68793 0xd8a011c02308b1 0xe5444484f5040a 0xf360a080de81ef) (w 0x1f9a003c0070ca5 0xad64fc87b9056a 0x5f20eac1d51091 0xae43f143df8a96)) (q (w 0x74a1f0c8490f9a 0x201c47543ef821e 0x7521fbc083059e 0x1af42de41d585be) (w 0x1f1c36f87f087f3 0x4661b0811887f7 0x15021fec665024d 0xff41eb43ff8b42))) (q (q (w 0x47c330819c87fb 0x20a44c988248817 0x1046314811e881f 0x11ac0f04415806e) (w 0x254c4018825083b 0x63430788290766 0x18241ae882d099e 0x15fc09344239026)) (q (w 0x10b64c887b0884b 0x108e21186111045 0x108a21fc6c51045 0x63447144238bfe) (w 0x257a222c82d0887 0x24dc07644598e76 0x1aaa22dc39508d2 0xb044ab44638a8a)))) (q (q (q (w 0xcc405d85e488cf 0xf042bd847488db 0x154c41a44739476 0x2a405883cc88eb) (w 0x45608a8190879b 0x6e2253c65b024d 0x8dc5d844ab82da 0x6342108964846f)) (q (w 0x2d92210c8390bfe 0xbb427c44ad820a 0x12b646284ac895f 0x183c42886110841) (w 0x90c0934421901e 0x9ce139881e8983 0x572261c143024d 0x11ac308883903c2))) (q (q (w 0x57630784210bfe 0x107421184910755 0x17fc5b6441d8c1e 0x107630785d7083a) (w 0x786235860f03c1 0x175c24d89250c71 0x1084434802c8843 0x108c2eb82db0f06)) (q (w 0xb620e81e10c1e 0x1f620f0c9cb0b35 0x183c0f042db92a6 0xb620e8423005a) (w 0x3d604d80ff01e9 0x115207fc3d70259 0xb2096c0170026 0x1e7a016c6110bfe))))) (q (q (q (q (w 0x820f0c7cd015e 0x123c23d4021893e 0x1c433943d387a6 0x108612c8a30883b) (w 0x12741c2844d06ed 0xb2c3e343778302 0x184c081438594fe 0x56c166831d0692)) (q (w 0x50418980de8207 0x25ac5db828704ba 0x1742143c2c3015e 0x114422982710e36) (w 0x502138c0af0586 0x9c41408a2302ca 0x128c161855b01be 0xe3c0578451094a))) (q (q (w 0x204c05786ef08a6 0xa1a138c4231056 0x128c3778271071e 0x2bc2298451094a) (w 0x9c6211882b1026 0x177c0ac83e5055d 0x5664cc84d30bb6 0x64a143c43d0fb9)) (q (w 0x294c1ba41938d66 0x164c2e642af8d66 0x29c16c879887cb 0x1f1c1b180e7052a) (w 0x28c13e84e509c6 0x246c18382031646 0xe442ee839513f6 0x9f62a981750dde)))) (q (q (q (w 0x59433c8269062d 0x12942e880df01f6 0x114c228838f09e2 0x1bbc16682950146) (w 0x9ac101830702ea 0x9f4401802b008e 0x1742166c4231056 0xe461c784f10046)) (q (w 0xbf2226c4eb028d 0xb344094455822a 0x11ae0858320859b 0xa7a262c9010055) (w 0x1fc2131c07504c6 0xacc37c84c780d6 0xb0c3cc82b90fba 0x1772268c4231056))) (q (q (w 0x1f1a26dc4f704ee 0x12241b744d189a2 0x2d841b744eb89be 0x187424486b3095a) (w 0xbdc3018825105e 0x55c3cc82bd0fba 0x113c27683951006 0x63426886ef0bbe)) (q (w 0x20ac3bb88270bae 0x157c41184231026 0x176c2a988290aba 0x1e62277c5d7031a) (w 0x108c41582bd02ae 0x57c56783e689e3 0x1fc453380df04d2 0x111441487990dde)))))) (q (q (q (q (q (w 0xe3c2ae80f30abe 0xe5440185db09da 0x175c0c68823089e 0xaec3ee88130566) (w 0x108c41587b1058a 0x1f7437c84d109de 0x1ec416282bb0f32 0xacc211882b09de)) (q (w 0x1e6408187dc82bf 0x20ac3d882c50576 0x184c20743e78846 0xf9c0ab805b1006) (w 0x2942207c4d102be 0x20a413ec55304fa 0x1f7427888030c26 0x13440af83e7081e))) (q (q (w 0x12941018320881f 0x154c47188bd0bba 0x20a2222c4df16aa 0x209422284ed8c26) (w 0x1e6415e87dd00b6 0x108c41586ef081e 0x57c1f382eb04d6 0x240440143e789a2)) (q (w 0x154c2ee82cd14a2 0x13443cc86131052 0x19c40142cd82be 0xd8c1a9807d14a2) (w 0x11441284611362 0x238c25184a513fe 0x9ac37785b30aa6 0xb3416284ed0f62)))) (q (q (q (w 0x57c26884231056 0xd5a022c3e70fe2 0x200a033c911020a 0x1e64268802b04fa) (w 0x20ac02287dd057a 0x204c0af84ed0846 0x46c09b8b4e808b 0x4de164880706f2)) (q (w 0x57e2eb89010319 0x57c22880a3160d 0x57e0af895b1026 0x1cec2eb895f0319) (w 0x200c409895302be 0x150c443415f82be 0x209c0b5841f104a 0x28ac38b845f100e))) (q (q (w 0x5d40b782ad0552 0x1e4164811d010e 0x108c41584c5023b 0xd14202830a84fb) (w 0x209c2a38a731292 0xb36306882c855b 0xb3430283b3105d 0x19c20083ca86a7)) (q (w 0xd0459488a71026 0xd5e16486ef0672 0xd5c48884cf0449 0x20bc1668353104a) (w 0x27f41fa43b38c0a 0x1e6401a8b4287cf 0xf9c4d882210f62 0x15c41d9827d1006))))) (q (q (q (q (w 0x20941ab85ed0bde 0x1814417804506a6 0x4443f8427d859a 0x95c156427d84fa) (w 0x9f43ee8893099e 0xc74302882f059a 0x7fc1f18320855b 0x247444285bb021e)) (q (w 0x209c36b854713e2 0x1fc21abc5b30dde 0x19c40942ad855a 0xcf413088c11576) (w 0x181441780450dde 0x19e13e87dd059a 0xab419c88930449 0x20bc13e87dd00ce))) (q (q (w 0xa921d9c4cf0c0a 0x17bc00483b30262 0xab419c834b069a 0x1f7403387f106ae) (w 0x20bc1a9882504fa 0xb34022826b0c0a 0x9f62ae80e080cf 0x38448d820509f1)) (q (w 0x81635086a305da 0x5ca033c06709d9 0x12144a941738696 0x96455d8224854b) (w 0x17b41a485810fba 0x133c37783850fe2 0x20b419c80670f8e 0x183441786131052)))) (q (q (q (w 0x134416642ad8c0a 0x16ea156c067055a 0x18b41fc80e103f6 0xd3637785eb0bda) (w 0x8c436582710f31 0x1d5c3ee805b05fa 0x1f1c37780df020a 0x108c41585b300ce)) (q (w 0x27cc3d84271860e 0x27cc546435380b6 0x1f743ab80710ce6 0x209413883e306a6) (w 0xd342bd857f0b02 0x19c3e385dd0bb6 0x1fc42a984231056 0xab403386ef070a))) (q (q (w 0xab618a88f084e3 0x20bc156855b04e1 0xb3403387c70c0a 0x95c413406789da) (w 0xab612c8ade84e3 0xc9c08ac1150609 0xc9e5c98686859b 0x292a1a6c17500f9)) (q (w 0x60406f8bb705da 0x7c4180435394fa 0x25f425d84b915be 0x11403388230dde) (w 0xdba0f8c261067a 0x154c21f4357952a 0xdc4533836e870b 0xd5a1d9c7f1152a))))))) (q (q (q (q (q (q (w 0xb442f543f994ce 0x7ac20f440f904e 0xebc0b5443f80f2 0x17b42f7882708e6) (w 0xce451585b314e6 0x20bc0338b51100e 0xfd20b5c2c9012e 0x1d8c2464445875e)) (q (w 0x1346033882d08e7 0x229c1bc80cf0235 0xd3208dc2c90442 0x1f7426885390c16) (w 0x6342ed434d8a5a 0x13b6416854709a3 0x28f419c89c907f5 0x13b2277c6d714e6))) (q (q (w 0x17f441744ed80ce 0x13b4277882909da 0x20a41a6852d04d6 0x2192277c60b09db) (w 0x80c06f832105a2 0x123449987170942 0x10ac010852d0dde 0x180c41780671046)) (q (w 0x20b4276834d04d6 0x121409442d189de 0x5d427b85430122 0xcc426f806111d2) (w 0x20942bd80671046 0x182c41485fd105e 0x2461b480a305ae 0x15ec04889690f61)))) (q (q (q (w 0x20bc3058829104a 0x1fc2048c7dd0bfa 0x101c2f083fb02e6 0xcd41d6892f012a) (w 0xe5405188031276 0x204c03c844f08a2 0x1ec415d882f04d6 0x209c2fe87dd0122)) (q (w 0x1214211882b05a2 0x65e0cb85e08253 0x7ac1a58173001e 0x1302007c331139a) (w 0x286457485d10182 0x1fc4488826106e2 0x71c3cc8079001e 0x1bbc3d882bb0252))) (q (q (w 0x19c41184231056 0x2443ee85fd105e 0xb44413860b1052 0xb5c1bd88e8801f) (w 0x286415e81cc8253 0x77417a808f020e 0x15c4093853d0c9e 0x1844888261067a)) (q (w 0x12e426c81290fe2 0x200c4b284350976 0x12143ee882f05ca 0x24400780bb08da) (w 0xb44413860b1052 0x19c41184231056 0xbc0b5400f8bfa 0x182c414800f0a72))))) (q (q (q (q (w 0x1bbc08883b2801f 0x209403388230186 0x202017c00f105a 0x12c4169821b031a) (w 0x169453389ff1702 0x44406787990fe2 0x2cc1aa88db0442 0x208c377802f105e)) (q (w 0x20b4168882700ce 0x19c221402f801e 0x57c08e4061905a 0x20b4168882705ee) (w 0x20a2017c02f001e 0xbe007802f00c2 0x144a030c00f00c1 0x7ac20981b70062))) (q (q (w 0x164c00f853d0a76 0x150c268401f959e 0x1844148067003e 0x20bc27e81f10fe2) (w 0xbc3ee800f105a 0x20a430182d1104e 0xe5405a401f80c2 0x1bbc1fc403188ae)) (q (w 0x3c41680671046 0x95a030c01f104a 0xc74168882702e6 0xa3c16b818a8123) (w 0x248a05ac31d0526 0x24421f88130a86 0x1843f882d1104e 0x10ac00f88250186)))) (q (q (q (w 0xbc3ee80671046 0x180c417800f105a 0xbe0338384803f 0x3c416801f1052) (w 0x42c0838030801f 0x19dc35083170096 0xd0c465401f840e 0x12e01780b28063)) (q (w 0x1ec2030c22b06e9 0xed401a88d5131e 0x10e4380879901b6 0x1f7419c812f09ae) (w 0x10ac4d586a30bde 0x29f41b780e10976 0x20bc47680c30e4e 0x208c377802f0096))) (q (q (w 0x19c022800f0f8e 0xbe00787c7098e 0x1f1c025ca0d0fe1 0x189a048c4df001e) (w 0x113c1df805704a2 0x22244cf81810306 0x2ce1ca84df086a 0xe8a05dc251089d)) (q (w 0x36e280850509d2 0x41e017860b1059 0x20b4048832304ad 0x25741ba4111805e) (w 0x2cfc06184bb0456 0x2b8c2fe882f1292 0x44441384e70ae6 0x3c3e381071052)))))) (q (q (q (q (q (w 0x208c04882eb09fa 0xbe017882d00ce 0x12ec5c388c90481 0xa7c0cc819b12a2) (w 0x1f7420082590572 0xd3c1a48173105e 0x244409802f0672 0x1f1c03388230dde)) (q (w 0xbe211882b001e 0xce40b985c70bc1 0x96415c82570123 0x108c415800f0f8e) (w 0x41e191802f104a 0x1f74088c34904ad 0x223208ec323020e 0x57e0d685e1100e))) (q (q (w 0xeb4180898d1005 0xcf42038adf0742 0x20bc08384bb0fe2 0x209429680671046) (w 0x3c3e38259005e 0x1fc40af81c282d7 0x20bc0b5811d0fba 0x3c3e380670bfa)) (q (w 0xd9208ec02f104a 0x1ab434a86c3170e 0x5ae270818109f2 0x5ac3d8805b0095) (w 0x19c41186ef09c2 0x3c3e3802f104a 0x12c4ae87dc8097 0x204c00787c709c2)))) (q (q (q (w 0x204c08e804b904e 0x1b5c02a8828823b 0x23e0b3808e80ab 0x6b44138a3500a9) (w 0x19c411815f059e 0x1e6202ac02f104a 0xb0c3ee87b10412 0x20ac15982b90582)) (q (w 0x59e00787c70846 0x2894020411d823a 0x200c2f780550672 0xbc41282cf0356) (w 0x20a44a4827080ab 0x3f43f883490646 0x17f408e882f00aa 0xdda0b5c067001e))) (q (q (w 0x119c12f8451140e 0x5ac2d988130736 0x1ec407e87f10e02 0x19c41186ef00aa) (w 0x17f4417811d0bae 0x108c415800f0f8e 0x1fc4083804a80ab 0x59c02a87dd12fa)) (q (w 0x12e2fe882f023a 0x1560dd83c709ad 0xbc41284c903d9 0x26441a9858c820f) (w 0x16c38087b10f32 0x1afc093842b0fba 0x23b43f880f901c2 0x8bc0358a7d0e4e))))) (q (q (q (q (w 0x208c37785ef0bd6 0x20b4415800f0f8e 0x209421180670096 0x1334200811d805e) (w 0x12c40338107105e 0xcdc18f825682cf 0x103c41482550a32 0x17ac08e80df0afe)) (q (w 0x1bbc3938a7d11da 0x12c401788251046 0x1fc40b381450242 0x12c416806700d6) (w 0x20ba08ec00f0f8e 0x59c3d8811d0996 0x100c1838256823b 0x23b407c8683068e))) (q (q (w 0x1c9c2f78a5d14fa 0x6044138107105e 0x1ac3f8811d1322 0x1f1c411882b0dde) (w 0x12c4168045001e 0x484258842300ce 0x17aa07cc167028a 0x2ba426140bf817e)) (q (w 0x41e0338823105e 0x134a08ec34f1215 0x41c0dd80e1093e 0x156c41188ed0dde) (w 0x20bc0a1800f0f8e 0x41e033804b105a 0x198451083530071 0x38c2dc87b10c52)))) (q (q (q (w 0x284426b88e500b6 0x41c21589ab0fba 0x1fc437785eb0286 0x208c476882f00d6) (w 0x11401788250ab6 0x1f1c21180671056 0x41e025882d001e 0x1c043d883530f31)) (q (w 0x49c44987dd00b6 0x1ac3f886ef01c2 0x20ac2ad8ae911da 0x20b400787c70846) (w 0x208c41784bb0096 0xbc4128067020e 0x20b40338823152e 0x19429e41078096))) (q (q (w 0x164c2ed854300cb 0x1fc408e81071052 0x1f1c025882d00d6 0xbc41280f9001e) (w 0x3e60258067031a 0x1b625d806d0bd5 0x41e05f84b9024d 0x4863ee805b0859)) (q (w 0x1ac3f881070856 0x209c010805901c2 0x1f1c07c88ed0dde 0x20b40178825001e) (w 0x8603388230096 0x1fc401082ad0241 0x114017882500d6 0x3e4413800f0f8e)))))))) (q (q (q (q (q (q (w 0x2dca010c04b105a 0x20a42a3807d09c2 0x209c010882f0c06 0x1f1c025882d01f2) (w 0x97c0a3400f801e 0x33426485688043 0x552017c2210232 0x2304130809f0002)) (q (w 0x11639580e28003 0x119c13f810b0379 0x215a025c1811592 0xfc3fd405986ba) (w 0x1a6430782fe80cf 0xbfa03ec15d005a 0x276a04fc15d005a 0x1e207cc171022a))) (q (q (w 0x17fc1ae840903ea 0x1844304815d005a 0x183c237800c820f 0xb7c4f4400d8a36) (w 0x17fc1ae8611020e 0x18240ae41078c1e 0x41c016c02d022b 0x46625381de820f)) (q (w 0x572090c16f1759 0x182403e414580d6 0x34304809e80fb 0x362ff860f00fa) (w 0x36006802d1001 0x41c01f86090289 0x16201fc02d0f8a 0x53c007407d8bfe)))) (q (q (q (w 0x1844006881b102a 0x362e9807d022a 0x10240ac407d8c06 0x5743b1807d06ba) (w 0x1bac40a800d0c0e 0xb4308803f04d6 0x11440568364801b 0x404360402d889e)) (q (w 0x3c0c6847c807f 0x27e541864c80fb 0x8340f7805d0321 0x2b61af8a3680bb) (w 0x140442180251061 0x18043718571134e 0x1934182807f027e 0x3c05681b902e2))) (q (q (w 0x16bc1af82b1031e 0x83402e8454804b 0xd7c07c891280bb 0x1ed456487cc80ff) (w 0x167458089a70a6e 0x117437140ad8ae2 0x44c48c8325015a 0x4ec0c885b100be)) (q (w 0x27c03f81dd02de 0xd7c012805d01f2 0x17407c80e51176 0x1e2012c35f004a) (w 0x20c1af82cd03ca 0x6bc03c405d804a 0x24c2012c02500ba 0x212c428881f0416))))) (q (q (q (q (w 0x210c5d987e880bb 0xb4c2fb89e080bf 0xf5c240407f92b6 0x27e06788f68107) (w 0x149a056c00d0a55 0x3442040cf801a 0x3e600687a281cb 0x2072083c00d0fa1)) (q (w 0x344064113801a 0x4ee0068854822b 0x213a09fc00d0c29 0x343f34145801a) (w 0x55600682e8829f 0x20da0aec00d0e05 0x343dc4167801a 0x10e006804282d7))) (q (q (w 0x1b4a0b7c00d163d 0x3452f4171801a 0x22600680888317 0xf820c6c00d0569) (w 0xb3c07e400d801a 0x21420c8c2a90592 0x31c0b5419b96de 0x6b65658058818f)) (q (w 0x44a0d7cb4100cd 0x2d2c08a41b79692 0x6ee5bc80668373 0x2d3a0e6c8ad02b9) (w 0xd443bf41df8592 0x7ae00a836283cb 0x4e20f6c01706c9 0x4c1e641398a3e)))) (q (q (q (w 0xe248800283e3 0xcb2104c2b90559 0x173c38d420d911e 0x436086824c8437) (w 0x8be06a823d0441 0x1f4a11ec1b30eb5 0x1f3c00785fd1396 0x93630186050f92)) (q (w 0x9462cf82d31701 0x9440da836116a1 0x180c58041b5849a 0x7b20dac5fd036a) (w 0x12743bd4251814e 0x9c625a800e84af 0x48618182390241 0x48211cc4b502b1))) (q (q (w 0x89c08c41219726 0xa3e0ee8af08233 0x3e20ccc199054d 0x18fc1344293856e) (w 0x2ca41e582aa84d3 0x9ac16080c6854f 0x6b430689a88553 0x63417287e10c0a)) (q (w 0x238c5d742ab8c26 0x3c2fe87e90916 0x180c0a782ab0fbe 0xac62d986ae855b) (w 0x1fa417e806b0fad 0x86422081391716 0x95429181db02da 0x8661588177007a)))))) (q (q (q (q (q (w 0x8fc07485990271 0x4e60bb852304aa 0x23e4463866f0431 0x9540ed816d0f7e) (w 0xacc2918177007a 0x6340a784490272 0x8641438bae8433 0xab40a782ab0fbe)) (q (w 0x3a10cc18d05ca 0x23c43f4423f851a 0x17042b88860850f 0x6e421a8983001a) (w 0xa40a78baf0432 0x69c0eb81750cde 0x2ebc143833300f2 0xacc024824504aa))) (q (q (w 0xa6183814f031a 0x184c3f488f1175d 0x126183814f0c1a 0x1f5c0068337063d) (w 0x182c3f4806b1266 0x75e1b983070f7e 0x10d41df83950fb5 0x53c01981d7175e)) (q (w 0x1243ef82190372 0x2cdc2ef40298052 0x2943f48307099e 0xce305814f0f7e) (w 0x18343ef80b30fb5 0x6e40a786e10f7e 0x2ebc14387e10432 0xc1c0a780290066)))) (q (q (q (w 0x183418382868053 0xef41bf83a68067 0x18943498037077e 0xdc44888105023e) (w 0x1f5c2fe81ad15d2 0x10d414383230ee6 0x33c27e80330fbe 0xb0c0c681bf0b66)) (q (w 0x8640dc814f0f7e 0x6da014c029060e 0x8640dc800f145e 0x1efc01487e5014a) (w 0x122c0c94029829e 0x1260078033896a 0x184c3ef860b0fd2 0x2960a787bf0586))) (q (q (w 0x29605286030fd5 0x2ebc4e586050fbd 0x2ce007814f014a 0x2ce05985fd0fd1) (w 0x80435e841d0219 0x12ec25c85e90b82 0x15542c080548327 0x9142e185c10aae)) (q (w 0x524084812506f2 0x10d40c9896511ca 0xdc2c0841080ab 0x6dc1ca83bf0bda) (w 0x6fc46e85ef0976 0x2cc0d682c3031a 0x2ebc3df87df086a 0x53c10c81b9014a))))) (q (q (q (q (w 0x15619c80548213 0x6fc15987df0212 0x1efc16186e1031a 0x6b401482190372) (w 0x53c0528baf0166 0x38418a85dc8213 0x154c08685c30862 0x2304082866b024e)) (q (w 0x6340df85ed0b02 0x6e43f48a7d0dc2 0x2cc0d687bf0432 0x4960a780a5175e) (w 0x6b409284bf001d 0x2cc0d685ef0166 0xbb2092c1090c1a 0x37c095812f0142))) (q (q (w 0x9b418a825309ee 0xa1c0a1827904ee 0x154c37085c30862 0x17a42de40a18fd2) (w 0x1fa42a98a7d0142 0xce41bc860d048a 0x6b4084815b024a 0xa40528baf0166)) (q (w 0x53c3df84490566 0xcba014c2190372 0x14bc2de889303fe 0x133c09f40a18bba) (w 0x29423487c8814b 0xcbc0ff85dc814b 0x160447184a1093e 0x2ce21a89450b86)))) (q (w 0x19b4272818509f5 0xcbc08685630726 0x29426e410983fe 0x1b74190897d0962) (w 0x12143e4815b0faa 0x2961f18429021e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,314470319957642904091991719960),(1,817078208771333556521991839763),(3,1274554980711415812),(4,13825851550),(5,4685981954812540526665),(6,1053942380443287609),(7,90),(8,2804229382568962916361),(12,69825095778335),(13,68725584134173),(14,831929559864841930209755471897),(15,7869852257732455716899954622939188),(16,14647012061241271402500),(17,1787965339641208836),(18,1148556459149582519),(19,9371851313037259776121),(20,100067638190134),(21,905323592807555193),(22,27808429995806078621859844),(23,1148528418180472985),(24,69825901027375),(25,572025878663094296),(27,145138219417609),(28,145140366901257),(29,145140367032329),(31,201765618565150),(32,13423018121),(33,9372026955621683495032),(34,188182603630472384435493945348),(35,8389304397),(36,69827377766424),(37,7869874541862125404700499891265540),(39,1842014031989407748),(40,139104127639741),(41,140200014897321),(42,31240590178783520632485323019139612676),(43,299615645683275229366602375172),(44,17046683768),(45,127006143865001),(46,1135039063197810812),(47,1135033562149388347),(48,2877975834164675797022),(49,13691617436),(50,130857723322555),(51,12483231802),(52,1044962119425368233),(53,8389091381),(54,110621398472194730939392031),(56,222656339492894),(57,38085258972482823352860702),(58,7248076835),(59,139100570427413),(60,162),(61,72846303856305310170136739),(62,138553498255386),(63,9408897946112400269404),(64,2292152473993411290722491982618628),(65,817072465857181549121254211610),(66,17115392661866712007551027287504863236),(67,828761848447000728),(68,9372026979813891752044),(69,9371981919625543467102),(70,128658363621468),(71,400218920854903678837517294263458528026647),(72,71032915158411854750343218),(73,855785096552456355),(74,11476992165),(75,140200014946470),(76,683368291194011359987143745544),(78,562999986904825860),(79,1040432681274597535),(80,21104030014093694264565831046711705604),(82,2832537684719736531061010462477493485173112876),(85,12550742100),(86,131957033337000),(89,314474553079800149735415021572),(90,842272647664648340),(91,846777347407585433),(93,14499577737833370451972),(94,436900847076155469),(95,314474552858389679604389625860),(97,69825901371471),(98,1252017190694215698),(99,98967321255976),(100,8523323608043005337753),(103,131957033582792),(104,109961363890200),(106,100617462005913),(107,60453006104534379527897142),(109,12027772588647722319910),(110,1144046255204180059),(111,1747438439814627332),(112,1769956437951479812),(113,1783467236833591300),(114,15436021862),(115,2804202359321729925138),(116,574473698879455158262861996185),(120,1906771833522811041264866190180356),(121,15704498285),(122,1270046982769172501),(123,1987886613936826247715452528852996),(124,10201530392),(125,1805985234970443780),(126,1144037462735388731),(127,449219581772653416516420346535970867478549),(128,224855362748446),(129,8301877106917078532249),(130,213860246470686),(131,12080578612),(132,172884213773951873628061925075527443644420),(136,129205234262199),(137,983124),(138,13422755912),(139,139104127639708),(140,23576378033471526839533598),(141,8264997132317454934192),(142,1148547113099706555),(143,217708537167902),(144,8633923006041427214485),(145,252231819058225183),(147,215509513912350),(148,12550840489),(150,6174711813),(154,123156108107928),(155,67707446803754949526552728),(156,8892407114352079216793),(157,16912449656),(158,1040442027190706345),(159,139654890127584),(160,1751936541212688388),(161,8523595823),(162,16107110512),(163,1787965338231652356),(165,2576101250941131395784070798860322),(166,436900846605934617),(167,12214796342),(168,1297106518113787932),(169,1769950939722170372),(170,833265998702641304),(171,110513066680473),(172,38388006895683750760710148),(174,983045),(175,129208119910569),(176,571989592027619366),(179,15033368672),(181,11275272232),(183,109959216537669),(184,13422755909),(185,13825990843),(187,1085478022457639065),(189,53880633597987),(190,2515288684753101992690611342573572),(197,15704457315),(198,100067639099449),(200,9371954900226870132795),(202,9408897950511454011578),(203,71032915230466707928973477),(204,4685936897923129565206),(205,9298240003512543969374),(206,10846928735012546469922),(207,10847144907794660253730),(208,10847144912193109418018),(210,265743168031735830),(212,1135033558256959558),(213,127007083389097),(214,1144014372990861369),(215,837769597523804217),(216,1044962118888358051),(218,1148544910854299700),(219,100067638411321),(220,900819993112412217),(221,837768496938434617),(222,1747458785141817348),(224,139653010145373),(225,1008898684031033397),(227,1139539913106432153),(228,56631426072623),(230,12214247429),(231,21104029974469334850386011432547450884),(232,3136257270044453732370),(233,237712598388891330329757057028),(234,1080992561953177711),(239,113261980065942),(240,8633886957998994792469),(241,1139539911093215405),(242,12282355881),(243,314460346836157933512206548996),(245,22971509232241996432949276),(246,3136257265096450080786),(248,25692477869176789232009237),(250,1058448727709048926),(253,1765463286167887918),(256,62129789599789),(258,834397278956247015513896665092),(260,572023676820955183),(261,1135017065582338117),(262,7869763114865550529410070061744152),(263,1139542659469017139),(264,1080961229026295973),(265,1135017063367745556),(267,68725986992201),(269,3652874208093711826997),(270,1765480878152605755),(271,91882494613610099357548552),(272,104465887043737),(273,8855491124145750286427),(274,4685905389768638054430),(276,11327987038219267693487300229837608219092011073540),(278,131953475952692),(279,100617462079641),(280,131953275003048),(282,127558852419759),(283,100067035119783),(284,38388006895682651181973508),(285,1967604204936641326884544569311236),(286,1044962119492493475),(287,69825901371477),(288,16118613646843081443872544701680943108),(289,216060678782980),(292,1369121227842879528),(293,1369155862660497452),(294,17114234932),(295,12282306713),(296,25692219515670119061856277),(299,53332018438169),(305,486422848375021603),(308,1751954135546552324),(312,8523620447),(313,138553498501193),(317,382843355547476005),(318,14499703851815465615364),(322,1076489519061459095),(325,1044962120968954014),(326,572013784035188821),(327,104466155479083),(328,1139539913106489500),(329,684613117883637813),(334,88521156288665),(336,69826572542026),(337,314470623812604961912907325470),(338,14831755337),(339,1040444776372437175),(340,92367097372725),(343,38386973855480580177051694),(351,8855256894083771007033),(357,4686036006804161781764),(361,17114587310),(362,15503646887),(365,900819987206938678),(366,76473229051235223052034201),(369,127558852616361),(370,15503794345),(371,4685896363877215911983),(374,213861655527428),(377,3468402267055121195059),(380,8855491099960185708638),(383,1144052859925217364),(384,38387527320874626991898654),(389,3542202753600092225566),(390,152462619176768968098183432978306431131652),(400,22971841336692315527544836),(403,9334894773944160837784),(405,382843905034723349),(407,22971398560786952654913540),(411,8892389116999288594608),(415,69825901060143),(427,314474552710730139378796167172),(428,118781131205222068411342852),(429,1144052859925168254),(435,22972025817643301749407765),(437,1148547113099509926),(439,314474552710730131132458958852),(440,69825498406943),(442,2877975834164675854366),(445,12148088997),(447,4631060530),(448,101167217844376),(451,98531217817232168666587205),(452,4899495972),(453,9371765728147974070329),(454,508960090381574223),(456,14647097638430552924164),(460,11953868503918762827842),(462,117572205408125438044741662),(463,7181099061),(465,1468216364308684866),(466,1468229558850879559),(467,1468229558850871362),(468,117269973809090646937665540),(469,1008916274136973397),(476,46734613487686),(477,53880298102827),(480,1080987064394973279),(481,9298212981914779746415),(482,153825576596613297182540045960594323554308),(484,29319845709399428381818884),(485,113261980008599),(487,9298240005711567224874),(489,481936843282751565),(490,1486237360290619461),(492,130857655976106),(493,9371765736944067092537),(494,1144016572147990591),(495,2515288694122277094703987446546436),(498,72846488553457669969150128),(499,130857387417783),(502,131407411994782),(503,237712598388891330330898038788),(506,130857387475127),(507,846777347005030560),(510,32039412254177979615526942),(511,1058472919918264490),(513,544968543952085028),(514,62129655504975),(515,8523287544602980450359),(517,23576045938032805247467550),(522,2877899263073795112969),(523,123158724870236),(524,1135030263614251062),(525,1040445327000658083),(527,129758144356522),(528,252231819259666454),(530,14462819373070820950046),(531,572019281996030043),(533,69825498374175),(535,8389451853),(537,265743167897444377),(539,12396644407632502292552),(541,6577119251),(542,76775275867520120086290486),(546,130857387548855),(548,819754098429468729),(549,8854941611871271559193),(550,14647178719717258051588),(556,1013419879603437721),(557,68008866475802078338523209),(560,483363),(561,62129588461610),(563,544964695325745172),(565,22971841336692315527487492),(566,139102986346665),(568,9372081028500267262014),(569,15705309309),(570,1080987064260730976),(575,46734613487624),(580,69825901379663),(582,15704498268),(597,1035923583082487973),(598,38387527208270343327563806),(599,1751937640858533892),(610,1013420429224910969),(621,563009333626347573),(629,38388006922677856573292548),(641,76775645036649803500224571),(643,884741),(644,9372081028507380973679),(645,130303403532450),(648,1080992561953103956),(656,68725584338964),(663,68727060734029),(668,139100503318692),(679,6912761906),(680,8264979114616651776094),(684,1058449279075770522),(685,68727060471853),(691,382836208453320729),(692,999912930219860118),(694,9298240005718479437935),(695,138554573168797),(702,62129319632943),(706,68725584339004),(707,62129319616557),(709,17114652855),(711,9298240003517442941000),(712,569483248557709473859642834972),(715,132506654941367),(725,1080992568462647392),(726,126455917600820),(727,102816619503766),(731,69826572410959),(752,129208120107174),(762,9298240000213807407177),(782,8523669551),(788,3252489),(789,3318025),(791,1324112719359836199),(793,50033483948105),(796,9372081028507381202968),(802,3252501),(807,3219739),(810,6174711875),(812,1080992568463392864),(816,3252519),(818,3219787),(819,3219805),(824,3285297),(830,70728359238069996310945845),(831,8265042117729616044057),(834,8265042163913601056853),(835,1139513522209980564),(836,2190737947072354134568794595860508),(837,138554573062228),(839,3187015),(841,3252551),(842,434211),(843,3187019),(854,382836758209134611),(857,69825498677279),(859,8855274893637262729274),(865,7181082669),(867,68725181227033),(870,139100771770522),(871,1148547113166889161),(884,306275564543836180),(886,1080966173539655738),(888,508953492036362281),(890,9372026982012914884704),(896,12550856857),(902,68726725238869),(905,6577365069),(911,900822186230194234),(913,828761848514101400),(915,8389402701),(921,905325783575633975),(923,69825901322319),(925,13423149193),(927,8560194570494699405465),(933,7248633924),(939,572023676820955167),(943,842274297670394025),(947,1080966173539803194),(949,837768498012176421),(953,102266796671027),(955,68726658179157),(957,50583239368729),(961,9372081028507381432372),(965,140200014946457),(966,113261980065945),(967,8634085131779922862176),(981,6715371509697263091765),(1027,13825990839),(1073,123158724870213),(1074,69826370822199),(1075,104466155479194),(1076,68727060783189),(1077,12147990681),(1079,62129588314185),(1080,499930348655099951),(1082,9372081028507381448758),(1084,8855473085561676226654),(1086,8264952076524132671509),(1087,876594),(1089,62129789820970),(1092,53881774612516),(1093,382836208453361689),(1094,127006345191593),(1097,69826572116015),(1098,68725181423645),(1100,843781),(1101,1884165),(1102,68725987041340),(1103,69826572509246),(1104,508960089911664648),(1105,1040432131384615062),(1106,98959805005829),(1108,69825498669118),(1109,140200283381914),(1111,14966317118),(1112,696325),(1114,5),(1116,1040455223880523926),(1119,91882531750321765860360232),(1120,8523472958),(1121,68725584339017),(1122,8523489359),(1123,103915929772194),(1129,69826572509222),(1130,6912786470),(1131,8855446071660761366586),(1135,127007418933398),(1136,69826572509278),(1137,8389533788),(1140,102816686710948),(1142,68725986730013),(1143,4685981961960171184183),(1145,71939646596686239668559922),(1148,70124486750212318741995656),(1149,16040058974),(1152,1013420429359358105),(1153,16040058942),(1156,15101321390),(1159,139100570427540),(1160,69826572148783),(1163,8560329682332281020552),(1165,59380205264969),(1169,68726725288021),(1170,50583239565337),(1172,1135035763991068765),(1176,7584178244),(1184,69826169856038),(1186,508967238280945737),(1187,7248633892),(1188,69826572542046),(1190,1071983718196240547),(1193,6174711881),(1196,270246767524913172),(1198,6577119285),(1199,123707340300424),(1200,46733808017433),(1201,59378191736873),(1205,3136198723250170396697),(1207,59380540547113),(1208,105011884073051),(1212,6936818014670608367707),(1214,69825297080375),(1215,69826169856094),(1216,562999986905235482),(1217,7584178212),(1220,843826),(1229,112162334146713),(1230,62128984006692),(1231,7248601156),(1232,270248416993779748),(1233,459413345372913704),(1239,571990141984759834),(1240,1040435979809628329),(1241,68727060832341),(1243,130857655681133),(1246,7382818854),(1248,131949784834132),(1253,68727060832347),(1254,1058450378654703779),(1255,69826371133531),(1256,68726725288027),(1257,819747501359702073),(1258,53880298070055),(1260,130857454854215),(1262,1148547112495603902),(1263,70125667467947571359842456),(1266,6912663605),(1271,130857387499689),(1273,68724644552745),(1274,88517196349520),(1275,279255616248537126),(1277,5704851476),(1278,127006949236919),(1281,15435849812),(1283,6510256205),(1290,1008921229187940551),(1291,572019282264465499),(1292,571989592027619350),(1293,53332421550100),(1294,436899197338689561),(1298,104465954168985),(1300,103366643867802),(1303,53332421550153),(1305,572019281995718711),(1309,8855473106448706035808),(1311,1085496718383702214),(1312,6107603021),(1314,68725181472797),(1315,100065961246871),(1319,382838407678042141),(1320,59379332751396),(1321,69825498677327),(1322,3579082712253777256456),(1323,50583239565331),(1326,571987942156083236),(1328,102816485245081),(1330,60452932317558084085530676),(1331,68725986779165),(1333,130857387499686),(1335,9298194909239335002148),(1337,69826572542014),(1338,9372026982009962094644),(1339,8855473082259450224692),(1340,128654940856372),(1341,69826169856062),(1342,8389042221),(1349,1080990362929848404),(1351,1468216364308684869),(1352,756666866986549301),(1354,8389091373),(1357,68726389317673),(1358,1135039063197188164),(1364,445889352217042980),(1365,7181205540),(1368,68725986992188),(1372,1135039063197188132),(1373,571987942693027871),(1374,3136275286093304504340),(1375,8855491096660711178348),(1380,59380205002793),(1382,59929558425650),(1383,132506923622601),(1386,54431530131476),(1387,46732599926804),(1388,68725651447858),(1391,571987942693027887),(1395,68726724976693),(1396,69826572460111),(1397,4464494904794943995929),(1400,104466155479210),(1403,139100973129898),(1408,138554573144173),(1413,9372026955621683494996),(1414,9371954898027645567102),(1416,1135006073419169829),(1417,9297996782744386895935),(1419,50583239565341),(1422,1135030263882686522),(1424,1135039062929571942),(1425,5704810525),(1426,72544183090872744565268586),(1427,8855274923878597517424),(1428,1040435979876753583),(1431,1080992568865448030),(1432,98967321477157),(1433,819721658272522281),(1434,138554169589859),(1438,1008916276083138632),(1439,1080992568865447998),(1442,810731503931039785),(1446,1135039062526607418),(1448,104465887043750),(1450,68726054101069),(1453,6577430605),(1455,905332938790838430),(1459,104465887043623),(1460,382843355279024165),(1461,8389410861),(1462,9372081028507381792864),(1464,8389484597),(1466,1080992568865972351),(1470,7010609525906256240800),(1473,59380809244745),(1474,139651399532613),(1475,53332018634781),(1477,1035932929870848162),(1478,1080992565509857332),(1479,1144024264971354197),(1481,10403119253),(1482,9334894773939731079241),(1484,139100503318676),(1485,9372081028507381481530),(1486,508967238280519721),(1492,76775644550206612616945737),(1493,138554571980884),(1495,8855256909476933795897),(1497,6912696375),(1498,131957099831388),(1499,544964694386090003)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2467024 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2941018a51036d 0x176c0df86dd0166 0x1f545d787d30bba 0x63401482b9049a) (w 0x43c08485c30a86 0x150c0df85db0bba 0x1f542c087d30dba 0x63401482b9049a)) (q (w 0x282052c1b9175e 0x29447181b7094a 0x2ebc2a181bf0fa6 0x1b740c6824d0faa) (w 0x1834050c0290572 0x6dc01b847e814b 0x10ac2f7839d0c4a 0x29d40288055086a))) (q (q (w 0x6e40508543128a 0x1f5405287c9175e 0xae436e80d3049a 0xacc0c681bf0052) (w 0xa3417287ca80a3 0x1f24007824d0faa 0xa415c81b70c1a 0x1e0a050c051031a)) (q (w 0x93402880a105ca 0x146014818d0572 0x9644c482e501c9 0x6340148051020e) (w 0x29613d8a508143 0x292059c06b00cd 0x41c2a181b702e2 0x14602880a1022a)))) (q (q (q (w 0xa42248293020d 0x23e410a81da8143 0x136a052c03d0a46 0x184c02841098316) (w 0x248c0db410d8142 0x182c09d81258a86 0x4340b380a100a2 0x139410181ea821b)) (q (w 0x1f4a095c4f509f6 0x284028860b024a 0x49608680290572 0xae409286130f91) (w 0x2840148051021a 0x4362c2800e80a3 0xcf4092c2710bdd 0x182c55887d2825f))) (q (q (w 0xa415c86130f92 0x4340db4149836e 0x147c45081b8821b 0xa6406d4171831a) (w 0x1f2c53b85ed117e 0x1a4c339803702e2 0x10ac08f80710c52 0x28406981bf15d2)) (q (w 0xae412687d51126 0x36e0148baf031a 0x6dc06d860d0f91 0xae408687d30292) (w 0x18343e941718052 0x43601482b9021a 0x4343e489cf001d 0xa415c824d0faa))))) (q (q (q (q (w 0x14341d08a64830b 0x15c453b82e50327 0x5c408687c9030a 0x6dc0c6824d0faa) (w 0xa415c8149175e 0x157c250836e821b 0x5262ee85df0856 0x37c0b8c311003d)) (q (w 0x30c215855f020a 0x10bc24d89230c3a 0x1b740db860b0fa6 0x43430987c90b66) (w 0xa415c824d0faa 0x61601482b90f96 0x6145d78a7711dd 0xae412687d50f96))) (q (q (w 0x1bc1c341858052 0xdc12483bf077a 0x19e4347862b0ce2 0x170418c86770cf6) (w 0x64a037c8650402 0x10d4037857101b6 0x13f406981bf0372 0x9343ea85d7030a)) (q (w 0x1f240db860b175e 0x634050810d0c1a 0x61417280290572 0x1c34007406f831a) (w 0x2ebc086c55301b7 0xa415c806f0fa6 0x1220c2c613036e 0x1bc3e980a101a6)))) (q (q (q (w 0x6143e4824d0faa 0x17aa024c0290572 0x1be449842b084a 0x4ea050c5810849) (w 0x7ec2f641858ab6 0x3840c9c8930bd6 0x10c40c285dd062a 0x4ec2a9811502ba)) (q (w 0xa408385530b76 0x6b4024813b028a 0x75403280b2830b 0x1440d681850ae2) (w 0x196024813b020e 0x12409d80b3020d 0x154c08481068167 0x426024813b028a))) (q (q (w 0x25142b8807f0bf1 0x4540a281670916 0x424302800f0276 0x514059834f0aa6) (w 0x19603280490276 0x59c24389530229 0x12403281b70c1a 0x3ec33c407f801e)) (q (w 0x2ce24e84990636 0x51408a800b001d 0xa44f2810681f7 0xb9402480e50092) (w 0x1fe0c6807f0213 0x41a084c1090319 0xa4024800d073e 0xcdc50a83e4801b)))))) (q (q (q (q (q (w 0x95428c8613147e 0x49c53e80e0830b 0x1c9c47680310856 0x57401481670186) (w 0x182c09d81ad020e 0x424006818501ca 0x1240c6805100fe 0x1fc301807f0c26)) (q (w 0xa650d8838801b 0x1260a7895d020d 0xffa028c4b7024d 0x464441407f8836) (w 0x1f345c6874a8213 0x8612e80208233 0x15d420281330211 0x1dea084c94914e6))) (q (q (w 0xfc2c641858926 0x18bc0df80ac807f 0x63614f85d111e6 0xefc59184310951) (w 0x4220d6c39512a6 0x6720dbc6950d86 0xe5c4cf416982d2 0x49c08280e1037a)) (q (w 0x6e613480de833b 0x22e20ebc3ad07e9 0x24220edc1d7050a 0x76e0eb81db0b46) (w 0x2062030c13300c1 0x2b7c18041eb89c2 0x8062498b1683f7 0x80452086c301bd)))) (q (q (q (w 0x7b45b484f8842b 0x285c3e4421984be 0xf5415042458f9a 0x73436e42499262) (w 0x5437486dc839b 0xdd2009c0170026 0x174414d822b04b6 0x137c25d84b90bda)) (q (w 0x228c056401591a6 0x2534535850f08be 0x13da129c0790366 0x1acc256417f82fe) (w 0x3d423e426989a6 0x15340bf426d88a2 0x9d4555417f89c2 0x174412f81ed08a6))) (q (q (w 0x9d636184e10d2a 0x8a05ec4990179 0xdf41fe42778caa 0x113c23d81430e6e) (w 0x12d435982a3017a 0x9b213cc487017b 0x113c1c78695000e 0x95c128400794ae)) (q (w 0x1a6c07a808284f7 0x174413082770ca2 0xe3c22888b11482 0x12cc0284083889e) (w 0xebc11b83d880a3 0xc9a07ac50d0a1e 0x61e1948559030e 0xa0e0f88ad50505))))) (q (q (q (q (w 0x1742039c87100e5 0x9d2142c54f089a 0x31421042878402 0x1352062c649024e) (w 0x6da091c4b70246 0xe7c3e741b78a8a 0xea41c886ac851b 0x49c082811f0486)) (q (w 0x2ac54842938ba2 0xc6a14cc8190f8a 0x2a435682810406 0xbc40a542818bae) (w 0x21fc0b1822703ee 0xa8453989491106 0xa6e2ba89831262 0xbb214fc9fb1011))) (q (q (w 0x27ec151c3a90152 0xa8c22942ab872a 0x31e5a280c68547 0x13d2156c5030fe5) (w 0x17840b942b18486 0xad603c89cd034e 0x1f0a15bca1d0cfd 0xb363e487cf0016)) (q (w 0x1e843cd800b0f29 0x22a2005c2cd056e 0x2c40a80ab07ba 0x762005c60d001e) (w 0xdb415a80cf1716 0x61c4878b9310ce 0x2c16b83310082 0x1fbc51787ec819f)))) (q (q (q (w 0x25f406b41878fe6 0x12d41ee80bd0aa2 0x35e0c384171152 0x183406b848508d9) (w 0x33e067800b0a5a 0x35e3f7891b0fd9 0x243a067c0cf001d 0x48619888e90242)) (q (w 0xb5c090827105f1 0x183406786590016 0x33e56b896a8017 0x1e6c3e4887d04b2) (w 0x282090c00d0fbe 0x2f413685eb0c9e 0x48424384b50d66 0xbac055800f030f))) (q (q (w 0x27ba0ecc52d0c1a 0x21e42f582b58ae2 0x4860908814856f 0xb3609084b5056d) (w 0x1f043fa857b0029 0xb3400740158ff2 0x76630681d90016 0x25240a183d304d1)) (q (w 0x61c09084b5090e 0x80c059808084d3 0xb9c575896b029a 0x1f8c3cf87cd04b2) (w 0x73400685d71292 0xec4134800e829b 0x183417580ab0016 0x1f941468846839b))))))) (q (q (q (q (q (q (w 0xbe413882ac84d3 0x18340ec81cd051b 0xf742f741298252 0x2c09482b6839b) (w 0x219415a883083b3 0x12d43ef87f31466 0x1fcc5198830855b 0xcf404742b58fbe)) (q (w 0x28cc0b08a1904c2 0x26f40b485d0811f 0x764156800e856f 0xf04306800b0252) (w 0x12a005c60d03b2 0x9645db81050486 0x1e5c598806f068a 0x4843ed87c50f5e))) (q (q (w 0x50c2f788b5030e 0x2d2025c9d30b6e 0x2d643381e31726 0x2d40c3804b1035) (w 0xbac0fa85ef0672 0x12e005860d0a5a 0x1e6c3e4888b0f65 0x3a090c7df102a)) (q (w 0x9c4090404b8096 0x486025860d0016 0x2d202bc0571591 0xe0a05ac323139a) (w 0x2e5423b838f074a 0x2442e782770046 0x2d419c889f1062 0x2054449811f0d26)))) (q (q (q (w 0x12fc25e88350fbe 0x22d4090800f096a 0x2c4e9860d0096 0x12e0db867c8047) (w 0x14dc0bf81790295 0x29e4449853509ee 0x2e343e681190f52 0xa640a6804b14ea)) (q (w 0x1834011878f05d6 0x1eac3df404b8016 0x8c02580918fc6 0x6041ef404b8016) (w 0x1edc3e78abf041e 0x55402586ff108e 0xbac00589d30bae 0xa3c441404b8046))) (q (q (w 0x46653985750672 0x3c090c48712f1 0x46440c88330253 0x12c01183230c1a) (w 0x20d4094881a8047 0x8e30683230046 0x15c453580ad01e9 0xad40b08865031e)) (q (w 0x193c136404b8fe6 0x1be243842b00de 0x9c40e6897d001e 0x8c4e9804b01eb) (w 0x51a005c00b0c1a 0xbcc22780a706fe 0x3c2438a1b08c2 0x1e4437082710bde))))) (q (q (q (q (w 0x2ba41b88911023e 0x2c3eb87df0fb6 0x1fe2005c60d0046 0x12e3f28835025e) (w 0xa34011860d0016 0x6b2005c60d0046 0x254c59183a9091e 0x18944028863006e)) (q (w 0x28408282e50cce 0x6fc069857f1476 0x80414940238de6 0x96444984bd1482) (w 0x17ac00780a18eae 0x224c37985d70046 0x1f2430680ab0eae 0xb72011c00b0c1a))) (q (q (w 0x9c40280ab054a 0xc8c005860d0046 0x1be25a806e8047 0x3c17580230156) (w 0x15417287d88047 0x1b843ef843d1152 0x6fc19180d30046 0x1834007800b05c2)) (q (w 0x48424283aa8047 0x3401380ab05ba 0x2c306800f0046 0xedc10640238646) (w 0x1340e585c312c6 0x19dc18d81ff037a 0x119c08284030216 0x175c12c87570302)))) (q (q (q (w 0x254c40a404d9126 0x9c0e38805090a 0x16ec2aa817c8233 0x604026857f118a) (w 0x1ecc08c87c904b2 0x34c2eb87df0de6 0x1343e2411985d6 0x34c2db806f0f5e)) (q (w 0x90a026c01305d6 0x9645c385d10502 0x464026800e829b 0x136306800b0046) (w 0x254578841f02e5 0x5564358a61022e 0x50c3ed8487055d 0x13400784b51152))) (q (q (w 0x2c306811902aa 0x32026c02305d6 0x2c011804d02aa 0x251c0b181088047) (w 0x16ac3e486c31106 0x2022026c8330dea 0x22a44a4805505ca 0x6fc0698223096a)) (q (w 0x156026801305c2 0x1a7c0a682490f99 0x41408081270cee 0x4c57488930856) (w 0xc8c02a80ab0203 0x15630682eb009a 0x1543f181b70f7d 0x8c175800b001a)))))) (q (q (q (q (q (w 0x28c4c1829e80ab 0x298448781750156 0x2c1708055004e 0xa1c3f140558046) (w 0x242084c24500de 0x1e3c14c81090202 0x2062048c2eb001a 0x28c4c1880913f6)) (q (w 0xb64530890f02ea 0x183402a8091004e 0x206a011c0230016 0x14b4306883504f2) (w 0x9a402ac023001e 0x222440d40918046 0x9c530880b02ea 0x15442384e10122))) (q (q (w 0x2192011c00b0046 0x2aec000c33d0002 0xf7202ac7df0fe6 0x12d4454897d00de) (w 0x1f040a687ee80df 0x19dc3278661011e 0x2aec0828127023e 0x6fc0098ae91126)) (q (w 0x34c3b9805500de 0x1834011800d0016 0x1744155822880df 0x100c3568a07170e) (w 0x1dac58587ad0f82 0x1542eb806f01fa 0x8c00687730026 0x1be306800b01a6)))) (q (q (q (w 0x90418481831341 0x24441b88ae90d2a 0x1f5c3df87db149e 0x1dcc009805500de) (w 0x2c0698023001a 0x293c13a406f8c1a 0x1fcc1308054811f 0xa9423640558fbe)) (q (w 0x15415d87b3102a 0x34c30687df100a 0x2c03780270046 0xdc37880ba80ab) (w 0x49c08283bf0c4a 0x24441b88395086a 0x1b843eb87db0fb2 0x15401180f4806f))) (q (q (w 0x34c02a8ae9006e 0x2c03780270046 0x2e30680230096 0xd04205855500e9) (w 0x227c469848903ce 0x8e488858709be 0x238411584bb06e9 0xa5c0af87f511a6)) (q (w 0x1dac4c1403795d2 0x8ac099840a8097 0x227c4de88e10912 0x4f44188a3b09be) (w 0x1f2440a86950d0a 0x2aa02ac1bf052e 0x1be191800f0242 0x1e7412d80af019d))))) (q (q (q (q (w 0x238453b8a8b006e 0xde0af85eb0bde 0x1f1440b84330045 0xc2411d40238f2e) (w 0x96c52780af15d6 0x1f2c2d682b680eb 0x1d43ce409194ee 0x8c048825b1312)) (q (w 0x54488811f0cc2 0x6fc14b80370976 0x2ba4037815f1136 0x183400582cf00aa) (w 0x1e5c16187c48047 0x17440b488d2806f 0x1e72048c7cb0b5a 0xb0c12d80bb9312))) (q (q (w 0xdc408f86610122 0x2ba401181bb1222 0x1bc0af81bf052e 0x183400582cf00aa) (w 0x173c02b89248047 0x15e191811080ab 0x1e4c3e0805512d5 0x31c3b58b0b0f5a)) (q (w 0x3f4009805700ab 0x18340058023018e 0x134161808e8047 0x20cc3cd87c9102a) (w 0x1fdc0db87c0809b 0x14444e7824880af 0x914124406f9032 0x9d43cf408f8f9a)))) (q (q (q (w 0x4c0378a4f00ea 0x2ba448881270cca 0x854124406f86e2 0xdc16186d50f3e) (w 0x414332808f00de 0x15c4888371024e 0x7ba01bc05b15d2 0x2bdc1fb8b7d0126)) (q (w 0xc8c1a486cd026a 0x19940474057859e 0x2ba400a821d00de 0xdc02b8b2f167e) (w 0x1834011800b009a 0x924161879e80df 0x6ec10e8665011e 0x15c5748b3f00de))) (q (q (w 0x13400580370446 0x2ca01bc60d0046 0x6042e78451133a 0x7843da846712b2) (w 0x31c00985d7036e 0x29d444187cc80af 0xa6457b81dd00ae 0x3f400980550692)) (q (w 0x8c0268037018e 0x3f2009c60d0016 0x1c043f98023849e 0xde009800b0c1a) (w 0x75c05689d911ad 0x1342d088de809b 0x54470404d819a 0x1c04127804d0fea)))))))) (q (q (q (q (q (q (q (w 0x18340058013006e 0x4c005860d0046 0x2c1278012802b 0x1c040258b24806f) (w 0x54009800b006e 0x4c005860d0046 0x561a48af68027 0x4c011c37b0a71)) (q (w 0x27c1f640378016 0x13603c82530097 0x25420f807f0a15 0x4dc594821080ab) (w 0x15e1648055100e 0x26f4037c33916cd 0x18344188a3b113e 0x3c4b88b5080eb))) (q (q (w 0x1fe1648723010e 0x183401b805700ea 0x2c00985390662 0x21e011800a80eb) (w 0x15602a88070191 0x23e11784ab01a9 0x62429f83f11335 0xa44043809500f2)) (q (w 0x14e419880b7022e 0x4c03a80878016 0x2464c187f680eb 0x2d7c19c890307e9) (w 0x8f404f8b51015a 0xdc16480790366 0x642049c00b0026 0x2dd4048807902da)))) (q (q (q (w 0xdc04a80150126 0x4c29c817500ea 0x842009c60d0016 0xb5404740158466) (w 0x3a01bc15701aa 0x1e8441a87cf0896 0x8c03ac60d0026 0x1fc41a40238016)) (q (w 0x2c03a80230c1a 0x2c12780238026 0x1d43808b2680eb 0x1d6009800b0046) (w 0x138444480371015 0x21c0ba88471036 0x4c01180750a72 0x201c153400b8016))) (q (q (w 0x20ec50e88208027 0x2c3d387d50c1a 0xd644224023801e 0x34c38582e5018a) (w 0x20440548123071a 0x20845178a1b090e 0x1fac12c800d1076 0x2c42987d50c1a)) (q (w 0x29043568228806f 0x9fc0858821145e 0x1ef407e818108ce 0x20ec38585d7006e) (w 0x18343f58259001a 0x34c00588530faa 0x9d201bc023001e 0x28740074075970e))))) (q (q (q (q (w 0xdc127802280ff 0x21c3808b0c810f 0x2c3068023006e 0x208403b8a1a8047) (w 0xb5c005860d1076 0x65a01bc00f0046 0x2d434381730696 0x9440398b9c80ef)) (q (w 0x98456684610246 0x1ef427e80770ffe 0x95c0518487071a 0x21343f587a71042) (w 0x155c25b808080e7 0x2114044857d010a 0x29c073898300e6 0xac1c787a704ae))) (q (q (w 0x2904408844f071a 0x1c2c51784871436 0xaec42980231076 0x20843f580370f7a) (w 0xde007860d0016 0x156164805500ad 0x28c4108a1b001d 0x2c41d80371732)) (q (w 0x2e2fe80230c1a 0xa8a011c07f01f1 0x5bc2e88a07170e 0x59c0a2815d05ca) (w 0x2c0a782590226 0x39201bc00b020e 0x53c01b800b13ca 0x51201bc00b020e)))) (q (q (q (w 0x394007800b084e 0x16401b816702be 0xc8c09440378016 0x10e00580590086) (w 0x12e03c804b03ad 0x10e0b380430225 0x12201bc0370016 0x3ec02c40498316)) (q (w 0x44c30681670bfa 0x12d447d40578016 0x16402b800f13de 0x2c2fe860d02ce) (w 0x394213800e80af 0x1640a2805700e7 0x2c2fe860d02ce 0x30406c40578c16))) (q (q (w 0x159c0c181d10022 0x249424c849d08a6 0x28bc4104011815e 0x28bc00740779022) (w 0x2c02b804280ff 0x51402a80728087 0x15c29c833102ce 0x15600580590086)) (q (w 0xce408d801516a1 0x14e402a81d50bda 0x15c02c80430662 0x5630585fd0016) (w 0x122005c60b0015 0xda021c00b002a 0xde2fe80430c16 0x164089812102cd)))))) (q (q (q (q (q (w 0xdc00583310bfa 0x4bc0334037801e 0x53c2fe8059006e 0x18340058167002a) (w 0x97412f81ec8017 0x245a00ac5d10d8e 0x5201bc2550a32 0x5605784530436)) (q (w 0x1ebc57380ab0fdd 0x207c2a480439592 0x2582024c81903d6 0x15600587a50416) (w 0x177418980150919 0x1e5200ac0f30586 0x3cc00a879f1706 0x274007401580aa))) (q (q (w 0x126005804880ab 0x2aa41f5820703e1 0x258c44489530712 0x2c3dd8b11157a) (w 0x37c0f684ae80af 0x29f444a89f30d5a 0x1162039c1810d2a 0x8642e84081849e)) (q (w 0x1582042ca7d112a 0x5a45648959040e 0x1a4454788d50392 0x840a986b50cbe) (w 0x1c4c229825f071e 0x137c05787070ba2 0x21e00582c30d2a 0x5ea042c6950109)))) (q (q (q (w 0x37c34681410732 0x2ac154404f809e 0x95417080a48113 0xdbc0828170811f) (w 0x16cc56787cb0c3a 0x157c07986b30dba 0x9343ea8a530bbe 0x248c00587d30936)) (q (w 0x24600587d30f92 0x21441c80751095 0x1eca03ac00b0b9e 0x2b3c03a40939246) (w 0x16c3f4409f8122 0x27a052c00b0ffa 0x7fc0f8409f8c26 0x138c50382ed041a))) (q (q (w 0x17444b586ad0162 0x2c4434a846704fe 0x2c45288390f76 0x138c02382828153) (w 0x3cc0398092808f 0x2441d880a9159e 0xb8a039c613114a 0x1ce04f80730a2e)) (q (w 0x11e2e884e5008d 0x14b438080870f49 0x96403a87fd0fd2 0x216441c80c304b6) (w 0x2c42189890016 0x11c2e7808480eb 0x180c03a804794fa 0x2441d880730b66))))) (q (q (q (q (w 0x12ec18640738c26 0x9640d080c306de 0x13e4027800506fe 0xe40e28bb705da) (w 0x2cc452e821f0496 0x1ac3f780ab0f5e 0x38c330862901be 0x1bac53e80e10cda)) (q (w 0x207c3e288ed0e4e 0x16cc30188210016 0x1cc30988150762 0xe612787a4800b) (w 0x93c3cd404f8016 0x126c137845080e7 0x1d412780ba80eb 0xaa40d582c300e6))) (q (q (w 0x14309800d0122 0x24415482c3009e 0x13e3098005001a 0xaa4055806b0fdd) (w 0x1402787c5103e 0x85c3e140058016 0x13e00587d30f92 0x14407807f1071)) (q (w 0x11c039c00b0c26 0x1fe3098005009e 0x2163cd87010fe5 0x21424d807515b1) (w 0x1cc03ac2c300d6 0x1fc0068005009e 0x17644b7404f8c26 0x8403686b304fe)))) (q (q (q (w 0x29741c48035039e 0x2ac3d78b31043e 0x19b4071806b0fde 0x1bac39380e10d72) (w 0x207c3e28a7d11da 0x14b430188210016 0x1440085b30092 0x13c3e28613102a)) (q (w 0x207c03587ef0112 0x16005804f0f8a 0x59c24d8acf0919 0x113a010c00b0276) (w 0x97412f889503da 0x137c24d8a9b0ba2 0x93c49280f88093 0x394024816b0936))) (q (q (w 0x84005813b02ce 0x440b3404f820e 0x10a44fa8b7c8023 0x23e40d18b8b118e) (w 0xb84074873f0b9a 0x4e4047803d02ee 0x13c0a7801101f2 0x1240b5852304aa)) (q (w 0x4ec0b3849b020e 0x2c01080e50762 0x1c040e180668023 0x44c30980108043) (w 0x85c09d4011800a 0x59c0898011022a 0x460058613000a 0x82011c023020d))))))) (q (q (q (q (q (q (w 0x44c0838023049e 0x164008800d02ce 0x1630180050c26 0x2c002822d0fa5) (w 0x1c34143884a8023 0x2c00781db1602 0x174410d83a88043 0x9644be8007020a)) (q (w 0x2842db82090eae 0x290442888590fd2 0x1e00588b10402 0x140078021008e) (w 0x6ac15440218022 0x860088021001a 0x203c105815f00ad 0x2c002869500ba))) (q (q (w 0x1c0074023808e 0x840088023008e 0x93c00a4007800a 0x1c03282a902be) (w 0x2c0108011000a 0x27545278374800f 0x1874099840d033a 0x6a42f584df0b0e)) (q (w 0x216442189bd0bda 0x2c44d850910a2 0x93c31c4015808e 0x4400682a90586) (w 0x540058005000e 0x181400280070022 0x26c25f8482800f 0x49c34b846707ae)))) (q (q (q (w 0x173c27182ed0b6e 0x29740e980e101be 0x2cc441089f31592 0xc5405586050f5e) (w 0x2dc453e85dd0fde 0x1bac26788e300d6 0x2c40f87c50aa6 0xae403589a28023)) (q (w 0x206c27e80110582 0x1c40f87c5000a 0x280c02140118016 0x207c40d85530022) (w 0x2c00280070f8a 0x1f244d987ce800f 0x3fa008c00b0fa6 0x51c18486510d36))) (q (q (w 0xcac1c7899d1552 0xe3452b844f0792 0x286c10082871482 0x440078695090e) (w 0x1c41c88510e0e 0xe200ac00b000a 0x5400682a90586 0x2c00280070022)) (q (w 0x860238010802b 0x5401080750019 0x1a2c00280070022 0x1e0058005000e) (w 0x44c005810d0275 0x160038005028a 0x195c32281510131 0x1a22003c0e101c6))))) (q (q (q (q (w 0x13ec2e181cb076e 0x12541908203048e 0x43c2db82cb1396 0x3647185530bba) (w 0x7ea003c035000d 0x67a008c33d1576 0xcf40b08adf04c6 0x384190865f04c2)) (q (w 0x22a40a182ae802b 0x2c14d884a8043 0xdbc0f380188047 0x2a5426f8489085e) (w 0x6e188801a806b 0x157c13e4039806a 0x10e00587fc807b 0x203a023c00b0f75))) (q (q (w 0x2c42c40498016 0x15e0058838809f 0x214202ec00b1085 0x2c40f40658016) (w 0x1ae00587a480cf 0x1fa2036c00b0275 0x2c09f40738016 0x1fe005884a80eb)) (q (w 0x2c4a042c00b0e0d 0x2c58040878016 0x23e0058b1c8113 0xf0a048c00b1539) (w 0x2c59040938016 0x26e00589288133 0xbfa04fc00b16d9 0x2c43a40a18016)))) (q (q (q (w 0x2be0058a6e8153 0x2d32058c00b1571 0x2c5d540b38016 0x2de0058b34816b) (w 0x82a05dc00b0831 0x2c10940c58016 0x326005858e818f 0x11c2067c00b0be9)) (q (w 0x2c2b640d58016 0x396005850881b3 0xd6a074c00b079d 0x2c2b740f58016) (w 0x3ee005827281f3 0x9203ec00b00f9 0x2c02f40258016 0x3f60058b9a80bf))) (q (q (w 0xa207fc00b0335 0x7941e5400b8016 0xd2417e40298b5e 0x25fc03089408203) (w 0x122c010406194f6 0x2fc0ac4021896a 0x1acc52988b5007e 0x122c25a85eb0286)) (q (w 0xeb417289de807f 0x205205fc44708ca 0xdc427541078916 0x843f9410994ce) (w 0x43635b87f28217 0x38419781930b81 0xa416989dc8223 0xb3c3af802506aa)))))) (q (q (q (q (q (w 0x176c24888148053 0xd0400c411593a2 0x45e1aa888c8033 0x20ea08cc26b0009) (w 0x42c3ff411b806a 0x48624582388217 0x22a091cadf0b21 0x4be01c8831096a)) (q (w 0x177c00f86b30209 0x16cc30e89230186 0x1fd43f787f3011e 0x3a09ac11901fa) (w 0x9e400740398072 0x20c440b8777026f 0x16cc09a889b0072 0xcfc01e81268273))) (q (q (w 0x248c53383710186 0x4e404f80a10132 0x113a01ec89b026a 0x286c04e846104f6) (w 0x70426f8b6b001e 0x2114410883b0ffe 0x6e201ec89b007a 0x8fc0334139871e)) (q (w 0xf402e804f00ae 0x4ee30980fc807b 0x267c188813907dd 0x137c5b585db0bba) (w 0xf401c813a8273 0x124409c413b9136 0x4e626f8b550bb6 0x4e42a9861310a5)))) (q (q (q (w 0x226c09d88210ffe 0xb209cc03d099e 0x12442908461014e 0x4ee165800e805b) (w 0x211437b8613107e 0x4e601e81390fea 0x3944de806f0bd9 0x1402e804f0c26)) (q (w 0xc2a01ec139007a 0x1544130806f9576 0x4d409781090fbe 0x226430e8b6b0912) (w 0x48a084c03d09be 0x10ac3938a5304c2 0x205c54a849b14ce 0x4243fa88310fc2))) (q (q (w 0x2ecc3f54109807a 0x424091c8450ffe 0x11ac2904109807a 0x3c097c1190b0a) (w 0x137c5b5889b0fde 0x4d444d8038826b 0x23040374039885e 0xcf4130808b15be)) (q (w 0x272037c7f50fc2 0x1bc54a808b805a 0xe437b87f5102e 0x48c08484cf007a) (w 0x2ecc0394039807a 0xf402e804300df 0x46409040398072 0x1b8404e87da807b))))) (q (q (q (q (w 0x600c80d30002 0x4262f688a91475 0x20600289010101 0x48637082cb0fc9) (w 0x48e3ef86e10079 0x56c16c846901d5 0x2dac19040eb800a 0x180c01c41358232)) (q (w 0x4f604e87968273 0x2012017c02f0009 0x2d209fc80b1396 0x4e4007848b013a) (w 0x3c08a84751136 0x206a0a1c0d30272 0x17a0a3c6ff013a 0x121c22780c5005e))) (q (q (w 0x10c01c800f00ce 0x2602017c14300ae 0x99c1b382ef06fa 0x38c34b8003050a) (w 0x148422783e901be 0x299c44e80b5040e 0x3cc29684750916 0x43444d8099022a)) (q (w 0x2352001c139001e 0x54c0c786910746 0x3ec230838f012e 0x19c02e808500be) (w 0x113c1c680a7000a 0x3c03384870016 0x10c035806500ae 0x4e401c802f0006)))) (q (q (q (w 0xc30280388007 0x2e03480048007 0xbe0018acf08e5 0x2fa01cc5970005) (w 0xe402fc02b0a2e 0xbe0028003005e 0x11d201cc2cb1035 0x76c07a8115007a)) (q (w 0x22d4007802f0006 0x26645a82ca80d3 0xf43f982cb1069 0x101c09040bf81ea) (w 0x2082071c0030dda 0x38c06e410d90d2 0x3c0178003075a 0xe43f7406980d2))) (q (q (w 0x124424640399042 0x1a445a800f0072 0x124401c402f805e 0x181408a4069916a) (w 0x46400781b501bb 0x45411b89b681c7 0x18142cf836b0273 0x3cc06e4143801e)) (q (w 0xeb4172814301bb 0xc01780e3001e 0x461308010805f 0xe5409540e38fca) (w 0x1fe43f687ef0a5e 0x4642ed85dd021e 0x2a5400341438ece 0x41e2488106800f))))))))) (q (q (q (q (q (q (q (w 0xfe410803f1029 0x81c01f812d0115 0x45408581070bbe 0x1eba01fc00309fa) (w 0x200441087ef000e 0xbc2488497092a 0x184c01f40078232 0x180c2d9800f052e)) (q (w 0x1fbc00887da807f 0x42e00184fd1042 0x16cc27e801105b5 0x124438f8b8f0922) (w 0xbc01f852d0216 0x3c2d980030c06 0x214c07187f8807f 0x432071c00309fa))) (q (q (w 0x3c29680e30132 0x2d451784748133 0x2d609f8107022a 0x57c0a180990c0a) (w 0xbc01f800f037e 0xb2402640e38006 0x264376404d800a 0xc01f804d001e)) (q (w 0x181409c850e8133 0x2b402680990b3e 0xfc001800f01c6 0x154c283403f805e) (w 0xe637580388133 0x1fdc2708b5b0269 0x141c24685dd021e 0xe4c00a40e381e6)))) (q (q (q (w 0x2ec0e08b3d0e96 0x177428385db0136 0xc3c309811901e6 0x13f407185dd0622) (w 0x6fc01f80f3005e 0xc28c800b0006 0x257c00088208017 0x3cc00781150922)) (q (w 0x4f2000c08d0e76 0x4007848b000e 0x3cc2838003011a 0xfc017800b01c6) (w 0x176c034800e8003 0x601f80f30002 0x4007803f01b9 0xe445880be8003))) (q (q (w 0x138417985d0800f 0x12d424380bd1152 0x165c02f400b80ae 0x10c001800f0016) (w 0x403385b3009e 0x81400e400b800a 0x1040538037008e 0x1242d9808500d6)) (q (w 0x28bc3198081018a 0x1240628b23018e 0x98443f8010802b 0x3c07d801500e6) (w 0x13f4033800b0092 0x16cc02780430006 0x63c535400b8002 0x1cc43281610ae2))))) (q (q (q (q (w 0x3a41dd8a728023 0x56032807f016e 0x5400282c90095 0x2c02780430006) (w 0x10c00180110002 0xa008c001009e 0x2c0328023009a 0x63200ac001009e)) (q (w 0x23042b880710cc6 0x21c13088651576 0xc488801500e6 0x194008804f0086) (w 0x180c005c0010016 0x1b3c43f807e8023 0x7cc07840158a3e 0x90c031806700a2))) (q (q (w 0x30419d80f907e6 0xf440d289f70a7a 0x65402b818f046e 0x138c302859f14d6) (w 0x2142e88461016e 0x10c0398261001e 0xc015806b075a 0x98400a80050002)) (q (w 0xc005858b00e6 0xe00080110086 0xc024860501f5 0x3a000c0010016) (w 0xe14b87f30042 0x23c06b8105003d 0xc40a4842b0fde 0x1f5c39984df0186)))) (q (q (q (w 0x1b943ff87f30006 0x4642d980010fea 0x1e6c53380348007 0x2e36a879d0f4e) (w 0x126c359861d0209 0x1e6c16387970cea 0x4608c879d0f4e 0x173200ac54313a1)) (q (w 0x77a00ec4410b2a 0x7200fc0050796 0xb200ac48d002a 0x5440a86f3152a) (w 0x93c00781070022 0x9540df82970a46 0x460f2801f0802 0x1da00ac11b1061))) (q (q (w 0x3c00d8015007a 0xc00080111136 0x1ecc162879a8023 0xf416287bc802b) (w 0x2e44d80150016 0x208400ec8a91029 0x34c110809d0672 0x3c002889b0016)) (q (w 0x2e00180010022 0x10ec22b8b550089 0x2e1441084df16d6 0x226c42281c10fd6) (w 0x30c1ab40118232 0x299c3ce86d50043 0x1b84010402386e2 0xdc401182bd0fc2)))))) (q (q (q (q (q (w 0xaf43cd402194ce 0xe2c01080238fbe 0x441ee801c8043 0x3c44d801b013a) (w 0x401080d3004e 0xe002800b0006 0x2e3d982bb0fbd 0xcc01e82c50db1)) (q (w 0x1e4c15e87d68023 0x761c080048037 0x8600082b30102 0xae3ed82bd0f2d) (w 0x492001c6130005 0x15c02782210672 0x1bc0408003000a 0xb6001804300ba))) (q (q (w 0xb1402382b30039 0xc000802d00d6 0x7607d80488007 0xb602382c500d5) (w 0xacc00985990889 0x2052009c0030002 0xc604e802f807a 0x1e400281a700f5)) (q (w 0xe00180010566 0xd603982bd00d5 0xde02382bb00e5 0xdc1ed8011001d) (w 0x400980030016 0xaf43ec40038c26 0x12d401e80fe8023 0x3d404f889b001e)))) (q (q (q (w 0x15c41f340138006 0x3d44d883390bda 0x4e00280130006 0xd4003c007001d) (w 0x4c0018001004e 0xc003403f800a 0x244420a83be8083 0x19406783711182)) (q (w 0x21c0338049018a 0x34c059804100ae 0xfc00980f5037e 0xaf4091403f8006) (w 0x238c15f40338066 0xd4011802b0936 0x4c0018001007e 0x3da010c0210027))) (q (q (w 0x137c21781310332 0xcf4522833f044a 0x8e08c88c312fa 0xe542a9812b0bb9) (w 0xfe08c883f0a5e 0x291401f80231751 0x6c00040239136 0x1bfc02a881a8037)) (q (w 0x4ea01fc00301a6 0x6fc0a1803f0132 0xfe002800302ae 0x238c18884a30255) (w 0x2e1442985530bba 0xc01f87ff1042 0x1408c8157037e 0xbec0fc89ae807f))))) (q (q (q (q (w 0x2c8c082847901be 0x3c00c863312a6 0x9842f788931182 0x19c06280650092) (w 0x10c0278073010e 0x55c010803f010a 0x34200cc0050006 0x128c09583950022)) (q (w 0x154c47185dd094a 0x46415f802b006a 0x1a8c2bf84368023 0xcbc07085bd0b86) (w 0x128c18785071222 0x238c1d885dd094a 0x6c15f80110aa6 0x641c580350056))) (q (q (w 0x6fc00984cf0042 0x15a2008c0030002 0x3343c68339115e 0x41598027144a) (w 0x4e002800301ea 0x289419c8109001d 0xc07a80010566 0x644fe850c8033)) (q (w 0x289419c85ed0ae2 0x2b407a80010566 0x4e00180130022 0xdc0058033001d) (w 0x3d400880010026 0x1c016400b8006 0xc00880010016 0x32415d8022800f)))) (q (q (q (w 0x13141ed80370152 0x407e80a10102 0x1c26780110006 0x204003400b800a) (w 0x6c414483788027 0x14004828b046a 0x15c443281208013 0x3c00483af0a1a)) (q (w 0x3ac07680790196 0x2c003815b08d2 0xdc1ed81af0566 0x9c056873b0002) (w 0x1400180110026 0x2a54458808a800f 0xe00186ed0072 0x263d082c50f6d))) (q (q (w 0x1c0168003001d 0x1eba001c0110002 0xb143cb40079666 0x41c5da400b8f5e) (w 0x2774301800f0c0a 0x14c1aa801f05a6 0x3644de40118006 0x7c4ee801100ba)) (q (w 0x63c1aa805305a6 0xc08b8603012e 0x180c0014011800a 0x181405a800e8027) (w 0x140ab80130006 0x41c47181468033 0x28bc02b401b801e 0x19c02480218c0a))))))) (q (q (q (q (q (q (w 0x55c001800f0032 0x180c15f4019800a 0xd4015849111c6 0x640088003001e) (w 0x4c00d40118002 0x4e001860501a6 0x4009878b006d 0x4e00280110006)) (q (w 0x122c30188e30011 0xc016800f002a 0x181400080110026 0xc441040018006) (w 0x184c00788b5013a 0x9a001c60301a6 0x1400086030e02 0x24309801c8013))) (q (q (w 0x21a40a340038006 0x405580d3001e 0xe9c1dc40098006 0x444347857f0b6a) (w 0x2942ab81bd1126 0x2bc528838909fa 0x2c8c051829502ea 0x13c0078633018e)) (q (w 0x6fc16c831d05d6 0x3140018065010a 0x2ac0ab80090092 0x3a008c0050002) (w 0x2402480110042 0x1400081570156 0x4600180748013 0x32009c0990dfd)))) (q (q (q (w 0x1bac3d78821000e 0x3c0a388690232 0x406980110206 0x1e00280030012) (w 0xa541bc80b90539 0xd3c57880950462 0x1416c831d1156 0xc00480750023)) (q (w 0x116c02440158002 0x56c08180270e76 0x440038067002a 0x416c80030012) (w 0xc740024003800a 0x2614a8004800f 0x12008c2c90009 0x2bc400240159156))) (q (q (w 0x1ebc08c800c800b 0x12fc1a285ee801b 0x5c1f4812e8033 0xbac2ef844f040e) (w 0x3c00bc4910002 0x1200dc0010156 0x36a002c34b03d2 0x6e00080ab0036)) (q (w 0x5e24880170bb5 0xbc410401d801e 0x3c30980170dd6 0x18144e081148043) (w 0x206a00ec00f003a 0x5c0058821001a 0x840018013001e 0x254004400b8036))))) (q (q (q (q (w 0x28a408080111726 0x2a004c0030002 0x74005400d8c06 0x4dc02b400b801a) (w 0x14b4005804f00ce 0xdd2006c6130b66 0x1034469861d13aa 0x39406a84ff0266)) (q (w 0x4175806501fe 0x2c02e84df009e 0x29ec4ea80608023 0x41758489137a) (w 0x24c00584df009e 0x44006807f009e 0x15a008c00b00ba 0x4003804f0252))) (q (q (w 0x22009c00b00ce 0x26000800700b6 0x2c8c05381bd0561 0x1ac04280c5018e) (w 0x5e00580670006 0x22e403c8a470ab1 0x4140938909002e 0x1cc00c88930b6e)) (q (w 0x194009800f0012 0x13c0018005001a 0x4400080070016 0x3630980128013) (w 0x89c0fb81630295 0x3a4150894914e6 0x3403280b10122 0x4175800900fe)))) (q (q (q (w 0x180c004c00b009e 0x20c00f8072801b 0x12c425984b713ba 0x19c02b807d090e) (w 0x14302807f001e 0x54077834f00fe 0xbf40ee84630002 0x137c0008007069e)) (q (w 0x34032800900ba 0x12c403e40058016 0x54302811d01de 0x1600480050002) (w 0x10dc08f848714a9 0x16f42e185770af2 0x1a940fe86250076 0x9941e2814101ce))) (q (q (w 0x1cc0b2838f0722 0x2c4048886f10fe 0x1403f80250112 0x21400082eb030a) (w 0x1ac520800d00ca 0x3c00580670006 0xa401a40058012 0x2c0008005005a)) (q (w 0x1b4000c0090006 0x16401e81668007 0x400788b50006 0x512002c6030c26) (w 0xa002c0050002 0x44a002c0050aa6 0xc00780050e1a 0x2)))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h32 h44 h50 h52 h58 h59 h61 h64 h96 h105 h107 h114 h122 h123 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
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
  have u106 := (R u121 (R u107 (R u105 Z2093 105) 107) 121)
  have u109 := (R u121 (R u107 (R u105 Z2102 105) 107) 121)
  have u97 := (R u121 (R u107 (R u105 Z2104 105) 107) 121)
  have u73 := (R u121 (R u107 (R u105 Z2106 105) 107) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2467024 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4102 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1073 6),Z1958,(R u128 Z3298 128)⟩,⟨(R u71 Z312 71),(R (R Z1292 u58 58) u154 154),(R (R (R Z2301 u41 41) u61 61) u173 173),Z3610⟩,⟨(R u6 Z641 6),(R Z1478 u125 125),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3932⟩,⟨(R u50 Z860 50),(R u1 Z1653 1),Z2815,Z4009⟩⟩,⟨⟨⟨Z88,(R Z4122 u106 106),Z88,Z88⟩,(R u7 Z1118 7),(R u71 Z2002 71),Z3323⟩,⟨(R (R Z391 u41 41) u137 137),(R (R Z1345 u59 59) u155 155),Z2345,Z3689⟩,⟨Z686,(R u96 Z1510 96),Z2691,Z3949⟩,⟨Z924,Z1746,Z2844,Z4028⟩⟩,⟨⟨⟨Z189,Z4155,Z189,Z189⟩,(R u71 Z1156 71),Z2043,Z3388⟩,⟨Z477,Z1390,(R Z2404 u43 43),Z3825⟩,⟨(R u71 Z729 71),Z1550,(R (R Z2752 u113 113) u125 125),Z3971⟩,⟨Z952,Z1828,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4049⟩⟩,⟨⟨(R u70 Z279 70),(R u57 Z1229 57),(R u107 Z2214 107),Z3501⟩,⟨Z555,(R u96 Z1418 96),(R u57 (R u50 Z2493 50) 57),Z3909⟩,⟨(R u1 Z795 1),Z1578,Z2777,Z3987⟩,⟨(R Z1027 u5 5),(R u6 Z1918 6),(R (R (R Z3183 u58 58) u61 61) u190 190),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4108,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1086 70),(R u7 Z1973 7),(R u128 (R u96 Z3303 96) 128)⟩,⟨(R u7 (R u6 Z316 6) 7),Z1312,Z2331,Z3633⟩,⟨(R u6 Z648 6),Z1486,Z2630,Z3936⟩,⟨Z876,(R u50 Z1696 50),Z2823,Z4013⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4136 u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1126 7),Z2011,Z3353⟩,⟨Z431,(R (R Z1370 u89 89) u123 123),Z2353,Z3742⟩,⟨(R u7 Z697 7),Z1514,(R Z2695 u114 114),Z3955⟩,⟨Z929,(R u107 Z1777 107),Z2849,Z4032⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4159,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1184 u32 32),Z2059,Z3424⟩,⟨Z506,(R u96 Z1402 96),(R u107 Z2425 107),Z3896⟩,⟨Z739,(R u96 Z1561 96),(R u50 Z2758 50),Z3975⟩,⟨(R (R Z976 u52 52) u148 148),Z1848,(R u128 Z2900 128),Z4055⟩⟩,⟨⟨(R u7 Z287 7),(R u57 Z1235 57),(R u107 Z2256 107),Z3524⟩,⟨Z577,Z1425,(R u57 Z2502 57),Z3916⟩,⟨(R u1 Z806 1),(R u128 (R u96 Z1620 96) 128),Z2787,(R Z3993 u106 106)⟩,⟨Z1045,(R u6 Z1924 6),Z3231,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4112,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1095 70),(R u7 Z1978 7),(R u128 (R u96 Z3309 96) 128)⟩,⟨(R u71 (R u70 Z342 70) 71),(R (R Z1319 u89 89) u122 122),Z2335,Z3644⟩,⟨(R u70 Z661 70),Z1491,(R (R Z2644 u113 113) u123 123),Z3941⟩,⟨Z900,Z1704,Z2832,Z4017⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4141,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1139 71),Z2023,Z3375⟩,⟨Z440,(R (R Z1374 u89 89) u123 123),Z2382,Z3756⟩,⟨(R u7 Z704 7),(R u96 Z1520 96),Z2707,(R Z3961 u109 109)⟩,⟨Z937,Z1799,Z2857,(R Z4039 u109 109)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4163,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u96 Z1200 96),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3445⟩,⟨(R Z521 u73 73),(R u96 Z1407 96),Z2450,Z3901⟩,⟨(R Z763 u32 32),(R u96 Z1565 96),Z2762,Z3979⟩,⟨Z984,Z1852,(R (R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61) u185 185),Z4060⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1274,Z2267,Z3548⟩,⟨Z590,Z1439,(R u50 Z2551 50),(R Z3922 u109 109)⟩,⟨(R u65 Z830 65),(R u128 (R u96 Z1626 96) 128),Z2806,Z3999⟩,⟨(R Z1054 u69 69),(R u70 Z1940 70),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z4081 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4118 u106 106),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1105,(R u71 Z1994 71),Z3318⟩,⟨(R u1 Z370 1),Z1327,Z2340,Z3663⟩,⟨(R u70 Z670 70),(R Z1503 u32 32),Z2680,Z3945⟩,⟨Z913,Z1715,Z2838,(R Z4023 u109 109)⟩⟩,⟨⟨⟨Z163,Z4145,Z163,Z163⟩,(R u71 Z1150 71),Z2034,Z3382⟩,⟨Z459,Z1379,Z2390,Z3820⟩,⟨(R u71 Z720 71),Z1534,(R (R Z2725 u61 61) u181 181),Z3967⟩,⟨Z947,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2869,Z4045⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4167,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u57 Z1220 57),(R u107 Z2203 107),Z3472⟩,⟨(R (R Z551 u44 44) u140 140),(R u96 Z1413 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3905⟩,⟨(R u96 Z781 96),(R u96 Z1570 96),Z2767,Z3983⟩,⟨Z1002,(R (R (R Z1900 u69 69) u97 97) u109 109),Z3178,Z4065⟩⟩,⟨⟨(R u71 Z308 71),Z1281,Z2280,Z3602⟩,⟨(R (R (R Z628 u69 69) u73 73) u109 109),(R (R Z1453 u61 61) u157 157),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3928⟩,⟨(R u50 Z849 50),(R u96 Z1634 96),Z2810,Z4005⟩,⟨(R u6 Z1065 6),(R u70 Z1947 70),(R (R Z3263 u123 123) u125 125),Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4104 u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1074 6),(R u7 Z1965 7),(R u128 (R u96 Z3299 96) 128)⟩,⟨(R u71 Z313 71),(R (R Z1293 u58 58) u154 154),(R (R (R Z2302 u41 41) u61 61) u173 173),Z3611⟩,⟨(R u6 Z642 6),(R (R Z1479 u89 89) u125 125),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3933⟩,⟨(R u50 Z863 50),(R (R Z1661 u41 41) u161 161),Z2817,Z4010⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4132 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1120 7),(R u71 Z2003 71),Z3328⟩,⟨Z421,(R (R Z1346 u59 59) u155 155),Z2346,Z3690⟩,⟨(R u7 Z691 7),(R u96 Z1511 96),Z2692,Z3950⟩,⟨Z925,(R Z1768 u43 43),Z2845,Z4029⟩⟩,⟨⟨⟨Z190,Z4156,Z190,Z190⟩,Z1158,Z2048,Z3390⟩,⟨Z480,Z1391,(R u107 Z2413 107),Z3854⟩,⟨(R u71 Z730 71),Z1552,Z2753,Z3972⟩,⟨(R Z972 u148 148),Z1837,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4051⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z1231 57),(R (R u107 Z2221 107) u123 123),Z3505⟩,⟨Z564,(R u96 Z1419 96),(R u57 (R u50 Z2496 50) 57),Z3910⟩,⟨(R u1 Z798 1),Z1579,Z2781,Z3988⟩,⟨Z1039,(R u6 Z1920 6),(R u128 Z3198 128),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4109,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1089 70),(R u7 Z1974 7),(R u128 (R u96 Z3305 96) 128)⟩,⟨(R u7 (R u6 Z317 6) 7),(R Z1316 u89 89),Z2332,Z3635⟩,⟨(R u6 Z650 6),Z1487,Z2639,Z3937⟩,⟨(R Z894 u114 114),Z1698,Z2824,Z4014⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4137 u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1127 7),Z2017,Z3357⟩,⟨Z433,(R (R Z1371 u89 89) u123 123),Z2354,Z3743⟩,⟨(R u7 Z700 7),Z1516,(R Z2699 u114 114),Z3956⟩,⟨Z931,Z1778,Z2850,Z4033⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4160,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1187 u32 32),Z2061,Z3425⟩,⟨(R u107 Z507 107),Z1403,(R u107 Z2427 107),Z3897⟩,⟨Z746,(R u96 Z1562 96),(R u50 Z2759 50),Z3976⟩,⟨(R (R Z977 u52 52) u148 148),Z1849,(R u128 Z2903 128),Z4057⟩⟩,⟨⟨(R u7 Z295 7),Z1269,(R u107 Z2257 107),Z3545⟩,⟨Z578,Z1428,(R u57 Z2503 57),(R Z3917 u106 106)⟩,⟨(R u1 Z811 1),(R u96 Z1621 96),Z2788,(R Z3994 u106 106)⟩,⟨Z1048,(R u6 Z1925 6),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z4114 u106 106) u109 109),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1100 70),(R u71 Z1988 71),(R u128 (R u96 Z3310 96) 128)⟩,⟨(R u71 (R u70 Z343 70) 71),(R (R Z1320 u89 89) u122 122),Z2336,Z3645⟩,⟨(R u70 Z664 70),Z1499,(R (R Z2646 u113 113) u123 123),Z3942⟩,⟨Z902,(R u50 Z1705 50),Z2833,Z4018⟩⟩,⟨⟨⟨Z141,Z4142,Z141,Z141⟩,(R u71 Z1142 71),Z2025,Z3376⟩,⟨Z442,Z1375,Z2384,Z3757⟩,⟨(R u7 Z706 7),(R u96 Z1523 96),Z2713,(R Z3962 u109 109)⟩,⟨Z939,Z1800,Z2859,Z4040⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4164,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1202,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3446⟩,⟨Z527,(R u96 Z1408 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3902⟩,⟨(R u96 Z771 96),(R u96 Z1566 96),(R u50 Z2764 50),Z3980⟩,⟨Z998,Z1860,Z3052,Z4061⟩⟩,⟨⟨(R u71 Z301 71),Z1275,Z2268,Z3550⟩,⟨Z599,Z1440,(R u50 Z2560 50),Z3923⟩,⟨(R (R Z840 u89 89) u113 113),(R u128 (R u96 Z1628 96) 128),Z2807,Z4000⟩,⟨Z1057,(R u70 Z1941 70),(R u128 Z3245 128),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4119 u106 106),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1110,(R u71 Z1997 71),Z3319⟩,⟨(R u1 Z373 1),Z1333,Z2341,Z3665⟩,⟨(R u70 Z673 70),(R Z1505 u32 32),Z2681,Z3946⟩,⟨Z916,(R (R (R Z1743 u97 97) u106 106) u114 114),Z2839,Z4024⟩⟩,⟨⟨⟨Z164,Z4146,Z164,Z164⟩,(R u71 Z1152 71),Z2035,Z3384⟩,⟨(R (R Z469 u73 73) u106 106),Z1384,Z2392,Z3821⟩,⟨(R u71 Z723 71),Z1545,(R (R Z2747 u113 113) u125 125),Z3968⟩,⟨Z948,(R (R (R Z1823 u44 44) u52 52) u164 164),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4046⟩⟩,⟨⟨(R u70 Z276 70),(R u57 Z1223 57),(R u107 (R u105 Z2207 105) 107),Z3489⟩,⟨(R (R Z552 u44 44) u140 140),(R u96 Z1414 96),(R u128 Z2469 128),Z3906⟩,⟨(R u96 Z784 96),Z1571,Z2768,Z3984⟩,⟨Z1003,Z1905,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R Z4066 u106 106)⟩⟩,⟨⟨(R u71 Z309 71),Z1283,(R (R (R Z2297 u41 41) u61 61) u173 173),Z3603⟩,⟨(R (R (R Z631 u69 69) u73 73) u109 109),(R (R Z1454 u61 61) u157 157),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3929⟩,⟨(R u50 Z854 50),(R u1 Z1644 1),Z2811,Z4006⟩,⟨(R u6 Z1067 6),(R u70 Z1949 70),(R u128 Z3293 128),Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4105,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1076 6),(R u7 Z1967 7),(R u128 (R u96 Z3300 96) 128)⟩,⟨(R u71 (R Z314 u69 69) 71),(R (R Z1294 u58 58) u154 154),Z2329,Z3613⟩,⟨(R u6 Z644 6),(R (R Z1480 u89 89) u125 125),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3934⟩,⟨Z866,Z1693,Z2820,Z4011⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4134 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1122 7),(R u71 Z2004 71),Z3351⟩,⟨Z424,(R (R Z1347 u59 59) u155 155),Z2348,Z3691⟩,⟨(R u7 Z694 7),Z1512,Z2693,Z3951⟩,⟨Z926,(R Z1771 u43 43),Z2846,Z4030⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4157,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1163,Z2049,Z3415⟩,⟨(R Z496 u43 43),Z1395,(R u107 Z2414 107),Z3866⟩,⟨(R u71 Z732 71),Z1553,(R u50 Z2754 50),Z3973⟩,⟨(R (R Z973 u52 52) u148 148),Z1846,(R u128 Z2894 128),(R Z4052 u106 106)⟩⟩,⟨⟨(R u7 Z285 7),(R u57 Z1232 57),(R u107 Z2254 107),Z3517⟩,⟨Z574,(R u96 Z1420 96),(R u57 (R u50 Z2497 50) 57),Z3911⟩,⟨(R u1 Z800 1),Z1586,Z2782,Z3991⟩,⟨Z1041,(R u6 Z1921 6),(R (R Z3209 u122 122) u125 125),Z4073⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z4110,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,(R u70 Z1091 70),(R u7 Z1976 7),(R u128 (R u96 Z3306 96) 128)⟩,⟨(R u7 (R u6 Z318 6) 7),(R (R Z1317 u89 89) u122 122),Z2333,Z3641⟩,⟨(R u6 Z651 6),Z1488,(R (R Z2641 u113 113) u123 123),Z3938⟩,⟨(R Z896 u114 114),(R u50 Z1699 50),Z2829,Z4015⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4138 u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1129 7),Z2019,Z3372⟩,⟨Z434,(R (R Z1372 u89 89) u123 123),(R (R Z2377 u106 106) u109 109),Z3746⟩,⟨(R u7 Z701 7),(R u96 Z1518 96),Z2700,(R Z3957 u106 106)⟩,⟨Z933,(R u107 Z1780 107),Z2855,Z4034⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4161,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1189 u32 32),Z2135,Z3427⟩,⟨(R u107 Z510 107),Z1404,(R Z2432 u109 109),Z3898⟩,⟨Z752,(R u96 Z1563 96),(R u50 Z2760 50),Z3977⟩,⟨Z978,Z1850,Z2908,Z4058⟩⟩,⟨⟨(R u7 Z296 7),Z1270,(R u107 Z2258 107),Z3546⟩,⟨Z579,Z1431,(R u50 Z2547 50),(R Z3918 u106 106)⟩,⟨(R u65 Z821 65),(R u128 (R u96 Z1622 96) 128),(R Z2802 u114 114),(R Z3997 u109 109)⟩,⟨(R Z1051 u69 69),(R u70 Z1935 70),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4115 u106 106),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1102 70),(R u71 Z1991 71),(R u128 Z3311 128)⟩,⟨(R u71 (R u70 Z344 70) 71),(R Z1321 u122 122),Z2337,Z3651⟩,⟨(R u70 Z667 70),Z1500,Z2678,Z3943⟩,⟨Z905,(R u50 Z1707 50),Z2835,Z4020⟩⟩,⟨⟨⟨Z161,Z4143,Z161,Z161⟩,(R u71 Z1146 71),Z2028,Z3378⟩,⟨Z443,Z1377,Z2385,Z3813⟩,⟨(R u71 Z714 71),Z1525,(R (R Z2721 u61 61) u181 181),Z3963⟩,⟨Z942,Z1806,Z2862,Z4043⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4165,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u96 Z1207 96),(R (R (R Z2142 u41 41) u58 58) u170 170),Z3469⟩,⟨Z532,Z1410,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3903⟩,⟨(R u96 Z775 96),(R u96 Z1567 96),(R u50 Z2765 50),Z3981⟩,⟨Z999,(R Z1874 u5 5),(R (R Z3102 u122 122) u123 123),Z4062⟩⟩,⟨⟨(R u71 Z302 71),Z1277,Z2269,Z3581⟩,⟨(R Z601 u5 5),(R (R Z1450 u61 61) u157 157),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3924⟩,⟨Z845,(R u128 (R u96 Z1629 96) 128),Z2808,Z4003⟩,⟨(R u6 Z1060 6),(R u70 Z1944 70),(R u128 Z3246 128),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4120 u106 106),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1113 7),(R u71 Z1999 71),Z3320⟩,⟨(R u1 Z376 1),Z1336,Z2342,Z3668⟩,⟨(R u70 Z676 70),(R u96 Z1508 96),Z2682,Z3947⟩,⟨Z919,(R (R (R Z1744 u97 97) u106 106) u114 114),Z2840,Z4026⟩⟩,⟨⟨⟨Z187,Z4153,Z187,Z187⟩,(R u71 Z1153 71),Z2038,Z3385⟩,⟨(R (R Z472 u73 73) u106 106),Z1385,Z2396,Z3823⟩,⟨(R u71 Z726 71),Z1547,(R (R Z2748 u113 113) u125 125),Z3969⟩,⟨Z950,(R (R (R Z1824 u44 44) u52 52) u164 164),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4047⟩⟩,⟨⟨(R u70 Z277 70),(R u57 Z1225 57),(R u107 (R u105 Z2209 105) 107),Z3491⟩,⟨(R (R Z553 u44 44) u140 140),Z1415,Z2483,Z3907⟩,⟨Z787,Z1572,(R u50 Z2770 50),Z3985⟩,⟨Z1004,(R u6 Z1912 6),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R Z4068 u109 109)⟩⟩,⟨⟨(R u71 Z310 71),Z1286,(R (R (R Z2299 u41 41) u61 61) u173 173),Z3606⟩,⟨(R u6 Z635 6),(R (R Z1476 u89 89) u125 125),Z2594,Z3930⟩,⟨Z856,(R u1 Z1647 1),Z2813,Z4007⟩,⟨(R u6 Z1069 6),(R u70 Z1950 70),(R u128 (R u96 Z3294 96) 128),Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4107,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1077 6),(R u7 Z1968 7),(R u128 Z3301 128)⟩,⟨Z315,(R (R Z1295 u58 58) u154 154),Z2330,Z3632⟩,⟨(R u6 Z647 6),Z1481,Z2627,Z3935⟩,⟨Z873,Z1695,Z2821,Z4012⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4135 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1124 7),Z2005,Z3352⟩,⟨Z425,(R (R Z1348 u59 59) u155 155),Z2351,Z3696⟩,⟨(R u7 Z695 7),Z1513,(R Z2694 u114 114),Z3952⟩,⟨Z928,(R Z1772 u43 43),Z2847,Z4031⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4158,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1176,Z2054,Z3417⟩,⟨(R Z500 u43 43),(R Z1396 u32 32),(R u107 Z2415 107),Z3868⟩,⟨Z735,(R Z1555 u32 32),Z2755,Z3974⟩,⟨(R (R Z975 u52 52) u148 148),Z1847,(R u128 Z2896 128),(R Z4054 u109 109)⟩⟩,⟨⟨(R u7 Z286 7),(R u57 Z1234 57),(R u107 Z2255 107),Z3519⟩,⟨Z575,Z1421,(R u57 Z2499 57),Z3912⟩,⟨(R u1 Z804 1),(R u128 (R u96 Z1617 96) 128),Z2783,Z3992⟩,⟨Z1043,(R u6 Z1923 6),Z3211,Z4074⟩⟩⟩,⟨⟨⟨⟨Z35,Z4111,Z35,Z35⟩,(R u70 Z1093 70),(R u7 Z1977 7),(R u128 (R u96 Z3308 96) 128)⟩,⟨(R u7 (R u6 Z319 6) 7),(R (R Z1318 u89 89) u122 122),Z2334,Z3642⟩,⟨(R u6 Z653 6),Z1490,(R (R Z2642 u113 113) u123 123),Z3940⟩,⟨Z898,(R u50 Z1701 50),Z2830,Z4016⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4139 u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1130 7),Z2022,Z3373⟩,⟨Z437,(R Z1373 u123 123),(R (R Z2380 u106 106) u109 109),Z3754⟩,⟨(R u7 Z703 7),(R u96 Z1519 96),Z2704,(R Z3958 u106 106)⟩,⟨Z935,(R u107 Z1789 107),Z2856,(R Z4037 u106 106)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4162,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u96 Z1194 96),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z3443⟩,⟨(R u107 Z519 107),(R u96 Z1406 96),Z2435,Z3900⟩,⟨(R Z760 u32 32),(R u96 Z1564 96),Z2761,Z3978⟩,⟨Z979,Z1851,(R u57 Z2927 57),Z4059⟩⟩,⟨⟨(R u7 Z297 7),Z1272,(R u107 Z2259 107),Z3547⟩,⟨Z580,Z1434,(R u50 Z2548 50),(R Z3921 u109 109)⟩,⟨(R u65 Z824 65),(R u128 (R u96 Z1623 96) 128),(R Z2805 u114 114),(R Z3998 u109 109)⟩,⟨(R Z1053 u69 69),(R u70 Z1938 70),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R Z4079 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4117 u106 106),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1103 70),(R u71 Z1993 71),Z3317⟩,⟨(R u71 (R u70 Z345 70) 71),Z1322,Z2339,Z3661⟩,⟨(R u70 Z668 70),(R Z1502 u32 32),Z2679,Z3944⟩,⟨Z907,(R u50 Z1710 50),Z2837,(R Z4021 u106 106)⟩⟩,⟨⟨⟨Z162,Z4144,Z162,Z162⟩,(R u71 Z1148 71),Z2033,Z3380⟩,⟨Z446,Z1378,Z2386,Z3817⟩,⟨(R u71 Z717 71),Z1526,(R (R Z2722 u61 61) u181 181),Z3964⟩,⟨Z945,Z1812,Z2863,Z4044⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4166,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1212,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3470⟩,⟨Z538,(R u96 Z1412 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3904⟩,⟨(R u96 Z777 96),(R u96 Z1569 96),(R u50 Z2766 50),Z3982⟩,⟨Z1001,(R Z1875 u5 5),Z3158,Z4063⟩⟩,⟨⟨(R u71 Z303 71),Z1280,Z2278,Z3598⟩,⟨(R Z602 u5 5),(R (R Z1451 u61 61) u157 157),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3927⟩,⟨Z847,(R u128 (R u96 Z1633 96) 128),Z2809,Z4004⟩,⟨(R u6 Z1063 6),(R u70 Z1946 70),(R u128 Z3247 128),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4121 u106 106),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1116 7),(R u71 Z2000 71),Z3321⟩,⟨(R u1 Z379 1),(R (R Z1344 u59 59) u155 155),Z2343,Z3670⟩,⟨(R u70 Z677 70),(R u96 Z1509 96),Z2683,Z3948⟩,⟨Z921,(R (R Z1745 u106 106) u114 114),Z2843,Z4027⟩⟩,⟨⟨⟨Z188,Z4154,Z188,Z188⟩,(R u71 Z1155 71),Z2042,Z3386⟩,⟨Z474,Z1389,Z2398,Z3824⟩,⟨(R u71 Z727 71),Z1549,(R (R Z2751 u113 113) u125 125),Z3970⟩,⟨Z951,(R (R (R Z1825 u44 44) u52 52) u164 164),(R (R Z2883 u64 64) u184 184),Z4048⟩⟩,⟨⟨(R u70 Z278 70),(R u57 Z1226 57),(R u107 (R u105 Z2211 105) 107),Z3500⟩,⟨Z554,Z1416,(R u57 (R u50 Z2490 50) 57),Z3908⟩,⟨Z792,Z1573,(R u50 Z2771 50),Z3986⟩,⟨(R Z1025 u5 5),(R u6 Z1915 6),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z4069⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1291 u58 58) u154 154),(R (R Z2300 u61 61) u173 173),Z3609⟩,⟨(R u6 Z638 6),(R (R Z1477 u89 89) u125 125),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3931⟩,⟨(R u50 Z858 50),(R u1 Z1650 1),Z2814,Z4008⟩,⟨(R u6 Z1071 6),(R u70 Z1951 70),(R u128 (R u96 Z3297 96) 128),Z4089⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
