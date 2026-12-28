import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2475704 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3473779) (lf 548869) (lf 548869)) (lf 102815948431523) (lf 981897982156300482) (lf 139104127639725)) (node (node (lf 1695919) (lf 11275395112) (lf 1695919) (lf 1695919)) (lf 1532085) (lf 1531274456545771540) (lf 141303419347121)) (node (node (lf 13745439023113) (lf 119856968712216) (lf 13745439023113) (lf 13745439023113)) (lf 8389107757) (lf 51133398294557) (lf 3416479)) (node (node (lf 10805829785) (lf 126458065109076) (lf 10805829785) (lf 10805829785)) (lf 918844288368394372) (lf 1612349146651181126) (lf 3342663))) (node (node (node (lf 172037) (lf 3473789) (lf 172037) (lf 172037)) (lf 4094009381) (lf 15906513101) (lf 69826572574799)) (node (node (lf 10109185061857406386195) (lf 15436144742) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 4228309031) (lf 1540282755446259734) (lf 17181909208)) (node (node (lf 50031738724379) (lf 131952670539816) (lf 50031738724379) (lf 50031738724379)) (lf 4228341815) (lf 14832804045) (lf 3211535)) (node (node (lf 3557105701) (lf 136354072559706) (lf 3557105701) (lf 3557105701)) (lf 118210990497987) (lf 136904835915945) (lf 3490133))) (node (node (node (lf 40134926082057) (lf 12080021509) (lf 40134926082057) (lf 40134926082057)) (lf 4228259887) (lf 14027448519) (lf 140203907735759)) (node (node (lf 99516071190675) (lf 12080783412) (lf 99516071190675) (lf 99516071190675)) (lf 434217) (lf 119311441666201) (lf 139104060407996)) (node (node (lf 1946378261) (lf 102266795671606) (lf 1946378261) (lf 1946378261)) (lf 140200551833775) (lf 12913288357382577569822) (lf 3178785)) (node (node (lf 88859811084653856798556166) (lf 139654620758136) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1477224663142154308) (lf 13355938164705535475786) (lf 3514795))) (node (node (node (lf 1679517) (lf 15704342533) (lf 1679517) (lf 1679517)) (lf 16040583343) (lf 16174948553) (lf 62129856946257)) (node (node (lf 47832446984211) (lf 15704662122) (lf 47832446984211) (lf 47832446984211)) (lf 1414164371814563866) (lf 51133398278171) (lf 17249067261)) (node (node (lf 14832607389) (lf 128655343566906) (lf 14832607389) (lf 14832607389)) (lf 5570617411) (lf 811043) (lf 3391797)) (node (lf 128104447385737) (lf 8560262142083443769480) (lf 7315742797) (lf 3178861)))) (node (node (node (node (lf 9518817198302440767492) (lf 3375481) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129204361715875) (lf 5167996997) (lf 1135039063399415980)) (node (node (lf 270353) (lf 12214919222) (lf 270353) (lf 270353)) (lf 1499299) (lf 121510330671253) (lf 9445818464107210014896)) (node (node (lf 88520954912905) (lf 136349643374616) (lf 88520954912905) (lf 88520954912905)) (lf 103916399665325) (lf 68725718556701) (lf 3547567)) (node (node (lf 2617548835) (lf 138552693194836) (lf 2617548835) (lf 2617548835)) (lf 1630279) (lf 131407277777095) (lf 3490121))) (node (node (node (lf 1220741) (lf 3383707) (lf 1220741) (lf 1220741)) (lf 12684992683) (lf 8707854109071898132676) (lf 69826438324303)) (node (node (lf 10403111059) (lf 16107233392) (lf 10403111059) (lf 10403111059)) (lf 105015642742935) (lf 14497276054) (lf 68726792364093)) (node (node (lf 10404368998033204142098) (lf 100067638165556) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8523341871) (lf 16980353181) (lf 3326223)) (node (node (lf 99517145063587) (lf 131956831289446) (lf 99517145063587) (lf 99517145063587)) (lf 127008023060679) (lf 132506789159081) (lf 3424599))) (node (node (node (lf 7379454313395251101828) (lf 12482723845) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4228243495) (lf 16040714439) (lf 131407411994799)) (node (node (lf 117108525703317) (lf 12483436602) (lf 117108525703317) (lf 117108525703317)) (lf 8120606761) (lf 14564368537) (lf 210015244632126)) (node (node (lf 4093878293) (lf 119858981978166) (lf 4093878293) (lf 4093878293)) (lf 1144019321196298398) (lf 14832836769) (lf 3195173)) (node (lf 127005338443943) (lf 128106595147973) (lf 131407546245291) (lf 3457381))) (node (node (node (lf 385041) (lf 16643981317) (lf 385041) (lf 385041)) (lf 62125695688745) (lf 5704933443) (lf 1657386792661942320)) (node (node (lf 100615582834835) (lf 16644186232) (lf 100615582834835) (lf 100615582834835)) (lf 12819325099) (lf 12765570287955625000986) (lf 141304224751857)) (node (node (lf 6375596059) (lf 139650460008506) (lf 6375596059) (lf 6375596059)) (lf 111063963566275) (lf 7181459523) (lf 3424567)) (node (lf 1044928033423917192) (lf 58829979639883) (lf 8389533805) (lf 3162479)))) (node (node (node (node (lf 1204359) (lf 3473785) (lf 1204359) (lf 1204359)) (lf 1053937981860438178) (lf 6241787981) (lf 1957999)) (node (node (lf 1319057) (lf 13422878792) (lf 1319057) (lf 1319057)) (lf 837769598329962642) (lf 118761551593620) (lf 9445818463007429755056)) (node (node (lf 972861642219094152) (lf 100066832859176) (lf 972861642219094152) (lf 972861642219094152)) (lf 139100905971885) (lf 14832853197) (lf 3227913)) (node (node (lf 6644129827) (lf 128657222615126) (lf 6644129827) (lf 6644129827)) (lf 56630151028807) (lf 130857454854310) (lf 3342667))) (node (node (node (lf 188423) (lf 3506559) (lf 188423) (lf 188423)) (lf 15906250925) (lf 6376005711) (lf 110620845065368920025317422)) (node (node (lf 46730922074131) (lf 16912539772) (lf 46730922074131) (lf 46730922074131)) (lf 3691421721) (lf 14564384981) (lf 1711436585126035516)) (node (node (lf 120407194820755) (lf 117659824472116) (lf 120407194820755) (lf 120407194820755)) (lf 69823216705567) (lf 52232909938767) (lf 3227925)) (node (node (lf 810742502000967812) (lf 131957099724906) (lf 810742502000967812) (lf 810742502000967812)) (lf 127008023109831) (lf 1080992019110232232) (lf 3391835))) (node (node (node (lf 630813) (lf 14227767301) (lf 630813) (lf 630813)) (lf 11879702695) (lf 12396576851988690042896) (lf 140203773452463)) (node (node (lf 7822122132367603810436) (lf 14228267092) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 991257) (lf 16711885001) (lf 17181958382)) (node (node (lf 10537361557) (lf 136351656640566) (lf 10537361557) (lf 10537361557)) (lf 4228358193) (lf 120960776274080) (lf 3162407)) (node (lf 6715398561535624495238) (lf 128107132035269) (lf 1071986469458493610) (lf 3408231))) (node (node (node (lf 1302673) (lf 17046683653) (lf 1302673) (lf 1302673)) (lf 97318524526761) (lf 5839151123) (lf 132507192107217)) (node (node (lf 118209782161559) (lf 17046839422) (lf 118209782161559) (lf 118209782161559)) (lf 1548349) (lf 14765744330) (lf 1157564759124410608)) (node (node (lf 10805829787) (lf 126457259802696) (lf 10805829787) (lf 10805829787)) (lf 46734412161093) (lf 7315431461) (lf 3506491)) (node (lf 32438747504683) (lf 120410416455883) (lf 68727060930605) (lf 3408241)))) (node (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (lf 4094009387) (lf 13758980293) (lf 62129856929839)) (node (node (lf 1812111379) (lf 14362402902) (lf 1812111379) (lf 1812111379)) (lf 1387141674136010772) (lf 52232641470535) (lf 3080313)) (node (node (lf 32437673631771) (lf 117659019165736) (lf 32437673631771) (lf 32437673631771)) (lf 1135011022429913244) (lf 139103053766869) (lf 3260685)) (node (node (lf 1351717) (lf 139652339056726) (lf 1351717) (lf 1351717)) (lf 98530627489893313900199942) (lf 136905372803303) (lf 3375445))) (node (node (node (lf 1237127) (lf 1187973) (lf 1237127) (lf 1237127)) (lf 8707709976289488486564) (lf 7449731147) (lf 132507192090799)) (node (node (lf 46732801155093) (lf 10201735192) (lf 46732801155093) (lf 46732801155093)) (lf 991287) (lf 14564384969) (lf 139104127525053)) (node (node (lf 981871590655615122) (lf 131953475846196) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015911309471) (lf 69825364451359) (lf 3162395)) (node (node (lf 56628540153895) (lf 136355548954736) (lf 56628540153895) (lf 56628540153895)) (lf 8486466157489772093574) (lf 61030211084331) (lf 3342685))) (node (node (node (lf 1679505) (lf 14630469637) (lf 1679505) (lf 1679505)) (lf 12819226795) (lf 132505178595529) (lf 9372026984762365821102)) (node (node (lf 47830836387863) (lf 14630920282) (lf 47830836387863) (lf 47830836387863)) (lf 1414164371881812010) (lf 9150562459341049888920) (lf 140754603065534)) (node (node (lf 12684894365) (lf 116560715481146) (lf 12684894365) (lf 12684894365)) (lf 4765294659) (lf 1153042465383121056) (lf 3195179)) (node (lf 1384489) (lf 8560262142083443769540) (lf 7584194667) (lf 3359083))) (node (node (node (lf 1433735) (lf 1187975) (lf 1433735) (lf 1433735)) (lf 797232803100295312) (lf 51132995625029) (lf 141303419347177)) (node (node (lf 7895918115861830975622) (lf 102264782405656) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 68723570860085) (lf 14698496154) (lf 3219847)) (node (node (lf 12819095707) (lf 138551887888456) (lf 12819095707) (lf 12819095707)) (lf 97926090784102505085681668) (lf 1603340847549022244) (lf 3547567)) (node (lf 10994520702001000833058) (lf 120410416439491) (lf 139104396091627) (lf 3506545))))) (node (node (node (node (node (lf 286739) (lf 3506547) (lf 286739) (lf 286739)) (lf 129204227498147) (lf 1053955576194228418) (lf 139104396091597)) (node (node (lf 927837191354318982) (lf 12080021511) (lf 927837191354318982) (lf 927837191354318982)) (lf 1482915) (lf 1531270608053633044) (lf 141303419314385)) (node (node (lf 1677910025) (lf 126454038577176) (lf 1677910025) (lf 1677910025)) (lf 8389107741) (lf 68725718605901) (lf 3449251)) (node (node (lf 10805813401) (lf 128657088397396) (lf 10805813401) (lf 10805813401)) (lf 954873085387358340) (lf 1612349146651181094) (lf 3375433))) (node (node (node (lf 303109) (lf 3506557) (lf 303109) (lf 303109)) (lf 7315234853) (lf 14832738501) (lf 69826572574767)) (node (node (lf 10134659219) (lf 15704342535) (lf 10134659219) (lf 10134659219)) (lf 1396149973036613654) (lf 12617996332616565440534) (lf 16712007896)) (node (node (lf 50031738740763) (lf 136350717116456) (lf 50031738740763) (lf 50031738740763)) (lf 4228341791) (lf 16980353237) (lf 3244303)) (node (node (lf 3557138469) (lf 138553095848026) (lf 3557138469) (lf 3557138469)) (lf 127007083520195) (lf 128108608430249) (lf 3539285))) (node (node (node (lf 79790579942186610048679940) (lf 12080685108) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3154468903) (lf 16040730831) (lf 140203907735727)) (node (node (lf 117108257235091) (lf 12214255633) (lf 117108257235091) (lf 117108257235091)) (lf 434201) (lf 136903762043033) (lf 2089087)) (node (node (lf 4093878299) (lf 109963377180726) (lf 4093878299) (lf 4093878299)) (lf 140200551833759) (lf 12913288357382309134366) (lf 3211553)) (node (node (lf 96218610196643) (lf 139654889193596) (lf 96218610196643) (lf 96218610196643)) (lf 1477220814650114056) (lf 13355938164705535475754) (lf 3375461))) (node (node (node (lf 1679533) (lf 15704563818) (lf 1679533) (lf 1679533)) (lf 8781505959783715651750) (lf 8855378520966094717072) (lf 62129856716849)) (node (node (lf 47832447049751) (lf 16107044881) (lf 47832447049751) (lf 47832447049751)) (lf 12685107371) (lf 52232909905947) (lf 141304358969585)) (node (node (lf 1302559) (lf 131953878499386) (lf 1302559) (lf 1302559)) (lf 13356277955) (lf 7181492323) (lf 3424565)) (node (lf 792726454291169416) (lf 8560262142083443753096) (lf 7315742765) (lf 3244397)))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 1204357) (lf 1204357)) (lf 129205167055019) (lf 6241755211) (lf 1080994218401956012)) (node (node (lf 401425) (lf 12482723847) (lf 401425) (lf 401425)) (lf 1499283) (lf 120960776315076) (lf 8892402629997261095088)) (node (node (lf 720660063086346376) (lf 138548666662936) (lf 720660063086346376) (lf 720660063086346376)) (lf 139100906021045) (lf 12839352759550854397980) (lf 3383707)) (node (node (lf 2885984291) (lf 139652204838996) (lf 2885984291) (lf 2885984291)) (lf 47833655337027) (lf 131407277777063) (lf 3162443))) (node (node (node (lf 1351813) (lf 3408255) (lf 1351813) (lf 1351813)) (lf 15906218155) (lf 1695823) (lf 69826438324271)) (node (node (lf 1269907) (lf 16643981319) (lf 1269907) (lf 1269907)) (lf 104465886920854) (lf 118761685827734) (lf 208915598770268)) (node (node (lf 120407194837147) (lf 102266661453876) (lf 120407194837147) (lf 120407194837147)) (lf 8523341855) (lf 139103053717709) (lf 3424531)) (node (node (lf 99517413531813) (lf 136354877866086) (lf 99517413531813) (lf 99517413531813)) (lf 118211393151171) (lf 136904835670185) (lf 3473751))) (node (node (node (lf 237585) (lf 12483338298) (lf 237585) (lf 237585)) (lf 7449468967) (lf 1071971074416656582) (lf 140203773485263)) (node (node (lf 117110136316053) (lf 13422362641) (lf 117110136316053) (lf 117110136316053)) (lf 8120606745) (lf 136903762026697) (lf 210015244501054)) (node (node (lf 6241361941) (lf 126456051843126) (lf 6241361941) (lf 6241361941)) (lf 1144019321196232862) (lf 17248788641) (lf 3227941)) (node (lf 127005875314855) (lf 128107132035271) (lf 130307900137643) (lf 3506533))) (node (node (node (lf 647185) (lf 16644087928) (lf 647185) (lf 647185)) (lf 7583703087) (lf 5704933395) (lf 1657386792527724592)) (node (node (lf 118207768879251) (lf 16912449553) (lf 118207768879251) (lf 118207768879251)) (lf 12819325083) (lf 12765561280206010400794) (lf 17249050873)) (node (node (lf 4228112407) (lf 116561655005256) (lf 4228112407) (lf 4228112407)) (lf 1613893) (lf 7181459491) (lf 3359035)) (node (lf 1044931881915957384) (lf 58829979607107) (lf 7584194637) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 3539321) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 7315529805) (lf 62129856929895)) (node (node (lf 1450129) (lf 14227767303) (lf 1450129) (lf 1450129)) (lf 1482805) (lf 120960574849172) (lf 811091)) (node (node (lf 972865490711134344) (lf 102265856147496) (lf 972865490711134344) (lf 972865490711134344)) (lf 139100905971869) (lf 16980353243) (lf 3178765)) (node (node (lf 11476983971) (lf 131955757547606) (lf 11476983971) (lf 11476983971)) (lf 56630687899719) (lf 127558852591782) (lf 3178833))) (node (node (node (lf 319495) (lf 3539327) (lf 319495) (lf 319495)) (lf 12684992677) (lf 7449747535) (lf 132507192090855)) (node (node (lf 46731190509587) (lf 17046683655) (lf 46731190509587) (lf 46731190509587)) (lf 8120623157) (lf 119311441764553) (lf 141304224653533)) (node (node (lf 120409073901723) (lf 119858847760436) (lf 120409073901723) (lf 120409073901723)) (lf 69823216672815) (lf 69825364451415) (lf 3277077)) (node (node (lf 1368103) (lf 136355146301546) (lf 1368103) (lf 1368103)) (lf 7896134315035445444742) (lf 1117020816129196200) (lf 3490139))) (node (node (node (lf 9887797121271134814212) (lf 14228168788) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12819243183) (lf 12396716465226540220432) (lf 9372026984762366017742)) (node (node (lf 7822230220957683957892) (lf 14362001425) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8120508441) (lf 14564270233) (lf 140754603065534)) (node (node (lf 12684861595) (lf 138550679928886) (lf 12684861595) (lf 12684861595)) (lf 516145) (lf 140752254075040) (lf 3227943)) (node (lf 8486285992611741450374) (lf 128107668906181) (lf 129758144315562) (lf 3424615))) (node (node (node (lf 1433745) (lf 17046741118) (lf 1433745) (lf 1433745)) (lf 132503030849709) (lf 6107586627) (lf 132507192107185)) (node (node (lf 118209782145171) (lf 92369177608216) (lf 118209782145171) (lf 118209782145171)) (lf 4094124085) (lf 14765744282) (lf 3162371)) (node (node (lf 10805829783) (lf 128656283091016) (lf 10805829783) (lf 10805829783)) (lf 5167980613) (lf 195720318304324) (lf 3522875)) (node (lf 58827831877675) (lf 120410282221763) (lf 8389501005) (lf 3441009)))) (node (node (node (node (lf 1597603) (lf 3391869) (lf 1597603) (lf 1597603)) (lf 7315234859) (lf 14832738507) (lf 69826572574823)) (node (node (lf 5570207763) (lf 14630469639) (lf 5570207763) (lf 5570207763)) (lf 12685058197) (lf 1540282755446358086) (lf 141303956185305)) (node (node (lf 50029859676187) (lf 119858042454056) (lf 50029859676187) (lf 50029859676187)) (lf 1135011022429847708) (lf 121510733455517) (lf 3293453)) (node (node (lf 2751766563) (lf 126458467762266) (lf 2751766563) (lf 2751766563)) (lf 98531217785703672605851654) (lf 132506789404873) (lf 3391829))) (node (node (node (lf 1368199) (lf 10201636888) (lf 1368199) (lf 1368199)) (lf 1433647) (lf 6375989319) (lf 140203907735783)) (node (node (lf 46732801187861) (lf 11274616849) (lf 46732801187861) (lf 46732801187861)) (lf 3691323417) (lf 16711885015) (lf 140754468831452)) (node (node (lf 981886983818403986) (lf 136351522422836) (lf 981886983818403986) (lf 981886983818403986)) (lf 140200551866551) (lf 69825364418639) (lf 3195163)) (node (node (lf 56628540137507) (lf 138554572243056) (lf 56628540137507) (lf 56628540137507)) (lf 8486466157489704943750) (lf 59930565173323) (lf 3277151))) (node (node (node (lf 1286277) (lf 14630821978) (lf 1286277) (lf 1286277)) (lf 16040452267) (lf 16174948559) (lf 9372026984762097385646)) (node (node (lf 47832447000599) (lf 15435874321) (lf 47832447000599) (lf 47832447000599)) (lf 1414164371881811994) (lf 1794139) (lf 17114710206)) (node (node (lf 14832378013) (lf 117660227125306) (lf 14832378013) (lf 14832378013)) (lf 5033730115) (lf 843875) (lf 3244331)) (node (lf 26940786663461) (lf 7969930299079227113608) (lf 68727060930667) (lf 3391851))) (node (node (node (lf 1695879) (lf 10200743943) (lf 1695879) (lf 1695879)) (lf 1080961229026328720) (lf 51132995624981) (lf 132507057856721)) (node (node (lf 7896026202252887867526) (lf 109961363914776) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 68723570860077) (lf 1810525) (lf 3227907)) (node (node (lf 12819095703) (lf 139651399532616) (lf 12819095703) (lf 12819095703)) (lf 117111478853827) (lf 195720318058532) (lf 3195205)) (node (lf 10994736874783114616866) (lf 129206509461699) (lf 132507057873101) (lf 3359091))))) (node (node (node (node (node (lf 548883) (lf 3539315) (lf 548883) (lf 548883)) (lf 129205167038635) (lf 1053962173398221003) (lf 139104396091565)) (node (node (lf 1187857) (lf 12080701492) (lf 1187857) (lf 1187857)) (lf 1482899) (lf 12544200348022960848916) (lf 132506789224625)) (node (node (lf 2214797333) (lf 128653061865496) (lf 2214797333) (lf 2214797333)) (lf 68723570810925) (lf 68725718605853) (lf 3482023)) (node (node (lf 725166411895472272) (lf 131955623329876) (lf 725166411895472272) (lf 725166411895472272)) (lf 954875284410613892) (lf 1612345298024710182) (lf 3408201))) (node (node (node (lf 565253) (lf 3539325) (lf 565253) (lf 565253)) (lf 7315365933) (lf 15906480325) (lf 69826438324327)) (node (node (lf 10403094675) (lf 15704580202) (lf 10403094675) (lf 10403094675)) (lf 12819292327) (lf 14497276102) (lf 140754200363224)) (node (node (lf 50031738707987) (lf 138549740404776) (lf 50031738707987) (lf 50031738707987)) (lf 8523341883) (lf 14832803997) (lf 3260687)) (node (node (lf 88253503491431971867082756) (lf 139652607492186) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 118211393167559) (lf 136905372803273) (lf 3359063))) (node (node (node (lf 110512261243017) (lf 12214255621) (lf 110512261243017) (lf 110512261243017)) (lf 4228243499) (lf 13893198023) (lf 140203773485287)) (node (node (lf 117110136283283) (lf 12215001142) (lf 117110136283283) (lf 117110136283283)) (lf 991285) (lf 14564368585) (lf 69826438225983)) (node (node (lf 6241361947) (lf 116560447045686) (lf 6241361947) (lf 6241361947)) (lf 860289795624386718) (lf 14832836817) (lf 3277089)) (node (lf 100616656707747) (lf 1477224663142154248) (lf 13355938164155175485482) (lf 3391845))) (node (node (node (lf 918828892453732484) (lf 16107044869) (lf 918828892453732484) (lf 918828892453732484)) (lf 1450033) (lf 5839167571) (lf 1657386792662171728)) (node (node (lf 84022336846697872777953286) (lf 16107315312) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12685107355) (lf 50033349713947) (lf 17249067257)) (node (node (lf 2214846491) (lf 136351925076026) (lf 2214846491) (lf 2214846491)) (lf 13624713411) (lf 6913024067) (lf 3522869)) (node (lf 1044931881915957412) (lf 1663051) (lf 68726792478797) (lf 3309933)))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 1335429) (lf 1335429)) (lf 129205167022243) (lf 7315497035) (lf 1135037413930401964)) (node (node (lf 663569) (lf 12483354682) (lf 663569) (lf 663569)) (lf 1532067) (lf 990910679573102740) (lf 9445818464107209818288)) (node (node (lf 7969714099905612644488) (lf 139648178307096) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139100906021037) (lf 12839492372788972978204) (lf 3178761)) (node (node (lf 6644080675) (lf 119861129461846) (lf 6644080675) (lf 6644080675)) (lf 56629748359235) (lf 131407143297191) (lf 3195211))) (node (node (node (lf 1613957) (lf 3441023) (lf 1613957) (lf 1613957)) (lf 11879686309) (lf 5436465227) (lf 69826438291535)) (node (node (lf 1220629) (lf 16644104312) (lf 1220629) (lf 1220629)) (lf 450613) (lf 118761685827734) (lf 208915598770236)) (node (node (lf 120407060603027) (lf 109963242962996) (lf 120407060603027) (lf 120407060603027)) (lf 69823216705591) (lf 139103053717661) (lf 3522835)) (node (node (lf 774711505958748292) (lf 138553901154406) (lf 774711505958748292) (lf 774711505958748292)) (lf 127007486173379) (lf 1117024664621465800) (lf 3490135))) (node (node (node (lf 368657) (lf 13422362629) (lf 368657) (lf 368657)) (lf 7449600047) (lf 1712209) (lf 140203773485231)) (node (node (lf 117110136348821) (lf 13422960712) (lf 117110136348821) (lf 117110136348821)) (lf 335897) (lf 119311307448473) (lf 1720444884026638398)) (node (node (lf 6241624093) (lf 128655075131446) (lf 6241624093) (lf 6241624093)) (lf 1144019320927797406) (lf 17248690337) (lf 3309861)) (node (lf 127005338427555) (lf 128107668906183) (lf 130857723322570) (lf 3539301))) (node (node (node (lf 385055) (lf 16912449541) (lf 385055) (lf 385055)) (lf 7583703085) (lf 6107619411) (lf 132507192107241)) (node (node (lf 100615985504407) (lf 16912621692) (lf 100615985504407) (lf 100615985504407)) (lf 12550758555) (lf 12765570287405265141786) (lf 17249050865)) (node (node (lf 6375596055) (lf 117661166649416) (lf 6375596055) (lf 6375596055)) (lf 4899512387) (lf 7315677253) (lf 3391803)) (node (lf 1044931881915941000) (lf 12175256455500821782594) (lf 7584194605) (lf 3342703)))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (lf 3288703019) (lf 6241755205) (lf 69826572574827)) (node (node (lf 1712273) (lf 14228185172) (lf 1712273) (lf 1712273)) (lf 3557072917) (lf 990910679573102740) (lf 24831082578)) (node (node (lf 972865490711117960) (lf 109962437656616) (lf 972865490711117960) (lf 972865490711117960)) (lf 851282596235411612) (lf 14832853149) (lf 3195149)) (node (node (lf 1368227) (lf 136353804124246) (lf 1368227) (lf 1368227)) (lf 56630687883331) (lf 1071984270166769830) (lf 3211601))) (node (node (node (lf 581639) (lf 139269) (lf 581639) (lf 581639)) (lf 15906218149) (lf 5302214727) (lf 140203907735787)) (node (node (lf 46732801122323) (lf 17046757502) (lf 46732801122323) (lf 46732801122323)) (lf 450601) (lf 136903762043093) (lf 141304224653501)) (node (node (lf 120409073868947) (lf 126455917625396) (lf 120409073868947) (lf 120409073868947)) (lf 69823216672799) (lf 52232909938719) (lf 3227927)) (node (node (lf 56627600613411) (lf 138554169589866) (lf 56627600613411) (lf 56627600613411)) (lf 8486430125394151096454) (lf 1117024664621220008) (lf 3195229))) (node (node (node (lf 1286289) (lf 14362001413) (lf 1286289) (lf 1286289)) (lf 16040468655) (lf 114912858317001) (lf 9372026984762366017710)) (node (node (lf 1237015) (lf 14362484822) (lf 1237015) (lf 1237015)) (lf 1531963) (lf 16711884953) (lf 17181958334)) (node (node (lf 14832345243) (lf 139650191573046) (lf 14832345243) (lf 14832345243)) (lf 1441185969645944864) (lf 140752254009504) (lf 3309863)) (node (lf 8486322021408760414342) (lf 128106595131529) (lf 130857655943338) (lf 3457383))) (node (node (node (lf 1695889) (lf 139271) (lf 1695889) (lf 1695889)) (lf 132503030849705) (lf 6107586579) (lf 141303419363561)) (node (node (lf 118209782210711) (lf 98966247473176) (lf 118209782210711) (lf 118209782210711)) (lf 8389107771) (lf 120960977551514) (lf 3187075)) (node (node (lf 12819112095) (lf 131954818023496) (lf 12819112095) (lf 12819112095)) (lf 5704851525) (lf 195720318304292) (lf 3350935)) (node (lf 58827831894059) (lf 129206375243971) (lf 8389500973) (lf 3457393)))) (node (node (node (node (lf 873787397950718084) (lf 3416479) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288703013) (lf 15906480331) (lf 62129856897103)) (node (node (lf 5570224147) (lf 14630838362) (lf 5570224147) (lf 5570224147)) (lf 103366241058964) (lf 1540282755446358038) (lf 140754200363224)) (node (node (lf 32437539397651) (lf 126455112319016) (lf 32437539397651) (lf 32437539397651)) (lf 1135011022027194524) (lf 139103053766861) (lf 3326221)) (node (node (lf 3557072931) (lf 128657491050586) (lf 3557072931) (lf 3557072931)) (lf 98531217821735768159698950) (lf 132506789404841) (lf 3424597))) (node (node (node (lf 1630343) (lf 11274616837) (lf 1630343) (lf 1630343)) (lf 3288719403) (lf 7449731143) (lf 132507192058063)) (node (node (lf 83417800140907063963435012) (lf 11275477032) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8120623145) (lf 14564384921) (lf 140754468831420)) (node (node (lf 1286173) (lf 138550545711156) (lf 1286173) (lf 1286173)) (lf 140200551866543) (lf 69825364418591) (lf 3244315)) (node (node (lf 56628540203047) (lf 139654083887216) (lf 56628540203047) (lf 56628540203047)) (lf 1646665) (lf 59930565173291) (lf 3318163))) (node (node (node (lf 1417349) (lf 15435874309) (lf 1417349) (lf 1417349)) (lf 12819226791) (lf 14027432137) (lf 9372022478413690945710)) (node (node (lf 30238650327059) (lf 15436226662) (lf 30238650327059) (lf 30238650327059)) (lf 11584834534455803985946) (lf 52233044189259) (lf 141304359002361)) (node (node (lf 12684861589) (lf 119859250413626) (lf 12684861589) (lf 12684861589)) (lf 5570601027) (lf 876643) (lf 3309867)) (node (lf 3288670247) (lf 8560226109437932765320) (lf 62129722712109) (lf 3441003))) (node (node (node (lf 1433759) (lf 10201653272) (lf 1433759) (lf 1433759)) (lf 1080961229026295952) (lf 51132995510293) (lf 132507057856689)) (node (node (lf 7896026205551422750854) (lf 116558433779736) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 68723570860061) (lf 51133398294605) (lf 3293443)) (node (node (lf 855771900802187414) (lf 117661971955796) (lf 855771900802187414) (lf 855771900802187414)) (lf 117111747289283) (lf 1892455) (lf 3211591)) (node (lf 102816082665643) (lf 129207314800843) (lf 132507057873069) (lf 3391859))))) (node (node (node (node (node (lf 548899) (lf 3252619) (lf 548899) (lf 548899)) (lf 102816082649251) (lf 1679437) (lf 1135039063399416012)) (node (node (lf 139273) (lf 12214255623) (lf 139273) (lf 139273)) (lf 1532087) (lf 1531274456545656852) (lf 9445818464107210014928)) (node (node (lf 119307280507017) (lf 131951596797976) (lf 119307280507017) (lf 119307280507017)) (lf 68723570810909) (lf 68725718556749) (lf 3514795)) (node (node (lf 1335331) (lf 136353669906516) (lf 1335331) (lf 1335331)) (lf 954875284611965060) (lf 1612349146650951718) (lf 3457353))) (node (node (node (lf 1122437) (lf 3359103) (lf 1122437) (lf 1122437)) (lf 11879686315) (lf 15906611405) (lf 61030076833839)) (node (node (lf 1220755) (lf 16107044871) (lf 1220755) (lf 1220755)) (lf 12819292311) (lf 118761685827734) (lf 2072701)) (node (node (lf 10404224882845128286226) (lf 139649252048936) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8523341879) (lf 16980353229) (lf 3293455)) (node (node (lf 95119098552483) (lf 128658296356966) (lf 95119098552483) (lf 95119098552483)) (lf 127007486189767) (lf 136905372803241) (lf 3408215))) (node (node (node (lf 7379382255801213173892) (lf 12214902838) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7449468971) (lf 16040714443) (lf 131407411994831)) (node (node (lf 99516339658901) (lf 12482723857) (lf 99516339658901) (lf 99516339658901)) (lf 3557105689) (lf 16711885013) (lf 210015244632158)) (node (node (lf 2214830101) (lf 117659958689846) (lf 2214830101) (lf 2214830101)) (lf 1144019321196298414) (lf 17248788697) (lf 3178789)) (node (lf 127004935774371) (lf 1477224663142137864) (lf 131407546245323) (lf 3424613))) (node (node (node (lf 253969) (lf 16107217008) (lf 253969) (lf 253969)) (lf 3288719401) (lf 6107603027) (lf 1657386792662171696)) (node (node (lf 87421443301523) (lf 16643981329) (lf 87421443301523) (lf 87421443301523)) (lf 103916399583387) (lf 12765570287955625001034) (lf 17249067249)) (node (node (lf 4228112411) (lf 138550948364346) (lf 4228112411) (lf 4228112411)) (lf 13624729795) (lf 6913024035) (lf 3359031)) (node (lf 8560081976655523119240) (lf 58829979623499) (lf 68726792478765) (lf 3342701)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (lf 837765199746654370) (lf 5436448837) (lf 1135039063399170220)) (node (node (lf 1187977) (lf 13422362631) (lf 1187977) (lf 1187977)) (lf 1532051) (lf 120960776315028) (lf 9445818464106941382832)) (node (node (lf 972865490711134356) (lf 98967321215016) (lf 972865490711134356) (lf 972865490711134356)) (lf 139100906021021) (lf 14832853205) (lf 3211529)) (node (node (lf 2886000675) (lf 126458199326806) (lf 2886000675) (lf 2886000675)) (lf 47834058006599) (lf 130857454854342) (lf 3293515))) (node (node (node (lf 73735) (lf 3473791) (lf 73735) (lf 73735)) (lf 12685025453) (lf 5436465223) (lf 69826438291503)) (node (node (lf 29138736029715) (lf 16912449543) (lf 29138736029715) (lf 29138736029715)) (lf 3691421737) (lf 14430027926) (lf 208915598639164)) (node (node (lf 120409073885339) (lf 116560312827956) (lf 120409073885339) (lf 120409073885339)) (lf 69823216705583) (lf 9298154428528259072156) (lf 3195157)) (node (node (lf 810740302977712260) (lf 139653412798566) (lf 810740302977712260) (lf 810740302977712260)) (lf 127008023044291) (lf 1117024664621465768) (lf 3359067))) (node (node (node (lf 630801) (lf 13422862408) (lf 630801) (lf 630801)) (lf 11879702699) (lf 62127843418185) (lf 140203773452495)) (node (node (lf 6641530511650192507012) (lf 14227767313) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 991273) (lf 136903762026649) (lf 1720444884026638398)) (node (node (lf 10805813403) (lf 131953610063926) (lf 10805813403) (lf 10805813403)) (lf 516157) (lf 140752254075088) (lf 3326245)) (node (lf 127005875298467) (lf 128106595147913) (lf 130857723322538) (lf 3359079))) (node (node (node (lf 9961593105864873607174) (lf 16912523388) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7583703081) (lf 5839151171) (lf 141303419363565)) (node (node (lf 118208171548823) (lf 17046683665) (lf 118208171548823) (lf 118208171548823)) (lf 855787295844155546) (lf 121510733373595) (lf 17249018097)) (node (node (lf 6375858207) (lf 119860189937736) (lf 6375858207) (lf 6375858207)) (lf 5704818755) (lf 7315677221) (lf 3440955)) (node (lf 1400875) (lf 12175328513094859710530) (lf 68727060930637) (lf 3375473)))) (node (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (lf 3020251173) (lf 7315628109) (lf 62129856929871)) (node (node (lf 1543675923) (lf 14362001415) (lf 1543675923) (lf 1543675923)) (lf 33538661720085) (lf 1761367) (lf 2039929)) (node (node (lf 1269787) (lf 116559507521576) (lf 1269787) (lf 1269787)) (lf 1135011022429913260) (lf 121510733455565) (lf 3244301)) (node (node (lf 1400995) (lf 138552827412566) (lf 1400995) (lf 1400995)) (lf 56630687948871) (lf 130857387475110) (lf 3342673))) (node (node (node (lf 1122439) (lf 1187845) (lf 1122439) (lf 1122439)) (lf 15906349229) (lf 6375989323) (lf 132507192090831)) (node (node (lf 46731190542357) (lf 10200743953) (lf 46731190542357) (lf 46731190542357)) (lf 450585) (lf 119311441764505) (lf 141304224522429)) (node (node (lf 837756402579759250) (lf 128654940913716) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015911309487) (lf 69825364451407) (lf 3277079)) (node (node (lf 56628003282983) (lf 139653681234026) (lf 56628003282983) (lf 56628003282983)) (lf 8486466154191170060422) (lf 1925227) (lf 3277149))) (node (node (node (lf 1417361) (lf 14362386518) (lf 1417361) (lf 1417361)) (lf 11745452199) (lf 14027448521) (lf 8855513644349823500462)) (node (node (lf 47830433718291) (lf 14630469649) (lf 47830433718291) (lf 47830433718291)) (lf 34638710399019) (lf 136903761928345) (lf 140754603065534)) (node (node (lf 10805813397) (lf 109963645616186) (lf 10805813397) (lf 10805813397)) (lf 1597507) (lf 140751985574048) (lf 3162411)) (node (lf 8486322024707295297670) (lf 128107668971721) (lf 1941613) (lf 3506535))) (node (node (node (lf 1302663) (lf 1187847) (lf 1302663) (lf 1302663)) (lf 132503030833321) (lf 1744981) (lf 132507192074449)) (node (node (lf 6715326495144419672198) (lf 100065759117336) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 33539064504349) (lf 120960977551514) (lf 3195139)) (node (node (lf 10671579287) (lf 136352864600136) (lf 10671579287) (lf 10671579287)) (lf 5704884293) (lf 195719646969892) (lf 3522881)) (node (lf 58827831861283) (lf 129207314784459) (lf 110016824881924623630434348) (lf 3482023)))) (node (node (node (node (lf 73733) (lf 3441021) (lf 73733) (lf 73733)) (lf 4094042157) (lf 14027432133) (lf 62129856897071)) (node (node (lf 5570256915) (lf 15435874311) (lf 5570256915) (lf 5570256915)) (lf 1499191) (lf 1540278906820018198) (lf 17181909224)) (node (node (lf 50029725442067) (lf 128654135607336) (lf 50029725442067) (lf 50029725442067)) (lf 1564735) (lf 139103053766813) (lf 3162383)) (node (node (lf 3020234789) (lf 131956025983066) (lf 3020234789) (lf 3020234789)) (lf 113812943986883) (lf 136904835915977) (lf 3473749))) (node (node (node (lf 1122313) (lf 11275378728) (lf 1122313) (lf 1122313)) (lf 3288719399) (lf 7449862223) (lf 132507192058031)) (node (node (lf 83418980732527781374738436) (lf 12080021521) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8120623129) (lf 136903762043081) (lf 140754468700348)) (node (node (lf 2214830107) (lf 139650057355316) (lf 2214830107) (lf 2214830107)) (lf 140200551866527) (lf 12913148743045081579550) (lf 3277083)) (node (node (lf 88858040197222780681601030) (lf 138555109113976) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 44535120453701) (lf 61030076801099) (lf 3342687))) (node (node (node (lf 1417373) (lf 15436128358) (lf 1417373) (lf 1417373)) (lf 16040452263) (lf 16174948557) (lf 1974385)) (node (node (lf 47830836371475) (lf 15704342545) (lf 47830836371475) (lf 47830836371475)) (lf 1414163272302936090) (lf 52233044189211) (lf 141304359002353)) (node (node (lf 14832345237) (lf 126456320278586) (lf 14832345237) (lf 14832345237)) (lf 5033746499) (lf 811075) (lf 3375413)) (node (lf 128104447402149) (lf 8560262138234951729288) (lf 8389501035) (lf 3457387))) (node (node (node (lf 1695903) (lf 11274616839) (lf 1695903) (lf 1695903)) (lf 1499317) (lf 1531274456545771588) (lf 141303419347153)) (node (node (lf 1253401) (lf 117657945423896) (lf 1253401) (lf 1253401)) (lf 8389107765) (lf 68725718605909) (lf 3350935)) (node (node (lf 10625473221738958618640) (lf 119860995244116) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 117111747322053) (lf 61029808365607) (lf 3227975)) (node (lf 129204361732267) (lf 129207314768067) (lf 139104127639757) (lf 3424627))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x271615c82c51251 0x24424e3c2b71189 0x32c24849c9859e 0x273606284909397) (w 0x12aa4e7c1cb0b25 0xd942e649d181e2 0x2756381881e93a7 0x1c8403749d78d56)) (q (w 0x1bdc40b872093b3 0x6f44edc00900de 0xfe41b449dd8376 0x27861d484a493bf) (w 0x17a44f1c2ff0d59 0x279e19686c893cb 0x1924f4c3fd09e1 0x1e4a4f5c6010bfe))) (q (q (w 0x202434c49ed902a 0x1c7a4f8c70b13df 0x20a43b349ed93da 0x1bcc40a87128ecf) (w 0x27d600489f380a6 0xffc2e949f78176 0x1bce379800893f3 0x1c524fdc6130b05)) (q (w 0x1c8438ac0530df2 0x8dc20e80648e43 0x724fec5cf0baa 0x27aa4ffc28d051e) (w 0x14740324a01861e 0x240d189f29407 0x2816385879893e7 0x1c143e44a078f4a)))) (q (q (q (w 0x13ca505c5731413 0x1fdc3ea4a0d826a 0x38c07089dc941f 0x1f1440e880a93bb) (w 0x190436f86d09423 0x285617284f29427 0x19250bc41d0d75 0x7250cc41d0456)) (q (w 0x1b42106c3ff041a 0x9840414a1b8dc6 0x1f6641487d8943b 0x177c2e04a1f9032) (w 0x16842c94a218aba 0x17642e14a23838e 0x11240414a258aba 0x112450e4a278ca2))) (q (q (w 0x28a625a84a8943b 0x1be437b855f0011 0x285e20d8a168df3 0x1a82515c4670d29) (w 0x28be3728a2d89aa 0x15da518c55b0ae9 0x20a43e74a3386ea 0x28de377869c946b)) (q (w 0x119c2414a398b32 0x14c41cb849a9477 0xe4c1e14a3d88da 0x1dfe403877e947f) (w 0x20b2520c3a90b25 0x29163d48a43901e 0xe5c24d843f0b01 0x1e263838788948f))))) (q (q (q (q (w 0x1d4a3b5c70b0ed5 0x156c2bb4753900e 0x203440787f29493 0x293651a88089497) (w 0x20a44134a4f8b02 0x1e6a529c80914a3 0x1fdc3cf4a55903a 0x29662418a578f92)) (q (w 0x1e8252dc6eb0d41 0x1c243b247a18e0e 0x297628784f28ecb 0x1f4252fc4b10951) (w 0x12ec3514a618e02 0x299625f869c94c7 0x28ee01280211475 0x206a533c4b50d41))) (q (q (w 0x29ae4058a69903a 0x120a536c2f50d5d 0x29be012802108ca 0x209c38587ef0ccd) (w 0x126c21e86c694e3 0x29d62f48a3094e7 0x1b2239dc8170e75 0x1a8a53bc6cb087e)) (q (w 0x205439c4a798b56 0x29ee381880c8e73 0x1a7253ec3a90959 0x186c3644a7f8b4a) (w 0x290e52186c89503 0x1f12541c60500c9 0x20743b04a85903a 0x2a1e21986c68ec3)))) (q (q (q (w 0x1a82544c3890b01 0x9740414a8b8976 0x2a364f8882684bb 0xea42c74a8f8d92) (w 0x2a4e32786d09523 0x160a54ac1cb0b21 0x161254bc55b0c36 0x156c2c04a998ab6)) (q (w 0x1e7254ec61b1537 0x9fc4204a9f93aa 0x2a0e3018a829543 0x292601280231491) (w 0x209c38587c30aed 0x2a9652887c29547 0x13aa553c62d0d8d 0x17a43554aa987ca))) (q (q (w 0xb0c55088449557 0xbe416d4aa1856e 0x1bc37f8728955b 0x2a1a394c7bf0dff) (w 0x17a43564a878862 0x1602558c2f5155f 0x2ad62b18ab38726 0x1f243648705105d)) (q (w 0x2ade51a87c28e0b 0x1e9255cc4d50d45 0x281c24d4abb9052 0x1ea640787a8957b) (w 0x1b2a55fca450935 0x18d450d4ac1864e 0x2b1652888189587 0x29bc42a4ac78d56)))))) (q (q (q (q (q (w 0x2b2e19386c89593 0x1e1a566ca551015 0x29ec34c47878fee 0x2b4654686ca959f) (w 0x1c04569c80b0d31 0x120c56bc79b15ab 0x214456b8a6e95b3 0x2b6e508869895af)) (q (w 0x12aa56ec6110d8d 0x1a4c5194adf896e 0x2b8e1d3858e95c3 0x1b62572c4d30aad) (w 0x147c50146d98c86 0x235425d85569407 0xe12573c091012a 0x7342c84ae98846))) (q (q (w 0x72c0f54aeb8c7e 0x1af42968a8295db 0x17c18b4aef8d7e 0x10641c243178632) (w 0x20543c5431986ca 0xfac1f389f48f17 0x13a42738121024a 0x11fa1f5c1f303ee)) (q (w 0xdd42b98af194ae 0x2bd656a881a95e7 0x2be62ed8af78d56 0x15cc57dc9d70f8d) (w 0x2bfe17f86ae95fb 0x126a580c5df0d55 0x1bd43794b038726 0x1bd652c85728de7)))) (q (q (q (w 0x2b6c2b94b058172 0x2c262ef8b0786ea 0x1202585c3750ae5 0x2032586c4650172) (w 0x1c4c0294b0f93ae 0x2c462ec8b0a8e27 0x169c0f64b13919a 0x1b4a58ac093011e)) (q (w 0xae446242a5854a 0x189447882a5162f 0x1f3a152c8e10c22 0x2c662c189f193e2) (w 0x23a40f181b3054a 0x1574049808f162a 0x2c62152c19911c2 0x2c5647481e30366))) (q (q (w 0x160c31286e711e1 0x1a64404870b0f9e 0x7b40d9869b11d2 0x1574049808f03c6) (w 0x2c6e3128aca9633 0x17142e1840d07d9 0x238458c82a4881b 0x16ac0f642a58332)) (q (w 0x23422e2c093011e 0x233458cc375098e 0x6cc0f145c58b8a 0x15cc2e28b14963b) (w 0x1f140cc8093011e 0xa9447285d90c26 0x127a152c8e10aba 0x23c0f645c581b6))))) (q (q (q (q (w 0x22e258ac1990126 0x2c2c46884c9057e 0x157458a85a3119a 0xafe2b888dd0f8a) (w 0x1bda390c72100dd 0x72c0f146f7902e 0x24c04782bf118a 0xa9446e819911c2)) (q (w 0x15cc2ec88e4857f 0x15ca58ac55d0b3a 0x2c862ae8b1f8bb2 0x23c15f8b1503d9) (w 0x1f140cc88e10126 0x7b215fc2a511ba 0x237415f88e90b42 0x664049808f054a))) (q (q (w 0xafe37486ba854b 0x21405880b713e9 0x233241bc877106e 0x1ab258acb1909a2) (w 0x119434a4b198bbe 0x11b434a4b238aba 0x239415f851911b2 0x175c2ef85d911da)) (q (w 0x2c96470855d0ae6 0x2342593c6e90d3d 0x2c964708b23164a 0x11fc594c469106d) (w 0x239415f84fb090e 0x177c2f085d911da 0x22e446885730bae 0x2c9446a84c3096a)))) (q (q (q (w 0x1e6c470855d162a 0x66c0cf87fd0f8a 0x34215fc2a5117a 0x15441c829d050a) (w 0x121c27d8554962b 0x1bb425c88cd06ea 0x15ca592c0950122 0x2cae2ae85e106ee)) (q (w 0x2cb614182850039 0x21e441c883706ae 0x239425c8b12906f 0x23445958837164a) (w 0x23040cd819f0aba 0x1e6c47084b10342 0x20de15288bd0f8a 0x20de41b84bd1171))) (q (q (w 0x234458584b91199 0x20dc47685df0962 0x1f163e288e10aba 0x235241bc1b90b09) (w 0x1bb435d47c58f8a 0xb4e16988b89627 0x1ff44708b2311a1 0x9fc07e4b238f8a)) (q (w 0x21e4065810b050a 0xb4c048808f00e2 0xa9445e81a11182 0xafc47487c5092e) (w 0xdcc2b942a59646 0xb4e3128582857f 0x1f1a3e2cad50549 0x27ec46e49d593aa))))))) (q (q (q (q (q (q (w 0x6cc2d385a111ca 0x24c04781e303da 0x76e0ed866695ab 0x28ac2418a050ff5) (w 0x275458c4a0588ce 0x2c9625d88d49647 0x22f426a82cd1171 0x1f443e288e915aa)) (q (w 0x15740cc82a50e02 0x18942c042a591c2 0x2cbe3e1857495ab 0x2962384c7090eed) (w 0x23a23bbcb0b06ea 0x1b7c35d4a5985a2 0x2cce20184f89663 0x1afa59ac55d0ae9))) (q (q (w 0x73c2c94b378a26 0x2cee0e785969673 0x120259ecadb0ae9 0x2b6c5194b3f88ca) (w 0x2d0e30886d09683 0x2bb25a2c6150d8d 0x11fa5a3c093011e 0x9fc4624b4988ca)) (q (w 0x1c2c3fd86949697 0x28cc5a7c7c3169b 0x2334468846516a3 0x23842ae84d1098e) (w 0xdd423f4b53854a 0x2d5e137866696ab 0x36c24e4b59917a 0x20445048b0a96b7)))) (q (q (q (w 0x20225aec55d0bb2 0x45407c4b5f9576 0x244047807110f2 0x1c1c3d6849c81f3) (w 0x2af655e8b3e8e0f 0x22e25b0c2f10d5d 0x24404782d10226 0x126c503847e96c7)) (q (w 0x281e232839306ea 0x2d963d3881d0ff9 0xbcc16d4b678d2a 0x156c0dd858296d3) (w 0x3c407980d096d7 0x44a5b6c0551072 0x209c5604b6f81e2 0x17344704b718e16))) (q (q (w 0xf942df8b738c22 0x209c27386950d8e 0x1f4a2dfc7af0ff6 0x2dd641687fb901e) (w 0x1ff23b4c80f0ed1 0x6e42c14a6194c2 0x2de625f86a296ef 0x2d525bdc5d70ae5)) (q (w 0x1b1a5bec7010f36 0x1c0e3e98703105a 0x1a825bfca8d0d8d 0x6845184b818986) (w 0x3c425b81129707 0xae416888c51172 0x16025c2c091011e 0x2dba5c3c6130ac6))))) (q (q (q (q (w 0x1b1a5b7c091011e 0x2e2e3558b89958a 0x4525c6cac50d5d 0x20645554b8f8196) (w 0x1fba5c8c8270e16 0x2e564138b939052 0x2c3a5cbca351031 0x206c3554b998bd2)) (q (w 0x158c47047018e02 0x2e6e31d863511ba 0x1f3c38588190d55 0x2e76263869c8e17) (w 0x1a3434c85d7161d 0x3a406580f8961f 0xb445b188c51172 0xbe435740f98572))) (q (q (w 0x2e8626386a0973f 0x24404784cf171d 0x2e962f485729747 0xffc4fc82ed09f1) (w 0x231415988c0974f 0x2ea647482870502 0x2ea25d5ca1f0b85 0x4d45994ba98dca)) (q (w 0x2c044704bad8032 0x2ec62ed86aa975f 0x2ece3fb87d50b01 0x2ed61c9849b0f56) (w 0x127405680d50215 0x20a43cd87a5167e 0x1a644058809103a 0x148c46882d11172)))) (q (q (q (w 0x42e048808f09f6 0x13245dbc2d11171 0x15402c810b0a5e 0x1a62085c8d908da) (w 0x2e6c46e8393149e 0x1a62527c6110c76 0x2ee64728b999732 0x24c5dc8a4f161d)) (q (w 0x148c47688cd012a 0x23c42a384fb098a 0x42e46c810b0a66 0x2cd2391c72300dd) (w 0x1f1647085d90f8a 0x293e34c8b7d1015 0xb4445c84d3119a 0x11b427d810b11a2))) (q (q (w 0x2afc363410b91b2 0x2df630d8393161f 0xa945dcc5d91669 0x18ec32288e511c2) (w 0x2eee1c98a9a854b 0x1b4430882a511ba 0x68458a88c0854b 0x17342eb86b90af6)) (q (w 0x16840e788bd035a 0x2b745a9858f0b2e 0xe2446283e511ba 0x126c5ad84e7140e) (w 0x1f2415288f10a66 0x1e943d787cf104e 0x1e643cf88290fee 0x22e4466837508fe)))))) (q (q (q (q (q (w 0x135426888d10a5e 0x11b408588e9098e 0x15441c805909f6 0x42e2a388d900ae) (w 0x23a20d6c3250d91 0x235457384bd176e 0x155a085c5470216 0x3e446041cf8dc2)) (q (w 0x1a64566847e81f3 0x1ae64ff820e854b 0x1fd23d2c6eb0aad 0x20a42df49ff8fee) (w 0x1a64299846d1012 0x2d141f28b728b7f 0x1ebc41384e70d8e 0x14cc35588191052))) (q (q (w 0x239430788f10bd2 0x15c02c86ef0dca 0x3e2566c46d11da 0x1bbc47482c5170a) (w 0x23b427d8b9881f3 0x2442ab80f911ca 0x230256ec10b012a 0xb3416088b91746)) (q (w 0x2a7446e85a1117a 0x235425286a30712 0x23a43728acd11e2 0x207c40787d315ba) (w 0x3e447285e90d56 0x24427d88ed0aae 0x3e608588d9012a 0x1b42566ca0f0f55)))) (q (q (q (w 0x3e256ec6df0c76 0x2db446240f98a46 0x22e415c8b63022a 0x23a42df88d505a2) (w 0x73c3d286b311e2 0x42c07c852f0aae 0x15402c84fb11b2 0x15604a8091011e)) (q (w 0xdd41e040f98a26 0x73e1ba84868217 0x23b2297c6110b9d 0x16fe27d80f91732) (w 0x1ace2ad85e91615 0x12ba3d2c6450da1 0x2b9e00c83af01ee 0x232258ac0ab026d))) (q (q (w 0x13ec3688a6d1752 0x1a64405881d1036 0x2a45994b6391da 0x18d45d74b338032) (w 0x202c40e881b16c6 0x16fc47284fb0d32 0xa9c58b4b6391da 0x1f542c08389095e)) (q (w 0x2e6c34c88110fee 0x1b5436888dd0c22 0x23945b186df15ba 0x65c35c4add8b7e) (w 0x65e2e685cf07fe 0x1ae646e86111535 0x23842e6820d0b9d 0x21e435c85810c4a))))) (q (q (q (q (w 0x23742ad88f11072 0x2ca4243420d8712 0x61c1ba85f3054a 0xebc1d4801d119a) (w 0x29b445c88c9041a 0x12a425280f301e2 0x21e4287854711a2 0x1f543cd80551072)) (q (w 0x8942eb88110fee 0x207440d86ab0d5e 0x83656e84fb1016 0x1a34308834f0d91) (w 0x1aac35785d7041a 0x2074407881b105a 0x24c27d880b101a 0x23b42df88e5012a))) (q (q (w 0x83658b8add11e2 0x1a62112c4b313c1 0x83646a80f9041a 0xd3e2f4870b1539) (w 0x22e4161827f1181 0x83447484bb16de 0x183c0cb44b391aa 0x164308861511c2)) (q (w 0x1cc02b883910f2 0x2e44364419791ca 0x23944788327032e 0x13ec2ab86ef0dca) (w 0x231447680950122 0x83447480550966 0x83459288e8832f 0x2ecc4174197832e)))) (q (q (q (w 0x1542898196841b 0x1f0441886c6832f 0x2d4c0cb44b38f5a 0x1ae640787c68b7f) (w 0xc9c4628b4716b1 0x18543fa88270d92 0x206447887f71052 0x13ec35586e51042)) (q (w 0x3e447688e50bb6 0x143c468470b91c2 0x1a74377870a8fab 0xdd43ea45bf8b7e) (w 0x207c40787c70ae6 0x23b402a84fb0d56 0x2bca385c5d90aba 0x1c2c28c88d108ca))) (q (q (w 0x2394466855d0bb2 0x23842df85990b3e 0x16fe0cb805509f6 0x1c2e33287010fe1) (w 0xdd423f89d70f39 0x143c46884650fab 0x233407c88ed0bd2 0x13ec2cc859f11ca)) (q (w 0x1a3a3fac055032e 0xffc2e6860f0dde 0x1e72406c58f0766 0x17a43ea479d901e) (w 0x203431988e50fab 0x1d402c84fb077a 0x254049805710f2 0x234423287f5092e)))))))) (q (q (q (q (q (q (q (w 0x15428988ed0a1e 0xe1202bc1970b7e 0x13441f083e30746 0x1642878057119a) (w 0x15404a808f1072 0x21e459640578fea 0xe4c1a745bf9072 0x23c4472819709f6)) (q (w 0x15ca3fac05711ba 0xf6c407836b0f8e 0xd3c3558389103e 0x1fd4466855b0bd2) (w 0x1b9437788f111ca 0x25404784fb0a8e 0x1a3a1a7c05711ba 0x10447288bd0b4e))) (q (q (w 0x16041e186b30c22 0x1fdc3e787850f92 0x1e6c3cf8829103a 0x156c1ba847f0f32) (w 0x23341c980950126 0x155c26a84d11172 0x13ec4688465069e 0x15c46e80950122)) (q (w 0x2e9202bc8ed032e 0x13ec53641978ab6 0x1e6e137866a869f 0x3e402a850f00ad) (w 0x1c943f5873680ab 0x1fa202bc06f01ca 0xb42494737902a 0x2d9424d47c78052)))) (q (q (q (w 0x57454147c98d2a 0x2adc2b947e98052 0xd9420147f58b02 0x209e5058800901b) (w 0x160238fc8150e3d 0x23861c9869514c2 0x275e2ad855d134d 0xa4600c801b0521)) (q (w 0x28aa505c66d0d3d 0x28ae1ba8827904e 0x1a72530c4b5091d 0xd0c36a4ab78976) (w 0x2c5e25f8a7e95bb 0x1b4a592c46716a9 0x972594c643067a 0x1ff434a425d8076))) (q (q (w 0x2cb62d3869e8ffb 0x2582579c55b15e5 0x18c18a4b5385ea 0x14a40324b5980c2) (w 0x14ac0324b638a4e 0x290c3e9452b8a5a 0x1f4e29e86ca8a5b 0x2d7c2504335866a)) (q (w 0xd1a521c3930d32 0x28a21a3c34900fa 0x285c032434982f6 0x13cc278823702a6) (w 0x2d9628c86bf16bf 0x2db6030805f0c15 0x18225b7c32d05b5 0x1fc2303c60700c6))))) (q (q (q (q (w 0x182633386ad14d2 0x25fa5b9c55b0b05 0x2e4c3e74b8588da 0x2e462f486088f9f) (w 0x260a5c9c3a10949 0x27b40374b9b8bb6 0x2e8e31286c693db 0x1b6a532c5ab14c9)) (q (w 0x2b143564ba98c8a 0x2ece06d88fc975f 0x2ef62d584d70d49 0x12ba3bdc8170ef5) (w 0x1bdc0044bbf8712 0x2f062ed86ac8def 0x206e40e881b155d 0x2f0e3338acf0fe5))) (q (q (w 0x126a5e2c6930ae5 0x1c6a5e3c53308da 0x84238dc0530f7a 0x1c7c03742118456) (w 0x17ec2fe80648e3f 0x1f6e40e87da9793 0x1d8a5e5c53312fd 0x11408a4763901e)) (q (w 0x2f3e25c84a4979b 0x112a3efc7f70fbd 0x1141f047f787fa 0x2f4e1df866497a3) (w 0x9ea5eacb950d91 0xb418c4bd7844e 0x203620c880c8633 0x6c20d7c02b035d)))) (q (q (q (w 0xb41c341b18056 0xe060168380870f 0x74a1c2c02d0709 0xec0eb41d38076) (w 0x75601d81d483af 0x3f213dc09304f5 0xec0e840fd8072 0x3ee01c80fa83a3)) (q (w 0x287207bc03901ed 0xdc0234a1d807a 0x6160488184808f 0x9e213ec09304f9) (w 0xa406942798126 0x34601480d081a7 0x118a067c029019d 0xdc0244463812a))) (q (q (w 0xe0e01683828093 0xee21dac03d0769 0xf41db43b9807a 0xece01e83b2876f) (w 0x2ba21ddc03d0775 0x16845a3402d805a 0x24e0498bd695d3 0x114a05ec0210179)) (q (w 0x7c0214453811a 0x10e0468450803f 0xe6a1bcc02506f1 0xd41ce439b806a) (w 0xe6601a8398873b 0x7020dfc033037d 0xc407241c18066 0x69601181a481cb)))))) (q (q (q (q (q (w 0x5fa05fc021017d 0xf451340898112 0x11463098ab482ff 0x2772513c01515cd) (w 0x156c3fa49dd8062 0x2b9e2ae8a2a8feb 0x2237dc6fb0011 0x1c6402940098dfa)) (q (w 0x1c5e38b80528dfb 0x1ba029c71d00a5 0x1c9c03747198e4a 0x1c7639680a080df) (w 0x1a52050c72b0141 0x1ffc34a47259002 0x1cae40186948e4f 0x1eb234ac8050d29))) (q (q (w 0x1f043d9472d8f82 0x1dce3bc87728f5b 0x1eba38ec7790e39 0x20743b647799052) (w 0x1ebe40e87b08edb 0x2823d8c81d0ff9 0x203c39340a1901e 0x1d4640a87508e4f)) (q (w 0x1cba3abc8150ead 0x205c3a4472f902e 0x1d6640b87588e93 0x1ed23c6c8170f19) (w 0x201c38847b3902e 0x1cc640387308e23 0x1d2a39ac8070e69 0x201c37d474b900e)))) (q (q (q (w 0x1bf63f586fc8df7 0x1e3a38cc7eb0e31 0x1ef4004478f8f7a 0x1be3de806e8013) (w 0x14a3a7c7750e9d 0xe400e40538eea 0x1ee03d801c8073 0x7201bc0370039)) (q (w 0xf400e403b8076 0x1de03b801c807b 0x7203cc0790039 0x227400e477590f2) (w 0x1ef6446801c8f6b 0x723e0c8810039 0x21f400e47eb9142 0x1ffe442801c8ffb))) (q (q (w 0x72400c8910039 0x22d400e4803914a 0x201e456801c900b 0x72407c8b10039) (w 0x225400e48159112 0x207644c801c902f 0x20a00ec8a90039 0x4c04140118022)) (q (w 0x5600a80828027 0x7e043802f003d 0x122023c027008d 0x93c0494049804e) (w 0x9e01380368107 0x1ed201bc8390ee9 0x212c3de409390b6 0x1dd641f87c0849f))))) (q (q (q (q (w 0x1ff23dac85f0fd5 0x210c3ff47bd9076 0x1fae42788008f83 0x20123fec8631005) (w 0x21ac40347ff90e6 0x200e437880e9003 0x205a402c8471029 0x215c40e480790a6)) (q (w 0x76433801c901f 0x175240ac19f1461 0xda2115c5cd0456 0x167c351481787fe) (w 0x183a414c4cb103b 0x165a41cc5cd0456 0xa72425c03d0076 0x4da014c02b0052))) (q (q (w 0xdf441c402b80c2 0x89c2e7484f86ca 0x12440af848a90a7 0x240406d894882bf) (w 0xb3415a88f690af 0x244415b88f290b7 0x12242dc85b10bf 0x19e42e64049811e)) (q (w 0xcb4365408f8cea 0x17a42ef89b090c7 0x21ae2ae857290cf 0x15ca437cac11281) (w 0x26da43cc9d70bbe 0x184c2e0487d90d6 0x22162ef89b69103 0xc94365487d90fa)))) (q (q (q (w 0xb4a437c86f1113 0xe425542d38ac6 0x7342cb488d807a 0x22462ef894c839b) (w 0x244244ac2b91009 0x24a244cc90f0566 0x226644c82bd0592 0x227616782c5121d)) (q (w 0x263a450c73b13b1 0x156c3d848a58ab6 0x11fa456c80b1153 0x1ec441548b186ee) (w 0x74a431c863116b 0x20ac4444b478512 0x2286450812697af 0x1de43ec83eb0b85))) (q (q (w 0x44009809287d7 0x255246cc8d9002a 0x4944fa4bd98642 0x2f7626786a097b7) (w 0x1ec25efc5990d3d 0xcbc3904be18aba 0x11241d94be38662 0x1e2e3c5871297cb)) (q (w 0x11d4239812313b5 0x2fa60dc82d297cf 0x12dc5f5c0f10951 0x236c44f872097db) (w 0x17dc02987e697df 0x11d623a86fa8fcf 0x2fc6234846b0de5 0x163a5f9c7731065))))))) (q (q (q (q (q (q (w 0x13f44584bf58c66 0x2fde2af83ee9163 0x146435d87c716c9 0x2d964f586bc8f8f) (w 0x2d7e35f8b5f0d75 0xf1a5fcc1a10af5 0x4401d4bfb8082 0x11943934bfd802a)) (q (w 0x3006232849c97ff 0x1c9a601c2030b9d 0x15ea2b4c4690ad2 0x2d42414c0586ea) (w 0xdd4570847e980f 0x302608b84f295c3 0x120a605c55d1365 0xe2454d4c0d86ea))) (q (q (w 0x2cbe5a68b2e981f 0x83a608c4651331 0x11ac37b41938326 0x158437c4c1388d2) (w 0x30562cd8a908df3 0x24e260bc3750785 0x24da60cc9370c2a 0x2afc5534c1b8aba)) (q (w 0x14ec5394c1d8a76 0x307e507872494e7 0x308623580b50901 0x4a2611c0bb0531) (w 0x16f40fd4c258e7e 0x30a631289aa984f 0x11c604b84710939 0x392615c9d50d59)))) (q (q (q (w 0x276250849b013a 0x1dd2072c0131001 0x1bf43db4c2d8026 0x186c4c24c2f8a16) (w 0x2b143654c319302 0x5400987c09867 0x1ab261ac8c10022 0x30e617d8c378bea)) (q (w 0x276261dc5f51029 0xb62198c331065e 0x30f617d86ad0436 0x124a61fc0050739) (w 0x2940674c4182a2 0x1c643a24c4382a2 0xd8c1e48380988b 0x312604c82e0988f))) (q (q (w 0x126a625c4d71039 0xbe45574c4d88ca 0x314655d8782989f 0x2a9a237c46f0935) (w 0x8363168391041a 0xbe41c8c81b1055 0xbe41c886ca9037 0x309e0c88c268723)) (q (w 0x26ba622cc450111 0xe2c2374c538ab6 0x315e233847e98ab 0xe02628cc510781) (w 0x160a62cc3650832 0x28c20dac567036a 0x76e54b85e903b6 0xbee17d85f10d59))))) (q (q (q (q (w 0x159e2c086930935 0x308a2f8c4b913c1 0x14c3cb42f785ee 0x1ec2611c04313c3) (w 0x18543644c5b8ac6 0xd4018849e98bb 0x31861ba8b2098bf 0xcbc631c6230d91)) (q (w 0x2340458668865f 0x319e2ae872698cb 0x248a634c7930085 0x2ee2635c2c1113a) (w 0x11141d94bb98342 0x1ca429f4c6d86ce 0x1ca605c8c0c8a7f 0x305a637c50f091d))) (q (q (w 0x8dc18a4c718082 0x31d6232891698e7 0x31de37585230aa5 0x296c26a82c311e5) (w 0x31ee3d0872a98f3 0x31e44924c7d8906 0x2092635cc6b0582 0x1de42734c798ee6)) (q (w 0x16e43644c7f9032 0x20cc1974c8185b2 0xb6c38a877313b2 0xbec26f85030a0a) (w 0x14e429b82f9173e 0x20ce29d899489bf 0x32063b7882d1901 0xb6c2f78145185d)))) (q (q (q (w 0x2e7c35682fb09be 0x137e17c8a690eda 0x2c3a641c5e91241 0x3032587c621071e) (w 0x7ea606c81f0f3a 0x2fa642c18b042e 0x2640a08c878586 0x1ccc3ae8c850532)) (q (w 0xb6c0b4871900de 0x20643b1876b05b2 0x29dc30a8c4f103e 0x137c415832f0d92) (w 0x20f445d82f90722 0x1be4393439190fe 0xbdc05a812908ce 0x1cfc3ae8c850532))) (q (q (w 0x5a438c806f13b2 0x1d8c3b582d905b6 0x1854627881f1032 0x1b2c19786c914ee) (w 0x22ec17c83911036 0xb6217bc87f107a 0xc9417b4391990a 0xbde63582c11242)) (q (w 0x1b1a26fc46709d1 0xf1c465481b8a6e 0x1642635c08d010e 0x14dc5534c898c66) (w 0x4c00a80389917 0x27ee2b189fa991b 0x2762647c1cb03d1 0x3da648c43b02de)))))) (q (q (q (q (q (w 0x193c36d4c9382ee 0x2a5c3e78666992b 0x186c2f482490482 0x53410f87148f9f) (w 0x1aac35687cf1922 0x282452888210d92 0x113c1df85730f86 0x156c2f486650cce)) (q (w 0x122a10fc0350c36 0x233c27d8c978962 0x15cc35986ab06d6 0x1fcc3f886b914d2) (w 0x156c2f48c6511a6 0x326e38a8c909933 0x8841b9814d0f9e 0x292435586ad0d92))) (q (q (w 0x29a45288a310ae6 0x1fcc3f887ef0d72 0xd430d855b0bd2 0x1b241a886ac993b) (w 0x1f0c5048a511042 0x3274333821f1492 0x186c64c861b0bd2 0x2f4c2b9421f8726)) (q (w 0x20b441786b913fe 0x156c2f4821f0d8e 0x278c0d2421f8c36 0x10540a6871b0e9a) (w 0x1ab463282210312 0x292454b81db0d56 0x29a44ff8a310ae6 0x20ac41786b90ff6)))) (q (q (q (w 0x186c2ad85e9105a 0x10ec207804283b7 0x1aac208804297a7 0x2f4c2b98a091042) (w 0x3194332871f0f26 0x1f3c0b7855b0bd2 0x10ec10f80350d92 0x1f3e30d81db0d8e)) (q (w 0x1c9a5e9c0351935 0x1dec37b837908d6 0x1c9a1bcc4150312 0xde43be83990932) (w 0x292454b86ab06b2 0x1fec5348a310ae6 0x1f3c3f987f10d72 0x17a401a821f0876))) (q (q (w 0x186c0ed86c70ab6 0x1ab41a88666843f 0x1f443fd8a690fe6 0x76c364821f0b02) (w 0x76e2f4855b0c36 0x30da10fc5610f61 0x6744f94305860a 0xe662b0872686f3)) (q (w 0x31da24ccb4f0ae5 0x10842a7477b82b2 0x1afc11b877b00ca 0x308a3bdc5230d76) (w 0x1aac18183010822 0x2a143f8477d8d5a 0x15cc4f9cb570f9f 0x7e25a7c55d0c2a))))) (q (q (q (q (w 0x1c9a61bc243031e 0x1ae42b94c7788da 0xd8c1dd4c99903e 0x326e09784f68777) (w 0x3276188831300c9 0x327e24f8acd0b09 0x3286030805f0c19 0x1b52651c1a31669)) (q (w 0x211a652c18502ea 0x5e41a24ca7856e 0x32ae5a688189953 0xa2656c5e90039) (w 0xb0c3e040298636 0x340058ca704fe 0x1a8426a87bd001e 0x2c007800d0dd6))) (q (q (w 0x329e2998ac08637 0x20fc2d081db0f69 0x1a8c377801d0582 0x28bc26a88730d42) (w 0xc6c40182c31076 0x20ee005800d001e 0x20ec42182810051 0xa618d805d00b6)) (q (w 0x16e395872d0b89 0x1762aa869b0aa1 0xc6e2af856113e9 0x1bca41dc6930905) (w 0x69241fc55f0ac2 0x296a421cbf10e8e 0xae442348738976 0x2c014880104fe)))) (q (q (q (w 0x1f02423c00f001a 0x20044238caf858a 0x3c006800b0052 0x1ec42b6847e8017) (w 0x18cc60a400d94aa 0xa623c87b0801f 0x36534800d0d55 0x1ab2423c20b0b9d)) (q (w 0x14ec5874cb185ea 0xb8e171820e961f 0x5260a68149167d 0x104620784111691) (w 0x2022659c6e10da1 0xe4c2e24cb5969a 0xbc457a86ae996f 0xd6e1ad83ec9973))) (q (q (w 0x32ee1c9855b0f91 0x165a65ec4150d55 0x18a438f4cbf888a 0x330e0e885969983) (w 0x14fa662c6eb0d7d 0x1a8a663c6cb14ee 0x156c3da4cc98b42 0x5ce0b980fc9997)) (q (w 0xe3e29d838f0935 0x2bfa666c6e70da1 0x30ce27f85331866 0x702667c2610699) (w 0x13fc2404cd18ea6 0x13fc3574cd388ce 0xdd441d8b0a99ab 0xf0c217845299af))))))))) (q (q (q (q (q (q (q (q (w 0x11ac3d84cd9878e 0x9bc17f860899b7 0x337e19d86da99bb 0x338607884bd0951) (w 0x338e36d86750da9 0x127a672c64b0db5 0x16846474ce788ca 0x33a637586ba991f)) (q (w 0x1732675c6ef0d3d 0x1b52676c3fd0c6e 0x14cc3654cef8dbe 0x33ce195872099e3) (w 0x131c67ac6e50d41 0x33e6386801e99ef 0x1272543ca8708a5 0x18943644cfb8a66))) (q (q (w 0x33ee2368cfa99fb 0x1aba67fc1db0039 0x151c2794d018a0a 0x31c61c98c709a07) (w 0x2a52682c3b5095d 0x19c42aa4d078b3a 0x342e2998b449a13 0x34362fa83010d59)) (q (w 0x27d2687c5a70d49 0x205651888150336 0xde61bb836f06f1 0x1b324fac6e10d75) (w 0x1afa366c53d0656 0x27ac18986eb16c6 0x34460058601006e 0x184430d884b0f69)))) (q (q (q (w 0x200413f88949a27 0x1b8435f48959a22 0x345632285969a23 0x2c4a689c00b1a25) (w 0x54c09b4d178a46 0x346e2798a151a33 0x346a68ec29b195d 0x346e00586c100ee)) (q (w 0x9ea68fcd1d091d 0x8a41714d21845e 0x348e20c840085c7 0x348c2e98b210ff9) (w 0xdac34c880b150a 0x1ec4008d1d0926 0xb8c68d8d17003a 0x1bac00580790d82))) (q (q (w 0x1a62171c5230d76 0xa6c0674cb5996a 0x122c24984cd1a2f 0x8dc3058b6d06fe) (w 0xf4c0f387749a37 0x57468f84930592 0x27ac3e081b11a42 0x1afc11b8d1b112a)) (q (w 0xec03c8027006e 0x2c32f852305c6 0x15cc2c98cca9a3b 0xec01e836b07a6) (w 0xb2c3de4ccb8016 0x1f04262848f0192 0xb8c01b889513d6 0x32d268fc00b0a46))))) (q (q (q (q (w 0x347c3fe8d218aba 0x2f865f087fc9a3f 0x344c691c5330d8d 0x13cc37080930ffe) (w 0x148c0ae81510d7e 0x203c34c880914a2 0x2c01c803d095e 0x27ac2ff83810926)) (q (w 0x347c34c880b17c2 0x2c29182e3006e 0xe0456d8cca8bff 0x27ac0a88493091e) (w 0x13cc278841d0806 0xdc2ff846d0126 0x148c17185d700f6 0xe401e84af101e))) (q (q (w 0x1bac40080938016 0x17fe171867f003a 0x156c3ba85a30f69 0x20025f0c57317f2) (w 0x282440886990dd6 0x1afc2ff83e117c2 0x9c066815d0f82 0xdac24785d7007a)) (q (w 0x148c24584250702 0x2c825f0c00b05c6 0x1afc375880115b6 0x27ac00e8d1b0ffa) (w 0x10941c08be11506 0xb8c01b848b06d6 0x725f0c00b0a46 0xb8c33c80938126)))) (q (q (q (w 0xe042494d1f9002 0xe02692c6030fd2 0x57468b4d27884a 0x13246938d178926) (w 0x347c35f8be105c6 0x27ac68d4d298a46 0xf4c24987e902ba 0xdc68f86bf1a52)) (q (w 0x2c5f0852305c6 0x349c68b86be9a37 0x346c26584cf0d36 0x345e5f0852305c6) (w 0x200468dc9f108a1 0x1ff456f84cf101e 0xa6c00e89eb019e 0xe401b8d2502ba))) (q (q (w 0x345c2c987b517c2 0x124c3f5803b007a 0x2c29182e31a4e 0xdc54180928537) (w 0x9ea049c00b05c6 0x2e0c3ba81e70d02 0x24c02f80cd0f82 0x202c5428a310332)) (q (w 0x175c03c80270d32 0xf468b85930f6a 0xb8c69384930076 0x2c291829b0d7e) (w 0x24c26388008127 0x17fc1ee409397c2 0x1a644058a851996 0xb8c2eb80271a3a)))))) (q (q (q (q (q (w 0x2f8404984cb1002 0x79e005803d1a2e 0xf743f4867f0d7d 0x202c5428ccb0926) (w 0x20040f3801d0d32 0x2f8468b80930996 0xdc17185d70a46 0xde005803d004e)) (q (w 0x24e0b0815505dd 0x27aa0f3c00b1401 0x2c4fe429b8016 0x196005806485c7) (w 0x280a1eec00b1431 0x2c54145ff8016 0x1a060058aee8cff 0x2d8a4f5c00b1791))) (q (q (w 0x2c29549fd8016 0x212e005884a8a57 0x223201ec00b0079 0x2c01d488d8016) (w 0x1ee005807a8077 0x1da01cc00b0071 0x2c03c40778016 0x28060058bfc80f3)) (q (w 0x1dea501c00b16bd 0x2c5b2477b8016 0x2a0e0058c8c9433 0x11ba005c00b1939) (w 0x9b4390435986b2 0x5400887bc88df 0x15ea577c8b90026 0x20125afc0250046)))) (q (q (q (w 0x23140098011002a 0xafe2f982be96c7 0x153a5b2c1c90b21 0x1afa5e4c461098a) (w 0x19fa5f0c29b0626 0x2ff635f86bb061e 0x139c0b381451141 0xc3435e48a189da)) (q (w 0x2ff429489fd0cfe 0x276437c87b097fb 0x10e40b38099049a 0x1ebc27384df0d96) (w 0x32360a781368873 0x192239c47308e9 0x122a23ac42702c2 0x1eb44184c9d896a))) (q (q (w 0x28d455d85669997 0x17bc17e87128acf 0x2222f7c6ab0d5e 0x4161aa8147020a) (w 0x20120a3c24118c5 0x2582120c28d051e 0x318e4a0896917d2 0x250268bc5d90b81)) (q (w 0xeec1f14d1d85ea 0x32c24743bb87c2 0x44c05180fc9a3f 0x22d467840a3822a) (w 0x4d427b4d2588da 0x34ae2328bb49a53 0x1aaa696c7fb0b01 0x17a457e4d2f89fe))))) (q (q (q (q (w 0x34c627f8bb095fb 0x1aaa462cac11189 0x177c2ba4d338a06 0x34de2fc8b129a6b) (w 0x284634c8a110aed 0x2cf269cc4bd176d 0xcac6604d3b8bb2 0x1b2c36387130652)) (q (w 0xc9414388c89a7b 0x1a644048a510d96 0x1a644048a51118a 0x198c1e348c591e2) (w 0x1c343a0801f020a 0x119438f82cf0906 0x2334468853d06ea 0x12f426984c911aa))) (q (q (w 0x2141788bb701fe 0x1e1c4058a5510ee 0x1a6440987091022 0x24407c80950aa2) (w 0x1b0431186c5087e 0x3e4360408581f2 0x198e05c8776820b 0x15523a0c20f0ba9)) (q (w 0x21de07c80950122 0xa7469fc2c51869 0x2b4039807100ea 0x202c542857b0332) (w 0xffc2784d418d32 0xdd46a08cd69a87 0x202c5428a55119a 0x2eda466c8e90d32)))) (q (q (q (w 0x175c35a88cd09a6 0x25437588e90aa2 0x233643b809101f2 0x6b4464830b1a7d) (w 0x29444668105010a 0x23c447286991012 0x2314038807300ea 0x1bac47486e10dda)) (q (w 0x16fc621408590ee 0x13c41ff83810926 0x234426484f3098a 0x202c54287c5010a) (w 0x16429988d90d32 0x2394039807100ea 0x1bb4462855111e2 0x21dc37588e90dc2))) (q (q (w 0x16604880f9012a 0x154402c8d3911a9 0x23a404880f9012a 0x6b202cc8770dd6) (w 0x10fc33240718c2a 0x294453940738862 0x1efc2a040759576 0x76c46e40858dfe)) (q (w 0x23c416688bd15d2 0x16447688b90dca 0x2edc47486ef11ca 0x155202cc8b9138e) (w 0x16404a809100aa 0xa9202cc8b914b2 0x2d1c15540f988ca 0x11be135846e820b))))))) (q (q (q (q (q (q (w 0x135402a80950aa1 0x11fa02ac09100b2 0x230202cc50706e2 0x23a416282b91696) (w 0x1424357405580aa 0x1e9a04ac3030123 0x5ac24e45418e02 0x2792380c6cb0b7f)) (q (w 0x1aea3dfc82b14d2 0xd9c1da47c58bf2 0x22e65ea8b5690ef 0x14b42c148bd8c2a) (w 0x2306193855b0372 0x1b2a462c5ed0e25 0x2e3436448c98656 0x23462328b4c919b))) (q (q (w 0x33a46acbc508fd 0x2a142b940cf8032 0x2dca46ec80b0ab6 0x239631786c90492) (w 0x15d2474c55d1a75 0x2352476c5610312 0xa7246aca55150a 0x2a241ed48f1815a)) (q (w 0xc2e18586c0938f 0x1ab252cc4650fa9 0x4c5004a7385f2 0x97602a825c9403) (w 0x2a2649181cb1355 0x4400a80131095 0x2b8e5718ae980aa 0x1ed25a3c7d51285)))) (q (q (q (w 0x1540098011002a 0xf7c22083e29697 0x2ede0548c928883 0x64a43bc44510ed) (w 0x86c613419384ae 0x95e01a8c908437 0x345a56ac56315a9 0x21745f74bc58aba)) (q (w 0xbde14982f697ab 0x19521bcc02306f1 0x192329c6530102 0x328a32ac05502a2) (w 0x16dc43c4bef8bc6 0x2d3e2ec8b4e90f3 0x2802613c2c11239 0x324612f8a0180aa))) (q (q (w 0x2872649c6e50da1 0x94c0f54ca382f6 0x5400888029a2f 0x242a69cc0550026) (w 0x34ee4928979177a 0x1b4a6a0c2610cad 0x192c3684d458c9a 0x35161a08d449a8f)) (q (w 0x27de234819d13ed 0x156c6a4c37515f9 0x35362ad85729a97 0x2a0e02a80111505) (w 0x24bc49a86b31259 0x2bfc49c4d4f9272 0x1b5465186d09aa3 0x2a409b4ca380aa))))) (q (q (q (q (w 0x35562f489629aa7 0x4da6abc5e91271 0x356627c84f102aa 0x24426adc17b0689) (w 0x357e1568d5d8582 0x100a6b0ccab0d55 0x11945794d638836 0x359e1c987f49acb)) (q (w 0x22244954d6986ea 0x35b631288c09ad7 0x22226b7ca691961 0x35ce6588d71958a) (w 0x128a6bac6250fe9 0x35de29e86cb02d6 0x2c026bcc3e51441 0x20ac3674b899712))) (q (q (w 0xdd43fa4d7b8f62 0x35fe25d84a49afb 0x32c26c0c1c703d1 0x36160d68d83958a) (w 0x2dc440c4d879256 0x36260ed893896e3 0x32325b8cb710d55 0x1da646c1770152)) (q (w 0xcb415140e781ce 0x175c22686868547 0x207c3ce8b489b17 0x1a462d486909b1b) (w 0x1a626c7c6410da1 0x5e42794d91915a 0x365631289369b27 0x142a6cbc2f51255)))) (q (q (q (w 0x1c543db89d90a72 0xafc0a682210dfa 0x177c580862b0aea 0x24da285c55d1632) (w 0x156c58547b78bb6 0x354e0bb8d529b33 0x29026cdc6510db5 0x47438e4a418b46)) (q (w 0x47638a86f70166 0x13ca38ec5a10b21 0x19428a8d9d8256 0x10026cfc05507ee) (w 0x1282200c44506ce 0x2b361c98451159a 0x368602a8be10d75 0x147428f800b1431))) (q (q (w 0x96c1074da380aa 0x13da107c5d30b9a 0x2dd45b94da58a2e 0x148429280649b4f) (w 0x13141c04da980aa 0x127a6d5c48f0926 0x97c0e84c5198a2 0x354a0e8c5930b1e)) (q (w 0x12bc2788dad82aa 0x36c62238daf89f2 0x30b602a80151859 0x173a684c66f1a11) (w 0xa726d9c0550536 0x2c5a6dac237046a 0xc9c4de4b178dde 0x15400a80e49b6f)))))) (q (q (q (q (q (w 0x34d62ae8d3481cb 0x36e6065815b091d 0x19225bc4b70921 0x145e02a851b0a2e) (w 0x54009803d0b29 0x146e02a8a010022 0x79a6ddc3a70b29 0x15414d41e780aa)) (q (w 0xb8e02a82e28537 0x2872032c05500c9 0x1540234a1d80aa 0xf7602a83dc808f) (w 0x17fa0bfc05502fd 0x15433f45ff80aa 0x1a0602a86808cff 0x27aa3f4c0550fd1))) (q (q (w 0x1544fe49eb80aa 0x14ae02a852a93fb 0x4200ac0550029 0x154009401180aa) (w 0x1f1e02a87c68027 0x1dea501c0551405 0x15450c477b80aa 0x2e02a800a9433)) (q (w 0x2f825fec05517f9 0x15423a4be180aa 0x18dc31c801080ab 0x294e52981ac88eb) (w 0x2ed26dec6150e09 0xb3c48c4bb58a66 0x370616289309b7f 0x2eaa6e1c2b9128d)))) (q (q (q (w 0x37162ae8b190bbe 0x12525fec6ed17f9 0xc9c4a34dc786d6 0xf9e1f387209b93) (w 0x372e187830d00c9 0x4a6e6c6830aa5 0x2bd45e04dcf8412 0x2f942c94dd185ea)) (q (w 0x180c0054be58b22 0x263a301c6bf0d76 0x1be26e9c9930c36 0x3b40be4dd5824a) (w 0x24126ebc1810686 0xae447b4dd985a2 0x132c3514ddb85a2 0x1b8436a4ddd8b56))) (q (q (w 0x34462918d109bbf 0x1926f0c4b50949 0x13cc278812f07ee 0x57421280649bc7) (w 0x3302530ca61193a 0x9d43454cc18c56 0x193c3288a828d17 0x29ae5358a6c9bcb)) (q (w 0x379e2648da9091d 0x7ac0f4822d04f5 0xb6c27d8c0884f7 0x4c4074c0994da) (w 0x1822407c0150022 0xffc107460984de 0x37a63a58716841f 0x15d26f5c0f3095d))))) (q (q (q (q (w 0x1ffa6f6c5d913e6 0x37926f7c011002a 0xebc01e4de581ea 0x37ce1ff85cc9be3) (w 0xd0c076c0ed0555 0x168c3278dba9beb 0x168c1d189ce9b77 0x1b441a18a1c939f)) (q (w 0x3c425e84ad0daa 0x37e614480769bef 0x29cc63ccc7905b5 0x17644f94dfb85f2) (w 0xd0c36d49f39772 0xa2c14480369bfb 0x12de06584b69bff 0x38061b58375128a))) (q (q (w 0x24a25edc12117b5 0x38061628ddb1c02 0x37c2701c1ab0539 0x2b92702c2850506) (w 0x6a46c04ae588c2 0x11fc233898c9b03 0x18e45414e079692 0x181435e4e098c6e)) (q (w 0x27dc23f4e0b8622 0x27de5198c21090e 0x1f42610c0131bdd 0x1e243954def8fb6) (w 0xe4c23283c10e57 0x26b427f899a9c1b 0x38462ae84989c1f 0x2a407e4e138bb2)))) (q (q (q (w 0x109c2e64e1582ee 0x24ec15c89289c2f 0x264c59089909c33 0x38765a789a69c37) (w 0x387e4d4839312e9 0x249c49f82af12a9 0x254c157893c9c43 0x387c6ba4e23924a)) (q (w 0x26f44d489b11326 0x1b9c2a74d7590ce 0x30a661489b29c4b 0x26fc67e8aa510f1) (w 0x247a552c9b31356 0x15dc43c89370342 0x38a635c8e2793ae 0x1292715c82d0d95))) (q (q (w 0x25621e4c3d30792 0x2602716c95b08ca 0x264a717c9830ac6 0x160a718c98508ca) (w 0x11444964e338ac6 0x38d649a8931126e 0x4da71bc3d3091d 0x76c4b14e3982a2)) (q (w 0x38f60bc84f49c77 0x38fe49382cf1381 0x2e42720caa51381 0x26f4137861305ea) (w 0x270c4d78969136e 0xb0449d4e43924e 0x98412c85ce9c8b 0x259416588f89c8f)))))))) (q (q (q (q (q (q (q (w 0x392e16789269c93 0x387648e8e1d1351 0x2422726c2b912a9 0x376c4a88e4f856e) (w 0x26d42ec89ba9ca3 0xcfc0094e5390ce 0x38dc1c04e55867a 0x265c68d89ba9caf)) (q (w 0x39664bc89b5135a 0x254a566c0db1599 0x107c1c34e5b8572 0x64015441f87a2) (w 0x270a015c383070e 0x76c4dc4e5d90fa 0x39864ea8cb09cbf 0x26244dd8b1112f1))) (q (q (w 0x219c3564b11936a 0x26d458f89ba9cc7 0x39964108cb0963f 0x13c2733c0a51c71) (w 0x54c6a94e698632 0x1f0c51a84509cd7 0x39744cc89af12f6 0x2542736c9b7137a)) (q (w 0x39c61628e6f855a 0x72739c2bd1859 0x16846614e758022 0x10641b28e569987) (w 0x13cc0bc8e6709e2 0x18944d64e579cd2 0x365449a4e69936a 0x39de62c84f09b2b)))) (q (q (q (w 0x39e6406836500f5 0x395e72b82eb09e5 0x33f273dc0810689 0x39fe2b18e7d916a) (w 0x260447e8acd1309 0x260c4be894512d6 0x26dc2ed89bc959b 0x3a0e5ba8ad49d03)) (q (w 0x24f2742c2db12c9 0x3a264928e878582 0x3a2e4af861b12c5 0x248a60ccc19127d) (w 0x19645744e8d9c8a 0x257c63189129d1f 0x12942618bb698c7 0x2fa44924e91895e))) (q (q (w 0x2fa64da8953135a 0x257c17c8c8114e5 0x39e42784c8199fa 0x397c4d54e79941a) (w 0x38da72fc9c1137e 0x13c42798c591cce 0x3a4e737893a9c6f 0x17a44a782ad1271)) (q (w 0x3a564158a690d5a 0x3a5e0aa8179026d 0x2a1453486ab163d 0x3a5e74b84f8963f) (w 0x3e44df4e998032 0xb274dc989132e 0x3a6672b83191d32 0x1a644c38b491329))))) (q (q (q (q (w 0x1f2c50487a11022 0x26fc57e89b89d3b 0x2c7e7298b1e9d3f 0x177c750cadb10d5) (w 0x5400980110ffa 0x12b46a984f89d47 0x3a9e0e585969d4b 0x3a6672b850f1d31)) (q (w 0x3a7a754c28300ed 0xa92755c9ab0ab6 0x1b42756c9591c5a 0x11444dd4eaf84c2) (w 0x26d44bc8997135a 0x38d671a89389d63 0x24da759ccfd1301 0x262a75ac9391762))) (q (q (w 0x2232759c9831d66 0x265a75bc283050a 0x19275cc98908ca 0xffc74b4ebb8a2a) (w 0x2e7c49d4e978032 0xb472b4ebd92ca 0x242a72bce570a1e 0x3afe49e89530562)) (q (w 0x3b062528a1d0da1 0x270a761c5a90701 0x174a5d2c9bd174a 0xbac27c4ec5840a) (w 0x394c74e85729d8f 0x26ec58089b09d93 0x2a1441087f10cce 0x3a7a765c5731412)))) (q (q (q (w 0x3b1a74fc9b30aba 0x395e74c8e5706ca 0x3e44d98b211371 0x260a70dce9d1c36) (w 0x3a7470d89851642 0x96412982389643 0x108c287838484b3 0x26a431289b09c37)) (q (w 0x186c30a89a69d33 0x2c045a94e999d32 0xaf44a94e9d8d5e 0x4da15ec9bf124a) (w 0xc944b04ec78022 0x25941928e409d9b 0x3b3e19289669c83 0x31641c0842309e1))) (q (q (w 0x2534448886a9da3 0x254c31289e69da7 0x3b564b389ad136a 0x270c72e89d51601) (w 0x5cc0884e5d936e 0x24a20b9c115050a 0x200276bc2b91ce2 0x3b663e087750592)) (q (w 0x173276dcc0300ed 0x3b7662c85b30c66 0x2d8a76fcb750359 0x3b6c0324ee19182) (w 0x173a76dc12b0262 0xbe416f4dcf9b9e 0x3b9619389409dc7 0x1262773c4471019)))))) (q (q (q (q (q (w 0x39c470c4ee988ca 0x3bae0ed894e9c33 0x24d2776c9d514e5 0x3bbe4af89a9189e) (w 0x726fcc28b1bf1 0x34e45a58013032e 0x3bc66e78078832f 0x65e56d8011032d)) (q (w 0x2d2c0098cff1841 0x314c5d24cff9a72 0x314e0088cfe974b 0xc642a881711c6d) (w 0x13c427983d307a2 0x23da67fce1b1da2 0x174a70dc2b30596 0xa9212dc5cd04b6))) (q (q (w 0x692779cad90296 0xad44a84de99bd2 0x2c0c4a54ef59246 0x9140fd4ef79286) (w 0x17120fdc2df05b6 0x3be6483894f1c3e 0x2d6e4c78b5b1205 0x12b62798e6b0959)) (q (w 0x24fa58ac1531629 0x19dc2aa4e6b858a 0x13cc76d81710cea 0x3046608898a9df7) (w 0x32c277ec5db1961 0x3a064b489c31d02 0x25a277fc32512bd 0x1e243fc4bd997b2)))) (q (q (q (w 0x1ede3db89388ff3 0x24e2780c0a90071 0x199a781c96305ee 0x29cc49a4f058bb6) (w 0x2a0c1554f0792be 0x132468f4f099402 0x3c3619289569e17 0x3c3e3128a4d1565)) (q (w 0x2fa65f48b751da9 0x2d4c2ed8a6d12c5 0x24aa76ac6af0d56 0x24aa788c2f505fe) (w 0x3c4e35782f515fe 0x6b2535ca6b0d31 0x2b140d64f158c36 0x35c45364ac594da))) (q (q (w 0x3c5e37286d49ae3 0x24ba78cc26f1721 0x3c7648b8f1b8582 0x3c7e48e82c11269) (w 0x3c8649382b512a9 0x3c8e48782b51251 0x2ddc4944f2585ee 0x279c6314b77921e)) (q (w 0x1ae43fd8a511da6 0x24fa631c81f1032 0x21aa769c9270582 0x186c4604f278d72) (w 0x26b44dd892512a6 0x1ec03b8c529e53 0x96c32d4f2b80f2 0x4cc27a425b8b9a))))) (q (q (q (q (w 0x3cb619389508cb7 0x35b44a24f2f954a 0x3cc64c089171306 0x24644c88d6d128d) (w 0x23943904d6d931e 0x26cc167891e9e67 0x1ec03b81969e6b 0x21e20cbc80100f2)) (q (w 0x158c7874b239646 0x265c4da89790d32 0x3c3e4df89c3135a 0x2f0279bc28119fd) (w 0x1f6c2e14f3985fe 0x3cf6193894a9e77 0x3a3a6dbcdb7129d 0x3cfe03c807b00ee))) (q (q (w 0x2f027a0c1df04c5 0x3cfa5d5c5db1756 0xa3473c4f43851a 0x2d8a7a2ccff1cf3) (w 0xa3c76c4f47855a 0x174a76cccff1e6e 0xe046d28f4985da 0x3b642d1838318b2)) (q (w 0x3b721c1cf4519fe 0xe0a6d2c59b0b3a 0x20121c1ccff051a 0xe401d82b30556) (w 0x3d2e193894c9dbb 0x34a44008edd0f81 0x26cc59189be8f83 0x2474312891e9a53)))) (q (q (q (w 0x70e0e182629dbb 0xb9e27b82e70ba5 0x3b6476184190f81 0x33fc79b8e57051a) (w 0x3b0e14781968f83 0x33fc146836b0d82 0x3b0a76cc3830f82 0xb9c20c8dcb051a)) (q (w 0x33fc3e08ed906d6 0x3b42173cf450706 0x3caa1c1c2e70b4a 0x106662c859f051e) (w 0xb9c20c8f4909ed 0x3c5c1c18cff051a 0x28543608e5705ce 0x2ca2173cf4519fe))) (q (q (w 0x2b044a643838dc6 0x1f0612885968833 0x8e24e4c2b91391 0x2c0a560c1fd1e82) (w 0x2d146db4ec388ca 0x154220cc6cb0832 0x15744da4dcd9b9a 0x21ac5fc891e9db3)) (q (w 0x1f0612a87c097f3 0x24da79bc1db1b6d 0x37325fccbf910d6 0xd942784f41898e) (w 0x3d1628782e785ce 0x26fc4b282f91a51 0x29a474e4f499276 0x245415a89429e9b))))))) (q (q (q (q (q (q (w 0x3d4621183869e9f 0xe1a7a9c2290ba5 0x167c1c34f558b4a 0x3a8e75180e49eaf) (w 0x190436b86830895 0x1b5e22d844a8d07 0x3d664d980f91305 0x12927adcaff126d)) (q (w 0x3d7e36a8f5d8a8e 0x3ab27accf591321 0x3ab674d8a6b94d6 0x26444a381b91c65) (w 0x25020dcc919131e 0x25844b4895f1636 0x3d861928bd89637 0x38fc79782811131))) (q (q (w 0xc2476b48998b52 0x112c00a82711582 0x226472f85af0ca6 0x311c72b836b050e) (w 0x13e40998387083e 0xe1428a80651d8a 0xb9c2118f450632 0x226617f893a84e3)) (q (w 0x2b0672e8ead1c81 0x155c560808f04b5 0x4dc752807f02e2 0x311c27d836b04e2) (w 0x641c383d3083e 0xe1428a831909f2 0x23e17384231e8a 0x1a0c37386d90029)))) (q (q (q (w 0x9c44eb8ec884e3 0x13ec1b581331d8a 0x1454032831909f2 0xe14623808f1ebe) (w 0x395c17384231e8a 0x3a6c5358eaa84e3 0x4dc0b885570dce 0x14540478f5f04e2)) (q (w 0x13ec72b836b09f2 0xf4c20f8319188e 0x108c1c28019070e 0x3b2a047cf4505ce) (w 0x160c0d9826304ca 0x2c7c74c8e1d0fa2 0x194c72989d71cba 0x194c225801503fa))) (q (q (w 0x145409980651d8a 0x13ec72b836b09f2 0xe1420f8319188e 0xe1c04785ab1eaa) (w 0x9c67a282e70846 0x2fa474c8c631d39 0x96c0e98e5d0556 0x354c09b807f00fa)) (q (w 0x395c1b584f90a2a 0x6c00c831909f6 0x23c2d58f55070a 0x3d141738423070e) (w 0x395c0478f1704e2 0x289a047c2e70a26 0x207a0e9c4a5097a 0x394c355825b9e4e))))) (q (q (q (q (w 0x14540328ec51eb2 0xf4c2cd84a51d36 0x13ec1b58319070e 0xb9c2118c47011e) (w 0x166c59042719e8a 0x13ec287836b070e 0x13e40aa8d53095e 0xe162118c4706ca)) (q (w 0xe1c1e986f10aad 0xe146d2850f083e 0x13e40aa813702e2 0x9c467f801906ca) (w 0x144c04782e70846 0x4cc27c415585ce 0x3a8c69c4271802a 0xdac5d684f90266))) (q (q (w 0x3ab474f43858846 0xe146d7850f06d6 0x338c6cd82e709f6 0x1b6c773864f0b12) (w 0x395c04781551752 0xe1c1e48b20870b 0x2ea467183850a32 0x13ec72b836b02aa)) (q (w 0x55604782e70846 0xb9c211850f1ead 0x26ca0aac08f02aa 0x9c2173c9ab15aa) (w 0x8040fe803d0756 0x1d6a100c4f9026a 0xfe400a43858df6 0xf4e1fc807a8757)))) (q (q (q (w 0x3412225c50f0915 0x12ba2c4c0151506 0x144475d465390ee 0x1b6631c88468d07) (w 0x392120c2870481 0xf5c2a948478022 0xf9427843d78aaa 0x192560c4fb14d7)) (q (w 0x13cc278812f07e6 0x2fa656085c0963f 0x124a631c3a106d1 0x2b1c3644cff8a2e) (w 0x25e41c989969a0b 0x2d8c73980e49b4b 0xf4e1e984f081cb 0x270270ec51709e5))) (q (q (w 0x3a643644e419e5a 0x36dc30d8f3c9caf 0xcc272ec6cb0d8e 0x143c7854e738f1a) (w 0xf1420784529d37 0xbe416c4e9f8786 0x1b240f7852e9d47 0x14be3b7882d05b2)) (q (w 0x3a7e37f87971d3d 0x33fa752c12d09e5 0xf342544cff819a 0x1fec56a43cd895e) (w 0x3ab6039843b0fe6 0xa722b2c5650b01 0x3a401c4ebb818e 0x182617a860881d3)))))) (q (q (q (q (q (w 0x1c4a253c4b9094d 0x20ba764c5090a0e 0x6b458d4ecb8fbe 0x3b9e0d6892a9637) (w 0x124a793c1ad12b1 0x35e42784f2d818a 0x12326bccb0109f6 0x5540c283db0212)) (q (w 0x373433c8171029e 0x1184262850f1792 0x29a46bc43db94ba 0x5bc29f4d798fb6) (w 0x1a0c2a74f2f8876 0x3d562878bc89e8b 0x3d5e23084b90a9d 0x5c47acc14f0309))) (q (q (w 0x10540a68bd29ec7 0x2b544728cfd0442 0x34d443c8b011632 0x2a145348a0f14a2) (w 0x3d9640588111012 0x22ec41e89250d32 0x6b45fe89129ecf 0x1a64312880914a2)) (q (w 0x1e2c1ad4f679ece 0x1054110814d086a 0x34d443c8b191442 0x29a441686b91712) (w 0x1e2e363882b0fb6 0x18941678f6716fd 0x3d9e21b835a9713 0x3da628986ed0c05)))) (q (q (q (w 0x2e247b5c2cf1239 0xddc2f985729713 0x14240a486ae9edb 0x14f44ec87150293) (w 0x33ce04a8cf29edf 0x2dee1b58b7b011d 0x3cd2225c4c50895 0xc1c0484b899712)) (q (w 0x3cd61fb84288123 0x14fa69bc5131a6d 0xcc21d8f719ede 0x1b140b78b730b02) (w 0x23945248a6914aa 0x20245288811141e 0x156c4058a851eda 0xd401985849ee7))) (q (q (w 0x17cc65e8d4c9eeb 0x10a265eca69150a 0x10a62fd83f70a22 0x2dca7bbc4170ae5) (w 0x22320dbc1b70c5e 0xe941d080f31b9e 0x3d127bcc4a50952 0x38247bc85fd0cf2)) (q (w 0x118425c84a901ea 0x29dc7b789189c13 0x34344888f731c12 0x21fc41e84db0572) (w 0x32f45348a551176 0x204450788e51016 0x245c34c880914a2 0x2e242d982cf124a))))) (q (q (q (q (w 0x3de67b687149e8b 0x2e2469b8f451ed5 0x29a465e8cf29e8b 0x343447286cb1ef7) (w 0x1d45348a0f14a2 0x202c408880908ca 0x23cc67086991232 0x20f415c82d11222)) (q (w 0x249448b88bb10fe 0x1b027a2cf45059e 0x10bc2c04f7d8016 0x30b60088c2c9eff) (w 0x3dac5c48d371e89 0x1234061803c9a6f 0x5541ed81851b9e 0x19e433a814f02e2))) (q (q (w 0x2f246e689e91a86 0x19d6262850f14ba 0x3cb42498edb1c71 0x16ca6e6c4f31a86) (w 0x19271cc1550896 0x38e469b4f2d99fe 0x15640ab8c6e9c73 0x19ec4f58517098a)) (q (w 0x34dc71c85fd0cf2 0x318a0abc5b31712 0x145c6f1455987fe 0x382446889949713) (w 0x1abc40c82b512a2 0x318e4b282f50ab6 0x1c544ec816905b5 0x34de542876d1876)))) (q (q (q (w 0x30ee61d89d51a19 0xad44ca8e0912a1 0x1b2431789d90a7a 0xc9447388ab14ee) (w 0x34dc70488329c73 0x1fec15a81b712a2 0x1c5471c882d1056 0xbd463185090a0e)) (q (w 0x21a41408965064a 0x261c61d88e71156 0x11943d84833937e 0x254470489950ab6) (w 0x2594444882b056a 0x261c49188330502 0x20ce0ab89ab0b66 0x34de31683970b01))) (q (q (w 0x5542d9844b1065 0x33ce1948cf29067 0x20ce41981571d19 0x2002704c1550895) (w 0xb9a6f9c28d1be6 0x35e425287d10712 0x26ac4d986250972 0x26ac73f89b29e8b)) (q (w 0xc0c35c8f789ed7 0x177c2e18dc50fba 0x6d462d87d09ef3 0x27643ac8f7903f2) (w 0x14f42328f6b0652 0x239c45588690a76 0x18944df8c3b0ab6 0x26527b5c9ab1366)))))))))) (q (q (q (q (q (q (w 0x26fc16a8f6b1e8a 0x26ac3128d8512ca 0x16cc4df89b30bbe 0xb9a7a2c9871246) (w 0x21a43c586c716ea 0x26ac4d9862511ce 0xb9c1c483da96eb 0x26ac3128d790fa2)) (q (w 0x20cc5ba8f451366 0x55c2d984db137e 0xb047b4893a87b7 0x55c1ed88339246) (w 0x3dae3418de287b7 0x55c49182811c89 0x294438a8e389c8b 0x32c463188190a0e))) (q (q (w 0x259447388691876 0x248c33a89bf130e 0x16cc4f58d73027a 0x26fc1ed85d71356) (w 0x19d60ab8e4512ca 0x19d45ba8f551e89 0x55c2d984db137e 0x20ca1edc3db0cf2)) (q (w 0x8e20abc3db02ae 0xc2413b82050356 0xf6e22f84288613 0x6640d38b410fd5) (w 0x10a665c8239051e 0x10a433ac2c5125d 0x7c20983c69067 0x318e162893c9877)))) (q (q (q (w 0x8144fc84fb1066 0x32e636c80129067 0x20cc506828d195d 0x156c102827713f2) (w 0x55c2d482811ed6 0x11fc34984289067 0x1a644058a5509f6 0x1ed2214c20513f2)) (q (w 0x27e42148a0d051a 0x26b41ba820504ee 0x20cc7b5898112e2 0x9c2214c1570b52) (w 0x1b661ff8ced0db2 0x4cc1848cb9195d 0x29744f48a0d1bc6 0x55c21486d90a1e))) (q (q (w 0x1ed60ac85548853 0x26b44bc8d991311 0x1aac27d8de29067 0x2a1453488330bae) (w 0x17f45c486991016 0x55c2d484290bae 0x32e6536824e8853 0x29da6ccca6d12ad)) (q (w 0xdd46358f711ee6 0x1e1c52a86ab0be6 0x23944058a851492 0x156c7ba880914a2) (w 0x36666cc8811141e 0x36666cc8a6d12b1 0x1a6271cca6d12bd 0x36660b18e391b32))))) (q (q (q (q (w 0x8e410182851971 0x32e60d5827716c2 0x18bc17081690a7d 0x62c5b986c5087e) (w 0x1db450788430312 0x3e4152880b1022 0x156c1ba8b410d32 0x26b44bc898912ce)) (q (w 0x3e643688af11d6 0x7fc6768d990029 0x9dc5b08cb90472 0x84c14980f90356) (w 0x55c0ec85a90852 0x3c4a5b0caf509b6 0x2e461d4cb989f6 0x1f8c38684870bee))) (q (q (w 0x2fc452a88d50f0e 0x204423584690df6 0x1a64152819d1016 0x24f42ad83751682) (w 0x22bc4d689791312 0x2bd465c470d90da 0x197c27d8b610e1a 0x16dc0ab85a903b2)) (q (w 0x78a3f1c2130852 0x173a5b0c0270076 0x4c4008847503fe 0x2d820ffc4f313d2) (w 0x350c13b81ff0506 0x80c11c44758356 0xc5c65781a7834e 0x13ca101cd4304ee)))) (q (q (q (w 0x55c23a82030156 0x36aa101c7e30852 0x29746a18efb1cce 0x80c23ac0630a1e) (w 0x3a9412742038852 0x1c6c3a681a5030e 0x32f45088d4d0446 0x231c4af83750ab6)) (q (w 0x2a144ab89591092 0x373a127c13d1016 0xbd416d47e38c72 0x1db42798117064a) (w 0x1362508c6831016 0x284412744d98306 0xf6c34180651a86 0xa4c0aa85a903b2))) (q (q (w 0x83e00d820e849f 0x1c6a508c19911e1 0x1f8c0094b619de6 0x93c0ab47e399da) (w 0x1f8a127c2030852 0x1947528caf1b3a 0x83c0aa83db0d06 0x32be18287129877)) (q (w 0x10a4101824f1875 0x1954249424f8d32 0x145c70e84f107ee 0x105c09e87e69877) (w 0x136c1ed80f900ca 0x23ac43685b70cbe 0x26b42ad8b410446 0x309207cc98912f2)))))) (q (w 0xb8416c87190286 0x62c5b986c50c5e 0x50e23588430312 0x202c54280f91065) (w 0xf98d32 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14942159955973048942596),(5,139101912670389),(6,1878069770264944722),(7,1085496718316462281),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,1080970574069645424),(15,145138219417609),(19,106663500726409),(20,1878054926925078597),(21,7822320315492702863515),(22,121510263562434),(27,1139527816733540498),(28,106663500767378),(29,106663836401810),(30,109414427410578),(33,1513254010252525640),(35,13423018121),(36,13423149193),(41,15089778950057228369924),(42,130306960498860),(43,1582161660512826952449269436645382),(44,12544348966810664149065),(45,3615953696699328159769),(46,1121524415085543584),(50,13691617436),(55,14942214005766452543494),(56,1720444884228071483),(57,1657386792527847503),(58,1860056470931521615),(59,106663500832914),(60,106664373272722),(61,113812473921682),(65,16107577515),(66,311989605208896916046913601542),(68,1297054836638056472),(71,1062977620600905925),(72,1711436583582212125),(73,995399983804268701),(74,208915598581789),(78,846835010684043062270151082008),(80,15532527819528014561299),(81,65289890285396626838331528),(94,10182836931263069331474),(95,10182981046451145187346),(103,878300893853974677),(104,954848893111279762),(105,954862087519248530),(114,74961001694416178135679122),(115,873787398823288983),(116,873798943896707223),(118,855784545655709849),(123,819742003801809042),(124,12656114600109831668663471692365262720882579490729448616394792),(125,963870386017198226),(126,963870386419851410),(130,8486358058452586397846),(133,1477227412391010374),(142,39556270272408702373036961315261543516671246909444),(161,1206586791840907667897024026871526832495189268068644000532105409904644),(163,1720444884227596335),(164,14021056788617881100317),(170,129758010237125),(171,74962293196215708548399231),(175,118761551593629),(185,65289890285408171374837896),(191,1148549312122773662),(194,88521290514584),(201,102266125508775),(203,623996742056120855516371107908),(210,10773132750418941878306),(211,71335294173751263377039523),(214,210015244632123),(215,98967322140834),(216,98967590576290),(218,1612349146650714147),(219,1612358492499599401),(220,886435798775245876927977603158),(223,10846928735012546469922),(224,10847144907794660253730),(225,71938096822548198619160739),(230,1071983718196175011),(231,1531274456545697812),(232,8560329690579020873890),(233,8523364144838436372638),(234,1035927981128999074),(235,1035927981531652258),(237,69827377897575),(243,1139541013624758459),(253,777516413555760094552778883098),(255,72846488553451072093790355),(256,66196621633689181108936875),(257,2810231495170624690378555515021443799150698591),(262,4685936919366223913033),(263,8707921669112951423148),(264,1067481766225600674),(269,1342132618984276011),(271,27985068067),(274,127008023158985),(277,130857655943341),(288,13020651574),(295,23021416408437757463581126779055843243028258955359),(299,14462675234789779685392),(300,8707723493685574607012),(301,209464213725252),(302,113262516822174),(312,8080601756871784095918),(316,97318457409704),(317,8855482086162989105288),(318,131953275027624),(328,107214867447988),(333,139104127639708),(337,11437553315291882373142),(338,544986138151632964),(350,1135043457754398844),(351,1603350193397932105),(361,1612358492768493606),(369,1071985916615409820),(371,108208011494538636239503430),(379,1080956278068961333),(381,1711436585461309485),(386,208915598319661),(388,72846488553432927601795241),(389,1139540462862295221),(395,138551150198964),(396,14228742341),(397,245135098992517561557031370756),(407,1720444884227678255),(408,118479416146543790858043398),(410,1720444882482815007),(419,139650796044470),(420,1121514519010992287),(423,208922041360443),(428,1540282755446251587),(429,12175256455500821782597),(444,210470662604424519479910858758),(448,112163609419970),(449,1148554810351902895),(450,11031450212346624000004),(451,116561924391109),(455,12618144951404268740681),(456,777516413555769102302796169253),(460,28253503523),(461,12027736546106405347394),(462,12027736550504854511682),(469,986399931912011934),(473,963883583378350274),(474,1035941177416278210),(475,1035945575462789314),(476,1035945575865450695),(477,574473699433001613256558190728),(484,128107534688453),(486,128107534688406),(489,990912328437612690),(491,1153049612477079712),(493,1085496717511073988),(494,130305752391836),(499,145655974592827369775372087065332959723524),(501,37726237701609613682603340368872850858710633857028),(512,119860459299015),(518,7343049350197241128486661276581930),(520,1531271707766693965),(524,115461787800179096280883294),(527,128107333427397),(532,41875712501564687535409399954561556601),(540,38094646038151463995756135638673284788812823707652),(544,8560262141533687939208),(549,120410819076292),(552,13208377722364716834889),(553,1513271052884099148),(561,1080978823360118984),(567,2292105426830165765949484571869188),(568,1540282755445858323),(569,14647124667723489001476),(570,596758434229929729390171078829),(588,59380205240388),(595,118210990489750),(598,66499000725604619693564090),(601,188574767890526),(603,968391031027835033),(620,74961407666921880690106525),(623,12765570287955625025562),(645,34714633592138496593140000773602784295535186591748),(651,121510733455532),(653,8781695141206715383966),(661,139103053717676),(662,197370860912702),(663,126945918981154589834182715),(671,235235811468354868127023104006),(672,188574633656412),(684,8670956121172873871555),(690,1612349146650951747),(691,15237506057474258165830),(692,231454378991683),(708,8486470661089399259294),(735,12617996332616565383199),(738,12617964804669589348377),(759,7870515798429806254981881165643780),(760,15503909065),(767,139103053766828),(769,1153060609002799285),(771,138554573168874),(772,4612194985665668538409),(809,1035946125419937942),(810,112161730027669),(813,990912328102273183),(817,32644613074284487991795737),(826,116560313131092),(831,139104396091548),(832,1153060609002741948),(833,14832853164),(837,72846562344937562890952873),(840,77380144848943669944123561),(842,28991832146),(857,13134644792563941941321),(860,3449189),(870,1720444884026581023),(875,1085498365973184710),(876,8892393622247378018491),(889,14351864145614343290884),(890,3984938119419493122068),(891,14499438098204019703812),(892,1769969080590188548),(893,14647012050793696116740),(894,14794631044877875544068),(895,15089787958356128956422),(896,115465033918152339079446559),(897,197370860912734),(898,196271349284926),(899,1932095923027591190),(900,3547457),(901,4612194985665668808784),(902,2810206990021024595136783080789687068562653224),(904,3252489),(905,14315015698961427202052),(906,14499483139698522718212),(907,14610163604140780027908),(908,14794640053176776130566),(909,14942204997467551956996),(910,1121527164602491046),(911,14351918195407746891782),(912,1582216129875072045039775274549252),(913,14610172612439680614406),(914,28454961234),(915,28253634642),(916,12544168821175697711129),(917,22079619154),(918,3514711),(919,3219733),(920,3252501),(922,3252503),(923,3187055),(924,3186971),(925,3219739),(928,71939757146614470372851874),(932,3219749),(933,3252517),(935,3350821),(936,3186983),(937,3252519),(939,3186987),(940,3219755),(944,3416373),(945,3449141),(946,3547445),(947,3383607),(948,3449143),(949,3383611),(950,3416379),(953,3547451),(954,873790697559441448),(955,3984938119419493163028),(956,3383643),(957,1153060609539637461),(958,940872212773613520461909590020),(959,3252551),(963,3481929),(964,3514697),(965,38217881054354254337539384932663689220),(966,3219787),(967,3318091),(973,1657386792527724585),(974,3449173),(976,3514709),(978,140754603040999),(980,3449175),(982,3514715),(983,3416411),(984,27985199186),(985,3219805),(986,1153042464846094493),(987,8855491096657825472564),(990,873787398353469464),(991,210564866252853),(992,127006882013359),(994,1153060609002922204),(995,140754468692181),(996,441404446367957062),(999,3023205),(1001,1720444882482872351),(1002,4612194975768520573001),(1004,3383659),(1005,3416427),(1007,3481963),(1009,8892393622247377756318),(1012,1139543212782231701),(1013,900826588974825544),(1018,495455339551440964),(1019,8781708645408662216902),(1020,3023177),(1021,3449191),(1022,1053948976305422442),(1023,1144020968852832382),(1024,1116999371088609400),(1025,1135013769598091388),(1026,873798394140835894),(1027,954869784503271508),(1030,128656686538949),(1031,963883581633183830),(1034,484580037162635844347011856612615077806084),(1035,1058466322244468931),(1037,1720444884026613839),(1038,136904701575369),(1043,486442641933377604),(1044,136904701550793),(1049,107603696140659622113411180),(1051,13208332681418425950249),(1052,9298240007917838893258),(1053,1531278304836354068),(1055,1751954682080706564),(1057,1724210330074572507794143667339268),(1059,1117005968963780728),(1061,1071983717927633042),(1063,76171182144862936817508547),(1065,1071986469458288813),(1067,8043600154838470156311),(1069,12215189656),(1071,100066833661992),(1073,4685914399168258334775),(1075,131957099831405),(1077,195720318378052),(1079,1720477324451766366),(1081,16980582615),(1083,126457461932231),(1084,1603407919570575428),(1086,13135225823437870047300),(1088,109411956125732189210689610),(1090,1144042956669296749),(1092,210015244501051),(1094,972895730032459922),(1096,1053942376752324662),(1098,76473302905768810835624082),(1100,1116991672023973949),(1102,12080971897),(1104,3858156880637391879129872562009310750438457350),(1106,126458199302230),(1108,27985240146),(1110,25300885586),(1112,1531273906789957709),(1114,25703497810),(1116,4685981961960506769449),(1118,4685981960860928032809),(1120,572017632728244265),(1122,117269973957713831009583108),(1124,210015244501023),(1126,4686036005154961473596),(1128,227055728517205),(1130,1878060424416108612),(1132,981897980142665818),(1134,207265190436932),(1136,4058747620859629420617),(1138,1720571878760570927),(1140,66528037658660),(1142,195720317820963),(1144,103366241058837),(1250,12215287929),(1251,7261637491075828389910521844654178),(1252,12215189625),(1253,972894630655205529),(1254,972894630655205523),(1255,1040442027928903849),(1256,972895730301067417),(1257,1071986469458452675),(1258,3121509),(1259,15705358435),(1260,14462598659850004201478),(1261,1582191371073917402547305542893572),(1262,2089303614319446410256819423412228),(1263,986402131136774339),(1264,12433447803443052937220),(1265,208915598770229),(1266,208915598811189),(1267,1720444884026351671),(1268,129207382008015),(1269,132507057873052),(1270,12433456811741953523718),(1271,3375225),(1272,2941049),(1273,508967238213476393),(1274,140204713017564),(1275,32522202690702315815118458071993455016525422444548),(1276,1062978719374139562),(1277,1612350796187099174),(1278,16980353196),(1279,3481969),(1280,113261375971486),(1281,140754468700379),(1282,441402796966182932),(1283,3800452668132514504777),(1284,3481957),(1285,1153058409979699437),(1286,120960977428627),(1287,3481959),(1288,103366240018453),(1289,140204713058511),(1290,120960977445051),(1291,140754468577483),(1292,1153060608599883932),(1293,140204444623086),(1294,131404995747998),(1295,3121515),(1296,1630371791967707210),(1297,1121523314097201315),(1298,1630365194897940522),(1299,8523364143188296319128),(1300,136903627808918),(1301,486442641933377609),(1302,17181909145),(1303,17114800281),(1304,195720318345252),(1305,1603335349118509092),(1306,3383655),(1307,136905372795096),(1308,136905372786904),(1309,186923084324869),(1310,1540287703517159503),(1311,12101528030948740333576),(1312,1040449724912836774),(1313,4464575988282216226838),(1314,3137879),(1315,108211478892380371997573199),(1316,23891599365),(1317,3088753),(1318,3088743),(1319,544986138151632969),(1320,3383679),(1321,207266465562683),(1322,3416405),(1323,2924885),(1324,4612194975768654815305),(1325,16980582616),(1326,14698586266),(1327,14430150806),(1328,75264377018611734270156972),(1329,16712007895),(1330,1153058408234557609),(1331,140754200223957),(1332,3416445),(1333,14765744203),(1334,208915598639163),(1335,186922815889413),(1336,1724940787072729136),(1337,1711436585125765173),(1338,1603350194404778020),(1339,210015244378174),(1340,136903694819497),(1341,3449209),(1342,1040450275608436886),(1343,1153058409979510985),(1344,1720444884228038718),(1345,113261375897751),(1346,3416421),(1347,14094825751615399141452),(1348,9150409311109021220904),(1349,17181909207),(1350,3137657),(1351,69827109437502),(1352,1071984270166909129),(1353,140754603008207),(1354,1071984270166646953),(1355,1612358493171146790),(1356,196819494158374),(1357,196819964190790),(1358,1612358493171146822),(1359,3121493),(1360,204805),(1361,210563053944868),(1362,623996741834759889795397746750),(1363,1720444883556876367),(1364,12766061180315008385050),(1365,208915598811228),(1366,11585118262331840045082),(1367,208915598811196),(1368,208915598811195),(1369,13208364209366475923529),(1370,13208364211565834723401),(1371,140754200363223),(1372,16712007833),(1373,3383639),(1374,28413151353713250492006420),(1375,1724930340168548422),(1376,14697603147),(1377,140204444623083),(1378,572025879535517755),(1379,210564866211932),(1380,186931338715141),(1381,210015244632119),(1382,39881586526911834102938031823738617940),(1383,3448953),(1384,69827109306430),(1385,3407993),(1386,1612358492768493638),(1387,116556353429509),(1388,544982289659494420),(1389,2924665),(1390,140754602614943),(1391,968391031161823382),(1392,13135613054937746448420),(1393,8781695141206379839646),(1394,1153054009248186521),(1395,486447589735702601),(1396,1071983718733037726),(1397,1085495069048692899),(1398,8560329682332281020552),(1399,927837191354384408),(1400,1607835650211070020),(1401,3984960641266122113097),(1402,3121273),(1403,68727597793372),(1404,563016481458970716),(1405,196271215050844),(1406,563012082405703748),(1407,208915598639157),(1408,208915598762076),(1409,12618036868861838114889),(1410,32644613074284487656251417),(1411,544994935117094985),(1412,4612231012812749185097),(1413,1603340847549161545),(1414,12544200349122673680409),(1415,4685981949314378358857),(1416,881489479153317591621227741282),(1417,139104396083420),(1418,103916332368027),(1419,136905372655817),(1420,208915598762044),(1421,945862965437688215652686356590),(1422,792726454156722215),(1423,990912327632511148),(1424,74962256307222364193259588),(1425,1035896640953155644),(1426,1531274456948449353),(1427,139104932995304),(1428,1153061708514156719),(1429,195720251088973),(1430,140754200436905),(1431,59380205240356),(1432,1148557009375559900),(1433,8634062628077853401235),(1434,195720318378020),(1435,140754468692156),(1436,1044962120432017571),(1437,1071983718196240547),(1438,66527702040612),(1439,1531274456680013844),(1440,544989436686442532),(1441,17181958255),(1442,1720444884228071518),(1443,495231026451139551355619393590),(1444,1531274456680013892),(1445,1035941175671111782),(1446,27716763730),(1447,572019282264227881),(1448,441399498230013988),(1449,1053944575775555645),(1450,1531274456545771593),(1451,1657386792662171689),(1452,112712626946228),(1453,846820508001719015980996902967),(1454,1697919189106991177),(1455,23891640325),(1456,8214675496661132858875078716293124),(1457,927841590474686518),(1458,1071984270166581417),(1459,23019143250),(1460,1414164371814653978),(1461,1612349146650828835),(1462,131957302050973),(1463,11585127268431583174682),(1464,4686036004055584309303),(1465,196819964190758),(1466,614088990132070371943286292570),(1467,886420080894709274208111444020),(1468,136904768676041),(1469,13135131245652913725538),(1470,38387564200847579160395849),(1471,69827109437534),(1472,140754200223897),(1473,1603340847884443689),(1474,981901272838471763),(1475,1612350796187099206),(1476,1058466323251028140),(1477,4686036005156035477596),(1478,210564866080828),(1479,7969952806079697199240),(1480,563012083210747952),(1481,118761685852355),(1482,3137905),(1483,3121511),(1484,68727597834332),(1485,8634031058344133632084),(1486,140754200363221),(1487,1711436584052023349),(1488,17181909205),(1489,1720444883825385566),(1490,107603770026730503929839684),(1491,1062978719374139579),(1492,140203505017022),(1493,37783101322572609528234026),(1494,8634062628077853696147),(1495,210564866211900),(1496,1711436585461702748),(1497,7822104082230603603991),(1498,314470019238996674107950121033),(1499,100065961246871),(1500,1603343596931948585),(1501,1612349146651091017),(1502,1153058407294771353),(1503,14429634631),(1504,1711436585461702716),(1505,544997684701659184),(1506,1630365194897940554),(1507,1540300897656692806),(1508,1153054010523689161),(1509,8043735249083731468372),(1510,7969898756287098986644),(1511,14430052550),(1512,70125667467947571359850649),(1513,1927017100693637863179502787624964),(1514,569483248557709473859642834972),(1515,228706942173243),(1516,1144016572148334655),(1517,15121510078609214046209153087049875460),(1518,140754200207513),(1519,140754200436967),(1520,9445872506752915439797),(1521,21103076649220553042591711637287256068),(1522,8560329699376322068646),(1523,15121652085187000624538223610226065412),(1524,109415866844483564914622557),(1525,118761685704857),(1526,118211795673241),(1527,195720250826797),(1528,14351949740946371952644),(1529,3137851),(1530,1085496718383702214),(1531,12175328524639866028107),(1532,13135135721761327120452),(1533,12101424440460393652249),(1534,16980517051),(1535,231453775028309),(1536,1540282755446382614),(1537,1071986469458256035),(1538,1603340846676647972),(1539,12544168821175362166803),(1540,114859538405025103227617339),(1541,136355146301539),(1542,1715918192775864340),(1543,196825936937063),(1544,1144031967324389459),(1545,14499523693536048365572),(1546,1085498367583903945),(1547,1477227411921223688),(1548,9372026982009962094644),(1549,128654940856372),(1550,4685936913318104653894),(1551,24092885074),(1552,1144027566728003710),(1553,200569863221943472370722406404),(1555,126455112319029),(1556,9150639029325103300719),(1557,196271215050812),(1558,927837192025522216),(1559,230284051237417362433687814148),(1560,8855473099851636269140),(1561,38388006868658304236109877),(1562,927840490963058740),(1563,1342104577746755623),(1564,208915598368813),(1565,1058466323251101868),(1566,14020939695025891532845),(1567,12027736550504854511635),(1568,990909029164490907),(1569,98966449619093),(1570,193132549993065123368197554182),(1571,128106796474565),(1572,11584834533904907149331),(1573,136904701452441),(1574,1540282755446382662),(1575,1711436585461309493),(1576,26297162202974379978555414),(1577,628949711139081997844359790750),(1578,1540282755446284355),(1579,1531274456948449348),(1580,13624737989),(1581,229255355883602),(1582,1720444884228071486),(1583,188022327492615),(1584,1603343596932210761),(1585,138550545711225),(1586,202317723713553),(1587,28253708370),(1588,1747441190875791432),(1589,180333329285137),(1590,117661368910023),(1591,120411020501140),(1592,99135717629538678218235929),(1593,1067457028019355804),(1594,954855485818429480),(1595,231453775061079),(1596,1715905546915635226),(1597,22884925522),(1598,441399498229973012),(1599,14056842373115293614154),(1600,69792218600080628219829489914876510261),(1601,1080956277935153192),(1602,1342130966160039973),(1603,10182981060195308970002),(1604,1085496718383702182),(1605,1720444883556851791),(1606,102265387180183),(1607,9187518980837935972488),(1608,131405465313438),(1609,17114800366),(1610,140203236384958),(1611,120960709206212),(1612,209464213651524),(1613,990912328102273181),(1614,1121517267924459716),(1615,31133455808773400576704534),(1616,138554371817629),(1617,140754602746007),(1618,1153061703145193624),(1619,1720444882751512631),(1620,860289795624386715),(1621,25569280082),(1622,8855310942778535420013),(1623,960756323050346804231322861572),(1624,208915598770235),(1625,17114833134),(1626,8120975442),(1627,103366957998188231062380569),(1629,463922444504809545),(1630,229256563843149),(1631,1071983718800384166),(1632,117572721930475793989894150),(1633,616566079247609626062098907298),(1634,139104932823228),(1635,7748194932568920649095976520384518),(1636,136904701575337),(1637,3137883),(1638,17114734830),(1639,1144045709810909342),(1640,14647174186978827886626),(1641,1531292598890307604),(1642,1711436583985127484),(1643,13135613063733839470612),(1644,101561870416186148748034056),(1645,229254751756307),(1646,4612194985665668489257),(1647,140203705983159),(1648,14429905049),(1649,140203907686590),(1650,140203504820414),(1651,1540278907021344790),(1652,139104932954332),(1653,16712081640),(1655,140204713058494),(1656,1720444882751512638),(1657,517250301749771223843806740208948506312708),(1658,17114800344),(1659,17114800341),(1660,213307940339721),(1661,1540300897656692758),(1662,1720444883825385534),(1663,8080633278769701159069),(1664,1711436583984922653),(1665,141301942788250),(1666,4686036005156035461182),(1667,1085498367583641769),(1668,1085498917742411936),(1669,14093884491596361850967),(1670,25502392365),(1671,1153058409979510953),(1672,140204712829116),(1673,7158066364011812626543),(1674,1148547113099509926),(1675,8560149533948669902984),(1676,851282594758877330),(1677,4464621031426389368905),(1678,837769594638147638),(1679,990910679572979865),(1680,8121049170),(1681,1720444884026613847),(1682,572011034853433406),(1683,130305551278274),(1684,76171477274750962639601724),(1685,33249260510085932840034377),(1686,1896075923175522374),(1687,1711436585126027349),(1688,14020088508102268903509),(1689,1711436585126027341),(1690,195721459228708),(1691,13208440770560141221967),(1692,1135020367473262716),(1693,77380550735813898563551256),(1694,63473212929696977661236224025010683908),(1695,927840490963058809),(1696,8855513644349823500479),(1697,129207382008003),(1698,1153061708111470767),(1699,140754603040975),(1700,4612194979067525242953),(1701,4612194981816304312393),(1702,195720318345284),(1703,881485852006824780469298503732),(1704,14020606458894264172636),(1705,102265051635863),(1706,1080966173539803194),(1707,1080962875004919860),(1708,986399381552087186),(1709,860289795624386711),(1710,100066832859189),(1711,12215189557),(1712,563009333626634322),(1713,1053963822665654466),(1714,3984960641266256355401),(1715,4058770141606545268804),(1716,4058770141606545367113),(1717,14094150240809358442548),(1718,70730646913600100204798038),(1719,229256563884091),(1720,572025878461775931),(1721,572025879401316411),(1722,5152326321277028183824546329919556),(1723,115465033918148490453106719),(1724,1878121449526247531),(1725,4685968444563615531070),(1726,4058770141606411051078),(1727,16711868614),(1728,8560329681232299581576),(1729,210564866211899),(1730,572025879535648827),(1731,56221692011972671598067764),(1732,8855247873140889280564),(1733,9445818464106940571729),(1734,1715922041402204228),(1735,140754603090127),(1736,8121016402),(1737,120960977461407),(1738,8634112153374935605300),(1739,837768495126519860),(1741,140203236245679),(1743,1058466322579816607),(1744,1153060608600146101),(1745,9445872505652464279733),(1746,9298122893429356421191),(1747,210563859537958),(1748,14832804012),(1749,990909029701664916),(1750,121508518387863),(1751,986406529451737274),(1752,8818530073762952954042),(1753,1139541563380416668),(1754,130304276013204),(1755,1144046258962169919),(1756,7969952806079764340889),(1757,9408879922918737649830),(1758,1607854893543809086),(1759,117659019452502),(1760,117659824758870),(1761,117659958976598),(1762,563010433741979690),(1763,990910679572709445),(1764,963870384338944063),(1765,139101912670395),(1766,39549320105166026477949128570595393717),(1767,8781713157804248031390),(1768,563016481458970683),(1769,8855473100951147896918),(1770,118780614642323914401824772),(1771,1148518520964989081),(1772,128653061988458),(1773,12215058553),(1774,136903493492905),(1775,17114833086),(1776,136903627808966),(1777,1058466873409495212),(1778,9408915964910835785879),(1779,117109532336276),(1780,1541591888941272553707278082113540),(1781,118210789040275),(1782,4169459615447818510372),(1783,2974055),(1784,1040449724778561682),(1785,614090199279737355898274857080),(1786,1148518521434792089),(1787,1153061706769293465),(1788,13020618911),(1789,4612172441275964235802),(1790,140203705950367),(1791,139102516691127),(1792,7932919673352641617974),(1793,846776247359185044),(1794,127008023044277),(1795,12544767872495180750916),(1796,1062977619862659273),(1797,1153060609002479789),(1798,31133455808775050515521604),(1799,9298194960917522522197),(1800,59380809220164),(1801,62129588289604),(1802,117659959255191),(1803,1071985918763180234),(1804,16644489396),(1805,100065759666229),(1806,120410818838682),(1807,8855473093253559672903),(1808,1144014372991205502),(1809,1135007173736464508),(1810,1148550410896343248),(1811,107603032057855374236033092),(1812,127248076626593098325008452),(1813,230905965428798),(1814,963886880972759098),(1815,1053968770869780564),(1816,1080981572541087827),(1817,1612349146919657510),(1818,886437612311621326649788104756),(1819,70428046546350011233812638),(1821,8855274894738653503546),(1822,990912328102305951),(1823,139654621102206),(1824,1144050657008746559),(1825,628949711139100025436471885950),(1827,129758144225455),(1828,1116994972370288693),(1829,139649252049017),(1830,139650191573113),(1831,136349643374647),(1832,16644489368),(1833,138554573144173),(1834,1148531167496462499),(1835,14094393464882962882622),(1836,623994323983120708371173310585),(1837,138550679928953),(1838,115461787800176897257627742),(1839,9372081032906099441784),(1840,196271215050811),(1841,1711499815500619836),(1842,233104854581307),(1843,102265185853589),(1844,9298212981914779746415),(1845,139650057355385),(1846,5152356033651507408390972999974980),(1847,136351656640565),(1848,16644489269),(1849,100043297397420695943774214),(1850,72543150109230114912059504),(1851,120960977535173),(1852,1053963273782206651),(1853,932350138709885086),(1854,4685954936513780924478),(1855,572015983461023806),(1856,114857324944418279247003774),(1857,1724948483452756038),(1858,94909827262544455701856282),(1859,138550545711145),(1860,138550546071676),(1861,8855473085557985108026),(1862,136351522816120),(1863,76775645036653653402173598),(1864,1121514518004285595),(1865,136351657132152),(1866,14131286924439724204092),(1867,8670965130570749173946),(1868,1080992568865448047),(1869,120410818912409),(1870,1711496513744511068),(1871,54500619650197871383622213826284421126),(1872,66527702114372),(1873,11585118262331840045098),(1874,120960977182867),(1875,1071983718196240553),(1876,106664775901330),(1877,76171477301772560404021316),(1878,38387564223372725196677199),(1879,140754602680495),(1880,886441239310459122617369034876),(1881,115461787773155301506318398),(1882,114856808354486429422420020),(1883,118761685794997),(1884,1135024768069632083),(1885,846776246755106969),(1886,114857103286218826661691484),(1887,1135007173736333436),(1888,9445881502405955674270),(1889,12618036868861838139465),(1890,1062978718233223341),(1891,7600896323567142273179),(1892,117270416607518954876960772),(1893,3137899),(1894,1053944575909773375),(1895,1135009369202589759),(1896,120409946628290),(1897,139650057699454),(1898,14020606488585171869788),(1899,136351657132153),(1900,138554169589859),(1901,589330793994154389098380648603),(1902,8634112146777865838632),(1903,197370860912699),(1904,510086308730547715104307994665),(1905,11585118260682169860122),(1906,837769594772381754),(1907,14094150240809358573620),(1908,486442641664942148),(1909,8855256880340144021558),(1910,1607853793696243765),(1911,114856808336475333139079270),(1912,589330793994095836804391616658),(1913,544982289659494429),(1914,136351657033848),(1915,846820507485345285507434299446),(1916,6937178365188342412731275467743314),(1918,1711436585461702715),(1919,1035930177400258623),(1920,106663500800151),(1921,8855274923878597517424),(1922,13577366650333441122352),(1923,114856439203432173117735014),(1924,927845989125308574),(1925,120960574726297),(1926,900822188578897983),(1927,628949711434247930617704022140),(1928,102266662002749),(1929,1711470125062791260),(1930,1720444884228038715),(1931,17114800318),(1932,563012083210747945),(1933,116560312827945),(1934,116560313516116),(1935,126455918166118),(1936,139650191917182),(1937,100067639099444),(1938,8855256909480088035387),(1939,14094267337698205089876),(1940,76171182108804999719936124),(1941,76776087785532469634416786),(1942,8080633283168754376876),(1943,235235811468323352276554088454),(1944,70730646904592900950057044),(1945,4259929638372363518329334689455885696635027460),(1946,71335294317890093301997764),(1947,76775644802409292737863743),(1948,1711436585461702709),(1949,15385080012813586153514),(1950,1035927978377003071),(1951,76775645036653652596768914),(1952,9187564044325423325344),(1953,76775645036653652596973714),(1955,927841590474686517),(1956,623996741834759922235017723972),(1957,1053942376886517823),(1958,1878129699957219420),(1959,109963377967176),(1960,121510263587013),(1961,1062978718233239725),(1962,1153054010456580297),(1963,1153054010523705545),(1964,88521290506392),(1965,14020579437296499900508),(1966,141302076989638),(1967,1148539415444373694),(1968,1144016572147818555),(1969,10805797016),(1970,7647037911382757965479262369742852),(1971,12175278980096028401733),(1972,139104395944117),(1973,129207314636972),(1974,1603350193397997645),(1975,284380816885161230529223018130002265104325994352787460),(1977,62642445476899967439222639147404853264),(1978,196819494387719),(1979,1603335349655412804),(1981,4649878258107307494551506346817485658361217028),(1982,1139540462862434485),(1983,13208364209366475874383)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475704,get4 s2475704 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475704 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fc420b87e10bed 0xa4c0ce870d169a 0x2a14419822301f2 0x2d0434c880b1012) (w 0x26b44bc89890ab6 0x30ec127886d115e 0x55c2d481d90cbe 0x80c0aa84290b6e)) (q (w 0x80e0a784f281f3 0x124a127c6830aaa 0x1f9e0a8842998b2 0x17f433d8679049d) (w 0x3e607c824f93d6 0x260c1ba88f1090d 0x29545348b0112e6 0x23c603d84028cf3))) (q (q (w 0x28cc1ba8297090d 0x1abc4b98983126e 0x2a1452a8a691602 0x22fc7b98cfc852f) (w 0x294449a8937125e 0x7c66c44879012 0xb2c38a870f0f2a 0x25cc4c183750a12)) (q (w 0x177c2f988df10c2 0x11e44678c2e8e1f 0x15cc0a684150f62 0x121c38786ad16be) (w 0x2a1453482970f0e 0xa0434c880b1022 0x84c4eb81d909b6 0x121e1248f2e88f3)))) (q (q (q (w 0x29441698ad519fa 0x20444048497141e 0x26b44da86991e1e 0x136c23c88af11d6) (w 0x30966098ef288f3 0x9240c48bd304ae 0x28cc3ab83909973 0x25843898f7311ca)) (q (w 0x237c43089a712e6 0x283c3b685df0d52 0x3db44048a511022 0xe46284880b150a) (w 0x232c4b88f6512e5 0x2a141c88b5f1616 0x21447b243919016 0x1aa64c08983119e))) (q (q (w 0x275c4058f4d0722 0x84c26d869919db 0x2f4c61283309b33 0xcc612481890876) (w 0x2cac1698ad519fa 0x20245428a0f14a2 0xdd434c880b1022 0x25e44c489671682)) (q (w 0x22bc47589ad136a 0x84c23c8d9910da 0x19e223cc9d70cbe 0x25cc1788b410332) (w 0x19e65348b010d5e 0x6940c38b1f0ff9 0x2c2c11187170e96 0x237c43089731682))))) (q (q (q (q (w 0x2a147b68683141a 0x3d944b84bd39016 0x177c5af8b0b1196 0x19e42848bd3184b) (w 0x1aa4149880b150a 0x2c2c182870e8cf3 0xa5c6128973126e 0x29a43c386a90cf2)) (q (w 0xa5e4058811150a 0xdd459585e31971 0xb4c56a8cfd1682 0x26d44bc89891066) (w 0x21b445788eb135a 0xa5c5428a0f14a2 0x1a6440588111012 0x55c2d481d90cbe))) (q (q (w 0x33b214bc0f913ae 0x25cc5a08b0b0446 0x202c54286a913ae 0x2c0411083908cf3) (w 0x275c33c8d351632 0x202c5348a850d52 0x2cac2f183308723 0x2b5467e8b4106ea)) (q (w 0x26244b3883305a6 0x23ac4d689b512f2 0x283c528886d115e 0x20444048391150a) (w 0x11e414b86991016 0x275c0ab85a909b6 0x2b6c419429781f2 0xe4616289368663)))) (q (q (q (w 0x236c44f850b12e1 0x35e45af86250c52 0x29a454284770bbe 0x142e140839088f3) (w 0x2a62314c80b08f2 0x12c44c88393163a 0x3a6c28780470916 0x25cc4d38811141e)) (q (w 0x19e640581ab08f2 0x170c6ca86c51901 0x664178823903de 0xe442ef8d351632) (w 0x29a453d82770cf2 0x18a44048a510fb6 0x16a44058a8516f6 0x124c0658dd88d53))) (q (q (w 0x145c40585a908f2 0x170c16b88c68e1f 0x1f6c3128f6519fa 0x29a458c880914a2) (w 0x202c54285df16be 0x1c3c1c885df1e0e 0x29a42d486290d52 0xb5e4058a8516f6)) (q (w 0x202c33c84790721 0x19e620e84f08c53 0x1aac27d86290c1a 0x2dec16b85d70cfa) (w 0x16a44058a8514d2 0x3e40ab869913ae 0x85c2ba4297852e 0x6fc1968c370bc6)))))) (q (q (q (q (q (w 0x1e343a9840d031e 0xe340b787230eb2 0x33f4124843b04ae 0x283c52882d315aa) (w 0x20444048a850fb6 0x25e473486991016 0x22bc47589ad136a 0x16a40ec84db052e)) (q (w 0x3e607c89d702ae 0x95e3898bf11699 0x156c14bc091033a 0xa0c752880085af) (w 0x20021c6c3db00ca 0xc220d3c28f034e 0x13ec50a43098bfa 0x1e7415f89f68c53))) (q (q (w 0x18a457f881f0d72 0x21a41098277034e 0x26ac2ad88e71156 0x55c2d4897706ea) (w 0x1b220d3c6d91276 0x69c7b546298492 0x261c4df8281049e 0x2a8c0d641a781f2)) (q (w 0x300c3a68611034a 0x20042f9871b030e 0x350c0ff8cb1012a 0x239c43481d9069e) (w 0x16a44bb898706ea 0x7fe109829312ca 0x10fc17081690285 0x6240c58b730d8a)))) (q (q (q (w 0x1dac51987271086 0x207c40c86b90ff6 0x21a40ec84db03fe 0x26ac2ad88e71156) (w 0x55c2d48977130e 0x26fc109829312ca 0xe320a1c0f9034e 0x62610781550d06)) (q (w 0x93c07c81a70286 0x5a460381288287 0x2fc4393876f03f6 0x136c16b819d0f32) (w 0xdd42db855b1156 0x1c4c3ab873905f2 0x83e473809110d2 0x2d343b2847b0531))) (q (q (w 0x83c2bb87c30f9a 0xdd42ad86af0a0e 0x73a107c96505f2 0x1bec38b85090176) (w 0x28cc2358469033a 0x1ae43ce8727057e 0x239c2ad820f103e 0x32620e7c8691156)) (q (w 0x24ec0e783050bea 0x261c1ba81a70286 0x156c0ab85a912ee 0x50e07c89bf1356) (w 0x11d20d3c3091711 0x50c0d381cf8bfa 0xfdc79641a782ae 0x145c6a184f11da2))))) (q (q (q (q (w 0x50c0ab85a9034e 0x24ec1438e70834f 0xc7c2eb8dfa841f 0x9d410481c30fc6) (w 0x4b442388010c72 0xfdc1fe80650256 0x38746a184f1022e 0x83c4b281cf0a2e)) (q (w 0x55c0a181a71276 0xb4a0a1c0f9137e 0x1f0c29f8a350492 0x21e46b3843b02de) (w 0x22ac1ba8d7d154a 0x18944df85df11ce 0x39020d3c9ab1366 0x11e441586c904fe))) (q (q (w 0x70e4d58625137e 0x1f7438986b9057d 0x30dc6e285c3060e 0x275418241cf8bbe) (w 0x1d740e7420997de 0x9240b7806f0e3e 0xb9c16986c90876 0xb5423c87d11056)) (q (w 0x25dc47388ab10d2 0x8244d586250ab6 0x39cc1f641cf9366 0xb9c2e086c90876) (w 0x20643fd87df14a2 0xdcc1b6881f1042 0x73c4b28f4914e6 0x69c4c381c31276)))) (q (q (q (w 0x50c4d985df0c4a 0x26ac4bb89bf0ab6 0x136c07c88ab11ce 0x3dea07cc1570b52) (w 0x5541ed41438bea 0x2a3444441a78bf6 0x73e2d489570387 0x82614080f902ae)) (q (w 0x231c34c8f7b1015 0x83e4ac88491116 0x1b1c365862f1112 0x2a34109855b041a) (w 0x17d45f1820e8493 0x283c5858c6b1eea 0x20445428cbd0f0e 0x2d0434c80231016))) (q (q (w 0x2562107c55b06ea 0x1b2c317820f1112 0x2a342ad820d0d8e 0x69c1248065027a) (w 0xa0407c81570b52 0x50c58542098412 0x294477f86ca8287 0x3e410486991012)) (q (w 0x3b3c36542098502 0x82434c880914a2 0x3dea104c0f90502 0x223c4268a69060a) (w 0x83e4b5892d1196 0x2c2c63582231ef5 0x29242ad83751682 0x83c7ba8675150a))))))) (q (q (q (q (q (q (w 0x29444728aa70d96 0x20444048787141e 0x156c2d486991016 0x1f945f88b60841f) (w 0x1c3420b85f70fc2 0xdd45a081a3033a 0x25e44c48331127a 0x83c43688af11d6)) (q (w 0x16a40ec865f0ab6 0x1a4c02c420f8b6e 0x10cc0854249857e 0x1c4c39b8631087a) (w 0x1b1c365824d0492 0x1e1c52883050122 0x20245428a5514d2 0x24d434c880b1022))) (q (q (w 0x21744b88981135a 0x197c104820f11b6 0x16dc07c81570b52 0x175c0ff81888217) (w 0xdd45428a690ae6 0x261c2ad85a912ee 0x26fc140896517ae 0x1c4c5f887b08313)) (q (w 0x3db41828091033a 0x156c5428a691466 0xa3c1278df283ff 0x82444489648413) (w 0x7fc41586c70c22 0x26fc4c381891276 0x22ac47389ab12ee 0x55c2d4810b10d2)))) (q (q (q (w 0xb14496410b81f2 0x55c14085a90313 0x73e07c8157039e 0x23c62c8c9b13d5) (w 0x5ac0818e9e811f 0x24c447a83931486 0x40e2ad8f75117e 0xf120ffc2871c35)) (q (w 0x23404388d30726 0x2a9c0ff8102810f 0x1b1c365824d0cbe 0x24d416589028207) (w 0x1e1c507810303ff 0x12c426486991022 0x16a4287808f0916 0x8262878c968207))) (q (q (w 0x55c1408a8d0205 0x40e0e7810b01f2 0x143c2788c590411 0x3344f58dcc839f) (w 0x35aa104c50f0926 0x156c5bd8209058a 0x2a140d386c70c22 0x42c34c8eff1016)) (q (w 0x2a3408180f90d96 0x83e16189088207 0x24ec287848b0992 0x42c287808f0502) (w 0x23e0ab85a90206 0x514556831f0555 0x3544ee8c2f12a2 0x3154250893b1d7a))))) (q (q (q (q (w 0x6cc3088c390412 0x2dec15f8a991566 0x1ea43fd8a690eda 0x2224416882b0d72) (w 0x26541c9808f12ca 0x11dc26d81a7039e 0x83447388690216 0x3e44df89ab0ab6)) (q (w 0x55c2d4810312ee 0x202c5428142811f 0x21844b989830d32 0x189431788df1146) (w 0x275c36386cb154e 0x39a45bf4103951a 0x269c58489808217 0x42c4eb810312e2))) (q (q (w 0x42e11086ac8207 0x40a0a1c5f5167a 0x3e40ab85a9039e 0x1e2c7414103811e) (w 0x25cc0d3c6250d8e 0x69a104c84d1196 0x69e4c8885511a6 0x6cc18f82ab1299)) (q (w 0x2a643658c5513ba 0x2aec524808715aa 0x2a143c38a0f14a2 0x35440588111012) (w 0x69c1c98a430d32 0x69e4eb8209041a 0x2c0458c814d1a79 0x29a452882bf0286)))) (q (q (q (w 0x1a644058809150a 0x227c42e8971134e 0x3c3c4eb81a711b6 0x16a407c808f0206) (w 0x26fa081c4db02ae 0x3e4047810316ea 0x1bb4501408f89b6 0x233c1ba8c6a81f3)) (q (w 0x23c28980f88207 0x3e62328944811f 0x13ca0a1ca8516f5 0x1aec33f815782a6) (w 0x2ad20d3c5190d02 0xf944ca85c11bde 0x26ac2ad84f1039e 0x13d2104c9770a1e))) (q (q (w 0x1ed433f420d87ca 0x1ffa127c67b0493 0x1b641478275851a 0x2bda15fc51513d6) (w 0xb5e4e189c1110a 0xb9e0478acf1381 0xb5c53682bf12d1 0x9d215fc9c309f6)) (q (w 0x25ea13aca0d1a86 0x22144e085a9160e 0x156c71f898b1386 0xc26168890c85af) (w 0xb5c04789c11d36 0x22144f1893f135e 0x23c173881f1386 0xb9c40f82bf04ea)))))) (q (q (q (q (q (w 0x16a47254275811e 0xb7c1918128857f 0xb5e001818b05b2 0x202416b82970349) (w 0x25ec0ec8b410d32 0x1ce43a582bf0b66 0x262c04a87130e2e 0x22cc43888ef09b6)) (q (w 0x1dbc4d7855b1382 0x32c42fa85f305ea 0x270c173881f12d2 0x11d461d4297811e) (w 0x175c442829702aa 0x270c13a89691962 0x3da4173881f011e 0x23e04789c11cd6))) (q (q (w 0x1aea13ac4cd1a3d 0x76c4cb42978fd2 0x76c4c442bf9326 0x2e4c75b42d7930a) (w 0x129c64684f285bf 0x12e41eb854f0796 0x26ec78a896685cf 0x3dbc17382be8663)) (q (w 0x6b4536862d09f6 0x238c4b188891872 0xcc40ed8cbd11ca 0x283c5288a491eea) (w 0x20245428a5514d2 0x1a642ad880b1022 0x1bc472f85ad05ae 0x1b2a198c281011e)))) (q (q (q (w 0x19ac31183511ede 0x3434356877d0cca 0x29a44ff8a5100ea 0x2044404846514aa) (w 0x236c34c898f1016 0x17a44c0885d113e 0xd3c14082e6869f 0x26045cc84fb0a0e)) (q (w 0xef419889a9135a 0x23c3788e5f0b5a 0xcc60ed8d5085cf 0x2a5c36484870d8d) (w 0x26ec475861b153a 0x283c5288f750662 0x202c408880914d2 0xcc624b855b09b6))) (q (q (w 0x1a621a7c2c511e9 0x3642198ce5f0662 0xdb615f835188ca 0xcc672f84fb0662) (w 0x12e42a783cb0949 0x23c2d683310de2 0xdce16289388663 0x397c16b833106d9)) (q (w 0x24d2198c2e7011e 0xb9c198836d858a 0x153a173c08f1cbe 0x1314287848b07a2) (w 0x23c37885ad05ce 0x14c3dc850c85cf 0x32c414089688663 0x26f4534838d8bd2))))) (q (q (q (q (w 0xf1604782e71386 0x1054014c029185d 0x29a435686ab060e 0x136c1e2893f0346) (w 0x2e942f4887111de 0x270c04789bd14ea 0x26bc2ad880b150a 0x23c72f869905ce)) (q (w 0xf166da851685cf 0x253a1e5c22b1711 0xae44a643db8572 0x10ee16889068867) (w 0x368221ec4b905bd 0x117479a443f9b46 0x368400586b508d3 0x60c5e6446b8a26))) (q (q (w 0x1b02063c4d3018e 0x144c14d815508d6 0xa045468b1a88d7 0x31c2358e9904fe) (w 0x11e613f8e5088eb 0x16bc2d682e708ea 0x31c2354475811e 0x121e28982e688d7)) (q (w 0x119413f8e411cf9 0x134c4c382df132a 0x26cc4d5855b1d36 0x16bc23a82e708d6) (w 0x11ae23c808f0b5a 0x11d619282f30a5d 0x250223cc29b0d81 0x271a250c1ad1596)))) (q (q (q (w 0x11342ad861b16f6 0x27fc50784a78cca 0x186c4058811150a 0x134c2d780450d32) (w 0xdb428bc08f0b5a 0xdcc360852f8bae 0x121c23582e7011e 0x17de2ad8b3c8b67)) (q (w 0x11a46e5847512c5 0x11ac04783728bf7 0x283c58e8a968cf7 0x1a6411782331022) (w 0x60c0ae81148467 0xdb411983150cfb 0xb9c0aa84691b96 0x121c2d7804508d6))) (q (q (w 0x16b4269867b0b66 0x19ec235852f011e 0xb9c28986c08467 0x1fec4ff84a68a5f) (w 0x129e416882f0d72 0x18046f18965035a 0x144c269852f0bae 0x16b42d7804505ce)) (q (w 0x23c4dc89ab0c36 0x12b44ca452f8466 0x1c9c54e84650712 0x25940d6882d0ff6) (w 0x11a42258dcb130e 0x144c30d855b02aa 0x12b433e829a895b 0x6fa256c04509a6)))))))) (q (q (q (q (q (q (q (w 0x90c0048755055a 0x3a1416c809f031e 0x1db454b8a9d06c2 0x20b441587fb0e4e) (w 0x21a44b28325035a 0x186c2ad893b1156 0x26e4256852e8487 0x16bc2d682331356)) (q (w 0xe42119c2e7011e 0x8cc1b985170bb2 0x11ac1b6808f08d6 0x25941438e4086c3) (w 0x134c25381ad19fa 0x3a642d685af008a 0x8cc4d985d91356 0x8ce04783611372))) (q (q (w 0x202c3ed8a6b1789 0x14746e586bc86c3 0x12b62fd8938894f 0x186c77381ad1c91) (w 0x29443608dcb095a 0x11a434c880914f6 0x11ac1198155090e 0x7fc04785ad05ce)) (q (w 0x1a62234c23308d6 0xd8649c893706c2 0x11a42438e99058a 0x308a234c46b011e) (w 0xb4447a4487885e 0x145e1658906895b 0x2a740d1840f090d 0x28c46a68c650cca)))) (q (q (q (w 0x2a144ff8a0f1492 0x121e30d880b1022 0x12b41de85170d32 0x11a42eb829b027a) (w 0x16b4173846b0466 0xae40df4517811e 0x10bc02187930ea2 0x2a7454b819d047e)) (q (w 0x14451886670cca 0x121c54289ff141e 0x10ec34c880b1022 0x3a641b085d703b2) (w 0xef423485130a2e 0xb9c23582330b5e 0x11ac0ff808f0b5a 0x8cc10741ff8466))) (q (q (w 0x7fe0ff846b1276 0xa6c28f81e70d7d 0x1aec33c800a8467 0x2b3c3ee43618d7e) (w 0x27046088cb488d3 0x10f621e89af0ab6 0x270421e82750611 0xb9c2d68e6b0a26)) (q (w 0x23e0ff808f1382 0x33320ffc0b506f1 0xb9e04782758c6a 0x130444680eb0799) (w 0x5400888068613 0x33fa1bcc33f1caa 0x1b9c047443d80be 0x121e31a86d088d7))))) (q (q (q (q (w 0x1e228bce670925 0xf34329451d851a 0x399c0bc8ce28a3f 0x13e2297c4f30926) (w 0x147e0bd81790a3e 0x338c32183431a71 0xd0436945b38da2 0x316429745fb8c86)) (q (w 0x11ac2878f5509e2 0x12e42c4452f811e 0x147c7608d8f0c86 0x4da300c6d50da2) (w 0x38942aa801109b2 0x338c33b864302f2 0x3a7427d8d8f0da2 0x180434c880b14d2))) (q (q (w 0x23c173846b0a5e 0xb9c74e84fb09e6 0x136634c880b14d2 0x265c297cb431775) (w 0x283c26c89ad12f2 0x11ac30086991022 0x80c65244d9811e 0x11841eb8e2509a6)) (q (w 0x194e57a8e9c8407 0x194c15e8d8f0b65 0x13642d4820309f6 0x80e23582e7011e) (w 0xaf6368866d1661 0x26044be8bbb12d5 0x203c5dd87ea85cf 0x2d2c0098011002a)))) (q (q (q (w 0x25b226cc6110c86 0xaf22d9c96b11a2 0x23c23582030a26 0x363c26c86d08407) (w 0x20445078ce3067e 0x11ac30082030d32 0x4407244d9811e 0xcf419d833f1b1e)) (q (w 0x13642d4808f19c6 0xa2072c20308d6 0xa620a8221029a 0x21e46d80871195) (w 0x211a101c341108d 0x13661a183411b1e 0x26cc2ef8b430411 0x3944df8f55090e))) (q (q (w 0x26ca104c08f0dce 0x1c9c40f8b19090e 0x261c232867985ea 0x1b9c30089950412) (w 0x25944d5855b011e 0x3a4a104c0e5137e 0x136415e85ff1c16 0x394104808f0dbe)) (q (w 0xf2a104c08f19c6 0x11ac6c742bd87fa 0x82419e833f108e 0x207a072c0e5011e) (w 0x39467142099a5a 0x145c27940e5811e 0x124c0bc8e668797 0x106c27c446b89e6)))))) (q (q (q (q (q (w 0x17fe0b88e668a2f 0x18060b8814f1d8d 0x173233dc28f00ed 0x19f61fe808f0c96) (w 0x19f441c842709e1 0x23c1fe864b01ca 0x19fe733848c8cfb 0x1aa62878a5d098a)) (q (w 0x181c0aa807f0b5a 0x265a369c0e50cfa 0x2f3a36cc98911a2 0x13ec32946f1874a) (w 0x184c65889628ca7 0x1f6c3568b530b82 0xbd44af470d94d2 0x202c534870d0d5a))) (q (q (w 0x194c27883e50d32 0x19f4329ce5313ae 0x1a6440486d901ca 0x19f44eb86d30de2) (w 0xf2a33ec0e50b5a 0x355435546d39c6e 0x1c3e28786d28de3 0x1c3c39bc1790db5)) (q (w 0x13c42e38e088e1f 0x297438787398a1e 0x1c3e07285ad011e 0x1d3672984fb15ed) (w 0x1f40bc86570db5 0x181c0aa8a5d0d52 0x3942d6808f0e1e 0xfdc70b46a98cfa)))) (q (q (q (w 0x1d4671887b08e1f 0x1d5e00880131959 0x1aac35782f51aa9 0xc240d481e28ecb) (w 0x94c1a08ddb1dae 0x129412e8a83079e 0x12e42ac851f079a 0x16b42d7808f0792)) (q (w 0xa46a641e381ca 0x231c6aa8a750d5a 0x156c5348a8512c6 0xf2655887508613) (w 0xf2453483090ec9 0x136c184c55b1492 0xf264058a69150a 0xf3e0ba817b0225))) (q (q (w 0x44c05183411505 0xf2434c4113879e 0x19f407286db03c6 0xc220f1c08f0d52) (w 0xc264058a69150a 0x283c25c8c0f0949 0x184426d83091022 0xf2615c8b628613)) (q (w 0x16b40f183090d31 0x32c20f1c6a901ca 0x19f62f4830995ea 0x194a354c9a912be) (w 0x78e07286a903c6 0x254c162827f1279 0x20e20f1c1e30572 0x394c57b465387fa))))) (q (q (q (q (w 0x1e2e5f486aa8d53 0x1ed634c86d91011 0x22023dcc3fd0455 0xe9425247cd8ac6) (w 0x1f861f287cc874b 0x2ccc27c841b09e5 0x11246d847e38152 0x60e0c185508fcb)) (q (w 0x195a07bc4bd01ed 0x1ea32bc07f00fa 0x1fa6224844706d2 0x3dda3ffc55b1269) (w 0x171c4fa4415882a 0x193430084f51067 0x144c1eb8cb30c96 0x39404785ad0dc2))) (q (q (w 0x19243cc1e31087 0x4dc27c488182a6 0xfe603f801907f2 0x39ea468c3410db5) (w 0x350436a48e580fe 0x144c37084f1088e 0xad449049c79966 0x111c20149d5929e)) (q (w 0x258c5ab891293ef 0x78c43c89c69407 0x2e420f1c0e5011e 0x39ba135c26b0c3e) (w 0x23c36d83cd054e 0x187e5ff8994854f 0x24ec2258987054e 0x207c1b5855b0b5a)))) (q (q (q (w 0x26e42f484fb0d56 0xa9e4df89ab01ca 0x32141ae809f0709 0xb6c16c87270316) (w 0x22ac43489510642 0xbd4135827f06bb 0x29d44b285b70ab6 0x26fc4d589b90d72)) (q (w 0x207c40c876b054e 0x17a427d86ab1d56 0x78c07289b9137e 0x37f410186da854f) (w 0x32c41908c788407 0x80c4a8838585ea 0xa9c4f484f3022e 0x26fc2f48965011e))) (q (q (w 0xa9e0f180e51372 0xa9e1538cb3011d 0x69419181191bf5 0x1e443a780530dfe) (w 0x1f34207842d06b6 0x1f7c0fb8a750cca 0x9ac13686b913fe 0x207c4108d291756)) (q (w 0x26fc65882f51722 0x156c47388ab10d2 0x26cc2ec89ab0c26 0x7641538cb300a7) (w 0x259426d89b90b5e 0x46604780e503c6 0x8320ffc0bb03fd 0x1f7c5b487cd022e))))))) (q (q (q (q (q (q (w 0x83634a87250ee6 0x156c30f85591bf1 0x1ae45bd89871356 0x192c42389ab0ab6) (w 0xd7439c808f0c9a 0x1ae43b58a750ae6 0xbd440f881904d6 0x26e44df85e91962)) (q (w 0x156c07285ad12ca 0x78c08c85b71356 0x271c02941199086 0x26e404784db0232) (w 0x16bc0ec81e312ca 0x36b427c405381ca 0x1f946a040e589e2 0x78e0a583308233))) (q (q (w 0x46636881190da9 0x6f44ee811d13b1 0x16042c18b6b072e 0x1264507837706de) (w 0x156c23287250d2a 0xe4c2ef8d7c854f 0x251415a891686b7 0x156615a895286bb)) (q (w 0x13c22d6ca1f1961 0x262a2d7c51107e2 0x25ea34ac9830c4a 0x24fa312c9730c4a) (w 0xdd443e47399b2a 0x2a1441786c91d66 0x275c55987d1141e 0x210e43b80e48ee7)))) (q (q (q (w 0x12ec43cc4a9094a 0x78e0f1848290fb 0x123a4eecb67093d 0x29742638f410bfe) (w 0xdd471345ff8a1e 0x1a542ef8d84943f 0x26244ac89831316 0x29540f18b489493)) (q (w 0x28a44218de083c7 0x29ae63a89189087 0x1e645198a110905 0x29ee1ba8b4d0f86) (w 0x23d447981a116a1 0x156c3958c70952f 0x28b442d472b88ca 0xad44a34aa38dde))) (q (q (w 0x9fc5514aa59232 0x244a551c0530b4e 0xb0c4874aa7856a 0x11945168a970e56) (w 0x1cae2ad86ef0b4e 0x2a5e48c82c11261 0x1cae2d38f1d0e56 0x2b3e48a82c11259)) (q (w 0x1cae2d385a50e56 0x2b6e48982c11255 0x169443e8aa30e55 0x133c0b9472b80a6) (w 0x17fc39541738196 0x169c78f45ff80a6 0x17fe2ff8aa300a6 0x1aca395c2b5129d))))) (q (q (q (q (w 0x76c4ea4aa39cc2 0x2c1e13f8f2115ef 0x2c1a584ce3b12d1 0x182448b4b078bfe) (w 0x134467a8b069637 0x2c1e2ff80530b62 0x2c761fb851109e1 0x25ea598c3750931)) (q (w 0x17a40ed898b1546 0x114c31789ec9667 0x38345dd8d770be6 0x1e9c3e8882b0932) (w 0x387c1ba8c1d0ea2 0x238c4c28e3112ea 0x2ccc4c989bd114e 0x16ac2ad85ff1612))) (q (q (w 0x1e9a229c053160e 0x241c4a785c50ea2 0x1d464c98e311c3e 0x25641738b971961) (w 0x17a455142e78bd2 0x2a8e1368b9093db 0x25b44a182a705ea 0x27b4426888f1196)) (q (w 0x35a44ab49ed8bd2 0xb9c4f68b3d92b6 0xd140b187510bd2 0x1b44308864d04fe) (w 0x114c78b86e5145e 0x17fc2ad8b070b56 0x2bdc721445380a6 0x2bde2ff845304fe)))) (q (q (q (w 0x262c4bd83751cd9 0x25d41ba8d74960f 0x2d0658381db05ae 0x17fc0298af70b56) (w 0x9fc4724af788a6 0x3c5c37286d11a82 0x13443504b5180a6 0x114c5a88af696c3)) (q (w 0x9fc79444538bfe 0x78a57bc5ff1386 0x359c3e885ed0bd6 0x78e23283751776) (w 0x78c4bc85ab15ed 0x14c26d89c30c36 0x17fc4dd88eb10da 0x78c5b0897895ef))) (q (q (w 0x2bdc37286d10c22 0x23ac4dd8989132e 0x14c26d845310da 0x12fc16f44538bfe) (w 0x17fc2d8805305bf 0x25ea5a8c45315ef 0x114a5b9c98b06ea 0x14c5a885ab10fa)) (q (w 0x351c130858888a7 0x1b5408c86d10a3e 0x16ac28fc8790d36 0x2bde02985ff15ee) (w 0x4625a8c0131ce9 0x2dd602988790d36 0x143c5bfc4c70915 0x181c5c9c1551713)))))) (q (q (q (q (q (w 0x2e665c48052972f 0x2e9614282831e55 0x17fc2d88b9906f6 0x3a6430989b69733) (w 0x2e665cc84529757 0x1dd43de82bb1009 0xdec1ea8173050a 0x2e6457b82831712)) (q (w 0x114c02985ff0b62 0xfe41dc43d584fe 0x10f45d283f9902e 0x14c2d588430bfe) (w 0x183c2448db4887b 0x3b440aa84f106fa 0x16ac2ff843d18b2 0x114c2ff8b9700a6))) (q (q (w 0x14a1eac05307aa 0xf5622983d519ee 0x20e4155825f0209 0x3cac74b83ff01ca) (w 0x17fc28882890516 0x3c0c0ed8e22820b 0x17fc1ea81051e42 0x25ec52c8998820b)) (q (w 0xa2c795443d9316 0x2a0460844538512 0x206452887271c62 0x78a244cf13103e) (w 0x25e44e189970c36 0x21b447589bb1312 0x14541fc84528eeb 0x4142d585ff10fa)))) (q (q (q (w 0x78c4cb43f980a6 0x23ac4dd898912f2 0x38c46b047bd90da 0x1a82421c55b1666) (w 0x2a0626a810f0a96 0x29440d68b331379 0x1ef45848f131032 0x2c24599875095ef)) (q (w 0x186c4e14b978ab6 0x36dc2444b999376 0x156c5cc8b091666 0x16ac1fc887d15ee) (w 0x17fc02984db020a 0x3a22082c4fb07aa 0xfe67218f0303b6 0x78a421c8431611))) (q (q (w 0x26ec4bc89971732 0x210c57bc86d11d6 0xfe42d5887d1492 0x394c1ea805309b6) (w 0x41608284fb0bfe 0x3b4a1fccf031379 0xfe61fc8e8903b6 0x104c28489e1150d)) (q (w 0x1224706882b0bea 0xdd419287b10932 0x261471889750ab6 0x264c4de886511c6) (w 0x12265848b331612 0x17fc22948438eea 0x21dc74844539a86 0x136c42184f309e2))))) (q (q (q (q (w 0x210e1ea85ff00a6 0xfe61ea85ff07f1 0x2c74082c3870209 0x14c1fc85ab08a6) (w 0x1dd65a0877488a7 0x15cc4c2837512e9 0x207c35c8b3313c3 0x35f2524cb091962)) (q (w 0x29244c489791732 0x394c3ba8d7f0712 0x17fc26d845313ae 0x114e02983f90b56) (w 0x16ac42185110209 0x416229805307f2 0x26144ba8e991af9 0x35f44bd43f9937a))) (q (q (w 0x76c5d5898b08a7 0x1acc2d943f987f2 0x32c440f88190d72 0x16222d9c5e90ab6) (w 0x1b546a28d470686 0x14c5ba88790d36 0xe84144888c8b13 0xf3425f80f3094a)) (q (w 0x26122c4c0530b12 0x23844ba46b385ce 0x1dd62ad89931c62 0x1dd42f485b31679) (w 0x18443de86110d66 0x248416089388d67 0x210e6558cb08f7b 0x1194524c5e90ab6)))) (q (q (q (w 0x3c743de8adb152e 0x1acc2d58e890f7b 0x136c2c486e50da2 0x41402983d50bfe) (w 0x1ace3088c928b13 0xab44a247758eea 0x359a2d9c5b3125e 0x25644ab83750d66)) (q (w 0x1dd42f485b312b6 0x41402983d50bfe 0x2d0c0f145b38b12 0x26244bc89970dca) (w 0x16cc43688eb1376 0x41402985ff09b6 0x14c2d587bc8b67 0x14c2d985ab1c46))) (q (q (w 0xf561ea85890bfe 0x328a28fc51f00a5 0x12fc25285898dca 0x4141ea851f079a) (w 0x2e22082c5ff00a6 0x14c1e6c50f1cee 0x5c436943d5820a 0x112c1e8805d14ba)) (q (w 0x4141ea81718a1e 0x2e6c58d410580a6 0xf5616388f687a3 0x120a28fc2b51239) (w 0x1c8c3ce86fb0132 0x32c43118169103e 0x15846c283851ae6 0x119424c8b0f0abe))))))))) (q (q (q (q (q (q (q (q (w 0x26bc46d889f10ba 0x25c41ba89a90bd2 0x9fc4a5851f0b56 0x14c2ff895f135a) (w 0x263a2d9c1051302 0x147c2d585b310fa 0x41413f894b00a6 0x142405a831a8a3f)) (q (w 0x119452c80590906 0x30144c785730346 0x16ac4b8887d06ea 0x207c35c879d05ee) (w 0x217402985e914e6 0x17fc4d488db113e 0x26bc08289ad12be 0x260428f8935020a))) (q (q (w 0x18443044059820a 0x257c48e86e50da2 0x26a42f4805900a6 0xc6e08289ad0bfe) (w 0x240c13f82b71295 0x14c02c8105145e 0x29e05380d08a3f 0x2d2c1a182ad1295)) (q (w 0x34637286d104c2 0x3443258b23134d 0xc6c2d5897106ea 0x260478b86e50da2) (w 0x24d417c805900a6 0x4144af89ad0a3e 0x2e240b88e7680b3 0x16602c80530a1e)))) (q (q (q (w 0x2d5a068c5d91179 0x1bac5b041058bb2 0x29e0538db482e3 0xc6e375851306c1) (w 0x11fa1b0c05900a6 0xf5c231451f98f6 0x56427a855507fa 0x2d6418a860b02a6)) (q (w 0x2cdc35d824f046e 0x1641b086eb0a26 0x2d5c487405380a6 0x5662ec893680b3) (w 0x24c448c89f31321 0x24c46b2892c849f 0x147a1b0c935125e 0x16ce2ad83d786ea))) (q (q (w 0x362a2ffc4c30d45 0x2eec70685730c22 0x156c3928a0906ea 0x14c67546b388ca) (w 0x1ace60f86b28da7 0x24344aa839300b5 0x16e608897b1332 0xf622b8c5710531)) (q (w 0x19941b58389089a 0x27fc26885730b02 0x208417386b90ff6 0x1b443568611103e) (w 0x17a44c582f50dca 0x26044c282d70ab6 0xb9e369805312b2 0xf6648382b7129d))))) (q (q (q (q (w 0x13443bac0530d45 0x21f6372869c8f7b 0xd1245ec4d10d45 0x184413089ed02c6) (w 0x76c02d8f170da2 0x1a9202dc55b0ea2 0x1b4c029805b09aa 0x2e5a02dc7bd05ce)) (q (w 0x14c02d86e51572 0x1a7a02dc7bd0da6 0x9fc24446a580a6 0x1b4c02d86a50dca) (w 0x85c5ea405b8f7a 0xcbc6b982d90a7a 0x1b944d78b0f1dfe 0x29443b58c050d3e))) (q (q (w 0x141c40f88190d72 0x119452c8cb10a12 0x263c4b885e905ea 0x14c3de805b1352) (w 0x2c2202dc2e70da6 0x255c268895f10fa 0x1b9436886111ad2 0x257c6aa8b0912b6)) (q (w 0xb9c369805300b6 0xb5e16b898a80b7 0x16e02d84bb0ee9 0x12ec25485891afd) (w 0x1226372869e85cf 0x156c359458980a6 0x22f457b46a588ca 0x14c26d858919d6)))) (q (q (q (w 0x162602d8989135a 0x26ec5cc8edf1539 0x259c0298a371386 0x35fc1c484bb135a) (w 0x16e02d858905ce 0x23d22c4c8e50db5 0x1b4e15686b3856e 0x1d462aa8f5909e9)) (q (w 0xc523bacbb312f9 0x2cdc35d823702ae 0x16c0abc5130636 0x1ef615b89548637) (w 0x21f647e82b71289 0x1ec24f6cb5b1295 0x2fcc5b44a8793ae 0xc6a54ec325035a))) (q (q (w 0x7ea02dc05b0dd6 0x6f4719431b8132 0x8dc02a46278c4e 0x2c561728b1480ab) (w 0x3d8258dc4091ecd 0x8dc5304b1d85aa 0x2cce74b8d4294c3 0x2eaa59ec4b10949)) (q (w 0x6c0e84b418afa 0x1d5e00a875683a3 0x74a5a1c01518a5 0xe5c60e41d3875e) (w 0x1dee263877a872f 0x3daa5acce01128d 0x1b0c20c4b5b80be 0x1df6046877c8833)))))) (q (q (q (q (q (w 0x47240acb5f1029 0x8421c411d9826 0x2dd63228c928873 0x1bb470589fd0c05) (w 0x298602a8a608c07 0x3d0a5a0c65f1681 0x1bac3bd4b97851e 0x17be17d85ee8ef7)) (q (w 0x120221cc4670871 0x1b9c33c40bb8176 0x14f41cb89d88cf3 0x27040d688890c5e) (w 0x21a42fa87150cf2 0x26ac4dc88ab11ce 0x105c04a8727105a 0x2d3440c86ad14da))) (q (q (w 0xbcc4c3899508ca 0x2da233cc05b12ca 0x279433c43238646 0x26542328b4d1032) (w 0x19e602d8987137e 0x2f4226cc4d90da9 0x19e25cdc4d308c2 0x19e602d89ab0ab6)) (q (w 0xb0c2a784d31211 0x1bb4352897708c2 0xc944e04ba58a26 0x16dc2ec89c7041a) (w 0x26e428989651356 0xa4c1608242841b 0x90e4dc896505e6 0x83c26981810aa5)))) (q (q (q (w 0x192c0f1884712ee 0x32cc37086110c9a 0x8344d982431382 0x14c26d8ba51372) (w 0x11944d588e710d2 0x1a9c02d8995130e 0x26ac2ad86790a26 0x1f7c392420d80b6)) (q (w 0x90e16088f2841f 0x260a33cc5ab0d3d 0x4c4034ba58c26 0x2ece16188f69757) (w 0x4400a80130fd5 0x4400a8baa8fd7 0x2f3616188fe9757 0x134453fc6ef14fd))) (q (q (w 0x2f465228ec2979f 0x218a5e9c7d1106d 0x3bac4a948638ab6 0x25ac193877297d3) (w 0x25f44c089450d2a 0xde619e83788d2b 0x14743b9c3ff0ba9 0x9c228ec64d0416)) (q (w 0x135c53c4bf187fe 0x1f45f8867a89af 0xa3c28e4bf3851a 0x129e25386ba8a3b) (w 0x1b8c6c783790da9 0x300e160891697ff 0x1592603c33f0da9 0x541204565872a))))) (q (q (q (q (w 0x303e79489c28483 0x2af216bc2d71301 0x34448b4abd88ca 0x304e4c2898b1306) (w 0x1b8c6c78c07101d 0x1e745864c1d8706 0x8ce11984a6983f 0xc72611c425070d)) (q (w 0x9540f5431d846e 0x2e365c68e5c984b 0x30de252887709e1 0x24e261dcbb709f1) (w 0x27cc488415982b2 0x314e494894d129e 0x315615682b5121d 0x31ae4d388c1123d))) (q (q (w 0x314e74c8c5518a5 0x13ca638c27f127d 0x9ea63ac4f91ac6 0x177c7ad4c799402) (w 0x177c49b4c7b8d56 0x245446089429903 0x17fa312c9710c4a 0xd2c7844c8d8b4e)) (q (w 0x12fe25f8a788697 0x324e01e8039095d 0x218445188df0e41 0x24fc6c4893c992f) (w 0x13540c24c99926a 0x285c2aa854f0cb6 0x129c1878dcb0842 0xc3e3758513166e)))) (q (q (q (w 0x129e03e807f17e1 0x129c147828d00ed 0x2bde57b89ac8cb7 0x326e4aa8be91295) (w 0x13ca565ce991595 0x278c71a4cad89f6 0x20ac3fd8a691d62 0x32e674c86c9105a)) (q (w 0x1ae453489e31a9d 0x33b6364882d1056 0x20e440b87e90771 0xffc6a18511070e) (w 0x1fa6146828f1e56 0x32e267ecf371e79 0x394c5838cfd0502 0xb5c57b82870fd2))) (q (q (w 0x3b123f4c30f09b6 0xffc6a1868300aa 0x240c0ed890695ef 0xafe15f898e960f) (w 0x251a65ccdef0b81 0xac447d40f981f2 0x1fa402d4cff9286 0x2d8c15a8c2c8fd3)) (q (w 0x7f458f80789a53 0x13ca103ca0d040e 0x2cb2696c5551ec6 0x353e3f48d3d8dde) (w 0x6c251bc5a7146d 0x196c32e4235846a 0x3b845a5465d80fe 0x33ac3f44d51985a))))))) (q (q (q (q (q (q (w 0x35d63778a2c9ac7 0x5f4350854909e5 0x1bbc0998d7501f6 0x3ee3f48287051e) (w 0x1b5a0becb5b13d5 0xf7400d8013076e 0xb0461642118422 0x119441b898e876f)) (q (w 0x126451a8a6b01f2 0xe2450f83750f86 0x13bc1b083b70dae 0x153a1dbc9d709f6) (w 0xedc1eecd2d09aa 0x328418e821105de 0x175c0be86250d2a 0x84671186ef0d1a))) (q (q (w 0x2d2c2ad83751c19 0x116c40787eb1756 0x3d2a108c211089a 0x207c7ad431d8bbe) (w 0xedc1ba85df1c52 0x189434a83dd09f6 0x8bc11385cf05de 0x84413c82310d0a)) (q (w 0xa1c7118e2101f6 0x2ff46a78d630dde 0x2d240dc40fb8fd2 0x1f0c3e58a350f42) (w 0x189434a8375143e 0x388c7108d510c6e 0x19741ee84fb050e 0x1bbc07d86110cee)))) (q (q (q (w 0x1fa45fe8d4f1ac6 0x6e609984f281f7 0x1bbc0dc85450d41 0x1fa414380fb069a) (w 0x155c26a885a8373 0xa1c1a681750372 0x3ec3f48d4f0dde 0x1a0c1ee40fb8502)) (q (w 0x6e6377868f04e6 0x846146881700f1 0x89e131819503a9 0x13cc097806504e6) (w 0x151434e412f840e 0x117c14386ef025e 0x1ce4364412f8372 0x38a4416881f13c6))) (q (q (w 0x357c49441b986ea 0x18940dc8694845f 0x94c34485d702fa 0x388c710812f063e) (w 0x1fa45fe86ef050e 0x752097c0fb1a9e 0x9cc1318195050e 0x1bbc1ee868303fa)) (q (w 0x65635c8a1e82fb 0x31ea0dcc207044d 0x65440f81b909f6 0x388c71086250d2a) (w 0x1a1420f8211050e 0x1fa45fe828f02fa 0x3ec04083b91a9e 0x3154117412f825e))))) (q (q (q (q (w 0x353c097833702fb 0x1bbc350412f81f6 0x7565d786ca8373 0x35b479e831d1ad1) (w 0x1a540ca882d0d92 0xa1c7118e210c4a 0x2ff409786110c72 0x3ee07d8d4f0fd2)) (q (w 0x3ea097c4d51ec5 0x153a07dc05b0502 0x144c35f8dcb08ba 0x2b1a0cac4d10dd6) (w 0x81411c86c90bae 0x2bdc27d86830c22 0x6bc1cf8d430fee 0xa3c14684571e56))) (q (q (w 0x81e13e865b1686 0x8464eb88b51cad 0x33f415f8465040e 0xb5c26b8c0f1c42) (w 0x81e14380fb061e 0x2c1a113c8bd01f5 0x16ac6078e21056e 0x81c0ca8c9b044e)) (q (w 0x3882103c28701f6 0x1bac1198bbd18a6 0x28a113c28701f6 0x11434f83bb0a9a) (w 0x3412051c4d10b56 0x175427d85d70c22 0x3cac1ff8d43174e 0x844105828f051a)))) (q (q (q (w 0x388467e82bf08ca 0x89c16b80a3181e 0x1f4040828701f6 0x1b4c64d40a3840e) (w 0xa1c05180fb032a 0x29a457f8eb48147 0x29e20cace571056 0x3444da420789a2)) (q (w 0x82e4e189bb124a 0x170a051c2810145 0x29fc05142118ac6 0x242a051c0fb09a2) (w 0x28c02d40fb960e 0x25e46be89ac8147 0x8be67e8cec844f 0x89c1178453135d))) (q (q (w 0x27e42ea85d70c22 0xe2414682871e56 0x1a0c100830f05ae 0x13e409a84bb186e) (w 0x28c02d8d7f10ee 0x270c73482268403 0x65667e8194844f 0x89c0ca83f9135d)) (q (w 0x8041438e5305ae 0xe2425d8c3709f6 0x28c02d830f1afe 0xa3c146803c832b) (w 0x16c6bf81950742 0x12ec0dc41958146 0x80414081948403 0x378a051c0a300b6)))))) (q (q (q (q (q (w 0x23320cac0630a22 0xac457742018c22 0xcfc19e8c350482 0x8be3698bb2844f) (w 0x394c3a884fb06c2 0x89c32584470886 0xa0419d86d1067e 0x1b9478b82e7145a)) (q (w 0x89e051805b061e 0x2d2c69c835b0ff9 0x1fac72a80150022 0x2ffc6c78ac3183a) (w 0xcfc19e82e7044e 0x1b9436886111e2e 0x2d84051805b061e 0x164a02dc0a30dca))) (q (q (w 0x164a051c3b30076 0x163a113c5910892 0x28a119c447088a 0x28e2d083b31446) (w 0x94e2c98c910b1d 0x330a131c6151305 0xe8c0e842738cb2 0x16840e4859283a3)) (q (w 0x163c12f865884f3 0x4c649425f8b26 0xeb44ef427d802a 0x94c1b3803c863b) (w 0xcde27884f30266 0xee01d803d0b25 0xd362e08ecb0d91 0xd6e30a85d90aba)))) (q (q (q (w 0x94c12e8a1d0b21 0xe8628b8bac873f 0xede22384451675 0xe8609a83a11419) (w 0x19ea1dcc2c1124d 0x192441c43dd894e 0xa3c01d83ff002a 0xc3c02d819507ba)) (q (w 0x212c1ff883887f3 0x1d5c66e801c883f 0x30d469c8015185a 0xa3c20f86110c92) (w 0xc3c0ca828107ba 0x65602d83f90b42 0xee41eece950d91 0xfe41ee893e87f3))) (q (q (w 0x656146819487bb 0x1062105c3270415 0xfe66db843d0d8a 0x25d420cc61512e5) (w 0xfe4609837512f6 0x2c5411c441f97f2 0x9440e48607035e 0x7260fe807d0502)) (q (w 0x24b2128c07d1629 0x24e4497893718c2 0x113602381ea887b 0xa1c0d78e151502) (w 0x7f414082510472 0x16c2c882550d06 0x34c0e4830f0c0e 0x1454341827109f2))))) (q (q (q (q (w 0xf419b83670746 0x97c14083a11be2 0x34e0ca830f00b6 0x7264e1820b12a5) (w 0xf745108f4b136d 0x1ae43ef8a51083e 0x1abc40f88211032 0x13e427d83e50392)) (q (w 0xbc414382e5142a 0x654729859f0b42 0x82e187805b0502 0x9cc0fe825905dd) (w 0x13e427983670d06 0xa040d7830f0c0e 0x7f61d08f3f0b42 0x13c411c83670f81))) (q (q (w 0x10644bd4251963e 0x2fe41fc8c1306ea 0x27fc40f86b90cce 0x1aac40c8a511042) (w 0x1a0c11c826513aa 0xbb4747825109f6 0xa1c0e481fd0266 0x181c729859f0416)) (q (w 0x34c2d08281035e 0x16c0ca83a11e7e 0x37c46bf40d3861e 0x65402d83a101a6) (w 0x17f42e740d3851a 0x16646754195840a 0x34e02d80d3035f 0x191c3dc868309e1)))) (q (q (q (w 0x22f41c341c987fa 0x4d403d83ad06d2 0x8cc27884f90a22 0x2e5a0fec05b01a6) (w 0x7f43038155063a 0x16c06981c9061e 0x7f61d88d7e8393 0x26120e4c28d0391)) (q (w 0xb1c490420b84c6 0x93c4c94239920e 0x94611c8938849f 0x15542a7812f09e9) (w 0x1a3c34382310d06 0x1bbc31e845b0466 0x16c06981c90b32 0x4be630897a81a7))) (q (q (w 0x7264c589bd136e 0x4a118c32712a5 0x1224069425995d6 0x2d5c3e78c6084bf) (w 0x16842cf8c2d0fd6 0x1ff400e85db04be 0xde469c80150022 0xc3c19e86111caa)) (q (w 0x1b9478b86d11526 0x97e069805b16ea 0x98e32783ad0b1d 0x732132c33d1b35) (w 0x6c00983b30ca2 0x363c31d851a839b 0x97c2cc86e30706 0x3c5a12fc0d300b6)))))))) (q (q (q (q (q (q (w 0x97e069825f067e 0x28741b380e50555 0x72c38e803b0b26 0xd9c129403b8b42) (w 0x1bac0ab42718466 0x264452c897282af 0xadc47c42738c2a 0x1a72172c9410557)) (q (w 0xecc129430f8dd6 0xcde3248b6484a7 0x17521bcc23309f1 0x554351438398b2) (w 0x32c1e284cf1396 0x12421c3c4cf1a3e 0x97468b43a18186 0x30921d6c8e5068a))) (q (q (w 0xaf21e2cc791922 0xedc47842bd8c96 0x286a1dbcd590756 0x3ce449543dd8c76) (w 0x193c2c443f99962 0x107e1b3858e8833 0x212a229c46b0da9 0x147414782bd17e2)) (q (w 0x354a22ec645051a 0x3942018c7500c2 0x26cc2ef89be81cb 0x34e42348a20894f) (w 0x1b8450b44ef908e 0x100c3fe861109de 0xeac119828d0a36 0x13c4506813307ca)))) (q (q (q (w 0x99467b850f14ba 0xde14680368a2f 0x1ff4425861109dd 0x193c65f44ef87a6) (w 0xf9427781cd038e 0x4cc1d580370756 0x143c52e84f1141a 0x145c67b85b504ca)) (q (w 0x73631d8ccc806f 0x1f1a01bc45d006e 0x11ac36d44ef8dc2 0x26ec5e289b488d7) (w 0x398c5108b528a2f 0x145e53487db0a2e 0x26fc4b285ad1789 0x202c34c89b31372))) (q (q (w 0x394c23586110a2e 0x13c41f28c5909de 0x7342878cf7006e 0xecc12e8d14806f) (w 0x27a46a18ba902f2 0xde01b850f14ba 0xf40728e550db5 0x5dc1d883af02fe)) (q (w 0x297c52e8b3d0152 0x37ac1db40a9806e 0x5fe04083b10832 0x2974258817b0cfd) (w 0x2ccc768850f14be 0x2a401b8ba908ba 0x2a65b68c72806f 0x25e212ec8dd0d31))))) (q (q (q (q (w 0x7b21dbc9971776 0x123220cc2770356 0x271222ec50f18b2 0x13247b1446b850e) (w 0x29742878e250aaa 0x2ca41d5448d8dce 0x123422f845b0806 0x4cc28784f10dce)) (q (w 0xb44485451b94ba 0x11ae140846a8a8b 0x399c2a4c6570e6d 0x13c452e803708ba) (w 0xb143db445d8a1e 0x158c34c880b0e1a 0x13246ec8e5906da 0x13c41f2803708ba))) (q (q (w 0x1176277846b0a1e 0x190c1d581790da9 0x117c22d84030da2 0x297422e86e7091a) (w 0x240a1d5c50f09e2 0x176c21d445d85a2 0x158c34c880b0e1a 0x23ea21dc54508ba)) (q (w 0x10ec6ec445d85a2 0x116c40684528877 0x3a6c21d86e7091a 0x13bc01b846b0756) (w 0xeae28784f107ca 0x184c2ed8cb908a1 0x1324484443b8ac6 0x190c3008553056e)))) (q (q (q (w 0x136422d89510da2 0x26e4373848d0a36 0x26ac4df89950876 0x33dc1d589771366) (w 0xf9452e84ef006e 0x21dc59e850f09e2 0xeae01b850f09e2 0x256a21dc2b91295)) (q (w 0x5dc25744539776 0x117e6a184f3076a 0xf2e6a18ed10795 0xfdc09589eb1db5) (w 0x11ae6a184f109e6 0x1474246c2b90481 0xeac28789e90796 0xede1db89ac8797))) (q (q (w 0x32c2229c45312ad 0x3bbc22982c51aae 0x5e436d8611076e 0x283c4058a6917e6) (w 0x73c27786991022 0x27a452e83cb006e 0x1dc14183ab0a1e 0x350c52e83cb0262)) (q (w 0xeac13a83ab0a1e 0xede5f98846839f 0xeac67b851d057a 0x17a41c242bd839e) (w 0x45c4dc82bd12ca 0x80c4a889bf14ba 0xeac28789e909de 0x1934101ccf7039e)))))) (q (q (q (q (q (w 0x27a467b81cf108e 0x2eea1e5c3ab0a1e 0x17a43088e65141e 0x26ac4dc89650406) (w 0x265427789bf12ee 0x33dc0e7803708be 0xaf428789e90796 0xde1d582750756)) (q (w 0x1841f98077026d 0x11141b38c74839f 0xaf622580368407 0x53c0c2810918dd) (w 0x115c222855107c2 0xaf4406815500fe 0x297427784f10c0e 0x42601b850f098a))) (q (q (w 0x20e430783ff1de1 0x4da030c06100be 0x26b209bc07d0a3a 0x824355414f9536) (w 0x5564d585e90ab6 0x26fc4d58eed1a99 0x26fc2f4893b12ca 0x1ffc5bb42099372)) (q (w 0xf2e64189248757 0x4da225c0450775 0x18603e864d00c2 0x4c01e8d15032d) (w 0xa244e2403d9402 0x27a45f98cf70412 0x2ea427781090a1e 0xdac01e80771b26)))) (q (q (q (w 0x350c0308cf7057a 0x2974277850f13d2 0xa04733403d8212 0x350c01e8dab1d52) (w 0x143c27883f714ba 0x294637403d8212 0xdc52e84c5007a 0x18610184f8807b)) (q (w 0x1f4040839f1751 0xf43738f54814b 0x11444c04037806e 0xf64be898512d6) (w 0x2a635f80a90d75 0x2562084c55d1699 0x168419b41379962 0x80e0188056832f))) (q (q (w 0x1f22104c27f1869 0xae44a242bd8aba 0x114e2b187b4873f 0x255a22bcd7915a5) (w 0xbd4604445f98c2 0x25da26cca690eda 0xdd456c44ef86ea 0x89e0e382268a37)) (q (w 0x1ff22a6c45f12c1 0x5400984650212 0x36ea084c80f0022 0x339c44b45538396) (w 0x11ba2d6c0350062 0x29bc33386650822 0x177433345b598ca 0xd0c5d545dd84da))))) (q (q (w 0x18064c28cef1426 0x32d2321c77d0cc9 0x196c120465d9db2 0x90614f833b19ca) (w 0x2ea4322834315d1 0xbec76485ee8cef 0x9f6008827c8bdf 0x5ec0bc8061095d)) (w 0x16263f285888cf7 0xec40bf83f11b5d 0x17f80fe 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,14942159955973048942596),(5,139101912670389),(6,1878069770264944722),(7,1085496718316462281),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,1080970574069645424),(15,145138219417609),(19,106663500726409),(20,8458007469081292532075191922196484),(21,7822320315492702863515),(22,121510263562434),(27,17114554581),(28,106663500767378),(29,5050891985802967418197887648252050),(30,886437612163975315366561538132),(33,1513254010252525640),(35,13423018121),(36,13423149193),(41,128108541468858),(42,15906611389),(43,1582161660512826952449269436645382),(44,111227816989079286699622452),(45,136904634491092),(46,1121524415085543584),(48,128657558921370),(50,13691617436),(55,14942214005766452543494),(56,1720444884228071483),(57,1657386792527847503),(58,1860056470931521615),(59,106663500832914),(60,106664373272722),(61,113812473921682),(65,16107577515),(66,311989605208896916046913601542),(67,1477307135977652241),(68,1297054836638056472),(71,1144050660432199899),(72,1711436583582212125),(73,995399983804268701),(74,208915598581789),(78,846835010684043062270151082008),(80,15532527819528014561299),(81,616563962926336436769712840850),(82,1148547113166889135),(83,8744711553576743436440),(84,77380587588830132409155764),(93,12544200348022960726045),(94,10182836931263069331474),(95,10182981046451145187346),(99,905323042246467737),(103,878300893853974677),(104,572019282264178729),(105,1144051209248342203),(114,8634062628077182599319),(115,873787398823288983),(116,873798943896707223),(118,855784545655709849),(123,8006855301975992623250),(124,963886880704323638),(125,9298240003514221715480),(126,963870386419851410),(129,1477297239432437777),(130,1657386792662163497),(132,124830224915320539991752789),(133,1711436585125650469),(137,631414709925937440259013025928),(140,633902377990606257510164390074),(142,4828646273487268707177574572442548048733716484),(151,107603769792480643291897941),(155,14020480361403232649300),(161,15385634022645479022690),(163,1720444884227596335),(164,14021056788617881100317),(167,13209003790334295916614),(170,614087777332402970039973281862),(171,139104932815034),(172,1080992565509857332),(175,118761551593629),(184,16980582601),(185,75263528436841002149552264),(190,12215287976),(191,77077655117111030833602746),(193,990910679237238937),(194,88521290514584),(196,109963243364424),(201,102266125508775),(202,1085498367852109997),(203,1121525515335098537),(210,10773132750418941878306),(211,1153060609002791125),(214,210015244632123),(215,16712081639),(216,98967590576290),(218,1612349146650714147),(219,1612358492499599401),(220,16712081624),(223,10846928735012546469922),(224,10847144907794660253730),(225,69827109306427),(228,107603769972684008659157118),(230,17114734823),(231,66196252703304158041825426),(232,8560329692229160845480),(233,1040449724510290078),(234,4686036004055584063548),(235,1035927981531652258),(237,69827377897575),(241,20605326119329350472211445822240456708),(243,1139541013624758459),(253,777516413555760094552778883098),(254,136904701567183),(255,25692219556204164505796614),(256,8818115693111492984892),(257,193134968324319696343904960528),(259,16711753897),(260,927842140230500404),(261,8855491114250145751124),(262,69521315265632343302275125),(263,24361320530),(264,13355938164705535516714),(269,1342132618984276011),(271,27985068067),(274,127008023158985),(275,1044962121035882659),(277,130857655943341),(279,100067638968373),(280,1135007170179334207),(281,127558852665547),(282,130304208838818),(284,1080956279747117109),(288,9408897943913377489070),(289,92369177714712),(292,77380587593335381304148157),(295,72544183216973534131503190),(296,1080962877890953328),(297,70126220897294129324114078),(299,68623383169010217694914527272777072644),(300,8892375605648972603550),(301,209464213725252),(302,66527702081604),(303,136903896236219),(305,1148545463832142019),(306,140203236221103),(309,563012082740985903),(312,1044962120767660190),(313,4746613746042282038699577865633877),(314,17114734827),(316,1121523314097250473),(317,8855482086162989105288),(318,118211325837470),(328,107214867447988),(331,9445872508950931808405),(333,139104127639708),(337,11437553315291882373142),(338,544986138151632964),(339,1226688005017269344034630605483455217248813060),(341,102264782405687),(350,481936843014291526),(351,9298240003518382465110),(361,1612358492768493606),(363,9372081028507381694548),(367,136903627710645),(369,1071985916615409820),(370,102266796441658),(371,17114800343),(379,1080956278068961333),(381,1711436585461309485),(386,208915598319661),(388,68727597793339),(389,1139540462862295221),(391,139104932921560),(395,138551150198964),(396,14228742341),(397,6369414459848786694576364610297875),(398,1040451924338966723),(401,1414162722144378906),(407,1720444884227678255),(408,307037240588836579333829165060),(410,1720444882482815007),(411,1058473471284469929),(419,139650796044470),(420,1121514519010992287),(421,9371873833234554273950),(422,38387453542908282603651134),(423,98966248038424),(424,66527366406229),(428,1540282755446251587),(429,572019282264277054),(430,116560447733844),(432,569517103424944615256062918708),(438,126455917781094),(441,131953475919984),(444,1044962121841500314),(448,112163609419970),(449,1071985917353828522),(450,563009331009085466),(451,1121516718034165913),(454,14020669509838870388849),(455,12618144951404268740681),(456,128654941036650),(459,572013783364026447),(460,28253503523),(461,12027736546106405347394),(462,12027736550504854511682),(463,116560447348820),(464,972894630654976147),(466,118761685901513),(469,886434588078385701134881579060),(470,70124745031654246773407880),(473,963883583378350274),(474,1035941177416278210),(475,74962071772223232963625080),(476,139649252048949),(477,574473699433001613256558190728),(482,72544367765493358238351496),(484,927841590474686585),(485,1135039058767880232),(486,136903896244424),(487,972882533544042632),(488,579420017652666564848669851707),(489,990912328437612690),(490,819738698689454121),(491,441403346722111561),(492,131953610391664),(493,131953610137712),(494,140204444623079),(499,145655974592827369775372087065332959723524),(501,37726237701609613682603340368872850858710633857028),(508,114854815862901851537899627),(512,119860459299015),(518,7343049350197241128486661276581930),(520,1531271707766693965),(522,195719647174733),(524,8892375578158967365768),(527,1071984270166810819),(532,990909029634605204),(537,128655075254378),(540,567654461237064957555474871973291189469190),(541,126456051998822),(542,107603253436816251594113076),(543,1153060608600137909),(544,8560262141533687939208),(549,4706088545755149215797724698714265),(550,8560190066895072051352),(552,13208377722364716834889),(553,76170222797016484539097191),(555,986357045991948395),(558,109961364316232),(559,107601777481063140648722490),(561,1080978823360118984),(564,2973817),(565,8892402629446700064927),(567,2292105426830165765949484571869188),(568,1540282755445858323),(569,14647124667723489001476),(570,15496328000629222367285),(572,1139539913106489500),(579,140754603090155),(580,17114800360),(582,927844339253756025),(588,59380205240388),(592,1720477324451766382),(595,1135043461243666541),(598,98966248038452),(601,188574767890526),(603,968391031027835033),(607,136903627710633),(619,136902687924377),(620,1878121449525854267),(623,12765570287955625025562),(631,1117002666804420677),(645,128655410798698),(651,126039814934830806989652042),(653,544982289659535380),(654,1148547112294113455),(655,441403346722111556),(661,139103053717676),(662,197370860912702),(663,13209021818475291271241),(671,235235811468354868127023104006),(672,188574633656412),(674,138548666663033),(676,9408920470160737034395),(678,107603031922750680258486330),(681,9408879922918737764521),(684,138550679928873),(690,1612349146651091011),(691,15237506057474258165830),(692,231454378991683),(696,11363685279701645303828),(708,9408825884121658507446),(726,188030850342919),(727,14698537165),(729,463921344858964041),(730,500952138589626941808174621418806397075462),(735,12617996332616565383199),(738,12617964804669589348377),(750,1657386792662163501),(759,960756323050513455011801989124),(760,15503909065),(763,66527702081572),(765,1153061708514123951),(767,136904768675993),(768,77078356007797644914982996),(769,16980517045),(771,138554573168874),(772,4612194985665668538409),(783,15533275520426828382293),(786,628944270603823729354176716872),(787,1612347497383387183),(788,1720444884026253351),(801,7708226811039650123555439186083844),(809,76171182144862937220243660),(810,112161730027669),(811,1080995317913796767),(813,129207314636959),(814,1135035757280305234),(817,32644613074284487991795737),(826,116560313131092),(827,9408897950511722324142),(828,140754200109225),(829,1053962723757908127),(830,68727597834299),(832,1153060609002741948),(833,14832853164),(837,72846562344937562890952873),(840,77380144848943669944123561),(850,77380144830871539423027273),(852,9298240005711432982620),(857,98966247497780),(860,3449189),(870,1720444884026581023),(873,12080840759),(876,15238145629652159266914),(888,14020606462192798892090),(889,14351864145614343290884),(890,3984938119419493122068),(891,14499438098204019703812),(892,1769969080590188548),(893,14647012050793696116740),(894,14794631044877875544068),(895,15089787958356128956422),(896,115465033918152339079446559),(897,197370860912734),(898,196271349284926),(899,1932095923027591190),(900,3547457),(901,4612194985665668808784),(902,8458359086670626748578516001636426),(903,1071985918763294925),(904,3252489),(905,14315015698961427202052),(906,14499483139698522718212),(907,14610163604140780027908),(908,14794640053176776130566),(909,14942204997467551956996),(911,14351918195407746891782),(912,1582216129875072045039775274549252),(913,14610172612439680614406),(914,28454961234),(915,28253634642),(916,12544168821175697711129),(917,131953610063913),(918,3514711),(919,3219733),(920,3252501),(922,3252503),(924,9371999958213174616116),(925,3219739),(928,71939757146614470372851874),(932,3219749),(933,3252517),(934,9298240005717875466361),(935,3350821),(937,3252519),(939,8855364992571938938989),(940,3219755),(944,3416373),(945,3449141),(946,1711499812279394396),(947,3383607),(948,3449143),(949,3383611),(950,3416379),(953,1071985918628880554),(954,7896161310237211942935),(955,3984938119419493163028),(956,3383643),(957,16980582613),(959,3252551),(963,3481929),(964,3514697),(965,940943845723801047582238400610),(966,3219787),(967,3318091),(973,1657386792527724585),(974,3449173),(976,3514709),(978,140754603040999),(980,3449175),(982,3514715),(983,3416411),(984,27985199186),(985,3219805),(987,8855491096657825472564),(990,139650191573017),(991,210564866252853),(994,1153060609002922204),(995,140754468692181),(998,13355951675504417628234),(999,3023205),(1001,1720444882482872351),(1002,4612194975768520573001),(1004,3383659),(1005,3416427),(1007,3481963),(1008,13356357002219727183975),(1009,1053962723153600659),(1010,1076480721894891706),(1011,8117526770766685905051),(1013,927851486079336520),(1018,495455339551440964),(1020,3023177),(1021,3449191),(1022,1053948976305422442),(1024,1116999371088609400),(1025,1135013769598091388),(1026,873798394140835894),(1027,954869784503271508),(1031,963883581633183830),(1034,59152836567704570843141095777907113990),(1037,1720444884026613839),(1038,136904701575369),(1043,486442641933377604),(1044,136904701550793),(1049,9408979019705007964363),(1052,9298240007917838893258),(1053,1531278304836354068),(1055,1751954682080706564),(1057,563009333626552379),(1059,1117005968963780728),(1061,1071983717927633042),(1063,76171182144862936817508547),(1065,1071986469458288813),(1067,8043600154838470156311),(1069,12215189656),(1071,100066833661992),(1073,4685936917166395187255),(1075,131957099831405),(1077,195720318378052),(1079,1720477324451766366),(1081,16980582615),(1083,126457461932231),(1084,8486488680986473726138),(1086,116560447602772),(1088,112162871017627),(1090,1144042956669296749),(1092,210015244501051),(1094,972895730032459922),(1096,1053942376752324662),(1098,76473302905768810835624082),(1100,1116991672023973949),(1102,12080971897),(1104,3858156880637391879129872562009310750438457350),(1106,126458199302230),(1108,27985240146),(1110,25300885586),(1112,1531273906789957709),(1114,25703497810),(1116,4685981961960506769449),(1118,16712007881),(1120,572017632728244265),(1122,117269973957713831009583108),(1124,210015244501023),(1126,4686036005154961473596),(1128,140203705950383),(1130,1878060424416108612),(1132,981897980142665818),(1136,4058747620859629420617),(1138,113812272791734),(1140,66528037658660),(1142,195720317820963),(1250,12215287929),(1251,9408979020254696751323),(1252,12215189625),(1254,972894630655205523),(1255,1040442027928903849),(1256,972895730301067417),(1257,1071986469458452675),(1258,131953610522736),(1259,15705358435),(1260,14462598659850004201478),(1261,1582191371073917402547305542893572),(1262,441400597741617174),(1264,107603253337730456816025698),(1265,208915598770229),(1266,208915598811189),(1267,1720444884026351671),(1269,132507057873052),(1270,846820508001854151458145681490),(1271,3375225),(1272,2941049),(1273,508967238213476393),(1274,140204713017564),(1275,1076488967493869762),(1277,1612350796187099174),(1278,16980353196),(1279,3481969),(1281,111230030679463161708249146),(1282,441402796966182932),(1283,3800452668132514504777),(1284,3481957),(1285,1153058409979699437),(1286,120960977428627),(1287,3481959),(1288,103366240018453),(1289,140204713058511),(1291,140754468577483),(1292,1153060608599883932),(1294,131404995747998),(1298,1630365194897940522),(1299,8523364143188296319128),(1300,136903627808918),(1301,486442641933377609),(1302,17181909145),(1303,17114800281),(1304,195720318345252),(1305,1603335349118509092),(1307,136905372663977),(1308,136905372786904),(1309,186923084324869),(1310,1540287703517159503),(1311,12101528030948740333576),(1312,1040449724912836774),(1313,4464575988282216226838),(1314,3137879),(1315,108211478892380371997573199),(1316,563012082741166139),(1317,3088753),(1318,3088743),(1319,544986138151632969),(1320,3383679),(1321,207266465562683),(1322,3416405),(1323,2924885),(1324,4612194975768654815305),(1325,16980582616),(1327,14430150806),(1328,1121526613773295805),(1329,16712007895),(1330,1153058408234557609),(1331,140754200223957),(1332,3416445),(1333,963886879764799528),(1334,208915598639163),(1335,186922815889413),(1336,1724940787072729136),(1337,1711436585125765173),(1338,1603350194404778020),(1339,210015244378174),(1340,136903694819497),(1341,6936790977129120153673),(1342,1040450275608436886),(1345,113261375897751),(1346,3416421),(1347,229263879749714),(1348,9150409311109021220904),(1349,17181909207),(1350,3137657),(1351,69827109437502),(1352,1071984270166909129),(1353,140754603008207),(1354,1071984270166646953),(1355,117659825143894),(1356,196819494158374),(1357,196819964190790),(1358,572017629775437850),(1359,3121493),(1360,204805),(1361,563012083210747949),(1362,117659959361622),(1363,102265856147511),(1364,12766061180315008385050),(1365,208915598811228),(1366,11585118262331840045082),(1367,208915598811196),(1368,208915598811195),(1369,13208364209366475923529),(1370,13208364211565834723401),(1371,140754200363223),(1372,16712007833),(1373,3383639),(1374,3468402264857574424596),(1375,1724930340168548422),(1376,14697603147),(1377,140204444623083),(1378,572025879535517755),(1380,186931338715141),(1381,14094393464882962882615),(1382,39881586526911834102938031823738617940),(1383,109963243749448),(1384,69827109306430),(1385,3407993),(1386,1612358492768493638),(1387,116556353429509),(1388,544982289659494420),(1389,102266662355002),(1390,140754602614943),(1391,968391031161823382),(1392,13135613054937746448420),(1393,8781695141206379839646),(1394,1153054009248186521),(1395,486447589735702601),(1398,8560329682332281020552),(1399,927837191354384408),(1400,1607835650211070020),(1401,3984960641266122113097),(1402,3121273),(1404,563016481458970716),(1405,196271215050844),(1406,563012082405703748),(1407,208915598639157),(1408,208915598762076),(1409,12618036868861838114889),(1410,32644613074284487656251417),(1411,8855473066866287550488),(1412,9372026955617991974970),(1413,1603340847549161545),(1414,12544200349122673680409),(1415,4685981949314378358857),(1416,881489479153317591621227741282),(1417,139104396083420),(1419,136905372655817),(1420,208915598762044),(1421,1486240109874995269),(1422,139650191056955),(1424,74962256307222364193259588),(1425,1035896640953155644),(1426,1531274456948449353),(1427,139104932995304),(1428,1153061708514156719),(1429,195720251088973),(1430,140754200436905),(1431,59380205240356),(1432,486442641530699849),(1433,1058466322043101370),(1434,195720318378020),(1435,140754468692156),(1436,1044962120432017571),(1439,1531274456680013844),(1440,1144042955796766823),(1442,1720444884228071518),(1443,495231026451139551355619393590),(1444,1531274456680013892),(1445,1035941175671111782),(1446,27716763730),(1447,572019282264227881),(1448,8855365003568129228912),(1449,1053944575775555645),(1450,1531274456545771593),(1451,1657386792662171689),(1452,6715159825669088124982),(1454,1697919189106991177),(1455,23891640325),(1457,927841590474686518),(1459,23019143250),(1460,1414164371814653978),(1461,1612349146650828835),(1462,131957302050973),(1463,11585127268431583174682),(1464,4686036004055584309303),(1465,1144030867007455301),(1466,140204444573927),(1468,136904768676041),(1469,13135131245652913725538),(1470,38387564200847579160395849),(1471,136903963353284),(1472,140754200223897),(1473,1603340847884443689),(1474,981901272838471763),(1475,1612350796187099206),(1476,136903896244420),(1477,4686036005156035477596),(1478,5152326320066331084924439690444860),(1479,7969952806079697199240),(1480,563012083210747952),(1481,1121526065225490645),(1482,3137905),(1484,9372081028500267327591),(1485,8892375589155761365145),(1486,140754200363221),(1487,1711436584052023349),(1488,17181909205),(1489,1720444883825385566),(1490,8634031051746929598548),(1492,140203505017022),(1493,954876382378442836),(1496,1711436585461702748),(1498,314470019238996674107950121033),(1499,100065961246871),(1500,1603343596931948585),(1501,1612349146651091017),(1503,14429634631),(1504,1711436585461702716),(1505,544997684701659184),(1506,1630365194897940554),(1507,1540300897656692806),(1508,1153054010523689161),(1509,8043735249083731468372),(1510,117657945423925),(1511,16712081609),(1512,14130669882906021371977),(1513,15348154993968733937705),(1514,569483248557709473859642834972),(1515,228706942173243),(1516,1144016572148334655),(1517,15121510078609214046209153087049875460),(1518,140754200207513),(1519,140754200436967),(1520,9445872506752915439797),(1521,21103076649220553042591711637287256068),(1522,8560329699376322068646),(1523,15121652085187000624538223610226065412),(1524,9298239977124264730678),(1525,118761685704857),(1526,118211795673241),(1527,195720250826797),(1529,1058466322781266079),(1530,1085496718383702214),(1531,12175328524639866028107),(1533,12101424440460393652249),(1534,16980517051),(1536,1540282755446382614),(1537,116559507521589),(1538,1603340846676647972),(1539,140754602647711),(1541,136355146301539),(1542,1715918192775864340),(1544,1144031967324389459),(1546,1085498367583903945),(1547,1477227411921223688),(1548,9372026982009962094644),(1549,128654940856372),(1551,15532572889063621042201),(1552,1144027566728003710),(1553,130306356609221),(1555,126455112319029),(1556,9150639029325103300719),(1557,196271215050812),(1558,927837192025522216),(1559,230284051237417362433687814148),(1560,8855473099851636269140),(1561,38388006868658304236109877),(1562,927840490963058740),(1564,208915598368813),(1565,986399381283602583),(1566,14020939695025891532845),(1567,12027736550504854511635),(1568,990909029164490907),(1569,98966449619093),(1570,193132549993065123368197554182),(1571,128106796474565),(1572,11584834533904907149331),(1573,136904701452441),(1574,1540282755446382662),(1575,1711436585461309493),(1576,26297162202974379978555414),(1578,12080971831),(1579,1531274456948449348),(1580,13624737989),(1581,229255355883602),(1582,1720444884228071486),(1583,188022327492615),(1584,1603343596932210761),(1585,138550545711225),(1587,28253708370),(1588,1747441190875791432),(1589,70730646706404276883505207),(1590,117661368910023),(1591,120411020501140),(1592,139650258681908),(1594,1053962723153952922),(1595,231453775061079),(1596,72544109393965143806951560),(1598,441399498229973012),(1599,14056842373115293614154),(1600,1053941277240696884),(1602,1342130966160039973),(1603,10182981060195308970002),(1604,1085496718383702182),(1605,1720444883556851791),(1606,1121528812796190873),(1607,9187518980837935972488),(1610,140203236384958),(1611,579387977797812130688010534940),(1612,9372081028507381432372),(1613,9372081028507381448758),(1614,1121517267924459716),(1615,31133455808773400576704534),(1617,140754602746007),(1618,1153061703145193624),(1619,1720444882751512631),(1620,860289795624386715),(1621,25569280082),(1622,14698102877),(1623,960756323050346804231322861572),(1624,208915598770235),(1625,17114833134),(1626,8120975442),(1627,103366957998188231062380569),(1629,463922444504809545),(1630,229256563843149),(1632,117572721930475793989894150),(1634,139104932823228),(1635,7748194932568920649095976520384518),(1636,136904701575337),(1637,3137883),(1638,17114734830),(1639,1144045709810909342),(1640,14647174186978827886626),(1641,1531292598890307604),(1642,1711436583985127484),(1643,13135613063733839470612),(1644,101561870416186148748034056),(1645,229254751756307),(1647,140203705983159),(1648,14429905049),(1649,140203907686590),(1652,139104932954332),(1653,16712081640),(1655,140204713058494),(1656,1720444882751512638),(1657,517250301749771223843806740208948506312708),(1658,17114800344),(1659,17114800341),(1660,213307940339721),(1661,1540300897656692758),(1663,900819991233364021),(1664,1711436583984922653),(1665,141301942788250),(1666,4686036005156035461182),(1667,1085498367583641769),(1668,1085498917742411936),(1669,14093884491596361850967),(1670,25502392365),(1671,1153058409979510953),(1672,140204712829116),(1673,7158066364011812626543),(1674,1148547113099509926),(1676,851282594758877330),(1677,4464621031426389368905),(1678,837769594638147638),(1679,990910679572979865),(1680,8121049170),(1681,1720444884026613847),(1682,572011034853433406),(1683,130305551278274),(1684,927841590474768542),(1685,33249260510085932840034377),(1687,1711436585126027349),(1688,14020088508102268903509),(1689,1711436585126027341),(1690,195721459228708),(1691,13208440770560141221967),(1692,1135020367473262716),(1693,77380550735813898563551256),(1694,16712081577),(1695,927840490963058809),(1696,8855513644349823500479),(1697,129207382008003),(1698,1153061708111470767),(1699,140754603040975),(1700,4612194979067525242953),(1701,4612194981816304312393),(1702,195720318345284),(1705,102265051635863),(1706,1080966173539803194),(1708,986399381552087186),(1709,860289795624386711),(1710,100066832859189),(1711,12215189557),(1712,563009333626634322),(1714,3984960641266256355401),(1715,4058770141606545268804),(1716,4058770141606545367113),(1717,14094150240809358442548),(1718,70730646913600100204798038),(1719,229256563884091),(1720,572025878461775931),(1721,572025879401316411),(1722,16712081561),(1725,4685968444563615531070),(1727,16711868614),(1728,8560329681232299581576),(1729,210564866211899),(1730,572025879535648827),(1731,56221692011972671598067764),(1734,1715922041402204228),(1735,140754603090127),(1737,120960977461407),(1739,837768495126519860),(1741,140203236245679),(1743,1058466322579816607),(1744,1153060608600146101),(1746,9298122893429356421191),(1747,210563859537958),(1748,14832804012),(1753,1139541563380416668),(1755,1144046258962169919),(1756,7969952806079764340889),(1758,1607854893543809086),(1759,117659019452502),(1760,117659824758870),(1761,117659958976598),(1763,990910679572709445),(1764,963870384338944063),(1767,8781713157804248031390),(1768,563016481458970683),(1769,8855473100951147896918),(1770,118780614642323914401824772),(1771,1148518520964989081),(1772,128653061988458),(1773,12215058553),(1774,136903493492905),(1775,17114833086),(1776,136903627808966),(1778,9408915964910835785879),(1779,117109532336276),(1780,1541591888941272553707278082113540),(1782,4169459615447818510372),(1784,1040449724778561682),(1786,1148518521434792089),(1787,1153061706769293465),(1791,139102516691127),(1793,846776247359185044),(1794,127008023044277),(1795,12544767872495180750916),(1799,9298194960917522522197),(1800,59380809220164),(1801,62129588289604),(1804,16644489396),(1807,8855473093253559672903),(1809,1135007173736464508),(1813,230905965428798),(1814,963886880972759098),(1815,1053968770869780564),(1816,1080981572541087827),(1822,990912328102305951),(1824,1144050657008746559),(1827,129758144225455),(1829,139649252049017),(1830,139650191573113),(1831,136349643374647),(1832,16644489368),(1833,138554573144173),(1835,14094393464882962882622),(1837,138550679928953),(1838,115461787800176897257627742),(1839,9372081032906099441784),(1841,1711499815500619836),(1845,139650057355385),(1848,16644489269),(1852,1053963273782206651),(1855,572015983461023806),(1856,114857324944418279247003774),(1859,138550545711145),(1860,138550546071676),(1861,8855473085557985108026),(1862,136351522816120),(1868,1080992568865448047),(1871,54500619650197871383622213826284421126),(1872,66527702114372),(1873,11585118262331840045098),(1875,1071983718196240553),(1878,38387564223372725196677199),(1879,140754602680495),(1880,886441239310459122617369034876),(1884,1135024768069632083),(1885,846776246755106969),(1887,1135007173736333436),(1888,9445881502405955674270),(1889,12618036868861838139465),(1890,1062978718233223341),(1894,1053944575909773375),(1897,139650057699454),(1898,14020606488585171869788),(1900,138554169589859),(1902,8634112146777865838632),(1905,11585118260682169860122),(1906,837769594772381754),(1908,486442641664942148),(1913,544982289659494429),(1914,136351657033848),(1915,846820507485345285507434299446),(1916,6937178365188342412731275467743314),(1918,1711436585461702715),(1919,1035930177400258623),(1920,106663500800151),(1921,8855274923878597517424),(1922,13577366650333441122352),(1925,120960574726297),(1926,900822188578897983),(1928,102266662002749),(1931,17114800318),(1932,563012083210747945),(1933,116560312827945),(1934,116560313516116),(1935,126455918166118),(1936,139650191917182),(1937,100067639099444),(1938,8855256909480088035387),(1939,14094267337698205089876),(1940,76171182108804999719936124),(1941,76776087785532469634416786),(1944,70730646904592900950057044),(1945,4259929638372363518329334689455885696635027460),(1948,1711436585461702709),(1949,15385080012813586153514),(1950,1035927978377003071),(1955,927841590474686517),(1959,109963377967176),(1960,121510263587013),(1961,1062978718233239725),(1963,1153054010523705545),(1966,141302076989638),(1967,1148539415444373694),(1974,1603350193397997645),(1978,196819494387719),(1982,1139540462862434485),(1983,13208364209366475874383)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475704 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x100a0aac1551371 0x31d46ac8011039e 0xd9c1d941cf8022 0xf461e889888767) (w 0x2d4a1f8c5a10d3d 0xc244a0467f9a42 0x1a1672982b912a6 0x32c4346c55d1955)) (q (w 0x26544b289bf08ca 0x394c34289871366 0x1b9c132865111a2 0x32d2342c0370dc2) (w 0xe7c232868f93ae 0x1a566e18685006e 0x187c49d881f1e71 0x261c4d585630502))) (q (q (w 0x26e437089bf006e 0x1a1434a89b30dce 0x1a7442189648d3b 0x26e423285630bb6) (w 0x26cc4ca89ab137e 0x1b843738695130e 0xa1c34ac685006e 0x202c53483f88d3b)) (q (w 0xdcc1c885db0d32 0x83449d43f998c6 0x1a5434e827f07f2 0xdc37086e70d0a) (w 0x12bc07b84a4841b 0xfe614089c481ef 0x25e4342cb5d0d31 0x12f46ed46958be2)))) (q (q (q (w 0x2040e980e50952 0x2b0476a40e580fa 0x158c5698a690e1a 0xf6c21985db0876) (w 0x1b9c1fc8e5b01ca 0xa1c072c20d0dc2 0xfe6670854483a7 0xf9434c85171015)) (q (w 0x184414581d31ab2 0x1b9c03e80e511a2 0xa0444c40e58dc2 0x1847ae41d39782) (w 0xe240aa406189e6 0xf9427884fb1ebe 0x18442b187df0b82 0x74c36d89ab1042))) (q (q (w 0x26cc2ed833d04ca 0x3944df86e71372 0x35620aac20d0dc2 0x26ac14587cd07ca) (w 0x25443ef83411b36 0x259465883851042 0x176c030811702aa 0x3944d989bf1372)) (q (w 0x1f437386e1041a 0x55632886d081cb 0x202c5348e530d59 0x1f320e9c6a70d32) (w 0x29a43ed8bb11582 0x3abc36a420d8bb6 0x1b52072c0e504cb 0x1972130ccb304c2))))) (q (q (q (q (w 0xdc4c4899708ca 0x262434a86e10877 0x1b844dd89b5006e 0xdc22945178dce) (w 0x13c2229c9b5135a 0x337c22384491ebe 0x197672d85458676 0x34e432e83f90b11)) (q (w 0x145c22980610a92 0xfe607286e70dc2 0x2a4c0728c070919 0x1b542898d9288a7) (w 0x2cdc68c84f28a2f 0x39454984530022 0x27ba229c5170a26 0x271c5098bab0212))) (q (q (w 0x145c072803708a6 0x13c42238a828213 0x145c50e8109095e 0x39465985130daa) (w 0x2eda084c3f90876 0x12bc27c84bd0676 0x28742238ec10fca 0x1b54368867b04fa)) (q (w 0x42607283f90212 0xfe60998cad1761 0x1b9c15c894f15ea 0x424072848d0866) (w 0xa4435443b850e 0x176c542855d11d2 0xa65348bb11782 0x10ec506828d07a5)))) (q (q (q (w 0xae457c894e87a7 0x337c37383d309f6 0xf4e084843b0c9e 0x10ca014c0291015) (w 0x10ec3278cdf07a6 0x29a44ff864287a7 0x346c34c880b1022 0x176c4a588450c26)) (q (w 0xf4c15c828708a7 0xf4e084843b0856 0x115a21dc6a70d51 0xae44a78cdf0c22) (w 0xf4e373810907a6 0x234c4c980290d31 0x1b9c26d83d310aa 0x2502014c50b0212))) (q (q (w 0x25621e9c92b04fe 0x115e2ed80370612 0x119457a867f1781 0x115e014810908ae) (w 0x115c4b182f503a5 0x115e08480290dce 0x115c4ad8dd11325 0x115e01486e70212)) (q (w 0x5400880130ff9 0x115c5a981d28c87 0xa637381090052 0xec464a833b01ed) (w 0x424373843a83a7 0x3dc22284f109f6 0x4cc13e81350a8a 0x10ee01480e500c2)))))) (q (q (q (q (q (w 0x12f46f882891bb5 0x5dc09884a9095e 0x115e030817f04fa 0x21e232ec2d111f1) (w 0x32c432e43a5874a 0xbd4731465d8bb6 0x202c534865d12c6 0x9f42c48ce10d32)) (q (w 0x18437384570a92 0xa408480e50876 0x9f42a284328877 0x37c222bc0610266) (w 0x2534257865d8512 0x9f415c81770262 0x33846ec467f82fe 0x19fc2a4827d0b12))) (q (q (w 0xa4030843b08ae 0x1232014c0e50dce 0x251a21dcc071526 0x1b52229c2b908a6) (w 0x10ac22984578676 0x10ee603843b091a 0x301c2468d8f07b5 0x424014843b08ae)) (q (w 0x115c219443b81ca 0x30ea21dc43b0052 0x111c229c4af097a 0x1b4413e8a1d1d82) (w 0x301c22b843b0daa 0xc2221dc02901ca 0xc2615c89411122 0x2b7400a8013039d)))) (q (q (q (w 0xa40728309039f 0x24aa184c1090876 0x13c221dc8f90562 0x1b446c7874d088e) (w 0xa418481090d4e 0x42663089768053 0x26e44d9868d07f1 0x26fc07288470dce)) (q (w 0x265423280290dc2 0xc2601b8029130e 0x261c4ca846518cd 0x176c01b8cb1103e) (w 0x26fc4d986e71372 0xc244b280290dc2 0xa244a843098052 0x12bc4b28df1070a))) (q (q (w 0x15240bb81310266 0x176c1848061022e 0x1b9c37089b9137e 0x39401488471366) (w 0x176c34686ac8263 0x1b4431d89b905ea 0x259428b89bf1366 0x3944238131180e)) (q (w 0xa44c3899508ca 0x3bf44dc4133806e 0x158c393881f137e 0x11944d981331356) (w 0x145c01b8987132a 0x211c0988c0712ca 0x25da184c02901ca 0x24240c08ae50d4a))))) (q (q (q (q (w 0x4cc4d58053056e 0x254401b8987132a 0x211c0988c0715ba 0x4ce184802901ca) (w 0x4c4099867b0da9 0x39601480e5108e 0x176c2d184ef1c21 0x1b844df86e71372)) (q (w 0x261c4ca84651366 0x248a098c029006e 0xa477a4133856a 0x254409881328613) (w 0x4d41bc41318052 0x1b6c47280291002 0x4ce07282630c9e 0x4c409982270611))) (q (q (w 0x154c084413181ca 0x59409f8c448213 0xb6c16c81f50267 0x248c1378355059a) (w 0x1ae43b587090212 0x32c440f8819104a 0x4c419d896505ea 0x22ac32786db063e)) (q (w 0x394215898711ce 0x1b9c4dc85db006e 0xa44d986e1137e 0x1f7440f878a8213) (w 0x158c23285db0e4e 0x424098c9ab0c26 0x26e437089bf132a 0xdc4c389b30dce)))) (q (q (q (w 0x1f445c341098052 0x74c1c489ab041a 0x1fc2c4813501ee 0x26fc37389b901ca) (w 0x18401489b30dc2 0x1f8427840618212 0xe9441085470fbe 0x25940bf8cb11356)) (q (w 0x176c08480610a8a 0x1b9c37089b9137e 0x18607280291366 0x265207bca93138d) (w 0x3dc4df8a930262 0x26cc07280610cbe 0x3de0148037130e 0x111c224845708a5))) (q (q (w 0x1b5436881191d82 0x2a4c03f865f01ee 0x26e207bc0e500c2 0x39401480f71b1e) (w 0x2fcc1e4402980c2 0x19f44a040618a3a 0x3de72d80e58572 0xf6c01486e100c2)) (q (w 0x350c1da41098dce 0x12a425784b90a8e 0x2ea41a086768233 0x4fe32688d08263) (w 0xdb20b2c2c507a5 0x24ba0bfc13104fe 0xdc16281d384fe 0x98e13f8930841b))))))) (q (q (q (q (q (q (w 0x83610682c506a2 0x5fe014810902fe 0x4c408c80f504f9 0x4240bf80f5827e) (w 0x545a841098052 0x5fe3738652827f 0x424370864b0b5e 0x20cc71e41098052)) (q (w 0x34fc184c5131966 0x98621f82610daa 0x18628e824100c1 0x12bc27c84b910ed) (w 0x8345a542418952 0x1e9407b8d4515ba 0x902030c26100c2 0x99413e817b02f2))) (q (q (w 0x1e9403080f78daa 0x1a22030c0290212 0xf6a0bcc5fd10a6 0x18d409f417b890e) (w 0x5ec6a28add0da2 0x351c014810900c2 0xeda030c0290212 0x42603080290a3a)) (q (w 0x12143ae80990011 0x634349855f190a 0x13ec2bd857305b2 0x13cc35c879d0ed6) (w 0x1ab408b881f1032 0x168c27785d7070a 0x21a42db80a51c8e 0x8ec17a89871156)))) (q (q (q (w 0x193415a89230db6 0x26fc01480370642 0x184370810912ca 0x13bc51f8976814b) (w 0x24241d6803f008a 0x25444c38995056e 0x41c43c403f9356 0xadc1d68909008a)) (q (w 0x294029803f0232 0x13643c282b51246 0xa403e864d0db6 0x254419089bf006e) (w 0x184370810912ca 0x296427d8d92807f 0xdc4c385a312ee 0x2ea44df86e71372))) (q (q (w 0x1844ca80290dc2 0x212c142893a814b 0x2942c881c7055a 0xfc5d48b33108e) (w 0xa432282b51246 0x296030810912a2 0x356c0528d030951 0x4240148ba91952)) (q (w 0x17a415340a5807e 0x26e447388ab10d2 0x26e43088aa31356 0x2cfa083c16305ea) (w 0x43c40f80ad0f3a 0x26fc27d854714da 0x242427989950dc2 0x32a46ad8175056e))))) (q (q (q (q (w 0x261c4ca81070db6 0x211c4b28951006e 0x4244df80a5007e 0x43e37380610dc2) (w 0x43c08c80ef1c9d 0x254401f8847014a 0x207a01fc0610052 0x156c2f486ad0c3e)) (q (w 0x3d44d582f51372 0x261c014803f0262 0x25944df80370dce 0xfe03086e10212) (w 0x25944a88107137d 0x211c19f83430612 0x1b4436a864d0c6a 0x3dc4ca8037130e))) (q (q (w 0x18401f80290f4a 0x16bc0bf86d0807f 0xa401f864b1966 0x2d5c15b8d3a8053) (w 0x1b643e187ef18c2 0x26ec4da8e531db2 0xf7417389531312 0x1b443088b7502ae)) (q (w 0x1b9401b805b04be 0x1f3c22f403f8052 0x258c2d0859f1406 0x25844b185db0d3e) (w 0xf74308895916ea 0x97c37286d100b6 0x2612030c0370052 0x1ae463040a587a2)))) (q (q (q (w 0x182440f891f122a 0x157459840f59962 0x394c2cf80f481ef 0xfc03085a1014a) (w 0xf7437286d10c22 0x16c5ba825f02ae 0x25d207ac0370052 0x3d44d88e3101ee)) (q (w 0x16842cf8e53014a 0x2dd40ab83dd05ce 0xfc03086d10c22 0xdc12f86e500b6) (w 0x73c01484890052 0x2a4c0aa825f16ea 0xa4372803700b6 0xde27789868053))) (q (q (w 0x10c0d2874f0f2d 0x18630a8bc4807f 0x9f2052ccc900b5 0x2a07ac4a901de) (w 0x1af435d80f78a4e 0x119c4d241078dd6 0x133c6dc81148213 0x11cc61740cd819a)) (q (w 0x105418387b10e2e 0x29a42ae8b011632 0x2a1469a819d17de 0x6a40e281e8821f) (w 0x4c615f89988233 0x4fe23384651319 0x26ca047c029011d 0x55e4dc89ab13f6)))))) (q (q (q (q (q (w 0x5ee34c8a4d1531 0x126c02b80050735 0x1bfc3c084651802 0x15e1198402800b) (w 0x1af435d830d13f9 0x28b20c6c6eb02ff 0x17ac46241a98dd6 0x83663b89a4839f)) (q (w 0x327211dc4cf0741 0x1bac533424189f6 0x9f63778ab684c3 0x2522153c13f1709) (w 0xdd44bc4307864e 0xc3666984830613 0x270a1a8c8571319 0x22444a94379910a))) (q (q (w 0x2f6458e8ee48737 0xa9c09f897c8743 0xe9668e8952854f 0xed66088029054d) (w 0x21ba1dbc25f1349 0x31ba1e4c81914a2 0x119c00643d1898e 0xd947a98064801b)) (q (w 0x58602a81610846 0x153c2ab815b0309 0x61621c86c682b7 0xe21e9ca9f15fd) (w 0xe607780eb04b2 0x123a075c4b914f9 0x8dc4fa40ef8a46 0xd2a12ccd110a46)))) (q (q (q (w 0x2bba1a5ca2f050e 0x9fc61a834b0586 0x1bbc5968d290697 0x100e3778b9c87f3) (w 0x5400880131119 0x14cc5be44158976 0x2d2c02d88d90873 0x13443f583f9003a)) (q (w 0x44263880708ca 0x10544078013002a 0x10e62368438887f 0x112667d85330965) (w 0x283c6a686611565 0x31443d387ab150a 0x156c1c983750b8a 0xfe400e83f11696))) (q (q (w 0x36c0098011002a 0x1054407827f16c6 0x114c1668c2c88a7 0x236423686e5186a) (w 0x201c20a880f0052 0x4c00a8011098e 0x13443f584d515de 0x135457782c319ea)) (q (w 0xd2c7a3441599ea 0x31e42d08f2a8697 0x540098011004e 0x22e2013c41507f2) (w 0xfe400e87571a26 0xc9c0098011002a 0xd2c61a827f16c6 0x9c61684151842))))) (q (q (q (q (w 0x10fc35040278d4e 0x200c37584151842 0x540098011004e 0x190c44a8106887f) (w 0x10fc1f88c2d01a2 0xc9c01388030dd6 0xd2c61a827f16c6 0xfe400e84151842)) (q (w 0x760098011002a 0x9e23085a907c1 0xd2e00e82b9108d 0x228424d835f07dd) (w 0x8221afc46d0a66 0x441a58805058a 0x7442380150026 0x27d407b86bc8023))) (q (q (w 0x179435540138dc2 0xc4435e40158a0e 0x23ec15b89428413 0xfe6630894c8697) (w 0x195220acb3111f9 0x10fe245848f084a 0x1b52229c37511f5 0x2e944c2445791ca)) (q (w 0x121e160891a88bf 0x122635f85291431 0x2ed2246c3430021 0x351c008449b88ce) (w 0x136623688e08967 0x1d6437b812503f5 0x16642d082f689f3 0x1b1c12686ca8a2f)))) (q (q (q (w 0x6ec2398b4c8a3b 0x6ee3b382a30afe 0x11ce2998abf19e1 0x15166788a4519f5) (w 0x3ba2a4c4671ac1 0x155e06585538992 0x9e2698045004d 0x252c2bfc2b71205)) (q (w 0x24145ba89028b13 0x268a2d7c55d0ab6 0x18f400845fd8a66 0x135451c46098c7e) (w 0x72c2ce8c888c7f 0x195635589c28c87 0x1dc03d80790021 0x1e6236847280ef))) (q (q (w 0x182a03dc6151371 0x165a239cb6d014e 0x1d020efc58f03be 0x2412040c0810c8e) (w 0x123a33bc90d0c2a 0x273403b467b8a4a 0xebc25243818702 0x270456289648cff)) (q (w 0x1f41e24689937e 0x1b9c6c7427b84f6 0x34bc54f8cd2878b 0x85c27c89d88d1b) (w 0x317416d82d902d2 0x1bea27cc32f14ee 0x76c4b84695843e 0x2fa234ec97512f2)))))))) (q (q (q (q (q (q (q (w 0x22d4364832717d6 0x242c4d6861b0ab6 0x1b9437589c30262 0x1a9666484670cbe) (w 0x266a354c2b711f5 0x25fc4cf896f03c6 0x14cc74c885911ae 0x26f45a084d88daf)) (q (w 0x126c2bf46d9935e 0x15fe4eb86d91d32 0x267c4cd8b4103c5 0x1a9c2bf885911ae) (w 0x262c36b8acc8aff 0x3a6424d46d7892e 0x15fc4aa89491296 0x126e4eb86a70dae))) (q (q (w 0x2c652842100b9 0x126c4fa86bf16da 0x16c26a869b0696 0x29c104405d898e) (w 0x1a6c02e89fd0a52 0x122202ec4c709aa 0x174053cda101ee 0x16842d3869b04fe)) (q (w 0x3de233872680bb 0x126e2e784470ba5 0x6640d981e51249 0x1fec5188583059e) (w 0x26fc364882d0d72 0x26b434f855b1386 0x341427d8d088a53 0x5d430885d7063e)))) (q (q (q (w 0x1a6e6c186c88aff 0x1b5e30885d7063e 0x392c0cc81b303c9 0x1ae43fd8a310b06) (w 0x1a7c4e08cb1103e 0x19bc33985290dae 0xc7c2eb86110cda 0x15fc4b445838ab6)) (q (w 0x160c4d746d98672 0x19cc29486d90dae 0x175c308866d0cde 0x15fc0084529863e) (w 0x249a2bfc6390c6e 0x24fc4e081e50592 0x75c140869f046a 0x442948347051a))) (q (q (w 0x19bc33986350c6e 0x17e431c86330cda 0xa041a341d78afe 0x794156893c83cb) (w 0x4429481d712a6 0x18e431b86330c6a 0x13fc5b841d78bf2 0x24a4498892f0a66)) (q (w 0x267a0f2c933127e 0x20ac27f8a69155e 0x70211ac6c9119a 0x19920e0c55b0ac2) (w 0x22f21a3c61d1efe 0x31fc35545298b46 0x160e6cf84f08aff 0x187631b86390021))))) (q (q (q (q (w 0x270231ac01b17c9 0xa3c03b4637858a 0x18e63d68770851f 0x1802336c5a10bfd) (w 0x2612300c65f0bf6 0x19ce4c5861b0c06 0x1b5e141828500ed 0x41a36ccccb09cd)) (q (w 0x1bde6d0848900aa 0x18e6170863909d5 0x25d44b98f0d18b9 0x114e22988fc8e1b) (w 0x1e6451982950905 0x247238ecb4d0f86 0x177c48f473783b6 0x1d362ae8dec8e83))) (q (q (w 0x1e3c03785391635 0x10de21b81f90eba 0x1d3e4968c61125d 0x1d463618b8901a5) (w 0x1d340cf819b03f1 0x2f141f489d90eb2 0x2d5c3f887db144a 0xcac44188bf0bb2)) (q (w 0x66e4f980d10652 0x24cc3a8836b169d 0x27cc49d892b0336 0xadc494419b859e) (w 0x14cc4cd474d91ea 0x4244c54751931e 0x255c57989588213 0x10ec4a0475792be)))) (q (q (q (w 0x1d66192895c8877 0x284c67785fb0919 0x24cc233892e8ee3 0x240415d89488efb) (w 0xf5448847819236 0xaec42f43d59252 0x1e2c15688f48f17 0x2c9c2d3878b87aa)) (q (w 0x148c14b80ee8f1f 0x69c02d40ef8d02 0x69e59385990dd2 0xa5e3c786e91459) (w 0x2462340c4871265 0x1ba4350478f856a 0x119c4804797898e 0x119c48b47a591fa))) (q (q (w 0x119c4b547ab9236 0x119c4c047b592de 0xb1c3d547b99336 0x2e043d28b270b4e) (w 0x69c3cb86e9054e 0x1e9413f877c8f4b 0xd723bec1a70f2e 0x1df459387970b4e)) (q (w 0x1e9615a894886bb 0x1eac3be835d08ce 0x69c59385a70f2e 0x14cc65d8f1e86bb) (w 0x16641ae85a7152e 0x28b4480477d964e 0x1eae48d8933058e 0x1ba43d5877d1da5)))))) (q (q (q (q (q (w 0x1df60d38b270b4e 0x2e0416082cd11e9 0x31f23d5c6e90efa 0x1eac48788f30172) (w 0x1df45c083750ab6 0x2c9c1ae85a70dd2 0x247416389028f57 0x16642d387ab126a)) (q (w 0x1ba43be8b81164e 0x180c567477d8c06 0x16943be87ab8b4e 0x16943d5477d964e) (w 0x284c24647ab964e 0x2c9c37485fb19c6 0x180c14b45fb8efa 0x23ca2fdc5fb052f))) (q (q (w 0xb0449947298e52 0x19cc5da898a8efb 0x156c78e897d0c02 0x1ba43cb897f1302) (w 0x69c59385990b4e 0x1eac14b85fb06ba 0xa5e16688f8834f 0x69e3748a8b034d)) (q (w 0x289a1aec3e907cd 0x24e21f3c65900fe 0x193400845998e9e 0x8bc49445fb8c96) (w 0x156c51546018da6 0x24f416389248c97 0xb0c166890e858f 0x193412188f48c9b)))) (q (q (q (w 0x3ee07d890c8487 0x243a339cc990586 0x1b4e49c8d971e32 0x242a374c6ef0b61) (w 0x12ec4c642c7858e 0x1e5e19f80108e9f 0x55636a8a9302aa 0x9c23d5c6eb0f8d)) (q (w 0x111c32c89f700fa 0x111e1d7858e84e3 0x15e138841f00ad 0x107430582371989) (w 0x9c62788ce9034e 0x384a20ec0d11229 0x26dc4de83b516e6 0x9c62898270883f))) (q (q (w 0x15e01483f300ad 0x11c6c0807709e2 0x1a7c0d784d10a8e 0xa1402d8cc90b42) (w 0x182e26880a487e7 0x168403b82270146 0x290422640a380b6 0x1dc0e385a10146)) (q (w 0x164432c825500b6 0xa403b8227038e 0xf9a051c05b0b42 0x111c13c85930396) (w 0x89e00d85a11be2 0x2a5403f807d0cb1 0x168401480d30076 0xac27a403b80b6))))) (q (q (q (q (w 0x1fc18e88bd1ea2 0x15c01480d30cb2 0x365a015c05b0b42 0x29a475f8e6313c6) (w 0xe8c20f84a11056 0x394c308802b04f2 0xec06983f304e2 0x16c05182270036)) (q (w 0x8bc60c402b8052 0x28c014801b0076 0x1a6c172405787e6 0x9c472980570742) (w 0x16842c783a3083e 0x16c01582270076 0xa406980a30036 0xec1f982711d7e))) (q (q (w 0x1f8a00dc0a30036 0x16c25d84a903fa 0xc24582401b8036 0x26244858eb9127a) (w 0x24fa015ce531db2 0x23e201dcc191b0e 0x241c48686771b0a 0x34c015803b0586)) (q (w 0x9c472983f30052 0xadc4a9401b8036 0x6e305801a8057 0x28e2015c02b1215) (w 0xee00d805b09a2 0x6c202bc2c311f9 0x2bb431a807d845a 0x11c30081cb191e)))) (q (q (q (w 0xfcc02d85a10076 0x323c03e8aec8077 0x6c2d0827c80fb 0x332200dc05b0076) (w 0x6c02d803b89aa 0x28e2678cc88037 0x1f20d8c327127d 0x30ac2bd407d8b42)) (q (w 0x89e2638cc883fb 0x131c351422f8036 0x181c5c9801b04ab 0x2de213cc01b04e2) (w 0xa2c32e427d8b3e 0xc7626189d105cb 0xf9e33689210e56 0x130c68f854b171d))) (q (q (w 0x34c6648f0287e7 0x26f427f899f09aa 0x111e23b8293145e 0x11fc22386eb1375) (w 0xf9c4c98465145a 0x1ea403a8004888f 0xcac194881f1032 0x14cc6198cd5064e)) (q (w 0x253a226c2ff08ca 0x14a478144c3855a 0x26ec226899f01a6 0x111c1ba89750352) (w 0x3fc47188a708ee 0x26f41f389930afa 0x2482223c293145e 0x2614226c0a30582))))))) (q (q (q (q (q (q (w 0x35467d4447888e 0x9fc14280fc8a97 0x2b408a81110302 0x261471883750906) (w 0x3324024897507ce 0x111c49c8c4b09aa 0x3f413f817281fb 0x312c26a8cc90092)) (q (w 0x3f61f384471272 0x1244cf854b0221 0x264c62583870196 0x2aec51789bd07ce) (w 0x45605180fd0f32 0x135408a844d1271 0x258c23a8866822b 0x175c66a899f01a6))) (q (q (w 0x26f449c89e305fe 0x34e4c2881f145e 0x1d0c133808906a9 0x14f438987150e3e) (w 0xc9417a88890a0e 0x229c43289630eca 0x1c243cc8a5111c6 0x207c68680950f46)) (q (w 0x332449082810f3a 0x2614718807501a6 0x135437589bb022a 0x26f41f3899301fe) (w 0x1e743cc8a2d145e 0x14c4cf40d381fa 0x24e413f89d480a7 0x24e207ec96305ee)))) (q (q (q (w 0x28bc4de411584fe 0x135c4ea828701fa 0x213c69385cc81fb 0x133c351426798b2) (w 0x35c41438b08850b 0x264c299848b09f6 0x26a45c4899f17d6 0x1b944de89bb099e)) (q (w 0x34921c3c0d3145a 0x13c44cf43e78ab6 0xc946b883e709f6 0x14a1f3c9a912c6) (w 0x28a2029c3e70a66 0xa1c02943e781e2 0x26ec62c83e71326 0x34c26786a3137a))) (q (q (w 0x14e0d48a2f01fa 0x14e02981a9070d 0x1240b983f31701 0x347c21183808093) (w 0x133c00b80190476 0x784066806482e7 0x2c8c4d840cd8356 0xbc435b81611376)) (q (w 0x1dc21180cd053a 0xa0c3508d1f0d46 0x32c26780d306d6 0x3f4029804902e6) (w 0x33626780cb0922 0x5ce2b18c5b17a5 0x33449c80530985 0x30cc5f5899280a7))))) (q (q (q (q (w 0x16c4cf82ad129e 0x26f4029898501a6 0xa1c4b140cd9376 0xab44a780cd064a) (w 0x9fc6db40cd937a 0x33c20f0c0cd1272 0x45211dc53317a2 0x6ec40c4381819a)) (q (w 0x1c8a0ddca6d158a 0x258c56281bb0c5e 0x14e425480d50502 0x238c45388650a6e) (w 0x8ec4c980cd1272 0xe044a789a9137a 0x267c4dd84ff03c2 0x25d4029898500b6))) (q (q (w 0x258a06ac0d301fa 0x24e406a8d710502 0x26144dd84ff019a 0x34c029805b133e) (w 0x32029ca2f137a 0x296c029400d89fe 0x191c571405389aa 0xa3414740cd8022)) (q (w 0x3f6232807481ab 0x29c2096c12d00ed 0x160a0ddc32f04d2 0xa2403b41e18d06) (w 0xcdc066423b8516 0x2061fe8080819b 0x2432134ce0f1301 0x14cc6e4428b859a)))) (q (q (q (w 0xcfc19e84b2851f 0x12ca19bc6e51e2e 0x23ea1c0cd450686 0x3bdc24e8b0301b6) (w 0xb0c483438793da 0x24a21f3c0531272 0x8c44e143f38362 0x108e02989068463)) (q (w 0x111e36388891d15 0x268c4bc8439132d 0x11364dd89c3135a 0x119c27e840f0549) (w 0x13f41b882a488eb 0x8c436442a588ce 0x4e2118c9c31732 0x6409c4017802e))) (q (q (w 0x6600c813a8273 0x1da055c0ab00ed 0x30403b4135826a 0x30e06180768183) (w 0x1da079c0f300ed 0x273c11d4077818a 0x4ee2ad8346818b 0x18921a3c497070d)) (q (w 0x1b0c5c643718d86 0x12ce0d38962870f 0x1b52261c2c31255 0x1b2227ec6e10702) (w 0x1f4a2a5c6230652 0x152c39085838656 0x182e65e8f328b23 0x1c4c6798cc10d91)))))) (q (q (q (q (q (w 0x301200ac095002a 0x244a312c5ed033e 0x28245dc854d040e 0x23e44ad8b0d0f3e) (w 0x2564173ca2d05ce 0x41c27d85231256 0x258c37089610d76 0xb9c4b0454d834e)) (q (w 0x13ec0d389630dc2 0x2d22173c52312b2 0x28bc23946478f42 0x109c29182e71256) (w 0x1552173c54d034e 0x2c5178421194a 0x2db417380a90d7e 0xb9e0d386e10a9a))) (q (q (w 0x2a2210c6470f95 0xae40b244738a46 0x259a0b2c2e712ca 0x34ac27f861b0966) (w 0xb9e299855b140e 0x2bcc2ef8ac312c1 0x13fc4ab846712be 0x25744ac81a712ce)) (q (w 0x13fc3ab44b380b6 0x15364ac84671aaa 0x258427e81070875 0x119c57985d70bb2) (w 0x2f84261443b92b2 0x10ec27d86bb02ca 0x259c36e8a2f11f2 0x255c25989630a9a)))) (q (q (q (w 0x59602d895d12be 0x5960b284d119e9 0x6e4584817112cd 0x296c4b3443b89a2) (w 0x256c25d81b91612 0x256421d895705ce 0x5944b4895f12ba 0x259c3bd816580b6)) (q (w 0x952173c95f1612 0x6e4173443b8b4e 0x59467b8165098e 0xb9e1c08f1682cb) (w 0x2ae41c0c2c311f1 0xe0449544b39256 0x12cc2d08ada8703 0x28b414b44b382ca))) (q (q (w 0x34342c844c39226 0x20c22a6c821105e 0x14f42c180df0e0e 0x1c4c31189d9107e) (w 0x18942b98a030e2a 0x2c3c2a68a0913fe 0x25a428485071aaa 0x130c37586e512ce)) (q (w 0x2124463888b06ea 0x38b40b281af12c6 0x255c489895b08ee 0x9e46a186d68987) (w 0x1bac4b384ff12ba 0x6bc27d84c307e2 0x1292261c1650966 0x130c25d85919c0a))))) (q (q (q (q (w 0x216a259c1650966 0x167c45e44c39992 0x12ce0b284b30c8f 0x2a9a32cc4cf019d) (w 0x12cc4ac84c71992 0x1da32ec94102ca 0x332456d40778506 0x5942598959098e)) (q (w 0x130a259c65d04fe 0x130e0b2827f098e 0x28c32ecc4b0091 0x130e0b2827f0986) (w 0x130c0b280a315b5 0x28e21c0c4c30702 0x6bc0b244c3898e 0xaae55c82aa8cdb))) (q (q (w 0x59415585a1154d 0x9fc023807c8557 0x16840628ab90512 0x259c37580a68d07) (w 0x11fc3ce881f0de2 0x1a4c33684b315b6 0x25042ae89610d06 0x255c1ba81650556)) (q (w 0x594323838112b2 0x19b425983d68cdb 0xe044ac89571c5a 0x244c18e82968703) (w 0x25041c084bb1992 0x59432381650556 0xa5e17f8cd482cb 0x15ea155c5391191)))) (q (q (q (w 0xe0638981cf0346 0x4e213bc2770d21 0x5a09ccf0102ee 0x241200bc13902ee) (w 0xb3448541398bbe 0xb3409c4177924a 0x394a09cc1770e82 0x4e416784a71aea)) (q (w 0x35d425343d78e82 0x394c1eb8925059e 0x14f438041398272 0xebc1d8803887af) (w 0x14e62ef89a68073 0x19b627f8467149d 0x3b322a7c02d0a9d 0x202452886c9050e))) (q (q (w 0x184425385df0d32 0x1a9c433863b06f2 0x219a1bcc867035e 0x72c2ca4691835e) (w 0x1a9c09c45958b3a 0xaa615485968d37 0xde61bc8d0710cd 0x4e2222c44509e1)) (q (w 0xe6a09cc6a706f2 0x4e635381390572 0x1a9c09c8691094d 0x36a45e441398a72) (w 0x14e6061811086f3 0x1a4634d8d3d10cd 0x1a9c34882b9094d 0xb1413f8c808d37))))))))) (q (q (q (q (q (q (q (q (w 0xe6c3538691094e 0x12921cdc6a70d36 0x92c2c0469b9946 0x3a4088424b8b0a) (w 0x2e6c1f183630182 0x11408c846109a6 0x4663778ba08223 0x15cc355836b0481)) (q (w 0x1b52120ca8514d2 0x2e5469146dd8f2e 0x1c062d08a948de3 0x1934383c13305b5) (w 0xc94137862106aa 0x1c241978f110da6 0x20644128a510ed6 0xbdc48788bf1106))) (q (q (w 0x20fa326c1651e06 0x1e742b984830162 0x193465846d38d72 0x3c0c0b28e890bd2) (w 0x55637281548c9b 0x3592348c69115e5 0x240a390c39b09fe 0x3634358472b8586)) (q (w 0x21aa09cc13906ea 0xdd42ef8e0714ae 0x241465b894c8bbf 0x9fc4a1474192e6) (w 0x177e27f85de8e87 0x26a23abc2b71299 0x26723cbc9931776 0x9a427f898d156a)))) (q (q (q (w 0x1e5c3ea87a38d4e 0x34c44c94797959a 0x1cb41a3898d1322 0x2b343e887d714d2) (w 0x1a46348898e8f83 0x15023cbc7c10f2d 0x25bc2ed834709fe 0x1e5c4b9896d12ea)) (q (w 0x13541a54541959a 0x1e5e2688f170676 0x24123e0c4510b11 0xcec3cb87c10eae) (w 0x55478b833709aa 0xf601e89828eaf 0x1d5c4b687a30d21 0x131c1da8029007a))) (q (q (w 0x190419b86110d86 0xcf400886e50da2 0x55425d8f17067e 0x2eec4ba469189a2) (w 0x12ec34889931352 0x1904308815509a2 0xcf400886e50da2 0x264a348cf17067e)) (q (w 0x9a45d847579df2 0x2ec23cbc6a7134e 0xe4c24f835109ba 0x34c44b747a38eae) (w 0x176c3e687a312d6 0x1d5c3cb87db0e82 0x34c44c8479794d2 0x1d5c3cb898d12fa))))) (q (q (q (q (w 0x1f443eb8a690e5a 0x135401485410d22 0x12ec26383b509a2 0xcdc19d81550d86) (w 0x1b9436886410c22 0x3c5c19f833d0022 0x6342eb8ae68a83 0x26344be8991132e)) (q (w 0x12ec26884c712da 0x394c1848d668d23 0x1e5e4c489ad12f2 0x35a437a80b91205) (w 0x1e8e67f86f586ea 0x1e8c4c088e112d5 0x32942aa84fb06c2 0xa040c685d716da))) (q (q (w 0x135401486910f2e 0x12ec26383b509a2 0x1844221833b0d86 0x4437286d10c82) (w 0x150478b833f067a 0x55619b815513ae 0x26a43ab855b16cd 0x131c1da87b0831b)) (q (w 0x156c3d386c30976 0x4043308776866f 0x1f441e083c31776 0xe4c24f88a90f0a) (w 0x25144a188f706ea 0x14bc35441018ab6 0x63419b81010fa2 0x135426886c3076a)))) (q (q (q (w 0x1ec437284bb098e 0x131c36183b50ab6 0x40626a85890976 0xdd428f8ac313ad) (w 0xa44b8898104d2 0x6360d386c3076a 0xe4c0b985c5003d 0x25142ef895282e7)) (q (w 0x1c8c74f871102e6 0x21c523835102da 0x156c1c9849f0496 0x1d041a58c5f068e) (w 0x1e143d387d11586 0x197c36183b50052 0x2b0c5434173834e 0x6340b986c3076a))) (q (q (w 0x131c26a84d10202 0x13fc53641018976 0x92c390808482e7 0x5b45dd845f010e) (w 0x317c4eb8393093e 0x13fc6b04085876a 0xa4042896b12de 0x2164eb86c3076a)) (q (w 0x25c44c082690271 0x1f4475882f5010a 0x394c01487850f4e 0x2a146b78b10810b) (w 0x4e672989d702ca 0x25cc27f861307d5 0xdd4447896f12e2 0x1e7453780870ae6)))))) (q (q (q (q (q (w 0x32c440f88190d72 0x2c0c4ba403d807a 0x214758803d1352 0x4e43c287a70fa2) (w 0xa44eb8d8f1ca6 0x10ac0b286c3076a 0x55425d84c709a2 0xd0c00886e505ce)) (q (w 0xf678b81010682 0x25ac4bf8e2f09b1 0xb0c49640859302 0x176437a408791f6) (w 0x275c47089a71352 0x4e40ac83608273 0x2a404284fb010e 0x69c368861104fe))) (q (q (w 0xa408082e7007a 0xed426884d50dca 0x55436184bb098e 0x263c27f85b2807b) (w 0x41c2eb864a810b 0x1b0c1da8085132e 0xa44c684d112da 0xf44c784c712fa)) (q (w 0xdd463e40858976 0x24c4043c0b90ab6 0x25f447f898f010a 0x134426a803d12da) (w 0x1b0c25d84c7076a 0x24142ec8414807b 0x134426a88fb0b5e 0x1b0c25d84c7076a)))) (q (q (q (w 0x243a042c03d16ea 0x2141ea82bb0562 0x135437283f104a2 0x21601e83dd007a) (w 0xd041a18a930021 0xf478b86e5010a 0xf41f8885a810b 0x21413f86e509aa)) (q (w 0x5cc4c0403d99ea 0x57417740859336 0x16c418e817c8153 0x338464d410194c6) (w 0x4042d08c99055a 0x12ec52d803d14c6 0x14fc6ea85728203 0x188431186b913b2))) (q (q (w 0x35cc6c2881f02d2 0xf2c558838506ea 0x22ec43f8925122e 0x41e15a8915107a) (w 0x1dac384870706a9 0x206441286210c46 0x254c1378ab11722 0x24441d288c3110e)) (q (w 0x14c07f8497020e 0xe842d086eb02ca 0x12ec350803d063a 0x168418e8f210bfe) (w 0x3522083c5ff007a 0xbd411a861b04d2 0x1a944d14139864a 0x55637584bb092e))))) (q (q (q (q (w 0x7f4528876b09f1 0x15842af8819070e 0x21413483750bd2 0x227c42e88db1336) (w 0xbd409c82350c36 0x3fc34e832502aa 0x9fc16b805b00a6 0x1a8437585ff0b62)) (q (w 0xf408384bb0202 0x17a4325408582ca 0x270c4bd89af134a 0x41c02d82d7010a) (w 0x1a843758053007a 0x13fc57e40858976 0x2dcc4d2855b020f 0x40209cc9c3135e))) (q (q (w 0x3782042c0850502 0x347c25b8521188e 0x12ec08085ff010a 0x3ec15b8c9a810b) (w 0x9fc375803d1c0a 0x90441540fb810a 0x35fa0aacacb0203 0x3ee25d86a101f6)) (q (w 0x5f612185a10ce5 0x1a8a0c6c1db184d 0x1bac25d803d02fa 0x3ee04280fb1516) (w 0x1c8a0bec5a31529 0xc6a11ac5310a6a 0x206a05fc0bf0006 0x906155871f1982)))) (q (q (q (w 0x21aa128c6330b9d 0xad44a5426986ea 0xb9e5cc89ac8563 0xc6e2638b930d45) (w 0xc7601482791e41 0x249a19bc27f1831 0xcda19dc90d059a 0x2d044d785a10772)) (q (w 0xf44d74337937a 0x167c74c86130687 0xd1c01e89b6868f 0x26f21a3c59f1d32) (w 0xd4674c834b807a 0x2d021a3c3470b3e 0x3a641a14361807a 0x26ba1a1c35106c2))) (q (q (w 0x3ec4c843519682 0x26dc4b983bf178e 0x47c2754361807a 0x27643c886f907de) (w 0x228c1558c970dfe 0x157c34988df10c2 0x14141558c96823f 0x15cc2bd819f023e)) (q (w 0x1de43cd844f06c2 0x1ae43d489ff14a2 0x25cc40f88211032 0x47e4d8803d136e) (w 0x12ca1b0c2cd0ced 0x47c3558ab10502 0xb043108623126e 0x26d448f899d136e))))))) (q (q (q (q (q (q (w 0x47e01e8e531362 0x47c30a83371e41 0xd0c01e83470b42 0x108c1668920823f) (w 0xd0c2d0811f070f 0x2f8c29e8e2a823f 0x17bc17d871f0da6 0x189438942fb88ca)) (q (w 0xbec40f86b90da6 0x296423285070a12 0x35bc3c242fb86ea 0x26446bf83890786) (w 0x2184451804105f6 0xa44db891f11be 0x97c0b2897306ea 0x14f40cf8c9685f7))) (q (q (w 0x14245a98d7303fa 0x2144c882730a0e 0xdd40b282fb120a 0x18845c9820b04be) (w 0x25cc48f89b70c46 0xd1c2d089b1136a 0x47c0148e530c0e 0x38c459842fb8686)) (q (w 0x125c30a855d0416 0x47c72986071726 0xbec30a834712ea 0x82c1c48c16877f) (w 0x1043038b931afe 0x24841a389750846 0xefc4c983430b42 0x1e2408f82fb0c2a)))) (q (q (q (w 0x2e4c4c243bf8f96 0x25d41df886b06ea 0x181c72983470c2a 0xc7217dc11f05f6) (w 0x47c01482fb066e 0xa2a17dc77b023f 0x249c17d841f010a 0x26f41a8859f0b42)) (q (w 0x6a408f428b807a 0x1684166891e823f 0xe1a17dc28b1d32 0xa2c74c85a10c2a) (w 0xa2c17d89048517 0x18544ce411f823e 0x3cc255428b933e 0x1bac08f869e85f7))) (q (q (w 0x95608f8254863b 0xa2a19bc6c306c1 0x12ec13c827309fe 0xcdc48f8cc909a2) (w 0x26d474c82550416 0x82e26a8615063a 0x82e105811f0d45 0xf62139c2c30845)) (q (w 0xa2e13f827980a6 0xb0c60c431d8416 0x82c21186c3063a 0xc76375869e8417) (w 0x25f219bc20b0695 0xd1e4b689970faa 0xd2e01482711385 0xf408f831d1385))))) (q (q (q (q (w 0x13fc1db43518416 0x1c0419d43619d02 0xd0c08f86111572 0xad401e820b12aa) (w 0x3324268812e823f 0x207c35c811f124e 0x262c19b8343136e 0x47e01e820b04aa)) (q (w 0x47c097c3610ca9 0x1a9c2ed82551316 0xcdc01e89b706a2 0x11dc097411f8416) (w 0x26dc4de85db0d4e 0x102c2808256825f 0x2f1423f81f303ee 0x1f2c3ec87a1144a))) (q (q (w 0x22cc63083750f86 0x5942ae88ef10e2 0x5c44bd42558502 0xee212ac9b704aa) (w 0x26f412a893f0b56 0x6a44864257823e 0x24fc12b897b0cc6 0x47c2ec855d04aa)) (q (w 0x42418e89b7137a 0x4bc1a589c3134a 0x35c4ed412f88ee 0x2e844c540d981b2) (w 0x24fa097c6eb025e 0x270c4db89bd1e72 0xa047404255825e 0x25ea097c255025e)))) (q (q (q (w 0x26644d78451040e 0x3184263898a84ab 0x33244de852912f6 0x207c3fd86b904aa) (w 0x9564db812f137a 0x95612a84bf01f5 0x249c2ec8b571379 0x26dc4de811f04aa)) (q (w 0x4be097882113fe 0x19a212ac7c700b5 0x31c479042578de2 0x74436b43378772) (w 0x2f2c4be41d184fe 0xa3e14783068677 0x2bf424280990df1 0x10241b783ee860f))) (q (q (w 0x59c4ec878d060e 0x1b1c365851d0c42 0x2064528881f0f3a 0xc1e27485e90d56) (w 0xd0e2bf88190ef2 0x76c2f48e0f0d55 0xd460ed89a28697 0xd8609887510a66)) (q (w 0xb7e19b805b05be 0xede2f98afb1ed9 0x6dc31783290a59 0xb7e16f8386836f) (w 0x13fc6b8828102c9 0xcdc02d899f1376 0xd0c1a543b985ae 0x217446d889f0bd2)))))) (q (q (q (q (q (w 0x186c3dc8e0f1336 0xd0e16b861505ce 0x1c54280811b09bd 0x10c3c987950e3e) (w 0x19a42f585ed085e 0x53c1378b57036e 0x23ac49289a3135a 0x27fc1a5886d115e)) (q (w 0x20bc3fd8a690f5e 0xd0c363882d1056 0x16c16b82df0772 0x1b2216fc3bd066e) (w 0xb7a1a1c6c7051e 0xf243b242df8c8e 0xee62b08b4c8697 0xefe34c8a4b0cd5))) (q (q (w 0x16c052854707e1 0x2962878029066e 0x21d441a855f0d29 0x86c77143c18f62) (w 0xf0439e875b0252 0x1a4033804b0eda 0xf063d88a6914e6 0xf0405a856f0531)) (q (w 0x29a453987610f62 0x230a1e0c2f909fe 0x11944698ce10566 0xace16588b70782) (w 0x22ec34182ad1185 0x16c17c82990342 0x2ac406943c188ee 0xb0445d40d39a7a)))) (q (q (q (w 0x2e445b8a6901a6 0xacc473805b0782 0x11dc3b084ff11ae 0x1ec2069ca69173e) (w 0xf062ad82b389c2 0x239c160843b1175 0x34e06988cf058a 0x238a1e4c03d11dd)) (q (w 0x34e53480d313ca 0x29a416189e50845 0xf5669e84868797 0x33541ea825100b5) (w 0xf5653482f908ee 0x3c7a1ecc43b0795 0xf6414984870782 0xf2c1cd8251155a))) (q (q (w 0x1db41928ea303de 0x29a457f89e30bae 0xf6441e8c2e8783 0x30f406983c109b6) (w 0xb045568145082e 0x7bc1e5839b07aa 0x175c3b683251d46 0xf065348aff13c6)) (q (w 0x16c2ad82b312fd 0xf5412883c11302 0x2ab40f783cb0736 0xc9457f85d71d46) (w 0x9463b68a6913c6 0x26f2159c06d0251 0x2dec35143c1989e 0x16c2ad84c70916))))) (q (q (q (q (w 0xa40528a85135e 0x11ac61043cb84a2 0x2943198bf5088a 0xcdc11781970b42) (w 0xa41e583c10052 0x262a052c25114d2 0xbe401e89a519aa 0x296052825114d2)) (q (w 0x29cc2f4843b1379 0x2941288a69066e 0x21a44ed4197807a 0x1a6c52f422f9156) (w 0x9d41cd42518962 0x26e21e0ca6914e6 0xf040cb8a730bd2 0x321475143c194d2))) (q (q (w 0xf0616283c08797 0x3a8c55682b30435 0x2d43d8812902ce 0x1abc539876d08f6) (w 0x13fc534809105f2 0x1ccc3ae80bf03f6 0x87c37e871b0e7e 0x84069876d060a)) (q (w 0x1abc0a58a73082e 0xbe414c8a6905f2 0x29cc1cd85b70ec2 0x20fc657409194d2) (w 0x24416580af1156 0x840cb80d30f62 0x1abc0a58a73082e 0x1d8417c829914d2)))) (q (q (q (w 0x1ccc18286fc8123 0x1abc539841701a6 0x26c6438a6905f2 0x52c010809108f6) (w 0xbe414c8a690d5e 0x59c1e540918ec2 0x7ec04f812900da 0x1bf439f876d1632)) (q (w 0x34c011871b0eba 0x88c17c86af082e 0x13840488a6914e6 0x62c0a2856f0f62) (w 0x1db41928ea3155a 0x29cc17c86af0122 0x65c31b406d94d2 0x352036c3c100da))) (q (q (w 0x83440f409187fe 0x1bac4e189e30137 0x28dc19b409f8ab6 0x26f205ac4c7015f) (w 0x24fc04d80b5071a 0x156c2f48999013e 0xcdc2d080fb135e 0x270c1e680b5137a)) (q (w 0x131c3518ba10dd6 0x262c37581388137 0x359204fc09b00b6 0x243205ac4ff0bd2) (w 0x1bdc516893f010e 0x4bc04f80b51386 0x16c08489a5137a 0x26bc4bd809b1316)))))))) (q (q (q (q (q (q (w 0x1a8204dc3371a7a 0x12ec05789bd013e 0xec04dc09b1332 0x1a0c3de403b866e) (w 0xec48683370136 0x124201dc337040e 0x131c248409b86f6 0x2be3758488813f)) (q (w 0x40a05ac22913f9 0x230a05fc8cb098e 0xb0445f827f056a 0x40e1bd848a81a7) (w 0x186c045808d04ad 0x40e081823a8213 0x4a613f82c5117d 0x4a609482b91185))) (q (q (w 0x333459486410db9 0xc7209cc6e7025f 0x22ec09488e70b42 0x1fe4335414581a6) (w 0x23426885e9017e 0x1a8c0a288eb0116 0x22ec0d788e30b42 0x22e09488e701a6)) (q (w 0x23aa046c1db11c5 0x239a05fc8e303b6 0x23ba0a2c1291516 0xf437586ef017e) (w 0x12c027808b17aa 0x19c034804d00d6 0x2fe0a2812911ce 0x23bc21c86791195)))) (q (q (q (w 0x34c45d803d0dd6 0x1ac025804f17aa 0x234c0338069009a 0x235c05f81a711c6) (w 0x4a4473808b00b6 0x22c0848bd4828b 0x134035804b009e 0x2fc469806700d2)) (q (w 0x4a447381a711c6 0x2fe09488e70792 0x2fc46b87ab0289 0x239a05fc12911ce) (w 0x232084c129007a 0x22ec08488ef1a7a 0x2f5409488e701a6 0x1ac025804f0116))) (q (q (w 0x23ac0338069009a 0x377434e404b817e 0x163413d404d8076 0xd0c12f84a0809f) (w 0x254a034c7bf00cf 0xecc41c406b968e 0x265a045c58f0ca6 0x100441c408d8bfa)) (q (w 0x252415b8900817f 0x69c4d040d389fe 0x156c64f4109933e 0x11b40198031006a) (w 0x1a5c04781299136 0xb0443f41458afa 0x59e24b85ac8297 0x128c299803d0075))))) (q (q (q (q (w 0x1f5c396803108da 0x22ac01a80331532 0x2dec5c44031828a 0x59c44980311136) (w 0x1f443eb8a850e5a 0x514455855b1532 0xc62be8033006a 0x16a0a2c1db115d)) (q (w 0x1bac12a41fb8806 0x7ec4538145041b 0xa445980310afa 0xcc01a817a8063) (w 0x4a401880339156 0x76c37588ae8063 0xf445986ef114e 0xaec43d41298066))) (q (q (w 0xc444b80331702 0x9fc44341458252 0x516441887f028a 0x5ee5338c171125) (w 0xd40a28a65111e 0x225c0198129005e 0x3dd43eb87890062 0xbc01a817a828b)) (q (w 0xc444b80330252 0xc444b8a65111e 0x1f5c3c480330252 0x156c0a2814b1eea) (w 0xc4664889e8063 0x214166887a8067 0xcc43f86a30b3e 0xc444f86ef0976)))) (q (q (q (w 0xfc2094cb810067 0xce018889f0066 0xcc0a2c2cd10fd 0x59a019c12910f6) (w 0xdd41e187831576 0x225c449802f006a 0x33240a2402f8066 0xbc018889f098e)) (q (w 0xd613f80488067 0x28c43f82c11106 0xef40178031113e 0x223a017c03310f6) (w 0xc444f802f0c8e 0xea426084a4805f 0xb1413f88828063 0x221a019c02f1156))) (q (q (w 0xbc45580330572 0x1334065809a805f 0x2d1418340338dae 0x1aac40c8a510ef2) (w 0x13fc23385e90afe 0x33204dc04b005e 0x218c4a840cd8b46 0x4a64e089651356)) (q (w 0x33ca0a2c2b11239 0x139c2fa87ad1046 0xe541db83ef0afe 0xbc2ad853309fe) (w 0x6143d3414b8096 0x1e440a58abd189a 0x2e8c28e82ab0dfe 0xe5c29984ff0d96)))))) (q (q (q (q (q (w 0x1c4a0a5c04b005e 0x12c38a41678096 0x616025871682f7 0x1ba0fdc04b0e35) (w 0x1c62037c02f0096 0x1bfa10dc02f0096 0x1c7a10fc02f0096 0x1c8a111c04b005e)) (q (w 0x276212ac02f0096 0x1bca12bc02f0096 0xbc37d427b805e 0xbc0258be68563) (w 0x2601780088567 0x205215dc02f0df1 0xfaa165c04b005e 0x47217cc02f0096))) (q (q (w 0x330208ec02f0096 0x2f6a182c02f0096 0x3a7a183c02f0096 0x14fa19bc04b005e) (w 0xcc21a1c04b005e 0xbc0ff43318096 0x12c0f141ff8096 0xbc025846e83c7)) (q (w 0x80e0258202871b 0x16d21cac04b0bdd 0x12c6f443b7805e 0xbc02581328783) (w 0x12c017810e8267 0xbc0258004821f 0x12c017835e800b 0x73e02581ce86bf)))) (q (q (q (w 0xf26017804b086d 0x56017804b0029 0xf2e025802f0c15 0xd76025802f06b9) (w 0xf56017804b0a99 0x906017804b0481 0xf66017804b198d 0x3621c0c04b0701)) (q (w 0x8d206cc02f0096 0x8ba017c02f0096 0x1c0c0a7404b8096 0x26b404682e71b4a) (w 0x14cc1b0899e811b 0x88c0b3414f8262 0x8d60a78b7c845f 0x15120f1c85903c5))) (q (q (w 0x11b449943618eea 0x3cec3f843dd9262 0x179c2f2816687d7 0x1ee03d89b287df) (w 0x1ea200c39b0d55 0x8fc169407b823e 0x186c4ff8a0f0cce 0x9141f58f04847f)) (q (w 0x8fc4178c5d028e 0x2a3a11fc5630c36 0x41f642458c36 0x86420584dd02f6) (w 0x635686ab029a 0xa840c781dd037d 0x1fec4ff82d30cce 0x844000881f1042))))) (q (q (q (q (w 0x1e4412b861b0f9a 0x5bc12a8753043e 0x2d14234823f048a 0x10d43e64001951a) (w 0x20ac3fd87db0b02 0x186c75686c7105a 0x600081dd8ac6 0x24fa06fc0df04f5)) (q (w 0xd0424642199ad6 0x71e0e38634847f 0x91616c81ef0ba5 0x32c29586b71c05) (w 0x7d40f9835c8543 0x604073810c85a7 0x9543a981be81cf 0x6061b480d4821b))) (q (q (w 0x33244cf8d4b1335 0x29644c64341946e 0x1b221a0c3410976 0x34f44cf435d9b4e) (w 0x25ba1a0c34107d7 0x1d3a1a0c341040e 0xc7433c86a100ba 0x24cc1a089a30dd6)) (q (w 0xd444cd405d8586 0x13545168cc90dd6 0x34f44cf803d0076 0x76c664899a8683) (w 0xec26a83519346 0x240469e899f007a 0x240426a8a5b00ba 0x2e844bf405d80ba)))) (q (w 0xc0c0bd43ed80ba 0x1bac1a8803a8607 0x25fc4cf803d098e 0x25fc21d83ed00ba) (w 0xd444cf405d80ba 0xec5d086ef0dd6 0x1a8c03d098e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,38388007003780588252258407),(2,465523227511552005697920345700783280603160),(4,1823994135250616324),(5,139101912670389),(6,229256563744853),(7,1085496718316462281),(8,13825851550),(9,140204713017525),(10,63478344428853673424253514696039317508),(11,119857237680279),(12,981891933634003099),(13,1121524964774281385),(14,136903023509662),(15,145138219417609),(19,1085478024403820697),(20,2089179),(21,138550680158332),(22,121510263562434),(23,1783477685348655150),(24,127008023060633),(25,117111478722713),(26,9187437925391297478809),(27,1117009269243183173),(28,72846340961481333786484887),(29,17047691390),(30,2089209),(31,1643068319514160961698552676130850),(33,1513254010252525640),(35,13423018121),(36,75263491484806059574755481),(37,614054530138126393590352691218),(38,628949711471168440362819985480),(39,594283460735034201022976565384),(41,136905305038960),(42,15906611389),(43,116558433779765),(44,111227816989079286699622452),(45,136904634491092),(46,1121516165324832858),(48,1630372891680661578),(50,13691617436),(51,115461603215632674245828718),(52,5050849893725863704764578668593205),(53,623982232805936190179303374902),(54,229256563482677),(55,222656339492894),(56,1720444884228071483),(57,1657386792527847503),(58,1860056470931521615),(59,117111008960661),(60,572007186294161470),(61,1080992561953177711),(62,75264155491030419136331912),(64,71032915284523648158105762),(65,16107577515),(66,1121528263040630937),(67,3800412130237370245145),(68,1297054836638056472),(69,41875550234860218049444742181177360584),(70,5152356033651359780395187795124348),(71,136355080093915),(72,129207314768059),(73,995399983804268701),(74,208915598581789),(77,38388006967741344731799556),(78,846835010684043062270151082008),(79,136903493451924),(80,15532527819528014561299),(81,1121523315103834265),(82,15385706070337602936885),(83,140754468823221),(84,7010605014608973611157),(85,13020446875),(87,139104932946108),(90,139103053521067),(93,12544200348022960726045),(94,10182836931263069331474),(95,76171182144862937153110215),(96,873797844385079445),(97,959373384130699413),(98,127007083389097),(99,905323042246467737),(102,1058472919515340958),(103,878300893853974677),(104,572019282264178729),(105,8043600154840819015765),(106,1589435),(108,215425143324316055107249823748),(111,117571245988247781886844932),(114,837769594638639217),(115,65289152325561135817457800),(116,873798943896707223),(117,127008023060630),(118,855784545655709849),(119,1153060609002766549),(121,968380584794800279),(122,972895730837864601),(123,231453775061077),(124,963886880704323638),(125,136905305546952),(126,1860056470931546191),(128,115763834675040477097328738),(129,990910679573143735),(130,1657386792662163497),(131,4612194979067458134084),(132,1139530560546144346),(133,1711436585125650469),(134,23576045938032805247467550),(135,15385147566256697024516),(136,72846340826355751571497113),(137,631414709925937440259013025928),(138,131953677172788),(140,16712081621),(142,71952436469305585431718447393812955140),(143,136905305702511),(148,628948501844129330158283505746),(150,986394981894955163),(151,140754603090107),(152,9372081028507381710934),(153,351306061917151256),(154,986394983572717723),(155,14020480361403232649300),(156,17114734779),(157,13578415989046484197455),(159,119861129420883),(161,15385634022645479022690),(162,126456052383846),(163,1720444884227596335),(164,14021056788617881100317),(165,7748194943147648890649420797460484),(167,628949711139082004442771349599),(170,338961119039781621745892066631557757812791),(171,108208011521562439939194918),(172,1080992565509857332),(173,1153040265822584984),(175,118761551593629),(176,1058467421688979645),(178,16711630906),(179,1747438439814627332),(184,16980582601),(185,1711436583985127483),(187,138549740634236),(188,9445818464107142906029),(189,1769956437951479812),(190,1071983718397567145),(191,140754468831419),(192,111063963566267),(193,990910679237238937),(194,1783467236833591300),(196,109963243364424),(198,8486258948471169884213),(201,102266125508775),(202,1085498367852109997),(203,1878137942200246325),(205,54406347864620273301405737),(210,10773132750418941878306),(211,16980582641),(212,16980582553),(214,210015244632123),(215,16712081639),(216,1144013265626914868),(218,1612349146650714147),(219,69825900961833),(220,16712081624),(221,38387564232380471254048809),(223,10846928735012546469922),(224,1324112719359836199),(225,69827109306427),(227,8560329699376321863843),(228,107603769972684008659157118),(230,17114734823),(231,1747458785141817348),(232,1044962120633327784),(233,116560514154548),(234,4686036004055584063548),(235,1085498917742534847),(237,69827377897575),(238,4685981960860928368719),(239,1071983718196125861),(240,129207314514079),(241,4421872336882020078458411531542601),(242,5152271845870006302106468158898228),(243,1139541013624758459),(253,1823999633479925764),(254,563009331613106212),(255,382843905034723349),(256,8818115693111492984892),(257,23576045938027306682605586),(259,16711753897),(260,1153060608666935469),(261,1121528264315101295),(262,139104932905179),(263,24361320530),(264,13355938164705535516714),(268,14094456488886111289396),(269,220457316237342),(271,224855362748446),(273,213860246470686),(274,127008023158985),(275,136904701550761),(277,130857655943341),(279,23576857594774246886965252),(280,115461787854225590344188007),(281,127558852665547),(282,2832537684720750812509062719299493437494673481),(284,1080956279747117109),(285,1589431),(287,140201558532279),(288,14353287334229856444462),(289,12080971928),(290,94909384761408148390510651),(292,77380587593335381304148157),(293,1612345298024710191),(295,72544183216973534131503190),(296,140754602877141),(297,70126220897294129324114078),(298,217708537167902),(299,215509513912350),(300,140204712829101),(301,209464213725252),(302,66527702081604),(303,136903896236219),(304,139104932782293),(305,117660025798708),(306,17181958319),(307,76171182144862936817533125),(308,1603340848153141321),(309,563012082740985903),(312,139104932937947),(313,136905304703029),(314,17114734827),(315,77380144848943669944098985),(316,136905305276528),(317,1751936541212688388),(318,136904701567177),(322,136904768659609),(325,136905305268336),(327,8043744286521703522367),(328,107214867447988),(331,1711436583985127477),(333,139104127639708),(336,77682818958153849293316249),(337,11437553315291882373142),(338,544985588395778121),(339,119861130461267),(340,8781690619464139595927),(341,210015244476447),(344,1787965338231652356),(345,225330175238654026754770034692),(349,216060678782980),(350,481936843014291526),(351,9298240003518382465110),(355,1135006073419399292),(357,881445952768691939758376714258),(361,264946674236744958718098243588),(363,9372081028507381694548),(367,628949711471168430466410127528),(369,1071985916615409820),(370,127008023044279),(371,9372081028507380973679),(379,1080956278068961333),(380,562164749229097570219685738814962668101636),(381,7969961822627082723490),(385,14499703833674664738820),(386,1751970081485447198),(387,225328059175747842285173432324),(388,1135017065582338117),(389,1139540462862295221),(390,102767992727026588422127636),(391,139104932921560),(395,138551150198964),(396,14228742341),(397,136905037144277),(398,16980582632),(401,1414162722144378906),(407,1720444884227678255),(408,37480131907816965250711556),(410,1720444882482815007),(411,812122518572179546708199587848),(413,8043744303014377939028),(416,1121516165325332570),(417,3505286745255513014302),(419,623986465153501310516911063122),(420,1121514519010992287),(421,72542412185398129994743900),(422,38387453542908282603651134),(423,98966248038424),(424,1121516168278253658),(428,1540282755446251587),(429,572019282264277054),(430,572017632728301606),(431,31608786783903552322944493797692688067226759446546),(432,4340960587701981500187300352999479),(438,126455917781094),(440,70730646850549705421611080),(441,131953475919984),(444,1153054010053828780),(448,960749069052707266935260413956),(449,1071985917353828522),(450,563009331009085466),(451,136905305161840),(454,34155032438489284604035076),(455,12618144951404268740681),(456,128654941036650),(458,117279824591127130738745348),(459,572013783364026447),(460,28253503523),(461,15704498285),(462,12027736550504854511682),(463,116560447348820),(464,139650460467263),(466,1135009372893061174),(469,886434588078385701134881579060),(470,70124745031654246773407880),(473,963883583579685063),(474,117661972283475),(475,61151384105179070044943191091162890268),(476,27716632611),(477,574473699433001613256558190728),(479,544997684567212080),(480,188182603630526434778720468996),(482,17114734799),(484,2576101250941131395784070798860322),(485,567654465922341199449848743887566182514692),(486,136903896244424),(487,972882533544042632),(488,136903896244372),(489,187475121897525),(490,8600056146501387965317332626276356),(491,14094852773211485650975),(492,115457101651563058035015710),(493,131953610137712),(494,981902378591215668),(499,136905305260144),(501,1121516165324996698),(503,14315236411082597957636),(504,140754200354985),(505,1144014372990345268),(508,107603031841645752912257078),(512,208922913775708),(518,7343049350197241128486661276581930),(520,1531271707766693965),(524,8892375578158967365768),(526,60452489658759507408912446),(528,1607835650345312324),(532,990909029634605204),(537,128655075254378),(540,4685981958111075426377),(542,107603253436816251594113076),(543,8744747601617900372123),(544,8560262141533687939208),(547,14094393462680986837086),(548,572017631923200022),(549,4706088545755149215797724698714265),(550,628949711139082004442771947644),(553,954873082366435352),(555,1153061706232447158),(558,109961364316232),(561,1080978823360118984),(568,1540282755445858323),(569,77380587588830131939393716),(570,544985588395810893),(572,1139539913106489500),(579,119858042454069),(580,140754468823228),(588,59380205240388),(589,129758144356522),(592,1720477324451766382),(595,1135043461243666541),(598,98966248038452),(603,968391031027835033),(609,136905372786901),(619,136902687924377),(623,12765570287955625025562),(631,1117002666804420677),(638,140204713009335),(645,128655410798698),(651,9187528014422650347573),(653,544982289659535380),(654,210015244501039),(655,441403346722111556),(668,65289853445952774123733128),(674,572007186294095894),(676,4612172461069388439637),(677,210015244656687),(679,9445705859820995256514),(681,139102516355220),(683,139102516584601),(684,138550679928873),(690,1612349146651091011),(691,15237506057474258165830),(692,231454378991683),(696,11363685279701645303828),(705,210015244443679),(712,127008090284213),(714,8892402627246200119465),(716,107603253337730461379420212),(735,12617996332616565383199),(750,1657386792662163501),(760,15503909065),(763,66527702081572),(765,140203773485214),(768,12215287960),(769,16980517045),(772,132507192058014),(782,132507192090782),(783,15533275520426828382293),(787,1612347497383387183),(788,1720444884026253351),(796,227808473316505531944775532570),(799,136905372786841),(801,1085496718316200105),(806,76171514195236522594467967),(811,1080995317913796767),(812,75263639117312591165358229),(813,129207314636959),(814,75264155626139508274430105),(817,32644613074284487991795737),(822,563016479982395465),(826,116560313131092),(829,118761551274132),(830,68727597834299),(831,127008090284227),(832,119858848399450),(833,136904701305001),(834,544997684500144201),(836,76776087821537072431087708),(837,72846562344937562890952873),(838,563009333156814868),(839,128658296479826),(845,1153061706836664471),(846,9298240003517442941000),(857,98966247497780),(860,3449189),(870,1720444884026581023),(875,1589429),(876,14130629349410131820618),(884,9482747978302466097320),(891,1153060609539793077),(898,196271349284926),(900,3547457),(901,4612194985665668808784),(902,115461271264304743219978312),(903,1071985918763294925),(904,3252489),(910,3615944689500274851893),(914,28454961234),(915,28253634642),(916,841850007206675450817648435240),(917,126454038577205),(919,3219733),(920,3252501),(922,3252503),(923,8486258948471169884200),(924,9371999958213174616116),(925,3219739),(929,109963310071862),(932,3219749),(933,3252517),(934,100067638968372),(937,3252519),(940,981886981871714367),(945,3449141),(946,1711499812279394396),(947,3383607),(948,3449143),(949,3383611),(950,3416379),(952,1153061709319905463),(953,1071985918628880554),(955,3984938119419493163028),(956,3383643),(957,16980582613),(958,119858847760425),(959,3252551),(960,981884785600430170),(963,3481929),(965,100067639099544),(966,3219787),(967,117659019165751),(973,1657386792527724585),(974,3449173),(978,119858981978153),(980,3449175),(983,3416411),(984,27985199186),(985,3219805),(986,981901280421765192),(987,8855491096657825472564),(994,1153060609002922204),(1002,4612194975768520573001),(1004,3383659),(1005,3416427),(1007,3481963),(1011,8117526770766685905051),(1018,495455339551440964),(1021,3449191),(1038,136904701575369),(1043,486442641933377604),(1044,136904701550793),(1052,9298240007917838893258),(1053,1531278304836354068),(1063,76171182144862936817508547),(1069,12215189656),(1077,195720318378052),(1079,1720477324451766366),(1081,16980582615),(1083,126457461932231),(1086,116560447602772),(1088,112162871017627),(1092,210015244501051),(1100,1116991672023973949),(1102,12080971897),(1106,126458199302230),(1108,27985240146),(1110,25300885586),(1112,1531273906789957709),(1114,25703497810),(1120,572017632728244265),(1130,1878060424416108612),(1142,195720317820963),(1252,12215189625),(1256,972895730301067417),(1257,1071986469458452675),(1259,15705358435),(1262,441400597741617174),(1264,107603253337730456816025698),(1265,208915598770229),(1266,208915598811189),(1267,1720444884026351671),(1269,132507057873052),(1272,2941049),(1274,140204713017564),(1278,16980353196),(1279,3481969),(1282,441402796966182932),(1284,3481957),(1285,1153058409979699437),(1287,3481959),(1288,103366240018453),(1291,140754468577483),(1298,1630365194897940522),(1301,486442641933377609),(1302,17181909145),(1304,195720318345252),(1307,136905372663977),(1309,186923084324869),(1310,1540287703517159503),(1313,4464575988282216226838),(1316,563012082741166139),(1319,544986138151632969),(1320,3383679),(1321,207266465562683),(1322,3416405),(1324,4612194975768654815305),(1325,16980582616),(1328,1121526613773295805),(1332,3416445),(1333,963886879764799528),(1334,208915598639163),(1338,1603350194404778020),(1339,210015244378174),(1340,136903694819497),(1341,6936790977129120153673),(1346,3416421),(1348,9150409311109021220904),(1349,17181909207),(1350,3137657),(1351,69827109437502),(1352,1071984270166909129),(1355,117659825143894),(1356,196819494158374),(1357,196819964190790),(1358,572017629775437850),(1360,204805),(1362,117659959361622),(1364,12766061180315008385050),(1365,208915598811228),(1368,208915598811195),(1370,13208364211565834723401),(1373,3383639),(1380,186931338715141),(1384,69827109306430),(1385,3407993),(1386,1612358492768493638),(1387,116556353429509),(1388,544982289659494420),(1391,968391031161823382),(1392,13135613054937746448420),(1395,486447589735702601),(1400,1607835650211070020),(1401,3984960641266122113097),(1402,3121273),(1406,563012082405703748),(1407,208915598639157),(1408,208915598762076),(1411,8855473066866287550488),(1413,1603340847549161545),(1415,4685981949314378358857),(1417,139104396083420),(1419,136905372655817),(1424,74962256307222364193259588),(1425,1035896640953155644),(1426,1531274456948449353),(1429,195720251088973),(1430,140754200436905),(1431,59380205240356),(1434,195720318378020),(1435,140754468692156),(1436,1044962120432017571),(1442,1720444884228071518),(1444,1531274456680013892),(1446,27716763730),(1449,1053944575775555645),(1450,1531274456545771593),(1451,1657386792662171689),(1452,6715159825669088124982),(1455,23891640325),(1459,23019143250),(1460,1414164371814653978),(1461,1612349146650828835),(1462,131957302050973),(1463,11585127268431583174682),(1471,136903963353284),(1473,1603340847884443689),(1476,136903896244420),(1477,4686036005156035477596),(1492,140203505017022),(1501,1612349146651091017),(1503,14429634631),(1505,544997684701659184),(1506,1630365194897940554),(1507,1540300897656692806),(1510,117657945423925),(1511,16712081609),(1512,14130669882906021371977),(1515,228706942173243),(1518,140754200207513),(1519,140754200436967),(1525,118761685704857),(1526,118211795673241),(1527,195720250826797),(1531,12175328524639866028107),(1533,12101424440460393652249),(1534,16980517051),(1536,1540282755446382614),(1537,116559507521589),(1538,1603340846676647972),(1541,136355146301539),(1542,1715918192775864340),(1546,1085498367583903945),(1549,128654940856372),(1551,15532572889063621042201),(1553,130306356609221),(1556,9150639029325103300719),(1560,8855473099851636269140),(1561,38388006868658304236109877),(1564,208915598368813),(1567,12027736550504854511635),(1568,990909029164490907),(1569,98966449619093),(1572,11584834533904907149331),(1573,136904701452441),(1578,12080971831),(1579,1531274456948449348),(1580,13624737989),(1584,1603343596932210761),(1588,1747441190875791432),(1589,70730646706404276883505207),(1590,117661368910023),(1592,139650258681908),(1598,441399498229973012),(1602,1342130966160039973),(1605,1720444883556851791),(1606,1121528812796190873),(1607,9187518980837935972488),(1612,9372081028507381432372),(1613,9372081028507381448758),(1614,1121517267924459716),(1619,1720444882751512631),(1621,25569280082),(1624,208915598770235),(1625,17114833134),(1626,8120975442),(1636,136904701575337),(1639,1144045709810909342),(1640,14647174186978827886626),(1641,1531292598890307604),(1642,1711436583985127484),(1643,13135613063733839470612),(1644,101561870416186148748034056),(1645,229254751756307),(1647,140203705983159),(1648,14429905049),(1652,139104932954332),(1653,16712081640),(1656,1720444882751512638),(1660,213307940339721),(1661,1540300897656692758),(1664,1711436583984922653),(1666,4686036005156035461182),(1667,1085498367583641769),(1669,14093884491596361850967),(1670,25502392365),(1671,1153058409979510953),(1672,140204712829116),(1674,1148547113099509926),(1679,990910679572979865),(1680,8121049170),(1681,1720444884026613847),(1682,572011034853433406),(1687,1711436585126027349),(1689,1711436585126027341),(1690,195721459228708),(1691,13208440770560141221967),(1694,16712081577),(1696,8855513644349823500479),(1702,195720318345284),(1705,102265051635863),(1709,860289795624386711),(1710,100066832859189),(1711,12215189557),(1712,563009333626634322),(1714,3984960641266256355401),(1718,70730646913600100204798038),(1720,572025878461775931),(1721,572025879401316411),(1725,4685968444563615531070),(1727,16711868614),(1728,8560329681232299581576),(1730,572025879535648827),(1744,1153060608600146101),(1746,9298122893429356421191),(1748,14832804012),(1753,1139541563380416668),(1758,1607854893543809086),(1759,117659019452502),(1760,117659824758870),(1763,990910679572709445),(1767,8781713157804248031390),(1769,8855473100951147896918),(1771,1148518520964989081),(1772,128653061988458),(1774,136903493492905),(1775,17114833086),(1776,136903627808966),(1778,9408915964910835785879),(1779,117109532336276),(1786,1148518521434792089),(1787,1153061706769293465),(1791,139102516691127),(1793,846776247359185044),(1795,12544767872495180750916),(1804,16644489396),(1807,8855473093253559672903),(1809,1135007173736464508),(1816,1080981572541087827),(1824,1144050657008746559),(1830,139650191573113),(1832,16644489368),(1835,14094393464882962882622),(1838,115461787800176897257627742),(1839,9372081032906099441784),(1841,1711499815500619836),(1845,139650057355385),(1848,16644489269),(1852,1053963273782206651),(1855,572015983461023806),(1859,138550545711145),(1860,138550546071676),(1862,136351522816120),(1868,1080992568865448047),(1872,66527702114372),(1875,1071983718196240553),(1885,846776246755106969),(1889,12618036868861838139465),(1890,1062978718233223341),(1894,1053944575909773375),(1902,8634112146777865838632),(1905,11585118260682169860122),(1908,486442641664942148),(1913,544982289659494429),(1914,136351657033848),(1919,1035930177400258623),(1922,13577366650333441122352),(1925,120960574726297),(1926,900822188578897983),(1928,102266662002749),(1933,116560312827945),(1937,100067639099444),(1938,8855256909480088035387),(1939,14094267337698205089876),(1940,76171182108804999719936124),(1944,70730646904592900950057044),(1950,1035927978377003071),(1959,109963377967176),(1960,121510263587013),(1963,1153054010523705545),(1982,1139540462862434485)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475704 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xec4d181db07d5 0x6bc4cd43eb807a 0x323c06943ed87d6 0xf545048c050332) (w 0xa9c4b78047161e 0x332425d84d1131a 0x142428388590682 0xfac4cd803b12fe)) (q (w 0x17a41a8805d007a 0x1764d183ed133e 0x34e4c6861b03c5 0x25fc01e84bb0076) (w 0x17408486a706a2 0x78e2d5896f0d2e 0x266c0f18a5b00b9 0xec069896e83c7))) (q (q (w 0xf418784d10976 0xd444bf899b03c6 0x1a5c02e81090d4e 0x168418e805c81a7) (w 0xa2403e405d81a6 0x34e068899c80fb 0x1ab2084c62104ad 0x17a44b782a7181a)) (q (w 0x1bbc4cf82df010a 0x25fc4d1805d145a 0x24cc02e848683c7 0x9fc18b430f8502) (w 0x6a41668900862f 0xc3c18b805d1236 0xc5e02e891b0f4a 0x246a0ddc6230375)))) (q (q (q (w 0x34a18ec05d059a 0x246c16f8759015e 0xc5c187803b00ba 0x28440f140d38cbe) (w 0x1bac4d182f503fa 0xdd418e8901145a 0x25fc34080d312de 0xc5c187816500ba)) (q (w 0x266c625803481a7 0x2bc4d181db0d02 0x246c3ac80d1133a 0xc5c187803b00ba) (w 0x76c18e890083b7 0x268c057899c83b7 0x2be18b85e90bb2 0x2be05781db01a5))) (q (q (w 0x28b402e827f0f01 0x1df4057899f0dde 0xf402ec05d1236 0x34e2d48110815f) (w 0x4461bf845507c5 0x76e0f4822d03d5 0x76c0e280e90a71 0x444032844106f6)) (q (w 0x11641f040e9808a 0x1cd412a4111874e 0x76e0568dc6838b 0x78e38783f709e1) (w 0xe1440f84e30e4d 0xabc49241e99962 0x8b64a9865d127a 0x388c02485a51e51))))) (q (q (q (q (w 0x8b4142803d1386 0xabe143864c845b 0x8b6744827f0459 0x1f42187c5d70635) (w 0x2345dd8b890286 0x25e44e18085132e 0xa142d382e709ae 0x28c4d6855b007a)) (q (w 0xc3c3fa408d845a 0x3ec5c48da506d6 0x26b401e82e7077a 0xf4403b8e888287) (w 0x1a746ee8b8906f6 0x1de01e89c30286 0xf40a1c0fb0899 0xef4026422d80ee))) (q (q (w 0x8b601e822d009b 0x1a7426583890949 0x31a2187c03d1386 0x2d5c33482230bd6) (w 0x20bc3f98c8b0556 0x9bc1738a0f0ff6 0x270c4d681b71376 0x159406c844884df)) (q (w 0x6d418789971a6e 0x242c436826f1536 0x1742ad82e7011a 0x270c4d68077036e) (w 0x6d61168925007a 0xf40da83bd0285 0x1de2638cc900ee 0x46403b808d02ed)))) (q (q (q (w 0x156c502805c80ef 0x1dc4c489ad00b6 0x22d4118408d807a 0x17423389ad0ab6) (w 0x1dc4c4803d00b6 0x1ba43514143946e 0x24920bbc1d90d42 0x24920a1c1770286)) (q (w 0x13540a185591992 0x50e13f802b8056 0x3a1a0bbc68300b5 0xac0bb89250286) (w 0x1f404641b580ee 0x50c49e82c70172 0xac184890b008e 0x212046c0771312))) (q (q (w 0x236744808d191a 0x26ec34182351359 0x174233802b1386 0x265c744803d036a) (w 0x25e403b8989011a 0xac13f8e891a7a 0x12040a084e88057 0x1ebc416879d0a02)) (q (w 0x81c015408d9056 0x50c16f8e888287 0x1de03b803d0056 0xae03b8bcf0055) (w 0x119c331407782e2 0x23dc4a189450aba 0x16620a1c94d1252 0x18020b8c9370e0a)))))) (q (q (q (q (q (w 0xac0d48281050e 0x6de3948914836b 0x180202bc1a900ad 0x1caa103c2930352) (w 0x263a116cd250ab6 0x8b44b688ff010e 0x6a4106805d027e 0x21e01e803b064a)) (q (w 0x81c043868305ed 0x5940d3887300ae 0x260a02bc03d0076 0x1f6c23384e500c2) (w 0x2a74416882b0e4e 0x1dec02b4087835a 0x15e0da802b00ee 0xa2a09fc27f129d))) (q (q (w 0xac0d38939034e 0x318447e420780ae 0x21f41fc82b7120a 0x12ec033882d0d72) (w 0x47c01d81a90d42 0xf437586f7034e 0x8ec494406784fe 0x54c27b83ff056e)) (q (w 0x9c459b8ce90536 0x6a447a86eb0a26 0x24d43418242841b 0x83402e874d0872) (w 0x6a403388731262 0x107202ec03d0076 0xec0b2832507e2 0x1bac37b803d12e6)))) (q (q (q (w 0x19c73f897080cf 0x1bdc13889730f6a 0xc94375805d125a 0x1dec01e803b02ca) (w 0x1dc0da8057040e 0x50409340578056 0x2e447d405d8132 0xaa42574067925a)) (q (w 0x12ba03bc23f0762 0x49e6f2809985ca 0x1de09380770db5 0x137a093c6e3025d) (w 0x8424241418ef2 0x2c5c16f4025804a 0x6a6268803d14f2 0xec64c818d04e5))) (q (q (w 0x1a9c23b81a9007a 0x2c5c2688a7904fa 0x6a653c82de831b 0x9454b85330135) (w 0x119c555881f0f3a 0x2bc029802589fe 0x2f3c26881a904be 0xec3538477031a)) (q (w 0x13440d48243007a 0xf43538477179e 0xea04dc4d114f2 0x29e40c6c16505ee) (w 0x26e01e84d10136 0x6a404d881d1931 0x1a9c23b803d09a2 0x307c4a3409b979e))))) (q (q (q (q (w 0x13fc14b82ad103e 0x23dc1938c328353 0x6a63a681a911fe 0x97c05782ad0285) (w 0x82c04d839b0942 0xec555881914a2 0x10f401e847707ce 0x26c555881f0d72)) (q (w 0x5920a1c47707ce 0x2bc12f801b1e4a 0x12ec0dc814309fe 0x50e01e803b08ee) (w 0x3c8c17b851719d5 0x16c12f801b02ca 0xec0a181a9015e 0x2ba00dc477007a))) (q (q (w 0x16c4eb83711456 0xec377863f1a1e 0xe6c04d8477007a 0x1a20a1c01b09aa) (w 0x50c04283e70416 0x26c23b803d0076 0x82c0b840698036 0x26c01e803b08ee)) (q (w 0x1ce4460890e8287 0x1bbc31f8d0f126a 0x1a449483f30286 0xf401d801b09aa) (w 0x343c1d589348037 0x1acc37784d50c7e 0xfcc364882d0ff6 0x1a601e803b1252)))) (q (q (q (w 0x784040829104a5 0x16c12f81c702f2 0x169c25d81a9015e 0xf401d8f230d42) (w 0x1bbc00d809b08ee 0x315200dc0690c22 0x1bbc00d84d51a1e 0xe341aa401b9252)) (q (w 0x188c29e81330e12 0x36146b98385104a 0x141c0b28f111962 0x2964587825f0a12) (w 0x21449881e508ca 0x26c496884101fe 0x17a401d892907e6 0xf423b801b07ce))) (q (q (w 0x16c0a7401b8c02 0x2944158cc910de 0xf401d8165031a 0x21426a86a708ee) (w 0x1a604d801b0c02 0x2944664814f1cb9 0x2bc4f280251032 0x1354042806904be)) (q (w 0xf401d83e70c02 0x6c04d86a708ee 0xbfc65586ae804b 0x2bc2ad846709fe) (w 0x18fc687805b028a 0x1bbc00d847709aa 0x2f7c02d401b804a 0x12ec0d480af00d3))))))) (q (q (q (q (q (q (w 0x94377801b0d42 0x6e23b803d0076 0xf401d86a7055d 0x9600d8a2d0dde) (w 0x1a7415f84ff14b1 0x940bb8cc9015e 0x28b43778053010a 0x11dc01e803b09aa)) (q (w 0x9600d809b0d4e 0x13fc05c83d30619 0x2bc5838c9908ce 0x11dc353817700fa) (w 0x11c00d803d0076 0x8e200dc09b004a 0x1f5449c40478faa 0x9402384ff08ce))) (q (q (w 0x2bc27f84670036 0x19c2f4868c808f 0x94057804712ea 0x97c32640478136) (w 0x11dc353801b008e 0x1a200dc03d0076 0x11e00d86ef08ee 0x17d466c83030f29)) (q (w 0x2fec6978cd50826 0x1e7c3ce8787103e 0x243c1ba804108fe 0x26c420892d11ea) (w 0x1bbc596865f004a 0x2bc27f84670036 0xa5c0574041808e 0x1a60d08ae080cf)))) (q (q (q (w 0x6dc03482c311f5 0x19c40f86b90f3a 0x1bbc59680250136 0x2bc27f84670036) (w 0x25c200dc041008e 0x2c405b89150596 0x114c1b7837706ea 0x207c35c879d08fe)) (q (w 0x119c23b8d2f0d1a 0x15b4393402589fe 0x13fc233879d08fe 0x52c4b64041815e) (w 0x11e233884d12e2 0x156c4528f3d19e1 0xbc4233804714f6 0x10440f882d19aa))) (q (q (w 0x11dc02d80af0076 0xf400d81af0136 0x16c0578b2d004a 0x1bbc5168477035e) (w 0x2a2c00d827f0136 0x10613c80258dde 0xf401d85e91b09 0x16840f1808a808f)) (q (w 0x11c308885b00cf 0x104012809b0d4e 0x11dc12f816500b6 0xe6c1058d84808f) (w 0xec12f8165008e 0x11e01e802508ee 0x36c3ce84531c0d 0xc9c3658545105a))))) (q (q (q (q (w 0x13fc1a3806b0a66 0xec02380af054e 0xf404d86a708ee 0xa041a540478082) (w 0xf4012803b0a66 0x1a605784ff0036 0x4c44a38cc90f1d 0xf401286a700d2)) (q (w 0x694602406989aa 0xd547a78747042a 0x1c2411182d9056a 0x4cc35c876b0772) (w 0x209429d853d0c46 0x36141c2881f1032 0x119417a8ab11ae6 0x67c117406b8bd2))) (q (q (w 0x1f60ea81fd0a7a 0xa4c04d806b0075 0x5941d08aa50036 0x1ae23b803d04be) (w 0x6ec284850700f9 0x17a41ba8a59161e 0x21144a183a51222 0xe84552846500d6)) (q (w 0x16c12f8cc902ca 0x11c07f84d500d2 0x11dc01e803b0082 0x6a020c09b0d4e) (w 0x1d92020c04104fe 0x13fc00d80250502 0x1a9c5aa869c808f 0x1ae27f8b2480d3)))) (q (q (q (w 0x1ac47d82cd1229 0x119c27f80691992 0x26c012803d0076 0x12ec023881f0f3a) (w 0x26c0128041010a 0x2bc2c8805a804b 0x11dc02084bb004a 0x8cc1d9401b8036)) (q (w 0x34f400d8c02804b 0xf400d86a705ae 0x4c46ee80fa8083 0x111c0cb882a808f) (w 0xf340a7828702ca 0x1a9c07d82ad1936 0x131c51b803d0076 0x1042638a790082))) (q (q (w 0xbdc143816480d3 0x357c01e803b00d2 0x10426381b900d2 0x1a61ba8ea08083) (w 0xbea035c04100ad 0xea42cd8b390cfe 0x6c02b407d8972 0x2f74042c9450103)) (q (w 0x26e14280848117 0x133c6ae8cc900d5 0x2bf44a9406b810a 0x124427d82a106d6) (w 0x253c4a5855b1a3e 0x26c26785a71992 0x22e04280cb0116 0x21404580330091)))))) (q (q (q (q (q (w 0x12403589288093 0x28dc3538c9a8093 0x21402b803d098e 0x6c113894480d7) (w 0x12442d806b00ae 0x2a64125810c8093 0xbdc487406b8ab6 0x120c77980bc810b)) (q (w 0x26e36f87708117 0x2bc4d082c51265 0x2c615c8948814b 0x2684058827f0149) (w 0x88c1ca40a5815e 0x17cc0bd40af865e 0x2e61cd8cb08163 0xcda06dcb6d0629))) (q (q (w 0xa72098c22319f2 0x86c3dd41338332 0x63c003840c8287 0xec4e04007837e) (w 0x52e0b28964828b 0x1620a7c6a700ad 0x20bc53489ff13c6 0x13da02ccd231056)) (q (w 0x333a048c50f0122 0x131c2a841718bf6 0xcfc19e801c82ef 0x14cc36c8cf0803b) (w 0x294156893107ba 0x122c27d817987ca 0xfec00e803b098e 0xc7c143804906ca)))) (q (q (q (w 0x7606a82810122 0xdec1be846302ed 0x131c68284fb0916 0x1fc0ba833f0076) (w 0x18440b885d703ae 0xac00e85d50ba6 0x354174831f050e 0xd9c6f0401d8ef6)) (q (w 0x741a481710baa 0x7614380d505d2 0x24624984cb0705 0x27a00ec2eb0039) (w 0x3546d98195109e 0x244247417180ca 0x24404981708123 0x106c2e84171803a))) (q (q (w 0x2440b88177884e 0xab40d881788123 0x175405f8adf0076 0xa0400b8c43007a) (w 0x8dc14d89eb05de 0x24c0bb80650b9e 0x74143804909f6 0x310c05440178122)) (q (w 0xd9424584cf019e 0x7414080d50baa 0x35200bc0170122 0x127200bc0170ee6) (w 0x36a2048c46d16ce 0x99a054c017040a 0xdec02b86a70232 0x5c2e580d506d2))))) (q (q (q (q (w 0xd8c0548b7e817f 0x57a054c0d5017e 0x274c1fa8065098e 0x35410280a90b9a) (w 0x24c21f4017802e 0xdec07d40a980be 0xf41568c98817f 0x27ac05f8181075e)) (q (w 0x35417780a90536 0x17242e38a610502 0x5c00e82870092 0xd9c25240bf896a) (w 0x12d405f80d51d8a 0x3541b28ec4817f 0xdf46d48c9c82e3 0x2fe06a80bf00ca))) (q (q (w 0x12d40af83631afd 0x19ea05fc0bf01aa 0x324300415f898e 0x57e140828702be) (w 0xab451b80a31931 0xa04143804918aa 0x33c3bd803d099e 0x57c067c2810147)) (q (w 0x5c4032417781aa 0x57c0bb809f06fa 0x57432c409f81aa 0x282a0afc4930916) (w 0x57c1be860f0cde 0xbbc11b805503ce 0x354140809f0b92 0x2a202ac017003a)))) (q (q (q (w 0x154176801d098e 0x131c051848e813f 0x33a04fc281013e 0x154176809f0126) (w 0xa3c68240a9803a 0xf41e8803b1716 0xa6c054802b09f6 0xa1c2eb809f0126)) (q (w 0x2fc00b8611003a 0x124200bc05505da 0xd9414084c70146 0x15417680170ba6) (w 0x27c0498c40813f 0xbb400b85d306ca 0x5e06a8055003a 0x7614382b50091))) (q (q (w 0x15626a836112f9 0x5c14082ad125d 0xa1c02480570036 0x6c25d8054802f) (w 0xf401d832700ae 0x33245ab891680ab 0x1b242ed882f13fe 0x5c4c1811f130a)) (q (w 0x6bc1438049064e 0xec12f80a500aa 0x15c01e82870092 0x27e11380938102) (w 0xa1c04f865d10b5 0x39e45c440a38126 0x2a604980170a1e 0x47c0298059049d)))))))) (q (q (q (q (q (q (q (w 0x130c01d80a9014a 0x28c01e80570126 0x14e3c58017013e 0x14c261882901f5) (w 0xa1c049809f0146 0x14c1cd805680a7 0x28dc16b4053802e 0x15c25d86a700b3)) (q (w 0x24e0298081007a 0xf451b804d01f5 0x24c0298261096a 0xec00d8f30809b) (w 0x5c143803d00ae 0x552049c04d00a6 0xf402b803b0736 0x5c4eb82870092))) (q (q (w 0x1b2204fc09300a6 0xec4eb8f3d0202 0xe6c0298287024e 0x69c0158093002e) (w 0x62c1e040a3813e 0x34342e18579029a 0x29a43ed836b0d5a 0x102c64e82ad0d72)) (q (w 0x20f427d882d1056 0x31ac68286c9069a 0x275c02483271182 0xa1c093803b009a) (w 0x24c00b839b00a6 0x28c04f81a70056 0xac00e8edc8057 0x27c093803b00a6)))) (q (q (q (w 0x326200ec04d002e 0x15c3bd80410502 0xae0298119007a 0xec1938d251ad9) (w 0x14c4eb82870092 0x97c052801d002e 0x28da00bc03d0056 0x294143804900aa)) (q (w 0x5e015801704be 0x14c00b803d05ad 0x5e040814f0056 0x1a9c01e80411931) (w 0x12200ec82900ae 0x1cdc015c2b504fe 0xec00e8829070e 0x193200ec057007a))) (q (q (w 0x1a9c15a804904fe 0x5c02b803d0076 0xd413f885a8083 0x5c0b28041010a) (w 0x7600e803d0076 0x29a403c8ab11c3d 0x2941928cf11056 0x131c00e8cc91bba)) (q (w 0x59402b803d0076 0x746ee83cd002e 0xf46648046806b 0xd426380570d4e) (w 0xe4c03c401d803a 0x131c0dc801c806b 0x6c0158916803b 0x245c78d801d00ae))))) (q (q (q (q (w 0xae02b801b003a 0x6c353803d00b1 0xd44b5404180ae 0x10425d84d112fa) (w 0xec02d8981014a 0xd602b801b007a 0x184403d80670675 0x13442f48d8503aa)) (q (w 0x6bc66489850976 0xc9417a802b006a 0x5c0b28697003a 0x6c353803d0076) (w 0x7c412a401780ae 0xb640c882b1060e 0xb4c2e0401b96de 0xa4052401d8b86))) (q (q (w 0xd60368bd68057 0x261a01dc21f0fd9 0x5c4ca89771aca 0x10600b8e50807b) (w 0x16a402284d30775 0x1262d4844a808f 0x163a026c46d1ac1 0x5c77a4025804a)) (q (w 0x15600b89aa80a7 0x24ea02bc0171211 0x5c4c34059802e 0x19e00b899480b7) (w 0x26fa040c01712ed 0x5c4dc4085802e 0x27e00b89508127 0x21a2051c0171365)))) (q (q (q (w 0x5c49140a9802e 0x33e00b8a88817f 0x397a06ac0171d19 0x5c59040fb802e) (w 0x46600b8e708203 0x390208fc0171131 0x5c0474127802e 0x53600b861e811f)) (q (w 0x13ba0a7c017094d 0x5c01b4155802e 0x55e00b8156806f 0x302a0afc0170d11) (w 0x5c0944165802e 0x12e00b804a8253 0x30a20b8c0171c31 0xb140424017802e))) (q (q (w 0x2efc56a4177927a 0x3c434c8811141e 0xdac1cd825c82f3 0x11423084d307c6) (w 0x27c455a408f811e 0x5e4498808f125a 0x5c40148e6b0e72 0xb4447a836d113a)) (q (w 0x2047c93702ee 0x23c73589390f6e 0x24dc0bb836d0052 0x24dc2b18cb48003) (w 0x338400083dd06da 0x616888f502e2 0x29432d861d1931 0x39ac0d68d231256)))))) (q (q (q (q (q (w 0x23d40008ce11262 0x23e308817105a2 0x24bc4058a6902e5 0x17c0a88de70d32) (w 0xa1c11d892b0032 0xa405285fb1bae 0x5dc16888f502e2 0x2a3404740198002)) (q (w 0x19f449c40198032 0x5dc13a8cdf1256 0x6600c81710002 0x274316862f0389) (w 0xe4c4048abb0ace 0x13d405240298d32 0x23e27880a480bf 0x28a04cc0f10131))) (q (q (w 0x39ac0a2409d9bb2 0x54621980a281e3 0x2a20b9c36d00a9 0xf6c049417995ae) (w 0x4462cd811082f7 0xf020c0cdbf00cd 0x2a8406c40238046 0x6365ac809e81b3)) (q (w 0x3a2077c6ed01dd 0x119c04640e9899a 0x63e30a819a811b 0x2920c8c3f70149) (w 0xff4052419587fe 0x66e28780a4832f 0x2920cfc5110149 0x145405241a18a26)))) (q (q (q (w 0x6a628c80a4834f 0x292095c12b0149 0x4d4052412d825a 0x29627980a4826b) (w 0x23a0d7c4db0809 0xc10141b18336 0xe2c2824b021a 0x4c431786290b0d)) (q (w 0x3be26480ee8263 0x10c420884750685 0x6d634c880b14aa 0x3352029c9c900a5) (w 0x1620dbc4671956 0x119c65a40198032 0x158c0158059125e 0x6ee14381708373))) (q (q (w 0x1b8404d84730371 0x24d40b880010376 0x5c2000c93700b2 0x600c800109fa) (w 0xbc24e835901bd 0x11b43a3874b0446 0xbe44e80588033 0x24aa06fc1cd0001)) (q (w 0x2ac40b881b9850e 0x202c53480df1272 0x1b44370893d0d32 0x72c0b841bf80b2) (w 0x5c46fa84ac838b 0x4402c858b038f 0x40df86510c9e 0x40e285928397))))) (q (q (q (q (w 0x16340e341c58396 0x19443278011038a 0xbc0008059037e 0x28c2ec8092805f) (w 0xb0468380be837f 0x1e620e2c0590232 0x45c05241418282 0x1b3c29b8222838f)) (q (w 0x4842dc81f502ce 0x72e16d82d90246 0x5c40a78603037d 0x1dbc41681ca839b) (w 0x16ec18386388397 0x15a4393856b0b7a 0x68418541d588ce 0x786291814e83af))) (q (q (w 0x67e0cf81a700c9 0xda20d3c60300b1 0x3d4411d81e3875e 0x7540e5407d80fa) (w 0x1af40a582f1064a 0x17842f1814517fa 0x53c04d86ed0342 0x73405180a90bae)) (q (w 0x72e0f0805b09f6 0x35ea0e6c5331d85 0x2c4a0eac467064a 0x53e0a785d70396) (w 0x1b9c1e2823f0da9 0x4d609a80a48397 0x377a0f0c4b90101 0x68404741e5847e)))) (q (q (q (w 0x4840a0847e83cf 0x14cc0ea41218a02 0x53e0a781be8283 0x19fa0dfc61b1785) (w 0x65c04741f1897a 0x8ac0cf808e832f 0x6741e44025804a 0x2fbc2e18061028e)) (q (w 0x199c5a289e70aea 0x1fc441587c30fbe 0x1ec45a687250932 0x38c070804a828f) (w 0x6761d884a481c3 0xe625280390951 0x8a026c04d00cd 0x15cc2bd85610442))) (q (q (w 0x71e0e38b6e833f 0x1962e6819100c9 0xd72084c6230211 0x6f6199862f037a) (w 0x15220fac1950b99 0x6442e9420389fe 0xdc2108268840b 0x53c051808100b6)) (q (w 0x29450b8880840f 0x1aec35f8237011e 0x6a43f384788417 0x16dc0a78af28353) (w 0x148c02d846709f6 0x162106c0810342 0x2d343e186031706 0x16c23385b7029e))))))) (q (q (q (q (q (q (w 0x2fc2b181a10a46 0x1814376846104ee 0x162106c20d13fa 0x1bb40bf42098412) (w 0x8220bfc9fd0c0a 0x27f430286ed0232 0x6bc03e80668413 0x13ec230845b040e)) (q (w 0x81e29185270342 0x6bc03e814100cd 0x1bb434386110c7a 0x148c02d85270342) (w 0x83402a89fd0c0a 0x594104817f0296 0x83402a82070b6e 0x9a203ec5b70412))) (q (q (w 0x166c040803715e2 0x119c106805500fa 0x13ec0d0852300b6 0x16fa03ec5b7029e) (w 0x2eec02a414182de 0x155c020416f802e 0xc942a2417f84fe 0x81e34d84a8835f)) (q (w 0x22247668d0b12c5 0x256a104c53319e2 0x8244c8899300e2 0x26f4192896280e3) (w 0x35e06b835e8413 0x10a2106cc430149 0x5c210ac08f1886 0x31642e9421f82fe)))) (q (q (q (w 0xa6c18a82290443 0xa1c10f422788f2 0x5fc10a80a4845b 0x1c407842158a46) (w 0x8be34c880914a2 0x8560bf822d042a 0x148c04781a90149 0x124c62c805e8353)) (q (w 0x124a0a9c15d02a6 0xa6c1148221041a 0x5fc0d48153062a 0x2f3449841538a46) (w 0x36475388f282bb 0x147430885610592 0x1d43d883890432 0x2f1c2998d2319f6))) (q (q (w 0x37fc1ab815d08da 0x2aec528817f043e 0x3c341c98efe80eb 0x202c6788bc700ea) (w 0x1a644048abb14a2 0x8b40ae821502a6 0x1d60bf80f102fe 0x8b40478227045d)) (q (w 0x154c24580c918b2 0x1d4264852302fe 0x366161805680eb 0x5760bf815380b2) (w 0x5943b6829b0489 0x23c6788d251056 0x154c24580c918b2 0x19c291815d0992))))) (q (q (q (q (w 0xc940bf805905e6 0x51410f82870296 0x1314081407580ea 0x1d6291821f00ea) (w 0xd3a064c0c51139 0x54c0bf810385a2 0x40c0a9415d82fe 0x27441b1823a82a7)) (q (w 0x57429184b10916 0x86203ac21f00ea 0x70a0d4c9310a66 0xb14498892b0a66) (w 0x1d4077815c8387 0x27d427e80da80eb 0x26c688828704b2 0x5fc291821f00ea))) (q (q (w 0x36e1fa85cc80eb 0xc8a077c1430a85 0xe242ca41438246 0x175c034415d8c22) (w 0x26c41b9897503ae 0x26c2034c075130a 0x261403484671a42 0x9fc4a2406980ea)) (q (w 0x1d0a0bfc0750572 0x1a40bf86850572 0x19d4342818882ff 0x142c03a806902fe) (w 0xf9441381e680d3 0x21ac3e187d900c2 0x28c0a7815502ca 0x51403a805b0126)))) (q (q (q (w 0x3bcc198406980d2 0x24c0388e310202 0xb82038c98510ca 0x40624b83d902d2) (w 0x119c1208ef302cd 0x16e431580710202 0x278459581ad0bc6 0x2024542876d14a2)) (q (w 0x2b441ba855d1016 0x258c4c282090d32 0x24c4de886512ea 0x1c603480750d4e) (w 0x1c3430a8c611e4d 0x2024528880b150a 0x4064058a850392 0xae416281d31289))) (q (q (w 0x406080869882ff 0x5541928dbd10d5 0x53c0a2814b00b6 0x1a403a80710202) (w 0x4061f281e680e3 0xaea0c4c1a10d81 0x30145858c851892 0x95c11181cf0eba)) (q (w 0x160c7798ad900de 0xdd453b854b08ca 0x264404c809c8393 0x2a1443081c902a2) (w 0x2024528880b0eda 0x294472b80a30d32 0x260c76686991012 0x26dc4b989b112c2)))))) (q (q (q (q (q (w 0x1d403480710146 0xee01d863080d3 0x1c60bd82c50229 0x79c0ca828d0269) (w 0xaec084409d8342 0x19614d8064822b 0x5c209acce111f9 0xa0449841d38502)) (q (w 0x250a0ebc583058a 0x21140e4420d8572 0x83415c89471282 0x2944405876d150a) (w 0x16dc0e986991012 0x74e13f892c8393 0x2cc2868cf10739 0x335c46a855f0576))) (q (q (w 0x19842278b5f1616 0x74c1ba83c70786 0xb3c16882c5003e 0x9543d987110efe) (w 0x188430d86a70212 0x202c52a8a850c46 0x202452888110f0e 0x75a0e9c1c90d32)) (q (w 0x75e34c880914a2 0x22240b48b6904c5 0x74c0eb858312b6 0x2024528880b0eda) (w 0x1d40bf81c90d32 0x22a0e4c06900e2 0x1e1c23383c3187e 0x202c40883d914aa)))) (q (q (q (w 0x7c4a1818d0d32 0xb3c16882c50572 0x42439784970c36 0x188c12a877f0e22) (w 0xe34335401f8c42 0x119c458408b8086 0xe340cf8354831b 0x2a1438481cf0112)) (q (w 0x202c4098ef30042 0x1a641ba82a50a36 0x338422e402188ce 0xb4416283d90042) (w 0x88c24b801f059e 0x188c310821b0e8a 0x65436b8170803f 0x202452882ab03ce))) (q (q (w 0x338413f81028043 0x2024528801f0042 0x1d40bf81c90d32 0x7e547807100d2) (w 0x2564010c2871289 0x1406b8c008113 0x73c1db40d7831a 0xe340e786668393)) (q (w 0x1b1c77985370446 0x74e2338a3b031a 0xfca0ebc375013a 0x2c2a106c281058a) (w 0x1740e784ed17ee 0x83202ec51b1de6 0x2aa106c01f050e 0x79c0528289032a))))) (q (q (q (q (w 0xa9402e40ab8342 0x2a143d780ab08ce 0xe8434c83751016 0x224106884912ae) (w 0x424111873b0f1a 0x16dc03a86210d8a 0xc9c19483250656 0x1760348071003e)) (q (w 0x250a010c0750041 0xc9c194832b03ae 0x29544ff8a51050e 0x1a6440588111012) (w 0x2aa010c3270042 0x29544ff8a5103a6 0xdd440588111012 0x25644ab83a10d32))) (q (q (w 0x1a403a805d0042 0xca4192832b00e2 0xb14638401f803e 0x7c010c2b912aa) (w 0x79c0c88f7c803f 0x9ec1c0405d8342 0x120c0c684710113 0x1ae43ce87a90732)) (q (w 0x1e4416808d0716 0x16404e8cf10a66 0x23623280a90502 0x3843a981c10545) (w 0x1d9c2c1854b04aa 0x157c2b0814b14a2 0x74e75d80408383 0x7043e18c050332)))) (q (q (q (w 0x1194587809f0932 0x14a0ccc27f03b2 0x11e42eb819904fe 0x554033808d0312) (w 0x1d4040809300b6 0x45c16e41898342 0x6b4415805f0eda 0x81403281ef0c22)) (q (w 0x2c18983110322 0x36840c482f10d6a 0x554033808d0296 0x1d4040809300b6) (w 0x2ac08c400b8342 0x1a40a2800b00b2 0x4cc602400b803e 0x6a055c5d70d6a))) (q (q (w 0x2a404f8d2501c6 0x33c4415876d0296 0x2ac36082f104fe 0x1ae403c838b1b42) (w 0x2b45a484fb031a 0x20b43ce8483012e 0x16c0d7846519e2 0x22200dc14b00ce)) (q (w 0x25c00d80590732 0x1ae43ce8483031a 0x1e441681210716 0x2c67881af0a66) (w 0x1a4046814b161e 0x55404981450152 0x16c040806708ca 0x52a005c075003e))))))))) (q (q (q (q (q (q (q (q (w 0x49c192801b850e 0x7c0a2800b00f3 0x22614081ba8017 0x2940ca812d0535) (w 0x6840f3805d0506 0x171c0ef81d2811b 0x14c36b83af03c6 0xa6c611831304fe)) (q (w 0x25e034800b00ea 0x12c11581251551 0x29dc2a582ab0c22 0x157c52887790d92) (w 0x11fc28f87990ac2 0x12e23384fb13fa 0x3d2055c0db0dad 0x12f40ce80ab0c92))) (q (q (w 0x16c0258f7d0082 0x2340a5814500ea 0x24c034809704fe 0x7c03a805b02aa) (w 0x362025c0890016 0x1640b8808d99c2 0x2e005801f0096 0x35342eb80f700b9)) (q (w 0x1a4364882d0d72 0x186c03a805b02aa 0x1542ad8093028a 0x1b22025c01f0016) (w 0x156c30d8467116a 0x2a7404e814a812f 0x25c0d080a5022e 0x15430d804b00b2)))) (q (q (q (w 0x24c0a280690016 0x1e400f807500b6 0x2482005c01f028a 0xed4690401f859e) (w 0x34841c8404b936e 0x1a66e0867508ca 0x24c0a380c5013d 0x2fc033805b08ca)) (q (w 0x1ec0b28059031e 0x1a405181450126 0xe643ee407985aa 0x1f440ab810d000e) (w 0x1bc3c687550f62 0x348c366854b04ae 0x1ec0a3805503ba 0x22d405184650126))) (q (q (w 0x19c02c818f08ca 0x28c0a2809300b6 0xb5403c89d700d2 0x53c1628158800f) (w 0xa0403a800b000e 0x40c5f58170800f 0x164143811880d3 0xa0425c806900f3)) (q (w 0x3482003c00b000e 0x25e03a89b11c62 0x2ae54680c50941 0xb3c0558a6b1a41) (w 0x31448f40ab8c2a 0x25c0558151059e 0x25e003800b00ea 0x1194055c8b50359))))) (q (q (q (q (w 0x594056c0670296 0x1d404b805b00f6 0x294c34c4097800e 0x3bfa07ac96301b7) (w 0x2a3472b8353037e 0x3d674c80f50bb2 0x3a6407a80db12c1 0x3d4056805a81eb)) (q (w 0x1d404b89d71d32 0x9b40d24097800e 0x512056c3bf0f36 0x12e03a80970096) (w 0x128204bc2b9027d 0xfa07ac61504fe 0x19942ee842d0316 0xb3c030803f944a))) (q (q (w 0x1f6c4ff8b2b166a 0x20b4415882f0d72 0xa4c30a85d901ea 0x29442f88e5680c3) (w 0x18476686991012 0x1861de817f012e 0x8403084b900d1 0x2cac01f857480c3)) (q (w 0x20bc35c87db13fe 0xd6c068882d1056 0xef41498325035a 0x16c04980a3029e) (w 0x5140a5816500f6 0x2c003804b00c2 0x21c080403f80ea 0xfc02c832506b6)))) (q (q (q (w 0x24c03d81650296 0x12c03080a3028a 0x1e0058075000e 0x19d201fc28106e5) (w 0x2aec06b404b80ea 0x20241938a550f5e 0x1a6467885331016 0x1e346e080618556)) (q (w 0xef404e82ab0212 0x188430d82d50b6e 0x1a644048a510c46 0x1c00582810096) (w 0xa0433a404b807e 0x15b43d8406980ea 0x14477980430cca 0x152c11187930392))) (q (q (w 0x1b342328a5501fa 0xef403a817914a2 0x20244ff8dc10016 0xfc34c880b1022) (w 0xfe14080690096 0x27a025c2c1017d 0x31405f4069856e 0xb040be80be810f)) (q (w 0xb0404340978232 0x1e204ec119010f 0x7a01fc03f0502 0x184415c894f02fa) (w 0x245c0628944803f 0x1e603a82cf0572 0x2b62b985610159 0xa6c03280631ef9)))))) (q (q (q (q (q (w 0x6d4056857a80c7 0x1e4c0e7808b06ee 0x3240b840658446 0x14032813d00c6) (w 0x27fc55d82d10572 0x202c4088809150a 0x18441de80790d32 0x18840d081790afa)) (q (w 0x7c08487490c46 0x160c03a800b000e 0x1e340304005858a 0x8244ac86210212) (w 0x14cc67888890a3a 0x2c1de8075000a 0x160c2be80070b6e 0x5f44a34005951a))) (q (q (w 0x1416782b91232 0x16308803f0016 0x7e23288a91351 0x5cc15c827f1295) (w 0x1a64405801f0c36 0x146e980751862 0x10c1a98668800b 0x29544ff81c900a2)) (q (w 0x1a643c9880b1022 0x212429d83290446 0x160c36386c912c6 0x2a341de8f27035a) (w 0xae40628946803f 0x257a00fc01f0302 0x6b42328699115a 0x14603a8a8d1e4e)))) (q (q (q (w 0x7c02880db12b5 0xfc005800500ea 0x1040638052800b 0x164031827f003f) (w 0x2c67881a1012e 0x154308814b064a 0x14600380930c36 0x3840f581b30545)) (q (w 0x36cc2b0855f0106 0x7c39380450b46 0x52c04f804100a6 0x1da403a805b08ca) (w 0x16413f809700b2 0x154028882d012e 0x184430d86210c46 0x24c01f80070016))) (q (q (w 0x64a028c00500ce 0x20c0f581ed0356 0xf7c24d804e80c3 0x1842e785d30632) (w 0x156c14d80550b46 0x1c9c00f84d3008a 0x1d40b8804100a6 0x3144548054809f)) (q (w 0x352030c1ad1056 0x20b4027806104fe 0x52c2328051035a 0xfc002805b00ce) (w 0x16003800b00ea 0x1600280210289 0x12a40ca828901e5 0x22d4250402183ce))))) (q (q (q (q (w 0x186c2ad84670502 0xa6c4a5803f80ba 0x1044a2801f0062 0x2c03a895502e2) (w 0xae4003800500e2 0x1466708902809f 0x23e202ecce10205 0x186c14080ab19c2)) (q (w 0x119c2f880510ab6 0x33844864051826a 0x13c02e802100a2 0x12e4003807505a2) (w 0x13e038800b000a 0xc414d803f00a9 0x2c0b88041003e 0x24c0a28005000e))) (q (q (w 0x7e027807500b6 0xa1c23380ab0295 0x15430d855b0042 0x24c02d801f0be2) (w 0x1425c804f028a 0x160058075000e 0x2ff400240078c06 0x7e00381708017)) (q (w 0x68435f82490d75 0x6843e240218dda 0x2d424440318dda 0x18cc2e786ed0f8a) (w 0x16a4343403f8bf2 0x1b3c040861108c2 0x341a027c533039a 0x1bb435d80210ce2)))) (q (q (q (w 0x180c44e40218342 0x2ff40e140518042 0x1400f800700a2 0x1c04c810280a3) (w 0x82a028c01f00a2 0x18600286ed0342 0x18e23385010175 0x1c33a84670d1d)) (q (w 0x1e030805100ea 0x146002860301e1 0x1740d44007800e 0x20245288031058a) (w 0x1c5fe86030d32 0x1e0288005003e 0x16400f80210095 0x8600380050c06))) (q (q (w 0x14600381a70009 0xaf46bd815d017d 0x514192855d0582 0x1400f80670a66) (w 0x1d402d8467028a 0x26406c4061800e 0x7c010805100c2 0x1c005814b0146)) (q (w 0x45c1f2805e8043 0x1dbc3ee8b690b82 0x1542b18325029a 0x53c3018059011a) (w 0x146051801700fa 0x17e051856303a9 0x19c7ab8ae70101 0x5c028805f0a66))))))) (q (q (q (q (q (q (w 0x2c0a5802100aa 0x1d402d801f0dda 0x28c002807d029e 0xc2010c007028a) (w 0xb043d380bf009e 0x534232882d0f62 0x156c2fc86ed00ce 0x1640a5832500aa)) (q (w 0xfc005808d0c06 0x16c010860300b2 0x1400f8007028a 0x49c364400580ea) (w 0x2e03a839e800f 0x2c2338d2102a1 0x8fa005c0050056 0x7e6598ddf0c9e))) (q (q (w 0x1b84053827f0015 0xf3c1d6400b800a 0x81a010c5a3008a 0x29a018c0050dc2) (w 0x846ef403f8dc2 0x8626980050502 0x15d400c81f30349 0x184c5b58d4d0422)) (q (w 0x8402a8a3d0c4e 0x175c054829303b2 0x1f743e887a70026 0x1ec415b80570e4e) (w 0x3184040809f0296 0x119c1408b4d0f86 0x180c04981650056 0x16c002803f0146)))) (q (q (q (w 0x19c029800b00ea 0x7200cc27f0016 0x1ddc3e180b70fb2 0x12f4040805718c2) (w 0xc46a0816301d6 0x2a422b83451ab6 0xac03a805b08ce 0x175c04982651bbe)) (q (w 0x6436886110026 0xa040a581650146 0x1401f86030dc2 0xba005c27f0016) (w 0x140058013858a 0x8600581708033 0x1e640a180630039 0x5345a6876f0fba))) (q (q (w 0x56a00ec4670152 0x15c221866303c2 0x2c0178df703ca 0x1d402d84670dc2) (w 0x26c65986570056 0x1427e814f003e 0x53c0518165003a 0x32cc27e814b0c22)) (q (w 0x6402d8021050e 0x2c017802b00ea 0x83c2e14005800a 0x24bc23289308017) (w 0x9544768cd08033 0x7e2d18a90803b 0x8602d80371dd1 0x24f41cd8c1b1615))))) (q (q (q (q (w 0x17c44964031800a 0x343400a40318062 0x294455d80fd07ae 0x2104405880914d2) (w 0x64002893d126e 0x202c54280311262 0x202a00ac93f0d32 0xb1400a4031801a)) (q (w 0xfe0cf86ac802b 0x5444e864302e1 0x8200ac0130cea 0x53c0b28171010e) (w 0x13e00a806700b2 0x13c0b886430095 0x5c200ac01500b2 0x560a980150132))) (q (q (w 0xf2c2fa810b0bed 0x294455d814907ae 0x202452a8a69141e 0x1a641cb880b1022) (w 0x24f442089310032 0xc434c404b800a 0x13e02e81708063 0x24fc00a89350096)) (q (w 0x140bb404b858a 0x19d4009804a80a3 0x2b440b58a428097 0x11f457f405d8a7a) (w 0x156c04282950aee 0x15c4356405f800a 0x16402f8c7d023e 0x2d343af88190f86)))) (q (q (q (w 0x14042805b0ab6 0x12e45f580d880bf 0x5c402f846500ce 0x12c02a805b00b2) (w 0x234033405f802a 0xdc0b8871d08ca 0x16c02c805f0102 0x12c00a80550ab6)) (q (w 0x2a14534803e802b 0x293c4058ef30a0e 0x24b434c801906ea 0x227416780c50132) (w 0x24e42f481710206 0xb140028015127a 0x141628c988033 0x5400c8013007f))) (q (q (w 0x5945a640138cea 0x20452c80668033 0xac27f817d00ee 0x15ca025c005010a) (w 0x1ae43ce82951076 0x279401b881f03fa 0x16c02c811f013a 0x21400a80930bd2)) (q (w 0x16a02fc0050026 0x14042802b19a6 0x1ae43ce8a7503fe 0x16457e86ab103e) (w 0x13fc02a855b0bd2 0x14042805b0056 0x4c02f80fb0126 0xea009c005002a)))))) (q (q (q (q (q (w 0x348c1eb838f049a 0x2aec528846d19e2 0x541828d22802b 0x30c24a403b94a2) (w 0xec0a08cf080bf 0xee55d8a5108da 0x165a030c1950ba9 0x17d4058406398da)) (q (w 0x1c6002860e80cb 0x24f203ac0050c19 0x140424077800a 0x1f6002895280f3) (w 0x3ea041c0051071 0x140af4085800a 0x1240c180e8800b 0x942024c4610b52))) (q (q (w 0x34cc0b340878dce 0x1184023408b87de 0x25e17e8d00808f 0x5c4027808d00b1) (w 0xa602e8028809f 0x16a407485250091 0x4c2023c4c9008e 0x14ec3c38a0f14a2)) (q (w 0x17401488111012 0x11c49686990726 0x5c414f865f0026 0x24fc0278931126a) (w 0xb3c44e80ff058a 0x61c02f40298206 0x6c40358c59032a 0x1f4429e853b0336)))) (q (q (q (w 0xc9403680351a4a 0xa7c00d855b0992 0x2041c98079028a 0xb0405f8013008e) (w 0x13c033817100b2 0x1f4200dc02900aa 0x6c051816f021e 0x4c23b80470102)) (q (w 0x514054807902e2 0xb0405f804f00ce 0x16406c802900b2 0x20644f1401b8052) (w 0x37dc033846d169a 0x53c161856300ae 0x14416281730146 0xac13a80df0dce))) (q (q (w 0x361200dc1710036 0x3c449586110736 0xbc14386431a0e 0x5c400d82c5113a) (w 0x36140a5402980a2 0x53c0a280ed0672 0x18ec30480cf00ae 0xb0416186110c66)) (q (w 0x1440148059038a 0x6e0b8801b0afa 0x36a414c81db0af5 0xfa014c2130346) (w 0xbe00d80850036 0xd601782c50001 0x41618bed00ad 0x60098035005e))))) (q (q (q (q (w 0x19c2368a490295 0x154000802f0056 0xd403c801b0126 0x6e2000c171050e) (w 0x1a644058a691562 0xb1403b893902e2 0x18c0d8402f8036 0x6b40098cf10c22)) (q (w 0x33c04e8145064a 0x15c04c80670afa 0xb040b880010586 0x16403c806d1056) (w 0xc1c7714035805e 0x20c2ea840703de 0x157c3228d1518da 0x2a439383990032))) (q (q (w 0x19c236857d019e 0x132401488190ed6 0x207c3b186b9023e 0x24c2f4801313ca) (w 0xb0c02b809900f2 0xd401582c102e2 0x40178059013a 0xa1c017814b0036)) (q (w 0x4e149800182e2 0x255a00ccac910a1 0x200dc95904d2 0xde42a7402984fe) (w 0x1141f183630832 0x11842d484d3004e 0x2612017c0010dce 0x1a2c00840318062)))) (q (q (q (w 0x30407340118c12 0x360408883a30022 0x166c2698045004e 0x4da008c00108c2) (w 0x109403a403589fe 0x134c022841907c6 0x9201fc00108c2 0x4b2012c6330b3a)) (q (w 0x11e0fa812b1b9e 0x25ac4c5801512f9 0x255c3368958802b 0x6a027cab10093) (w 0x29a43568b5305ea 0x1aaa00dc39b150a 0x6c5694035806a 0xe507800280a3))) (q (q (w 0x129202cc2b900f9 0x12f425b86d706c6 0x354c254405d8002 0x18440cb80a5008e) (w 0x2e40d684fb0bae 0x345288a6d1962 0x2514405880914d2 0x12f415c86991282)) (q (w 0x11e020805900ba 0xbc40b08b2302a1 0x379c2488e0306d6 0x32c26486d71e16) (w 0x402c80411392 0x252c07c88ac80bb 0x11c02e82b90d32 0x22a023c0291c9a)))))))) (q (q (q (q (q (q (w 0x25ac00a803b1872 0x6404b800d12fa 0x202c4048a5514d2 0x15f432f80490d32) (w 0x27ac01f4015808e 0x42ce80c70022 0x167425e80388023 0xe64e480410033)) (q (w 0xd8c17882010b1d 0x379c24884fb1c06 0x13240658f0b0dae 0x9400d403b8002) (w 0x4400a86991016 0x10402c859d0076 0xe8472680391392 0x5ea00ac029008e))) (q (q (w 0xa402c801501ca 0x6e13f8040802b 0xc201cc27f1391 0x29a400a802b009e) (w 0x52018c6991016 0xcc000403b805e 0xcc57a80348067 0xac01d817b0bd2)) (q (w 0xce0148059002a 0xdac178825b0d61 0x123c2488e0309f6 0x54406584c91bce) (w 0x401480590736 0x5413a8051006b 0x56014803300b2 0x124436b81611c05)))) (q (q (q (w 0x132401a8de7091e 0x5401880010196 0xe401480590066 0xa04000801b0002) (w 0x66c78540158002 0x4c05e401b8002 0xce06580008063 0x201acd810001)) (q (w 0x31c00040399e16 0x8e00980228077 0x201fc6d70001 0x34c00040478182) (w 0x13e0e880008093 0x2028ce030001 0x4c0cf40018b22 0x16601480408027))) (q (q (w 0x1e202ec5830609 0x54054405f802a 0x53c00b8d8480c7 0x5e00a805f028a) (w 0xfc248816100a1 0xcc26480391bce 0x5c035c0590067 0x23a00bc0150296)) (q (w 0xf8c1b18319005a 0x11842d48027008a 0x13ec3b681c6804f 0xbd44378d711056) (w 0x5402f809f0296 0x23c43b84a4805b 0x5a45b7406d897a 0x18b440c83430ed6))))) (q (q (q (q (w 0x1b427d800514da 0x6dc01381bd005a 0x125c01484bd013e 0xbd402a855b028a) (w 0x17c00b805b0296 0x2f444444005802a 0x1c9400189dc804f 0xe5c013853d0ab6)) (q (w 0xa7c02480810726 0x5423280ff03b2 0x19412382568007 0x32c404a82d90942) (w 0x14f429d876f105a 0x2d34094814d1032 0x1403384650006 0xc9417a80550ab6))) (q (q (w 0x5c02d81450296 0x16400a805f00c6 0x1601480528007 0x21c001c0890006) (w 0x1ab42338caa802f 0x53c015801700b6 0x15413a80a30ac6 0x1b9c097814b05ea)) (q (w 0x5e02f80150006 0xbd435884fb0071 0x4e45a6814b1032 0x9d40518563029e) (w 0x5c033846d00aa 0x5402f80030056 0xb60e58002804f 0x9e01680270081)))) (q (q (q (w 0x158c17a8cab0d61 0x12602f84ff08da 0x1240a5828700a5 0x16c02a80a3029e) (w 0x102024c0150056 0xf4024802f005a 0x53c013805b09fe 0x5c033805504ea)) (q (w 0x17c00a80030056 0x13ec0f8804c8007 0xe40a78165007e 0x17c001801b0066) (w 0x1a200bc005002a 0x5400b80570052 0x338400c8052802f 0x4402740198006))) (q (q (w 0x2e2008c0030b36 0x6e0b2814b1956 0x540a2805d000d 0x11946558400800f) (w 0x5402f816500b6 0x960128002804f 0x1e7466d80310905 0x1cc4003882d1056)) (q (w 0x16c232818502ce 0x3432003c01500c6 0x141c28480071956 0x11940518165004e) (w 0x1e00a805f00b6 0xa4003802500a5 0x640338011006e 0x54015801701fe)))))) (q (q (w 0xdc62b400780b2 0x29b4044814a8023 0xdc62b879d103e 0x1c27f814f001e) (w 0x54001801700b6 0x1e74008400f80be 0x341440f8611182a 0x13fc001800f0d56)) (q (w 0x51400b805b000e 0x17c00a8029024e 0x329c006882a8007 0x16c0a2800300ce) (w 0xa404f8007002e 0x1c01500be 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15503917271),(1,2081009),(2,168),(3,1974362),(4,1823994135250616324),(5,4058770143806306795562),(9,107598382784732876981469212),(10,121),(11,1974485),(13,1053944575775670354),(14,881445952731807447815029055518),(15,1071983719337238697),(16,7822320273156270211159),(17,2804103279580172009500),(20,183),(21,2089050),(26,1044962118485696648),(27,116561655300165),(29,110512261275801),(33,1513254010252525640),(35,106663500783765),(37,631421359645031024336856555605),(40,103365704229012),(42,15436021862),(43,10201530392),(45,14228062292),(47,124),(48,1071985917018062938),(49,5),(51,14362280022),(53,15772328105),(55,222656339492894),(56,131957301805228),(57,1657386792527847503),(61,1080992561953177711),(64,13422755912),(66,139654084739192),(68,187),(72,441404446636433430),(73,16107110512),(79,12214796342),(80,15532527819528014561299),(81,15704457322),(82,14765211738),(87,63478344428853673645614443581560569860),(98,127007083389097),(102,1058472919515340958),(112,297131906443057227474093228055),(119,4649007395823642066974),(130,1657386792662163497),(131,4612194979067458134084),(137,631414709925937440259013025928),(138,38387564236879121132699652),(142,71952436469305585431718447393812955140),(147,139650191523903),(156,17114734779),(157,13578415989046484197455),(162,17046683768),(165,12483231802),(178,15704457315),(179,1747438439814627332),(200,129206375243866),(205,14832803930),(244,37782916801082079364735031),(253,1823999633479925764),(257,563009333626626133),(273,213860246470686),(274,127008023158985),(309,563012082740985903),(314,17114734827),(337,11437553315291882373142),(345,225330175238654026754770034692),(369,1071985916615409820),(380,562164749229097570219685738814962668101636),(410,1720444882482815007),(417,3505286745255513014302),(450,563009331009085466),(512,208922913775708),(860,3449189),(901,4612194985665668808784),(915,28253634642),(948,3449143),(949,3383611),(980,3449175),(1002,4612194975768520573001),(1007,3481963),(1021,3449191),(1267,1720444884026351671),(1279,3481969),(1298,1630365194897940522),(1304,195720318345252),(1316,563012082741166139),(1332,3416445),(1368,208915598811195),(1406,563012082405703748),(1408,208915598762076),(1431,59380205240356),(1492,140203505017022),(1506,1630365194897940554),(1621,25569280082),(1666,4686036005156035461182),(1690,195721459228708),(1712,563009333626634322),(1721,572025879401316411),(1730,572025879535648827),(1841,1711499815500619836),(1922,13577366650333441122352)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2475704 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0xc13a81390035 0x5c02d800708ce 0x24a001c05f002a 0x41a003c003002a) (w 0x17c003805b006e 0x62c159400d802a 0x1dac518813b05b2 0x9ac35c87fb13fe)) (q (w 0x292440f88211032 0x2ac417a8321070a 0xa404f80550296 0x18c042802b0bd2) (w 0xc00a805f000e 0x462be800f8112 0x5e00385e900bd 0x207c4168335015d))) (q (q (w 0x66003805f00c6 0x644023805100e1 0x18417185cf006a 0x7bc022803b0baa) (w 0x1dac15b82d900ae 0xbd46c288190c22 0x168c00b814b1562 0x3c00180c5013e)) (q (w 0x224003805f002a 0x540628145024e 0x66c052401b801e 0x52c00b8385022e) (w 0x9602f8015013e 0x1274151853d0039 0x1ae43b487a901c2 0x8400c855f0ac2)))) (q (q (q (w 0x16c00b81d908ca 0x5400886210c46 0x4c3564011800e 0x20b441586b914d2) (w 0x34144f385070a12 0x17c196801703b2 0xe140b483428027 0x188c31080111ae6)) (q (w 0x9402d80370026 0x5c0a58029013e 0x5402f801b028a 0x7a2008c089000e) (w 0x35cc0918125022a 0x1c0318d85070a 0x5c014809f00be 0x540a58011028a))) (q (q (w 0x4e3ea80808023 0x44a008c0890021 0x5d402b804509a6 0x33403f8ba9056e) (w 0x1914025809f003e 0x1c00780150022 0x16c23384ff0026 0x54008802b00d6)) (q (w 0x16002805f000e 0x4600280150145 0x52c0a2807b1b09 0x17c0018015000a) (w 0x1b0c009c089002e 0x4e01580128033 0x200dc225001d 0x7600780018962))))) (q (q (q (q (w 0x4c03381650121 0x14d40718005002a 0xa1c0b3809f0446 0x52c28285030602) (w 0x185c5588b011cc6 0x18c00e80670c32 0x17c00280150026 0x32ac00380110006)) (q (w 0x59400e806708da 0xe00280150026 0xc02d81650405 0x17c00280150026) (w 0x5b408e4003802e 0x7dc02180ef0f2a 0x125c0a582f900e6 0x209440c8467077a))) (q (q (w 0x2bf41b7870b081e 0x1f7c512823d02ca 0x20844ff8f05043a 0x207c35c8d350006) (w 0x6c02d84ff0802 0x4400c8063002a 0x17c0098007002e 0x2cc0504019800a)) (q (w 0x7ec00480dd0236 0x7e404f875d00de 0x62c1f482d5050e 0x2f1411e821d0032) (w 0x1f7c69a8f05144a 0x103c1b786b913fe 0x1c2c57e881f1042 0x16c23384ff0802)))) (q (q (w 0x4c00181650036 0x44002801500c6 0x2600b805f000e 0x59400480010019) (w 0x540098005001e 0x62c08280228003 0x85c3f985050a06 0x2c3938d61165e)) (q (w 0x19c236800302ca 0x17c00880070002 0x1400a80170026 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h28 h32 h44 h48 h50 h52 h58 h59 h61 h64 h89 h111 h112 h114 h122 h123 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u92 := (R u28 Z1375 28)
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475704 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3839,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1035,(R Z1900 u69 69),Z2788⟩,⟨⟨(R u71 Z313 71),Z3946,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 (R u89 Z1249 89) 121),(R (R Z2140 u44 44) u58 58),Z2900⟩,⟨⟨Z529,Z4023,Z529,Z529⟩,(R u32 Z1496 32),Z2336,Z3331⟩,⟨⟨(R u112 Z772 112),Z4117,(R u112 Z772 112),(R u112 Z772 112)⟩,(R Z1742 u114 114),(R (R Z2615 u52 52) u59 59),Z3651⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3877,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1074 6),(R u70 Z1947 70),Z2814⟩,⟨⟨(R Z391 u25 25),Z3968,(R Z391 u25 25),(R Z391 u25 25)⟩,(R u28 Z1327 28),(R (R Z2195 u44 44) u59 59),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z590,Z4044,Z590,Z590⟩,(R u32 Z1535 32),(R u112 Z2366 112),Z3384⟩,⟨⟨(R u50 Z860 50),Z4137,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1774,Z2682,Z3713⟩⟩,⟨⟨⟨Z161,Z3907,Z161,Z161⟩,(R u7 Z1118 7),(R u71 Z1991 71),Z2840⟩,⟨⟨Z450,Z3984,Z450,Z450⟩,(R u32 (R u28 Z1386 28) 32),Z2258,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u6 Z638 6),Z4063,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1578,(R Z2406 u48 48),Z3469⟩,⟨⟨Z921,Z4166,Z921,Z921⟩,(R (R Z1820 u44 44) u52 52),(R Z2721 u61 61),Z3763⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3929,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1156 71),(R u112 Z2054 112),Z2862⟩,⟨⟨Z490,Z4006,Z490,Z490⟩,(R (R Z1454 u25 25) u61 61),Z2283,(R u112 Z3293 112)⟩,⟨⟨(R u70 Z679 70),Z4085,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u1 Z1655 1),(R u57 (R u50 Z2497 50) 57),Z3564⟩,⟨Z993,Z1850,(R u50 Z2759 50),Z3810⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3858,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1043,(R u6 Z1912 6),(R Z2801 u114 114)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3950,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u121 (R u89 Z1257 89) 121),Z2161,Z2907⟩,⟨⟨Z564,Z4029,Z564,Z564⟩,Z1512,Z2348,Z3339⟩,⟨⟨(R u1 Z795 1),Z4121,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1746,Z2626,Z3658⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3881,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1091 70),Z1952,Z2820⟩,⟨⟨(R u65 Z405 65),Z3972,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1365,(R (R (R Z2219 u105 105) u111 111) u123 123),Z3178⟩,⟨⟨(R Z602 u5 5),Z4048,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1543 32),(R u112 Z2371 112),Z3390⟩,⟨⟨Z873,Z4154,Z873,Z873⟩,Z1780,Z2692,Z3719⟩⟩,⟨⟨⟨Z190,Z3911,Z190,Z190⟩,(R u7 Z1127 7),(R u71 Z2003 71),Z2845⟩,⟨⟨Z460,Z3988,Z460,Z460⟩,(R u28 Z1390 28),(R u112 Z2262 112),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z650 6),Z4068,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1583 u96 96),(R u112 Z2474 112),Z3489⟩,⟨Z931,Z1828,Z2730,Z3780⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3933,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1170,(R u57 Z2072 57),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z503,Z4010,Z503,Z503⟩,(R u89 Z1465 89),(R Z2299 u61 61),Z3301⟩,⟨⟨(R u7 Z701 7),Z4089,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1687 u105 105) u113 113),(R u57 Z2505 57),Z3575⟩,⟨(R Z1001 u92 92),Z1866,(R u50 Z2764 50),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3862,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1053 u69 69),(R u6 Z1920 6),Z2806⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3956,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u89 Z1263 89),(R (R Z2167 u105 105) u122 122),Z2911⟩,⟨⟨(R Z577 u92 92),Z4033,(R Z577 u92 92),(R Z577 u92 92)⟩,Z1525,(R u112 Z2357 112),Z3353⟩,⟨⟨(R u1 Z811 1),Z4127,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1752,(R (R Z2642 u113 113) u123 123),Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3885,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1099 70),(R u7 Z1967 7),Z2829⟩,⟨⟨Z425,Z3976,Z425,Z425⟩,(R u28 Z1378 28),(R u112 Z2250 112),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z619,Z4053,Z619,Z619⟩,Z1550,Z2393,Z3415⟩,⟨⟨(R Z896 u114 114),Z4158,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1789,(R Z2696 u114 114),Z3735⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3917,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1142 71),(R Z2033 u48 48),Z2850⟩,⟨⟨Z469,Z3994,Z469,Z469⟩,(R u32 (R u28 Z1394 28) 32),(R u112 Z2266 112),(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨⟨(R u70 Z664 70),Z4074,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1589 32),(R u112 (R Z2483 u111 111) 112),Z3498⟩,⟨Z945,Z1837,(R Z2750 u125 125),Z3786⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3937,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1190,(R u57 Z2080 57),Z2888⟩,⟨⟨Z510,Z4014,Z510,Z510⟩,Z1481,(R (R (R Z2323 u105 105) u111 111) u125 125),(R Z3312 u96 96)⟩,⟨⟨(R u71 Z714 71),Z4107,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1704,(R u50 Z2560 50),Z3595⟩,⟨Z1006,Z1880,Z2768,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1065 6),(R u70 Z1938 70),Z2810⟩,⟨⟨(R u1 Z373 1),Z3960,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R Z1294 u25 25) u58 58),Z2181,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z583,Z4038,Z583,Z583⟩,(R Z1530 u96 96),Z2361,Z3376⟩,⟨⟨Z845,Z4131,Z845,Z845⟩,Z1768,Z2678,Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3902,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1105,(R u7 Z1974 7),Z2836⟩,⟨⟨Z437,Z3980,Z437,Z437⟩,(R u32 (R u28 Z1382 28) 32),(R u112 Z2254 112),Z3204⟩,⟨⟨(R Z628 u69 69),Z4059,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1572,Z2398,Z3441⟩,⟨⟨Z907,Z4162,Z907,Z907⟩,Z1797,Z2704,Z3749⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3921,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1150 71),Z2043,Z2856⟩,⟨⟨Z481,Z3998,Z481,Z481⟩,(R (R Z1450 u25 25) u61 61),Z2273,(R (R Z3262 u111 111) u123 123)⟩,⟨⟨(R u70 Z673 70),Z4079,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u1 Z1644 1),(R u112 Z2487 112),Z3519⟩,⟨Z951,Z1846,(R u50 Z2754 50),Z3801⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3942,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1210 u96 96),Z2122,Z2896⟩,⟨⟨Z522,Z4018,Z522,Z522⟩,Z1488,(R (R (R Z2328 u105 105) u111 111) u125 125),Z3320⟩,⟨⟨(R u71 Z726 71),Z4111,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1715,(R (R u50 Z2566 50) u58 58),Z3620⟩,⟨(R Z1025 u5 5),Z1889,Z2781,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3840,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1037,(R Z1901 u69 69),Z2793⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3947,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u121 (R u89 Z1251 89) 121),(R (R Z2141 u44 44) u58 58),Z2902⟩,⟨⟨(R u28 Z535 28),Z4026,(R u28 Z535 28),(R u28 Z535 28)⟩,(R u32 Z1497 32),Z2337,Z3333⟩,⟨⟨(R u112 Z778 112),Z4118,(R u112 Z778 112),(R u112 Z778 112)⟩,(R Z1743 u114 114),(R (R Z2616 u52 52) u59 59),Z3652⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3878,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1076 6),(R u70 Z1949 70),Z2815⟩,⟨⟨(R u65 Z396 65),Z3969,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1348 u25 25) u59 59),(R Z2196 u59 59),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z596,Z4045,Z596,Z596⟩,(R u32 Z1537 32),(R u112 Z2367 112),Z3385⟩,⟨⟨(R u50 Z863 50),Z4138,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1775,Z2683,Z3715⟩⟩,⟨⟨⟨Z162,Z3908,Z162,Z162⟩,(R u7 Z1122 7),(R u71 Z1994 71),Z2841⟩,⟨⟨Z451,Z3985,Z451,Z451⟩,(R u32 (R u28 Z1387 28) 32),Z2259,Z3211⟩,⟨⟨(R u6 Z641 6),Z4065,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1579,(R Z2407 u48 48),Z3470⟩,⟨⟨Z925,Z4167,Z925,Z925⟩,(R (R Z1823 u44 44) u52 52),(R Z2722 u61 61),Z3775⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3930,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1158,Z2060,Z2869⟩,⟨⟨Z493,Z4007,Z493,Z493⟩,(R u89 Z1459 89),Z2289,Z3295⟩,⟨⟨Z686,Z4086,Z686,Z686⟩,(R u65 Z1670 65),(R u57 Z2499 57),Z3566⟩,⟨(R Z998 u92 92),Z1851,(R u50 Z2760 50),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1045,(R u6 Z1914 6),(R Z2802 u114 114)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3951,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u121 (R u89 Z1258 89) 121),(R (R Z2164 u105 105) u122 122),Z2908⟩,⟨⟨(R Z574 u92 92),Z4030,(R Z574 u92 92),(R Z574 u92 92)⟩,Z1514,(R Z2351 u48 48),Z3341⟩,⟨⟨(R u1 Z798 1),Z4122,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1748,Z2627,Z3661⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3882,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1093 70),Z1958,Z2821⟩,⟨⟨(R u89 (R u65 Z411 65) 89),Z3973,(R u89 (R u65 Z411 65) 89),(R u89 (R u65 Z411 65) 89)⟩,(R (R Z1373 u92 92) u123 123),(R (R Z2220 u105 105) u123 123),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z610,Z4049,Z610,Z610⟩,(R u32 Z1544 32),Z2372,Z3405⟩,⟨⟨Z882,Z4155,Z882,Z882⟩,Z1783,Z2693,Z3721⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3912,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1129 7),(R Z2005 u111 111),Z2846⟩,⟨⟨Z463,Z3991,Z463,Z463⟩,(R u28 Z1391 28),Z2263,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z651 6),Z4071,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1584 u96 96),(R u112 Z2477 112),Z3491⟩,⟨Z933,Z1831,Z2736,Z3782⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3934,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u32 Z1172 32),(R u57 Z2074 57),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z504,Z4011,Z504,Z504⟩,(R u89 Z1466 89),(R Z2301 u61 61),(R u112 Z3302 112)⟩,⟨⟨(R u7 Z703 7),Z4102,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1693,(R u57 Z2506 57),Z3589⟩,⟨(R Z1002 u92 92),Z1869,(R u50 Z2765 50),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3864,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1057,(R u6 Z1921 6),Z2807⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3957,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1269,(R (R Z2168 u105 105) u122 122),(R u57 Z2926 57)⟩,⟨⟨(R Z578 u92 92),Z4034,(R Z578 u92 92),(R Z578 u92 92)⟩,Z1526,(R u112 Z2358 112),Z3372⟩,⟨⟨(R u65 Z830 65),Z4128,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1754,(R (R Z2644 u113 113) u123 123),Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3886,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1100 70),(R u7 Z1968 7),Z2833⟩,⟨⟨Z428,Z3977,Z428,Z428⟩,(R u28 Z1379 28),Z2251,Z3198⟩,⟨⟨Z622,Z4054,Z622,Z622⟩,Z1552,Z2394,Z3417⟩,⟨⟨Z898,Z4159,Z898,Z898⟩,Z1794,(R Z2697 u114 114),Z3739⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3918,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1144 71),(R Z2035 u48 48),Z2853⟩,⟨⟨Z472,Z3995,Z472,Z472⟩,(R u28 Z1395 28),(R u112 Z2267 112),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u70 Z667 70),Z4075,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 (R u28 Z1592 28) 32),(R u112 (R Z2484 u111 111) 112),Z3501⟩,⟨Z947,Z1839,(R (R Z2751 u113 113) u125 125),Z3787⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3938,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1193,(R u57 Z2081 57),Z2889⟩,⟨⟨Z516,Z4015,Z516,Z516⟩,(R u32 Z1482 32),(R (R (R Z2325 u105 105) u111 111) u125 125),Z3317⟩,⟨⟨(R u71 Z717 71),Z4108,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u50 Z1705 50),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3596⟩,⟨Z1013,Z1883,(R u50 Z2770 50),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3874,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1067 6),(R u70 Z1940 70),Z2811⟩,⟨⟨(R u1 Z377 1),Z3961,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u89 Z1301 89),(R (R Z2191 u44 44) u59 59),Z3095⟩,⟨⟨Z584,Z4039,Z584,Z584⟩,(R Z1531 u96 96),Z2362,Z3378⟩,⟨⟨(R u50 Z849 50),Z4134,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1769,Z2679,Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3904,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1110,(R u7 Z1976 7),Z2837⟩,⟨⟨Z440,Z3981,Z440,Z440⟩,(R u28 Z1383 28),(R u112 Z2255 112),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R Z631 u69 69),Z4060,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1573,Z2399,Z3443⟩,⟨⟨Z913,Z4163,Z913,Z913⟩,Z1798,Z2706,Z3754⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3922,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1152 71),(R u112 Z2045 112),Z2857⟩,⟨⟨Z484,Z4003,Z484,Z484⟩,(R (R Z1451 u25 25) u61 61),Z2276,(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨(R u70 Z674 70),Z4080,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u1 Z1647 1),(R u57 (R u50 Z2490 50) 57),Z3521⟩,⟨Z952,Z1847,Z2755,Z3803⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3943,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1213 u96 96),Z2124,Z2897⟩,⟨⟨Z524,Z4020,Z524,Z524⟩,Z1490,Z2329,Z3321⟩,⟨⟨(R u71 Z729 71),Z4112,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1721,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3633⟩,⟨(R Z1027 u5 5),Z1890,Z2782,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3841,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1039,(R Z1902 u69 69),Z2794⟩,⟨⟨Z315,Z3948,Z315,Z315⟩,(R u121 (R u89 Z1252 89) 121),(R Z2142 u58 58),Z2904⟩,⟨⟨(R u28 Z539 28),Z4027,(R u28 Z539 28),(R u28 Z539 28)⟩,Z1499,Z2339,Z3335⟩,⟨⟨(R Z786 u96 96),Z4119,(R Z786 u96 96),(R Z786 u96 96)⟩,(R Z1744 u114 114),(R (R Z2618 u52 52) u59 59),Z3653⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3879,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1077 6),(R u70 Z1950 70),Z2817⟩,⟨⟨(R u65 Z399 65),Z3970,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u89 Z1359 89),(R (R (R Z2217 u105 105) u111 111) u123 123),(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z599,Z4046,Z599,Z599⟩,(R u32 Z1538 32),(R u112 Z2368 112),Z3386⟩,⟨⟨Z866,Z4139,Z866,Z866⟩,Z1777,Z2690,Z3716⟩⟩,⟨⟨⟨Z187,Z3909,Z187,Z187⟩,(R u7 Z1124 7),(R u71 Z1997 71),Z2843⟩,⟨⟨Z457,Z3986,Z457,Z457⟩,(R u32 (R u28 Z1388 28) 32),(R u112 Z2260 112),Z3231⟩,⟨⟨(R u6 Z642 6),Z4066,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1581 u96 96),(R u112 Z2472 112),Z3472⟩,⟨Z926,(R (R Z1824 u44 44) u52 52),(R Z2726 u61 61),Z3776⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3931,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1163,(R u57 Z2067 57),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z495,Z4008,Z495,Z495⟩,(R u89 Z1460 89),Z2294,(R u112 Z3296 112)⟩,⟨⟨(R u7 Z688 7),Z4087,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u65 Z1673 65),(R u57 Z2502 57),Z3570⟩,⟨(R Z999 u92 92),Z1852,Z2761,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1048,(R u6 Z1915 6),(R Z2804 u114 114)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3952,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u121 (R u89 Z1260 89) 121),(R Z2165 u105 105),Z2909⟩,⟨⟨Z575,Z4031,Z575,Z575⟩,Z1516,(R Z2353 u48 48),Z3351⟩,⟨⟨(R u1 Z802 1),Z4123,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1749,Z2639,Z3663⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3883,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1095 70),(R u7 Z1962 7),Z2823⟩,⟨⟨Z421,Z3974,Z421,Z421⟩,(R u32 (R u28 Z1376 28) 32),(R (R Z2221 u111 111) u123 123),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z613,Z4051,Z613,Z613⟩,Z1547,Z2374,Z3410⟩,⟨⟨(R Z894 u114 114),Z4156,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1784,(R Z2694 u114 114),Z3722⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3915,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1130 7),Z2011,Z2847⟩,⟨⟨Z466,Z3992,Z466,Z466⟩,(R u32 (R u28 Z1392 28) 32),Z2264,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u6 Z653 6),Z4072,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1585 u96 96),(R u112 Z2481 112),Z3495⟩,⟨Z937,Z1833,(R (R Z2747 u113 113) u125 125),Z3783⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3935,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u32 Z1178 32),(R u57 Z2076 57),Z2886⟩,⟨⟨Z506,Z4012,Z506,Z506⟩,(R u89 Z1471 89),(R Z2302 u61 61),(R u112 Z3304 112)⟩,⟨⟨(R u7 Z704 7),Z4103,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u50 Z1696 50),(R u50 Z2547 50),Z3591⟩,⟨(R Z1003 u92 92),(R Z1874 u5 5),(R u50 Z2766 50),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3866,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1060 6),(R u6 Z1923 6),Z2808⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3958,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u28 Z1283 28),(R Z2169 u122 122),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z579 u92 92),Z4036,(R Z579 u92 92),(R Z579 u92 92)⟩,(R Z1528 u96 96),(R u112 Z2359 112),Z3373⟩,⟨⟨(R u89 (R u65 Z832 65) 89),Z4129,(R u89 (R u65 Z832 65) 89),(R u89 (R u65 Z832 65) 89)⟩,Z1760,(R Z2645 u123 123),Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3899,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1102 70),(R u7 Z1971 7),Z2834⟩,⟨⟨Z431,Z3978,Z431,Z431⟩,(R u32 (R u28 Z1380 28) 32),Z2252,Z3199⟩,⟨⟨Z625,Z4057,Z625,Z625⟩,Z1553,Z2395,Z3425⟩,⟨⟨Z902,Z4160,Z902,Z902⟩,Z1795,(R Z2699 u114 114),Z3743⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3919,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1146 71),Z2038,Z2854⟩,⟨⟨Z474,Z3996,Z474,Z474⟩,Z1428,(R u112 Z2268 112),(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨⟨(R u70 Z668 70),Z4076,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R u32 Z1611 32) u64 64),(R u112 (R Z2485 u111 111) 112),Z3505⟩,⟨Z948,Z1841,(R (R Z2752 u113 113) u125 125),Z3789⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3939,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1196,(R u57 Z2083 57),Z2890⟩,⟨⟨Z519,Z4016,Z519,Z519⟩,(R u32 Z1485 32),(R (R Z2326 u111 111) u125 125),Z3318⟩,⟨⟨(R u71 Z720 71),Z4109,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u50 Z1707 50),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3613⟩,⟨Z1019,Z1884,(R u50 Z2771 50),Z3829⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3875,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1069 6),(R u70 Z1941 70),Z2812⟩,⟨⟨(R u1 Z383 1),Z3962,(R u1 Z383 1),(R u1 Z383 1)⟩,(R (R Z1321 u92 92) u122 122),(R (R Z2193 u44 44) u59 59),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z586,Z4042,Z586,Z586⟩,(R Z1533 u96 96),Z2363,Z3380⟩,⟨⟨(R u50 Z854 50),Z4135,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1772,Z2680,Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3905,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1113 7),(R u7 Z1977 7),Z2838⟩,⟨⟨Z442,Z3982,Z442,Z442⟩,(R u28 Z1384 28),(R u112 Z2256 112),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z633,Z4061,Z633,Z633⟩,Z1575,Z2401,Z3445⟩,⟨⟨Z916,Z4164,Z916,Z916⟩,Z1799,Z2707,Z3756⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3927,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1153 71),(R u112 Z2048 112),Z2858⟩,⟨⟨Z486,Z4004,Z486,Z486⟩,(R Z1452 u61 61),Z2278,Z3291⟩,⟨⟨(R u70 Z676 70),Z4081,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u1 Z1649 1),(R u57 (R u50 Z2493 50) 57),Z3524⟩,⟨(R u28 Z956 28),Z1848,Z2757,Z3805⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3944,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1214 u96 96),Z2135,Z2898⟩,⟨⟨Z526,Z4021,Z526,Z526⟩,Z1491,Z2334,Z3325⟩,⟨⟨(R Z735 u111 111),Z4113,(R Z735 u111 111),(R Z735 u111 111)⟩,Z1724,Z2594,Z3644⟩,⟨Z1032,Z1892,Z2783,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3854,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1041,Z1905,(R Z2800 u114 114)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3949,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u121 (R u89 Z1255 89) 121),(R (R Z2143 u44 44) u58 58),Z2906⟩,⟨⟨Z562,Z4028,Z562,Z562⟩,Z1500,Z2346,Z3337⟩,⟨⟨Z792,Z4120,Z792,Z792⟩,(R Z1745 u114 114),(R (R Z2619 u52 52) u59 59),Z3656⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3880,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1086 70),(R u70 Z1951 70),Z2819⟩,⟨⟨(R u89 (R u65 Z402 65) 89),Z3971,(R u89 (R u65 Z402 65) 89),(R u89 (R u65 Z402 65) 89)⟩,(R u89 Z1360 89),(R (R Z2218 u105 105) u111 111),Z3158⟩,⟨⟨(R Z601 u5 5),Z4047,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 Z1541 32),(R u112 Z2369 112),Z3388⟩,⟨⟨Z872,Z4153,Z872,Z872⟩,Z1778,Z2691,Z3718⟩⟩,⟨⟨⟨Z189,Z3910,Z189,Z189⟩,(R u7 Z1126 7),(R u71 Z2000 71),Z2844⟩,⟨⟨Z459,Z3987,Z459,Z459⟩,(R u28 Z1389 28),(R u112 Z2261 112),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z644 6),Z4067,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1582 u96 96),(R u112 Z2473 112),Z3488⟩,⟨Z928,(R (R Z1825 u44 44) u52 52),Z2729,Z3778⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3932,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u32 Z1168 32),(R u57 Z2070 57),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z501,Z4009,Z501,Z501⟩,Z1462,(R Z2297 u61 61),(R u112 Z3298 112)⟩,⟨⟨(R u7 Z700 7),Z4088,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u65 Z1679 65),(R u57 Z2503 57),Z3572⟩,⟨Z1000,Z1860,Z2762,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1051 u69 69),(R u6 Z1918 6),(R Z2805 u114 114)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3955,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u121 (R u89 Z1261 89) 121),(R (R Z2166 u105 105) u122 122),Z2910⟩,⟨⟨(R Z576 u92 92),Z4032,(R Z576 u92 92),(R Z576 u92 92)⟩,Z1517,(R u112 Z2356 112),Z3352⟩,⟨⟨(R u1 Z804 1),Z4126,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1751,(R (R Z2641 u113 113) u123 123),Z3668⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3884,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1097 70),(R u7 Z1965 7),Z2824⟩,⟨⟨Z424,Z3975,Z424,Z424⟩,(R u28 Z1377 28),(R (R (R Z2222 u105 105) u111 111) u123 123),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z616,Z4052,Z616,Z616⟩,Z1549,Z2380,Z3413⟩,⟨⟨(R Z895 u114 114),Z4157,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1786,(R Z2695 u114 114),Z3733⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3916,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1139 71),Z2023,Z2849⟩,⟨⟨Z468,Z3993,Z468,Z468⟩,(R u32 (R u28 Z1393 28) 32),Z2265,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u70 Z661 70),Z4073,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 (R u28 Z1588 28) 32),(R u112 (R Z2482 u111 111) 112),Z3496⟩,⟨Z939,Z1835,(R (R Z2748 u113 113) u125 125),Z3784⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3936,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u32 Z1181 32),(R u57 Z2078 57),Z2887⟩,⟨⟨Z507,Z4013,Z507,Z507⟩,(R Z1478 u125 125),Z2311,(R u112 Z3307 112)⟩,⟨⟨(R u7 Z706 7),Z4104,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u50 Z1701 50),(R u50 Z2548 50),Z3593⟩,⟨Z1004,(R Z1875 u5 5),Z2767,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1063 6),(R u6 Z1925 6),Z2809⟩,⟨⟨(R u1 Z370 1),Z3959,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1286,Z2170,Z3052⟩,⟨⟨Z580,Z4037,Z580,Z580⟩,(R Z1529 u96 96),Z2360,Z3375⟩,⟨⟨(R u89 (R u65 Z835 65) 89),Z4130,(R u89 (R u65 Z835 65) 89),(R u89 (R u65 Z835 65) 89)⟩,Z1763,(R (R Z2646 u113 113) u123 123),Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3900,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1103 70),(R u7 Z1973 7),Z2835⟩,⟨⟨Z434,Z3979,Z434,Z434⟩,(R u32 (R u28 Z1381 28) 32),Z2253,Z3200⟩,⟨⟨(R Z627 u69 69),Z4058,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1571,Z2396,Z3427⟩,⟨⟨Z905,Z4161,Z905,Z905⟩,Z1796,Z2700,Z3746⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3920,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1148 71),(R u112 Z2042 112),Z2855⟩,⟨⟨Z478,Z3997,Z478,Z478⟩,Z1430,Z2269,(R (R Z3261 u111 111) u125 125)⟩,⟨⟨(R u70 Z670 70),Z4078,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1640,(R u112 (R Z2486 u111 111) 112),Z3517⟩,⟨Z950,Z1842,Z2753,Z3791⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3940,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1202,Z2117,Z2891⟩,⟨⟨Z521,Z4017,Z521,Z521⟩,Z1487,(R (R Z2327 u105 105) u125 125),Z3319⟩,⟨⟨(R u71 Z723 71),Z4110,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u50 Z1710 50),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3619⟩,⟨Z1022,Z1886,Z2777,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3876,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1071 6),(R u70 Z1944 70),Z2813⟩,⟨⟨(R u1 Z386 1),Z3967,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1322,(R (R Z2194 u44 44) u59 59),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z587,Z4043,Z587,Z587⟩,Z1534,Z2365,Z3382⟩,⟨⟨(R u50 Z858 50),Z4136,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1773,Z2681,Z3712⟩⟩,⟨⟨⟨Z141,Z3906,Z141,Z141⟩,(R u7 Z1116 7),(R u7 Z1978 7),Z2839⟩,⟨⟨Z443,Z3983,Z443,Z443⟩,(R u28 Z1385 28),Z2257,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u6 Z635 6),Z4062,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1576,(R Z2404 u48 48),Z3446⟩,⟨⟨Z919,Z4165,Z919,Z919⟩,Z1800,Z2712,Z3757⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3928,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1155 71),(R u112 Z2051 112),Z2859⟩,⟨⟨Z487,Z4005,Z487,Z487⟩,(R (R Z1453 u25 25) u61 61),Z2280,Z3292⟩,⟨⟨(R u70 Z677 70),Z4084,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u1 Z1653 1),(R u57 (R u50 Z2496 50) 57),Z3563⟩,⟨Z981,Z1849,(R u50 Z2758 50),Z3806⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3945,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 (R u89 Z1246 89) 121),(R (R Z2138 u44 44) u58 58),Z2899⟩,⟨⟨Z527,Z4022,Z527,Z527⟩,(R u32 Z1494 32),Z2335,Z3328⟩,⟨⟨(R Z761 u48 48),Z4114,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1730,Z2607,Z3645⟩,⟨Z1034,Z1895,Z2787,Z3837⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
