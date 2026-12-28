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
private def s2475704 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 138549740404776) (lf 286739) (lf 286739)) (lf 16040468655) (lf 14564384921) (lf 17249050873)) (node (node (lf 139273) (lf 139652607492186) (lf 139273) (lf 139273)) (lf 103916399583387) (lf 1810649) (lf 3342667)) (node (lf 50029859676187) (lf 5704884293) (lf 130857723322570) (lf 3506557)) (node (lf 56628003282983) (lf 15906480331) (lf 9372026984762366017742) (lf 15436144742))) (node (node (node (lf 303109) (lf 116560447045686) (lf 303109) (lf 303109)) (lf 1499317) (lf 50033349713947) (lf 3178761)) (node (lf 1220755) (lf 103916399665325) (lf 7181492323) (lf 3490139)) (node (lf 4093878293) (lf 98531217785703672605851654) (lf 68727060930605) (lf 11275378728)) (node (lf 26940786663461) (lf 16040714443) (lf 132507057856721) (lf 12214255633))) (node (node (node (lf 79790579942186610048679940) (lf 136351925076026) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3691307031) (lf 12839352759550854397980) (lf 3195163)) (node (lf 117110136283283) (lf 8523341871) (lf 131407277777063) (lf 3391851)) (node (lf 4228112407) (lf 128107132035269) (lf 1957999) (lf 15436128358)) (node (lf 10994736874783114616866) (lf 5704933395) (lf 17181909224) (lf 16107315312))) (node (node (node (lf 918828892453732484) (lf 131955623329876) (lf 918828892453732484) (lf 918828892453732484)) (lf 991285) (lf 139103053717709) (lf 3359031)) (node (lf 87421443301523) (lf 516145) (lf 132506789159081) (lf 3424627)) (node (lf 11476983971) (lf 129207314784459) (lf 110620845065368920025317422) (lf 11275395112)) (node (lf 12684992683) (lf 120960776315028) (lf 25636626542) (lf 128653061865496)))) (node (node (node (node (lf 1335429) (lf 109963242962996) (lf 1335429) (lf 1335429)) (lf 12819226791) (lf 14564368585) (lf 3162371)) (node (node (lf 1187977) (lf 138553901154406) (lf 1187977) (lf 1187977)) (lf 12550758555) (lf 2105561) (lf 3375445)) (node (lf 50031738707987) (lf 117111747322053) (lf 130857655943338) (lf 3408255)) (node (lf 88858040197222780681601030) (lf 15906480325) (lf 1974385) (lf 16107233392))) (node (node (node (lf 1351813) (lf 128655075131446) (lf 1351813) (lf 1351813)) (lf 1532087) (lf 1558295504352788506) (lf 3260685)) (node (lf 29138736029715) (lf 139100906021021) (lf 7315677253) (lf 3514795)) (node (lf 10537361557) (lf 127008023044291) (lf 139104396091627) (lf 12214902838)) (node (lf 128104447385737) (lf 1712209) (lf 9445818464107210014928) (lf 13422362641))) (node (node (node (lf 7379454313395251101828) (lf 117661166649416) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 450613) (lf 16980353243) (lf 3178789)) (node (lf 117110136348821) (lf 69823216705567) (lf 130857454854310) (lf 3244397)) (node (lf 10671579287) (lf 8560226109437932765320) (lf 62129856929839) (lf 16643981317)) (node (lf 129205167038635) (lf 6107586627) (lf 2072701) (lf 16912621692))) (node (node (node (lf 385055) (lf 119861129461846) (lf 385055) (lf 385055)) (lf 335897) (lf 2089179) (lf 3440955)) (node (lf 118209782161559) (lf 5033730115) (lf 1080992019110232232) (lf 3375481)) (node (lf 3557072931) (lf 981897982156300482) (lf 132507192090799) (lf 12214919222)) (node (lf 12684992677) (lf 1761367) (lf 210015244632126) (lf 139648178307096)))) (node (node (node (node (lf 1597575) (lf 126455917625396) (lf 1597575) (lf 1597575)) (lf 7583703087) (lf 119311307448473) (lf 3227907)) (node (node (lf 1204243) (lf 138554169589866) (lf 1204243) (lf 1204243)) (lf 8389107771) (lf 17248788697) (lf 3490133)) (node (lf 120409073901723) (lf 954875284611965060) (lf 62129722712109) (lf 3539327)) (node (lf 100617059377319) (lf 5436465223) (lf 1657386792661942320) (lf 16912539772))) (node (node (node (lf 188423) (lf 139650191573046) (lf 188423) (lf 188423)) (lf 1532051) (lf 1810525) (lf 3211535)) (node (lf 46732801155093) (lf 1135011022429913260) (lf 195720318304292) (lf 3457381)) (node (lf 12684894365) (lf 8486466157489704943750) (lf 139104127639725) (lf 13422862408)) (node (lf 1044931881915957384) (lf 132505178595529) (lf 9445818464106941382832) (lf 14362001425))) (node (node (node (lf 630813) (lf 131954818023496) (lf 630813) (lf 630813)) (lf 450601) (lf 121510733455517) (lf 3162407)) (node (lf 1237015) (lf 140200551833775) (lf 136905372803303) (lf 3375473)) (node (lf 1564831) (lf 1663051) (lf 69826572574799) (lf 17046683653)) (node (lf 837765199746654370) (lf 51132995624981) (lf 1711436585126035516) (lf 98966247473176))) (node (node (node (lf 1695889) (lf 136353804124246) (lf 1695889) (lf 1695889)) (lf 1531963) (lf 1761439) (lf 3522881)) (node (lf 7896026205551422750854) (lf 13624729795) (lf 61030211084331) (lf 3473785)) (node (lf 88253503491431971867082756) (lf 6241755211) (lf 140203907735727) (lf 13422878792)) (node (lf 1433647) (lf 188022327394326) (lf 140754603065534) (lf 109962437656616)))) (node (node (node (node (lf 873787397950718084) (lf 138550545711156) (lf 873787397950718084) (lf 873787397950718084)) (lf 132503030849709) (lf 16711884953) (lf 3482023)) (node (node (lf 5570224147) (lf 139654083887216) (lf 5570224147) (lf 5570224147)) (lf 8389107757) (lf 843875) (lf 3473751)) (node (lf 1286173) (lf 56630151028807) (lf 68726792478797) (lf 1089553)) (node (lf 127005875364007) (lf 7449731143) (lf 132507192107217) (lf 11274616849))) (node (node (node (lf 1237127) (lf 119859250413626) (lf 1237127) (lf 1237127)) (lf 1387141674136010772) (lf 68725718605901) (lf 3227925)) (node (lf 86321931657363) (lf 4228341815) (lf 1892455) (lf 3424615)) (node (lf 14832607389) (lf 1477220814650114056) (lf 1135039063399415980) (lf 14362386518)) (node (lf 58827831877675) (lf 8855378520966094717072) (lf 2039929) (lf 15435874321))) (node (node (node (lf 1417349) (lf 117661971955796) (lf 1417349) (lf 1417349)) (lf 8120623145) (lf 16980353237) (lf 3309867)) (node (lf 47830836371475) (lf 1144019321196298398) (lf 136904835915945) (lf 3482023)) (node (lf 725166411895472272) (lf 12175256455500821782594) (lf 69826438324303) (lf 1187975)) (node (lf 4094042157) (lf 1531270608053633044) (lf 140754468831420) (lf 116558433779736))) (node (node (node (lf 1433759) (lf 128657491050586) (lf 1433759) (lf 1433759)) (lf 1414164371814563866) (lf 17114554575) (lf 3457353)) (node (lf 7969714099905612644488) (lf 5704818755) (lf 13355938164705535475754) (lf 3391869)) (node (lf 774711505958748292) (lf 6241755205) (lf 140203773485263) (lf 14362402902)) (node (lf 7449600047) (lf 136903762043093) (lf 141304358969585) (lf 126455112319016))))) (node (node (node (node (node (lf 548883) (lf 139649252048936) (lf 548883) (lf 548883)) (lf 11745452199) (lf 136903762043081) (lf 17249050865)) (node (node (lf 270353) (lf 128658296356966) (lf 270353) (lf 270353)) (lf 12819325099) (lf 1810641) (lf 3178833)) (node (lf 50029725442067) (lf 112713432342723) (lf 130857723322538) (lf 3539325)) (node (lf 56628540153895) (lf 14027432133) (lf 9372026984762366017710) (lf 15704342535))) (node (node (node (lf 565253) (lf 117659958689846) (lf 565253) (lf 565253)) (lf 1532085) (lf 1558296054712647754) (lf 3178765)) (node (lf 10403111059) (lf 103916399665309) (lf 6913024035) (lf 3277149)) (node (lf 6241361941) (lf 127007083520195) (lf 8389501005) (lf 12080021509)) (node (lf 2751782949) (lf 1695943) (lf 141303419347153) (lf 12215001142))) (node (node (node (lf 110512261243017) (lf 138550948364346) (lf 110512261243017) (lf 110512261243017)) (lf 1396149973036613654) (lf 12839492372788972978204) (lf 3244315)) (node (lf 99516339658901) (lf 8523341855) (lf 128108608413863) (lf 3441003)) (node (lf 10805829783) (lf 128107668906181) (lf 62129856929895) (lf 15704342533)) (node (lf 102816082665643) (lf 6107619411) (lf 17181909208) (lf 16643981329))) (node (node (node (lf 253969) (lf 136353669906516) (lf 253969) (lf 253969)) (lf 3557105689) (lf 139103053717661) (lf 3424567)) (node (lf 100615582834835) (lf 1441185969645944864) (lf 136904835670185) (lf 3473779)) (node (lf 1368227) (lf 129206509461699) (lf 132507192090855) (lf 12080021511)) (node (lf 15906218155) (lf 118761551593620) (lf 210015244632126) (lf 131951596797976)))) (node (node (node (node (lf 1597573) (lf 116560312827956) (lf 1597573) (lf 1597573)) (lf 16040452263) (lf 16711885013) (lf 3187075)) (node (node (lf 1319057) (lf 139653412798566) (lf 1319057) (lf 1319057)) (lf 855787295844155546) (lf 1777825) (lf 3391829)) (node (lf 10404224882845128286226) (lf 918844288368394372) (lf 1941613) (lf 3441023)) (node (lf 88859811084653856798556166) (lf 15906611405) (lf 62129856946257) (lf 16643981319))) (node (node (node (lf 1613957) (lf 131953610063926) (lf 1613957) (lf 1613957)) (lf 1499299) (lf 14832853195) (lf 3293453)) (node (lf 46730922074131) (lf 139100905971885) (lf 7315677221) (lf 3375461)) (node (lf 12684861595) (lf 7896134315035445444742) (lf 132507057873101) (lf 12482723845)) (node (lf 792726454291169416) (lf 62127843418185) (lf 9445818464107210014896) (lf 13422960712))) (node (node (node (lf 237585) (lf 119860189937736) (lf 237585) (lf 237585)) (lf 3691421737) (lf 14832853149) (lf 3227941)) (node (lf 6641530511650192507012) (lf 105015911309471) (lf 127558852591782) (lf 3309933)) (node (lf 1302683) (lf 8560262138234951729288) (lf 69826572574823) (lf 16644087928)) (node (lf 129204361715875) (lf 6107586579) (lf 208915598770268) (lf 17046683665))) (node (node (node (lf 9961593105864873607174) (lf 126458199326806) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 991273) (lf 1794207) (lf 3506491)) (node (lf 6715326495144419672198) (lf 5033746499) (lf 1117020816129196200) (lf 3408249)) (node (lf 3020234789) (lf 1053955576194228418) (lf 140203907735783) (lf 12482723847)) (node (lf 15906218149) (lf 188022327492678) (lf 210015244632126) (lf 98967321215016)))) (node (node (node (node (lf 1335443) (lf 128654940913716) (lf 1335443) (lf 1335443)) (lf 7583703085) (lf 136903762026649) (lf 3350935)) (node (node (lf 1543675923) (lf 139653681234026) (lf 1543675923) (lf 1543675923)) (lf 68723570860085) (lf 17248788641) (lf 3359063)) (node (lf 120409073868947) (lf 1630279) (lf 8389501035) (lf 1105925)) (node (lf 127005338443943) (lf 7449747535) (lf 1657386792527724592) (lf 17046683655))) (node (node (node (lf 319495) (lf 109963645616186) (lf 319495) (lf 319495)) (lf 837769598329962642) (lf 51133398294605) (lf 3244303)) (node (lf 46732801187861) (lf 1135011022429913244) (lf 195719646969892) (lf 3506533)) (node (lf 14832378013) (lf 1646665) (lf 139104396091597) (lf 14227767301)) (node (lf 1044931881915941000) (lf 14027432137) (lf 9445818463007429755056) (lf 14362484822))) (node (node (node (lf 9887797121271134814212) (lf 136352864600136) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 450585) (lf 139103053766861) (lf 3227943)) (node (lf 47830433718291) (lf 140200551833759) (lf 132506789404873) (lf 3408241)) (node (lf 10625473221738958618640) (lf 58829979623499) (lf 69826572574767) (lf 17046741118)) (node (lf 1417261) (lf 51132995510293) (lf 141304224653501) (lf 100065759117336))) (node (node (node (lf 1302663) (lf 138552827412566) (lf 1302663) (lf 1302663)) (lf 1414164371881812010) (lf 2089167) (lf 3547567)) (node (lf 1253401) (lf 111063963566275) (lf 59930565173323) (lf 3187075)) (node (lf 95119098552483) (lf 5436448837) (lf 140203773485287) (lf 14227767303)) (node (lf 3288719399) (lf 14430036119) (lf 141304359002361) (lf 116559507521576)))) (node (node (node (node (lf 1089541) (lf 139650057355316) (lf 1089541) (lf 1089541)) (lf 132503030849705) (lf 136903761928345) (lf 3514795)) (node (node (lf 5570256915) (lf 138555109113976) (lf 5570256915) (lf 5570256915)) (lf 8389107741) (lf 876643) (lf 3490135)) (node (lf 2214830107) (lf 56630687899719) (lf 8389533805) (lf 1187973)) (node (lf 6715398561535624495238) (lf 1712335) (lf 141303419363561) (lf 11275477032))) (node (node (node (lf 1368199) (lf 126456320278586) (lf 1368199) (lf 1368199)) (lf 12685058197) (lf 68725718605853) (lf 3277077)) (node (lf 99516071190675) (lf 4228341791) (lf 1612349146651181126) (lf 3457383)) (node (lf 8117414157133615939732) (lf 1477224663142154248) (lf 1080994218401956012) (lf 14630469637)) (node (lf 58827831894059) (lf 5839167571) (lf 3080313) (lf 15436226662))) (node (node (node (lf 1417373) (lf 119860995244116) (lf 1417373) (lf 1417373)) (lf 8120623129) (lf 14832803997) (lf 3375413)) (node (lf 47832446984211) (lf 1144019321196232862) (lf 128108608430249) (lf 3506545)) (node (lf 2617548835) (lf 12175328513094859710530) (lf 69826438324271) (lf 10200743943)) (node (lf 4094009381) (lf 12544200348022960848916) (lf 140754468700348) (lf 117657945423896))) (node (node (node (lf 1695903) (lf 131956025983066) (lf 1695903) (lf 1695903)) (lf 105016045559963) (lf 17114554527) (lf 3490121)) (node (lf 972861642219094152) (lf 46734412161093) (lf 131407546245323) (lf 3416479)) (node (lf 810740302977712260) (lf 7315628109) (lf 140203773485231) (lf 14630469639)) (node (lf 11879702699) (lf 119311441764505) (lf 17249067257) (lf 128654135607336))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 100067638165556) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819226795) (lf 119311441666201) (lf 17249018097)) (node (node (lf 401425) (lf 131956831289446) (lf 401425) (lf 401425)) (lf 12819325083) (lf 2105565) (lf 3211601)) (node (lf 50031738724379) (lf 117111478853827) (lf 1071986469458493610) (lf 3359103)) (node (lf 56628540137507) (lf 15906513101) (lf 9372026984762365821102) (lf 15704580202))) (node (node (node (lf 1122437) (lf 119858981978166) (lf 1122437) (lf 1122437)) (lf 1482915) (lf 1558296054712647706) (lf 3195149)) (node (lf 1269907) (lf 139100906021045) (lf 7181459523) (lf 3342685)) (node (lf 6241624093) (lf 127007486189767) (lf 8389500973) (lf 12080685108)) (node (lf 128104447402149) (lf 16040714439) (lf 141303419314353) (lf 12482723857))) (node (node (node (lf 6198790635083801870468) (lf 139650460008506) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12819292327) (lf 14832853205) (lf 3277083)) (node (lf 117108525703317) (lf 69823216705591) (lf 131407143297191) (lf 3457387)) (node (lf 12819112095) (lf 128106595131529) (lf 69826572574827) (lf 15704563818)) (node (lf 129204361732267) (lf 5839151171) (lf 16712007896) (lf 16644186232))) (node (node (node (lf 385041) (lf 138552693194836) (lf 385041) (lf 385041)) (lf 8120606761) (lf 1794263) (lf 3359035)) (node (lf 100615985504407) (lf 1597507) (lf 1117024664621465800) (lf 3506547)) (node (lf 1351717) (lf 129207314800843) (lf 140203907735787) (lf 12080701492)) (node (lf 11879686309) (lf 120960574849172) (lf 25636626494) (lf 136349643374616)))) (node (node (node (node (lf 1204359) (lf 117659824472116) (lf 1204359) (lf 1204359)) (lf 16040583343) (lf 14564368537) (lf 3195139)) (node (node (lf 1450129) (lf 131957099724906) (lf 1450129) (lf 1450129)) (lf 1548349) (lf 2105553) (lf 3424597)) (node (lf 10404368998033204142098) (lf 954873085387358340) (lf 7584194667) (lf 3473791)) (node (lf 100616656707747) (lf 8707854109071898132676) (lf 1657386792662171728) (lf 16644104312))) (node (node (node (lf 1105927) (lf 136351656640566) (lf 1105927) (lf 1105927)) (lf 1499283) (lf 14832853147) (lf 3326221)) (node (lf 46732801122323) (lf 139100905971869) (lf 7315431461) (lf 3391845)) (node (lf 14832345243) (lf 8486430125394151096454) (lf 132507057873069) (lf 12483338298)) (node (lf 8560081976655523119240) (lf 12396576851988690042896) (lf 8892402629997261095088) (lf 14227767313))) (node (node (node (lf 368657) (lf 126457259802696) (lf 368657) (lf 368657)) (lf 3691421721) (lf 121510733455565) (lf 3309861)) (node (lf 7822122132367603810436) (lf 140200551866543) (lf 1071984270166769830) (lf 3162479)) (node (lf 12819095703) (lf 8560262142083443769480) (lf 62129856897103) (lf 16912449541)) (node (lf 129205167055019) (lf 1744981) (lf 208915598770236) (lf 17046839422))) (node (node (node (lf 1302673) (lf 128657222615126) (lf 1302673) (lf 1302673)) (lf 991257) (lf 1761487) (lf 3522875)) (node (lf 7895918115861830975622) (lf 13356277955) (lf 1117024664621220008) (lf 3424633)) (node (lf 3557105701) (lf 1679437) (lf 132507192058063) (lf 12483354682)) (node (lf 15906349229) (lf 188022327492630) (lf 17249067199) (lf 100066832859176)))) (node (node (node (node (lf 1597587) (lf 131953475846196) (lf 1597587) (lf 1597587)) (lf 7583703081) (lf 16711885001) (lf 3416479)) (node (node (lf 1812111379) (lf 136355548954736) (lf 1812111379) (lf 1812111379)) (lf 68723570860077) (lf 17248690337) (lf 3408215)) (node (lf 837756402579759250) (lf 47833655337027) (lf 7315742797) (lf 1089543)) (node (lf 127005875314855) (lf 5302214727) (lf 132507192107241) (lf 17046757502))) (node (node (node (lf 581639) (lf 116560715481146) (lf 581639) (lf 581639)) (lf 1482805) (lf 68725718605909) (lf 3260687)) (node (lf 83417800140907063963435012) (lf 1135011022429847708) (lf 1603340847549022244) (lf 3359079)) (node (lf 12684861589) (lf 44535120453701) (lf 139104396091565) (lf 14228168788)) (node (lf 1400875) (lf 16174948557) (lf 811091) (lf 14630469649))) (node (node (node (lf 1286289) (lf 138551887888456) (lf 1286289) (lf 1286289)) (lf 991287) (lf 139103053766813) (lf 3195179)) (node (lf 47830836387863) (lf 860289795624386718) (lf 132506789404841) (lf 3441009)) (node (lf 10805829785) (lf 58829979639883) (lf 69826438324327) (lf 139271)) (node (lf 3020251173) (lf 1531274456545771588) (lf 141304224522429) (lf 102264782405656))) (node (node (node (lf 1433735) (lf 139652339056726) (lf 1433735) (lf 1433735)) (lf 1414164371881811994) (lf 2089119) (lf 3342663)) (node (lf 1677910025) (lf 1613893) (lf 59930565173291) (lf 3219847)) (node (lf 99517145063587) (lf 6241787981) (lf 131407411994831) (lf 14228185172)) (node (lf 4228243499) (lf 118761685827734) (lf 141304359002353) (lf 117659019165736)))) (node (node (node (node (lf 73733) (lf 102266795671606) (lf 73733) (lf 73733)) (lf 132503030833321) (lf 1794139) (lf 3547567)) (node (node (lf 10134659219) (lf 139654620758136) (lf 10134659219) (lf 10134659219)) (lf 68723570810925) (lf 811075) (lf 3359067)) (node (lf 1946378261) (lf 56630687883331) (lf 7584194637) (lf 10201636888)) (node (lf 8486322021408760414342) (lf 13893198023) (lf 132507192074449) (lf 12080021521))) (node (node (node (lf 1630343) (lf 128655343566906) (lf 1630343) (lf 1630343)) (lf 103366241058964) (lf 68725718556749) (lf 3227927)) (node (lf 117108257235091) (lf 8523341883) (lf 1612349146651181094) (lf 3506535)) (node (lf 2214846491) (lf 1477224663142137864) (lf 1135037413930401964) (lf 14630821978)) (node (lf 58827831861283) (lf 6107603027) (lf 141303956185305) (lf 15704342545))) (node (node (node (lf 1679517) (lf 126458065109076) (lf 1679517) (lf 1679517)) (lf 434217) (lf 16980353229) (lf 3391797)) (node (lf 47832447049751) (lf 1144019320927797406) (lf 136905372803273) (lf 3359091)) (node (lf 2885984291) (lf 120410282221763) (lf 69826438291535) (lf 10201653272)) (node (lf 7315234853) (lf 1531274456545656852) (lf 139104060407996) (lf 119856968712216))) (node (node (node (lf 1695919) (lf 136354072559706) (lf 1695919) (lf 1695919)) (lf 12685107371) (lf 17114521807) (lf 3162443)) (node (lf 972865490711134344) (lf 5167980613) (lf 131407546245291) (lf 3441021)) (node (lf 810742502000967812) (lf 13758980293) (lf 140203773452495) (lf 14630838362)) (node (lf 11879702695) (lf 14564384969) (lf 17249067249) (lf 131952670539816))))) (node (node (node (node (node (lf 1204357) (lf 102266661453876) (lf 1204357) (lf 1204357)) (lf 16040452267) (lf 136903762043033) (lf 1157564759124410608)) (node (node (lf 663569) (lf 136354877866086) (lf 663569) (lf 663569)) (lf 105015911211163) (lf 1777873) (lf 3342673)) (node (lf 50031738740763) (lf 117111747289283) (lf 129758144315562) (lf 3383707)) (node (lf 56628540203047) (lf 14832738501) (lf 9372026984762097385646) (lf 16107044871))) (node (node (node (lf 1220741) (lf 126456051843126) (lf 1220741) (lf 1220741)) (lf 1482899) (lf 12765561280206010400794) (lf 3244301)) (node (lf 1220629) (lf 139100906021037) (lf 7181459491) (lf 3318163)) (node (lf 10805813403) (lf 127008023060679) (lf 110016824881924623630434348) (lf 12214255621)) (node (lf 128104447402121) (lf 1958095) (lf 132506789224625) (lf 12483436602))) (node (node (node (lf 7379382255801213173892) (lf 116561655005256) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 104465886920854) (lf 14832853197) (lf 3277089)) (node (lf 117110136316053) (lf 69823216705583) (lf 130857454854342) (lf 3178861)) (node (lf 1319071) (lf 7969930299079227113608) (lf 62129856929871) (lf 16107217008)) (node (lf 129204227498147) (lf 5839151123) (lf 140754200363224) (lf 16912449553))) (node (node (node (lf 647185) (lf 139652204838996) (lf 647185) (lf 647185)) (lf 8120606745) (lf 1794255) (lf 3391803)) (node (lf 118208171548823) (lf 4765294659) (lf 1117024664621465768) (lf 3252619)) (node (lf 2751766563) (lf 129207314768067) (lf 132507192090831) (lf 12214255623)) (node (lf 12685025453) (lf 990910679573102740) (lf 210015244632126) (lf 138548666662936)))) (node (node (node (node (lf 1335431) (lf 119858847760436) (lf 1335431) (lf 1335431)) (lf 8781505959783715651750) (lf 136903762026697) (lf 3219847)) (node (node (lf 1712273) (lf 136355146301546) (lf 1712273) (lf 1712273)) (lf 4094124085) (lf 2105505) (lf 3473749)) (node (lf 120409073885339) (lf 954875284410613892) (lf 68727060930667) (lf 3506559)) (node (lf 127004935774371) (lf 5436465227) (lf 1657386792662171696) (lf 16912449543))) (node (node (node (lf 73735) (lf 138550679928886) (lf 73735) (lf 73735)) (lf 1532067) (lf 120960977551514) (lf 3162383)) (node (lf 46731190542357) (lf 851282596235411612) (lf 195720318304324) (lf 3424613)) (node (lf 10805813397) (lf 8486466157489772093574) (lf 139104127639757) (lf 13422362629)) (node (lf 1044928033423917192) (lf 12396716465226540220432) (lf 9445818464107209818288) (lf 14228267092))) (node (node (node (lf 630801) (lf 128656283091016) (lf 630801) (lf 630801)) (lf 8120623157) (lf 139103053766869) (lf 3326245)) (node (lf 7822230220957683957892) (lf 140200551866527) (lf 130857387475110) (lf 3285391)) (node (lf 1302679) (lf 8560262142083443753096) (lf 62129856897071) (lf 16912523388)) (node (lf 129205167022243) (lf 51132995625029) (lf 208915598639164) (lf 92369177608216))) (node (node (node (lf 1433745) (lf 131955757547606) (lf 1433745) (lf 1433745)) (lf 8120508441) (lf 2089175) (lf 3350935)) (node (lf 7896026205551489900678) (lf 13624713411) (lf 1925227) (lf 3449251)) (node (lf 3557138469) (lf 5167996997) (lf 132507192058031) (lf 13422362631)) (node (lf 8707709976289488486564) (lf 1540278906820018198) (lf 17114718399) (lf 102265856147496)))) (node (node (node (node (lf 1597603) (lf 136351522422836) (lf 1597603) (lf 1597603)) (lf 97318524526761) (lf 14564270233) (lf 3449251)) (node (node (lf 5570207763) (lf 138554572243056) (lf 5570207763) (lf 5570207763)) (lf 8389107765) (lf 1153042465383121056) (lf 3424599)) (node (lf 981871590655615122) (lf 47834058006599) (lf 7315742765) (lf 139269)) (node (lf 127005338427555) (lf 7449731147) (lf 141303419363565) (lf 10201735192))) (node (node (node (lf 1122439) (lf 117660227125306) (lf 1122439) (lf 1122439)) (lf 3557072917) (lf 51133398294557) (lf 3326223)) (node (lf 83418980732527781374738436) (lf 1564735) (lf 195720318058532) (lf 3408231)) (node (lf 14832345237) (lf 1477224663142154308) (lf 1135039063399416012) (lf 14362001413)) (node (lf 32438747504683) (lf 16174948553) (lf 24831082578) (lf 14630920282))) (node (node (node (lf 1286277) (lf 139651399532616) (lf 1286277) (lf 1286277)) (lf 3691323417) (lf 14832804045) (lf 3244331)) (node (lf 47832447000599) (lf 1144019321196298414) (lf 136904835915977) (lf 3457393)) (node (lf 10805813401) (lf 58829979607107) (lf 61030076833839) (lf 1105937)) (node (lf 7315234859) (lf 1531274456545771540) (lf 140754468831452) (lf 109961363914776))) (node (node (node (lf 1695879) (lf 126458467762266) (lf 1695879) (lf 1695879)) (lf 1414163272302936090) (lf 17114554583) (lf 3375433)) (node (lf 720660063086346376) (lf 46734143692867) (lf 13355938164705535475786) (lf 3375485)) (node (lf 99517413531813) (lf 7315529805) (lf 131407411994799) (lf 14362001415)) (node (lf 4228243495) (lf 14564384981) (lf 17249067261) (lf 119858042454056)))) (node (node (node (node (lf 172037) (lf 109963377180726) (lf 172037) (lf 172037)) (lf 1080961229026328720) (lf 51133398278171) (lf 3383707)) (node (node (lf 10403094675) (lf 139654889193596) (lf 10403094675) (lf 10403094675)) (lf 68723570810909) (lf 811043) (lf 3391835)) (node (lf 6241361947) (lf 56630687948871) (lf 7584194605) (lf 11274616837)) (node (lf 1384489) (lf 1695947) (lf 141303419347177) (lf 12080783412))) (node (node (node (lf 40134926082057) (lf 131953878499386) (lf 40134926082057) (lf 40134926082057)) (lf 1499191) (lf 68725718556701) (lf 3277079)) (node (lf 117108525670547) (lf 8523341879) (lf 1612345298024710182) (lf 3359083)) (node (lf 4228112411) (lf 128106595147973) (lf 1135039063399170220) (lf 15435874309)) (node (lf 10994520702001000833058) (lf 5704933443) (lf 140754200363224) (lf 16107044881))) (node (node (node (lf 1679533) (lf 128657088397396) (lf 1679533) (lf 1679533)) (lf 434201) (lf 16980353181) (lf 3424565)) (node (lf 84022336846697872777953286) (lf 4228358193) (lf 136905372803241) (lf 3391859)) (node (lf 6644129827) (lf 129206375243971) (lf 69826438291503) (lf 11274616839)) (node (lf 11879686315) (lf 120960776315076) (lf 2089087) (lf 126454038577176))) (node (node (node (lf 927837191354318982) (lf 138553095848026) (lf 927837191354318982) (lf 927837191354318982)) (lf 12685107355) (lf 17114521759) (lf 3195211)) (node (lf 972865490711117960) (lf 5704851525) (lf 130307900137643) (lf 3473789)) (node (lf 1368103) (lf 14832738507) (lf 140203773452463) (lf 15435874311)) (node (lf 12819243183) (lf 16711885015) (lf 141304224751857) (lf 136350717116456))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fb2450c2530f45 0x31c1f148a384d6 0x229e06083e2914b 0xfd2454c1950995) (w 0xbbc28048ab81d2 0x22be30b86fc915b 0x18c403548b18b96 0x183437a86309167)) (q (w 0x61c45ac00500d6 0xa5c2e648b7830a 0x18245dc51b1173 0x16ea297c5310a5e) (w 0x1a4c45ec61f0dd2 0x19863838660917f 0x14c30486f30c45 0x2cc461c0051183))) (q (q (w 0x182400248c5815a 0x231e2a184bc8c13 0x1896029860f0c49 0xaa429746318c62) (w 0x232e22980609193 0x2306002816f1181 0x1a4c466c61f0d11 0x23461f683d7119f)) (q (w 0x12bc469c6190d61 0x235e36c86ba91ab 0x22de06e80db116d 0x236635686fb0dd5) (w 0x1fa46dc3810bad 0x1c1c35f48dd841a 0x126c28984f68d7f 0x126c28684f891bf)))) (q (q (q (w 0x23761d288dc91c3 0x183c306849d0009 0x236e1bf88da8c1f 0x170a471c3bd0b6d) (w 0x239e2fd88e58832 0x12ca474c4990961 0x1c1c35a48eb85fe 0x23b630285be8d6b)) (q (w 0xc7c1f548ef89a2 0x1bbc38548f18786 0x19ea47ac69711e7 0x187c332467b8c36) (w 0x194e37386528ccb 0x1ba247bc4990965 0x1c1c38248f98d6a 0x1a2a47ec6e911f7))) (q (q (w 0x1b6434748ff8df6 0x240e1ec89018d62 0x1a42482c6010b85 0xffc2e246918c36) (w 0x242620185be920f 0x1be2485c3f90b85 0x15ac2f8490d8df6 0x244614885ce921f)) (q (w 0x7c489c3bb07b1 0xe642f049158046 0x146c474491787d6 0x190637a86409233) (w 0x1bb248dc4e30b89 0x13742df46ed8c2e 0x247e47985e2923b 0x1ab2490c53500c1))))) (q (q (q (q (w 0x1bec32e46ad8df6 0x248e18984ba8cbb 0x1fa492c3ff0b85 0x22f438249278412) (w 0x24a60ca84c8917b 0x24ae24c854b0979 0x12ea496c499097d 0x24c62a5892f8932)) (q (w 0x1c8a499c8af0d19 0x14cc49049358442 0x8c01088f69243 0x24e647d86aa926f) (w 0x172a49dc55d0bc1 0xbb4196493d8a36 0x97c49a8726927f 0x24e42f0493584a6))) (q (q (w 0x250e14982749283 0x184e03586130c6d 0xa4431bc51b0b99 0x251e18d84ba928b) (w 0x186438649498942 0x1aaa30cc6b10bc6 0x10642e246b18d6a 0x253638386929297)) (q (w 0x1a5a4a7c8cf07d5 0x23d41f546978dde 0x254e15f85e492a3 0x172c4aac8fb0ded) (w 0x187c38285ea92af 0x251a4acc6ab0a96 0xafc2f1495b8a96 0x257e47f86ea92bb)))) (q (q (q (w 0x19e2247c48f01f9 0x1bb42dd46798db2 0x258e45e85e492c3 0x18544b2c6eb0b75) (w 0xf644b4c68b12cf 0x1ccc4b4891492d7 0x16cc10085a892d3 0x25b610d85b08b67)) (q (w 0x17824b7c8d90b75 0xfec1fa49718a82 0x25ce2da88ea87f7 0xc3a465c4551195) (w 0x65c2644975870e 0x6540d849778ade 0x1764231892092f3 0x16c158497b8bb6))) (q (q (w 0xdf418742b18566 0x1bcc33e42b385de 0x179e15e85e68cfb 0x4241ab83531185) (w 0x6f42128423020a 0x24041ea43578372 0x1be24bec2ff095e 0x25fe2e5896792ce)) (q (w 0x12bc4c0c8b10d5d 0x261614b85ce9307 0xfaa4c3c5130b95 0x182c30449898636) (w 0x182e17f84ae8c13 0x262e26d826f0f35 0x26361dd80b107ad 0x1eaa311c62300a5)))))) (q (q (q (q (q (w 0x1e8a4c7c2ff09b6 0x2c4489499184aa 0x264e2aa895c9227 0xfba4cac17f0355) (w 0x18c4035499781ae 0x183637a860c8c63 0x126c4ccc50d095d 0x267626c81b29337)) (q (w 0x17024cfc5130b99 0xc0425749a18bfe 0x175a4d1c49b0a2a 0xbf425749a58c06) (w 0x269e2aa84bc85fb 0x1aba4d4c31b097d 0x6842c748af915e 0xf6446686dc8343))) (q (q (w 0x267a466c3bd11c6 0x155425d49ab915e 0x26be35584b0935b 0x240a30ec61d0ce1) (w 0x1f12338c60b05fe 0x126c25849b184da 0x26d622485da9367 0xf5a4dbc96f0961)) (q (w 0x25bc47549b98776 0x26f62a285e09377 0x26fe046808912f1 0x1eda4e0c3bb07a9) (w 0x1e8a4e1c43508d2 0x1b742db49c58442 0x271e35586dd8c3e 0x163a4e4c2ff07a9)))) (q (q (q (w 0x35c1f649cb842a 0x273e4a686e8939b 0x1ecc05383bb11a1 0x3fc07648d181a2) (w 0x22c044806d0eb2 0xd1c4c5833081db 0x2240388759069e 0xbfc3d5498b811e)) (q (w 0x38c3cb898b13a3 0x262e17a80ed002a 0xf544c580ff01dd 0xfb4349861f0d12) (w 0x22c044806d0eb2 0x3be06887b30776 0x3bc349c5c30f89 0x1a6c1f640ef91a2))) (q (q (w 0x1214077461b8c36 0x26e2077c7af0862 0x12142e148d1929e 0x9b407e8796929f) (w 0x1f144c5c08b0112 0x3be24080ef129e 0xbfc1f588cf07a9 0x1b7a467c3bb0636)) (q (w 0x16dc4e9c6950df6 0x275e147827493ab 0x61624c81850979 0x9b43cb80e901f9) (w 0x254a4ecc08b0112 0x264230fc61f0e0a 0x3bc4c8c48113b2 0x2766130879e81df))))) (q (q (q (q (w 0x1c2c4edc6ef0d71 0x198e377866293bb 0x120424280ef0d25 0x1a4e0c184bc81df) (w 0xc9c26b84030699 0x12ba4efc08f0112 0x1a2c4e449e18a16 0x1c2c2f046158c2a)) (q (w 0x1e8a30bc6b90c2e 0x1782345c7a70452 0x101c2e149c9917a 0x150c25084ba93c7) (w 0x3bc1fc894e93cb 0x279c4c887c493cf 0x279e4aa85e09323 0x25542e749e98b96))) (q (q (w 0x27b606380fe93d7 0x1c1638287070da1 0x3b24f7c40b0b7d 0x1e8c3cb80e3018e) (w 0x120412a826d1316 0x3b64ec899101de 0x173a4c5c0d107d9 0x102c2e149918526)) (q (w 0x3b43e280ef13b3 0x22420989ec81db 0x121407640ef8116 0x27c628d84ae81db) (w 0x12ea4f9c3470f55 0x1a6435dc6d90d76 0x27de18d89f587d6 0x1e5a4e8c41713a1)))) (q (q (q (w 0x27ee20689f984da 0x1baa319c63300d5 0x17824fec5bb0c2a 0x152c18d89ff92a2) (w 0x280e28689b29403 0xf52502c31b125d 0x1b5a4afc5bb12be 0xaf434546d78db2)) (q (w 0x185c498468b857e 0x24c44ee85e4940f 0x178447986e09413 0x282e2a588f38b6e) (w 0x1a62506c8fd0bc1 0xbfc19b4a0f91ae 0x284e2a085029423 0x285624c851b0c15))) (q (q (w 0x1e7a50bc0a50229 0x1aec3864a198442 0x1abe37786ae8d77 0xbfc1ea88b10d19) (w 0x1a36377868c9163 0x27c2458c51b1161 0xc6c4f94a1b8932 0x27ce04780890626)) (q (w 0x18fa50ec2150b25 0x1ac06f86350d9e 0x1b3637986cc8c7f 0x287e013802b07c9) (w 0x28862db89d307d5 0x288e01381351241 0x1ac625d86b1095d 0x1b8a1b5c2ef06d5))))))) (q (q (q (q (q (q (w 0x1bcc31748d591aa 0x16dc4e989cc8c5f 0x2896095842e93a7 0x289e24c849b1105) (w 0x8ce00a80170465 0x1702514c78d00fd 0x235447145958b2a 0x15c42d848d585fe)) (q (w 0xb342f848e38436 0xec4934a2b8ae2 0x1b7e36f85b6924f 0x25f2516c4df0b81) (w 0xa4441e497d8932 0x17402f82ae945f 0x117422f80609463 0x118c23080609467))) (q (q (w 0x1ae648f86b888c3 0xc6c2dd89cf07e1 0xb6403c82d6923f 0x17402d853a85af) (w 0x273e162827485b3 0x14de29b805f0a71 0x163c2e6890d0da5 0x28d624c84bc8a73)) (q (w 0x14e251bc3c310b5 0x15542f04a398a36 0x242627189089477 0x1f6251ec9550b99) (w 0x106c2e34a3f81ae 0x5944ca4a4189c6 0x183630680049487 0x18da522c50f0b99)))) (q (q (q (w 0x1b5237cc6fb0df2 0x12ba523c58f12c2 0xf0c1f54a498b6a 0x14c353862a9497) (w 0x18be317806a8c57 0x1a9e295852d00c1 0x1b02526c1c3041d 0x1bbc32f46c18df6)) (q (w 0x293e02180fe8cbf 0xd32362c6d90d89 0x15d428046d98086 0x1c142f14a5186ca) (w 0x29560ef821e94a7 0xdaa159c02b0565 0xa40bd436b86fa 0x5e6014817882f7))) (q (q (w 0xc420bec02902f9 0xac18543118056 0xc3e015830e8617 0x87a0cec03b0339) (w 0xe4078421f811a 0x66e01d819a81e3 0x2372075c03901d5 0xdc02348dd807a)) (q (w 0x11601b8044808f 0x33a0acc08b02b1 0x9c06640cf804e 0x32e01380ca819b) (w 0x1221dcc08f0771 0xac1864049806e 0xcb601e832c861b 0xcaa197c03d065d))))) (q (q (q (q (w 0xf4198432b807a 0xae01589748663 0x24fa4bac4d9137d 0x23452a493f807a) (w 0x2d600f80b494ab 0x1021d7c087075d 0x21c1d6401d803a 0xc8601a83208083)) (q (w 0x62a0c4c0330311 0xc406f418b8066 0x5c6010817081bf 0x54a05bc01f016d) (w 0x150c4a440838106 0xeb601888b682a7 0x12358c4990d61 0x18a402940058c22))) (q (q (w 0x189e31380528c23 0x1aa029c62d00a5 0x1b8c2db406b8c6a 0x18b637085b68c53) (w 0x1a6a2dbc6e50b6d 0x1aa435046358d52 0x19b6339866c8d37 0x199a339c7070d39)) (q (w 0x1bec34f46678df6 0x1a7e37d86de8d3b 0x1942316c6ef0c59 0x1bd432a46518de6) (w 0x19fe37a867e8cab 0x18f231cc6e70c71 0x1b9c325463d8dce 0x1637380048c97)))) (q (q (q (w 0x1aa308c6cf0c21 0x19bc327406b8d9e 0x14e33780528c9f 0x6201cc0390031) (w 0x1c4c00c407780ee 0xb601680188cdf 0x6201bc0370031 0xf400c403b8076)) (q (w 0x1ce0398018807b 0x6203ac0750031 0x1d6400c46a18eae 0x1b3e3be80188d53) (w 0x6236fc76d0031 0x1e0400c46e18ec2 0x1b963ae80188dc7 0x62373c7650031))) (q (q (w 0x1e1400c46ef8ee2 0x1bd63ca80188de7 0x6237dc78d0031 0x1da400c47078f22) (w 0x1d5e3ba80188e27 0x623acc7790031 0x3403f40198f12 0x3e007807e801b)) (q (w 0x72008c01100fd 0x11a00ec081005e 0x940224047804a 0x1260128048808b) (w 0x19ba03fc1fb14a9 0x1c54016401b8036 0x960128036805b 0x1aa201bc7190d41)))))) (q (q (q (q (q (w 0x1cf436741fb8e36 0x1a8639686de8cdf 0x1b8a354c7210dc1 0x1c7437246cf8e82) (w 0x1b8639286e68dbf 0x1bca371c7310ddd 0x1d4c37a46e58e8a 0x1bbe3a586fa8dcf)) (q (w 0x1c4a379c74f0e0d 0x1cd43ab46f58e52 0x1c1e39c87588df7 0x23a200cc7470031) (w 0x78c284471382d6 0xd9c17941e38a02 0x1c6626b85c48e2b 0x78c29f471b881e))) (q (q (w 0xec267472d8a02 0x9c11e4731807a 0x17408a40278052 0xbbc183872c8053) (w 0x77e0ef85028e6b 0x4de1f1813707bd 0x1ce613482510fa5 0x1cf63f682530f9d)) (q (w 0x22402447398e72 0x1d0618283468093 0x22323a2c2c50bc9 0x12ba3a3c51b0a26) (w 0x1d3e372874b8936 0x12ba3abc9531039 0x224a3acca270a26 0x52c08a475d8e96)))) (q (q (q (w 0x1d9628988928ec3 0xaf42f2475d8eba 0x269a3abc7570ed3 0xe41fa476d8942) (w 0x78c0e84771807a 0x78e03e839f0a12 0x133a3bac6a70a01 0x144c4144197832e)) (q (w 0x96c12c87ce8ef3 0x1fb413787d284b7 0x95437a425b84b6 0xe6c1d1834c84df) (w 0x11f423f80108efb 0x1e160e285048f03 0x1e263f5824f0fd9 0x1e2412c82651009))) (q (q (w 0x9ac13087ea84b3 0x1e3632088b28f13 0x1bac3c8c4990d3d 0x22de18083d48f2b) (w 0x1d144a4c69f0e11 0x29563848768934f 0x13e23c6c78d0215 0xd5e33986bf06ae)) (q (w 0x44006800f0cdd 0x135c2df466f8f6e 0x295e15c88308f6f 0x170a084c1091185) (w 0x13442e04a598826 0xb24163863094b7 0xe961d2832a8593 0x22d233ec67d0c45))))) (q (q (q (q (w 0xf261e583c9020e 0x18c21e5c1830ed9 0x182252ec7b90efe 0xf5252fc3bf0782) (w 0x1c42530c2ff0d1a 0x10cc45b47118cda 0x298e24e835a916f 0xc2c03082ef1449)) (q (w 0xf841f2840f0712 0x28960f6844f143e 0x236c217809f0ec1 0x287c512813500c2) (w 0x113c2ed85d703da 0x28961cf836a943f 0x12da532c52f0bb1 0xfc19e4a6782da))) (q (q (w 0x44006803a94d3 0x29b61dd862c94d7 0x140a537c3bb07d9 0x129431641c7838e) (w 0x126c43644a5877e 0x29ce17f84b694e3 0x25ce17f897307a9 0xf6253ac49b111d)) (q (w 0x8b43734a7785fe 0x1b744d74a798456 0x29ee1dd8874935f 0x183a0b0c16103a1) (w 0xbfc19c460f893e 0x204c2a2881494fb 0x20542a5881094ff 0x2a0e18086309503)))) (q (q (q (w 0xfaa542c9511275 0x235c3144a878732 0x2a2e27a81c09513 0xfb2546c555110d) (w 0x17321e3c093078e 0x26406f4a8f915e 0x1bba04cc3f107d6 0x3c35440df801e)) (q (w 0x110430886a29523 0x21742a588608883 0x2a4e4aa85e48d47 0x34008800f0dc1) (w 0x14942e64a958f3e 0x1c4a54cc295152f 0x75c1394a9b8a4a 0x140a54ec2950b9a))) (q (q (w 0x4a41f24a9f836a 0x4a404f80ca9543 0x6660cc84ce9547 0x10ba035c06b0c8d) (w 0x106c38c46478296 0x2a9e1dd83ea954b 0xfaa554c94d0ced 0x1aec49d43c5878a)) (q (w 0x1c2218cc55d0632 0xdf421746bb8df2 0xa4c35d85e48df3 0x2a2e0af8a8a8d77) (w 0xf82035c06b0105 0x12644454083889e 0x2ab618a83c49557 0xc2a19bcaa9066d)))))))) (q (q (q (q (q (q (q (w 0x23a2554c2ef06fa 0x686495851b0342 0x2abe25d85b507d5 0x2ac602080530d0d) (w 0x178a559c4a10d3d 0x3b424b4ab58a8a 0x266a047c08b011e 0x154c2f14ab785fe)) (q (w 0x2142c842c7858e 0x24e44de4ab9810e 0x10255ec99b1577 0x1e243ff4abf8d06) (w 0x5b45014ac184ba 0xbc41ce832a9407 0x2b160588a769587 0xaba563c44507c1))) (q (q (w 0xeec3f94ac983da 0x16fc1a083b89597 0xf9c24b839b0706 0x1f3a1cdc60108b2) (w 0x2b36482841904be 0xf64567c6910b6d 0x974566880095a3 0x19b43814ac19582)) (q (w 0x1bdc33984228cdb 0x2b4e08f8440959b 0x27fa56ac51b0ff9 0x29da18bc551062e) (w 0x7024ffc6fd0d1a 0x2da53bc15d03aa 0x29dc1394ad784be 0x1ff415e86ba95b3)))) (q (q (q (w 0x109235dcac104ba 0xcf43d44ac1877a 0xf7a56dc0870102 0xe8c49f4add85ea) (w 0x158c2644adf87ea 0x3c008803895c3 0x231e25088c695c7 0x5c2572c195035d)) (q (w 0x494315864d1172 0x2ae40ed815b06f2 0x24ac0d085cb0b9a 0x1b5c47484af126e) (w 0x1c3435789db121a 0x126428d870b0e12 0x56e2a585e10a96 0x2a5a0d0c49f0d3d))) (q (q (w 0x5a4460429d853a 0x230624f862c8c9b 0xe6a54bc9c7095d 0x5621cdc131026a) (w 0xe140a3c497028e 0x176c0f6839b00c2 0x272a1cdc4590bae 0x2ac2573c5e70e0a)) (q (w 0x172c14d829906ea 0x1ab43694ae98b9a 0x15142578aeb9396 0xf0c3164aed8936) (w 0x2bc635784ae95df 0xcc2579c3b7092d 0x43c217433185da 0xaa41c4806095eb))))) (q (q (q (q (w 0x113c2ed85d7054e 0xab40304af7943e 0x283c25f4af98556 0xfdc1f04afb87de) (w 0x2bfe129872895fb 0x1bda580c39f085d 0x146c00c4b038dba 0x9e15a8026960b)) (q (w 0x1b82122c245099d 0x1c57f822104be 0x106436f800b0012 0x2c00486010b86) (w 0x56c3674aff800e 0x6412e872109b2 0x1d4c2e185c50c0a 0x97c38e88e70832))) (q (q (w 0x240058aff0de6 0x88c013471d800e 0x16402b871d0e4a 0x16d41ec402795fe) (w 0x127424f860880af 0x1c761ff890480b3 0x1bbc11082550e51 0x2c0048007004e)) (q (w 0x1c9613086e08e43 0x1c01386ef0e42 0xf52003c00b0012 0x2647f869f0952) (w 0x172a005c3cf0d3d 0x1732004c90d0012 0x9f40e840278522 0x49409089b884fb)))) (q (q (q (w 0xdcc1ba89c08243 0xf3e36e86e886eb 0x2882174c2e906b1 0x172a1acc31b0932) (w 0x1564317472186f2 0x1ca630085da8ab3 0x17123a9c4a10b6d 0x12643674aff89b2)) (q (w 0x50e0a180f0960f 0x2c2621a8a931309 0xf5a585c20d05b9 0x173a586c3bd086a) (w 0x15c3054b0f886a 0xbdc4614b1185fe 0xce41c883ae85ef 0xf0434f4b13867a))) (q (q (w 0x85414b8538962b 0x2c5e1d385008a73 0xfd258cc3bb07dd 0x2b9258dc0e90802) (w 0x18042eb4ae589b2 0x2c7e30285c0963b 0x2c861b285670a01 0x170a591c2c30c61)) (q (w 0x2c9e2058b258bf6 0xfb2594c5550bc5 0x56c00c4b2b8786 0x2cbe26a8928965b) (w 0x2cc629282990b99 0x171a599c5f50be1 0x10543db45c789be 0x1c4c0b388c28f6f)))))) (q (q (q (q (q (w 0xbe4326471391d2 0x17dc2eb464d8602 0x17a616185e89187 0xab43008a330bb5) (w 0x1c29881fb0a5e 0x152c39886ce8a63 0x8841374b358a82 0x176a137c5310dde)) (q (w 0x15cc26745318bee 0x2cd60038b34966f 0x45259cc4591349 0x8ec3924b3b8256) (w 0x12243778ac70e4b 0x2cf62eb85dd0c02 0x87a59fc72507c1 0x78413e4b4183ce))) (q (q (w 0x2d0e1be836884fb 0x2d0c283899b0dc9 0xbd42dd86eb0d5a 0x1dc377872507ca) (w 0x9f459e8b390032 0x180400380750bba 0x16ea13ec4590bae 0x8ec06543cf879e)) (q (w 0xf7c1f284110477 0x7b429d82d90612 0xd0c0d686a88e4b 0x4d459f83e504ca) (w 0x14bc370817d1682 0x176c0f6872504de 0xec03a802503f6 0x1c2c4845904fa)))) (q (q (q (w 0x12bc2658b06835b 0xec01e82f50686 0x126c1e74b07800e 0x1aa426d86ce9673) (w 0x2cf62578a670932 0x1bc42dd86010ddd 0x12341a68b3d11a6 0x32409a86e10bb6)) (q (w 0xf84285803d004a 0xf7c1c4830b05ea 0x2cf6003827d08b2 0x1804377896f1335) (w 0x6439286e50bb6 0xc2c59e89210a5e 0x7ec1ef82f50712 0x2cf6003845904fa))) (q (q (w 0xe241854b3f8912 0xf9409a823a9683 0x2cf413e840d1682 0x8ee22c8b3f0bb6) (w 0x288c09a852f0e49 0x176c11d834307ca 0x116413e81fb167e 0xd22392c007167a)) (q (w 0x1bac3568b07091a 0x142c01281ad0b76 0x8ec20786ef04fa 0x1c01e8725167a) (w 0x288c2d185da835b 0x1ab458383e50692 0x6b400c85bb0dd6 0x1c9411d840f0dde))))) (q (q (q (q (w 0x9f42858459167a 0x1c01e802503f6 0x4e4096828a835b 0x7ee00388c8825b) (w 0x18211dc0070a5d 0x1c4654061800e 0xd26003892084fb 0x1a9a297c00712f5)) (q (w 0x1c51945a3800e 0x118600384608d4f 0xf2392c0070e61 0x1c3b8403d800e) (w 0xee003803a8e63 0xe203bc00700ed 0x1c0394039800e 0x1dc6003877480e7))) (q (q (w 0x29aa03ac00700e9 0x1c1cd4775800e 0x23260038a648737 0x2be2465c00715c5) (w 0x1c57b4921800e 0xb9e17383c4800f 0x32a1e2c2130c61 0x3436f497b826a)) (q (w 0x1b7e3cb800f0022 0x28ce0118021096d 0x3c00680110de9 0x148c17e4a658f46) (w 0x64e0c984c885fb 0x29ae11d82ad0bb5 0x176c2eb82a90691 0x4fc08f878c95c7)))) (q (q (q (w 0x17623c6c4290846 0x117c3538349054e 0x183c34f4ae395c6 0x4fc04a81f91166) (w 0x108c56085e5072e 0x4e403043978d3a 0xfe41ef4af78716 0x2c1e34d870e95f3)) (q (w 0x2abe35a894d155d 0xa8e15082a300c1 0x13da0e7c1cf0a0d 0xa4440e4b3d8a1a) (w 0x2d0e1118221167f 0x1ba447d868b0bc9 0xd34198834e8d17 0x1a2e34585ba8663))) (q (q (w 0x1e9a5a2c0c707c1 0x2740784b478446 0x17925a4c0ff01fa 0x1eca5a5c3c31292) (w 0xffc0474b4d88de 0x2d463568694969f 0x2d4e46986ff1171 0x1f325aac113085d)) (q (w 0x18042fd87c902b6 0x234c37f88ba96af 0x2d6e12f8a9496b3 0x27da5aecb570f75) (w 0x10d42e54b5f8776 0x2d8e28d898296c3 0x12c25b2c4890b5d 0x12242eb4b678a26))))))) (q (q (q (q (q (q (w 0x2dae29489a496d3 0x2db62dd88d90965 0x188c16082c30ab1 0x1f325b7c5e50bc2) (w 0x3b42eb4b718d16 0x1e8c0588a1881db 0x253434889cd07b2 0x2dce1dd86ab0d66)) (q (w 0x5943dd899d0f35 0x12bc25b849904d2 0x23404482ff16e6 0x10543d580ed0a16) (w 0xffc3d984190f2e 0x236047840b0f5e 0x14224cec0b10ce1 0x29c5884b7383a2))) (q (q (w 0x253453780d101ee 0x1bac37486ad11fe 0x16ec285808b0112 0x10343d987ab0f5e) (w 0x9b43cb8401082e 0x23c076808d0f8a 0x1f142fb8b70811b 0x1eaa046c08d0c02)) (q (w 0x2d5c3dd89df1162 0x1f245a786050f82 0x19bc21a83bd011a 0x1ecc4fc87c508ca) (w 0x1f24037806d00e2 0x23ec48b40ed811a 0x56c3dd40f7929a 0x245e134879b12ea)))) (q (q (q (w 0x1f243cb85fb0f9a 0x1f1430287c1011a 0x97454a49df93f2 0x1e5c4ef88a093f3) (w 0x1a5c4e689c493bf 0x1e9c15e85e50e16 0x1bc5ad87970446 0x1e5c1dd807100da)) (q (w 0xeec30a47a781da 0x28664c28a188c2b 0x1e8c50c8a610df9 0x270c30a8695139a) (w 0x2343e484150f56 0x23c07683bb0f2e 0x26c43d387cd13be 0x270c3e440ed8f2e))) (q (q (w 0xeec4fe4615811a 0x10643e284170f56 0x18545a680ed011e 0x29c06880f88c2b) (w 0x2244f989b907de 0x253437588ff0116 0x257a3d3c5bb0dd2 0x17ec3e287ab8776)) (q (w 0x2d344e889b18c2a 0x263c4df49b981da 0x9543d1826b0f36 0x263c3d387ba931f) (w 0x1f144d882f51372 0x3b45a683bb0bf6 0x8441e246158c2a 0x1f244e18614878b))))) (q (q (q (q (w 0x2d1c3cf4615811a 0x19bc21a89851222 0x1bc036807108ca 0x3f23d3c08d0f92) (w 0xeec04580891316 0x3f404e80ce8f77 0x22c044805501fe 0x22648687a680ab)) (q (w 0x1a5c04487bb0f65 0x1f342f2870b0e12 0x22607684190c2a 0x15404482bf1389) (w 0x1f3407683cd0832 0xbec1ea40558c2a 0x27143cf4089887a 0x22e3e2826104aa))) (q (q (w 0x10fc2e7405580aa 0xfb2076c29b019f 0x1f1230ac5e50282 0x1ebc047840b13f6) (w 0x243445d408f80aa 0x25d45ae479f8e12 0x245c450479b8f36 0x9743cd87a28f4f)) (q (w 0x1e5c0778a950492 0x1f1430287c10f4e 0x1bc03680710d16 0x1543d7808d0f92) (w 0x17ec0454055811e 0x15604780550f9a 0xcb2036c5290bad 0x294c4e5406f85e2)))) (q (q (q (w 0x12f2045c54500e3 0xafc24c81830d72 0x23e28f8622811b 0x178a077c2c30bc9) (w 0xeec36e432d93d6 0x1e5e52483d48d17 0x28d2065c0150195 0x7de2af85e303ee)) (q (w 0x1e5e47f86ad0f2d 0xd1a3cdc0a70479 0xeec45843479246 0x58e0b1819a8f47) (w 0x1dd23d3c2930b99 0x1544934775801e 0x1ffc0ca88868f5f 0x4400787248f67))) (q (q (w 0x1b3a3ddc055001a 0x154007800d0022 0x1be1ce806e8f83 0x2a2a0b0c20302c1) (w 0x12844d641d783ae 0x78e1d381e28f8b 0x29723e4c49b1679 0x8d435d47cd8e7e)) (q (w 0x1936010864c8d77 0x16062c0807d0b05 0x160e02a812900c1 0x2bb23acc4ef0eb1) (w 0x1543ba48a18a1a 0x6c248bc20b0eeb 0x14043a3492383fe 0x3437949278a16)))))) (q (q (q (q (q (w 0x25d602a800f0022 0x262e168857b0be1 0x2d8a4c7ca8913c9 0x12ba4d6c49905fe) (w 0x3446549b18932 0x285440448cb80aa 0x26e640a880b1022 0x20fa4dfc0a30229)) (q (w 0x9743f649c38a36 0x20724e8c249138b 0x172a4efc7ef0496 0xeec4be49e59606) (w 0x27ee18d86b093e7 0x1da44034a1985fe 0x294e2aa808c9493 0x1da252ec90d004d))) (q (q (w 0x2a260138a6192aa 0x2a2e18d85550d61 0x17aa4f3c9e7130d 0x6ba576c69f0e12) (w 0x25540134b11831e 0x187c37b4b3d8bce 0x2d1e0ad88148c3f 0x1ca30fc61f0b95)) (q (w 0xb1412140e181c2 0x1bf434689c08487 0x1e563ca85ba969b 0x201a5a7c5551025) (w 0x12643054b578522 0x26fe0a489be96b7 0xe761ce82f106d1 0xc6c0a98a0f07e1)))) (q (q (q (w 0x15453585d6941f 0x3400886a096bb 0x7425b8c055001e 0x2dd62838501040e) (w 0x1825bbc44d085d 0x115e02a845708b6 0x66a19bc33707dd 0x2de626584c70416)) (q (w 0x2a4204ec09d01d5 0x140a075c0550022 0x8f2548c0550476 0xa8a0f5c1ed03d6) (w 0xafc44c42a380aa 0x3c3c086ee96f7 0x1e0602a847f08fa 0x1e0423f847d0019))) (q (q (w 0x11ec514478180aa 0x37a514c05508f2 0x2d9a06fc0550022 0x4cc1f04b678936) (w 0x11340304133818e 0x7ea226c05508a2 0x15411d41fb80aa 0x18602a80608477)) (q (w 0x11a228c05511b9 0x154022404780aa 0x9f602a827c808b 0x14ba1a4c0550691) (w 0x154511452f80aa 0x168e02a85a291bb 0x1182353c0550d4d 0x154008446180aa))))) (q (q (q (q (w 0x3602a800c8023 0x1dc2007c055001d 0x15450f477180aa 0xe6e02a839a943f) (w 0x2482464c0551191 0x154003492180aa 0x288e02a8ae2800f 0x2bda535c05514d5)) (q (w 0x15a4006405580aa 0x23f42f34ae38ace 0x2bde2a2861891fb 0x288a5bec2611019) (w 0xbd41f34a238c06 0xd4e1a9863087cf 0x2dfe15482a700c1 0x3a5c0c57f0be1))) (q (q (w 0xe9426541cb8396 0x14cc49043a58992 0x21aa299c5db0bae 0x1db25c1c86f0a96) (w 0x1f4a3b6c5550c2e 0x17125c2c26d04aa 0x14c25c3c4e3081e 0x167c0f7453188b2)) (q (w 0x156c2ac4b898b4a 0x156e1dd8a208ab3 0xf825c5c21b0b59 0x87a5c6c40d08ae) (w 0x87e0d881af03ca 0x44006800f0e0d 0x2e460988158971f 0x12c2325c64b0c4d)))) (q (q (q (w 0x1b9a5c9c50d15d6 0x125a5cac00d0022 0xca42674b978772 0x2e6e194803c9733) (w 0xb4c072c0e5048d 0x2e7e24283de973b 0x22a626d83231151 0x91a5cfc489173d)) (q (w 0xb4c0084ba18322 0x15c45994ba385a2 0x19b633682749667 0x2bae501850d15d5) (w 0x2e96116822b0359 0x8f2084c1050211 0x8945cd4ba782ee 0x5d45884ba9844e))) (q (q (w 0xf541de88689623 0xdac2174bab9382 0x14d42ec4b019602 0x12844c745358556) (w 0x2e560078b94931f 0x2eb6444843510ed 0x2ebe286849b152d 0x1dc603083610ee1)) (q (w 0xeac09281d90881 0x163c2c685cd0b96 0x205c12a880483b3 0x21bc4cd886c9763) (w 0x217c55e88609767 0x2af44484bb590ce 0x2db25dbc897113e 0x24e42574bb98936))))))))) (q (q (q (q (q (q (q (q (w 0x22225dec5e51777 0x2efe44f88910eda 0x21425e0c8a11105 0x20c25e1c8850636) (w 0x2f16401881b0496 0x2004417824b1031 0x200c132881a978f 0x2a344474bc9913a)) (q (w 0x16ec46c875c951b 0x1d6246cc89d113e 0x221c44d8b291272 0x2f243c48bcb911e) (w 0x204c0b687fa9793 0x289c5e6c4b30eb2 0x17925e8c6af179f 0x1fa25e9cbd10e16))) (q (q (w 0x2f56401883104ae 0x1f403d847905b5 0xeec41a4bd7845e 0xeec4374bd9906e) (w 0x128425e4bdb90c2 0x204c0a98808897b 0x22425eec811101a 0x1d1c2574bdf9336)) (q (w 0x2f845ef889697c3 0x2f861a183e097bf 0x21d444589a910ad 0x4a609481149353) (w 0x10ba5f1c15b107d 0x2f960a88013022a 0x2f9e401826b1139 0x28e25e5cbcb1139)))) (q (q (q (w 0x226410a85430522 0x227c44588451126 0x1745f24be99006 0x2f9600b830f0566) (w 0x140a5f5c25d102d 0x1f525f6c20d040a 0x200a5f7c84104ce 0x1ad44634bf184d6)) (q (w 0x20c43ae81830d56 0x227c44588931132 0x2f0444241839006 0x95441846b58ff2) (w 0x1f925e0c89d118f 0x2e165c2882d04a6 0x1d1c448850d112d 0x1c2c3578bde97e7))) (q (q (w 0x2f7e51381830bca 0xc2a5f2c22f17c9 0x454094805d17c2 0x2f9400b80131602) (w 0x283a5f0cbed00f2 0x2f840074a0f81ae 0x2f125ebcbd702a2 0x1d725e9cbc717a6)) (q (w 0x2d6640d889916b2 0x2f5a5dec747177a 0x17c15a4bd7845e 0xe0c2d742b580ba) (w 0xd041c1831097c3 0xc4400a802897cb 0x1d7444f4029861a 0x2fde0ad889497eb))))) (q (q (q (q (w 0x225a5fcc7470b99 0x2f224ccc8911332 0xadc2f682d70442 0x16bc26984e109ba) (w 0x7fc1068be505ea 0x3ea2f6c0790052 0x56408a89bf013e 0x2f943038497024e)) (q (w 0x10bc01483450686 0x2d0c5de41278566 0x1abc486899917f2 0x8fc2f2870b0e12) (w 0x135c2718a2717d2 0xadc17a82d7024e 0x10bc23480790052 0x27c09441278566))) (q (q (w 0x10bc2f68126813f 0x266c44c41278566 0x22744b781299126 0xb5e59d85dc82b3) (w 0x10bc0938079014a 0x11a416d41278566 0x49e09385ed82a2 0x2d0e13082491059)) (q (w 0x49c1598285085d 0x2f262338010824f 0xcaa5fdc5551111 0x121c5b24bfd85da) (w 0x2c0404f8ac696cb 0x8340ff8b6517ff 0x49c0a8846905b6 0xcfe19f8bfc9803)))) (q (q (q (w 0xc141f080c100e9 0x289c2728bbd0686 0xcfc17a8bb7099e 0x102c5ff4bbd80fa) (w 0x8246008465177a 0x2f5c15b82db041a 0x826234812702a2 0x2a2a5dec9fb1115)) (q (w 0x214c43888870a26 0x2042545c88f1136 0x12240414b4f969e 0x82458085d7013e) (w 0x2c02093c12702a2 0xb52093c127050a 0x2524594420980fa 0x1f52600c4a117fb))) (q (q (w 0x300e5ec8837139a 0x21743ec8a0f10c1 0x217c42c8821108e 0x224c2878898941f) (w 0x301e4ee87c4980b 0xeec250854313e9 0x226443a888b0636 0x20624fac89310ae)) (q (w 0x302e4008c0984ba 0x303641d854b107d 0x1ffa53fca7f1035 0x16143dd4c0f97d6) (w 0x22241e588008b0b 0x2d521e5c891105e 0x1b9a1cfc00d073e 0x2ca2608c6ef12c6)))))) (q (q (q (q (q (w 0x8342804c1393ba 0x226c5fb8886982b 0x2fb40934bf7913a 0x30664b180de982f) (w 0x1d22f6cc170bd9 0x161a60dc20d115a 0x1dc60884dd09ae 0x17bc1d38011061a)) (q (w 0x5445aa8c1b0a02 0x49c5eb82b70566 0x92440a45878bda 0xa1c2834c119056) (w 0x3062143caa9085e 0x1f0260cc6e700ee 0x137426b801902b6 0x1dc37386f31832))) (q (q (w 0x2f5c15b8287060a 0x17b460b839f024e 0x49e234858702a2 0xaa413d86f900c1) (w 0x17b409385dd054e 0x24342e58998824f 0x1eac44d427b8d5a 0x260a143c86510e6)) (q (w 0x161e5f9839f944e 0x2fcc2e58a9302b1 0x10c415b84850b5e 0x2db20acc1ff041a) (w 0x2224400876d0346 0x2edc24d84d309c2 0x564448889f1136 0x26644ac888882b3)))) (q (q (q (w 0x2fa45138587112e 0x56426e84e309ae 0x5445e48431056e 0xac5f282f508d2) (w 0x112409383870622 0x2d8c44a41a3824e 0x2fcc13d45879136 0x17b62c3896504f7)) (q (w 0x1b94289896f0e95 0x28a4008800f001a 0x65426746f992ea 0x49c22281a28edb) (w 0x5c0f180108347 0x30540a884450056 0x68e0d181270856 0x225a0f1c3a70021))) (q (q (w 0x2154439888902a6 0x2f7440a49599122 0x219c594885c9307 0x112c0304a2990be) (w 0x21044c888169527 0x2f5e015812696db 0x2f5a2f6ca270bd9 0x5ea5ebc127088a)) (q (w 0x13841854be9845e 0x22644f8889e982f 0x119c0ac801093e3 0x724283415982a2) (w 0xb3423c80109837 0x161a0acc159183b 0x5622c3c88f0936 0xe1c1888be505ea))))) (q (q (q (q (w 0x68c5eb8151024e 0x78a0acc1270892 0x78e5f688ad02a2 0x78c093844502b1) (w 0x7fc0f7415997ae 0x137418541ff840a 0x2fa61118be8983f 0x30861c38445061d)) (q (w 0xadc13e822917bd 0xb745f481fe9847 0xf2a0ffc229054e 0x289c1cf827b0d6e) (w 0x8a40ff818317e6 0x135c60e8c230862 0xbd418884dd09c6 0x5440ac8127070e))) (q (q (w 0x11140d18bd703c6 0x15544464127824e 0x15144414159910a 0x28ba0acc1590a96) (w 0x2ee20d1c5cf130e 0x3408a41e382da 0x11e423d86f8822b 0xa9e227802a83ff)) (q (w 0x2f2a16ec2bd1079 0x210a1cfc841057a 0x22bc4c343cb857a 0x11ee449889f17ea) (w 0x3fc113814301f5 0x9545a188048287 0x15543ac88888df3 0x23ec2f285e105ba)))) (q (q (q (w 0x16ec37586e90d5a 0x285c2174bb9873e 0xdac5ebc46b1797 0x2d1412c4bf588ce) (w 0x24e43a54c1d84b6 0x226c41685130e8a 0x96a49cc841111e 0x96e49c8c1d081a)) (q (w 0x3084185805d17e9 0x2fd611e87889273 0x27c0098179056a 0x10bc02f805d0ec2) (w 0x11ac233836b061e 0x30842358bff1842 0x1d642aa8940856b 0xad4447889b110e))) (q (q (w 0x134c27082f517ce 0xad623489390686 0x17743b082271461 0x2aa4185842f00ba) (w 0x1d8249cc2b5054e 0x52c04f40a5814a 0x20e5808083013f 0xacc217805d0149)) (q (w 0xd0c04180a5861e 0xad615a82a71272 0x1b8435482650ddd 0x884115822d1273) (w 0x37c1328a949283 0x14025ffc00d01d6 0x307655484eb0ac6 0x1bba611c09f085d))))))) (q (q (q (q (q (q (w 0x1840e386a904d6 0x1d20e3c0c90182 0x2fe03081d1017e 0x72c05f81c517fd) (w 0x37a0e3c503038e 0x179a612c0eb04d6 0x3ec39c4c2793ba 0x1742178c23137e)) (q (w 0x71a4dfc30f0566 0xc241f08c2306ca 0x25041a28343137e 0x30920e3c2b5183a) (w 0x71c2b48ae30ace 0x2d920e3c46b056a 0x14140e883e10436 0x191c3b0801315c6))) (q (q (w 0xdf4186842f1846 0x305c270805d00be 0x71e61082b5038e 0x9da0e8c1cb0a05) (w 0xafc40e42b58526 0x159e01580a48613 0x2506580809f07c1 0x13b41a185671842)) (q (w 0x136c2f644ed838e 0x17b621883870616 0x17824dfc3bb152d 0x2ec2571c1591776) (w 0x56c4154bb19686 0x307602e8a169777 0x25040a583430616 0x13b42f680a51602)))) (q (q (q (w 0x2dd2052c1c705ea 0x17c28386470396 0x2944015830f0566 0x15dc0a581148057) (w 0xc2c2808b7700ba 0x136c528802b1552 0x3c50d80188057 0x25bc00689750f82)) (q (w 0x3c5968b94822b 0x27c20a5c9750f82 0x340a541cb9556 0x20ec3a288268297) (w 0x93c13387d289db 0x140c10184ce8bdb 0x88437a42038aee 0x306435d82c50dc2))) (q (q (w 0x340078b71172a 0xcfc0e3802b0406 0x294234846508ce 0x14041038506858b) (w 0x140c0e280be8e8b 0x2fe3a2836103a2 0x7160978607092d 0x1840b980a100e9)) (q (w 0x82c10081ab038a 0x1d141b083e1017e 0x30843a282b30296 0xd0c1a283410296) (w 0x119c16284e509ce 0x11ac0e380a508d2 0x2fe60e830e814b 0x10bc05f8b690105))))) (q (q (q (q (w 0x294153846706d6 0x2fe601881c8107 0xc3c159805d1795 0x2ffa0b9c0a5054e) (w 0x119419f802b0406 0x308c1b0892108ce 0x20c2eb8489158e 0x29415381730bba)) (q (w 0x2a4448b81aa8057 0x7a40f0802b09ce 0x2aa4030834503ce 0x2b1c611813506c2) (w 0x17742eb848908ce 0xa9c0e3808302e6 0x1c92015c46b014a 0x257a041c7bb032e))) (q (q (w 0x5c2052c96b0246 0x94441641738c96 0x262441341978ffe 0x7d40e041ab903e) (w 0x1f7a0e0c27704ea 0x1b820e2c86b139a 0x8ac11686a10d76 0x4ac50b41c794f2)) (q (w 0x2dc43b48b9483eb 0x82e130881a8407 0x219a13bc365162d 0x301401342c594f6) (w 0x20ea187c845113e 0x295c4224343857a 0xdae33d86da868b 0x2052051c0a30071)))) (q (q (q (w 0xd0a325c83f0d76 0x232c12346a18aaa 0x1a8416e46db8eea 0x10345a246a18bca) (w 0x232e15e88328e4b 0x27c62aa88f9128d 0x285e1488297100d 0x255648889550bcd)) (q (w 0x28e2488ca611221 0x9744054a1b842a 0x204252bc7f314a3 0x201a530c7f904ba) (w 0x94441849df93be 0x9444024a799006 0x2aae35d8a7b8fd6 0x2c5e3f586931009))) (q (q (w 0x52a4fac9f510cd 0x11ac233822500ea 0x102c56380c108d2 0x206a596c02b0ace) (w 0x277a5b4c80304ba 0x2cb45b481c71556 0x71e234802b09c6 0x71c4efcaa91845)) (q (w 0x159c2058ac71842 0x13744ef41c78056 0x102c5638c21038e 0x1d2a0e3c02b0ace) (w 0x135c4ef4b2d8d5e 0x30842058ac7038e 0x2320e3c02b0ace 0x225c400882f0a96)))))) (q (q (q (q (q (w 0x1cc0a545679112 0xf825b4c07500ee 0xa9c58e4b759846 0x1dc2015c02b038e) (w 0xafc41641c78aca 0x217c5298820854f 0x208a5e5c85d0fe6 0x21ac3fa886d14a6)) (q (w 0x300e0fb863097ff 0x3016447826b0ff5 0x1d403b80730229 0x26ac3ac41158dde) (w 0x16ec25089f09357 0x2224439889110aa 0xaa4f8c89b113e 0x6ac4114c198446))) (q (q (w 0x291614b8a44983b 0x20aa612c2bf104d 0x1cc2c24b7b96f6 0x83a2c2c07500ee) (w 0x78c3724c29834a 0x78e37786e10d52 0x1b9a615c4d70619 0x30b600c86e5157a)) (q (w 0xacc5aa8469045e 0x7fa617c02b05ea 0x20a0d6c075035a 0xcfc0d6800f0afe) (w 0x20e17a847708f2 0x133a0d6c2f51859 0x6b20ffc3a3074e 0x4440898083045e)))) (q (q (q (w 0x20e0158c2f1602 0x2d5411782f503c5 0x20c26984d51552 0x2992041c02b1832) (w 0x8c449c41118492 0x141a089c02b1832 0xc2c5bb81ad8512 0x44c26d830d1552)) (q (w 0xac11780830056 0x93c12386f48107 0x20a20f1c0390076 0x78c370424f857e) (w 0x28940f1cb550dde 0xc360158c19024e 0xcfe44789ab1135 0xc3223cc1590bc1))) (q (q (w 0xcfa186c02b045e 0x227a377c28d0f12 0x1fea49cc8931356 0x141a5bbc7f90aaa) (w 0x2e52616c42f0502 0x71e0e3877112e2 0x44c60b837d03c5 0xac60c8127045e)) (q (w 0x45611881148227 0xac11782f50bba 0x4520f1c0830226 0x30b41be8b7f045e) (w 0xac08981e305ea 0x71a041c30d0106 0x191c60f805f00ba 0x1aac47d807700ea))))) (q (q (q (q (w 0x3064370816d11ee 0x1aa426886cf05ea 0x13745548b5509be 0xac11780830056) (w 0x135c1188b6880bf 0x6b421741139552 0xac11780830226 0x20c58e846900be)) (q (w 0x8a452986f480bf 0x1b9437386cf0d52 0x8bc26884df16aa 0x1b4c0ec4113944a) (w 0x1ab437183cd0dfe 0x1d3c26b8c2b11a6 0x1b9c2a2850f16d2 0x6c01b86f30032))) (q (q (w 0x2d5417a841d0dca 0x44e089822f144a 0x144c18d85410d61 0x17e437186cf0be2) (w 0x1d3a08ac4dd09a2 0x45400c850f16a6 0x1b9437086f30e0e 0x2d540898477045e)) (q (w 0x49c2ee82f5144a 0x17c041802b1832 0x20a412687e08107 0x24345fc89988227) (w 0x178438587090d5e 0x456513893902b2 0x10ba0d6c5f91455 0x20c02f8a2504fe)))) (q (q (q (w 0x1d14008402b8056 0x2a2a02fc64704ee 0xbd411488d90df2 0x81c5f080608107) (w 0x254c41441c78386 0x78e37c833e83b3 0xac177805f0105 0x86437781ee8107)) (q (w 0x1384030817b0386 0x119400880830606 0x43c00b82f508ce 0xbbc217864700be) (w 0x7fa041c2230056 0x9de008822902c6 0x9dc10c81c703dd 0x440cd81fe838f))) (q (q (w 0x7f4267419b802e 0x66c2b785af04ef 0x71c03083830452 0x9fc00b817b05da) (w 0x191c217810f09aa 0x20e041802b05de 0x20a0cdc2551145 0x70c5e440838446)) (q (w 0x5ec18180611712 0x7ba0bdc01709d6 0x26220e3c1c31852 0x220c436830d8776) (w 0x26ac5fd437d90be 0x213c45f837c8707 0xe0e1c189c886fb 0x2d3c2aa82971111)))))))) (q (q (q (q (q (q (q (w 0x2a2c1be83831392 0x18418388d908ca 0x13842338011038e 0x166c09382f502f6) (w 0x83a0bdc2230b4a 0x78c23380110322 0x166c093833f0f12 0x78e17a828d0b4a)) (q (w 0x83c0bf89ab177d 0x119c232801106fa 0x78c1518303060e 0x5ec1468281067e) (w 0x166c087812705ea 0x92c416417b8b4a 0x8a412c88170ffe 0x20c0bd84d50446))) (q (q (w 0xbbc02f8647085e 0x26f45bd40838056 0x1d2a0bdc5e503b2 0x78e44788951576) (w 0x83e5e0822116b1 0x78a12cc2291761 0x8845e0817b117a 0xbd40418bf304b2)) (q (w 0x11a401582ef00be 0xbbc217827f0bba 0x14340f140838056 0x17820f1c88f112a) (w 0xa4449c42598d42 0x962140c845113e 0x2ee41404259917a 0x66412d42a385ea)))) (q (q (q (w 0x2f9c23380110ade 0xbb418882a309aa 0x10bc00a876100ba 0x20c177864700be) (w 0xe7a12dc2f50056 0x1384140817917ea 0x5c17a825b09a6 0x16c3238b3b1846)) (q (w 0x17c21780150ec2 0x5e6015808305de 0x24342e6874b145d 0x78c2dd86eb0d5a) (w 0xbd45db8bf3041e 0xbbc041805f02f2 0xb5a0bcc4690056 0x20c0bc842f0c8e))) (q (q (w 0x20e01582ef002a 0x6742d3859d1499 0xc1c114849700c2 0x134426f80170816) (w 0x15540ec41798c0a 0x1c2c612819d8bc2 0x2f545e38bd117a6 0x125c20c82290446)) (q (w 0x137c17a817917ca 0x11ac23380110c0a 0x10bc087846909a2 0x1a2c355417985de) (w 0x2f1c5e68bcb17fe 0x170a0ecca270452 0x49c3a281790916 0x44041860505de))))) (q (q (q (q (w 0x5e6015846b08ce 0x10ba0f1c40b16e9 0x13740f180298052 0x20c0bc82ef08d6) (w 0x20c30285d70056 0x1d2c53387fa82f3 0x7bc100827683c7 0x70c274827f17d2)) (q (w 0x71c14681148387 0x70c26c82170b02 0xbd4182830700c2 0x56c5bd411585da) (w 0x1ad45ef85670387 0x1d2c40941838306 0x2fcc38586af03c6 0x5ec5ac889e838f))) (q (q (w 0xbd41148223038e 0x2b8c4fa41e388d2 0x138c26c8bf3144e 0x5e417a811503c6) (w 0x11a4232842f021e 0x4402f81270106 0xac177864708ce 0x20ac12687e2822b)) (q (w 0x119c235801083c7 0x83e205894083df 0xa210bca2715e1 0x8840e3402980f2) (w 0x135c0c1828108f2 0xbbc17a802909c6 0x17c041820f03de 0x4540bc802b05de)))) (q (q (q (w 0x9fc59d402988d2 0xa42ee842f0c8e 0xa6015801505de 0x1d140f7402b9842) (w 0x20e01580290856 0x11ea08ac4450051 0xbd414582a103b2 0x11942168431024e)) (q (w 0x15bc103808308d2 0x112c03082190b5e 0xac0f784850906 0xa41c3831109c2) (w 0x24340d14127822a 0xa1c23d85e10e12 0x1504093846908ca 0x10c417a82190b5e))) (q (q (w 0xac0f781150106 0x112c0308483090a 0x21ba015c029070e 0x11ec3d5886d157a) (w 0x11940158bb50b0e 0xa421882f508d2 0xa422481150106 0x137422283108057)) (q (w 0x20e0158029070e 0x289c23c827b0e11 0xc443a284d708f6 0xbd4610844503de) (w 0xa421583870862 0xa422480830056 0x784283402988d2 0x20ec4c9881c8057)))))) (q (q (q (q (q (w 0xd12041c83d108a 0xa5c40b4115857a 0x5e659686fc824f 0x60e44387c5111d) (w 0x2a4a0d1c44507bd 0x3406f41c7888e 0x7664ab85e281bf 0x81e42a831b10e5)) (q (w 0x178a107c2a71139 0x152c612421982b2 0x96e2f285e116f6 0xeba13bc4450e49) (w 0x9ee19c833b06e6 0x284a140c29304e5 0x1c2c13985e3036a 0x1a1c13d42878cd2))) (q (q (w 0x30c11e427b8c26 0xe607180388543 0x20a071c6c50e19 0x179c40340838bce) (w 0xa9e2f388348547 0xb5e41d85551079 0xba2181c16d16cd 0x76c09283950cfa)) (q (w 0x1d644cf88df06f2 0x1c2c35789e716ce 0x178438486c1121a 0xcfe2aa89c885d3) (w 0xdf622486030a65 0xcfc1c1c26b0ff1 0xc0429184ae867f 0x10fc09085ce872b)))) (q (q (q (w 0xe7e0768b228243 0xebe17a89e10051 0x30120d1c4090345 0xa7c067433f867e) (w 0x10b61b0838c819f 0x12fa23bc44916d5 0x26c223dc0350066 0x243435685230e42)) (q (w 0xd84223838c8907 0x157c51a438d8a56 0x120c1cf41818302 0x7dc2f28447921a) (w 0x243446b88fb1662 0x1bc437483bb01ee 0x11942dd87f50dd6 0x1fcc3cc875f0e3e))) (q (q (w 0x1772245c26b1002 0xe4425d44bf9242 0x3ae00680ea8b03 0xe0c19f84770915) (w 0xa40d184ea8707 0x4bc563448b8706 0x168c2268409092e 0x122c296859f0b42)) (q (w 0x4be275833f0706 0xcfe54d88af1661 0x21c424c83bb0d3d 0x21043b4870908ca) (w 0x4bc44388630446 0x157418f84ba8707 0x13ac0d183828917 0xb041cf43838052))))) (q (q (q (q (w 0xe0c0978c0e873f 0x12ee55986b68707 0xba42f089dd0305 0x223c2aa87c30e92) (w 0xdf440b4183910e 0x2faa275c7ff04ba 0x161e09787ff0446 0xe0c2cdc50b1511)) (q (w 0x4bc2c388411136 0xe0c09784ea8707 0xe0e1da838c825f 0xcf21c6c2611015) (w 0x206200ec01d06ee 0x2d6c432433d84c2 0x721dac88910aa 0x18841ee85270162))) (q (q (w 0x23fc3cb86790d92 0xf041df800514be 0x257c0b486eb0de2 0x126417f89bb0b76) (w 0x222442a88651032 0x74200ec74d0f1e 0x5943cd41d18ad2 0x13ae052862a87bb)) (q (w 0x74659081d1001d 0xed22c3c29d0c45 0x98440943b592de 0x188c52f86dc8b3b) (w 0x14ac01483828b3f 0x168645e87688707 0x4bc2d2c4e11066 0x111c37545a78446)))) (q (q (q (w 0x1cac3b587a50b76 0x157c3b485af906a 0x126418c85e10bca 0x16ba310c8bd03a6) (w 0x2b6c23d85250592 0x120c33c88d70c16 0x8437586f10d5a 0x126417f89bb0b76)) (q (w 0xb243b488348593 0xc642f085e50abe 0x18408c88bd0932 0x4bc27083830c42) (w 0x1792164c5a70446 0x16ec37488fb0686 0x1792164c2230592 0x16ec37488fb0796))) (q (q (w 0x111a164c2230592 0x1dbc397890d053a 0xf2e42388090f52 0x182c56d81dd088d) (w 0x24dc24c82ff1376 0xf2c23d838d0d5a 0x23ec0fb893b0bca 0x1bc4374867911ae)) (q (w 0x126427085bb0dd6 0x1b2c52f84ea83ef 0x741bd85270d8e 0xbfc4dd816f02d2) (w 0x215443283b51032 0x7dc3a6878f0f8e 0x13840cf85890932 0x16d4044401d89de))))))) (q (q (q (q (q (q (w 0xe4c50841f785fa 0x188c36685610732 0x17842f281f903ee 0x19e447d829d019e) (w 0x1ba435688ff121a 0x20442dd86eb0de2 0x1cfc426885d1112 0x1624164801d0f72)) (q (w 0x76277812f09c2 0xc34164c46510e1 0x1da438586970727 0x218c42084e110a6) (w 0x297c34f43998446 0xa7406781690c46 0x1ab448688eb072a 0xe4c42943b58932))) (q (q (w 0x205c1da869510c6 0x214c44d88630732 0x1d243c587c3110e 0x7609784e1003a) (w 0x88c27082611011 0xe4e09785a5025e 0xa45548af50b45 0x50407a827a8733)) (q (w 0x20343e8831b123e 0x3d624c847b0f3a 0xcea13dc2290bd9 0x21c04087b10636) (w 0x24ec13d80f48103 0x17842f281f90b12 0x204413387de81eb 0x19e446b80f504f7)))) (q (q (q (w 0xfdc20685bb0de2 0x1384222839907be 0x740978223117a 0x8745b240f58726) (w 0xf9406485a300c2 0x292219dc44507be 0x12641d7833b04c2 0x1ab41c185e10a82)) (q (w 0x4bc2dd83430dd6 0x22f407a85e5003a 0xe4e12f87e481eb 0x205c22283df081a) (w 0x7422283990446 0xe6609784e101ea 0x47c4a182b7048d 0x3441d68441105a))) (q (q (w 0x2ab41f8881716da 0x5fc2a08a990676 0xebc17e892d128e 0x1a5c4ed890d0cce) (w 0x1da438587090d5e 0x21c418d83991082 0xf3420e838308ca 0xc643e18749003a)) (q (w 0x214c44d88870932 0x7609784e101ea 0x26dc07ac1db0b99 0xba4603433b8a4a) (w 0x213c174c5550bc2 0xba21c1c72f0f52 0xba643687370f62 0x5fc15b82471051))))) (q (q (q (q (w 0x24b42f28aad075a 0x253449b80810f8a 0x1ab433c88d711f6 0x34437586f10dd2) (w 0xba418d891f0b76 0x20651383830632 0x261c4cf812516dd 0x243447d82fd0676)) (q (w 0x16ec37586e90d5a 0x1dfc39f884d1106 0x27c451380810f72 0x4bc270801d08ca) (w 0x60c44d4081883a 0x7620e801d0102 0xbfc56d408188ee 0x288c12c41838f5a))) (q (q (w 0xb2200ec081003a 0x28ec38589db128e 0x221c429888f0aaa 0x13840408a27003a) (w 0x15a43c2401d825e 0xeec41040818b46 0x4ac58083e4825f 0x1b42eb834911ba)) (q (w 0x263212cc44f0a5e 0x1d944bf42e98d12 0x227217ec89f113a 0x9b43f4434992c2) (w 0x12c452189a88707 0x1bac37886ad11ae 0x2d121ccc88b0932 0x20417e43ad8822)))) (q (q (q (w 0x10c4215844b038e 0x206233846b172a 0xe620e3c01d17cd 0xf7c0238b650a16) (w 0x1504162820b0e4a 0x253455783af1312 0x16ec37586e90d5a 0xc6c44e84990102)) (q (w 0x215c445846510ea 0x11ac5ca821b09c2 0x2060e3801d08ce 0x82a0e3c8dd0bad) (w 0x74040889d06fa 0x21bc0ad8872803b 0x21840ad88648103 0x164c16f85e485fb))) (q (q (w 0x23ec07b85cd15d2 0x1ba41dd890d0dae 0x16ec43586eb0de2 0x146c42e873f0f72) (w 0xdf613087d085bf 0x56c1ccc2611029 0xf2e1308810876b 0x1efc44b833b088d)) (q (w 0x17842f2854b0abe 0x1ab449b890d0932 0x235c47d847b0916 0x16ec37586f10dd2) (w 0xcee24c82fd0102 0xcec44282df1111 0x2fdc272833308ca 0xd040a342df803a)))))) (q (q (q (q (q (w 0x9dc56383df0192 0xcf219dc409088a 0xb7c19d83cb076a 0x743038bf709ca) (w 0x14c352844285bf 0x9c111884480a7 0x2264486833b8a36 0xcf600e82df113e)) (q (w 0xa7c1bc800b0881 0x5bc48685cd0b96 0x1f2c20e833d1036 0x24640e5851b0ea2) (w 0x1ab444f801d1132 0xb7c44584990dd6 0x2e00e8bf70b76 0x20aa0e5c1eb0899))) (q (q (w 0x954414429f84aa 0xcf613687e285bf 0x174c1a0c3b30859 0xde62248b5d1242) (w 0x105c0618157149d 0xa41bc85dc8187 0x20a1bcc4490476 0x5641108223117a)) (q (w 0x2e12041c0c306f2 0x2c04183b58442 0x20e00e84e709ca 0x2a1bcc0c306f1) (w 0x83c5fe43f18892 0x119443883bb0442 0x221c24c827710c6 0x20c0058379111e)))) (q (q (q (w 0xed400e84e509ce 0xaf414782868107 0xa1e11d85dc84ef 0xde62f3895d1039) (w 0x12642a583af068d 0x235c1a3c58d0752 0x1bac37886ad0dae 0x139c02185bb0a96)) (q (w 0xed600e84e5082e 0x1774215c50b0796 0x20c005801d0732 0x12644db442d87e2) (w 0x2dfc13b883e8887 0x741cc44478682 0x2654495444b8106 0x79c0f486f111ae))) (q (q (w 0x4d407f41e78b76 0x79c15781e982ae 0xa41a08b7f0796 0x139c02180830016) (w 0x105c225842d07e2 0x20c215801d09ca 0x11242ee41e78896 0xd9c03a442b8016)) (q (w 0x2e406f822f085e 0x43c09d846708d6 0x1b5c1a340b982ae 0x1c2c38686af13b6) (w 0x2e442085e7021f 0x105c215850b0476 0x139c021800b0892 0x2254443854b09ca))))) (q (q (q (q (w 0xb2205cc1e7003a 0x179c385862d0776 0x68c5bf88631082 0x152c24c80290682) (w 0x7a411d413b8892 0x2e402184170276 0x13940f38887112a 0x2e6005801d09ce)) (q (w 0xe641da850d0b39 0xf2c00e80830172 0x8a4107413b8106 0x43c2f38b291082) (w 0x13942738043082e 0x223c286888702b2 0x7409d88950172 0x1ba447d89bc8173))) (q (q (w 0x114c5bf85d8821f 0x55e22388148277 0x152c15185e717dd 0x23ec2ee8b7f02ae) (w 0xd042dd86e90dda 0x20c05c802907e2 0x9ec00e84e50016 0x16ea0abc0b90106)) (q (w 0x43e40a8813021e 0x20c00e815704c2 0x68e1c88ab082af 0x1f8a0f3c26d0fa1) (w 0xdcc0d141e984ce 0x2ae42c6893102de 0x235c49b88e91362 0x1bac37886ad0dae)))) (q (q (q (w 0x7a42dd81a38a96 0x8ec08c81e70666 0x20c05c81570a16 0x7a600e84e50016) (w 0x1a0c32882550311 0x5a40f983910082 0x163c2c689311256 0x1b5c46b805111d2)) (q (w 0x1bac37881a30d5a 0x142c0cf833d0b76 0x55c0f48159021e 0x20c05c84e70666) (w 0x20c13d801d09ca 0x2e41c9410f8172 0x20e0878083102e 0x8ec22a81fb0bb5))) (q (q (w 0xe0461183e48173 0x175c15289210712 0xf3a087c44f0bb6 0x222c24c889d058a) (w 0xeb41c1415788ca 0x82c224889d02ae 0x7444e800b09ca 0x2b4326400b8106)) (q (w 0x17e1b3805e803b 0x17c2041c22f00e9 0x5a62b8815785a2 0x20dc4198bd91311) (w 0x270c2e541899076 0x7a65ed869e8347 0x7ce006800f1609 0x172c2e782911385)))))))))) (q (q (q (q (q (w 0x5140a680fc84f7 0x51624c881081fb 0x21ba03dc07b0411 0x1ff20a6c86b0a86) (w 0x1fba104c82b04a2 0x28e2151c83f1396 0x21c2108c2110a9e 0xae433642c994da)) (q (w 0x7219ec291004e 0xc6c4c7401d8166 0x14e09180528683 0xd1e41082510fe5) (w 0x219a1b9c251105d 0x215a1c1c85f0aaa 0x206a1c9c84f0aaa 0xbfc3ae43ad969e))) (q (q (w 0x1ab438685e31452 0x289c4a386b711ae 0x21d42aa886c876b 0x14e02983d887e3) (w 0x2f3a1f7c9d507dd 0x144c59e442b85fe 0x20d442f88670706 0x14c4e0442d90ca)) (q (w 0x2b2c3fa405391fe 0x23ac1ee83d8888f 0xbfc36e86ab0d12 0x1fd412888228897) (w 0x114e12887ee889b 0x11563fa825d1019 0x11de3f8825d1011 0x13963f7825d100d)))) (q (q (q (w 0x50e06384130285 0x2112273c2511055 0xbfc54b44eb97c6 0x153e20a85c28a4f) (w 0x1adc28f851d00a5 0xeec17f8a0513f6 0x219c17f885680a7 0x158620583de8aab)) (q (w 0x16960148571888a 0x169e0ac85431125 0x16be44b854b113d 0x225c42a887300a6) (w 0x21422f6c74d0f8e 0x181e437886113e6 0x18863fe825d1029 0x1264326cb03004d))) (q (q (w 0x98c3e946518a36 0x28605080cc8cdb 0x17fc29a827d0a65 0x22e286808a819b) (w 0x153a13ec50d1395 0x2840f5454f8c02 0x7ae56783d48143 0x221233ec9cb0fd5)) (q (w 0xbfc0f546078c0e 0x1712345c49903d7 0x25243b446a1880e 0x9d2354c3bb0d4b) (w 0x8e235aca9d15a6 0x94c41544ad895a 0x10542e246c78fc6 0x1b2e17e88668d93))))) (q (q (q (w 0x225c2d78c271261 0x94c3e846cd913e 0x2162370c2490d9f 0x94c41846ed947e) (w 0x1f6412988208ddf 0x7160e288268df3 0x275a0f4c1e90e11 0x1c1e15e85e70e22)) (q (w 0x12f2388c0950381 0x1520c3c557030e 0x9fc0fa405583da 0x12f622783de84ff) (w 0x169a08ac2710229 0x5c5bc45578972 0x7ce00881f28b4f 0x2a120a5c0110295))) (q (q (w 0x102c1cd431f863e 0x5ee2ef817a8737 0xe5a389ca330e25 0xe041ce4397803e) (w 0x1eec102850917da 0x17c40a887af099e 0x15cc2fd846908e6 0x14d435385328e43)) (q (w 0x16242ab45338c06 0xe6e300839a8a6b 0x23a21cbc3bd072d 0xf5a2abc51f02de) (w 0xaec4eb40b38166 0x577 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696116740),(3,9445872513348911407301),(4,1878069770264944722),(5,1144050660432199899),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,106663500726277),(14,25692219556204164505796614),(18,106663500726409),(19,208915598770235),(20,129758010237125),(21,1062978718233239725),(22,106663500726279),(27,106663500726289),(28,873798943896707223),(29,106663836401810),(30,109414427410578),(32,1513254010252525640),(34,11275534473),(35,13423018121),(36,13423149193),(41,20605326119329350472211445822240456708),(42,15906611389),(43,1531278304836354068),(44,1751954682080706564),(47,1062978719441445059),(48,13691617436),(53,193132549993065123368197554182),(54,1153060609002922204),(55,126457461932231),(56,4685981961960506769449),(57,106663500832914),(58,106664373272722),(59,113812473921682),(61,113812272791734),(63,16107577515),(64,9298239994716450775126),(65,106665178685586),(68,12544348966810664149065),(69,572019282264178729),(70,572017632728244265),(71,117269973957713831009583108),(76,103373414358607431060406296),(78,819742003801809045),(79,12483518613),(80,8744711553576743436440),(81,106663500800151),(82,544982289659494429),(89,12544200348022960726045),(90,10182836931263069331474),(91,10182981046451145187346),(92,9445872506752915431611),(95,103371053738379729924456506),(97,905323042246467737),(101,878300893853974677),(102,1139547611097424053),(103,1711436583582212125),(111,1117005968963780728),(112,873787398823288983),(113,3137899),(114,855784545655709849),(117,927837192025522216),(118,208915598581789),(119,25636626463),(120,963870386419851410),(122,1711436585125650469),(123,1860056470931521615),(126,972882533544042632),(132,15121510078609214046209153087049875460),(135,1153060607526346933),(136,927841590474686517),(137,1053942378564239413),(138,139650191056955),(144,14021056788617881100317),(147,1116991672023973949),(148,13135225826743652696132),(150,995399983804268701),(151,954863182399823926),(153,7969952806079764340889),(155,118761551593629),(157,9445872506202220093627),(161,75263528436841002149552264),(162,126455917600820),(163,9445723876418527658136),(165,76776087785532470439821470),(166,8855473100950074122326),(169,13208377722364716834889),(171,1153061708312797359),(172,1080992568865448047),(173,69827377897575),(176,102266125508775),(177,100067236446375),(180,1153061708514123951),(184,10773132750418941878306),(185,1541591888941272553707278082113540),(188,209464213725252),(189,1720507014755827839),(190,98967590576290),(192,1612358492499599401),(193,1477297239432437777),(194,1612349146650828835),(195,1612347497383387183),(196,103371644043211582744248378),(197,10847144907794660253730),(201,1071984270166581417),(203,136351657033848),(204,1071983718196240559),(205,12215189625),(206,1720503712730832999),(208,27985068067),(209,14020606462192798892090),(213,103371643980144687702491190),(214,1148554810351902895),(224,777516413555760094552778883098),(225,76775644802409292737863743),(226,103371644043195086847918162),(227,9445872508950931808405),(229,8744752106866795258004),(231,1062978718233223331),(232,8892393622247377756318),(235,1342132618984276011),(236,4686036005156035461182),(239,1071986469458288813),(241,1080963976328511541),(243,98966248038452),(244,14131286942034057625698),(245,441403346722111561),(247,14698438830),(249,8855364992571938938989),(250,103916332368027),(251,13135613073079688339529),(253,1139541013624758459),(255,15503843494),(257,14094456499881630875806),(259,9298122893429356421191),(260,131953610522736),(261,139650057355385),(263,1144050657008746559),(264,563012082740985903),(267,1896144101419352132),(268,14094393464882962882622),(271,8855482086162989105288),(281,107214867447988),(285,139104127639708),(289,11437553315291882373142),(290,1071983718196306103),(295,1053942376886517823),(300,1153060609002791125),(301,14094456518576281403519),(311,76473302905768810835624082),(315,15496328000629222367285),(317,1711499812279394396),(318,1657386792662163497),(319,12684869787),(320,11585118262331840045098),(323,1139539913106489500),(334,208915598319661),(335,131953610137712),(336,846776246755106969),(337,111230030679463161708249146),(339,14094267337698205089876),(344,138551150198964),(345,14228742341),(346,11585118260682169860122),(349,1414162722144378906),(354,1144031967324389459),(355,1720444884227678255),(356,15533275520426828382293),(363,8634112156673470488634),(364,131957302050973),(366,1053944575909773375),(367,128655075254378),(371,188022327386179),(372,15200531495736849113113),(379,115708633899865784369771796588578694283268),(382,9298239993616939147348),(385,1603350194001715241),(388,837769594772381754),(389,112163609419970),(390,1540287703248707657),(391,114857324944418279247003774),(392,116561924391109),(395,4685981949314378358857),(396,572013784102199369),(399,572013783364026447),(400,12027736546106405347394),(405,963883583378350274),(406,4686036005154961473596),(407,1035945575865450695),(408,574473699433001613256558190728),(411,26297162202974379978555414),(413,14020669509838870388849),(414,563009331009085466),(415,68726389317673),(416,4169446102449175281737),(417,1035930177400258623),(418,1144016572148334655),(419,116560447733844),(420,231464245330046),(425,145655974592827369775372087065332959723524),(427,4605253625684767295239061072528333671166427140),(428,56630687973449),(437,3023177),(441,138550679928873),(442,1531271707766693965),(444,1720477324451766382),(446,98966248038424),(449,9371999948312939389012),(454,116560313131092),(457,9371999941715869622344),(458,1603350193397997645),(459,69293757475227655877804570510381678598),(460,131953475919984),(461,1139547611030266008),(462,119860459299015),(463,517250301749771223843806740208948506312708),(466,8560329699376322068646),(470,9371999958213174616116),(471,1603409575146987618),(474,42207735519534829207471050637644996670),(476,1080978823360118984),(482,2292105426830165765949484571869188),(483,188022326992915),(484,15121652085187000624538223610226065412),(485,126455917781094),(487,8120975442),(494,103366240018453),(499,990910679572709445),(503,441400597741617174),(504,9371999949412451016790),(509,968391031161823382),(533,881484038617951225741583229001),(534,76776087758500975728189524),(544,230284051237417362433687814148),(545,66527702081572),(547,963886879764799528),(549,6936790977129120153673),(550,117659959361622),(552,131404995747998),(553,102265856147511),(554,117659825143894),(555,14832804012),(560,139103053717676),(571,109963243749448),(572,1720507014756221055),(573,196819494387719),(577,229256563843149),(581,13208440770560141221967),(583,1157543861758902408),(594,231454378991683),(598,11363685279701645303828),(605,197369518678098),(606,1139531116745236676),(607,1139540462862434485),(626,102266662355002),(627,131953610063913),(629,9372026955617991974970),(630,14094348402495188885606),(659,486442641530699849),(663,1153060609002741948),(664,140204712829116),(665,16980517045),(666,1144042955796766823),(667,138554573168874),(668,4612194985665668489257),(679,16980582601),(682,1144030867007455301),(683,1603343596663513133),(684,117572721930475793989894150),(685,53881908928582),(688,136903963353284),(691,76171182108804999719936124),(696,136903896244420),(704,13208364209366475874383),(705,112161730027669),(706,76775645036653652596768914),(707,960756323050346804231322861572),(714,1153058409979699437),(717,130300651741243),(718,128654941036650),(719,68623383169010217694914527272777072644),(720,8523817019),(721,132507057873052),(722,1121526065225490645),(723,8560329690579893403816),(727,9372081028500267327591),(729,9445818463007429755055),(731,28723396690),(739,1153058409979510953),(755,210015244632123),(756,210015244632095),(758,5152356033650769403470551263690837),(771,594280739987771709756495724636),(772,14351864145614343290884),(773,1603340847549161545),(774,14499438098204019703812),(775,1769969080590188548),(776,14794631044877875544068),(777,15089787958356128956422),(778,14094852773211485650975),(779,24093122670),(780,196271349284926),(781,235851083300886),(782,3547457),(783,572025879401300023),(784,131953476305008),(785,14315015698961427202052),(786,14499483139698522718212),(787,14610163604140780027908),(788,28454961234),(789,14942204997467551956996),(790,28253634642),(791,14351918195407746891782),(792,1582216129875072045039775274549252),(793,14610172612439680614406),(794,3514711),(795,208915598811196),(796,3252501),(798,3252503),(799,1582161660512826952449269436645382),(800,3219739),(803,120960977551519),(805,8855274923878597517424),(806,563009333626552379),(807,3350821),(808,563012082741166139),(809,3252519),(810,3219755),(814,3416373),(815,3449141),(816,3383607),(817,3449143),(818,3383611),(819,3416379),(822,819738698689454121),(823,981897980142665818),(824,3984938119419493163028),(825,3383643),(828,3481929),(829,3514697),(830,111227816989079286699622452),(831,3219787),(837,463921344858964041),(838,3449173),(840,3514709),(841,13208364209366475661353),(843,3449175),(845,3514715),(846,3416411),(847,27985199186),(848,136904768675993),(849,8855473099851636269140),(850,69825565704251),(851,16980353196),(852,572011034584981563),(854,3416421),(855,3449189),(856,495455339551440964),(858,4237569003144745016688943907546247462828244996),(860,197370860912702),(861,1080956278068961333),(863,3383659),(864,3416427),(866,3481963),(867,131953610391664),(868,16712007881),(869,9372081028506172842068),(870,76776087785474189410484283),(871,98966247497780),(875,3481969),(876,70125667467947571359850649),(877,927845989125308574),(878,27716763730),(879,927837191354384408),(880,12080840759),(881,900826588974825544),(882,1053948976305422442),(883,1144020968852832382),(886,7896161310237211942935),(887,139650191573017),(889,1135013769598091388),(890,873798394140835894),(892,116560447602772),(893,954869784503271508),(898,3137905),(899,572017629775437850),(904,6369414459848786694576364610297875),(905,59152836567704570843141095777907113990),(906,1058466322244468931),(908,136904701575369),(909,136904701550793),(910,16980582615),(912,140204444573927),(914,120960574726297),(916,139104932823228),(918,9298240007917838893258),(920,972895730032459922),(922,76171182144862936817508547),(924,12215189656),(926,100066833661992),(928,65289853509024612403929224),(930,129758144315567),(931,131957099831405),(933,195720318378052),(937,235302669836370),(939,210019204644991),(946,1144042956669296749),(948,25636626491),(950,1071983718196240553),(954,113261375971486),(956,1053942376752324662),(958,1044953874698936456),(960,1148554258851151992),(964,12080971897),(966,470965917450381615364382445435432260993030),(968,27985240146),(970,8121016402),(975,210564866252853),(977,4612194975768654815305),(979,1711436585125765173),(983,113262516822174),(985,9150409311109021220904),(987,140754200355017),(989,1071983718733037726),(992,1035941175671111782),(994,1612358492768493638),(996,1630365194897940554),(998,569483248557709473859642834972),(1104,572019282264227881),(1106,972894630655205529),(1107,972894630655205523),(1108,1040442027928903849),(1109,972895730301067417),(1110,1071986469458452675),(1112,4612194975768520573001),(1113,14462598659850004201478),(1114,1582191371073917402547305542893572),(1115,1531273906789957709),(1116,208915598770229),(1117,208915598811189),(1118,3137657),(1120,28253503523),(1121,140204713017564),(1122,14124589081768713752801872549542674436),(1123,139650191573113),(1124,1153060608599883932),(1125,900822188578897983),(1126,441402796966182932),(1127,463921344993206345),(1128,3394592769464886411284),(1129,3481957),(1130,486442641933377609),(1131,3481959),(1133,140754468577483),(1136,1630365194897940522),(1137,77380661380308926557708457),(1138,17181909145),(1139,17114800281),(1140,195720318345252),(1142,136905372795096),(1143,136905372786904),(1144,1540287703517159503),(1145,69826371141714),(1146,3137879),(1148,3088743),(1149,3383679),(1150,207266465562683),(1151,3416405),(1152,2924885),(1153,1607831801718931476),(1154,16980582616),(1155,16712007895),(1156,1153058408234557609),(1157,140754200223957),(1158,3416445),(1159,1153061708514517182),(1160,69827377725499),(1161,12544177830023884349465),(1162,186922815889413),(1163,131405465313438),(1164,1603350194404778020),(1165,136903694819497),(1166,1153058409979510985),(1167,544992185599729686),(1168,139101912670389),(1169,8560149533948669902984),(1170,17181909207),(1171,1080994766009639021),(1172,1071984270166646953),(1174,196819494158374),(1175,196819964190790),(1177,3121493),(1178,204805),(1181,210015244574799),(1182,208915598811228),(1183,1035941177416278213),(1185,11585118262331840045082),(1186,208915598811195),(1187,13208364209366475923529),(1188,25703497810),(1189,16712007833),(1190,3383639),(1191,16711917784),(1192,210562315862086),(1193,25636626487),(1194,572025879535517755),(1196,886441239310459122617369034876),(1197,108203546837467422681391177),(1198,210015244632119),(1199,544986138151632964),(1201,8523817022),(1202,3407993),(1203,3121273),(1204,116556353429509),(1205,544982289659494420),(1206,77380144857964063808151721),(1209,13135613054937746448420),(1210,1135020367473262716),(1211,1085495069048692899),(1212,8560329682332281020552),(1213,851279295821291666),(1214,3984960641266122113097),(1216,196271215050844),(1217,886437612311621326649788104756),(1218,208915598639157),(1219,208915598762076),(1220,1540287703248683081),(1221,1153061708111470767),(1222,12544200349122673680409),(1223,508965588677836870),(1224,1711436584052023349),(1227,12617964804669589348377),(1229,195720653922372),(1230,32644613074284487991795737),(1231,208915598762044),(1232,139104932995304),(1233,195720251088973),(1234,139104396083420),(1235,572011034249224247),(1237,1035896640953155644),(1238,4612194981816304312393),(1239,59380205240356),(1240,195720318345284),(1241,195720318378020),(1242,140754468692156),(1244,881485852006824780469298503732),(1246,210015244656747),(1247,486442641664942148),(1248,1531274456680013892),(1249,1080966173539803194),(1250,100066832859189),(1251,23958667346),(1252,8523817070),(1253,1657386792662171689),(1254,1540278906819895321),(1255,11585127268431583174682),(1256,12215189557),(1257,441400597741494297),(1258,23019143250),(1260,17181909205),(1261,3449191),(1263,8117553790714981597333),(1265,140754200223897),(1266,563009333626634322),(1268,572025879535648860),(1269,210564866080828),(1270,7969952806079697199240),(1271,140754200363221),(1273,3984960641266256355401),(1274,628946084140262229471575736446),(1275,4058747620859629420617),(1276,927840490963058729),(1278,544986138151632969),(1279,1715918192775864340),(1280,4685981958110806949961),(1281,1603343596931948585),(1283,572019282465841222),(1284,572019281995808830),(1285,572019281996038226),(1286,25301082222),(1287,4868357730335917248893802712858708),(1290,13134644792563941941321),(1291,102266662002749),(1292,4058770141606545367113),(1293,563012083210747945),(1294,1657386792527724585),(1295,9445872513348911407290),(1296,53881908904006),(1297,16980517051),(1298,15705137349),(1299,15705358435),(1301,1153061708514156719),(1302,140754200436905),(1303,1053944575775555645),(1304,112712626946228),(1307,981901272838471763),(1308,563012083210747952),(1309,210015244607591),(1310,210564866211900),(1312,1153058407294771353),(1314,1711436585461702709),(1315,544997684701659184),(1316,1720477324317548596),(1317,188022595969094),(1320,116560312827945),(1322,27918327867),(1323,116560313516116),(1324,140754200207513),(1325,140754200436967),(1326,229256563884091),(1328,126455918166118),(1329,12175328524639866028107),(1330,927841590474686518),(1332,12101424440460393652249),(1333,9445872506752915439797),(1335,188022327517206),(1336,128657222557782),(1337,1603340846676647972),(1338,136355146301539),(1339,1342130966160039973),(1340,139650191917182),(1341,100067639099444),(1342,1477227411921223688),(1343,9372026982009962094644),(1344,8855473082259450224692),(1345,14124629654013445671652665942165471236),(1347,1540292101295194191),(1348,69827377856571),(1350,9150639029325103300719),(1351,196271215050812),(1352,1139541563380416668),(1354,927840490963058740),(1355,59380205240388),(1358,14020939695025891532845),(1359,130857723322411),(1360,990909029164490907),(1361,98966449619093),(1362,136904701452441),(1363,188022327517254),(1364,13624737989),(1365,8855256909480088035387),(1367,1860047126156468294),(1369,229255355883602),(1370,1720444884228071486),(1371,1603343596932210761),(1372,202317723713553),(1374,69826572542020),(1375,1747441190875791432),(1376,1558296054712672282),(1377,117661368910023),(1378,12544168821175697711129),(1379,120411020501140),(1380,1067457028019355804),(1382,1715922041670615114),(1384,441399498229973012),(1386,1080956277935153192),(1387,10182981060195308970002),(1388,777516413555769102302796169253),(1390,120960776314949),(1391,8486475169636829143190),(1392,1085496718383702182),(1394,9187518980837935972488),(1395,4685981961960506744873),(1397,508967238213476393),(1398,572017632392921150),(1399,231453775061079),(1401,9445818454210262933664),(1403,1607854893543809086),(1404,1121517267924459716),(1405,31133455808773400576704534),(1406,120960709206164),(1407,136904701575337),(1409,25569280082),(1411,3137883),(1412,4686035994709131247669),(1413,1144045709810909342),(1414,1531292598890307604),(1415,1711436583985127484),(1416,8560329681232299581576),(1417,101561870416186148748034056),(1418,229254751756307),(1419,886420080894709274208111444020),(1420,1540278907021344790),(1421,118210789040281),(1422,139104932954332),(1423,16712081640),(1426,17114800344),(1427,17114800341),(1429,188022595969046),(1431,1085498367583641769),(1432,25502392365),(1433,1148557009375183023),(1434,7158066364011812626543),(1435,1148547113099509926),(1436,8121049170),(1438,572025879535648827),(1439,837769594638147638),(1440,130305551278274),(1441,16644489269),(1442,990910679572979865),(1443,8855247873140889280564),(1444,65289890285396626838331528),(1445,572011034853433406),(1446,1715922041402204228),(1448,2924887),(1450,990912328102273171),(1451,837768495126519860),(1454,1153060608600146101),(1455,4058747620859629445193),(1456,1711436585126027349),(1457,563012082405703748),(1460,76776087785532469634416786),(1464,927843789497942074),(1465,71939757146614470372851874),(1466,8117553799512148492474),(1467,8634112146777865838632),(1470,117659824758870),(1471,139101912670395),(1472,1153061707843092655),(1473,8855473100951147896918),(1474,16644489368),(1475,136903493492905),(1477,72846562344937562890952873),(1478,117109532336276),(1479,963883581633183830),(1480,103914654646424),(1481,4169459615447818510372),(1482,1144027566728003710),(1483,633897843780831861713938219168),(1484,1071983719337189542),(1485,1040449724778561682),(1486,1148518521434792089),(1487,17248723140),(1488,855784546259771542),(1489,1148531167764930743),(1490,139102516691127),(1491,846776247359185044),(1492,127008023044277),(1493,12544767872495180750916),(1494,9298194960917522522197),(1495,62129588289604),(1496,16644489396),(1497,13135162773048992120900),(1501,8855256880340144021558),(1502,628943057840675982739585441860),(1505,8855473093253559672903),(1506,1144014372991205502),(1507,1135007173736464508),(1509,70730646904592900950057044),(1515,990912328102264988),(1516,963886880972759098),(1517,1080981572541087827),(1518,886435798775245886824387584052),(1521,8855274894738653503546),(1528,139649252049017),(1529,138554573144173),(1531,9372081032906099441784),(1532,1711499815500619836),(1535,70730646913600100204798038),(1536,572015983461023806),(1537,4259929638372363518329334689455885696635027460),(1540,138550545711145),(1541,138550546071676),(1542,8855473085557985108026),(1543,136351522816120),(1544,131953610621040),(1545,1616862092395864126),(1546,1062978718233256111),(1549,1062978718233223341),(1550,103371644043204984465670198),(1554,1035927978377003071)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475704,get4 s2475704 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475704 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b6620b83b70db1 0x16aa314c6c50c51 0x9743e746c589be 0x227a3acc25f0e9f) (w 0x17023aec8730d52 0x3c37d476189c6 0x1e1612f87d28ee3 0x34008800f0dc5)) (q (w 0x3400887708dc7 0x7d60fa842e8ee3 0x1c2448686670d69 0xaf4544876906f6) (w 0x219c432828f1222 0x1b1235ac7ad0e66 0x1da442b46c58436 0x13741db85b28e67))) (q (q (w 0x146c44c45b38c0a 0x142c39985b30d4a 0x1c2418680270406 0x1b7434f86350dee) (w 0x80e1dd875d0b6e 0x12352c25f0fd1 0x9cc11c862702ba 0xf041df83d1153a)) (q (w 0x197c316890d0cce 0x10fc3b4870b0e12 0x244415e828f087a 0x21d439b877710e6) (w 0x107435a82030f62 0x2f0c50588568407 0xefe1dd8a210636 0x11a4233846b0405)))) (q (q (q (w 0x97451687f28407 0x1cce20a8af28783 0xc3442b83930bcd 0x16dc34f86350e12) (w 0x85c385475d8776 0xfc415e82ff0bd6 0x1ccc3ae88751092 0x4c428585290782)) (q (w 0x8d42eb81ed055e 0x85e30084490bb6 0x1fcc3b08947108d 0x17ac38589db04ba) (w 0x219c43082bd0a96 0x23943ac43c190b2 0x97c3ed43f18ec2 0xfc630083f08eb3))) (q (q (w 0x125c20c83bf0eb1 0x85c1e083f10772 0x8d451882af0262 0x11242eb85db03da) (w 0x11a423382030c02 0x85e302891c8407 0x210c5f183b9882a 0x20cc18d855a877f)) (q (w 0x17a454143bf877e 0x23ec25785570916 0x1b5436886af13b6 0x20fc1d4854b0b1a) (w 0x1dac20a8733092e 0x180442287a50e56 0xb5c50c43c18a16 0xb5e28588350a52))))) (q (q (q (q (w 0x235c16b895b107d 0xf04419830d0d32 0x7b415781190262 0x112430085d70bb6) (w 0x211441a8235077e 0x80c41b8b7103e2 0x466234846708d6 0x21ac41d86a91115)) (q (w 0x466234811910ba 0x75a101c8f50619 0x2a74140862b0cb2 0x10fc384890d0cce) (w 0x244454485e5087a 0x222c44481f10686 0x126439f87b90f82 0x119c235841d0d6a))) (q (q (w 0x1b451341f188d2 0x10645208b9685af 0x222c35d825f0fbe 0xabc09882d70932) (w 0x26d42eb81ed1462 0x8d40f884490c02 0x20ea0f8c46908ce 0x46608c81f10932)) (q (w 0x7a644c81e904b5 0xc320f8c94909d9 0x16cc38588090d2e 0x56c28588151492) (w 0x1b454042d79512 0x19f21dfc81b075a 0x1b5c39988150ec2 0x17ac50c870d1012)))) (q (q (q (w 0x7b40308131077e 0x175c4da850b1462 0xb5c40c84490c02 0x11ac2338a951022) (w 0x11a440d82bd1016 0x8841a34131901a 0x18142b4850b0d8a 0x219421682fd1512)) (q (w 0x119c3b8846910ce 0x1d8442342d788d6 0x2824573831b0fe6 0x175c430850b0a96) (w 0xb5c06684490c02 0x11a442c8867057a 0x137c1288802819b 0xb5e30288310b82))) (q (q (w 0xc3428585b3103d 0x299441786971512 0xeec2f289a70e16 0x11ac110811505ae) (w 0xb5e066846908ce 0xa4428d8b030b99 0x56c41742fd913e 0x8840f482fd134e)) (q (w 0x3341dd846905ae 0x88422640cd8932 0x181443685690d8a 0x2a24040850b0a26) (w 0x33443a8873171e 0x336234846708d6 0x248446d846b03e9 0x7a630084490bb6)))))) (q (q (q (q (q (w 0x7c2066c131019a 0x1d4110809100b2 0x221444181d100be 0x146c28985250c46) (w 0x10c421e843f0a16 0x1cfc3bf89111512 0x11ac23387c10f72 0x11a4445886b0776)) (q (w 0x7a4444409190ba 0x24609880cd0122 0x2cc4066c39f0bc9 0x10f418c890d0e16) (w 0xc3446786950d2e 0x210c27583b91066 0x1e9439588370ed6 0x7a441d8499108a))) (q (q (w 0x2444038469106a 0x4c624c89a68123 0xed20e8cbbb105d 0x20841c18847057e) (w 0x14220f4c85910ba 0x106c48d41f186ce 0x4ee09d85d683eb 0x1b9a16bc25d0fe5)) (q (w 0x159c44f42fd96aa 0xed6365885c8707 0x26321dfc3bb11a1 0x2e409d43c18d1a) (w 0x4ee1c483108173 0x96a1f8c2010361 0x28ec127441b93d6 0x10b610c8c250432)))) (q (q (q (w 0x20a44158aeb0fd9 0x9443f5444d900a 0x2343fd448b8492 0x122c22644ed9106) (w 0x304c3e2444d82b2 0x156e110881a8aaf 0x87a2abc2bf0aad 0x30942f245b38eea)) (q (w 0x204a0cec19d0d53 0x23440f46b58a26 0xe4e42683930fe2 0x6c2362c4df0d41) (w 0x1b6a0c8c21b0322 0x100c48d42db85b6 0x1e0c3de86308807 0x2d1c40c46cb8e86))) (q (q (w 0x2222368c8111036 0x74441345ed8bda 0x5644ae41d19062 0x155e18d85568db7) (w 0x3092373c8b91305 0x155c41741c38386 0x222444f88551122 0x56c3f1455790e6)) (q (w 0x20443547338fbe 0x4be09788228103 0x1c244ed890d0dcd 0x2e223cc4790e16) (w 0x22ec44246e78c02 0x24344dc862d0932 0x1c2c38483bb0d5e 0x96e1da825b0102))))) (q (q (q (q (w 0x22644c48b511429 0x222c43a82c510ae 0x96e111825a8ebb 0x10741da85ed0eba) (w 0x1f5a3bac2290dce 0x78c55b881f049a 0x1abc4ed89830226 0x1c2c2164113941e)) (q (w 0x176c15288e50226 0x1dd44fa82290c02 0x155c11184788227 0x1dd44fa811317e6) (w 0x8a412d41138452 0x11241da85ed0eba 0x242089c41d0226 0x44e08980918232))) (q (q (w 0x466532825101d5 0x44c0f1c6051459 0xa9626f88ec84b7 0x10b62d884870b7d) (w 0x33223cc9f901d5 0x1a5434b890d0e16 0x233c1868319087a 0x6c01680370932)) (q (w 0x1dc43e08b95067e 0x3ac0078b8f0dc6 0x11ac0f7800d12ea 0x1814472401b88ce) (w 0xde289824e805b 0x44c511825b0035 0x8bc38a80748037 0x93e4e88804819b)))) (q (q (q (w 0x93a18cc6af0855 0x8c4066424f8916 0x734281852b0622 0x67418c870a819b) (w 0x2f1c5e2839303d2 0x44c51180cd0452 0x6c03e832f04b6 0x67630285c2819b)) (q (w 0x10b2188ca3d0bc9 0xdc50c432f8c0a 0x1c2c2f18bff184a 0x2f141c981e90632) (w 0x15042b48229178e 0x96c0898a23019a 0x11e200dc2230036 0x24201bc46708d6))) (q (q (w 0xecc0a3401b8036 0x11242ed82a916fe 0xda066c4150c02 0x52a01bc6011482) (w 0x6c01b846b08ce 0x44e364801a806f 0xe0c5e282530e65 0x3340e8811309c6)) (q (w 0xde114801b006e 0x2e4520844d1789 0x2e6114801b0c02 0x170419884951691) (w 0x44e20a84e30086 0x56c18882971021 0xe0c0e18c110a36 0x6c05c8113178a))))))) (q (q (q (q (q (q (w 0xdc03c807d0452 0x33437081d0806f 0xde11480370036 0x246a041c2310105) (w 0x22c44840b9882a 0x33644f88971002 0x13e201bc223006d 0x85c01b41138942)) (q (w 0x1f9a00dc01b082a 0x6c04840378e66 0x24612481d08037 0x119400d414b8452) (w 0x70e37087848037 0x131a00dc4690035 0x217a0f4c4cb122e 0xc8c2d342178a8a))) (q (q (w 0x200c13187e884b7 0xf426542a99036 0x38c2f1403b8076 0x143424d803d89ee) (w 0x97440140e38a8a 0x33615f80cc8623 0xc664288545109d 0x202c4098ab71011)) (q (w 0x334417433f902a 0x14b428140cd913e 0x134458f43838392 0x85e10b88608767) (w 0x10ae3f182630ff9 0x8a40b1442d902a 0xe8c1d384c709b2 0x58e00d807d03fe)))) (q (q (q (w 0x7fe24084850b7d 0x11362e084890b89 0x224c23ccab710ad 0x5ec243c8671132) (w 0x1bf437b86af11f6 0x8040fe84c882f7 0x5ec5f988b883fb 0xafc04540cd819a)) (q (w 0x206c40988050fd6 0x88c11480cd102a 0x6c22684d709b2 0x15040f98538819b) (w 0x1eec4ba80eb0032 0x11ac0f7800d152a 0x14241b3808282f7 0x3340bd8577039a))) (q (q (w 0x113426c822302c6 0x10ba041c22f0036 0x26d45bf827f06ba 0x8c42c286010892) (w 0x20c23586e70036 0xe9c2634083845e 0x7f419740cd8746 0x134406680110ade)) (q (w 0x58c118803a82c7 0x6c041846b09a2 0x58e15f882e8077 0xec4bb846b001d) (w 0x6c04184d1019a 0x20e46d8b548077 0x2e020bdc4690075 0x15dc28441ef859a))))) (q (q (q (q (w 0x80626c844c83fb 0x151443687a3109d 0xd7612987d4865f 0x7a21d1c6010b7d) (w 0x15dc0c9432b8656 0x1c4bd83e48327 0x43e227810f0bb6 0x1422003c0070979)) (q (w 0xa42e2444d9552 0x31c0e58413114a 0xf8a014c413168a 0x1ebc49140bd817a) (w 0xfc20e5c07b05aa 0x296a16ac5b3122e 0x144c44d43f18bf2 0xb645644495911e))) (q (q (w 0x13261688ba0897b 0x14ae40882931111 0x87610e81770365 0x2222295c52b1075) (w 0x51458b4539925e 0x15a656a88008aaf 0x175a2c2c0430661 0x20d225ec5db097a)) (q (w 0x88454a45a7804e 0x16fe24d8a208b63 0x20ca2f6c2551041 0xbfc42946e7956e) (w 0x1d7617f896a8e2b 0x1dda3b8c6e71079 0x1dd601a80311632 0x163c2c683750789)))) (q (q (q (w 0x163a1bacab9122a 0x1702109c2130a22 0x88440e43c589b2 0x3c3724511900e) (w 0x2e6a2c7c011001a 0x93440346e58456 0x46c03547858faa 0x984288406b827a)) (q (w 0x4f6110880a8237 0x77e29681df0b55 0x218a288c49b0a4d 0x193c343452d8e2a) (w 0x1f22327c04102e2 0x2bfc00d46878a8a 0x117622e89208f2f 0x1e6e30085d90bae))) (q (q (w 0x3fa3d5c3bd1101 0x32606484130266 0x4ce2eb8385092d 0x5d60ba818d035d) (w 0x21a20c6c08110e9 0x2a0d7c3bd0776 0x23e4496400b88d2 0xc19044978b76)) (q (w 0xeec53783eb0c7e 0xc42001c6130cea 0x1804472432183c6 0xf6233ac6a50c7f) (w 0x127c24e816f118a 0x146c25784b70b6a 0x226433a889f03ee 0x1abc3e587930ea2)))))) (q (q (q (q (q (w 0xccc2aa88670d1a 0x147404741f78642 0x7de0fb8348811f 0x2f2190caef1101) (w 0xfe456f40bd8826 0x19d62188af88693 0x28da352c6011215 0xbfc42a47bb835e)) (q (w 0x228e58683d90f8b 0x20ba3b2c765113d 0x45418447798ef2 0x6bc42c4115868a) (w 0x2cfc41743098f76 0xb142348308868b 0x1eee0bd8880858b 0x229637b88fb0ead))) (q (q (w 0x22457c40b158d 0x17c17e4009877a 0xbbc015806080bf 0xae02a8139070e) (w 0x7a209cc3970bc1 0x26120a7c3f3029e 0x11641f042fd9266 0x11640f688c2872f)) (q (w 0x8a416d43f38a62 0x97c36f42db91ce 0xb6e1108a9505b6 0x4663028a2d0232) (w 0x1cc245fc60513dd 0xffc008800d001e 0x6450087c08e63 0xeec20a86e30232)))) (q (q (q (w 0x44006840b0df6 0x23163988b8f001e 0x251a468c3c31401 0x1ab446b89b10b16) (w 0x265c19b86950d32 0x1f0424c831b05fe 0x4408c8019078a 0x299406b800f001a)) (q (w 0xcde3988b8f0442 0x2a5419b826901d5 0x11a433783c30bf6 0x102c37d8731171e) (w 0x1b7c0078011001a 0x2c9420a86e30832 0x2c9420c86df04be 0x44616d8110866f))) (q (q (w 0x942d984d916d1 0x464008800f001a 0x2cd40384025866e 0x4408c801903e6) (w 0x299415f800f001a 0x2e540888a950442 0x172401280eb066e 0x2e5446285c2804b)) (q (w 0x943798601066e 0x1c6008800f001a 0x22c2c7826f0f35 0x180403883c501d6) (w 0x299415f80250de6 0x2e540888a950442 0x4408c8019066e 0xd3200cc00f001a))))) (q (q (q (q (w 0x37a012c3b709c2 0xd6a038c01904aa 0xf0c3c683eb05d6 0x1bd413085b081d7) (w 0x44007800d00e2 0x1762006c01901be 0x3e2fb88c308ba 0x4621e85190b95)) (q (w 0x207a038c2ab0bb1 0x20a206fc7d704a6 0x149c3ec4111956e 0x7ce227803a8233) (w 0xf7c1f083890b05 0xaae17f87d684df 0x232216dc25d0fed 0x32175c5db08be))) (q (q (w 0xef44fb433785a6 0x1466239800c889f 0x1aea2c1c3c313ed 0x17922c5c4d109b2) (w 0x17920fcc5e103f2 0x23d4595458f92a2 0x10341cb45b18bca 0x92337c0c70b67)) (q (w 0x1f7a012c4170086 0x1b8e41386df84a6 0x12643f087210fbd 0x15b400646f38936) (w 0x1064477456d8ade 0x65426a8ae08adf 0x1bee2e5889e8deb 0x1cc03b80750019)))) (q (q (q (w 0x1d61e1858e80e7 0x14ea03bc5451129 0x133a2c7c2d90142 0x2dca0d2c4c7034a) (w 0x7a203ec07d0aea 0x15143f040cd819a 0x116c1f041e98fd2 0x53e0a783f488b7)) (q (w 0xc2e18588a700e5 0x53e194846d029d 0x1e610f807905a9 0x22405780ab05ed) (w 0x2261de8b0d07aa 0x87e5b089331619 0xb563ef87530fc1 0x1217bc47f0019))) (q (q (w 0x56c42644c78342 0x23ca398c85110aa 0x227c444854b0932 0x2bfc1de85fb0c02) (w 0x226429a85828ea7 0x113c36f45839116 0x160e513858302b2 0x21ec43b853500a5)) (q (w 0x17242c1873b0f6a 0x1b7e1f48a0e8b07 0x20944138159089d 0x289c36f85831062) (w 0x25344e68c1c889f 0x283c17f84af0d56 0x113c461850b0232 0x6c184841901be)))))))) (q (q (q (q (q (q (q (w 0x113e51383e90816 0x1a9c22f80a100e1 0x102c20c85bd089e 0x2d7422e82ea80e3) (w 0x16f411080710143 0x18b2038c4d909be 0xe041b4444f877a 0x141a1b4c5030a12)) (q (w 0x215a1d0c5030742 0x10d430f41f783ee 0x203c40d88051016 0x243431b887a88bb) (w 0x178c1968709086a 0x126424f818a865b 0x15342c0858c8317 0x153626d86c888bf))) (q (q (w 0xe922c0cacd0b95 0x98444e4017802e 0x8c61188072874b 0x322c1c69b0cd5) (w 0x1364350447588ea 0x11cc0b484748b7b 0x18de2fd89248c3f 0x218223ac47308e9)) (q (w 0x19ae433854b0a66 0x1b7e112822700e5 0x1e6a3c6cb070845 0x1f065ae82eb00aa) (w 0x9e613c8583084d 0x214442788cb1569 0xaae15587d88b07 0xf62251c4a30d3d)))) (q (q (q (w 0x56c3fc48a7846e 0x236628987fa918b 0x202a46dc49b1725 0xea46ec809156e) (w 0x6fa46fc5df0ae2 0x195446d816b02ce 0x23843e483551166 0x14344e586d30d82)) (q (w 0xb0416187630f3a 0x22820b3caeb0116 0x59c40788df05ea 0x9ac5758817100e) (w 0x1f44129880482cf 0x1b4e3d58866837f 0x20ec419897d1069 0x236e0a885f08f57))) (q (q (w 0x11d23c2c7851039 0x25b400648df9666 0xaf441c48eb8ada 0x237c0b4833691db) (w 0xef4405416988e6 0x95c4124337901e 0x1fb246fc7f70fba 0x1cf2336c8050cda)) (q (w 0x9243e8473d84ae 0x137c39ec66d0e7a 0x71c1cb48f39342 0x6a0e3c52f08b2) (w 0x268426885ff04b2 0x23cc2ff88e484b3 0x23ce16d880e8a5f 0x23d643a83c31101))))) (q (q (q (q (w 0x23de41183c31049 0x23e620585ff0b85 0x24563ec83bd0fb9 0x245e3fb83bd0fe5) (w 0x247642583bd108d 0x248e43b83bd10b9 0x268426f8263122d 0x17fc18489e3122a)) (q (w 0xcda48ac25911f2 0x96447c89150442 0x23e426f8346866f 0x20921a3c3371342) (w 0xd1c1de891584a2 0x137c47c8917066e 0x298212cc2591342 0x96426f845506b2))) (q (q (w 0x1f4219bc9a109a2 0xcdc4f1825d04d2 0x2c456843478bfe 0x12641a387eb0f9e) (w 0x17fc19b89e305fe 0xd1e4d0825909be 0x20443fc82630fbd 0x268426884df068e)) (q (w 0x14cc2ff833713c6 0x137c2998476866f 0x268426e8337068f 0x268426e8346866f) (w 0xd66299852e868f 0x203a22acac50f9d 0x19ac4fb447784ba 0x126452b88590c3e)))) (q (q (q (w 0x137c2ff88f910ba 0xcdc12c89a109a2 0x1f5212cc34706b2 0x249412c433784d2) (w 0xd1e1cd82598bfe 0x20521a9c35506a5 0x15ec006435591ba 0x70c40243598af2)) (q (w 0x126446a41c38dc2 0x206413188008737 0x97c13487ea84c7 0x13443a787d089a3) (w 0xde01b87e88a5f 0x1faa2bcc6d104be 0x17fe40a8b571436 0x1f9a335c60509d1))) (q (q (w 0xffc434426384c6 0x2dfc041810e8dc3 0x5ec00385db0826 0x20e300846903e6) (w 0x20e0418601143d 0xe0429d81ed0e51 0x12fa087cb1d04b2 0xec5eb805d05b2)) (q (w 0x43c12c808308d2 0x17430084bc80bb 0x96404184690076 0x20e04587f080bb) (w 0x22641628555175d 0x112402e410f9126 0x7ce100801a80bb 0xe063f38253105d)))))) (q (q (q (q (q (w 0x5f229dc25f0fb1 0x5f6572897903ca 0x2bfa0f2c41915fd 0xafc40d47298826) (w 0x5f626c817c8e9f 0x2bfa46eca8f096d 0x245e0f988f98816 0x7cc495c40b0b89)) (q (w 0x7cc02e85370b4a 0x137c45f81f29263 0x8b437249339262 0x139c372c4071156) (w 0x27b2273c5bd0ffa 0x101e2038b450926 0x192a249c16d135d 0x21ec20c803b15fe))) (q (q (w 0x8d44738899086a 0x180444b45bd879a 0xeec47283d50b7a 0xa2dec4e710de) (w 0x1bf437b869701ee 0x2c3c15f82c30582 0x24de14b83bb1612 0x192a49cc2491055)) (q (w 0x24dc43d803b0a9a 0xbfc428863f112e 0x1efc3c383cd0b7a 0x139c43784b901e6) (w 0x16f611a88e71132 0x24de394825d0ff9 0x2caa2dec5bd10c2 0x89c078494181a2)))) (q (q (q (w 0x3fc07d81550442 0x2f6c17f83d9014e 0x12442884e710c2 0x2054552841915fe) (w 0x8840a140f18b7a 0x106457f804901e2 0x139c2de8815154a 0x21ec4a080fa81e3)) (q (w 0x2a9401480c70092 0x1a244a684e710de 0x2052014c72901e2 0xa620c8029126e) (w 0xec41f82770e8d 0xa5c2858b0f10f6 0x239c44c88151172 0x20fa01dc8610dfa))) (q (q (w 0x88c34488fb0ed2 0x180444b80290076 0x1a3447288e71132 0x118c464402981e2) (w 0x884104403b8bb6 0x3c641f86bb102a 0x226207fc2211029 0x82411480f111ce)) (q (w 0x2d0428040f183ea 0x1712104caa90e6a 0x8a427542278826 0x22141ef84311222) (w 0x17ec44c88970826 0x2d2a13bc02911ca 0x2dd443d44638932 0xaf448884630862))))) (q (q (q (q (w 0xd22231c885107e 0x8a4231434981d2 0x225c554834910de 0x3c401484131132) (w 0x9da1a4c63f11ce 0x278a13bc3490c7e 0x1260248143080e 0x2f45a283870615)) (q (w 0x2f62098013002a 0x5dc0d480c900c1 0x225c4d5888c8193 0x8f414685d50056) (w 0x171403983870192 0xbd411285c3168a 0x2f406384130052 0xf8c07882770092))) (q (q (w 0x24e205ec413018e 0x2f605e881504ee 0x21ea064c8fb0bc9 0x2184014801b1612) (w 0x3c644b8899017a 0x3c415e8229107d 0x3c644c82491056 0x20fa0a1c2030bc9)) (q (w 0x3c440a89110446 0x21ec4308897086a 0x226401480bd0036 0x10d4004402991ce) (w 0x106448280288013 0x2f611782308053 0x1ca078c3bb01ed 0x1f20d4c22d0456)))) (q (q (q (w 0x2eb442e407d86ca 0x8be13487e8845b 0x17ec2f8857b08e9 0xb3c16685188463) (w 0x262c169851884ef 0x262406b87d685a7 0x35e0e281ab07da 0xa440a825f0fc5)) (q (w 0x7163a788048357 0x1f8a0b1c163113d 0x1da4606430b8052 0x234443943498bc2) (w 0x227c444887f10aa 0xbec4af4387912e 0x178a17dc3bd0866 0x58e44f85af02c6))) (q (q (w 0x101e3fb84350fe5 0x45a009c013022d 0x2ec0394015802a 0x1ce06080728177) (w 0x17a060c8a90351 0x126422f405f88d2 0x35e1f480d6822f 0x106a1c9c5df0725)) (q (w 0x17cc2f8441b8bbe 0xf5c2e888648867 0x20fa22fc6890dee 0x97c403446384b2) (w 0x17dc4c5847489cf 0x154c16085e28a33 0x15ec07786308af7 0x120e2418c028b7b))))))) (q (q (q (q (q (q (w 0x188c1cf85590bc5 0x2dc2008c0ed0022 0x29ca076c47d08fe 0x1fba23fc51f02d6) (w 0x234c50187710172 0x1f5441b898d0d1e 0x20d4318c8e50c6e 0x1e6c2188459100e)) (q (w 0x20fc2fb883d0bae 0x18c441e477184b2 0x10c412c883f0bee 0x2702318c459106a) (w 0x239c2c748a98d22 0xe2c22c8631100e 0x20ea2c7c77104b2 0x286423a85ef1702))) (q (q (w 0x10541ff8833106e 0xe141a38147106a 0x12f42ed892111ce 0x15043b882d90b1e) (w 0x20fc41e850d0bee 0x1ab4373414784b2 0x4cc41a8695082a 0x239c5c88347017e)) (q (w 0x20f425e85db1242 0x17dc46d8259107e 0x10cc23a82d108de 0x22a43594133828e) (w 0xe1641986e705fe 0x1af44738635017d 0x20ec3f785430d26 0x20d41c287b709c6)))) (q (q (q (w 0x4cc218845903fe 0x11bc1688837103a 0x126c0a3843308ea 0x96441f85f7107a) (w 0x4ce22c84bc817f 0x46a0a3c4e111c5 0x2fe05f884104aa 0x10d42a584631085)) (q (w 0x46e24c88cf16be 0x6241a88c1501d9 0x19cc2b285f10846 0x144c344883d129a) (w 0x20ec4be83d50a16 0x17e441982ff077a 0x20d412c8843086a 0x1eaa076c01b1072))) (q (q (w 0x20d41de89c3086a 0x14643cd87848313 0x25f4285850d107a 0x139a0ffc835077a) (w 0x10c42eb80bf14d6 0x17cc47387d503fe 0x3b441f81891086 0x6c41c883b1066)) (q (w 0x2fc20a8b24817f 0x13ac2a78842817f 0x210a076c415033a 0xffc0ce84eb120a) (w 0x3b4419811b106e 0x211441d8839106a 0xd1a05fc01b017e 0x210c05f80ed8c7e))))) (q (q (q (q (w 0x24aa08dc83b09d6 0x67408d418989be 0x277a08dc0bf0816 0x7fe5638571088a) (w 0x2fe05f8b270235 0x252c08dc25f0fa9 0x46c4034385900e 0xe1426c84e48237)) (q (w 0x239419b4385817e 0x2cc42de44638fde 0x1c3a273c6ff0e1a 0x16407780d90c36) (w 0x189431185531166 0x1b5c23f84af0546 0x270c18b84e711a6 0x210c422843f087a))) (q (q (w 0xbfc23186010bf6 0x20fc39587a50ed6 0xf345ec80bf0766 0x80441987ef106e) (w 0x228441e42a3817e 0x180431b8b5d108a 0x2bfc3f783b3107e 0x20e2231c0bf07fe)) (q (w 0x118c421843508ca 0xa8c419843105fe 0x2bfc39c42a3870a 0x118e26b86c8870b) (w 0x32a151c0bf0546 0x2bfc229447f8826 0x2fc15188350816 0x89403944eb903a)))) (q (q (q (w 0x102c57f84e480e7 0x88405f82a3106a 0x102c1c2422589d6 0x122151c0bf0442) (w 0xa8c3948385954a 0x1392151c0bf0442 0x46c15180bf0e52 0x102c477411b8546)) (q (w 0x13ae1d980be8547 0x114a1aec94b06b9 0xd7605f835d09b2 0x8ac110804702f9) (w 0x114e26c80c11296 0x68c42186010141 0x13941ea868d0dfa 0x114c2da84eb044a))) (q (q (w 0xd7440e849b107a 0x20d441982ff017e 0x68e05f84630236 0x2f640d1822503d5) (w 0x46e08d88351066 0x2bfc3f786e5066d 0xd7440e811b07fe 0x2fe05f8463017e)) (q (w 0x17c208dc297161d 0x5bc25b41a385a6 0x520f5c623011e 0x4a00ac0a30292) (w 0x1f82009c0150292 0x9a43f340158a26 0x9a400a40a39002 0x2fca00ac0a311b2)))))) (q (q (q (q (q (w 0x541358495005a 0xb424a414991b2 0x2fcc0a4880104d6 0x39c0664015802a) (w 0x144c441402d87ea 0x10d41de89fc819b 0x178c11482dc81cf 0x144c2dd86e911f6)) (q (w 0x15ac3b28541092a 0x1d1c1d985c90e8e 0xb4e1d987468293 0xcde26a81950999) (w 0x321aec5c90029 0x1d1a266c46d08e2 0x172400a8149165e 0x5412a8778802b))) (q (q (w 0x28ac23a40158b92 0xb4c24a41498bfa 0x5606685c9002a 0x1d1a066c47d05ed) (w 0x1252169c35d03c6 0xbde2e482d304aa 0x125413082210d69 0xbdc3bc85c905a6)) (q (w 0xe407d42f78b92 0x1b641a782ed0176 0x10c0ba83b7082e 0x3ee30289d88073) (w 0x12bc2e582f50ce9 0x17820bac6ad121a 0x1364494435d8e0a 0x1ae035827488fb)))) (q (q (q (w 0x8542a882e309a2 0xb1c50b85ff057a 0x1c0c47d86650c3a 0x1fac3ce87630dee) (w 0x9c05f864b0d76 0x192c05f8c0b0a36 0x17ec0f78474858f 0x12844e38ab683df)) (q (w 0x21242ef82c510d6 0x21b42058859082a 0x1aaa268c23107fe 0x10d45388ab706ae) (w 0x2fc21988730a1e 0xb1426881ef0afe 0x1ddc39b87b10bbe 0x11a443484151092))) (q (q (w 0xffc436840b10b2 0xb4c4be43578462 0x21cc43582d3886a 0xd5c43782590766) (w 0x105442485df058a 0x102c42c846910d2 0x11d21abc23107fe 0x13962fd84d19702)) (q (w 0x9640a6835708e9 0xffc43684e510e6 0x6b423a414d8462 0x21ac169814c835b) (w 0x2124434885909ca 0x102c162841508d2 0x53611885df07fe 0x12e42db863501ad))))) (q (q (q (q (w 0xb4e25085df058a 0xba21abc2210fd5 0x1f3c20383570dba 0xba612c88010fe6) (w 0xba426f819108e9 0xffc20582c508d2 0x105420c80470bbe 0x1aac1814191829a)) (q (w 0x67c11a86dd04c6 0x10d44f942e98942 0x202c404830385ee 0xba41108263101e) (w 0x9642ef82c508d2 0x8c41698191033e 0xffc2058419082a 0x1f7a0c8c14d0942))) (q (q (w 0x17ec48742d384be 0x289c00a88d485d3 0x105442682591112 0x102c42e846910ee) (w 0xbfc5a685d086af 0x8c41ab4015802a 0x217a0c8c19105d2 0x220c43c884f0606)) (q (w 0x96417481911122 0x8c420a840b08d2 0x15045af4191829a 0x10d430342e98866) (w 0x1284174889717e6 0x22340a683ff0972 0x21ec20588610462 0xba620a885108d2)))) (q (q (q (w 0x144c5d589010e95 0x1344442435785fe 0x6462fd819105d2 0x19c2174ca2713a5) (w 0x88440880b1144e 0x175c28582e9104e 0x213442e87df0902 0x105420c85fb1112)) (q (w 0x177c1ff840b058a 0xba6272814d0462 0x101e2c482210979 0x101c5078a1901bd) (w 0x150424085d70a16 0x105420c85fb0866 0x162411883ff0816 0x53417484e50322))) (q (q (w 0x256425d889081bf 0x105427282e901be 0x177c1ff840b058a 0x37e0c885890462) (w 0x22414a85210ba1 0x217c3f084350946 0x1ef43a18879109e 0x1a5448688ff0f06)) (q (w 0x88406b86951566 0x105420c84690972 0x177c1ff840b058a 0x64405f814d0462) (w 0x95c3f8408981be 0x207a14ac84d078a 0x17ec3eb82950442 0x22604484150832))))))))) (q (q (q (q (q (q (q (q (w 0x1be214ac43506ad 0x37c0c8850f0a22 0x177c1ff82c50442 0xba6044840b0832) (w 0x8c417482531051 0xa543ec42e98442 0x22417487e10fba 0xffc06f823108d2)) (q (w 0x21e2044c40b0832 0x217a14ac8770682 0xa5442542e9931e 0xc6c18182e8852b) (w 0x1b7422f42e9852a 0x128428784350162 0xba442788470fae 0xa5614a85c90526))) (q (q (w 0xa5440984bb17b9 0x8b42958014852b 0x139414a884d10ba 0x64406f85c90112) (w 0x105420c8469017e 0x177c1ff840b058a 0x207a00ac14d0462 0xb5448982ff049a)) (q (w 0x23fc31a8a0f1306 0x35c34c88d70d2a 0x8a411185df058a 0x53400a81ef035a) (w 0x102c20a84190462 0xb1434f401587fe 0x1a542ef83ff0816 0x177c16280d70932)))) (q (q (q (w 0xffc2058419082a 0x11d2044c4190dc6 0x5404480d785a2 0x21ac21a868a8113) (w 0x1e6c285839a81bf 0x177c16280df10e6 0x11a443484151092 0x224435840b10b2)) (q (w 0xbfc56840df87fe 0x20340a6c0b10932 0x21643ed886b01be 0x105420c80891092) (w 0x177c1ff840b058a 0x1f8428681188113 0x105420c87d70de6 0x177c1ff840b058a))) (q (q (w 0x1faa06fc0890e42 0x37c3368257049a 0x10642fd83c5085a 0x35c04483f10112) (w 0xf1439c4015802a 0x8842fd84190112 0x3200acb25002a 0x22623988db02ae)) (q (w 0xa2a06bc2770be1 0x1b9412740df826a 0x7da08cc90709d2 0x297437e87090432) (w 0x8144938509004e 0x91c5cf82b708a2 0x11b40d3893f001a 0x3a458d848f00de))))) (q (q (q (q (w 0x170c12481d108e2 0x46426c86d107fe 0x1be05f8015120e 0x1b341898b1b0121) (w 0x1b4405f806f1112 0x54483811909b2 0x46426c86d10296 0xffc4828015120e)) (q (w 0x20042b48a8880df 0x1ac171409184a2 0x15442a986650c3a 0x251451c86f70e06) (w 0x1e843b3882f042a 0x3cc04887ed068a 0x136430080bf0052 0x170c00a86e5022a))) (q (q (w 0x1b9453c86a107fe 0x1ae350801509b2 0x18041ff875310fd 0x152c116841a8123) (w 0xaf40488291065a 0x8841da801b0052 0x170c30086a109d2 0x5403583ff00de)) (q (w 0x146c1cd4091817e 0x227c42b888b1102 0x1ac00d83b50122 0x170c3008029002a) (w 0x10d45b1406b87fe 0x222c2aa88810932 0x88c0374091913e 0x12145a2406b80d6)))) (q (q (q (w 0xffc03785c300d6 0xdc12981d080d7 0x88430080151752 0x5d4384403780d6) (w 0x27208cc6db00df 0x11c42428afd0442 0xffc035803707ea 0x15e201bc3ff0b86)) (q (w 0x542e2852f09b2 0xdc492860107fe 0x136c494403780d6 0x2dc0008710813b) (w 0x2de2b185028003 0x209a0a5c2ff0e95 0x16bc444415784a2 0x102c2d285c482eb))) (q (q (w 0x11a44988a788323 0x6b61108a7e834f 0x7be3f482691005 0x222c26c83110359) (w 0x222a0d6c8990a6a 0x5642a181f7802a 0x54449422d89ae 0x8b626b8159045a)) (q (w 0x564118c0151131 0x8b611684d7049b 0x7da127c0150a69 0x7de126824f02b2) (w 0x21b2126c5351115 0xcd442f8a4b006e 0x109a127c84f05fe 0x1a04307835b0206)))))) (q (q (q (q (q (w 0x3bc36586131166 0x16d43de87430f06 0x3bc3654103893a 0x12dc0b581030876) (w 0x28741d5824f095e 0x1a5c36b88fb0ce6 0x1bf437f86f70d5e 0x223400a8893109e)) (q (w 0x5ae13481e88207 0x172c4a282230449 0x15442a988130206 0x1fec43c889304ba) (w 0x545f9888d1122 0x15140d68a788207 0x5411684d90206 0x9a43fe410383ee))) (q (q (w 0x136408181e98616 0x2a2405f410383ee 0x224c2d2822582f6 0x11a45f985371122) (w 0x2f6c293424f8206 0xfa42a2849b042e 0x40c5f985370b4a 0x93c2a2822d10a2)) (q (w 0x8b4232886e845b 0x8b6081824f0a8a 0x11a411681ad034d 0x1241a341038206) (w 0xdc47a849314fe 0x135c26c880300ba 0x2264126849b0a1a 0x8ba0d3c1031126)))) (q (q (q (w 0x200c0d3810f00d6 0x226412684d709b2 0x18fc11082a8821f 0x226412684d9021e) (w 0x40a087c0150206 0x9a43fd41038c7e 0x69e087815909b2 0x56426c854503d1)) (q (w 0x69c3f0410f821e 0x21e2081c103021e 0x1702087c87b0a8a 0x24aa0d3c6010206) (w 0x177c0b541ad8206 0xcbc21a810e82d7 0x2bfc20a83ff1262 0x6b410b816b0ff6))) (q (q (w 0x15140d3889102b2 0x40c2e2410f8832 0xa4363410f821e 0x43c0d3c22102d7) (w 0x85c12f8a7e842f 0x43e087830b0bbe 0x8c210bc6010b81 0x17444f422d821e)) (q (w 0x85c44f422f88d2 0x8c608780150206 0x93618784350f75 0x15044a5847d03dd) (w 0x43c41881f70206 0x11e2081c251002a 0x40c4018aff082a 0x7dc44986fd0d5e))))) (q (q (q (q (w 0x43c0d68867045a 0x93437d4103802a 0x6b4433810303df 0x224c11885c90a1e) (w 0x40e087822d002a 0x143c2e483cd03dd 0x167a0d6c8931132 0x6e40de8371086e)) (q (w 0x1a4447087c907aa 0xbfc35586b30d7e 0x1f2c3a88793156e 0x6f611180bf0936) (w 0x224c0de854f10ad 0x206c2718310837b 0x7be0818899037a 0x215c4ce863f0fd1))) (q (q (w 0x126c0de881b03de 0x224c44c81030a1a 0x227c44086d3042e 0x6b61e681ad045e) (w 0x35606a80d31169 0x18040d689d910cd 0x2264522881a835b 0x6f60d6889f1126)) (q (w 0x6f40d68223061d 0x54c05c8856835b 0x219a0a9c8751116 0x153442b8ab70816) (w 0x1abc0a98aff1132 0x6b444c86fd13b6 0xdc43341539126 0x54c2018857156e)))) (q (q (q (w 0x1bf435788931132 0x272c44c4153835a 0x40c0a988030a1a 0x1bfc36b88931132) (w 0x1c00d4153835a 0x6b61ae8590800f 0x11342a085771779 0x6f617a8857039a)) (q (w 0x7be188855b14f1 0x7de110825b0dbd 0x2d8c1ed80950c1d 0xdbc17c835a845b) (w 0x4fc459867f045a 0x17842f281f90aa2 0x1bdc47d86fd0d1a 0x8b6212851b0b96))) (q (q (w 0x8be2c086f70ce6 0x56c28d8bad0b95 0x9360ad887e8463 0x93e29189810729) (w 0x6042af82c10d71 0x244411180be8303 0x6c43d8897086a 0x8c212dc3b503de)) (q (w 0x1ee43bf851b045e 0x248c5d688770e7e 0xed42a281750a96 0x10dc0808ac0845f) (w 0x1a0c342862f0c4a 0x147428f83910082 0x8544e581810b22 0x200443f88890a72))))))) (q (q (q (q (q (q (w 0x8c43a6878f0f8e 0x276c486869d0dae 0x178438587090e1a 0x6c1da825b045e) (w 0x406231833303de 0xf12117c8a504f5 0x7bc00d87970922 0x131a118c44508d2)) (q (w 0x1a7c3aa8717093a 0x4340eb82b484b7 0x199c12d86430cae 0x1e9c03280630096) (w 0x8e212dc69f121a 0x1a7c12d80ad0956 0x10d448687a70cba 0x11943d8425b8526))) (q (q (w 0x10d43da825b0776 0x1a7a12dc90d1322 0x9ee24c8277883e 0x1f0c12e81890f31) (w 0x96e12d87ad04c2 0x1efa14ac0150f95 0x96e486825b1176 0x243412f88bb0615)) (q (w 0xb460f182da8553 0x2c3c16880b70035 0xb464868293079a 0x298216ac1890551) (w 0xb5411a82db04f6 0xaa417b80b71286 0x199c15e8281036a 0x24344c288b90a16)))) (q (q (q (w 0xb5438f844084f7 0x2a7412d827b083a 0x9744a1811f06f6 0x6d415482f705a2) (w 0x142c33382bd0502 0x9ee48689851172 0x6c24c827710b5 0xb4405b827b10ba)) (q (w 0x250c0da82a905ee 0xaf44c2850b0502 0x2de333890d1172 0x171213bc0690219) (w 0x126420583df075e 0x8c4356888b0036 0x7ba118c0b708d2 0x2dc1188469122e))) (q (q (w 0x220458788668463 0x2dc4868293002a 0x62444c42318462 0x24340f787a70a36) (w 0x2de00a8231016e 0x20b415c8a9f0501 0x22d213dc0b70cce 0x9ea154c78b0e92)) (q (w 0x142c2fe85650112 0xbdc130890d0f4e 0x225213dc90d0f4e 0x9ec05b87a70a36) (w 0x29dc140427b921a 0x9ee130827a85a3 0xa044a1827703ad 0x2b434f810d027e))))) (q (q (q (q (w 0x173c3d3866707a2 0x10d448680cf0526 0x18ec32c80010382 0x684308862b0c8a) (w 0x7c12d8667053a 0x173c09187a706f6 0xa4c11c890d0526 0x1e9c17b84ef0cba)) (q (w 0x1642c34001921a 0x413380a90f16 0x7c05b825b0d3e 0x173c09187a706f6) (w 0x19741498239121a 0x18ec14e86108003 0x173c3d3837b04b6 0x25c56b890d0526))) (q (q (w 0x48c00f800107a2 0xa4c11c890d0b9e 0x4fc16840018cba 0x70404d810d00d2) (w 0x18443228667133e 0x96c010862b0cb2 0x77414985cf06f6 0x107c000890d0f4e)) (q (w 0x57408f84ab0d3e 0x199c15e82811286 0x1e9c14985cf0002 0x2dc1d24001921a) (w 0x2f2000c27b0002 0x73c02f405986ce 0x6443a81bd0a16 0x119c5ba864708ca)))) (q (q (q (w 0x102c0f789331552 0x1bf202fc571088a 0x227c45c80698642 0x7ba04bc4990c02) (w 0x2a6205809b854a 0x1a4054833b1131 0x146c43a80971036 0x136401b888b0932)) (q (w 0x17c054889903de 0x17144ec8601113e 0x1804048405f8816 0x1a602f801b10ce) (w 0x24621a851b13e5 0x239440d814d0fd1 0x1a4048889f0f82 0x1b4c440889902a6))) (q (q (w 0x215c02f88670036 0x17e0f781e31116 0x26c44c80690b85 0x17e02f887507fe) (w 0x1bba034c1ef03ca 0x1fa40f7805f08a6 0x17e0f780b900d2 0xf8a034c30507c5)) (q (w 0x180417540918816 0x26e0f086a6812f 0x2a63d4840b0305 0x1e7411082510f41) (w 0xc141ef40cf84ba 0x21404381ac821b 0x4340d4411f8a96 0x884130879c821b)))))) (q (q (q (q (q (w 0x48c12a87a08247 0x1f0c26c82168247 0x4fe06787990246 0x146c054836b0b25) (w 0x1f1c0428087082a 0x1efc26c85c5027e 0x1f0c06787990766 0x56c3df40858246)) (q (w 0x21408f87cc810f 0x134033804b009e 0x9643df806300ca 0x1f0c14a81230f86) (w 0x543e140a98246 0x78c043411f8246 0x33c3cc811f0f96 0x2143e681230f86))) (q (q (w 0x134033804b009e 0x2a43e3806300ca 0x17c5c387308097 0x13e2628078809b) (w 0x1cb2031c79f0bc1 0x94c3ee4065873a 0x21f2033c435104a 0x2bea03cc87b04b2)) (q (w 0xcc01880350932 0x2163bd80318786 0x2e25c85b90016 0x1dd2043c25d0ebd) (w 0xebc2b840a987d2 0x2a43b980310ef6 0x1adc35e86ad0c6a 0x2c3c58499125a)))) (q (q (q (w 0x1e3a005c033006a 0x22fc00d403182b6 0x102c3008006819f 0x1e1c01880078036) (w 0x1e4c00584b9019e 0xd424b400b88d2 0x2c018c78b0066 0x18043c7400b810a)) (q (w 0x1e4c302878702b6 0x1d6a019c031002a 0x1ddc01889e304ae 0x1d9a042c0330016) (w 0x1d8c3af80850442 0x242c53e8772810b 0x214484876f019f 0xc4019802f006a))) (q (q (w 0x1af433d800b0eee 0xd4067408588f6 0x1ddc0188033005e 0x1ddc484876f0016) (w 0x19ec01880330016 0x214043847b0d7a 0x2bfc3bf400b8932 0x9a43ad40318016)) (q (w 0x1d7c2e284d700d6 0x1dfc30283ff0062 0xce4f180318016 0x2c3bf80310789) (w 0x216134875e8063 0xc6019875b0062 0xce433b894d0151 0x1dcc017803505fe))))) (q (q (q (q (w 0x212017c0310eee 0x2c3bf840b15fe 0x8840244031805e 0x1d7c12e87630067) (w 0xbc005877f0e52 0xbe018875b0666 0x1dfc01784630edd 0x1014016400b8016)) (q (w 0x1d8a016c4db064e 0x2c3c582610442 0xbc12a8766805f 0x1a2005c00b0f16) (w 0xbe36f8411018e 0x23ec33989bd0459 0x146c2c085cb0dee 0x12c0058435077a))) (q (q (w 0x221c098882c8063 0x68a01ac89d1082 0x55c3fc40698aca 0x1a6c380839e810b) (w 0xd6c2c084230a4a 0x126421a831d049e 0x1a52043c04b0016 0x21c1df8aa70272)) (q (w 0x7e407786130d02 0xc7c21a85e51476 0x188a043c04b0016 0x12c31240a98096) (w 0x47e0258626819f 0x48e025800b0c5d 0x4c6005804b0c65 0x4e6005804b1165)))) (q (q (q (w 0x1209fc00b0c11 0x12c1e440058016 0x2c30641538016 0x60e005860e82af) (w 0x68e025800b0e25 0x6b6005804b0ab1 0x426005804b0211 0x76025800b0039)) (q (w 0xdd2029c04b00a5 0x12c0b941bd8016 0x2c025800282e7 0x12c00580ea8007) (w 0x23e025808e81d7 0x46005804b0021 0x706025800b0905 0x73e025800b06a5))) (q (q (w 0x75e005804b09cd 0x3520eec04b03d5 0xaa2005c00b0096 0x185c29c404b8096) (w 0x3564448175040e 0x16c2029c73b00a5 0xf0c40741e58dda 0x13243c041eb901a)) (q (w 0x1dc44741ef81d2 0x8b617b85ca80ef 0x4fa03bc10300ed 0x292440d40d981b2) (w 0x5e0c78016849f 0x63e13981b50a0d 0x31c23085d5174d 0x6ec0dc81ce84af)))))))) (q (q (q (q (q (q (q (w 0x55407080f88377 0x21ec4d6887681c3 0x21a207cc2a515fe 0x3e607c83ff0f46) (w 0x3e40aac1e310f5 0x3e405c884a81f3 0x170c03886e081f3 0x21fc30082170ec2)) (q (w 0x1c612f880f01f2 0x2bfc300824d10ed 0x5402f841911ca 0x21da07cc1e310f6) (w 0x73e43f815b15fe 0x21ec00a805f0832 0x241403887dd03c6 0x1c603887dd0832))) (q (q (w 0x93603889d910b5 0x17a067c29b019d 0x542058601039e 0x934038885b10f6) (w 0x1c6038885b0312 0x181430081cf10f5 0x54205805f13b2 0x21fc0ad81548313)) (q (w 0x21da0aac01500be 0x19a0e7c1550766 0x234c539816515ca 0x212c023831703ae) (w 0xffc20a88690612 0x10f439d80f915fe 0x21dc02f885b087e 0x624038801502aa)))) (q (q (q (w 0x21fc0e7887b0a36 0x21a42a5805280cf 0x541ff805f00a7 0x1e42e4818910b6) (w 0x138c42585b900ce 0x1c4482806680e3 0x14c425407190ee 0xe8c20a83ff00be)) (q (w 0x216c43b8071002a 0x19c03c85c90312 0x85c03340538b72 0x5f2029c05309b2) (w 0x22c43c40678456 0x1e62a8813880e3 0x212c18489ff0b99 0x21ec080806b0a36))) (q (q (w 0x21fc02988e50c0a 0x14c16d40f990b6 0xac209cc223101e 0x9a43ee41558442) (w 0x55402987f70c7e 0x14c3fb89150272 0x14c13487f682ab 0x23b404b807082fb)) (q (w 0x17c02987f70202 0x1c62c481550272 0xa4446e83dd01f1 0x1f74472860110fe) (w 0x1c442582ff02fa 0x2fc029885b11e6 0xca038c1550272 0x56c4798877154a))))) (q (q (q (q (w 0x22c43c809710fe 0x17c02987f711da 0x1f7207cc1550272 0x21e207cc0f902fa) (w 0x146c286887f012e 0x3e4038409782aa 0x88446f4071812e 0x21ec30288e500a6)) (q (w 0x14c3fb847700e2 0xe2038c01500a7 0xec41a6403989c2 0x18f40984097864a) (w 0x4e605383e681f3 0xfbc35b82411259 0xbfc4818a7282ab 0x2064125880082b7))) (q (q (w 0x159a0bec82f070a 0x227c5e3804909ba 0x5f60be8227002a 0x5f20c4c229058d) (w 0x6420becc0b0442 0xc4c50341918a16 0x1ac06a41cf9156 0x89c26f81f5113e)) (q (w 0x3560be8729002a 0x81c17a81910d61 0x5d419980370ae2 0x302a0bec889002a) (w 0x15c418288af00e6 0x227c0be8731170e 0xdc1c34073802a 0x646039801502fb)))) (q (q (q (w 0x644026c3330099 0x1d040d44191802a 0x1c3436b85910752 0x1140ba83130bc2) (w 0x200444b82150ace 0x1cc420780d50322 0x2afa022c015113e 0x272c2c881230a3a)) (q (w 0x1c3436a893b01de 0x8540ba88d713b6 0x227c4448181112e 0x604022892e8303) (w 0x200400a888902ea 0xccc0be40458322 0x2bfc0398015008a 0x35405140458816))) (q (q (w 0x14a022c0fb008a 0x222400d8499119a 0x1ce00a804510ca 0x222424c894902c5) (w 0x5400d8053077a 0x28e152804510ca 0x67c2e1866b0b89 0x354051880081ab)) (q (w 0xdcc57f88008147 0x28e1c084190146 0x114c00d40d58442 0x200406a8c0882c7) (w 0x5d602280a302c6 0x98c058806700e5 0x1f9c02380d51032 0x11443280a30f8a)))))) (q (q (q (q (q (w 0x1cc362806a80e7 0x280444440739816 0x28c44f889708a6 0x540ba8053077a) (w 0x219403988731816 0x302c0f18855008a 0x1092039c0a30442 0x1a3421b83d7023a)) (q (w 0x28e384869d0e16 0x302a05cc0b900e5 0x5403980b90202 0xee40394045808a) (w 0x1ce2a78045808a 0x208424d83bd1339 0x20a440287d3103e 0x204c30c83548173))) (q (q (w 0x88c11481c281ab 0x1fc20bac0450c7e 0x18fc29d417d88aa 0x8d431f81c28303) (w 0x2d2c24c82d28323 0x1f6c0a6886a83af 0x14c0d781d71092 0x17c15e863f000e)) (q (w 0x114c35d4007802a 0x1c740c08191000e 0x5402f80bf04b2 0x1084343885e800f) (w 0x1c2431686c1077a 0x5362f387070e16 0x1cc31f8347000d 0x20aa003c175008a)))) (q (q (q (w 0x9640d341818442 0x1c0228259102a 0x1f8455b87d88323 0x1abc37c811104a6) (w 0x17c31f85e10e16 0x18043e082590206 0x2012088c221002a 0x10bc1b382530352)) (q (w 0x26d458e823b0256 0x1f44300844900ba 0x114c29741a78c7e 0x14c0df88d11022) (w 0x44438e880d034e 0x14e00a805f0c7e 0x2fc15e83c50105 0x1f0400a884f00be))) (q (q (w 0x300442640838c02 0x174427891d0106 0x180402988090f82 0x5402f80bf057a) (w 0x5d40038191068e 0x1e02280730c7e 0x14e04a811d0215 0x17640480b10fad)) (q (w 0x1ce2fc8a2b0199 0xf6a041c6731581 0x40200fc023003e 0x7c01840239236) (w 0xef449e86fd0d1a 0x1c4014801f886a 0x17c1e683b902f6 0x1054011852f002a))))) (q (q (q (q (w 0x542e483cd0772 0x17a018c4151236 0xc448d80bf0d76 0x1b42018c015082a) (w 0x105401180310e32 0xee42e483cd002a 0x1bf41e088228047 0xc621a811b0492)) (q (w 0xc43e982bf1611 0x92405c4031837e 0xbdc1bc817b00e2 0x1bdc47d810f0046) (w 0xf340d5805f127a 0x1bf4357833f002a 0xf340d58023127a 0x7cc55580be812b))) (q (q (w 0x25421a807102f6 0x17c1e683ff033a 0x162c58f4095802a 0x7cc05f8a7b0d76) (w 0xc4038801b02f6 0xf3400a805f012a 0xe4c46a8070812b 0x15bc2e3801b144e)) (q (w 0xf3400a805f0c0a 0x25420c82f70046 0x6ac08780628173 0x18e00a805f0172) (w 0x17c1e6810f01a9 0x1faa05cc023002a 0x171c40883ad011a 0x71405c86050ade)))) (q (q (q (w 0x25420c8063100a 0x2042031c01500be 0x10642b785c70aae 0x1c2c4ed86cf0c0a) (w 0x17c40281c50bc6 0x8cc1954095802a 0x5c0ef846b00fa 0xc4038801b02f6)) (q (w 0x29ec2e184df07fe 0x8c1e6801500be 0x2542a0860500c6 0x10642e3848a802f) (w 0x5e4028605002e 0x146c02f822508b9 0x541e680170356 0x8c43848756802f))) (q (q (w 0xf3400a805f017e 0x7c0384063802e 0x17c0d5806302f6 0x173a00fc3cd002a) (w 0xef421a82971606 0x6c04280710932 0xf3420c856f0b8e 0x5e00f8605002e)) (q (w 0x1c4031ca5b0035 0x5c2e183ff0062 0x5402f801f0c0a 0x17240c44017879a) (w 0x2394302801500be 0x10d43d1401f802e 0x2bfc03887310102 0xa4035801f02c6))))))) (q (q (w 0x17c20c88e50c0a 0x8c2e483cd002a 0xbf4451401f802e 0x1b441de84350162) (w 0x58c03380710e66 0x5402f83cd0b92 0x8c00f8047002e 0xc6458842a802f)) (q (w 0x10d41de88b11029 0xef400b801f0062 0x87a018c071086a 0xc4428805d0a36) (w 0xc6011801f00e2 0x5c018817b058d 0x5402f83cd0b92 0x2f))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,229256563482677),(1,56826565841011985424360337510787956760),(2,1787965338231652356),(3,2039932),(4,229256563744853),(5,215425143324316055107249823748),(6,13825851550),(7,140204713017525),(8,63478344428853673424253514696039317508),(9,119857237680279),(10,2089209),(11,1121528260691206229),(12,136903023509662),(13,136904634491092),(14,382843905034723349),(15,1121495273530433621),(17,136902687563861),(18,1085478024403820697),(19,208915598770235),(20,136905305038960),(21,1058467421688979645),(22,1040449724912836761),(23,117111478722713),(25,9187437925391297478809),(26,76775940166519693622837330),(27,1121528263040737480),(28,8892235967670567379097),(29,1153060608600088764),(30,38387453542908282603651134),(32,1513254010252525640),(34,16913473660),(36,75263491484806059574755481),(37,614054530138126393590352691218),(38,628949711471168440362820247721),(39,594283460735034201022976565384),(41,1270046982769172501),(42,15906611389),(43,1531278304836354068),(44,129207314768059),(47,17047691390),(48,13691617436),(49,1153058409979535572),(50,76171182144862937153110215),(52,1153061708514549943),(54,1153060609002922204),(55,115763834675040477097328738),(56,16711893082),(57,1148554810352132283),(58,572007186294161470),(59,1080992561953177711),(60,14462819373070820950046),(61,113812272791734),(63,16107577515),(65,1860037229746495514),(67,7748194943147648890649420797460484),(68,140754603065527),(69,572019282264178729),(70,572017632728244265),(71,1747458785141817348),(72,136903493451924),(75,72846340961481884079562888),(76,103373414358607431060406296),(77,139103053521067),(78,1071983718397567145),(79,12483518613),(80,140754468823221),(81,1724928690766888989),(82,544982289659494429),(84,1747438439814627332),(89,12544200348022960726045),(90,10182836931263069331474),(91,1878137942200246325),(93,873797844385079445),(94,1589435),(95,16711630906),(96,127007083389097),(97,905323042246467737),(100,27717001278),(101,878300893853974677),(103,14499703833674664738820),(107,140754603065531),(108,117571245988247781886844932),(111,7010605014608973611157),(112,65289152325561135817457800),(113,572019282264277054),(114,855784545655709849),(115,563016479982395465),(117,3858494480456550634180848156528324769718059026),(118,16980582613),(119,25636626463),(120,1860056470931546191),(122,1711436585125650469),(123,1860056470931521615),(124,153387106943006),(125,16712081621),(126,972882533544042632),(127,131953677172788),(129,136905305702511),(132,225328059175747842285173432324),(134,990910679573143735),(137,13355938164705535516714),(138,139650460467263),(139,13578415989046484197455),(140,338961119039781621745892066631557757812791),(141,1711436583985127477),(143,1783467236833591300),(144,14021056788617881100317),(145,213860246470686),(147,1116991672023973949),(148,13135225826743652696132),(150,995399983804268701),(151,963886880704323638),(152,217708537167902),(153,77380587588830131939393716),(155,118761551593629),(156,990910679572062229),(157,130306356609221),(158,116560514154548),(159,1751936541212688388),(161,4685936913318305931326),(162,126455917600820),(163,77380661380295731948413097),(164,17114734779),(165,1603340848153141321),(166,4746608772218712112815189873090613),(167,1044962121640239299),(169,225330175238654026754770034692),(170,125732085710601216078692407),(171,1769950939722170372),(172,1080992568865448047),(173,3984879570974465622036),(176,102266125508775),(179,54406347864620273301405737),(180,1153061709319905463),(181,136905305276528),(184,10773132750418941878306),(185,188182603630526434778720468996),(188,209464213725252),(189,136903896236219),(190,841859679203829921034656981032),(192,131953542955062),(193,216060678782980),(194,1612349146650828835),(195,1612347497383387183),(197,1324112719359836199),(198,9372081028507381710934),(199,94909384761408148390510651),(201,1058473471284469929),(203,136351657033848),(204,1071983718196240559),(205,12215189625),(206,16712081624),(208,27985068067),(209,881445952768691939758376714258),(210,1071983718196125861),(212,1589431),(214,1751970081485447198),(221,264946674236744958718098243588),(222,61151384105179070044943191091162890268),(224,567654465922341199449848743887566182514692),(225,12215287960),(226,1144014372990345268),(227,1153060609002766549),(229,70124745031654246773407880),(231,534855083486286016621818265703),(232,9372081028507381448758),(236,4686036005156035461182),(238,960749069052707266935260413956),(241,16712081577),(242,4340960587701981500187300352999479),(243,98966248038452),(244,136905305161840),(245,981902378591215668),(247,77078171553867706366369912),(248,1071985918628880554),(251,1044962120633327784),(252,25636626479),(253,1139541013624758459),(254,1058472919582498986),(255,9187464955787302469818),(256,16711999657),(257,1724935287970897993),(260,76171182144862936817533125),(261,139650057355385),(263,1144050657008746559),(264,563012082740985903),(265,1657386792662163501),(268,14094393464882962882622),(270,8892375578158967365768),(271,563009333156814868),(275,136904768659609),(278,208922913775708),(279,8855274924975357665372),(281,107214867447988),(285,139104127639708),(289,11437553315291882373142),(290,1071983718196306103),(295,1720514708115980340),(299,77682818958153849293316249),(300,16980582641),(311,8744747601617900372123),(316,227808473316505531944775532570),(318,1657386792662163497),(319,12684869787),(323,1139539913106489500),(335,131953610137712),(336,846776246755106969),(337,136905372786901),(338,136905372663977),(339,14094267337698205089876),(341,954873082366435352),(345,14228742341),(346,11585118260682169860122),(349,1414162722144378906),(354,117661972283475),(355,76171514195236522594467967),(356,15533275520426828382293),(363,116559507521589),(364,131957302050973),(366,1053944575909773375),(367,128655075254378),(371,188022327386179),(373,140754468823228),(379,15704498285),(381,544985588395778121),(390,1540287703248707657),(395,4685981949314378358857),(396,8855491107653075984456),(399,572013783364026447),(408,574473699433001613256558190728),(411,8892402627246200119465),(414,563009331009085466),(415,107603253436816251594113076),(417,1035930177400258623),(420,1720507014487425151),(428,140203773485214),(436,8781708644858772078762),(444,1720477324451766382),(446,98966248038424),(449,1085498367852109997),(450,75264155626139508274430105),(454,116560313131092),(459,139102718173332),(460,131953475919984),(464,129758144356522),(470,9371999958213174616116),(473,16712081639),(474,9372081028507381694548),(483,188022326992915),(485,126455917781094),(487,8120975442),(505,140204712829101),(509,968391031161823382),(545,66527702081572),(547,963886879764799528),(549,6936790977129120153673),(550,1071985917353828522),(551,231453775061077),(555,14832804012),(557,118761551274132),(570,2089134),(575,75263639117312591165358229),(579,107603769972684008659157118),(581,12080971831),(586,1135043461243666541),(594,231454378991683),(598,11363685279701645303828),(606,77380587588830132409155764),(607,1139540462862434485),(614,1761454),(616,140754603008190),(630,70730646706404276883505207),(652,140204713009335),(662,1117009269243183173),(664,140204712829116),(665,16980517045),(685,139650258681908),(688,136903963353284),(694,132507192058014),(701,210015244656687),(705,115461271264304743219978312),(706,4706088545755149215797724698714265),(714,1153058409979699437),(717,130300651741243),(718,128654941036650),(720,8523817019),(721,132507057873052),(723,14020480361403232649300),(728,572007186294095894),(729,139102516355220),(735,58829711228998),(755,210015244632123),(756,210015244632095),(758,116560447348820),(773,1603340847549161545),(778,14094852773211485650975),(783,140754603090103),(784,131953476305008),(788,24361320530),(790,28253634642),(796,3252501),(800,3219739),(806,563009333626552379),(807,1643068319514160961698552676130850),(808,563012082741166139),(809,3252519),(810,3219755),(815,3449141),(816,3383607),(817,3449143),(818,3383611),(819,3416379),(823,139102516584601),(828,3481929),(830,111227816989079286699622452),(831,3219787),(835,1630372891680661578),(838,3449173),(843,3449175),(846,3416411),(847,27985199186),(849,8855473099851636269140),(850,139104932782293),(852,1720501513707577446),(854,3416421),(855,3449189),(861,1080956278068961333),(864,3416427),(872,9372081028507381432372),(875,3481969),(878,27716763730),(879,1589429),(890,1085496718316200105),(906,1117002666804420677),(909,136904701550793),(914,120960574726297),(916,1121523315103834265),(918,9298240007917838893258),(922,76171182144862936817508547),(924,12215189656),(926,100067639099544),(930,129758144315567),(933,195720318378052),(935,1144013265626914868),(940,117657945423925),(942,544982289659535380),(948,25636626491),(950,1071983718196240553),(958,1044953874698936456),(964,12080971897),(966,1724929240925356106),(968,27985240146),(970,8121016402),(983,113262516822174),(985,9150409311109021220904),(1107,12544168821175362166821),(1109,972895730301067417),(1110,1071986469458452675),(1112,4612194975768520573001),(1115,1531273906789957709),(1116,208915598770229),(1117,208915598811189),(1118,3137657),(1120,28253503523),(1121,140204713017564),(1122,8486258948471169884200),(1123,139650191573113),(1125,900822188578897983),(1131,3481959),(1134,563009331613106212),(1136,1630365194897940522),(1138,17181909145),(1140,195720318345252),(1141,633898146455076178234317283486),(1144,1540287703517159503),(1147,981902378725433398),(1148,136904701550761),(1149,3383679),(1150,207266465562683),(1151,3416405),(1158,3416445),(1164,1603350194404778020),(1167,544992185599729686),(1168,139101912670389),(1170,17181909207),(1172,1071984270166646953),(1178,204805),(1186,208915598811195),(1188,25703497810),(1190,3383639),(1191,16711917784),(1193,25636626487),(1194,572025879535517755),(1201,8523817022),(1202,3407993),(1203,3121273),(1204,116556353429509),(1209,13135613054937746448420),(1218,208915598639157),(1219,208915598762076),(1229,195720653922372),(1233,195720251088973),(1234,139104396083420),(1239,59380205240356),(1240,195720318345284),(1241,195720318378020),(1246,210015244656747),(1247,486442641664942148),(1248,1531274456680013892),(1250,100066832859189),(1252,8523817070),(1253,1657386792662171689),(1255,11585127268431583174682),(1258,23019143250),(1261,3449191),(1266,563009333626634322),(1268,572025879535648860),(1273,3984960641266256355401),(1278,544986138151632969),(1286,25301082222),(1291,102266662002749),(1297,16980517051),(1298,15705137349),(1299,15705358435),(1302,140754200436905),(1303,1053944575775555645),(1309,210015244607591),(1315,544997684701659184),(1317,188022595969094),(1320,116560312827945),(1322,27918327867),(1324,140754200207513),(1329,12175328524639866028107),(1332,12101424440460393652249),(1335,188022327517206),(1337,1603340846676647972),(1338,136355146301539),(1347,1540292101295194191),(1348,69827377856571),(1350,9150639029325103300719),(1352,1139541563380416668),(1355,59380205240388),(1360,990909029164490907),(1361,98966449619093),(1364,13624737989),(1367,1860047126156468294),(1371,1603343596932210761),(1374,69826572542020),(1377,117661368910023),(1384,441399498229973012),(1388,777516413555769102302796169253),(1390,120960776314949),(1398,572017632392921150),(1403,1607854893543809086),(1404,1121517267924459716),(1407,136904701575337),(1409,25569280082),(1413,1144045709810909342),(1414,1531292598890307604),(1415,1711436583985127484),(1416,8560329681232299581576),(1417,101561870416186148748034056),(1418,229254751756307),(1421,118210789040281),(1429,188022595969046),(1431,1085498367583641769),(1432,25502392365),(1435,1148547113099509926),(1436,8121049170),(1438,572025879535648827),(1441,16644489269),(1442,990910679572979865),(1445,572011034853433406),(1454,1153060608600146101),(1456,1711436585126027349),(1457,563012082405703748),(1467,8634112146777865838632),(1470,117659824758870),(1473,8855473100951147896918),(1474,16644489368),(1475,136903493492905),(1477,72846562344937562890952873),(1478,117109532336276),(1484,1071983719337189542),(1486,1148518521434792089),(1487,17248723140),(1488,855784546259771542),(1489,1148531167764930743),(1490,139102516691127),(1491,846776247359185044),(1496,16644489396),(1497,13135162773048992120900),(1505,8855473093253559672903),(1509,70730646904592900950057044),(1516,963886880972759098),(1517,1080981572541087827),(1528,139649252049017),(1531,9372081032906099441784),(1532,1711499815500619836),(1535,70730646913600100204798038),(1536,572015983461023806),(1543,136351522816120),(1549,1062978718233223341),(1554,1035927978377003071)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475704 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c30283cd00c5 0x2c4c06786848063 0x2d8458783770a4a 0x1a3433c86fd14d2) (w 0xbfc01f83d50d1e 0x1c8c40487d10fd6 0x28b42c4801f0046 0x10d41de80170c0a)) (q (w 0x1c201fc03100e2 0x5b44b940478236 0x17412f87d680bb 0x1bf4357868d02fa) (w 0x28b400f8023008e 0x10d41de80170c0a 0x5e01f803100e2 0x2bc3f881a31099))) (q (q (w 0xbe418082ff0156 0x1abc34683d50556 0xf345b0821f0dfa 0x18b200fc435077a) (w 0xef434683d50952 0x2122018c071086a 0xef4397884d010e 0x112c24c86a8807f)) (q (w 0x2c3c14683bd007e 0x17c01886fd0e16 0x8c1e6801b00e2 0x7c00a80170766) (w 0xecc00d8071145a 0x8c30288e5079a 0x181449280170442 0x8ba011c16b003f)))) (q (q (q (w 0x5400f805f0446 0x7e0388435002e 0x2fc02f851b1511 0x7c1e6801502f6) (w 0x88400b401f8046 0x78c16b8017803e 0x5400b85c9076a 0x6345c38036803f)) (q (w 0xd2405b87088047 0x9240e88229017e 0x67400a805f0b92 0x1c00fc01f0816) (w 0xfe00b80068063 0x17652c80479042 0xc2031c227008d 0x11c20989c515fe))) (q (q (w 0xbd45b1882e8063 0x2d141f1843104ae 0x2bfc41588270932 0x174031841309be) (w 0x12202ec047018e 0x126023805d005e 0xc602480311009 0x102c15285c903a1)) (q (w 0x11e0238007002a 0x1c00b88f91041 0xc60188739008e 0x5a2023c6bb0fd5) (w 0x98440740498bea 0x209202ec07110fa 0x88402e406384aa 0x176038887d00c6))))) (q (q (q (q (w 0x8340a883a70019 0x16ac24685ac80c7 0x9e17b802680cf 0x8f2035c2d9055d) (w 0x17c44e407182ca 0x20605f884080fb 0x19f2042c5c9000d 0x1c3448686d71172)) (q (w 0x10ba043c5e10e12 0x2c2a02cc44500b2 0xb3400c409586b2 0x1e342f24019859e) (w 0xd4402e824903d6 0x102c1ef84310157 0xbbc1b1801900be 0x16415b82290062))) (q (q (w 0x25200cc0bd0446 0x8a400c850902a2 0x253c57c40198506 0x54404a850905de) (w 0x2f4141801907f2 0x103c22640198452 0xa1400c405987ca 0xe0c39a80908033)) (q (w 0x25603080bd1522 0x25202cc05907c1 0x25600c8059025a 0x2be1c5837f0a09) (w 0x2aa02cc059012a 0xfec02f82490e9e 0x2a8c00a850900ca 0x168c14582230026)))) (q (q (q (w 0x18428181ed0476 0xc4218812d015e 0x4e02c80190452 0x104c0658aa301bd) (w 0x2f428482ef07be 0x4c02c80190446 0x4c0f880bc8027 0xf0c4ea83ec8027)) (q (w 0x4c0e4845680b3 0x172407d820880cb 0x2f41798305000e 0x158204ac01309fe) (w 0x2f404a82ed00ca 0x184205813680cb 0x19428088ad06be 0x4e00980bd0392))) (q (q (w 0x16e02d812d04dd 0x19605e82ef1835 0x70a04ac40b08b5 0x88c1148095018a) (w 0xa9439486d0812b 0x8a4018848b0492 0x3b400a84130446 0x25411180ab8196)) (q (w 0x19403040af817a 0x2540578091060e 0x4d423f4061817a 0x1652032c3e507be) (w 0x194183853f0b2e 0xa2c0f6805503f6 0x2f4111806109fa 0x16a02ac0130032)))))) (q (q (q (q (q (w 0x15414480190816 0x102c05583e080b7 0x17a02dc22300b6 0x114218801513d2) (w 0x142c02d812d0476 0xa2400985410032 0x2ac1f1401380aa 0x141c17782230816)) (q (w 0x16e02a82890026 0xbbc02d812d1541 0x6414480130a0e 0xc2009c0bd00aa) (w 0x216200cc22904a2 0x202a02ac41903ca 0x5c00982230492 0x4e1148031000e))) (q (q (w 0x1c00b83ff00a9 0x15600a805f057e 0x1b5c57f89cb0fe5 0x21842f1850f0e1a) (w 0xafc009885f0206 0x1541d982290062 0xc402f817b00ba 0xfc00380150452)) (q (w 0x1ce2030c8f900b7 0x16c1148061070a 0x40c043802880cb 0x1c02d82a300be) (w 0x4c0308065002a 0x8a403080650e7a 0xa417b80068053 0xa941da40298026)))) (q (q (q (w 0x1c1ff85c900b7 0x186014803f002a 0x54152804d006d 0x18401486a507f2) (w 0x17c00b8bca806f 0x4c1148015000e 0x462026c0370052 0x54003805f05ee)) (q (w 0x4c51382290062 0x178a030c04d0052 0x17c5138c2500de 0xbdc014822900e6) (w 0x964022804d0026 0x5740b9406580c2 0x2cc427c84b5024a 0x243436082f50b9a))) (q (q (w 0xdc457c82490d5e 0x1c7c218870b0e12 0x13b40ec85e3007a 0x289c01882bf011a) (w 0x8a4039805f006e 0x13400982f70052 0x1940308259008a 0xf400c8b76807b)) (q (w 0x184039805f0052 0x1b4200cc0370026 0x1c076801f0446 0xde01480fb002a) (w 0x17c15f8b4b17fd 0xa451382290062 0x5ec02e80190026 0xa92009c015006e))))) (q (q (q (q (w 0x174114803100aa 0x4e01b801302f6 0xa400980150769 0x4e01f8085006e) (w 0x172400a801f0da1 0xc200cc71b000e 0x231400fc2510442 0x17c00c871b03d2)) (q (w 0xb1a00cc007002a 0x172412880310442 0x4c003801500be 0xcc11087388053) (w 0x4c05f8029008e 0x6600c801500be 0x243403a89451785 0x17415e85e50e12))) (q (q (w 0x102c00c8aff170e 0x2fc003801500be 0x4c5c381ff0026 0x8a014c0190816) (w 0x1c2e4801515fe 0x6600c80290816 0x62011c31b00e9 0x1fca00cc40b033a)) (q (w 0x640038017003e 0x5c00c87f314a2 0x5402d401f800e 0xa600380170b92) (w 0x105442c8023108d 0x217402e802907fe 0x5c00a805f0036 0xaf400f8201000e)))) (q (q (q (w 0x17c00980bf0032 0x6dc0984007802a 0x9cc0af80050212 0x6ec27b4005939e) (w 0x11a402e401389f2 0x60008a54802b 0x1a200bc56b0111 0x27cc43140198bfa)) (q (w 0x6e003887110a6 0x2e1200fc41f04e9 0x1a7c0aa4023800e 0x214c1e1831b0932) (w 0x1c234805d10e2 0x23dc3ca402984aa 0x1c2348029105a 0x105c198402988de))) (q (q (w 0x8c018c4e10086 0x1612019c3b70336 0x12e4019403789c2 0x64239802908de) (w 0x94c01887e48067 0xedc019882d032e 0x6425c84730052 0xda2014c00708de)) (q (w 0x81459b81fd05e2 0x11a40a884750f5e 0x209c12a88868063 0x159400c807b0062) (w 0x660a480070052 0x159400c85fd0be1 0xa61e189e48033 0x221a018c007032d))))))) (q (q (q (q (q (q (w 0x1c3f24033800e 0xfe0038816807b 0x21c2022c00710c5 0x1c4294047800e) (w 0x156003889a809b 0x20b202dc0071129 0x1c447405f800e 0x196003874880c3)) (q (w 0x1eca034c0070ffd 0x1c607406f800e 0x1ee0038bf680e7 0x49a042c0071685) (w 0x1c1074087800e 0x24600382c8811b 0x1c5204ac0070929 0x1c29640ab800e))) (q (q (w 0x2c60038a74815f 0x12a01ac0070069 0x1c0f7404b800e 0x2e60038bb0816f) (w 0x152003c0071519 0x272205fc81904c2 0x32e234820b075a 0xf2c40984a1079d)) (q (w 0x3002066c0cb03d6 0x1c244aa8667003e 0x178415b8807142e 0x82c1d68ba10452) (w 0x334074846f099a 0x2e440980cb00ba 0x9b43e883cb0f12 0xbc4284401f817e)))) (q (q (q (w 0x2e84102820d0352 0x32e0748b1b099a 0x2642ae855f01f1 0xc6c374894d155e) (w 0x8a412740998b76 0x33605c81eb08d2 0x914127857d1745 0x34412382290352)) (q (w 0x3341f583ed0626 0xfa405c88fb129a 0x6a40318b98819b 0x18e0748195048e) (w 0x182067c20b00f9 0xf2c01940d185be 0x37e4b4806481ab 0x16a044c5f70111))) (q (q (w 0x134c04b40e9853e 0x860108172812f 0x71a005c9350015 0xef405140ed8c06) (w 0x3e62a281668147 0x17207dc36100b9 0xd9402e410186ce 0x42e222805c8207)) (q (w 0x172087c44900b9 0x119c02e411188ca 0x46e235805c8233 0x3b202ec42f00b9) (w 0x66c01840ed881a 0xef45818b0e8063 0x202c1de83ce823b 0x4962508015007e))))) (q (q (q (q (w 0x492093c2290171 0x49c2fb80490266 0xfc40880b9003e 0xf0c32641259026) (w 0x11bc114880d100e 0x5440c851b0172 0x49400c8815028a 0x49428c80b8825b)) (q (w 0xb9c06c4125825a 0xf0c324812307da 0x4b60d480b881b3 0x2e2099c19308e9) (w 0xfa00bc5fd002e 0x5c09241378f12 0x4b44948232802f 0x1ba206bc12501ae))) (q (q (w 0x35c26185bb019a 0x4b40928329101a 0x8a440340cd807e 0x20544a280b901af) (w 0x16ec375890d002e 0xfc06685f71032 0x4b60ca80b8819b 0x33609280cd099e)) (q (w 0x51605c8b9d03cd 0x15f4006803f0982 0x54609280cd0afe 0x544092812d0995) (w 0x4b42628144825b 0x3342bf857d001a 0x33609b8125007e 0x16a096c5f709a1)))) (q (q (q (w 0x1a209bc0610a1a 0xfc042825d165e 0x27e04f805c828b 0x17aa041c0830d11) (w 0x4da0a8c27309e2 0x55605c80950a66 0x546334870b02a1 0x13d4279810904f1)) (q (w 0xef4252862d094e 0x58e22c809482bf 0xbca0b3c533007d 0x57c0a841698652) (w 0x1764040828d057a 0x145428b807d1446 0x2540248603021e 0x55403080650a16))) (q (q (w 0x5460b180450862 0xef40aac2bd15d9 0x142c0a889a482bf 0x17f430f4095812a) (w 0x41404183d482a3 0x46c13f4083886e 0x416087805d0bba 0x291a04ac095026d)) (q (w 0x10040a741378a96 0x40e081850082c7 0x26f20b5c10100b9 0x12a0b6c69f0e12) (w 0x29ca025c0dd01b6 0x36e35688ff114e 0x82014c029008d 0x12bc25b849f03b6)))))) (q (q (q (q (q (w 0x40e2ba810282e7 0x1f8203cc55300f1 0x8a0bac7e31336 0x16c20bdc2210cde) (w 0x26f441f417d857a 0x6262f2876905ba 0x20fa0c6ca2500b9 0x3aa0c8c899057a)) (q (w 0x5ec05c40d381a6 0xe5c551818c81d7 0x141a0c6c45907be 0xabc0f081939552) (w 0x3aa0cac2870476 0x2c0ba41978452 0xc6454383150342 0x2cac52583c303f2))) (q (q (w 0x1ab40948bb30bc2 0x5ec24484bc8253 0x624067417588b2 0x6262dd86e911f6) (w 0x4a20bac19702e9 0x11640ba818d15ba 0x1ba44a688fb0dd6 0xf82094c17b0b76)) (q (w 0x2e7a0bac09f0912 0x116401d81751552 0xf94554805c8077 0x2e7a02ec1350256) (w 0x8ec0f085d70326 0x5ec01d805d055e 0x1d64406403b88b2 0x2c3b687ce80bb)))) (q (q (q (w 0x7e42a0849f04ca 0x3dc34f8313049e 0xf0c52585e11656 0x3ac5d282e500ba) (w 0x2e4a688fb02f6 0x2c465831b0685 0x23ec37585e51496 0xec2dd86e9129a)) (q (w 0x5ec0cb805d0252 0x622005c17b019e 0xf7c0628197032a 0x103422c817b0b66) (w 0x97c01e400b8016 0x5ec02ec03f0077 0x199c11d818e81ef 0x17945a587090162))) (q (q (w 0xf7c0628aa9013e 0x116407b840d0b66 0x5ec01f828f008e 0x3ac1148081057a) (w 0x432005c00b00fa 0x1164075800b0812 0x27e136837c8017 0x3160bd805d02f6)) (q (w 0x6a202ec09f00b9 0xfdc1ef88ab05da 0x3ac00580c508b2 0x9842d088068017) (w 0x2c07680c481ef 0x230c28c806a8017 0x124298822907e6 0x5ec22c80eb0016))))) (q (q (q (q (w 0x1261af85008017 0xcda035c1070575 0x2af2062c5410626 0x18403e805b015e) (w 0x1ab4130833e81d7 0x88c07585bb0dd6 0x6444b140eb8016 0x3b6075805b1132)) (q (w 0x160c2a28ab7054d 0x1ba447d86eb0d5a 0x41e37586ad090e 0x954130813d1041) (w 0x41e08385ba821b 0x2ac15e8af70e95 0x25403e8081008a 0x3ac00580ed020e))) (q (q (w 0x41e08785dc81db 0x224c16e896300c1 0x3fa075c0eb01da 0x1f62076c0e904c2) (w 0x182a07fc7f30196 0xef445b41298306 0x20d41148820826b 0xf1c0478128827b)) (q (w 0x4a617f875d014a 0x208c40f8727025e 0xc0698a6e825f 0x2f6409440d3826a) (w 0x8a441b872b1066 0x1e4091813d025e 0x253437586ad0aa2 0x32094c5bb0dd2)))) (q (q (q (w 0x23c0de412f8236 0x15dc2ba812e82eb 0x16ec0948a0c82f7 0xb0415e82c30016) (w 0x9840e24129857e 0x298c30541838446 0x294029808f0852 0x8a40c140538eba)) (q (w 0xbec029408f92c6 0x1ab434e8111077a 0x20cc2dd82ff0dd6 0x19fc09e808f0e56) (w 0x154403c81230c82 0xaf416184ef0016 0x258c09482bf0582 0x14e4e480eb01da))) (q (q (w 0x95441882610ab5 0x2f2029c053011f 0x340e685090202 0x4a60bd811b0232) (w 0xf1c09ec13f03b9 0x1a5c46083d9026a 0x28c18a86af0d1a 0x4a42f280750e16)) (q (w 0xeec0328223007e 0x194c0c582428147 0x3bc2bd81310096 0x127c04088fb0cc2) (w 0xa840114131893a 0x1aac5398165027f 0xc5c02f8a970262 0x4c6110819f0776)))))))) (q (q (q (q (q (q (q (w 0x142c09882210061 0x11c0518107050e 0x13402d80450156 0x4ba098c10f0016) (w 0x248408180fb0e8a 0x43c5ae81310ba6 0x199432a8ad881f7 0x3bc2bd868900f2)) (q (w 0x8dc38483d90bc6 0x20401f828f01b6 0x3bc03c40db8776 0x2b447d81570bc6) (w 0x36c539815b0d56 0x142c54b849f093a 0xfc1dd806509de 0x11402380a3020e))) (q (q (w 0x2b6005804d00fa 0x4ac05c816b0351 0x2b6056810f0476 0x2140d481010209) (w 0x2ac07d803f015a 0x3ac03e805b008a 0x29ca056c0530016 0x1c628585d300e2)) (q (w 0x17c5a580dd0009 0x1c24333808100ca 0x177414682210bca 0x1d418a8b5d00e2) (w 0x270421881350d5e 0x1a341ec8093014e 0x5f41dd85e50e16 0x160408047008a)))) (q (q (q (w 0x1401f88c10279 0x1a341ec81350126 0x1c2c04183150d5e 0x2b42f2817d00ea) (w 0x3ac0518081062e 0x2ac02d807d00ca 0x11402680470776 0xca002c00b00a6)) (q (w 0x11c03e80050286 0x2c0298045009a 0x1c61148080800b 0x1403ac08d057a) (w 0x49a002c05300fa 0x69409f40838446 0x1b7c194816909f6 0x4ec15682210062))) (q (q (w 0x3ac002800b0476 0xf5406486888127 0x1b7a051c3bd0862 0x15dc26640498092) (w 0x28c25f8049014f 0x44403e800b008a 0x11405580eb0126 0x12600280530016)) (q (w 0xfc05c80cb0075 0x14c075804900e6 0x113c0884049800a 0x2c02285e30e16) (w 0x16c03e854b000a 0x14c02480330932 0x16029807d00ea 0x2ce2024c26b0ff9))))) (q (q (q (q (w 0x1672029c893058a 0x2df41c683bb1672 0xeec0b6805a80eb 0x1f40588047008a) (w 0x88c005807500c2 0x136c0a780bc80eb 0x3e4034409387fa 0x24c310878900c2)) (q (w 0xe6402d409384e2 0x3540e780b88147 0x212055c159013e 0x2ac056c03f0452) (w 0x88c04983fd0146 0x33a03ac00500ea 0x2ce203ac0750446 0x24e005888d17b6))) (q (q (w 0x28e45e80c106f1 0x9ac05184471671 0x3043fd40a38a8a 0x24c05180d104d6) (w 0x24e03a80050016 0x11c04083bb02a9 0x11403b80b10147 0x24e03a800b0126)) (q (w 0x20fc05ec8fd0b75 0xb8409b83428193 0x32428688bd0432 0x2f441e40c982b2) (w 0x11205ec1590192 0x289c0ac80bd0146 0x24e03a800b0126 0x2c049805300f9)))) (q (q (q (w 0x24e12a818080a7 0x28e2a2822106f1 0x84c1c7815d0c9d 0x1a1c05ec8e10b1a) (w 0x1b5c4d189b304d6 0x1c2438686af0d82 0x151428680a30e16 0x168441e40a3846a)) (q (w 0xccc08680930146 0x2ac016809e8127 0x24c1cc83fd0f12 0x2f42584093811e) (w 0x1abc36086d71346 0x22c38587090e1a 0x8d415e85e701c6 0x16c03080950666))) (q (q (w 0x2040588077008a 0x1d4029809300fa 0x442045c00b000a 0x204045803f029a) (w 0x1f402d80770162 0x2c03a80530126 0x88c1cc4053800a 0x1de005838c80eb)) (q (w 0x23fc34e894d01a5 0x179437586e9057e 0x19fc5be80ef0b76 0xccc09480ef00f2) (w 0x15442a5827109de 0x23ec2a580d50aa6 0x88c03b85bb0dd2 0x1de03a8053000a)))))) (q (q (q (q (q (w 0x1e600582230719 0x1042c684a90d3d 0x1a0c0ba8051014a 0x23fc078857b0246) (w 0x37c47d85e90776 0x2df400283330016 0x1bac37886e90dae 0x1e403b80750b76)) (q (w 0x97403440418446 0x1d6129805e80a3 0x1a203bc0c100d1 0x1e6042825d013a) (w 0x21403bc25d00ed 0x10411180ac810b 0x20ac04e80488083 0x2082024c54104aa))) (q (q (w 0x9ac12a87f30182 0x954001408b8016 0x16ec374894d04da 0x154425c83330116) (w 0x3bc00280490aa6 0x2744114003917a 0xc13582550fea 0x2212001c541000a)) (q (w 0x209a024c3bb0f22 0x152c06a82550442 0x1a8c2dd86eb0092 0x27240018b830016) (w 0x8c06180308007 0x22e3b480808093 0x12c0d8817f0485 0x2a4424f849d00fe)))) (q (q (q (w 0x124316804309b6 0x20402f80230062 0x198c00580450776 0xfc1108079007e) (w 0xcc045870b00f2 0x15042a585510aa6 0x16c0208053000a 0x582025c003008e)) (q (w 0x1fc0d881b302ee 0xd2c1d0804e80f3 0x1e428185070566 0x126411d803309b6) (w 0x18b402484170086 0x2c05c80230062 0x3043c880328093 0x1ca027c5e70e12))) (q (q (w 0x1c2c024804f0442 0x2041dd804b0bce 0x1040018045008e 0xe02980050016) (w 0xe001808f00f9 0x10619381990999 0x102024c0cb0ff1 0x25241bc4041814e)) (q (w 0x152c24c83bd0446 0xb4413804b8222 0x2e401180311042 0x3b4002800b1062) (w 0x1f7a027c2550006 0x32c3c440498092 0x32c3ea4073813e 0x152c11181550fde))))) (q (q (q (q (w 0xef402080490932 0x32c3f4404981fe 0x1cc088804917e2 0x2c135826d009e) (w 0x3b4002800300a6 0xb402580328093 0x1405c80230062 0x11402d807d0006)) (q (w 0x1a2016c0490016 0x97c12e803d0196 0xef40aa80808097 0x152c24c81110452) (w 0x11401680410066 0xc024807d00b6 0xe002800b00a6 0x288c00140058a66))) (q (q (w 0x10600280b8805b 0x180c08c811b11d5 0x1b404d82ea8093 0x14a42b185030c06) (w 0xedc27085a8809f 0xc342f5804d0a82 0x1242cc8b2e80a7 0x135408786030bae)) (q (w 0x1451180f68093 0x10dc05940058006 0x14cc067406d877a 0x142002c0050006) (w 0x14cc01f80410092 0xa024c0050006 0x1a203cc00502ce 0x9742df8aed018a)))) (q (q (q (w 0x11c03e82bd0936 0x1141de80030082 0xea03fc0050016 0x1fc12e806900c6) (w 0x184020804900f2 0xee002802d0102 0xaf402383bb15d9 0x1c08880330942)) (q (w 0x12840af404980c2 0xcc003804900c2 0x11401680810076 0xee002807d0016) (w 0x97434a805300d1 0x2441dd870b0d3e 0x12642948603008e 0xfc04082bd0066))) (q (q (w 0x13c016804b0a66 0x11401d8533007e 0xc020800500fa 0x2342f140038016) (w 0xb600585ec800b 0xb41de8b3901a1 0x2841108003002a 0x72a016c0030bee)) (q (w 0xee26d804301fa 0x4b2020c5f70141 0x105c00182230076 0x3640dc81708077) (w 0x6144d881130962 0xcc47881870a86 0x19411a819f0076 0x1adc34a800f0a16))))))) (q (q (q (q (q (q (w 0x94c01e862d0d86 0x13402f80810d3e 0x88c36e86ab156e 0x16c0588015077a) (w 0xc02080610a66 0xc4016800b008a 0x11bc110802d008e 0x984066400f8006)) (q (w 0xee001800f005b 0x4a020c00f0171 0x1b0c344806b00da 0x19404886dd0cd2) (w 0x11bc0014013877a 0x25403080b10026 0x22428c80810a82 0xec02280410452))) (q (q (w 0x3c06680150016 0x18a427c40038006 0x202c1dd880c8017 0x11405789be801f) (w 0xbdc5b081108027 0x4201dc0031032 0x253407886151662 0x1bac374890d11f6)) (q (w 0xc40c88130e46 0x243401d880d001e 0x4640d85bb0dd6 0x4201dc0090dd5) (w 0x5cc2e6401184c2 0x1e2437a80b88083 0x46016838d0022 0x2c405c80770025)))) (q (q (q (w 0x44023803f012a 0x2e437a80508027 0x4e008803f0026 0x4c05c806300a1) (w 0x46008803f00ba 0x70429280f50885 0x23ec4a681210c2a 0x1ba447f890d11ae)) (q (w 0x16ec18f86eb0de2 0x2064391880d001e 0xec2dd40138006 0x7e001801e8077) (w 0x204400980b900e6 0x4e130881b0022 0x4a024c003017d 0x247a009c38d005a))) (q (q (w 0x2612027c9630282 0x15411b84b307a6 0x1732028c0030932 0x1445688087095a) (w 0x196c37b86ab007e 0x15402284990dba 0x44402340518006 0x11402883bb077a)) (q (w 0x4600880130066 0x10f4356890d0081 0xbfc4fe86eb014a 0x18c40485bb001e) (w 0x27c3c4826b0182 0x206440a851b0172 0x3e13080030022 0x4e00182610da1))))) (q (q (q (q (w 0xe34008800f005a 0xb605886dc801f 0x1a3411b8057095d 0x2bc37e88dd0d5e) (w 0xfc04380851176 0x4402d851b008a 0x106001800f00aa 0x15400a8b0d0089)) (q (w 0x1a3448c801d0006 0x2d8c2e586fd0d5e 0xcc24c851b007e 0x1540228015086a) (w 0x10403d805b0006 0x3e0018011001e 0x14f2008c21b00cd 0xc40c401d8006))) (q (q (w 0x14600180548083 0x1cb2029c003105d 0xc03d40558006 0x10c3be80368007) (w 0x28ea01bc3b709c2 0x25445c86f711f6 0x15e019805100c2 0x2e40398261003d)) (q (w 0x1f40258056803f 0x7e05c801f007e 0xda025c04f0131 0x12c4044037881a) (w 0x2e411f800f006e 0x206c00f880d1022 0x27c3c480f304c2 0x1f40008070803f)))) (q (q (q (w 0x7c05c803f00a2 0x1b7437b88b8803f 0x128423780470786 0x98406a8061012a) (w 0x5400c80170092 0xbdc59e4017803e 0x2cbc06788070a82 0x1e2406682290dea)) (q (w 0x12405c801704c2 0xb2c59e8080803f 0xf404a807d01ca 0x158c2b5856d00de) (w 0x51412e825f0a82 0x12e4024801f007e 0x12da00bc0b9002e 0x5bc22b82390272))) (q (q (w 0x5c009401f83a6 0x492009c0170006 0xf201bc01304c2 0x97412f8069016e) (w 0x12601b8013024a 0x11c1e186510101 0xcc0248013002a 0xdc028801700b6)) (q (w 0x35a009c0b90452 0x16ec375890d128a 0x98402088150172 0x403e4037802e) (w 0x601b803f00a2 0xdb40da81090569 0x2cdc56180550a12 0x2304016849d0ae6)))))) (q (q (q (q (q (w 0x12e403780650c5a 0x1bdc33280470786 0x1abc043840d003e 0x3c45d86fd0cbe) (w 0x18c028805b0a36 0x1a405c825f007a 0x214000801504ba 0x5c0098037007e)) (q (w 0x2e411480370102 0x20ca007c2350003 0x2009c8350296 0x51c23a40178442) (w 0x218200fc5fd076e 0x2e2c006402d8076 0x2ec070400d8ada 0x2c4404b8323001a))) (q (q (w 0x134c20b8043004a 0x169a006c001076e 0xe2400e4025886a 0x105c021821d069e) (w 0x20d200ec001076e 0xde4a2883301ce 0x173451782910025 0x4e17b86ad121a)) (q (w 0x4ba012c0250b95 0x4c4b2403b8232 0xfe12a80528027 0x30c00685a30039) (w 0x231a006c00109aa 0x7600b811512c6 0x66a020c2210045 0xdc01640438442)))) (q (q (q (w 0x1bac486801d002a 0x7c00e402d8b76 0xbe0178000806f 0x146c01789670049) (w 0x7400a803701d2 0x1742012c017007e 0x10c417a828d02f2 0x2e341f083e3174e)) (q (w 0xbdc06880c7081a 0xbe0008017007e 0xfc00e80190026 0x2e9a009c017004a) (w 0xf841f186df0056 0x31c206802f171a 0x94009802d0002 0x40218017007e))) (q (q (w 0x411180010082 0x408587248027 0x9600780b4803b 0x2016c0c70001) (w 0x3c010402f8e4a 0x8636f8000801f 0x201bc0390001 0x2e9c000403983ee)) (q (w 0xfe00b80228003 0x142020c0ef0359 0x4c03240438026 0x2540038b3c8093) (w 0x1e009804300fa 0x841f1802b0001 0xb4206802f171a 0x1c015c03f0003))))) (q (q (q (q (w 0x442003c0130102 0xa440198499023a 0x10c00380450102 0x80c3b4402d8026) (w 0xd40098037009a 0xcc01680470776 0x1c022807d0102 0xc2003c03f0026)) (q (w 0x20c003802d802e 0xba01ac46f000f 0x1bdc14885d10862 0x2540a486dd0102) (w 0xcc00c80610942 0x5401a80470786 0xde0098043000e 0x8a025c151000d))) (q (q (w 0x1742011c04b006e 0xf0c25082911606 0xc201bc043086a 0x25401b80810452) (w 0x54022803300c2 0x10d400d801f0026 0x6404a8023008a 0x5401a80470066)) (q (w 0x1e0218013000e 0x8421881630051 0x401780950162 0x10c00384d5003a) (w 0x1d2000c02d0026 0x4c000803d002e 0x134c00680388003 0x2c0c013400d800e)))) (q (q (q (w 0x1200dc0b10102 0x16009807d0082 0x1141dd8b030459 0x7600980430162) (w 0x158c26a80110075 0x20c040859b000e 0x4c021801500fa 0x2c5401283d8800f)) (q (w 0x1438587090d1a 0xeec08f80a90c72 0x160098049008a 0x10fc0028b031661) (w 0x184058801d087a 0x4c02180450776 0x140038030800b 0x11c00680af002e))) (q (q (w 0x5400080f30222 0x1c22002c03f0026 0x11403e89530012 0x5c02f80050002) (w 0x6a003c0130086 0xef400380190292 0x4c0008045000a 0x4c02d40018086)) (q (w 0x5740a940058002 0x1994474811704e6 0x84435789db0dae 0x194437e86ff0dee) (w 0x251414882b9067a 0x5c02f80330102 0x12400180150a36 0x40098043000a))))))))) (q (q (q (w 0x146c02140038106 0x2045448007800a 0x20c009804300fa 0x36458804c8013) (w 0xc00484db0265 0x1141de8435001a 0x4c00480150056 0xe0168043000a)) (q (w 0x36001801300c1 0x22008c0150011 0x2c402c400988de 0xc0098011008e) (w 0x2a402f812301ba 0x10ec21c82990452 0x25144c38bf90102 0x2402385490a8e))) (q (q (w 0xc00980110092 0x1400680010086 0x2402383c31606 0xc00980110162) (w 0x57413e800e8003 0x75436a843b0872 0x2c31689e5135e 0x11c1e180010162)) (w 0x10c00680050012 0xc00980070022 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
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
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475704 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4046,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1146 71),(R u112 Z2256 112),(R u112 Z3302 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4139,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1462,(R u112 (R u111 Z2462 111) 112),Z3670⟩,⟨Z584,(R u50 Z1710 50),(R (R Z2747 u113 113) u125 125),Z3878⟩,⟨Z905,(R u70 Z1941 70),Z2853,Z3968⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4066,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u121 (R u89 Z1246 89) 121),Z2294,Z3351⟩,⟨(R u89 (R u65 Z402 65) 89),Z1512,(R u57 Z2499 57),Z3739⟩,⟨(R u6 Z650 6),Z1769,Z2768,Z3906⟩,⟨Z952,(R u71 Z2000 71),Z2897,Z3985⟩⟩,⟨⟨⟨Z162,Z4087,Z162,Z162⟩,(R u28 Z1330 28),(R Z2351 u48 48),Z3443⟩,⟨Z457,(R u32 Z1543 32),Z2627,Z3803⟩,⟨(R u7 Z703 7),Z1837,Z2806,Z3928⟩,⟨(R Z1027 u5 5),(R u57 Z2074 57),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4008⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4119,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u32 (R u28 Z1388 28) 32),Z2372,Z3572⟩,⟨Z501,(R u32 (R u28 Z1592 28) 32),Z2692,Z3837⟩,⟨(R u65 Z830 65),Z1886,Z2829,Z3946⟩,⟨(R u70 Z1091 70),(R (R Z2166 u105 105) u122 122),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4051,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1153 71),(R u112 Z2260 112),Z3317⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4156,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u89 Z1471 89),(R u112 (R u111 Z2467 111) 112),Z3707⟩,⟨Z599,Z1730,(R (R Z2752 u113 113) u125 125),Z3882⟩,⟨Z919,(R u70 Z1950 70),Z2859,Z3972⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4072,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u121 (R u89 Z1255 89) 121),(R (R Z2302 u47 47) u61 61),Z3376⟩,⟨Z424,Z1517,(R u50 Z2547 50),Z3763⟩,⟨(R u70 Z664 70),Z1786,Z2781,Z3910⟩,⟨Z993,Z2011,Z2906,Z3991⟩⟩,⟨⟨⟨Z190,Z4103,Z190,Z190⟩,(R u32 (R u28 Z1376 28) 32),(R u112 Z2358 112),Z3488⟩,⟨Z466,Z1550,(R (R Z2642 u113 113) u123 123),Z3813⟩,⟨(R u71 Z723 71),Z1848,Z2810,Z3933⟩,⟨Z1039,(R u57 Z2081 57),Z3158,Z4012⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4123,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u32 (R u28 Z1392 28) 32),(R u112 (R u111 Z2411 111) 112),Z3593⟩,⟨Z510,(R u1 Z1647 1),(R Z2696 u114 114),Z3858⟩,⟨(R u50 Z854 50),(R Z1900 u69 69),Z2836,Z3950⟩,⟨(R u70 Z1100 70),Z2170,(R (R (R Z3236 u47 47) u59 59) u64 64),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4057,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u32 Z1172 32),Z2264,Z3321⟩,⟨⟨Z368,Z4160,Z368,Z368⟩,(R u32 Z1485 32),(R u112 Z2473 112),Z3713⟩,⟨Z622,(R Z1745 u114 114),Z2757,Z3886⟩,⟨Z929,(R u7 Z1965 7),(R (R Z2884 u52 52) u64 64),Z3976⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4076,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u121 (R u89 Z1261 89) 121),Z2329,Z3384⟩,⟨Z437,(R Z1529 u96 96),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3780⟩,⟨(R u70 Z673 70),Z1798,Z2788,Z3916⟩,⟨(R Z1002 u92 92),Z2043,Z2910,Z3995⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4109,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u32 (R u28 Z1380 28) 32),Z2362,Z3498⟩,⟨Z474,Z1578,Z2678,Z3826⟩,⟨(R u111 (R u71 Z732 71) 111),Z1852,Z2814,Z3937⟩,⟨(R Z1051 u69 69),Z2124,(R (R Z3183 u58 58) u61 61),Z4016⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4129,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1428,(R u112 (R u111 Z2415 111) 112),Z3619⟩,⟨Z526,(R u65 Z1679 65),Z2704,Z3862⟩,⟨Z866,(R u6 Z1914 6),Z2841,Z3956⟩,⟨Z1110,(R (R (R Z2195 u44 44) u47 47) u59 59),(R (R Z3259 u123 123) u125 125),Z4036⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4061,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1193,(R u112 Z2268 112),Z3335⟩,⟨⟨(R u1 Z383 1),Z4164,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u32 Z1496 32),(R u57 (R u50 Z2490 50) 57),Z3721⟩,⟨Z633,Z1752,Z2761,Z3901⟩,⟨Z942,(R u7 Z1977 7),Z2888,Z3981⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4081,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1294 u25 25) u58 58),Z2337,Z3415⟩,⟨Z448,(R u32 Z1535 32),Z2594,Z3787⟩,⟨(R u70 Z679 70),(R (R Z1823 u44 44) u52 52),(R Z2801 u114 114),Z3920⟩,⟨Z1013,Z2060,Z3052,Z4003⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4113,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u28 Z1384 28),(R u112 Z2367 112),Z3524⟩,⟨Z487,(R Z1583 u96 96),Z2682,Z3830⟩,⟨(R Z786 u96 96),(R Z1874 u5 5),Z2820,Z3942⟩,⟨(R u6 Z1071 6),(R (R Z2141 u44 44) u58 58),(R (R Z3206 u122 122) u125 125),Z4021⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4135,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1454 u25 25) u61 61),(R u111 Z2422 111),Z3656⟩,⟨Z575,(R u50 Z1701 50),(R Z2722 u61 61),Z3874⟩,⟨(R Z894 u114 114),(R u6 Z1923 6),Z2846,Z3960⟩,⟨(R u7 Z1130 7),Z2252,Z3295,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4047,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1148 71),Z2257,(R u112 Z3304 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4153,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u89 Z1465 89),(R u112 (R u111 Z2463 111) 112),Z3689⟩,⟨Z587,Z1720,(R (R Z2748 u113 113) u125 125),Z3879⟩,⟨Z907,(R u70 Z1944 70),Z2854,Z3969⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4067,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u121 (R u89 Z1249 89) 121),(R (R Z2297 u47 47) u61 61),Z3372⟩,⟨(R u65 Z405 65),Z1513,(R u57 Z2503 57),Z3746⟩,⟨(R u6 Z651 6),Z1775,(R u50 Z2770 50),Z3907⟩,⟨(R u28 Z953 28),(R u111 (R u71 Z2002 71) 111),Z2899,Z3986⟩⟩,⟨⟨⟨Z187,Z4088,Z187,Z187⟩,(R (R Z1348 u25 25) u59 59),(R Z2353 u48 48),Z3445⟩,⟨Z459,(R u32 Z1544 32),Z2630,Z3805⟩,⟨(R u71 Z717 71),Z1839,Z2807,Z3929⟩,⟨Z1032,(R u57 Z2076 57),(R (R (R Z3101 u92 92) u122 122) u123 123),Z4009⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4120,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u28 Z1389 28),Z2374,Z3575⟩,⟨Z503,(R (R u32 Z1611 32) u64 64),Z2693,Z3839⟩,⟨(R u89 (R u65 Z832 65) 89),Z1890,Z2833,Z3947⟩,⟨(R u70 Z1093 70),(R (R Z2167 u105 105) u122 122),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4052,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1155 71),(R u112 Z2261 112),Z3318⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4157,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1478 u125 125),(R u112 (R u111 Z2468 111) 112),Z3708⟩,⟨(R Z601 u5 5),(R Z1742 u114 114),Z2753,Z3883⟩,⟨Z921,(R u70 Z1951 70),Z2862,Z3973⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4073,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u121 (R u89 Z1257 89) 121),(R u111 Z2304 111),Z3378⟩,⟨Z425,Z1525,(R u50 Z2548 50),Z3775⟩,⟨(R u70 Z667 70),Z1794,Z2782,Z3911⟩,⟨(R Z998 u92 92),Z2023,Z2907,Z3992⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4104,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u28 Z1377 28),(R u112 Z2359 112),Z3491⟩,⟨Z468,Z1572,(R (R Z2644 u113 113) u123 123),Z3816⟩,⟨(R u111 (R u71 Z727 71) 111),Z1849,Z2811,Z3934⟩,⟨Z1043,(R u57 Z2083 57),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4013⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4126,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u32 (R u28 Z1393 28) 32),(R u112 (R u111 Z2412 111) 112),Z3595⟩,⟨Z521,(R u1 Z1653 1),(R Z2697 u114 114),Z3859⟩,⟨(R u50 Z858 50),(R Z1901 u69 69),Z2837,Z3951⟩,⟨(R u70 Z1102 70),(R (R (R Z2191 u44 44) u47 47) u59 59),(R (R (R Z3237 u47 47) u59 59) u61 61),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4058,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u32 Z1178 32),Z2265,Z3328⟩,⟨⟨(R u1 Z370 1),Z4161,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1488,(R u112 Z2477 112),Z3716⟩,⟨Z625,Z1746,(R u50 Z2758 50),Z3896⟩,⟨Z931,(R u7 Z1968 7),(R (R Z2885 u52 52) u64 64),Z3977⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4078,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u89 Z1263 89),Z2334,Z3385⟩,⟨Z440,(R Z1530 u96 96),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3782⟩,⟨(R u70 Z674 70),Z1799,Z2793,Z3917⟩,⟨(R Z1003 u92 92),(R u112 Z2048 112),Z2911,Z3996⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4110,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u32 (R u28 Z1381 28) 32),Z2363,Z3501⟩,⟨Z478,Z1579,Z2679,Z3827⟩,⟨(R Z761 u48 48),Z1860,Z2815,Z3938⟩,⟨Z1057,Z2135,Z3199,Z4017⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4130,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1450 u25 25) u61 61),(R u112 (R u111 Z2416 111) 112),Z3620⟩,⟨Z527,(R (R Z1687 u105 105) u113 113),Z2706,Z3866⟩,⟨Z872,(R u6 Z1918 6),Z2843,Z3957⟩,⟨(R u7 Z1116 7),(R u111 Z2214 111),Z3291,Z4037⟩⟩⟩,⟨⟨⟨⟨Z35,Z4062,Z35,Z35⟩,Z1196,Z2269,Z3337⟩,⟨⟨(R u1 Z386 1),Z4165,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u32 Z1497 32),(R u57 (R u50 Z2493 50) 57),Z3722⟩,⟨(R u6 Z635 6),Z1754,(R u50 Z2764 50),Z3902⟩,⟨Z945,(R u111 (R u71 Z1993 71) 111),Z2890,Z3982⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4084,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u89 Z1301 89),Z2339,Z3417⟩,⟨Z450,(R u32 Z1537 32),(R (R Z2615 u52 52) u59 59),Z3789⟩,⟨Z682,(R (R Z1824 u44 44) u52 52),(R Z2802 u114 114),Z3921⟩,⟨Z1019,(R u57 Z2067 57),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4004⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4114,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u28 Z1385 28),(R u112 Z2368 112),Z3563⟩,⟨Z490,(R Z1584 u96 96),Z2683,Z3831⟩,⟨(R u1 Z795 1),(R Z1875 u5 5),Z2821,Z3943⟩,⟨(R u6 Z1074 6),(R Z2142 u58 58),(R (R Z3207 u122 122) u125 125),Z4022⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4136,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1457,(R u111 Z2424 111),Z3658⟩,⟨(R Z577 u92 92),Z1704,Z2729,Z3875⟩,⟨(R Z895 u114 114),(R u6 Z1925 6),Z2847,Z3961⟩,⟨(R u71 Z1139 71),Z2253,(R u112 Z3296 112),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4048,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1150 71),Z2258,(R u112 Z3307 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4154,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u89 Z1466 89),(R u112 (R u111 Z2464 111) 112),Z3690⟩,⟨Z590,Z1721,(R Z2750 u125 125),Z3880⟩,⟨Z913,(R u70 Z1947 70),Z2856,Z3970⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4068,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u121 (R u89 Z1251 89) 121),(R (R Z2299 u47 47) u61 61),Z3373⟩,⟨(R u89 (R u65 Z411 65) 89),Z1514,(R u57 Z2505 57),Z3749⟩,⟨(R u6 Z653 6),Z1778,(R u50 Z2771 50),Z3908⟩,⟨Z981,(R u71 Z2003 71),Z2903,Z3987⟩⟩,⟨⟨⟨Z188,Z4089,Z188,Z188⟩,(R u89 Z1359 89),(R u112 Z2356 112),Z3446⟩,⟨Z460,Z1547,Z2639,Z3806⟩,⟨(R u71 Z720 71),Z1841,Z2808,Z3930⟩,⟨Z1034,(R u57 Z2078 57),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4010⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4121,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u28 Z1390 28),(R u112 (R u111 Z2409 111) 112),Z3589⟩,⟨Z506,Z1640,(R Z2694 u114 114),Z3840⟩,⟨Z845,Z1892,Z2834,Z3948⟩,⟨(R u70 Z1095 70),(R (R Z2168 u105 105) u122 122),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4053,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1156 71),(R u112 Z2262 112),Z3319⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4158,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1481,(R u112 (R u111 Z2469 111) 112),Z3710⟩,⟨(R Z602 u5 5),(R Z1743 u114 114),(R u50 Z2754 50),Z3884⟩,⟨Z926,Z1952,(R (R Z2880 u52 52) u64 64),Z3974⟩⟩,⟨⟨⟨Z88,Z4074,Z88,Z88⟩,(R u121 (R u89 Z1258 89) 121),(R u111 Z2306 111),Z3380⟩,⟨Z431,Z1526,(R u50 Z2560 50),Z3776⟩,⟨(R u70 Z668 70),Z1795,Z2783,Z3912⟩,⟨Z1000,(R Z2033 u48 48),Z2908,Z3993⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4107,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u28 Z1378 28),Z2360,Z3495⟩,⟨Z469,Z1575,(R Z2645 u123 123),Z3818⟩,⟨(R u71 Z729 71),Z1850,Z2812,Z3935⟩,⟨Z1045,Z2117,(R (R (R Z3180 u58 58) u61 61) u64 64),Z4014⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4127,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u32 (R u28 Z1394 28) 32),(R u112 (R u111 Z2413 111) 112),Z3596⟩,⟨Z522,(R u65 Z1670 65),(R Z2699 u114 114),Z3860⟩,⟨(R u50 Z860 50),Z1905,Z2838,Z3952⟩,⟨(R u70 Z1103 70),(R (R (R Z2193 u44 44) u47 47) u59 59),(R u111 Z3247 111),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4059,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u32 Z1181 32),(R u112 Z2266 112),Z3331⟩,⟨⟨(R u1 Z373 1),Z4162,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1490,(R u112 Z2481 112),Z3718⟩,⟨(R Z627 u69 69),Z1748,(R u50 Z2759 50),Z3897⟩,⟨Z933,(R u7 Z1971 7),Z2886,Z3978⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4079,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1269,Z2335,Z3386⟩,⟨Z442,(R Z1531 u96 96),(R (R u50 Z2566 50) u58 58),Z3784⟩,⟨(R u70 Z676 70),Z1800,Z2794,Z3918⟩,⟨Z1004,(R u112 Z2051 112),(R u57 Z2926 57),Z3997⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4111,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u32 (R u28 Z1382 28) 32),Z2365,Z3519⟩,⟨Z481,(R Z1581 u96 96),Z2680,Z3828⟩,⟨(R u112 Z772 112),Z1866,Z2817,Z3939⟩,⟨(R u6 Z1063 6),(R (R Z2138 u44 44) u58 58),Z3200,Z4018⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4131,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1451 u25 25) u61 61),(R u112 (R u111 Z2418 111) 112),Z3651⟩,⟨(R u28 Z535 28),Z1693,Z2707,Z3868⟩,⟨Z873,(R u6 Z1920 6),Z2844,Z3958⟩,⟨(R u7 Z1124 7),(R (R Z2220 u105 105) u123 123),Z3292,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4063,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1202,Z2276,Z3339⟩,⟨⟨(R u65 Z396 65),Z4166,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1499,(R u57 (R u50 Z2496 50) 57),Z3733⟩,⟨(R u6 Z638 6),Z1760,(R u50 Z2765 50),Z3904⟩,⟨Z948,(R u71 Z1997 71),Z2891,Z3983⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4085,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1321 u92 92) u122 122),Z2346,Z3425⟩,⟨Z451,(R u32 Z1538 32),(R (R Z2616 u52 52) u59 59),Z3791⟩,⟨(R u7 Z688 7),(R (R Z1825 u44 44) u52 52),(R Z2804 u114 114),Z3922⟩,⟨Z1022,(R u57 Z2070 57),Z3095,Z4005⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4117,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u32 (R u28 Z1386 28) 32),(R u112 Z2369 112),Z3564⟩,⟨Z493,(R Z1585 u96 96),Z2690,Z3833⟩,⟨(R u1 Z798 1),Z1883,Z2823,Z3944⟩,⟨(R u6 Z1076 6),(R (R Z2143 u44 44) u58 58),(R (R Z3209 u122 122) u125 125),Z4023⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4137,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u89 Z1459 89),(R u111 Z2425 111),Z3661⟩,⟨(R Z578 u92 92),(R u50 Z1705 50),Z2730,Z3876⟩,⟨(R Z896 u114 114),(R u70 Z1938 70),Z2849,Z3962⟩,⟨(R u71 Z1142 71),(R u112 Z2254 112),(R u112 Z3298 112),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4049,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1152 71),Z2259,(R Z3312 u96 96)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4155,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1468,(R u112 (R u111 Z2466 111) 112),Z3696⟩,⟨Z596,Z1724,(R (R Z2751 u113 113) u125 125),Z3881⟩,⟨Z916,(R u70 Z1949 70),Z2857,Z3971⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4071,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u121 (R u89 Z1252 89) 121),(R Z2301 u61 61),Z3375⟩,⟨Z421,Z1516,(R u57 Z2506 57),Z3756⟩,⟨(R u70 Z661 70),Z1780,Z2777,Z3909⟩,⟨Z987,(R u111 (R u71 Z2004 71) 111),Z2904,Z3988⟩⟩,⟨⟨⟨Z189,Z4102,Z189,Z189⟩,(R (R Z1373 u92 92) u123 123),(R u112 Z2357 112),Z3472⟩,⟨Z463,Z1549,(R (R Z2641 u113 113) u123 123),Z3810⟩,⟨(R u111 (R u71 Z721 71) 111),Z1847,Z2809,Z3932⟩,⟨Z1037,(R u57 Z2080 57),(R (R Z3103 u92 92) u123 123),Z4011⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4122,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u28 Z1391 28),(R u112 (R u111 Z2410 111) 112),Z3591⟩,⟨Z507,(R u1 Z1644 1),(R Z2695 u114 114),Z3854⟩,⟨(R u50 Z849 50),Z1895,Z2835,Z3949⟩,⟨(R u70 Z1097 70),(R Z2169 u122 122),(R (R (R Z3235 u47 47) u61 61) u64 64),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4054,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1158,Z2263,Z3320⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4159,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u32 Z1482 32),(R u112 (R u111 Z2471 111) 112),Z3712⟩,⟨Z616,(R Z1744 u114 114),Z2755,Z3885⟩,⟨Z928,(R u7 Z1962 7),(R (R Z2881 u52 52) u64 64),Z3975⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4075,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u121 (R u89 Z1260 89) 121),(R (R Z2327 u105 105) u125 125),Z3382⟩,⟨Z434,(R Z1528 u96 96),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3778⟩,⟨(R u70 Z670 70),Z1797,Z2787,Z3915⟩,⟨(R Z1001 u92 92),(R Z2035 u48 48),Z2909,Z3994⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4108,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u28 Z1379 28),Z2361,Z3496⟩,⟨Z472,Z1576,(R (R Z2646 u113 113) u123 123),Z3823⟩,⟨(R u111 (R u71 Z730 71) 111),Z1851,Z2813,Z3936⟩,⟨Z1048,Z2122,(R (R (R Z3181 u58 58) u61 61) u64 64),Z4015⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4128,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u28 Z1395 28),(R u112 (R u111 Z2414 111) 112),Z3613⟩,⟨Z525,(R u65 Z1673 65),Z2700,Z3861⟩,⟨(R u50 Z863 50),(R u6 Z1912 6),Z2839,Z3955⟩,⟨Z1105,(R (R Z2194 u44 44) u59 59),(R u111 Z3257 111),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4060,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1190,(R u112 Z2267 112),Z3333⟩,⟨⟨(R u1 Z377 1),Z4163,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u32 Z1494 32),(R u112 Z2487 112),Z3719⟩,⟨(R Z628 u69 69),Z1751,(R u50 Z2760 50),Z3899⟩,⟨Z937,(R u7 Z1974 7),Z2887,Z3980⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4080,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u28 Z1283 28),Z2336,Z3390⟩,⟨Z443,Z1534,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3786⟩,⟨(R u70 Z677 70),(R (R Z1820 u44 44) u52 52),(R Z2800 u114 114),Z3919⟩,⟨Z1006,(R u112 Z2054 112),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61),Z3998⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4112,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u28 Z1383 28),(R u112 Z2366 112),Z3521⟩,⟨Z484,(R Z1582 u96 96),Z2681,Z3829⟩,⟨(R u112 Z778 112),Z1869,Z2819,Z3941⟩,⟨(R u6 Z1067 6),(R (R Z2140 u44 44) u58 58),(R (R Z3205 u122 122) u125 125),Z4020⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4134,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1453 u25 25) u61 61),(R u111 Z2420 111),Z3652⟩,⟨(R Z574 u92 92),Z1695,(R Z2721 u61 61),Z3873⟩,⟨Z882,(R u6 Z1921 6),Z2845,Z3959⟩,⟨(R u7 Z1127 7),(R u112 Z2250 112),(R u112 Z3293 112),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4065,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1213 u96 96),Z2283,Z3341⟩,⟨⟨(R u65 Z399 65),Z4167,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1500,(R u57 (R u50 Z2497 50) 57),Z3735⟩,⟨(R u6 Z642 6),Z1763,(R u50 Z2766 50),Z3905⟩,⟨Z951,(R u111 (R u71 Z1999 71) 111),Z2896,Z3984⟩⟩,⟨⟨⟨Z161,Z4086,Z161,Z161⟩,Z1322,Z2348,Z3427⟩,⟨Z454,(R u32 Z1541 32),(R (R Z2618 u52 52) u59 59),Z3801⟩,⟨(R u7 Z700 7),Z1828,(R Z2805 u114 114),Z3927⟩,⟨(R Z1025 u5 5),(R u57 Z2072 57),(R (R Z3099 u122 122) u123 123),Z4007⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4118,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u32 (R u28 Z1387 28) 32),(R u112 Z2371 112),Z3566⟩,⟨Z495,(R u32 Z1589 32),Z2691,Z3835⟩,⟨(R u1 Z811 1),Z1884,Z2824,Z3945⟩,⟨(R u70 Z1086 70),(R (R Z2164 u105 105) u122 122),Z3211,Z4026⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4138,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u89 Z1460 89),(R u111 Z2427 111),Z3663⟩,⟨(R Z579 u92 92),(R u50 Z1707 50),Z2736,Z3877⟩,⟨Z898,(R u70 Z1940 70),Z2850,Z3967⟩,⟨(R u71 Z1144 71),(R u112 Z2255 112),Z3301,Z4045⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
