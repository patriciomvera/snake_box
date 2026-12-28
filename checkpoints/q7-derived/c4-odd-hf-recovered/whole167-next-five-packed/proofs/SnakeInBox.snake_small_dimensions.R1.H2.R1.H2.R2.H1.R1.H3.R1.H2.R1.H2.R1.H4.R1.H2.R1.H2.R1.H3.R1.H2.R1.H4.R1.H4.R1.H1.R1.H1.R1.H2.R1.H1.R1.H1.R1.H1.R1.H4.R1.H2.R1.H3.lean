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
private def s2467024 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 0x7f03200fc048) (lf 286739) (lf 286739)) (lf 11879686315) (lf 0x1dc0de068033c1940c6) (lf 0x7e83b01b80bc)) (node (lf 401425) (lf 0x5f02e016e0a6) (lf 68725718556749) (lf 3277119)) (node (lf 10537361557) (lf 34638576148511) (lf 0x74839c18e0a7) (lf 139271)) (node (lf 30239321546787) (lf 15503794375) (lf 69826572574799) (lf 12080840728))) (node (node (node (lf 1105927) (lf 0x7303800cc060) (lf 1105927) (lf 1105927)) (lf 4228243499) (lf 0x7883841a20cd) (lf 3195139)) (node (lf 0x22801c00c0054024004) (lf 12416639129) (lf 69825364451359) (lf 3342673)) (node (lf 6375596055) (lf 17114325151) (lf 0xf807803a41cc0a8) (lf 688135)) (node (lf 0x7382bc14e0a3) (lf 0x1d00d8068032418c088) (lf 0x7883bc1ce0af) (lf 11275026472))) (node (node (node (lf 0x1900a8048022410c084) (lf 0x7e03c00f8070) (lf 0x1900a8048022410c084) (lf 0x1900a8048022410c084)) (lf 62125695672361) (lf 0x6f036018c096) (lf 3244303)) (node (lf 18143619768341) (lf 33539064487963) (lf 0x70837c1ba0a1) (lf 139269)) (node (lf 53328528777241) (lf 0xbe05e02e01600a0) (lf 0x7703ac1940aa) (lf 17046683655)) (node (lf 0x1700b00548298148088) (lf 6241755205) (lf 62129856946257) (lf 16644472952))) (node (node (lf 647185) (lf 0x5e82d414a095) (lf 50583642390554) (lf 3195173)) (node (lf 0x23403a00f0070036012) (lf 12685107373) (lf 7181459523) (lf 1089620)) (node (lf 3422904355) (lf 46734412161093) (lf 0x7883b41d60cd) (lf 737297)) (node (lf 0x7582ec15e0ab) (lf 6376005711) (lf 802866) (lf 12482986042)))) (node (node (node (node (lf 1335429) (lf 15704342612) (lf 1335429) (lf 1335429)) (lf 12685025453) (lf 53331750395977) (lf 8523726942)) (node (lf 1450129) (lf 0x5f02dc14c096) (lf 0x7e83841ba09d) (lf 3211591)) (node (lf 12684894365) (lf 69823216672815) (lf 0xee074039c18c0a6) (lf 10200743943)) (node (lf 56628540153895) (lf 44535120453701) (lf 69826438324271) (lf 10201235480))) (node (node (node (lf 581639) (lf 0x7e03800f8060) (lf 581639) (lf 581639)) (lf 11879702699) (lf 0x1e00e00688338198090) (lf 3350935)) (node (lf 98966516703364) (lf 12416622761) (lf 15101321375) (lf 3342687)) (node (lf 10805829783) (lf 0x7f82fc1760af) (lf 1925227) (lf 15033171975)) (node (lf 0x1cc0ae054029c144086) (lf 58829979639883) (lf 0x7783ac1ce0cf) (lf 0x7c02a00f0028))) (node (node (node (lf 630813) (lf 0x7f03f00fc07c) (lf 630813) (lf 630813)) (lf 0x7882c415e0a9) (lf 16711885001) (lf 3195157)) (node (lf 0x380100064028008) (lf 0x3e01e00ec06401a) (lf 0x1c20de06e03601a00a0) (lf 10200743941)) (node (lf 10805829785) (lf 0x5f02e01600a0) (lf 8389501035) (lf 11274616849)) (node (lf 0x1d00b805802a4148088) (lf 13758980293) (lf 62129789599792) (lf 0x6402d8090036))) (node (node (lf 1433745) (lf 0x5e02d4148094) (lf 68725987057755) (lf 3309863)) (node (lf 12483526811) (lf 0x7e82f41760b5) (lf 7315431461) (lf 15033475168)) (node (lf 93469629776035) (lf 0x5100a804c0240114084004) (lf 0x7e83c41da0cd) (lf 15435874321)) (node (lf 0xea05d02b81580ab) (lf 6375989319) (lf 16711876792) (lf 0x7802e80e003a)))) (node (node (node (node (lf 73733) (lf 17046683732) (lf 73733) (lf 73733)) (lf 15906349229) (lf 0x5400e00510270130090010) (lf 17114710238)) (node (lf 3422724115) (lf 66524279136281) (lf 0x7e037419809c) (lf 3162443)) (node (lf 14832607389) (lf 12819325111) (lf 0x7883a41ce0a9) (lf 1474567)) (node (lf 0x4980cc02e014009c044006) (lf 43985364631560) (lf 0x5b80fc07003781a809c02e) (lf 0x7502600d4018))) (node (node (node (lf 1630343) (lf 0x7c03980f0066) (lf 1630343) (lf 1630343)) (lf 11745452199) (lf 50583239688212) (lf 3178765)) (node (lf 0x22c01e00c005c024006) (lf 0x7c82e416a0a9) (lf 17114587295) (lf 3309935)) (node (lf 12819095707) (lf 0x1fc0bf05d02d815c09e) (lf 61030076801067) (lf 15704342535)) (node (lf 0x3801800a404c024) (lf 0x75833c19a0cb) (lf 0x7f83bc1ce0cf) (lf 12483723322))) (node (node (lf 1679505) (lf 16174686377) (lf 0x708364192099) (lf 3227927)) (node (lf 0x1700a004c8258128088) (lf 0x5e02ec15409a) (lf 0xe106e03601a00a0) (lf 1474565)) (node (lf 15100813469) (lf 6644342851) (lf 8389533805) (lf 12214255633)) (node (lf 0x25403a01700b0056022) (lf 14832771277) (lf 0x7883a41a20b1) (lf 0x7302d80cc036))) (node (node (lf 1695879) (lf 34638307680295) (lf 51133398294557) (lf 3260721)) (node (lf 6241361947) (lf 12685058205) (lf 7248314404) (lf 15704563818)) (node (lf 0x24802c0140094044004) (lf 1630279) (lf 0xfc07803b41980ac) (lf 16107044881)) (node (lf 4094009387) (lf 14966989007) (lf 8389492828) (lf 13422461000)))) (node (node (node (node (lf 1122437) (lf 16107044954) (lf 1122437) (lf 1122437)) (lf 3288719399) (lf 0x78834419e0c9) (lf 0x7f83b81bc0be)) (node (lf 0x3200d0058028013) (lf 0x5c82dc16a0a9) (lf 53332690034719) (lf 3342667)) (node (lf 6375612447) (lf 12819292335) (lf 0x7c83c41d20c9) (lf 12482723847)) (node (lf 0x5b82bc1520a7) (lf 0x1d00d8068032418c0c4) (lf 0x7883bc1d60cf) (lf 12080971816))) (node (node (node (lf 0x420090028008002400c004) (lf 0x7c03a80f006a) (lf 0x420090028008002400c004) (lf 0x420090028008002400c004)) (lf 16040452263) (lf 14967054535) (lf 3293453)) (node (lf 12282175639) (lf 16711622809) (lf 53332622934048) (lf 3219847)) (node (lf 14966841503) (lf 12819243169) (lf 0x7703b01d60ca) (lf 16643981319)) (node (lf 0x3801800a4048008) (lf 7315497035) (lf 0x1e00ef075039819c0ae) (lf 15033860192))) (node (node (lf 1679533) (lf 3691405331) (lf 52233044189211) (lf 3244315)) (node (lf 1269787) (lf 68723570860061) (lf 811043) (lf 12482723845)) (node (lf 2617548835) (lf 46734143692867) (lf 68727060930605) (lf 13422362641)) (node (lf 0x5d82b41560a3) (lf 15906611405) (lf 0xf107703b01a00b0) (lf 0x7e02d80f8036))) (node (node (lf 0xce0570278120086) (lf 0x3e01c00dc064016) (lf 68725987057749) (lf 3178813)) (node (lf 4093878293) (lf 0x7e82f416a0ad) (lf 60480052543526) (lf 16912449541)) (node (lf 0xac0540294144084) (lf 0x28c066027012008e006) (lf 62129856929871) (lf 16912621692)) (node (lf 7315267629) (lf 16040714443) (lf 0x7e83b41ba0bd) (lf 0x7503200d4048))))) (node (node (node (node (node (lf 548883) (lf 737364) (lf 548883) (lf 548883)) (lf 11611234469) (lf 1712209) (lf 0x7e83b01b80bc)) (node (lf 663569) (lf 0x5f02e016e096) (lf 68725718556701) (lf 3350935)) (node (lf 12684861595) (lf 69823216705591) (lf 0x7703a01ce0c6) (lf 1187847)) (node (lf 56627600613411) (lf 15503843527) (lf 69826572574767) (lf 0x5b026006c018))) (node (node (node (lf 73735) (lf 0x7503800d4060) (lf 73735) (lf 73735)) (lf 4228243495) (lf 0x7883841a20c9) (lf 3219847)) (node (lf 0x22805400e0054024004) (lf 16711622839) (lf 0x2bc06002f816809c01e) (lf 3277149)) (node (lf 6375858207) (lf 0x5f82ec16e0af) (lf 0xf007483981900a8) (lf 1106004)) (node (lf 0x7382dc14e0a3) (lf 0x1d00d80680324188088) (lf 0x7f83c41de0cf) (lf 0x7002a00c0028))) (node (node (node (lf 237585) (lf 0x7f03c00fc070) (lf 237585) (lf 237585)) (lf 0x26003101700b0050010) (lf 15101272265) (lf 3260687)) (node (lf 0x38010006402c014) (lf 34638576115755) (lf 0x70837c1a20a1) (lf 1187845)) (node (lf 0x24002100f0070030010) (lf 0x5f02f01700b0) (lf 1941613) (lf 17046757502)) (node (lf 0x1d00b805802a414c0a4) (lf 7315497029) (lf 62129789829200) (lf 16912908412))) (node (node (lf 647215) (lf 0x5e02e016a0a4) (lf 51683154018330) (lf 3227941)) (node (lf 0x23405a01d007803801b) (lf 12685107357) (lf 7181459491) (lf 737285)) (node (lf 11208532131) (lf 5167980613) (lf 0x7883b41d60ad) (lf 1187930)) (node (lf 0x7582ec1560a3) (lf 7449747535) (lf 2039929) (lf 0x7002e80c003a)))) (node (node (node (node (lf 1335431) (lf 16107044948) (lf 1335431) (lf 1335431)) (lf 15906250925) (lf 62128917192781) (lf 8523726910)) (node (lf 1712273) (lf 1515577) (lf 0x7e03801ba0cc) (lf 3227975)) (node (lf 14832378013) (lf 69823216672799) (lf 0x77039c18c0a6) (lf 10201653272)) (node (lf 56628540137507) (lf 44535120437257) (lf 69826438291535) (lf 10201284632))) (node (node (node (lf 1122439) (lf 0x7f03800fc060) (lf 1122439) (lf 1122439)) (lf 11879702695) (lf 6174711876) (lf 3178761)) (node (lf 1237015) (lf 12416622745) (lf 0x7f83841be0cf) (lf 3211631)) (node (lf 12819112095) (lf 0x7f82fc17609f) (lf 61030211084363) (lf 15033491552)) (node (lf 0x1cc0b6057029c144086) (lf 58829979607107) (lf 0x7783ac1ce0af) (lf 0x7e02a00f8028))) (node (node (lf 630829) (lf 16174686383) (lf 14564270233) (lf 3227925)) (node (lf 88520954929301) (lf 0x3e01d80c805401a) (lf 0xe106f03701b00a0) (lf 10201636888)) (node (lf 0x70828413e099) (lf 0x5e02e01600a0) (lf 7315742797) (lf 11275477032)) (node (lf 1400875) (lf 14832738507) (lf 62129655382064) (lf 12214501430))) (node (node (lf 1695889) (lf 0xbc05c02d4148094) (lf 53332555816989) (lf 3195179)) (node (lf 1286173) (lf 0x7e82f41760ad) (lf 7248560196) (lf 15435874309)) (node (lf 1351717) (lf 13423386756) (lf 0x7e83c41da0ad) (lf 15436226662)) (node (lf 1417261) (lf 7449731143) (lf 0x7c83a01b00b8) (lf 0x7c02e80f003a)))) (node (node (node (node (lf 172037) (lf 15033172058) (lf 172037) (lf 172037)) (lf 0x1d80bc05802b41540a4) (lf 0x5400e00600288138098010) (lf 17114710206)) (node (lf 1812127763) (lf 66524279021593) (lf 1826911) (lf 3195211)) (node (lf 1302559) (lf 12819325103) (lf 0x7c83a41ce0c9) (lf 1474695)) (node (lf 96218610196643) (lf 43985364615176) (lf 0x5b80fc06f035019809c02e) (lf 0x7802600e0018))) (node (node (node (lf 1122313) (lf 0x7e03980f8066) (lf 1122313) (lf 1122313)) (lf 12819226795) (lf 50583239688212) (lf 3195149)) (node (lf 0x22c03600f005c024006) (lf 0x7c82e416a099) (lf 0xfe070037c19c09e) (lf 3342703)) (node (lf 14966579355) (lf 12819341497) (lf 0x6e03601ac0c404a) (lf 15704580202)) (node (lf 0x300148098048008) (lf 13826097355) (lf 0x7f83bc1ce0af) (lf 13423247432))) (node (node (lf 1417349) (lf 0x1e00b105702b0150090) (lf 0x7c83841b2099) (lf 3277079)) (node (lf 0x1b00b804c8258128088) (lf 0x5f02ec15409a) (lf 843875) (lf 1474693)) (node (lf 15100813465) (lf 5033746499) (lf 7584194637) (lf 12215001142)) (node (lf 0x25406a01700b0056022) (lf 15906513101) (lf 0xf107703b01d00d0) (lf 0x7502d80d4036))) (node (node (lf 1433759) (lf 30239992635415) (lf 68725718605901) (lf 3309873)) (node (lf 2214830101) (lf 16980091061) (lf 1892455) (lf 16107044869)) (node (lf 99517145063587) (lf 56629748359235) (lf 1957999) (lf 16107315312)) (node (lf 7315234859) (lf 16040730831) (lf 8389492796) (lf 13422510152)))) (node (node (node (node (lf 1220741) (lf 16643981402) (lf 1220741) (lf 1220741)) (lf 4228259887) (lf 0x7883841a20cf) (lf 0x7f83b81bc0be)) (node (lf 1220629) (lf 0x5c82dc16a099) (lf 69825498701903) (lf 3178833)) (node (lf 4228112411) (lf 12819292319) (lf 0x7c83c41d20a9) (lf 12483354682)) (node (lf 0x7382bc1520a7) (lf 0x1b00d00648318188088) (lf 0x7883bc1d60af) (lf 0x5b02a006c028))) (node (node (node (lf 0x6482a4132089) (lf 0x7e03a80f806a) (lf 0x6482a4132089) (lf 0x6482a4132089)) (lf 16040583343) (lf 1827015) (lf 3326221)) (node (lf 12282224791) (lf 0x7c82e4152099) (lf 0x6102f01700a0020) (lf 1105925)) (node (lf 0x1bc0be050027c134096) (lf 12685090993) (lf 0x7703b01d60aa) (lf 16644104312)) (node (lf 97318121824421) (lf 5436448837) (lf 0x1fc0f007783a819c0ae) (lf 15436513382))) (node (node (lf 0xcc0560270120084) (lf 3959840803) (lf 51683221266506) (lf 3277083)) (node (lf 50031738724379) (lf 0x13c01e80e805801c) (lf 7181492323) (lf 12483338298)) (node (lf 2885984291) (lf 4899512387) (lf 8389501005) (lf 13422960712)) (node (lf 0x7582ec15a0ab) (lf 1695823) (lf 0xf107703a01a00b0) (lf 0x7f02d80fc036))) (node (node (lf 1187857) (lf 0x3801b80c804c016) (lf 53332555767837) (lf 3277117)) (node (lf 6241361941) (lf 0x7e82f416a09d) (lf 56631426072614) (lf 16912523388)) (node (lf 0xb40560294144084) (lf 0x28c066027011c084006) (lf 62129856929839) (lf 17046683665)) (node (lf 4094009381) (lf 14966972615) (lf 16980476124) (lf 0x7803200e0048))))) (node (node (node (node (node (lf 548899) (lf 15033172052) (lf 548899) (lf 548899)) (lf 15906218155) (lf 62127843434569) (lf 2089087)) (node (lf 1187977) (lf 0x5c02dc14c096) (lf 0x5700c005d02d015009801c) (lf 3195205)) (node (lf 14832345243) (lf 69823216705583) (lf 0x7703a01ce0a6) (lf 1105937)) (node (lf 30239724216359) (lf 0xe6067032018e086) (lf 69826438324327) (lf 0x5d0260074018))) (node (node (node (lf 188423) (lf 0x7803800e0060) (lf 188423) (lf 188423)) (lf 7449468967) (lf 0x1c00d10670330190090) (lf 3227907)) (node (lf 99516339658901) (lf 0x7c82e416e0a9) (lf 15101321423) (lf 3277151)) (node (lf 0xbc03e010007c034016) (lf 0x5f82ec16e09f) (lf 0xf807483981900a8) (lf 737287)) (node (lf 0x7382dc15e0a7) (lf 1663051) (lf 0x7f83c41de0af) (lf 0x7502a00d4028))) (node (node (node (lf 368657) (lf 0x7e03e00f8078) (lf 368657) (lf 368657)) (lf 0x26007001880b0050010) (lf 16711950553) (lf 3293455)) (node (lf 0x3800c8058028008) (lf 34638576115739) (lf 0x7083641a20a1) (lf 1089553)) (node (lf 0x2400600108078038010) (lf 0x5f02f01700a0) (lf 7584194667) (lf 10200743953)) (node (lf 0x1d00b80548298148088) (lf 7315628109) (lf 62129789829168) (lf 17047126142))) (node (node (lf 0x21c04e0170078020006) (lf 0x5e02e016a094) (lf 1810525) (lf 3211559)) (node (lf 0x5d827c13a09b) (lf 16980091067) (lf 7315677253) (lf 1089626)) (node (lf 11476967587) (lf 5704851525) (lf 0x7e83b41d60cd) (lf 15033171985)) (node (lf 0xba05702b01560a2) (lf 6375989323) (lf 16712007896) (lf 0x7302e80cc03a)))) (node (node (node (node (lf 10872733828) (lf 16643981396) (lf 10872733828) (lf 10872733828)) (lf 12684992677) (lf 62128917192777) (lf 8523595838)) (node (lf 1543675923) (lf 31339772715033) (lf 0x70037419809c) (lf 3260743)) (node (lf 12684861589) (lf 0x27c03f01d00d805c01e) (lf 0x7c83c41d20e7) (lf 11274616839)) (node (lf 56628540203047) (lf 43985364631620) (lf 69826438291503) (lf 0x7002600c0018))) (node (node (node (lf 1237127) (lf 0x7503980d4066) (lf 1237127) (lf 1237127)) (lf 12819243183) (lf 6174711828) (lf 3227913)) (node (lf 30238247673875) (lf 16711622837) (lf 0x7f83841be09f) (lf 3244399)) (node (lf 14966595743) (lf 0x7f82fc16e0af) (lf 61030211084331) (lf 15435874311)) (node (lf 1384489) (lf 0x29405a0270130096042) (lf 0x7f83bc1d60cf) (lf 0x7f02a00fc028))) (node (node (lf 0x21804c0160070020004) (lf 11879686313) (lf 16711884953) (lf 3277077)) (node (lf 84122774184073) (lf 0x5f02f01760aa) (lf 0xe106f03701a00a0) (lf 11274616837)) (node (lf 15100813471) (lf 4765294659) (lf 7315742765) (lf 1474577)) (node (lf 58827831877675) (lf 15906480331) (lf 0x7883bc1a20b1) (lf 12214550582))) (node (node (lf 1302663) (lf 1499191) (lf 51133398294605) (lf 3309867)) (node (lf 1946378261) (lf 0x7e82f417609d) (lf 7248560164) (lf 15436128358)) (node (lf 2751766563) (lf 13691822212) (lf 0xf007683a81980ac) (lf 15704342545)) (node (lf 3288703019) (lf 7449862223) (lf 0x7c83a01b00b8) (lf 0x7e02e80f803a)))) (node (node (node (node (lf 303109) (lf 15435874394) (lf 303109) (lf 303109)) (lf 1433647) (lf 0x68833c19a0c9) (lf 17114579134)) (node (lf 3422740499) (lf 0x13801c80d8050018) (lf 53332690034767) (lf 3244363)) (node (lf 2214846487) (lf 12819325087) (lf 0x7c83a41ce0a9) (lf 12214255623)) (node (lf 0x5b82a414e0a3) (lf 0x74832418e0c5) (lf 0x7883bc1d60e7) (lf 0x7e02600f8018))) (node (node (node (lf 40134926082057) (lf 0x7f03980fc066) (lf 40134926082057) (lf 40134926082057)) (lf 16040452267) (lf 1827033) (lf 3244301)) (node (lf 0x5b827c132097) (lf 12416524441) (lf 1843297) (lf 3252619)) (node (lf 12819095703) (lf 12819341489) (lf 0x6e03601ac0c402a) (lf 16107044871)) (node (lf 0x380148098048008) (lf 1679437) (lf 0x1fc0f007783a81cc0ce) (lf 1474644))) (node (node (lf 1417373) (lf 3959873587) (lf 0x7c8364192099) (lf 3162395)) (node (lf 0x1b00b8050026412c088) (lf 1548349) (lf 876643) (lf 12214255621)) (node (lf 0x1c00a104f0270130090) (lf 0x620250118088043) (lf 7584194605) (lf 12482723857)) (node (lf 96218878664867) (lf 14832738501) (lf 0xf107703b01d00b0) (lf 0x7802d80e0036))) (node (node (lf 1695903) (lf 34638307581975) (lf 68725718605853) (lf 3277107)) (node (lf 4093911069) (lf 16980091053) (lf 61029808365607) (lf 16107217008)) (node (lf 99517413499043) (lf 56630151028807) (lf 62129856929895) (lf 16643981329)) (node (lf 3288703013) (lf 13893198023) (lf 8389361724) (lf 0x7003200c0048)))) (node (node (node (node (lf 1351813) (lf 16912449626) (lf 1351813) (lf 1351813)) (lf 7449485359) (lf 0x70834419a0c9) (lf 3162371)) (node (lf 46730922074131) (lf 0x7c82e416e0b5) (lf 69825498701855) (lf 3211601)) (node (lf 6375596059) (lf 17114325175) (lf 0x7883a41920a9) (lf 13422362631)) (node (lf 0x7382dc1520a7) (lf 0x1d00d00648318188088) (lf 0x7f83c41de0e7) (lf 0x5d02a0074028))) (node (node (node (lf 0x150098048022410c084) (lf 0x7f03a80fc06a) (lf 0x150098048022410c084) (lf 0x150098048022410c084)) (lf 0x1dc0be05802bc1540a6) (lf 1630359) (lf 3162383)) (node (lf 0xb604f026012e086) (lf 1531963) (lf 53332622835744) (lf 1089543)) (node (lf 1318945) (lf 12685090977) (lf 0xee07603ac1940aa) (lf 16912449543)) (node (lf 0x7482c41520a5) (lf 6241787981) (lf 0x1fc0ef075039819c0ae) (lf 15704948842))) (node (node (lf 253969) (lf 3959840787) (lf 51683221266458) (lf 3211553)) (node (lf 50031738740763) (lf 0x13c03e00f407402c) (lf 6913024067) (lf 13422862408)) (node (lf 3422855203) (lf 5167947843) (lf 8389500973) (lf 688145)) (node (lf 0x5d82bc1560a3) (lf 5436465227) (lf 0xf107603a01a00b0) (lf 0x6402e809003a))) (node (node (lf 139273) (lf 0x3e01c00dc04c016) (lf 68725987057741) (lf 3309885)) (node (lf 6241624093) (lf 1564735) (lf 60480052314150) (lf 17046683653)) (node (lf 0xb405602a014a084) (lf 13893181639) (lf 69826572574823) (lf 17046839422)) (node (lf 7315234853) (lf 16040714439) (lf 16980476092) (lf 0x7c03200f0048))))) (node (node (node (node (node (lf 0x204042011004800c004) (lf 15435874388) (lf 0x204042011004800c004) (lf 0x204042011004800c004)) (lf 11879686309) (lf 62128917192783) (lf 69826438225983)) (node (lf 1319057) (lf 0xbe05c02dc14c096) (lf 0x7e83841ba0cd) (lf 3162439)) (node (lf 10805813397) (lf 69823216705567) (lf 0x74039c18c0a6) (lf 1187975)) (node (lf 56628003282983) (lf 1646665) (lf 69826438324303) (lf 0x640260090018))) (node (node (node (lf 319495) (lf 0x7c03800f0060) (lf 319495) (lf 319495)) (lf 7449600047) (lf 0x1e00d10670330190090) (lf 3260675)) (node (lf 85772108734596) (lf 0x7c82e416e099) (lf 17114603743) (lf 3318163)) (node (lf 10805829787) (lf 0x7f82fc1760b7) (lf 0xf807803a41900a8) (lf 1106010)) (node (lf 0x16c0ae054029c144086) (lf 58829979623499) (lf 0x7f83bc1d60e7) (lf 0x7802a00e0028))) (node (node (node (lf 630801) (lf 0x7f03e00fc078) (lf 630801) (lf 630801)) (lf 11879702697) (lf 15101272217) (lf 3326223)) (node (lf 0x38010006402c008) (lf 0x3e01e00ec06402a) (lf 0xe106f03701b00d0) (lf 1187973)) (node (lf 10805829789) (lf 0x5f02f01600a0) (lf 68727060930667) (lf 10201735192)) (node (lf 0x1d00b805802a414c088) (lf 14027432139) (lf 0x7103701b00a0030) (lf 0x5d02d8074036))) (node (node (lf 1302673) (lf 0x5c02d4148094) (lf 53332555817045) (lf 3227943)) (node (lf 10604478619) (lf 0x5e82ec16a09d) (lf 6644342821) (lf 15033171973)) (node (lf 11476983971) (lf 5704884293) (lf 0x7e83b41d60ad) (lf 15033573472)) (node (lf 0xea05702b01560a2) (lf 7449731147) (lf 16712007864) (lf 0x7502e80d403a)))) (node (node (node (node (lf 1089541) (lf 16912449620) (lf 1089541) (lf 1089541)) (lf 15906218149) (lf 0x5400c00510270130090010) (lf 69826371108926)) (node (lf 1812111379) (lf 66524279136297) (lf 0x7e03801ba09c) (lf 3342663)) (node (lf 14832345237) (lf 0x27c07e01f80e805c01e) (lf 0x7883a41ce0c9) (lf 11275395112)) (node (lf 0x49806c02e014009c044006) (lf 40136872591368) (lf 0x5b80e006f035019809c02e) (lf 0x7302600cc018))) (node (node (node (lf 1368199) (lf 0x7803980e0066) (lf 1368199) (lf 1368199)) (lf 16040468655) (lf 5704810516) (lf 3293449)) (node (lf 30238650343447) (lf 0x5c82d4152099) (lf 17114587343) (lf 3285391)) (node (lf 10671579287) (lf 0x7f82fc16e09f) (lf 61030076801099) (lf 15436144742)) (node (lf 26940786663461) (lf 0x29406a0270130096042) (lf 0x7f83bc1d60af) (lf 12215287862))) (node (node (lf 1286289) (lf 16174686381) (lf 0x7c83841b20c9) (lf 3211543)) (node (lf 88520954912905) (lf 0x5f02f017609a) (lf 0xe106f03601a00a0) (lf 11275378728)) (node (lf 10805813401) (lf 5033730115) (lf 68726792478797) (lf 1474705)) (node (lf 58827831894059) (lf 14027432133) (lf 0x7883b41d20b1) (lf 0x7002d80c0036))) (node (node (lf 1433735) (lf 34638441930791) (lf 68725718605909) (lf 3211569)) (node (lf 4093878299) (lf 12685058221) (lf 6577225764) (lf 15704342533)) (node (lf 3020234789) (lf 0x66032018a084) (lf 0xfc07683a81980ac) (lf 15704662122)) (node (lf 3020251173) (lf 14027448523) (lf 2072701) (lf 0x7f02e80fc03a)))) (node (node (node (node (lf 565253) (lf 15704342618) (lf 565253) (lf 565253)) (lf 3288719403) (lf 0x70834419e0cd) (lf 0x7f83b81bc0be)) (node (lf 3422773267) (lf 12416639157) (lf 69825498701915) (lf 3293515)) (node (lf 4228128799) (lf 17114325179) (lf 0x74839c1920a9) (lf 12214919222)) (node (lf 0x7382a414e0a3) (lf 0x7483441920c5) (lf 0x7f83c41de0eb) (lf 0x7f02600fc018))) (node (node (node (lf 0x420050018008002400c004) (lf 0x7803a80e006a) (lf 0x420050018008002400c004) (lf 0x420050018008002400c004)) (lf 12819226791) (lf 1777815) (lf 3260685)) (node (lf 10671562903) (lf 16711622825) (lf 53332622934096) (lf 3187075)) (node (lf 14966579351) (lf 12819308721) (lf 0x6c035818809402a) (lf 16107233392)) (node (lf 0x3801800a404c008) (lf 5167996997) (lf 0x1fc0f007783a81cc0ae) (lf 1474650))) (node (node (lf 1679517) (lf 3691405347) (lf 52233044189259) (lf 3195163)) (node (lf 0x1b00b80500264128088) (lf 68723570860077) (lf 811075) (lf 12214902838)) (node (lf 1335331) (lf 1613893) (lf 68727060930637) (lf 12483436602)) (node (lf 0x7582bc15a0ab) (lf 15906480325) (lf 0x1e20ee07603a01a00b0) (lf 0x7c02d80f0036))) (node (node (lf 1695919) (lf 0x3e01c00dc064026) (lf 53332555767885) (lf 3178809)) (node (lf 6241394717) (lf 16980091037) (lf 60480052543558) (lf 16644087928)) (node (lf 99517413531813) (lf 0x28c04e024011c084006) (lf 69826572574827) (lf 16912449553)) (node (lf 4094042157) (lf 14966972619) (lf 68726725247036) (lf 0x7303200cc048)))) (node (node (node (node (lf 1613957) (lf 17046683738) (lf 1613957) (lf 1613957)) (lf 3154468903) (lf 0x78834419a0c9) (lf 3187075)) (node (lf 46731190542357) (lf 12416639145) (lf 69825364451407) (lf 3244369)) (node (lf 4228112407) (lf 17114325167) (lf 0x7c83a41920a9) (lf 13422878792)) (node (lf 0x5b82bc14e0a3) (lf 0x1d00d80648318188088) (lf 0x7883bc1ce0cf) (lf 11274977320))) (node (node (node (lf 0x190098048022410c084) (lf 0x7c03c00f0070) (lf 0x190098048022410c084) (lf 0x190098048022410c084)) (lf 1450033) (lf 14966907031) (lf 3211535)) (node (lf 1253401) (lf 34638710399003) (lf 53332488618016) (lf 1106053)) (node (lf 53328528793625) (lf 12416589985) (lf 0x7603ac1940aa) (lf 16912539772)) (node (lf 0x7482e41520a5) (lf 7315529805) (lf 1974385) (lf 16107602032))) (node (node (lf 385041) (lf 0x26403a01b00cc044012) (lf 0x5e02e016c09401a) (lf 3277089)) (node (lf 50031738707987) (lf 12685107381) (lf 6913024035) (lf 688133)) (node (lf 3422871587) (lf 5704818755) (lf 0x7e83c41da0eb) (lf 1187924)) (node (lf 0x7582bc1560a3) (lf 5436465223) (lf 811059) (lf 12482936890))) (node (node (lf 270353) (lf 0x3e01b80c804c016) (lf 68725987057693) (lf 3211583)) (node (lf 10805813403) (lf 34638576148527) (lf 0x7783a41ce0c7) (lf 17046741118)) (node (lf 1368103) (lf 0x73833c1920c7) (lf 62129856897071) (lf 92369177608216)) (node (lf 7315365933) (lf 16040845519) (lf 16980345020) (lf 0x7e03200f8048))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x141a425c17304cd 0x18fc032484d832e 0x188435c863e909f 0x634428c00700ca) (w 0xd943fa48538316 0x215e181860a90ab 0x16a42cc2df059d 0x1a6a42dc5670aca)) (q (w 0x18c242ec63d0d6e 0x1c026861d0d6e 0x187630e800690bf 0x18ca430c57509f1) (w 0x218e02686338c46 0xf3402d463f8c7e 0x219629d85410422 0x2012433c2ed10b5))) (q (q (w 0x62413b485590aa 0x21ae04d842c90d3 0x1e2436c5a30c21 0x17ea437c32b0652) (w 0x15d44104871879a 0x21d611d807890e7 0x14d243bc5950a81 0x150243cc4d50a8a)) (q (w 0xff443a487b83c6 0x85e10b81d090eb 0x188c31084d7000d 0x21c61e588708c47) (w 0x13ba43ec4d309d9 0xbcc2fe487f86ca 0x220e14e82849103 0x133a442c2f30695)))) (q (q (q (w 0x1782443c443094e 0x1ad4345488989b6 0x222e1c085068d17 0x17a2446c2ad0bcd) (w 0xa8c2f3488f8546 0x199e35a86669123 0x54449c4d309dd 0x225e3758895802e)) (q (w 0x182a44cc4690be9 0xac42f5489b8afa 0x227e2068392913b 0x16a450c2990509) (w 0x169403c48a385ea 0x9441a548a58962 0x22a614b8282914f 0x2162455c4970c19))) (q (q (w 0x11242f248ad862e 0x22c6249860c915f 0x22ce00b8013085d 0x11142f248b58dbe) (w 0x22e62ce8612916f 0x145445dc2b70bcd 0x22fe1288348917b 0x230617982970689)) (q (w 0x21f2461c2e5059d 0x1ae432b48c58aa2 0x231e25780788caf 0x232630683ed0c15) (w 0x1952465c51f1139 0xe0422046558d6e 0x233e28c85e4919b 0x1822468c56b00b5))))) (q (q (q (q (w 0xab42f448d38926 0xf8e1f1860891ab 0x183a46bc29d0bd1 0x1e246cc49f0b0e) (w 0x229430a48db846e 0x67445048a58c26 0x237e2c6860a91bb 0x1842470c3810a05)) (q (w 0x1412471c4af0b62 0xc4414148e5833a 0x134c2be84f891cf 0x23ae26984fa91d3) (w 0x2342476c31d1151 0x15a42ee48ef8ad2 0x23ce2c5860891e3 0x17fa47ac57d0c11))) (q (q (w 0xa742f548f785e6 0x23ee24984bc91f3 0x12f247ec5510be1 0x18a432348ff881a) (w 0x9441a0462980ca 0xb7c13146478552 0x229e15488a69203 0x1e2481c2a9117d)) (q (w 0xf841f149058642 0x190c357868087c7 0x17a2186c065061a 0x5fc28246818566) (w 0x24262a486ee920f 0x142a485c1a30509 0x15cc304490d82fe 0x24462cf8502921f)))) (q (q (q (w 0x1102489c15301a9 0x245e252891586fa 0xa1248cc5730c15 0x64c0e2491b832a) (w 0x247e2258912923b 0x2342490c2510685 0x131a468c10b07b2 0xdfc2814923894a)) (q (w 0x249e1798264924b 0x244a494c451099d 0xc7430a4913856a 0x168c20c85da9257) (w 0xc7c2d28618925b 0x4a409a83468c33 0x24c617b85fe925f 0x15ba499c3d506d9))) (q (q (w 0x24d61ec805b0912 0xa02488c3831221 0x6842824937853e 0xbdc45149398b42) (w 0x24ee0ce81c69147 0xf241b6493d853e 0x1a4635b86908793 0x163c32286a70d61)) (q (w 0xd94275458f80ca 0x24fe2a385f08d63 0xd1a4a0c5490be1 0x18724a1c2fd05aa) (w 0xbf4166461d8c3e 0x251623c85f08c3f 0x18c402649478ece 0x252618e86128c63)))))) (q (q (q (q (q (w 0x188231fc63f00c9 0x151427546218d72 0x17724a6c4d51297 0x9542f0494f8a86) (w 0x27404f885e92a3 0x254e38186c300f6 0x13aa4aac5490be5 0x152e26a854b06ce)) (q (w 0x10ba4abc2f304c5 0x62427d49598136 0x2576179826892b7 0xd2a4afc36309d5) (w 0x161427c4961852e 0x259620685ca92c7 0x227a4b3c40d0b85 0x1354276489f86ca))) (q (q (w 0x25ae2bb860892d3 0x142a4b6c1a30a0d 0xac42f3496f8346 0x25ce17e860c92e3) (w 0x13b24bac3650855 0xb542fa49778a86 0x144027849092f3 0x25f605c80d492f7)) (q (w 0x183417e82f3068d 0x1df42498089010e 0x12da4bdc74f12f6 0x62427c497f881a) (w 0x17aa4c1c4d31303 0x150c27549858892 0x1a024c3c3650bb2 0x129c2464681889a)))) (q (q (q (w 0x25ee028804f12f6 0x184a4c4c5730c25 0x150c2fe498b85fa 0x263e15185ea931b) (w 0x17624adc4d312b5 0x165c2ec49918a86 0x11942fa49938ede 0x265e2a284ec932b)) (q (w 0x18224ccc3030c19 0x197c0a1499b8b0a 0x267603286430d5e 0x267e02780510919) (w 0x2212320c64100c9 0x22160448087055a 0x1d6a4b4c54512d1 0x267c221875f12ea))) (q (q (w 0xd40da499f88ca 0x268e26985e09343 0x12324d2c59d0c21 0x13c028899f099e) (w 0x13e4bd808b010e 0xe32028c2fd0c15 0x267e206838d86ca 0x134c4d3c5510d61)) (q (w 0x26ae2d386109353 0x12e24a1c9430c15 0x1adc31e49ad81ea 0x134c26a882c8c7b) (w 0x26c62588614935f 0x21bc4d849b3865e 0xb942ff486f80f2 0x2216442874e936b))))) (q (q (q (q (w 0x233a45dc51b1175 0xc7c30948cf8892 0x176a4dcc5a5136f 0x21b2124c2490b4a) (w 0xca4309486d895e 0xbc46d43298b4a 0x21b4442890491b7 0x21b444288a5063e)) (q (w 0x241628d8970914b 0x1afc005817904d1 0x17f42b588ef021e 0x1c4c48282f30bfe) (w 0x221644288a50d7e 0x1092452c4d30d61 0x2d4141490587a6 0x43405349bb8636))) (q (q (w 0x170a4dec26704c6 0x26fe20685750a8e 0x2706243848900b5 0x26b623f89ad0be9) (w 0x270e02b80550ad9 0xb224e2c1a30511 0xa02164c2550606 0x135c1b449c7833a)) (q (w 0x1a1a1b4c4ed09e2 0x43c2ff46878d6e 0x27262a1853a8d6f 0x21924e5c2df0681) (w 0x273616982cd0206 0x176a4e7c4d309f1 0x154440549d18846 0xa040ca800c93a7)))) (q (q (q (w 0x275639186e1053e 0x26124ebc51f0bd9 0xb542f949d98a3e 0x247e01d891e93b7) (w 0x277609380ff02a9 0x200c4efc46911f9 0x8fc0bf81c093c3 0x13b42e284f902d6)) (q (w 0x277c40749e389a6 0x16941a1880b05ca 0x20144378803045e 0x184c30a84a7095e) (w 0x278a4f2c7230ebe 0x20442be803b0aa2 0x1adc0a780d693c7 0x112c05b82cf01ce))) (q (q (w 0x278c40782e50076 0x58c00649e393ca 0x94428e81c9038e 0x1b8401d89e31016) (w 0x9c42f049e38e46 0x15f4474860b04e3 0x20444ea87cb09a6 0x22fc09480bc93cf)) (q (w 0x1c8c4f189e71016 0x18024eac9d513ca 0x10541cd893307ae 0x53c03c805b06fa) (w 0xd0c1a28247049a 0x1c8c3af86e105ca 0x5ea1ebc03b0896 0x71c16f82e102c6))))))) (q (q (q (q (q (q (w 0x94428e83430392 0xb541a149e39016 0x15442e285f3047e 0x203c4f089e293cb) (w 0x354402814907ae 0x1b84225803b123e 0x78c16643d793aa 0x275624b8608923f)) (q (w 0x2176208885d00c9 0x5524f0c4691005 0x91c1a1834905c6 0xffc25884a710de) (w 0x1712437c6130c2a 0xb941a1823f131a 0x26362be89e5101e 0x16c20f894f0be5))) (q (q (w 0xb9417182e1101e 0x94428e834305aa 0x21bc408898d1016 0x1c8c3af86e107ae) (w 0x234e2b988d287af 0xe0428b884d0019 0x1b8439183d7100e 0x253e23485f087af)) (q (w 0x5ea4f1c1670599 0xb942fe49e782ca 0x1a1635c868493d3 0x1ed24f5c9d51005) (w 0xf5e1eb89ed8552 0x86610d821904ed 0x19ba4f5c9eb1009 0x18ce121804d0c66)))) (q (q (q (w 0x140a310c621000d 0x17a24f7c3810a2e 0x11142f449f1889a 0x17541e985da93e7) (w 0x27de26285dc93eb 0x18e24fcc5470be5 0x23a231cc04d0d4e 0x18324fdc60b04de)) (q (w 0x27fe18589fd893a 0x2806113822504ed 0x12f42b984930c2d 0x23ea501c40d0b92) (w 0x15cc1a48617027a 0x10344b285c3047e 0x28164ed834291f7 0x1fc447d880b04a2))) (q (q (w 0x280c40548fb87ae 0xd1411f8251027a 0x154447d4a038686 0x1fc450182e5101e) (w 0xca446348fb87ae 0xd2443781490c2a 0x1d7c47d880b04a2 0x129c30a486f8e46)) (q (w 0x27b44378805118f 0x8140f3486f9022 0x16c1d8853891f7 0x49c07f880900f2) (w 0x21642b985770a86 0x91c12685c90b96 0xb7c1a18345047e 0x21bc391875f0dc2))))) (q (q (q (q (w 0xf5c3f8840d0f6a 0xf5e31e8064824f 0x9441a182df0f69 0x49e093863d9016) (w 0x1294501c3830801 0x15cc2bb88090762 0x203a20bc807082e 0x17144f285430bfa)) (q (w 0x1e402d898d082e 0x91c1268151029a 0xb7c1a18345047e 0x21bc391875f0dc2) (w 0x18f43da8127100a 0x76e0ed82cc824f 0x49a20bc85b0bf9 0x158c02d412793da))) (q (q (w 0x23442ff463d8ac2 0x1084266486f8bfa 0x263607f834491a3 0x1424f2c03b01ad) (w 0xc5c408880b0afa 0x200a028c807024e 0x204417e860d092e 0x32503c127062e)) (q (w 0x65c504c7230dc2 0xc5403c83830a16 0x282e391875f0626 0x1772506c17f04ed) (w 0xd2a507c5d507e6 0x21bc1a54a11829e 0x157c2fe4a1385ca 0xb8c0a8834a942b)))) (q (q (q (w 0x176431e8808942f 0x1d7c37085730b0a 0x204417e8a170c16 0x1e420d8251062e) (w 0x1d7c0938313062a 0x281c40289ed0e46 0x282a028c051100e 0x182c02881270ae6)) (q (w 0x49c18b881105fa 0x49e1c1850a80a3 0xf22370c03b01a9 0x21c4ee43c9803e) (w 0x5e600e81788e47 0xdba0bdc01d02f5 0x7c1b6436f803e 0x6a601781a886db))) (q (q (w 0x5f20d5c02f0355 0xbc0d3417d803a 0x2f601680bc834f 0x55243ac03110e9) (w 0x7b410b4155810e 0xfe015803e83db 0x94a01ec02b0079 0x6c05442178112)) (q (w 0x29e00d80a68153 0x10a2129c08b084d 0x22c21244278116 0x1060158040884b) (w 0xe121b5c01f06d5 0x7c49943858062 0x10a60458904803f 0x279a482c2ad1201)))))) (q (q (q (q (q (w 0x4c05049338406 0xe600880388143 0x104a208c0830821 0x4401b44138106) (w 0xde041840e8023 0xdea1bcc02906f1 0xa41bb437b8052 0x63e013818e86ef)) (q (w 0x2ca0c8c0270321 0x540b840b3804a 0x90e040824282e3 0x512051c0130145) (w 0x1fc0a1414580fe 0x91604082448287 0x26ea058c0250161 0x43435b440f8542))) (q (q (w 0x21be043886e821b 0x1782429c02710a5 0x189400349bb89aa 0x1e31380068c4b) (w 0x132313c6370099 0x18ec02646358c6a 0x18de3218064809b 0x97a032c64500c9)) (q (w 0x1ae4324425f8cea 0x190e35c86608c77 0x1a4a322c6b90cd5 0x1ad431646498d72) (w 0x192e35a864a8c5b 0x198a328c6b50ca1 0x1ad431246618d6a 0x198e35786708c4b)))) (q (q (q (w 0x1a335c6af0d19 0x1abc31340078d5e 0x18de35786368c4f 0x1a5a317c6a70c5d) (w 0x1a9c03246718d4e 0x136341804c80cb 0x32016c02d0019 0x1aec006407180e2)) (q (w 0x86010800c8ceb 0x32015c02b0019 0xc4006402f805e 0x1b6036800c8063) (w 0x32037c06f0019 0x1c1c00646838e0a 0x1a4e393800c8d1b 0x3234bc71b0019))) (q (q (w 0x1cbc00646a78e1e 0x1ad6385800c8d5f 0x3235cc7130019 0x1ccc00646bb8e3e) (w 0x1c1e3a1800c8e0b 0x32385c73b0019 0x1cfc006470f8e56 0x1c5e38b800c8e27)) (q (w 0x1e2006c7370019 0x1afc03c400b8016 0xe6011803880f3 0xe2008c0230021) (w 0x1f4008403980fa 0xfe00c803e8023 0x10201ec0190079 0x7449940418032))))) (q (q (q (q (w 0x19d600786748d7f 0xaa010c6bd0041 0x1b14341402b8032 0x1a36363868c8d07) (w 0x230a03cc6c700f1 0x1b9434946c78622 0x1a5e36d86968d27 0x1aba353c6cf0d4d)) (q (w 0x1b2c35a46af8dda 0x1ae636986b88d6b 0x1c1235dc6dd0d75 0x1bfc38346cf8de2) (w 0x1b9637b870a8dbb 0x1c4a376c6e90e1d 0x1b5c38b46fb8df6 0x3637a800c8e0b))) (q (q (w 0x150237ac16f10f9 0x17aa383c539040a 0x8340bc470b8a26 0x142a387c26704ca) (w 0x1bb2389c031005e 0x14ea38bc69308d2 0x214020471b8402 0x21643988228083)) (q (w 0x1eb441a895b0fb5 0x15442a488368e3f 0x1cae26a84ea8e4f 0x25ac3e9472f907a) (w 0x20f2399c9990faa 0x1cbe39787378a92 0x1cee4118469102d 0x140a39fc4db12c5)))) (q (q (q (w 0x18f429d47438a1e 0x684285487383c6 0x8d411c81689187 0x20ac234881e9267) (w 0xa4c01a81b892c7 0x279e2a487d293bb 0x1dfe148828f0efd 0x1dfc3cd82930f05)) (q (w 0x102c203863e8eff 0x27360f189cc8f37 0x27b61f883fb0741 0x9da0ebc1d70a79) (w 0xa3c3d74a0784aa 0xf744284a0b8f32 0x135c26c84b7011e 0x1784216845d08b6))) (q (q (w 0x195c42743dd88ce 0x28661b3842a942f 0x189c32f4a1b88ee 0x194432041438286) (w 0x17fc17b885a8ca3 0x285c070465f8bf6 0xae615c85e8942f 0x1d8e3b1800b0d25)) (q (w 0x2876041807f0979 0x217a50fc5130bc9 0x14342f34a2181be 0xc1c182863e9447) (w 0x289e2bb89d4944b 0x28a620185730ba5 0x10b2515c30304f1 0x62439f4a2d88ce)))))))) (q (q (q (q (q (q (q (w 0x28c605c8282945f 0x2142204c409096d 0x1782519c1870306 0x93c2ec44e189c2) (w 0x1da4396863e946b 0x28e62338974946f 0x102215cc44d0571 0x15f442b440988ee)) (q (w 0x27c615189f09477 0x28f623d847710c5 0x28fe410857d1049 0x140a520c57710ad) (w 0x11b450c4a438b2a 0x291e4ba87b2948b 0x1172524c3650f65 0xb141ee4a4b858a))) (q (q (w 0x117430680dd060a 0x1d343db8467092e 0x1ed43dc86d10e22 0x102c2e140dd8f8a) (w 0xd41c943dd8aa6 0x293601a81b68817 0x287a096c12d068d 0xd942784a4f8892)) (q (w 0x294e1f184b694a3 0x9e450086510161 0xd461a885e08163 0x89610e82250361) (w 0x6e2328c4d51071 0x10ba52ac07d0102 0x68c0174a5786ca 0x296e0b381e494b3)))) (q (q (q (w 0x297641285771045 0x142a311c4d90c45 0x143c4704a5f8702 0x298e269887e94c3) (w 0x182a532c365071d 0x15dc3df4a678aee 0x15f43dd4a698f7a 0x13543de4a6b8f7e)) (q (w 0x294e24d8a5294db 0x1b92298c53103a5 0x2c35346e58016 0x121431386a294df) (w 0x47c08b80c6890b 0x1a8e23c89e0823f 0x27863a7800b0d71 0x17ca212c3c70849))) (q (q (w 0x18fa538c2d70aba 0x12dc52982d7077e 0xc1418385f50be2 0x9545154a738c1a) (w 0x29d62ae86f49457 0xb5c2f981f3058d 0x20c03f84be83e7 0x29e61c8875894ef)) (q (w 0x1a942514a7b86e2 0x62450346a58c6e 0x17240fc824294fb 0xa0253fc40d0b86) (w 0xd641bd4a81833e 0x115622a870a9507 0x1fca385c0830f35 0x15642e2479b92fe))))) (q (q (q (q (w 0x4f425d4a858482 0x218c0b78368950f 0x60c27c43698d0a 0x15642f9468589be) (w 0xb642fa4a8985ae 0x17c2546c47f1517 0x2a34318847d0aae 0x182a547c3d71512)) (q (w 0x111c4be4a918b06 0xe424bec1530542 0x10aa549c3e307d2 0x217a54ac36108da) (w 0x116c06f80db08da 0x13435040df88c6 0x21c04584ce809b 0x105c17a89c08d43))) (q (q (w 0x25ec2684a978cbe 0x1a8635080870116 0x2a424bdc3651299 0x13c2664a99860a) (w 0x172254dc0870116 0x2a5a54ec0830102 0xda54bc65f0912 0xfc41294a9f8d36)) (q (w 0x2992550c4cb09a2 0x11d45124aa3806a 0x14b43054aa588e6 0x15442e5452d858e) (w 0x2aa60418081154f 0x223a555c5510f4d 0x54c1a24aad888a 0x2ac621084d0955f)))) (q (q (q (w 0x1d62559c49f0c11 0x2ad6041807d0726 0x1412491c41b1245 0x127c4794ab78b2a) (w 0x2aee0a980d69573 0x218255ec00b0059 0x48c427486189b6 0x2f2560c3e9157f)) (q (w 0xaac4804ac3825e 0x2b1e11188e8958b 0x15442e1838909d5 0x2b021c4c57d09a6) (w 0xd341bb4ac190c6 0x18a434784eb07d2 0x48c2698551153a 0xe24014860b158e))) (q (q (w 0xe262be860907d2 0xa02347c0291581 0xe2427b4ac1853a 0x1bb21c4c4d30afa) (w 0x1a72563c7670016 0x23ea1b4c03706d2 0x2b2616782d10466 0x16a565c10505a1)) (q (w 0x15ba566c2f905f6 0x17d2567c05700aa 0x15440064ad188f2 0xd9c1af885e95a7) (w 0x2b5e2d3861295ab 0x12c4257831f00f1 0x23f40064ad98c26 0x135c26c861c95b7)))))) (q (q (q (q (q (w 0x141c2d081a695bb 0x111446a4adf8a06 0x29f61468a7c95c3 0x10aa068c13501a1) (w 0x2982571c5e109ca 0x2b8c2f84ae58b2a 0x26c619089b095cf 0x182a574c1e10a75)) (q (w 0x1822575c3091402 0x10b2576c5810936 0xc1c4fe4aef88ca 0x2bc6117821693fb) (w 0x1b6c579c2551111 0x1bc435786d7062e 0x1e42d685b10012 0x2bde16f82cc95eb))) (q (q (w 0x2412a86970da6 0x2bd436b888915f3 0x16c4357805303ce 0x1e42d686f10012) (w 0x2be418b869680a7 0x99a03cc00904aa 0x744ae4af5855a 0xb941664af98036)) (q (w 0x1aba57ec31715f7 0x1bc403c80091112 0x14c11a85b30b5e 0x7457a40538dae) (w 0x12b430a40798036 0x1c5c47e46f18642 0x14a38bc6fb001a 0x19ec16d40539362)))) (q (q (q (w 0x14c3084af58c4e 0x2bfc0298ad895ff 0x2b661a783ac80a7 0xcce133833304d1) (w 0x11f4318821f07ad 0xb1c4ff88c904ee 0xb542fa8a8d03e6 0x7413382690516)) (q (w 0x1b1435e801b001e 0x1b6c36b830304aa 0x1ba435c80530dfe 0x6455d400f8012) (w 0x14b40e940198036 0x1a9c2f982c70302 0x99c13482a905aa 0x7cc00d8009003a))) (q (q (w 0x17c20e9c2550606 0x19b40e941f38902 0x9dc500812100ca 0x182c4cc88c904f2) (w 0xc0c12a86c50d7a 0x1b2c223801883a7 0x1bfc0e9828b0522 0x6636b80530da6)) (q (w 0x1b4c00c80790ded 0x1ae2007c6db001e 0x2400786fb15f2 0x3e09780e68013) (w 0x117417e80d9059d 0x9e200cc4970c1a 0x1e61858053815e 0x17c2097c08f01c1))))) (q (q (q (q (w 0x48430641d38782 0xf5a10fc30b04f2 0xb544ca452d8b0e 0x1af62bb88788d73) (w 0x7436982df04d1 0x1a92004c0090036 0x13da362c60d1192 0x11bc21646cb87d2)) (q (w 0x1b6e23785f48daf 0x9a2374c35f0855 0xd6442f46f785d2 0x12fc1f0841086b3) (w 0xf7e1ef84128dff 0x6a255dc2590bc1 0x2e44734af9846e 0x1832580c2a115ff))) (q (q (w 0x1b4a581c1170232 0xdcc1c74b0584ce 0x2c2620d85d2960f 0xd6e1ad84d709dd) (w 0x2c2e201823f0bad 0x10aa586c5850c15 0x745824b0f88de 0xb941a2401b8036)) (q (w 0x2c161c4800c803b 0x17d2588c4a10c19 0xd45834b1388ea 0x102c1ef838e960f) (w 0xf7e34e838f806a 0x2400d82970da5 0x6e2d58ae88013 0x287a369c51b0bd9)))) (q (q (q (w 0xa7c1434a1f889e 0x271a58ac31d15d3 0x217a58bc29f0622 0x2c6e0b78b1982da) (w 0x2c760c3822509f1 0x213c0d881f910c5 0x1bd458c4a339466 0x2c7451946f590fa)) (q (w 0x28ce2698b1b0dea 0x1bc47d861f0c15 0x2454b461f8012 0x2a5e14b828491f7) (w 0x99413482b102f1 0x2c7e17d85fe9633 0x2c86004868d10b6 0x10ac1ce83650d75))) (q (q (w 0x9941348179037e 0x43c504836d084e 0x1c459084651382 0x159c2af80310056) (w 0x1a3442d82fb0aca 0x169c28541bf8012 0x14bc16285e0873b 0x117422d860d0c12)) (q (w 0x1a4c56484970d2e 0x1b3c24481050dda 0xb162fc8465037e 0x1a5c213c2c30bc1) (w 0x15dc43c860b0c3e 0xb14477800d09aa 0x17e40df86cf0d1a 0x9742f042c58012))))))) (q (q (q (q (q (q (w 0x19b431081ed0acb 0xd3c1108065109e 0x14cc43c85c502b6 0x170c1f184ed09d6) (w 0x13544b5860b0246 0x150c01086830cea 0x7b600686cf0aee 0x9922b3c3e1157d)) (q (w 0x17f400488ef0d6e 0x39a30fc68d05e6 0x42c0aa46b7820a 0x43c0bc8268957f) (w 0x1a3417985fd11de 0x17fc004861f0552 0x15ac2fe461f85e6 0x187e179861f1593))) (q (q (w 0x1b7447b84c10c29 0x105c0aa85fd03da 0x187c179806d0d1a 0x42c2ff41ed8012) (w 0xd1c15581ed0983 0x13020f6c2f30686 0xf8432044c185e6 0x30431284b9097e)) (q (w 0x13840c28181015e 0x27412a8a0704f2 0x1b3c18b842d0d2e 0x6fc3768a090dba) (w 0x17f423289c1058a 0x1a9c35a870511ee 0xa2c15482ab052e 0x19d402a84c10696)))) (q (q (q (w 0xbcc34680210d06 0x60600481ed05fa 0x1a5c353c2551375 0x17f416286dd062e) (w 0x1b3c0f682970e0a 0xbcc3468181082e 0x83c13141ed8012 0x17f41ec856d058b)) (q (w 0x1a340c084170c3e 0x17fc00482f303da 0xf642b6418185e6 0x23dc2fe81bf0416) (w 0x6060c0861f05e6 0x219a0dfc10f014d 0x2442d41ed8012 0x187e00488648adb))) (q (q (w 0x228a02dc00900b5 0x24477468d8012 0x2196004893490b7 0x18f2433c0091379) (w 0x244e0463d8012 0x23be0048a129147 0x1c4a437c00910dd 0x2401847138012)) (q (w 0xbe004802e8063 0xb2038c00900e1 0x24036402d8012 0x1be004806e80db) (w 0x21ca49ac0091399 0x2432f48738012 0x26f60048a588cbf 0x2af220bc009082d))))) (q (q (q (q (w 0x2456649c18012 0x1d1c00586b48013 0x9dc2b9890c8d6b 0x1892486c30310ae) (w 0x13c24e6cabb04ae 0x1342509c017002a 0x2c3824a598846 0x16cc4db4abd8ea6)) (q (w 0x2c861908614959b 0x238c56689b11579 0x257e2ad895e9647 0x15b2592c19b0a09) (w 0xbb442d4b1f963e 0x285a176c5ff0bf6 0x118c22d811b01e2 0x216c17585fc81e3))) (q (q (w 0xbb617684891146 0x12dc08d822710b9 0xd9422e860d14a6 0x125c4ea842b06ce) (w 0x217612d85e088c7 0x196c312862301c2 0x89c31b8641109e 0xf9c08d808f01da)) (q (w 0x18de22d845d0c1a 0x285e1ec811100b5 0x17d42ab82d90c61 0x145444e4b278be2) (w 0x2a4610d8a909653 0x117e234849708bd 0xa0a359c6290d65 0x1f9a595c28515f2)))) (q (q (q (w 0x2cb63e387ef145e 0xb32597c5450a65 0xbdc2b64b3185d2 0x2cd612885d49667) (w 0x3fc0bc81bb0681 0xa0416682cf02ce 0x154188829704d6 0x6ec08088588377)) (q (w 0x21c4e541bb8622 0x1c12f49cb8112 0x97e2538a9a800f 0x2242a185491325) (w 0x11bc2f849938116 0x13602684109537 0x14ae22d852b0c11 0x17c259bc54909d9))) (q (q (w 0x156c2f84b3988e6 0x2cf632580a09677 0x13c3a7c8f70e9d 0xf841f685c2967f) (w 0x2d06053826887c3 0x136424081fb12a5 0x17cc2f884f109ae 0x254e1b286b114ae)) (q (w 0x1d8c5a1c5511535 0x1ac2218a590ee6 0x13c043806900ce 0x17625a2cb3f0ef2) (w 0x15443b984cd11a6 0x2d143ad89530a86 0x1de40458089010e 0x97c3be804f167e)))))) (q (q (q (q (q (w 0xa7c4e340898e8e 0x160c184860a8117 0x12041b0842a84bf 0x1d1e18889ca86c3) (w 0x1d7c04484470d41 0x11d423988628113 0x1d6e2aa86308d43 0x2502469c16302f1)) (q (w 0xae405e495388d2 0x134c27549cb911e 0x2d1e02788f6968b 0x29cc5a4c4970ec5) (w 0x19c361806b151a 0x1d9c381807b00d2 0x1d9c23c87570112 0x1ee0448b470ef2))) (q (q (w 0x1832361c2970e8d 0x19c03582fd1692 0x1c0e044876700d2 0x1ac1d2845f0ec5) (w 0x2243b3806900ce 0x260c3b5445f81b2 0x117c29c85730b2a 0x25042a1876f10b2)) (q (w 0x1c0c323874b0be2 0x1ec16f86c30ea6 0x11e447e8773010e 0x2243b38b470ef2) (w 0x88c4e7407b8ebe 0x180a043c58d0c16 0x1ec4f0445f85ca 0x19e035806900ce)))) (q (q (q (w 0x170a034c31d126d 0x1acc2c9406b8a8a 0x13640ac84ec80f7 0x1ace4ed834a8c8f) (w 0x1d7a361c16310cd 0x1de4044876708f2 0x2cfc3bc88fd167e 0x264c04489468e07)) (q (w 0x1c0c3b980670efa 0x13c3a787790ebe 0x19e18b8612809f 0x65414040898b2e) (w 0x1c0e1748602832b 0xa023a3c16502f1 0x126c479474b863a 0x2e414d82848e9f))) (q (q (w 0x125c23484b68ea7 0x1d7e1818a068eaf 0x9ea3a5c2970e95 0x2c017476784aa) (w 0x1dbe02788da8ed7 0x1dce027800b0e25 0x2c3574779924a 0x8c452d46af809e)) (q (w 0x159e04185668efb 0x28da46dc4d5165d 0x1fc4ce49258dd6 0x264e00a8b1a928f) (w 0xda24cec5df1399 0x15c24743698106 0x1dc2db448b8916 0x954486448f8b6a))))) (q (q (q (q (w 0x16de35185f08b6b 0xbc486c02d0511 0x12c400589cd957a 0x13c3b54a37809e) (w 0x21d252dc2390ed7 0xf3c1b64135826a 0x1bea1b6c39f0742 0x133a1cfc04f0016)) (q (w 0x8ec2dc4b1b82a6 0x2cfe2d78612965f 0x2d1e25785ad0c21 0x2cfa4dbc5af136d) (w 0x4dc52d4b3f865a 0x20142378812826f 0x13c4e046a38d46 0x2d262a887e89383))) (q (q (w 0x2d2e3d882550f5d 0x116c11383e70b1d 0x27825a6c60d0c12 0x11e44a04b4f863e) (w 0x2d4e0d2850496a3 0x22920e2c1970389 0x66449b4b558a86 0x54431e85d8926f)) (q (w 0x1efa5abc04f0986 0x3743d84b598712 0xc0c12a827e96b7 0xfbe1f7842484ff) (w 0x2d3a212c24f0695 0x14742ee4b4f8642 0x116c08e812e96bb 0xa443d7411d88c2)))) (q (q (q (w 0x2d7e2c287bc825f 0x2754233857d08c5 0x2d862d9861a88c7 0xeca445c5171115) (w 0xadc3694b6387ea 0x13c58f85fa8da7 0x18ee31d864e96cb 0xa1428381350a09)) (q (w 0x13c5374135809e 0x294155826494df 0x2da605e844096cf 0x132c26783d104a5) (w 0x184c52d828884a7 0x12c425786e496d7 0x13c3724b6d809e 0x2dbe08180e68dcb))) (q (q (w 0x2cda5b8c20d02f5 0x4c435b4b3789aa 0x2bd235bc2d1059a 0x13c0f64b7383fe) (w 0x15b6027856c83db 0x16a30fc04f0c3d 0x13c43a405b809e 0xfe027803e90eb)) (q (w 0x1a3201ec04f0079 0x13c42d468d809e 0x2196027886490b7 0x228a31ec04f0c79) (w 0x13c47748a3809e 0x2e027800a91df 0x21ca49ac04f1269 0x13c32f4873809e))))))))) (q (q (q (q (q (q (q (q (w 0x105e02784168cbf 0x23ea004c04f0011 0x13c17648fb809e 0x2c7e0278b1e85db) (w 0x2cca50bc04f142d 0x23242c7404f809e 0xb8402d458f8c16 0x4c407342e185c6)) (q (w 0x184a599c2d10263 0xbe41344b758b66 0xbf44554b7782ea 0x12ac18f800a96f3) (w 0x2dee30886130272 0x2c9a0efc1df0015 0x12841eb884f0d42 0x2a64544860d1192))) (q (q (w 0x2a941eb8b268d43 0x2aca552c3071512 0x1a845528ab38b02 0x15a400446a19532) (w 0x2d82552c5ff0bf6 0xbac0ed4b61865a 0xbae383877c83b7 0x2df617882ef00b5)) (q (w 0x1dba5bfc46f08c1 0x2e4518840f122e 0x99248bc4510ea6 0xc843094b81814a) (w 0x14b62c4852c9707 0xd14126810b00b5 0xb3a2c4c2b70686 0x82c02d8b85820a)))) (q (q (q (w 0x8141664b8787b2 0x2e1c1a3810b00b6 0x16cc4e04b8787b2 0x81c10b4b898b62) (w 0x268614989a0840f 0x2e2e14980350189 0x219c053805502f1 0x2e3e2d6861a971b)) (q (w 0x5525c8c03d0741 0x16c40934b9385e2 0x271a5cac1a30016 0x167430b49c78532) (w 0x19863308634972f 0x2e662d585a91381 0xa125cdc00b0061 0x1dbc14b83191382))) (q (q (w 0x41c0aa4b9d8636 0x2e8611685d8973f 0xb3a5d1c1350115 0xc645cd4ba58622) (w 0xa225cdc3830636 0x2a5d3c0bb0636 0x2ea6285859f0b42 0x230a5d5c2470381)) (q (w 0x694144890d087e 0x36e06d8a20887f 0x2382486c17704d5 0x108c4944a218b4e) (w 0x7160b981c49253 0x2e0602d8b7d1701 0xd2217cc2f91591 0x2c36e4ac98632))))) (q (q (q (q (w 0x2eb625484a50dbb 0x4fc25c8121018d 0xbfc180884e975f 0x21044a6883a8603) (w 0x9a415780a69763 0x25a441d4bb384c6 0x20ec39f8832976b 0x1cbc4244bb79092)) (q (w 0x2ee614b82628e5f 0x136c4c04bbb96fa 0x136c27c4bbd8aea 0x35408380a8977f) (w 0xe243f440a981a6 0x20f45a8882a9783 0x14ea5e1c8491022 0x21025e2c23b0466))) (q (q (w 0x2f1e393883b0a8a 0xdaa5e4c1dd02d1 0xf3c1b7436b872a 0x1c9c2f9436f872e) (w 0x20ec4a58840872b 0xabe1578264872f 0xf3e41d85851065 0x1eea4a5c2d50729)) (q (w 0x2df41344b5f96be 0x29a653487c49797 0x2cb63f28b2d0f39 0x9925e6c0770661) (w 0x8ec5d04bcf852e 0x2f465be82649743 0x2f325e9cbc50661 0x4441344bcd80ea)))) (q (q (q (w 0xa3c4344bd5821e 0x8cc116821297af 0x2f6615682648427 0x2f6e4178585106d) (w 0x2f6c2be85771059 0x2f7612585d897b7 0x2f7e3f683030fb1 0x1f2a5f0c5a117b9)) (q (w 0x67c4e04be38606 0x2f961418281005a 0x21a25f3c1df0a75 0xaac55f48698606) (w 0x1f5255fc3470686 0x2c1436e4be98712 0x2c161cf86af0016 0x1f425f5c14f13c9))) (q (q (w 0x1fa25f6c7e51332 0x2fb42be87d51332 0x2fc623c882097df 0x1c4e3b988c30e25) (w 0x10aa5f9c2550fad 0x5c207dc42f01f6 0x40c4c646618cc2 0x2fd62cb8616931b)) (q (w 0x7e62e481f90b85 0x2ba6016802f15d1 0x21a612a828f10d1 0x1fa25fbc4c3068d) (w 0x2fbc3044bf992d6 0x1f8c23c87de97df 0x26c1344bfb8fda 0x1ccc5fc87e697fb)))))) (q (q (q (q (q (w 0x99c19d82688e67 0x2fe62a385c484cf 0xa1e3b589c1050d 0x29a05ac0b51381) (w 0xace13482630566 0x1eba5f8cbf11065 0xa025ffc7991302 0x1b45824c01834a)) (q (w 0x2a582c06f00e2 0x21c31f4bc99792 0x30160d0800a9807 0x301e1fd83ff0a15) (w 0x17625eec5a517b9 0x142a604c3f107fe 0x1f2a605c231046a 0x15243f34c0d851e))) (q (q (w 0x304626a883a981f 0xd0a609c24b068d 0x1f2a60ac2cd0452 0x2ec260bc7cf08f2) (w 0x110260ccbc70be2 0x1fc260dc031005a 0x79a60ec805081a 0x307e16782d10466)) (q (w 0x2c6a609c3131825 0xaac5c04c21888e 0x308e2d185d89703 0x1fd2612c24b0479) (w 0x182a613c7f108f2 0xa3c3e34c2997b6 0x4640634c2b8f3a 0x30be1498780985b)))) (q (q (q (w 0xa1a616c1211859 0xa1e036806f052e 0x18c2618c0a504d5 0x1dfa619c4830902) (w 0xa0a618c28b1862 0x2e741a14c35973a 0x10842e8841b16fa 0x110c2634c37852e)) (q (w 0x54c4944c398846 0x30ee14b82809253 0x13aa61ec3e515b1 0x1d1a61fc3670ab6) (w 0x11f459d47478406 0xa401384fa9677 0x156c0e98b449883 0xf161e284ea83a7))) (q (q (w 0x310e0c3858d139d 0xdf45f2cb9d17c9 0x3d425f4c45852e 0x312620884be988f) (w 0x6c2625c6b90999 0x894305821b0446 0x25604a80c28363 0x92c1898b57068d)) (q (w 0x120c54540c38b36 0x89634d84108437 0x12da545c0090c05 0x5fc61d44118822) (w 0x313e00485fe989b 0xad4628c1530695 0xaa45be834298a7 0x7ec2f94c5584a2))))) (q (q (q (q (w 0x2ba262bc55d09da 0x5dc0e04195832a 0x166c0eb4ae98552 0xbd430041d78c7a) (w 0x166c5ab4c598ad6 0x8cc1674b578496 0x4b609c812c98b7 0x133a62ec17f139d)) (q (w 0x159430e4c5f8886 0x23ac1f5837698c3 0x203a0c1c1830d0a 0x992631c80b0712) (w 0x23f2632c1070212 0x20bc419880717e2 0x64e0c98baa97e3 0x20ca5d5c3891049))) (q (q (w 0x2942b64c6791ea 0x30a2157c603055e 0x59c0d54c6985fa 0x13a42174c6b8462) (w 0xad422580a898db 0x5442664c6f8076 0x31ce196861298e3 0x1cec41d45a58b4a)) (q (w 0x13ec13985e08e77 0x2ed65da884084e7 0x2f4263ac24d0681 0x5cc1354bd18552) (w 0x2c5694c778552 0x31e618e861a95a7 0x31ee03a80730b71 0xf1263ec4d30f75)))) (q (q (q (w 0xc8437243c58782 0x16144084c7f863e 0x16144004c819012 0x2d7c3e245858ff2) (w 0x2f8e5f187de9907 0x21fa53ec30314f9 0x58c0174c8582d6 0x32166428262805f)) (q (w 0x1fba643c44f11a9 0x28bc3ea4bc19782 0xd944004c898f4e 0x2c0064c8b9022) (w 0x2f6c2ba883c991b 0x21042be8848991f 0x6ae11b81aa9923 0x1ef2649c20f0bf9))) (q (q (w 0xf442ee4c958a8a 0x25d44004c9787b2 0x326e43582649933 0x29a15dc2bb0bd5) (w 0x2eac4154c9d8202 0x27da5d5c8291042 0x2dc40bd834b041e 0x9440e381c902c6)) (q (w 0x726631881082f7 0x187215dc4530575 0x114e26e84df013a 0x285a4fbc9af0bc1) (w 0xedc56c4a178422 0x2dc62538bac95b3 0x30f25d6c297124d 0x13cc64743b7876e))))))) (q (q (q (q (q (q (w 0x2ba61268ae8987b 0x245a0ebc05503ad 0x1c414349178536 0x30c66188a0a850f) (w 0x2e1a51bc4af146d 0x16cc21f45f98bf2 0x2e1e1898c14887f 0xda25f2c29717c9)) (q (w 0x284c37a43699426 0x18de00986368deb 0x2d8a50eca1d14e5 0x8cc2a08bc5079a) (w 0x8ce3b7850b0ee6 0xbe617c88a31549 0x238c30884b10465 0x6ea119c5a715ae))) (q (q (w 0x16fc61e41bb85ce 0x29ce1788b6685cf 0x10fa2fcc5f913d1 0x2a24593443f865a) (w 0x23c620f88f0964f 0x52e228814b0995 0x20225b1c3f30c21 0x2c35d4b678aea)) (q (w 0x2f065e087ec8d77 0x10a62ed84290ba9 0x5ee15b817b0da5 0x326a369c2b713ad) (w 0x2fa43ec49d792f2 0xd2c1168344978b 0xbf42b9893497d3 0x177249ac60d0c12)))) (q (q (q (w 0x7244034c15883e 0xd0c08481548393 0x2e448d4c3d8692 0x836106817c9237) (w 0x318e3e985450fa9 0x2702647cc950f7d 0x15243de4c958176 0x316e62d82d0993f)) (q (w 0x26d2531ca631065 0x5ac44945f98bf2 0x1cc43b6863e9943 0x3204403463f8dde) (w 0x15c02a85709903 0x92c18c8c3c8ae3 0x1f145ac87c2987b 0xc5c30a4b598f76))) (q (q (w 0x1f6c5e287d09947 0x3296083834a978b 0xfa5e0cbc10fc9 0x5ee28d817b0576) (w 0xb4215dc4db0a69 0x26a44214ca7993a 0x16162c287f69953 0x32ae28283fd0a0d)) (q (w 0x296e2838a5b0a05 0x202252eca5d1055 0x8ec2dd4cad8aee 0x1dbc43a8504995f) (w 0x7641684a5b94b6 0xfe41fa896e9963 0x1fec2bb87f887eb 0x1ef44bd87b29967))))) (q (q (q (q (w 0x202a65ac7bf0f6a 0x8ac2824cad995a 0x24e40054cb7845e 0x1c3e5c6870e9273) (w 0xa960ce82a51745 0x2d12592c5ab1649 0x15244224b8d8a86 0x15d42e14ba39072)) (q (w 0xc7c2d786169973 0xf041dd84b69977 0x4fe09f870a997b 0x1e02370c2b50dc1) (w 0x664034412f825e 0x2aae55587aa80d3 0x67e196819f0511 0x1ab260ecc1d1015))) (q (q (w 0x190c0b846ad8c4a 0x330612a89f6997f 0x1eca661c9810f3d 0xd943fe499f933e) (w 0x5ac04d86f6998b 0x331e1b2887f085e 0x273a664c2410b89 0x80c0f3418d831a)) (q (w 0x332e5df883a8407 0x268a666c167034d 0x15fc0c64ccf84aa 0x2a246198b26831b) (w 0x1fb45fd88fc8aff 0x23f44054c338fd2 0x2f541594cd1901e 0x334e2d986108567)))) (q (q (q (w 0x7ca483c90704ed 0x2c36741f38aae 0x335619386148d9f 0x158e2b1871b0ba9) (w 0x9e238dccc51019 0x236a08ac117022a 0x121c00442798aee 0x24407c885e8013)) (q (w 0x2df4486805a90bf 0x33164e78bf0921b 0x71a66bc6a30be9 0x16a0cdc19b048e) (w 0x1b20e3cb7d18ea 0x145c15a803b038a 0xe841f988e0838b 0x66c0e289c106fe))) (q (q (w 0x112c15a803b0a2e 0x2c1be836c838b 0xec0168173123a 0x91e05b844b056a) (w 0x23860b982f31765 0x209441486a311f9 0x5a40bf8cc4923b 0x100456281e90ae6)) (q (w 0x7a644384af171e 0x7a463ac42f0391 0xb40b981931382 0x26c05281c700b2) (w 0x112c15a803b13ca 0xd5c0e280b70a3a 0x91c1e4836b06de 0x7a6425802c838f)))))) (q (q (q (q (q (w 0x7a2425cae900b5 0x71e15a81c70196 0xe6c20a8b7d04c5 0x5cc0c989c106fa) (w 0x335c1cb41e9805a 0xec0e381e893cb 0x71e05b844b056a 0x2ba615a80a517d5)) (q (w 0x129460c86a3072d 0x123e4d7848f0802 0x2c6c5d982d513c9 0x64c4e0848f095e) (w 0xd5c1b7836b0792 0x26bc01681e902e6 0x2dc28e82b50076 0x112c5748247038a))) (q (q (w 0xc7c5a389c0838b 0x64c562833083d3 0x2e415a802d02e6 0x2dc01d81e9016e) (w 0x12320e2c1c7038a 0x238401641c787b2 0xb62258ae9038a 0x2ba40e2c8e10301)) (q (w 0xdb428e8ada83d3 0x282437686fb08f2 0x7a401d802d1226 0x5cc0c9800a848f) (w 0x1b840a482470327 0xc401d82b5005a 0x52401d82b50326 0x31d2123c02d0dc2)))) (q (q (q (w 0x145c1cd8357095e 0x27b41fd83f10a3a 0xad4069809b048e 0x34e0f4802d0076) (w 0x7a6069802d1229 0x34c0f481931835 0xad401d86e10292 0x1782016c44b005a)) (q (w 0x119c407403b89c6 0x34e351881d1052 0x64e1b9837510a1 0x1d6a054c0b90151) (w 0x125c3e641e98aa6 0x3bc5b942478f9e 0xdae2f885f50772 0xdbe4248c910c11))) (q (q (w 0x22721b9c4a7098d 0x43c30043758a36 0xd943ff43b9814e 0xfee36b842f0793) (w 0x123e40e8549102d 0x1f62271c7371091 0x143444646e193ce 0x1cde2a185f28ddb)) (q (w 0x1f623adc8550855 0x28741b54851982e 0x207242ac45b08ba 0x275244ec849092e) (w 0x1f443ed88e18afa 0x11741f283ae9227 0xe001808f16fe 0x1934050809115cd))))) (q (q (q (q (w 0x7fc07c83c30c4e 0x24636d85f10856 0x206440b85971291 0x113c36940a18f9a) (w 0x1b4e06989748c9b 0x145415249159006 0x27961038340854b 0x10b41af86370c11)) (q (w 0x1d6424b84670856 0x68c38746378e3a 0x25cc4f3c2ad1582 0x293c31b880093db) (w 0x10b231bc46712ea 0x270c0e34adb813e 0x10aa573c8f71102 0x4442484ae98792))) (q (q (w 0x233622188cc9767 0x25d25f5c4230735 0x23544f04c1788de 0x282451c87629833) (w 0x2b1c22486bb0016 0x1c1260ccc19088a 0x14744e84c7591da 0x135436749d184a2)) (q (w 0x2c018876b073a 0x108c28e83a0998b 0xe8447a800c8743 0x124c5b8888b0d5e) (w 0x27043b584430882 0xae00580310056 0x2c1d0c18113c1 0x16fc0058b0519b3)))) (q (q (q (w 0x2c9a582c60509e6 0x11bc2f0842d08a6 0x16e412a88fb073e 0x111c30886970d6a) (w 0x1d8c55e8ca31412 0x1b745b88b151836 0x27043b584f3160a 0x2c34186750042)) (q (w 0x254434b44538b7e 0x2c546628abd1946 0x2c3b586dd16e2 0x16e622986af1382) (w 0x1d8c1b28b0f073d 0x1dcc2dd8a0911f6 0x16e430285bf0016 0xac35d84530d5e))) (q (q (w 0x1dac288850688a7 0x114c646800b0062 0x16e616a86da88a7 0x6041548c85073e) (w 0x1aec0058a0913c2 0x114c35784d30056 0x28e4504402b8ec6 0x1d8c0158ac70016)) (q (w 0x27040168c6e88a7 0x229a229c4530d76 0xe7c36d871705aa 0x2c50489e10302) (w 0x27820c0c7630056 0x55402b810717a2 0xae0c084530056 0x41e52989470971)))))))) (q (q (q (q (q (q (q (w 0x17da0c0c56d0c05 0x10ac1af84e910be 0x282423786d7187e 0x1a0c33a802102da) (w 0x17840158a6f14ea 0x134c3b18cd9073e 0x1ab42c844538016 0x2c7447583eb069a)) (q (w 0x6244c0825904ae 0x231463a84d3051e 0x27042298b371126 0xac53786750042) (w 0xe7c2f089e10c0a 0x306437284d319b2 0xc4414443eb8016 0x162c1f484fc88a7))) (q (q (w 0x1284349459191e6 0x1834464858d0c82 0x164432045f78c16 0x2af40c483090616) (w 0x1a0c01082fd050e 0x1b740158a6f0016 0x1a0c01085f707d6 0x17de1f586dd0016)) (q (w 0x2782229c4530e09 0x310c36e45f78bee 0x1ab60158a6f07d6 0x2c4e0876b08a5) (w 0x128e23c84a28d6b 0x1aa404686d7085a 0x1374314827b0c4a 0x6244c085910bbe)))) (q (q (q (w 0x1a1435686b5051e 0x19d401086070246 0x29bc1f586dd0d06 0x282460c86e50056) (w 0x1a4a2c8c5f70016 0x9ec312808d0dae 0x842ef84df09ba 0x1a4a342ca090cea)) (q (w 0x17844ce835301e2 0x23cc34186750042 0x62427d86090b1a 0xfac36e800b1576) (w 0x17dc342802b14de 0x2c0c4828f057a 0x1b940158a6f0b22 0x27043b584531832))) (q (q (w 0x11bc25143538016 0xd34314842b0d52 0x177c4ce82730242 0xa3c0c48bd704fa) (w 0x1834464858d0d6a 0x19d401083530c16 0x29bc1f586dd0d06 0x282460c86e50056)) (q (w 0x1c12010c5f70016 0x1a5c4f0886917ca 0x3064372800b0042 0xfac36e802b14de) (w 0x841d086fa8043 0x32f421540218016 0x843b986ae84e7 0x182c2b9877286a7))))) (q (q (q (q (w 0x27321d0c0210d5e 0x1a5c1d082fd0606 0x5bc57a43eb8016 0x2cdc26a895f01fa) (w 0x143c35d89551282 0x19d436785bb15be 0xac53780310d06 0xa1c15e80210d5e)) (q (w 0x2bd2143c9e10016 0x17cc2e180fd077a 0x1a0c33a8ad311fa 0x16540068a85057a) (w 0x18141f582fd050e 0x29bc01086af0016 0xe7c1a985730056 0x17c2006c3a119b2))) (q (q (w 0x11bc50442878a9e 0x1b3c66c839f1282 0x84357876b073a 0x1b7400587630062) (w 0x26c460c400b801a 0xd4e4db8b47001b 0x25fa1cfc97b0fa5 0x2ccc59843a188ce)) (q (w 0x59458c43eb85d2 0x81402d82b3021e 0x17f42ff83d90d6e 0x1d1c65342b385d2) (w 0x1234381445384ca 0x307c02a8059040a 0x1e1a102c2e905a2 0x2d9c40544a386ca)))) (q (q (q (w 0x17fc24484168b23 0xcbe197800a8bef 0x22fa33ac3170bf1 0x89c3064683856a) (w 0x1df42a042278c12 0x1a4e0b181a68d0b 0x96431283ab01e1 0x167453040f184ae)) (q (w 0xc04029884e8d2f 0x170c2e284050432 0xa6c518405384aa 0x8061008216880b) (w 0x21da1bfc37f0e85 0x2241fb8c0705d6 0x1e62044c59f1356 0x2a175c7af12b6))) (q (q (w 0x207a2d0c5a10b3e 0x3262354c81108de 0x2ada356c81f08ce 0xd1a357c19d0a22) (w 0x174a35ac2e1062a 0x212235bc5610842 0x1bc00546bb8be2 0x70a036c06d00e2)) (q (w 0x2062037c51104a2 0x20fa038c81712d2 0x145444646cf8aee 0xbcc15482648dbb) (w 0x1f5414887928dcb 0x1f3423387ce8df7 0x1c5e0b9806c8e0b 0x1d0e3cb82910fb5)))))) (q (q (q (q (q (w 0xaa447b81bf04c9 0x2940e241bf85e6 0xaa41798265037e 0x7163048848837f) (w 0x2a3b5c3150015 0x1e1e2d487738b56 0x1fca434c3150599 0x125c4004877922a)) (q (w 0x125c40248bf8fea 0x169c342839c9357 0x26c610781788d0b 0x27060d089330a09) (w 0x6840ef85ab0479 0xc7c010423d8016 0x13742f040218642 0x1f3c4cc87e2939b))) (q (q (w 0x1634182860a93c3 0x28260f182d08b1b 0xd8404f809d06b1 0x5521acc6d70856) (w 0x30743ab4a6f98ca 0x2a1640888051006 0x2a3a1b7c36f1065 0x22ac41a4a8f893a)) (q (w 0x1ab2563c821102a 0xadc30686ad93b2 0xb942c482fd062e 0x14424589e907b2) (w 0x2b4c24b86ac95a7 0xb942c48317056e 0x122c02889e907b2 0x276445287f48d5b)))) (q (q (q (w 0x2b1c2a186ad056e 0xb942c482fd062e 0x14445e89e907b2 0x259c3f946ad8916) (w 0x204c40c857d13b2 0x94456386ad103e 0xbf418b810b0696 0xf642c488bd091a)) (q (w 0xadc17289e90a86 0x12c4005448b8916 0x238c30a8b750b13 0x2b1e4e185fc8d5b) (w 0x1fda569c9750ff5 0x1fda56fc82f12fe 0x2c163fd87ff0712 0x2b4a43bc49710ed))) (q (q (w 0x1ffa43bc87712fe 0x21dc3fd87f313be 0xadc4ec848b136a 0x2c561798c8490ef) (w 0x265b280090bed 0x2a2fbc467103d 0xab42294b198272 0xeca229c90505be)) (q (w 0x2c7629d8541079a 0x14fa093c5a9024d 0x6421fcc53b07f2 0x2a593c4d309b2) (w 0x28a2cdc5990b36 0x28e06380c9011a 0x2f62599c4ad0015 0x8b410b4b67821e))))) (q (q (q (q (w 0x11025b8c3450696 0x12ac599487590ea 0x29414d82648957 0x173c65282649667) (w 0xee25e8c2f310b6 0x26cc00543b984c2 0x105a4d9cb47167e 0x2d9e179865f16ce)) (q (w 0x17f2563c2fb158d 0x18025f2c5ff038e 0x4fc25b4c1b85e6 0x128c3c4413f8972) (w 0x17840af84fa8947 0x1144268415f89be 0x228c60d44fb82a6 0xd2c539824f10b6))) (q (q (w 0x30760a982ab05e6 0x2b2260fc4ab1255 0xbd42124ac98496 0x109648c85d885eb) (w 0x1e9217ac2f51145 0x29cc42d4c438a92 0x92c18f834898cb 0x31d62d28c1e98df)) (q (w 0xa0c460812914dd 0x83c31e856e9183 0x1cc61e456f87b2 0x3236190800a987b) (w 0x32343564ca58c2a 0xeda646cacd11c6 0x19b433880650942 0xfaa1dbc3e503a2)))) (q (q (q (w 0xba437b82d10202 0x8e411585d487cb 0x179c19d8c9687d7 0xcee2fd85fd0d1a) (w 0x1ef2214c9110851 0x325e5a586719376 0x112421485a1062a 0x157c4328a17068e)) (q (w 0xcec42d810b0ad6 0x10a6448888d0bca 0xd1c17e8c830c1d 0x1ee424b87b68c1f) (w 0x285c3e2860f194f 0x15ac42d810b10ca 0xcec2af8429111a 0x183e19083468853))) (q (q (w 0x325a214c8850851 0x223415183370bf2 0xcec214855f0bce 0x10a62558614866f) (w 0xcec42d83371261 0x1f3453e8814866f 0x207c3d0878b0fc2 0x17e65f188108677)) (q (w 0x2eb45e883b910cd 0x1542468c588773 0x26ac401448d80b2 0xbcc5e885fc910b) (w 0x21bc1a54931855a 0x26ae2b485cf0d1a 0x17ec53ec465148d 0x27c415183b91356))))))) (q (q (q (q (q (q (w 0x1a321dcc3370a32 0x24c419b4487890e 0x26ae4d187ba9263 0x2f4619b850d1262) (w 0x2d2c4f48b550f65 0x146428687bb17a2 0xcde49883b9066e 0x1ed21dccb4b1345)) (q (w 0x222a19bc3371262 0x17dc4084931832e 0x223c21a892a8bef 0x2dec4e58874886b) (w 0x1bc44638445094e 0x136c3de487580da 0x328c3dd8b4b0bc2 0xc8418f800b168e))) (q (q (w 0x1f0a26dc4350c2a 0x22244df8b4b0cea 0x1ef43dd87bf0f66 0x12bc00589b71372) (w 0x10d43dc84db0962 0x2da221acc8d10ea 0x16bc00544b18706 0x77c58e44db8b5a)) (q (w 0x151c4b341df80da 0x12c603a84b08ceb 0xc4c1698b6f0599 0x12a412949bf83ba) (w 0x1ed25aac075029a 0x1f0c5b4c7b71536 0x13fc0ef8b6f978e 0x13fe05e84410962)))) (q (q (q (w 0x2c38985ab16dd 0x148c27f843b094a 0x17a415b88b7111e 0x324a27fc44516aa) (w 0x17fa106c17d041a 0x10ec4518253067a 0x6840b48c0b03aa 0x5a65aa806d0016)) (q (w 0x8340b484a50961 0x223c45b84ff0a46 0x5a622285e9056e 0x54424883d90bb1) (w 0x133c26383fd067e 0x129420d80bd0882 0x2ecc49741a180ea 0x132c26784210ba2))) (q (q (w 0x111422089cb0252 0x27da0eac337116e 0x2c036893303be 0x75c4fb41df9696) (w 0x77c0be80590766 0x12a400589bf1696 0x14340d0838503aa 0x17a415b8169066e)) (q (w 0x1b422288b7111e 0x34c52387b482d3 0xe820bec169066e 0x1ecc3e281a1892e) (w 0x5f43df87b70f6a 0x5a60b487b9086a 0xa9c054417d8572 0x129c30840a9889a))))) (q (q (q (q (w 0x2a448d804083ab 0x2a60b4806d054e 0x2a2a0ebc32b0015 0x20020efc0571386) (w 0x204441e884312f6 0xcae2338ad2841b 0xcf61c0896d00d9 0xa9c05c890b00d9)) (q (w 0xe1618b8344854f 0x81a1fec86901cd 0x1c1c342422d845a 0x42c105805a886b) (w 0x11361ec83450686 0x12c6140822b183d 0x21aa27fc91f00d9 0x202c3df892708ca))) (q (q (w 0x177c4bb86028ba3 0xbcc2e8826302d6 0x16a43bc45d18f7e 0x182a301cb250016) (w 0xd12342c8491922 0x2052116c34b045a 0xc8460c4707892e 0x26dc30886150b5a)) (q (w 0x1c4e0a88aa08b5b 0x28223bcc2b90f25 0xdba07fc10901fe 0x2cfc60f4109913a) (w 0xdf4225844086df 0x10d62d38434916f 0x21da42fc01310bd 0x10344204877896a)))) (q (q (q (w 0x269c40349339052 0xaea4b6c7f71066 0x24436b42bb8aea 0x127458184b88123) (w 0x272e4ef87e8937f 0x2b6a4fbc1d31805 0x2dc4664a8b8906 0x8ec0154aa18952)) (q (w 0x5441ff812d068e 0x15ac42d886518e2 0x14744e885dd0abe 0xd0a015c2510846) (w 0x2e4a096c31d053e 0x23b409689030252 0x2a6a096c251063a 0x29422b5c7df1692))) (q (q (w 0xf5a569c55502de 0x259c2e583e1043a 0x8430a4b25881a 0x54c1508348967f) (w 0x2dbe4ba87dc96ab 0x1f7c19b87ed08de 0xd4c3f34b7b8fc2 0x1fa43ef88a50a8a)) (q (w 0x2dee3f287dd16f6 0x2dec22488d50f61 0x1fb44d6885496f7 0x1d5438c8bef066e) (w 0x1f8c23384970db2 0x2d2c2f0485584da 0x9b41dc87e49727 0x1fbc3ef885515c2)))))) (q (q (q (q (q (w 0x1f1a1dcc7e116f6 0x17a242ac3b9155a 0x1f1c1518b6f0892 0x1f8c3ef84670772) (w 0x17921dcc7e110aa 0x21563f1817d089e 0xee442a851302f9 0x1f8242ac7e315c2)) (q (w 0x25d43ef885508ce 0xee452787dd0fbe 0x1124289898e8773 0x1ec4016878490ab) (w 0xee43f582911856 0x2a2c5b9498f84da 0x1a0e0a98682955b 0x5125bdc5111669))) (q (q (w 0x4d41404bb39606 0x23cc2c586ca97a3 0x1b2e5ee84aa8b17 0x53430748f39636) (w 0x239c00788588c1f 0x6ee0dd82970622 0x208a0e2c89d0389 0x125c2748829166e)) (q (w 0x1834442842b091e 0x20a25f1cbc301a6 0x2f8c2f8881d1156 0x17825f1cbc301a6) (w 0x3c4304845b0a5e 0xc2c44e8a530c82 0x207441482bd0612 0x1ddc5ef87d91076)))) (q (q (q (w 0x34c2f888b50e7a 0x2894181871481e3 0x125c1df89ad16e6 0x294c24781ff0eae) (w 0xc0c556452f94ee 0x208c3e7878d0a9e 0x17d42978765100a 0x14aa297c8b501a6)) (q (w 0x20ec40e8829092e 0x2f0c5f180f10a5e 0x167403340f181a6 0x143c20c85d28a5f) (w 0x174c1f889a48a9f 0x12ac30b4aad8b3a 0x544127805a97c7 0x300e5be83450686))) (q (q (w 0xa34605c5490f21 0xa343ca4c199886 0x1c3a60ccc190f56 0x307e02c8bbb02ea) (w 0x219c46984371105 0x2e8c21bc8d7183e 0x1eac3ca82930f86 0x220e60c86e10516)) (q (w 0xa4c5d1828b086d 0x220c6058c43193e 0x138a21bcc190dc2 0x123c069889d0a56) (w 0x10144be831d1052 0x14ae21b80411076 0x10dc441c31d0809 0x235e05c8436913b))))) (q (q (q (q (w 0x5fc1ff854f176d 0x150c46b8753116e 0x22742958bc7086e 0x153e5ce84048a57) (w 0x227618c831b0015 0x14ae21b852b0a9d 0x1b8414786811745 0x1f0c3d584370a56)) (q (w 0x235e2a487f88a57 0x14aa5cec5491011 0xae421b4bb7993e 0x1db44fb882c9833) (w 0x296260fc5490aba 0x15244114c5988a2 0x302445b852498e3 0xcd41314c09941e))) (q (q (w 0x58c2a780b91812 0x150c3a9840515f2 0x1b8421b828b178e 0x310c60c8ba3051e) (w 0x1d4a19acbb70a56 0x1b8419a8c09937a 0x310c60c8ba3051e 0xcd62958437176e)) (q (w 0x10de2a4855d0c7d 0x1ba295c84d00d9 0x95c01d406f82e6 0x2ec49c806c8077) (w 0x92c2ea41738706 0x2e5a426c5a10016 0x2c2442649398642 0x3441a24b098b42)))) (q (q (q (w 0x3461558b7d014a 0x20b2048c46f0121 0x283c2de482d8a92 0x305c5ce45bd8baa) (w 0xcf2507c5ef091e 0x2e5e393833d8a1e 0x235a284c76f0a11 0x22744e24b97972e)) (q (w 0x167c2d080bb00da 0x22a464f49c58e4e 0x30664b7806c976f 0x89c21b4c8d938a) (w 0x1294254800a9927 0x33665cd8c8c998b 0x2ede66c80bb176d 0x30b466dc0f3086d))) (q (q (w 0x232430680c7077e 0x310c01a8b8b0722 0x14342888c0b1746 0x2ac0b980b90516) (w 0x2c1448281042a 0x1c9c2f78bb7137a 0x32341c18371172e 0xf8c66d4bb799b2)) (q (w 0xe44063811f077e 0x2e8c62180351716 0xa2c28685111816 0x85405581730172) (w 0x26f400582890502 0xdc45cb87270bde 0x2edc66c8c8d0706 0x6dc585839082e7)))))))))) (q (q (q (q (q (q (w 0x103c6054b0b806a 0xa2c39385431616 0x2ec144817f0506 0x14041b889c5172e) (w 0x2ec144819d1886 0x5ce6468cd902e6 0x186c136843f146d 0x17bc66c817309c6)) (q (w 0x12842474173938a 0x9ac4ac8b9c8513 0xd416f8c0b0556 0x6dc0b584e9193e) (w 0x235c0c281b1043a 0x140650788d68363 0x324a4e2c7270a1e 0x303a507c55b13fe))) (q (q (w 0xc2412a860b0362 0x3bc22e41b195d6 0x2132077c4750bea 0x100c3ab484d955a) (w 0x138c247824b0bae 0x2c2463885ef109a 0x1c9c2d08543138a 0x1c9c4e28910909b)) (q (w 0x283a426c84d0016 0x125c23489ad14a6 0x123c2f781730dc2 0x12da51bc5ef141f) (w 0x174c24984690806 0x28dc2718939091e 0x271439385430bde 0x12b449c4a37909a)))) (q (q (q (w 0xb8407282ce895b 0x163c17e8303181e 0x1db425684e30362 0x93c2a4805b0e62) (w 0x310c19a84230842 0x31c459a85d30baa 0x1c9c2df8543146e 0x17bc0b986e109e6)) (q (w 0x6c64268113138a 0x5342e684210d69 0x127c07c843685c3 0x17d45ce848f0dae) (w 0xc2417084cd08ca 0x18243058c0f0926 0x44c2ad85ef10ae 0x1b840a687270ae6))) (q (q (w 0x1674271884d02e6 0x5ce2f787270362 0x6c42ce8a0f09c5 0x5cc63885ef0e4e) (w 0x6c6255861082e7 0x364dc886d0019 0x123a170c41b1845 0x173646b85ef182e)) (q (w 0x10da426c7271252 0x116c08d83e701de 0x1824306822708ba 0x138c077c46f0ab6) (w 0x1734211845111e6 0x1c9c2a185ef091e 0x46e5ce884d0926 0x2d721f3c1731059))))) (q (q (q (q (w 0xa5c60145cd8846 0x8ec4c086e1193e 0x17542de84210ae6 0xf9c39385430bba) (w 0x8ee0b989af0bde 0x16f620184e90815 0x10c0c985650619 0x182c27b8123086e)) (q (w 0x16f42e985730c12 0x6dc0ac8189030e 0x149411d823f13ba 0x156c2a18387006a) (w 0x302c39385e31212 0x162c6208c430236 0xcd44d784e307ce 0x123a0acc1730bde))) (q (q (w 0x2e742f7809f0dae 0x31044848c1e830f 0x64e0b989af07ce 0x64c14480ef091d) (w 0x46c6058b9d030e 0x26bc27183e70b16 0x1732077c1730bde 0x312c307419384a2)) (q (w 0x1864170800b029a 0x6dc03e8b728477 0x31d4370818904aa 0x2e7436d81870bc2) (w 0x310c19a823b047e 0x156c2a184230326 0xf9c0b989af1212 0x123c08d8c0b0e4e)))) (q (q (q (w 0x1b820c3c5ef01de 0xd40db818918ea 0x8fc1288c43066a 0x302c46b872701de) (w 0xf9c0c385ef0236 0xb5436d8b9c8237 0x46c170800b0c1e 0x17bc0778619091e)) (q (w 0x327a08dc7270a86 0x150c2ec842118aa 0x18242b981590e4e 0x129c271860d05fa) (w 0x46c24988d70bde 0x235c253815904a2 0x3ba0acc11b0e4e 0x46c0ac84230d96))) (q (q (w 0x1622077c7270a86 0x150c5ee811b895e 0x2a1c1a341598e4e 0x46c12585f505aa) (w 0x56420183f10042 0x11a439383e70926 0x3bc63885ef091e 0x21b459f83e682b3)) (q (w 0x12f20acc72702b2 0x3122026c9ad009a 0x27dc1eb847f0d36 0x21c3a7804d093a) (w 0x11fc07a85f4809b 0x1db40268b0313ee 0x1c9c2df85490aba 0x1d3c1c389090ab6)))))) (q (q (q (q (w 0x17bc0ac84e307ce 0x26bc62080ef18e2 0x1b2026c3e702e6 0x56614f80ef9236) (w 0x2e8a026c04d0a01 0x17bc393804d001a 0x31c45708c9e830f 0x61c271848f092e)) (q (w 0x61e2f7804d1746 0x1345d188cf0e4d 0x185211dc5010bde 0xc4414041d783ae) (w 0x1efc2a88b688513 0xf9e5ba842885c3 0x1f2a1acc46f06b1 0x1af441d443792f6))) (q (q (w 0x5fc093448f9082 0x8b413144e384fa 0x2bc4639450185e6 0x2d541a28209042e) (w 0x82618e82a102a6 0x17c410bc4450d45 0x152622288250aa2 0x1fea2b2c42b1509)) (q (w 0x10343ab458993be 0x16242b28c8b0b7b 0x112422282170a92 0x17761b2880a8b9b) (w 0x15242c485650b9a 0x15262248445042e 0x159622285ef1229 0x15262a484490fe6)))) (q (q (w 0x1f3c4158a5d10ad 0x173664888328b13 0x20ea35ec96311f9 0x1b2e41988410aea) (w 0x212370c44911a9 0x20d443a881513be 0x144c3658bdb0aea 0x2144ef88168e4f)) (q (w 0x2f6c393883d10ea 0x2522042c5130d96 0x1b843df47278ae6 0x2bcc4174085810a) (w 0x210c03383b9106e 0x1c9c3ea857317b6 0x393cbdb1086 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,0x14a03e81a80b805b02a813002a013),(3,0x2100e806c033011004800c004),(4,0x7e83ac1c20b5),(5,13825851550),(6,17114800369),(7,10470252695),(8,0x8400a0030009),(12,0x1780bb03f81840b805b),(13,0xec075839c1760af),(14,0xfd05f02ec1700a0),(15,1810629),(16,0x7f833817e067),(21,0x1fa0f107083241780a9),(22,0x6482d4152099),(23,1368229),(24,1630370),(27,0x2a00600288138098048),(28,0x840120050009),(29,7181099043),(30,11275534473),(31,13423018121),(32,13423149193),(38,0x7501f40f206d),(39,0x7e83b41d60bd),(40,12550742100),(41,0x6200e206e036012407603801b8064020006),(45,13691617436),(50,0x32a04e0170078020006),(51,17114710203),(52,0x7f82dc15e0a9),(53,62129789821008),(54,162),(55,0x3c41ce0b805a82a414c0a3),(56,0x7803a80b4024),(60,0xfe03801b80c803e019),(61,0x7e03781a80cc04e0170078020006),(66,0x3f01f20f007503a419206f),(67,8523669551),(68,0xff07883ac1ce0cf),(69,0x7382f816e0a9),(72,0xfa05b02a8060020004),(74,0x700330100064028013),(80,0xff03801a80b4036),(81,0x4500a80380100070032008),(83,10470228117),(84,0x7c832016e0b4),(88,0x1bc09c03e01c00dc06401e00c0048020006),(89,0x11601b007802e012),(90,0xce05b82b8132097),(94,0x5b0278130097),(97,0x3c41d60e106f82f01760af),(104,0x33016a0a004f8274132088),(105,16913268829),(109,0xb604c02100ec05802200d804000c004),(110,0x7f038016803b),(111,0x1780b6055025010807602c011004000c004),(119,0x5c02dc152099),(120,0x1fc0fc075038016c098),(125,5704810525),(127,0xeb05d828c14209d),(131,0x7f03081780b802e00f0070030006),(132,0x1fc0fc07803980f8061),(134,16979828885),(138,0x3801b80c804201f),(141,17114587310),(142,0x4680b805b02500e8038015),(143,0x3f01c007c032008),(147,0x75839c19e0a6),(150,0x3fc1e20e005b82d4152098),(151,0xb605a02600f2039),(152,12819071131),(154,0x1d00e705f82e016e0a6),(155,0xef06f833814e097),(159,0xe206102f017005c02c00e006400c004),(161,0x2600b004201e00e0060020004),(162,0x120030008403c01c),(165,0x1c20de06e032413e099),(170,0xe00508278138098),(172,12282306713),(175,6912786467),(180,0x7c8320168098),(184,0x12401600a004a022),(185,0x75039c0fa06d),(188,94569275629730),(189,0x1f20f107083201680a9),(190,16711745716),(192,0xfd075837017809c),(193,0x28c0670240108052023),(195,0x7501f40da05f),(198,62129319632943),(199,0x24c03601700a004e022),(200,0x24c06601700a004e022),(201,0xf107603841920a9),(202,0x5f02e016e0a9),(205,0x1d00e705c02bc152088),(207,0xff05b82bc146096),(208,0xfe071030816c0aa049),(211,0xb605702a014e0a2),(212,0xe605702a014e0a2),(213,0xe605f82d814e0a2),(216,0x7f83b81c20ae),(221,12550856885),(223,16980025513),(226,0xfe07e01f00dc061),(227,0x7683801ba09c),(228,0xfe07e03c01cc054),(233,8389451853),(234,17114710241),(235,0xff06f03381760ae),(237,0xfd07582f81760ad),(239,0x1fa0f0075037016a09d),(244,0x3080710368070020004),(246,0xfd07683ac17a0bb),(249,68727060734029),(252,62129789599789),(256,0xf005882b81560a8),(257,0xea05702ac14a0a2),(258,0x3f41d40e005d82d414409a),(259,0xf005882b81500a5),(260,0x1fe0f007082dc150099),(262,0xfe07803a819007e),(265,0x1d80bf05e02bc15a0a4),(267,0x7c83640fa05d),(268,0x3801b80c806202f),(269,68725181472797),(271,0x7f01c00dc06401f),(274,0x3080700288138098048),(275,8523595823),(278,0x1e00bc05c02a014a0a0),(281,17114685671),(285,15704498285),(286,0x3ac1ce0ce05f02c014609e),(289,0x13001880b8058028),(290,0x13003800c4058028),(291,0xe005b01fc0be036),(292,0x1fe0f1074034015e0a9),(297,0x3c01c20de06c03381900a0),(303,69826572116015),(307,99517681926292),(312,53880298070055),(313,0x6102f01700aa04d),(316,69826572542026),(319,0x7f01d80dc04c016),(323,68726658138189),(324,0x5d82e016e0a6),(338,0x7c839c16e0a9),(339,0x7c839c16e099),(343,0x3f41d60dc05e02d4152099),(345,0x7e83e41760b5),(348,2039961),(349,0x7103601ac0ce02a),(354,0xed05e02e016a0ad),(356,0x7f01e00ec06e01a),(368,16107602045),(371,0xfe07501c40de067),(373,0xb605a02a00ce046),(374,0x7e83c41c20bb),(378,0x1fa0f107083741700a0),(380,0x7e83c41c20b5),(384,0x62009c03f01d80dc020006),(390,0x2700fc0740360170078020006),(404,0x7f83c41760af),(405,0x1e00c803801840b6055),(407,0xff06702fc16e0ae),(409,0x5f82d4148094),(410,0xfc07502a00da039),(411,16980582641),(413,0x3f81cc0ba05b02a013005a),(414,0x78839c1920b7),(424,4631060530),(425,17114800363),(428,0xfa05b02a812405802200c804000c004),(429,4899495972),(432,68725181620297),(436,0x6c03001500a204e026012005201c),(437,0x1f40b804b01d006c020004),(438,0xe806c032418c088),(439,0x7f83ac1c20b7),(441,0xff07083701b00d0),(442,0xf9078836016a0a9),(443,0x146027012008e042),(444,0x1460330138090047),(445,0x146033013808e042),(447,0xf1077039c19e0c9),(450,0xff05e02ec1700a0),(452,69827377897575),(454,46734613487686),(455,0xa801c00c004c0248110052019),(458,0x7803a80fa03c),(459,0x1f80f007501f00c4044),(462,0xff075839c18c0a6),(463,0x1d40b60388154092036),(464,0xe206102f016c0aa049),(475,0x1fc0be04b02280e805c02c0158088020006),(476,16711630906),(482,6577430605),(484,0xfc06401f00aa045),(487,0x1f80ea07301fc0f806f),(491,0x30a04e0170078020006),(494,62129789739085),(495,0xc401c00c004c0248110052019),(496,62129655504975),(497,8523489359),(498,0xfd05d82d41540a4),(499,0x7f839c1c20be),(501,0xf107603a015e0a7),(503,0x7003441960c8),(506,0xe7067832c16e0a3),(508,0x7603ac19e0aa),(509,0xfc064016c0aa014),(510,0xbc05d82a813809b),(514,0x5f02dc16a099),(516,0x6102f015409a049),(517,0x500248110052019),(519,12282224793),(520,0xa801c00c205e02e0138098048),(521,0x2a0070030014409c04c),(523,0x7e83ac17809c),(530,0x1e20ec06802c00fe03e),(531,53880298102827),(532,0x7f838417c0ae),(538,0x1fe0eb073832818c0ba),(539,0xb603881ac092036),(543,0xff073837c16e0af),(550,0xed06e82f81780b8),(553,0xf905d82d4150098),(554,0xf90738324170099),(559,0x7e83b01b80bb),(561,0x1fc0ce06102d8154020006),(578,0x6002e81680a804c0160070020004),(579,0x7e83841ba0bd),(581,0xf907003741760a9),(582,0x7e83c41c00ad),(583,0x1f80f007501fc0f802a),(593,0x64026008a018),(597,0x7f83841be0ae),(598,0xff078839c1c209f),(600,0x1fe0e105f02e016e0b1),(608,0x7e82d414209d),(621,0x7f83bc1d609e),(624,7181197362),(625,0x3ac1ce0cf01f00e006e016),(637,0xe106e0340192099),(639,0x7582f81780bb),(640,0x1fa0f005c02d41500a0),(644,0x3b81d00e7067031817e09e),(661,0x74039c18c0a9),(662,0x6140fe06f0358078020006),(663,0x7f83c41ce0bb),(664,0x4a80de06301700b0056022),(676,0xfe07c83c01b207d),(677,7181344845),(679,0x6702dc16a099),(689,0xf107703ac1d00ad),(690,0xf906c81f40b4049),(691,0x31005f02880fc05c006),(693,0xf005d01f40b603a),(694,0x7e83b41d609c),(695,0x1f80f1076837414a09c),(696,0x7e03c01da09d),(703,0x6100fa07102a80ec020004),(706,0x1fc0ea07303200de048),(708,0x3f81e00ea07002d80c003b),(709,69825901379663),(710,69825901060143),(711,0x7f03801a80cc03e0170078020006),(712,0xf007501bc0ce054),(717,0x7883bc1d609e),(720,0x7883bc1ce09e),(722,0x7f83c416e0af),(726,0x7f83e41d60de),(730,0x1ce0c603f80ec070037),(731,8389492833),(732,0x5e81f40b6055),(734,0xfe07d03881840b6049),(742,0x1fc0fc07803980f806f),(744,0xfd07802e00e0033),(750,0x7801c0092045),(763,0x7f01f80c205d),(764,0xfe05d02d80a803f),(769,0x1d60e8073832415209e),(775,0xff07082f016009f),(780,0x7f83c41bc0af),(782,0x30a042011004800c004),(783,0xee07582f415409c),(784,0x312042011004800c004),(785,0x189031804800c004),(786,0x31a042011004800c004),(787,0x32204c0160070020004),(788,0x33204e0170078020006),(790,3252489),(791,3318025),(792,0x30804c0160070020004),(793,0x2600c405c02c0140070020004),(794,0x31804c0160070020004),(795,0x1fc0f907381840b6055),(796,0x32a04c0160070020004),(797,2285845),(798,0x7883b41d609c),(799,0x7501a809c04c01700b003c01c),(800,0x31804e0170078020006),(801,3219749),(802,3219755),(803,7248076835),(804,3219787),(805,3252501),(806,0x7c83841920a9),(808,0x7c03a80f0063),(810,3186971),(811,3219739),(815,16980467932),(816,0x2600b00500250110070020004),(817,3285297),(819,3252519),(821,3285319),(824,15704948786),(826,0xfa07103701ac0c2049),(832,16711590041),(833,0xf107082f8152099),(834,0x1fc0fc07801f00ce03e),(835,3187015),(837,3252551),(838,16980213949),(839,0x5f026011c07e02e0160070020004),(840,3187019),(841,0xb605702a014e0a5),(843,0x7f83c41ce0c9),(848,0x3f81f40e205b01d804000c004),(849,15033409629),(850,0x30017c0b404e0170078020006),(851,7181131831),(852,0x7f01f80fa05d),(854,17114652862),(855,0xf1075839c16e0a9),(856,59380205264969),(857,0xb805802800fa06c),(858,0xcc05d82c014009f),(859,0x1e20ee07583a01c20cd),(860,14832607357),(861,0xfe07e01f80d805c),(862,0xfe07001f80fa071),(863,12080996517),(865,0xb805a829c146098),(866,0x3f81800b403e0170078020006),(867,0x7e82ec16e09a),(869,0x1f80f007503980f806f),(871,0x1f00f003f81e00de06b),(873,0x7e03800aa049),(875,68725584338964),(877,68725584339004),(878,0x7c839c16a0a9),(880,16711753909),(882,0x7e82d4152094),(884,6174711875),(886,0x7c83c41ce0b5),(888,17114603679),(890,0x6c033813008402900e0048020006),(891,0xfd05d82d4148094),(893,0x1e00b604c01e40e0039),(895,0xa801c00c205f02e0130090020),(897,0xfd07603701760b5),(898,0xe005b01740aa036),(899,0xe603f81980c205f),(901,0x71030814405c02c00f007000c004),(903,0xb805a82a0144098),(905,0x3c01c20dc06c033019009d),(907,12148088997),(909,0x7c03200f0045),(911,0x1fc0e605b02a00fc046),(913,0x700284136098),(915,0x1f20f007503980e006f),(917,7248633924),(919,0xfe07e03a80fc044),(921,0x1e00ea05d02d80fe05e),(923,15905824828),(925,0xfc07503800d405d),(927,69826169856038),(929,0x1fc0b604c01f80f2039),(931,11476992165),(933,0x7f82dc16a0a6),(935,69825901371471),(937,0x5b82d414c099),(941,0xe006401800b8055),(943,0x7f01d80e006e026),(945,0x6702b813c05a),(947,0x3b01c00dc04c016),(949,0x6702fc1760ae),(951,0x6702fc14e09e),(953,0xef075839c19c09e),(956,0x7c83c00e0018),(958,0x5d02b01560a7),(959,0xb605402600f2039),(963,0x7783ac1ce09e),(973,0x19007103081780b805a),(1061,0x1980b50548298138088),(1063,0x31004e0170078020006),(1064,0xfc07002d80ba036),(1065,0x67027010806e02700f0048020004),(1066,0x7c839c1920b7),(1067,69826370822199),(1068,0x5f02ec16a09a),(1069,0x7e83c41da09c),(1070,6577152035),(1071,0x4c02100f406602c0110054020006),(1072,62129588461606),(1073,0x31204c0160070020004),(1074,0xed07503841ba0ac),(1075,0x5c02d4148098),(1076,0x5e02ec15409f),(1077,9999974485),(1078,17114734799),(1079,0x7e83c41780a1),(1080,16980222155),(1081,0x1e20ee07582ec14609c),(1082,17114800353),(1083,0x7c83c01760a903f81840b8055),(1084,62129789820970),(1085,0xee07583281760a3),(1086,7248601124),(1087,53881774612516),(1088,16980476085),(1089,0x7f82dc16a099),(1090,0x7001fc0be054),(1091,0xff07083401920a0),(1092,7181492274),(1093,0x7383241520a6),(1094,16712007861),(1095,16711876791),(1096,16712007863),(1097,6912770084),(1098,843781),(1099,1884165),(1100,68725987041340),(1101,69826572509246),(1102,13825990839),(1103,0x710308154092008),(1104,0xb705a82a414c096),(1105,0x7e83841ba0ac),(1106,59380540809289),(1107,0xf105e02d41520a0),(1108,0x5f02dc16a096),(1109,69825498669118),(1110,0x7f82ec16a09a),(1111,16712007881),(1112,14966317118),(1113,696325),(1114,5),(1115,0xde0678324132096),(1116,0x7f83c41ce0be),(1117,16712081577),(1118,16711999657),(1119,0x1fc0e0064017c0b6048),(1120,0x3f41c00be05c02dc16a098),(1121,0xee073831815e0a3),(1122,68727060881444),(1123,17114603710),(1124,8523472958),(1125,0xf906c032416a0a9),(1126,0xe70708378192096),(1127,16712081609),(1128,0x1e20e106f037019a0a0),(1129,94569275646117),(1130,16711876789),(1132,0x7f035816c09e03e),(1133,62129789821002),(1134,0xe705b82d4152096),(1135,69825901084719),(1136,0x7f038819c0c205b),(1137,17114652879),(1138,0xee074039c16e0a9),(1139,0x5d82e016e096),(1140,69826572509222),(1141,6912786470),(1142,0x7f82dc16a096),(1143,0xfd07882ec1700b0),(1144,0x1fa0f107403341920b0),(1146,69826572509278),(1147,16980345013),(1148,0xf9074036016e0b5),(1149,16980467937),(1150,8389533788),(1151,0x710308178092020),(1152,0x5d82e016a0a4),(1153,0xf105f02d41520a0),(1154,0x7c82ec16a0a4),(1155,0x3b81d00e701f00e006e032),(1157,0xe705c02dc146096),(1158,0x1980b805a82a4138094),(1159,16040058974),(1160,0x7883a01ce0cf),(1161,0x3f81cc0b603881840b6036),(1162,0x7e03800b4049),(1163,0xe106482dc16a099),(1164,16040058942),(1166,0x7e03c01c0060),(1167,0xeb05f02f01760a3),(1168,0xf105f02f01700a9),(1169,0xf107083701b00cf),(1170,0x73019809c04c01700b003c01c),(1171,0x7e82e016a094),(1172,0xf10708378192099),(1173,17114579127),(1174,0x1fe0f1074033c1920b0),(1175,0x5e02c013e097),(1176,0x7383241520a3),(1177,0x1f80f007001f00a2049),(1178,0xeb05d828c0fe05e),(1179,0x5f02dc15e0a9),(1181,0x3a01ce0b805b82c0152088),(1182,0x1d00e705b82c0152088),(1183,68727060914268),(1184,8389484636),(1185,0xb005001fc0dc03d),(1186,68726725288021),(1187,0x13805c02100f0070030006),(1189,0x7803a817a07d),(1190,7584178244),(1191,68726725288027),(1192,6577152055),(1193,68726658179163),(1194,8389484604),(1195,0x7e82e016a0a4),(1196,9999917124),(1197,56629546901545),(1198,0x7e82d4148094),(1199,68726054035529),(1200,0xbc05b82d41600a0),(1202,0x710360184092030),(1203,0x7103701b00c2049),(1204,7584178212),(1205,69826572542046),(1206,0x1f80e606401c40cc062),(1207,0xee073831816e0a3),(1208,0x7c83a016a0a9),(1209,12818833502),(1210,6174711881),(1211,15905603620),(1212,12684599388),(1213,62129588314185),(1214,0x7082dc132088),(1215,0x7103081780b8049),(1217,60480052191273),(1218,0x7c83a01920b8),(1219,0x3c41dc0d005801880aa049),(1220,17114316911),(1221,17114710079),(1222,0x5f02e013a09b),(1223,0xc905d00e8072037),(1224,0xf1077034016006d),(1225,0x26010805202500e0048020006),(1226,14832083004),(1227,62129588420644),(1228,69825297080375),(1229,69826169856094),(1230,0x31a04201b80cc00c004),(1231,0x1900b403881840aa046),(1232,0xf20490148098048019),(1233,843826),(1234,0x7f83c41ce0de),(1235,0x7d03881880aa049),(1236,0x7d038819c0aa049),(1237,15436513330),(1238,68725987065885),(1239,15705358435),(1240,0x7682a014a0a2),(1241,17114685623),(1242,16980345019),(1243,17114685615),(1244,17114734767),(1245,876594),(1246,15503646887),(1247,69825498677279),(1248,0xe807382bc1480a3),(1249,0x7803b41d409d),(1251,0xe705f02dc16a0a9),(1252,0x7703ac15406d),(1253,0x1e00ba03e81840b603a),(1254,6912761906),(1255,7382818854),(1256,0xf107703841920a9),(1257,0x7801f40da054),(1258,69826371133531),(1259,0xb805a81f40b8055),(1260,0x7c83241700a9),(1261,12684599404),(1262,0xf204901800a4048019),(1263,68727060832347),(1264,0x1c00ba05b01fc0c005e),(1265,0xbe05e02ec14e0a3),(1266,0x7802f81780b805702a014a0a0),(1267,0x3e41ce0be05b82d4150098),(1268,16980476091),(1269,0x7001fc0dc054),(1270,0x7c839c16e0b505402600fe05e),(1271,0x77039c1920a9),(1272,16711606425),(1273,16711950520),(1274,0xf107703a019a0b0),(1275,0xfe07d033813805801e00e004000c004),(1276,68727060914236),(1277,0xfe071037019c072037),(1278,69825498406943),(1279,69825498374175),(1280,0x6f01c00dc06402f),(1281,0x1dc0e706f034019e0ca),(1282,0xbe05c02c00fa06c),(1283,0x3e01d80e006e026),(1284,0xeb05e02ec14609a),(1285,0xb605a02a00f2039),(1286,0xa701f00e006e032),(1288,0xbc05c02c013a099),(1289,884741),(1290,0x7e83c41d60bc),(1291,15906611389),(1292,6174711885),(1293,6510256205),(1294,0x7f03e81840bc05c01d807000c004),(1295,0x7c839c1c20c9),(1296,0xff07583a01ce0c9),(1297,0x7c83c41ce0b8),(1298,0xfe04e02600fc07602c00e004000c004),(1299,0x7f03881ac0c205b),(1300,0xf107603a00de051),(1301,0x7f01d80e006e016),(1302,53332421550100),(1303,0x7f035819c06e029),(1304,0x5f02e016e099),(1305,0x33813809804201c00a403c01c009004000c004),(1306,0xf107703b01a00ad),(1308,53332421550153),(1309,0x7f038819c076037),(1310,0x6240c205d02a80b0020004),(1311,0x1e00e607001fc0de060),(1312,0x7f03881ac076037),(1313,0xf107583a01ce0c6),(1314,6107603021),(1315,0x6402d00b8055),(1316,0x6402d00aa045),(1317,0xbc05c02d80fc076033),(1318,0x9203801800a404c019),(1319,16711999689),(1320,59379332751396),(1321,69825498677327),(1322,30789077336081),(1323,5704851476),(1324,0x1e20e106e03601920a0),(1325,0xe8073833817e09e),(1327,0x77039c1920a6),(1328,0x7883b81ce0c9),(1329,0x1f80e603e0154092024),(1330,46734143701000),(1331,69826572542014),(1332,0xfe07803a816806f),(1333,0xf007302d00fe06f),(1334,15704948835),(1335,0x1c00b805a828413c098),(1336,8389091373),(1337,12147990681),(1338,68726389317673),(1339,6510313489),(1340,0xc80280118022008),(1341,0xc80638140022008),(1342,0x6e8320168055),(1343,0x4c00e206e030812405c028),(1344,0xbe05c02dc15e0a3),(1345,0x5180cc055027012408e045),(1348,68727060521005),(1349,68725181227033),(1350,68725986779165),(1351,0x1fc0fa071030817c09c03b017004000c004),(1352,69826572066863),(1353,0x7f02f813c092008),(1354,50033483948105),(1355,0x5b82d414c096),(1356,69826572148783),(1357,68726725238869),(1358,7584202769),(1359,0x3080600288138098048),(1360,0xe7070832413e099),(1361,0x550248118052019),(1362,0x7e83c41b80b5),(1363,68727060693040),(1364,8389533713),(1365,0xfc07802a00da028),(1367,0xe105f02f0170099),(1368,0x1e20e106e036019a0a0),(1369,69826572410959),(1370,13422329873),(1371,0xf107583a01ce0a6),(1372,69825901322319),(1373,6577119251),(1374,0xce05b02b813c036),(1375,0x3801ba0be05e02d416009e),(1376,0xf905f02dc16a0a6),(1377,0x5b026c130097),(1378,0x5d82d4148099),(1379,0xfd07803a816a09d),(1380,0xf105c02dc15e0a0),(1381,0xdd05e02ec15409d),(1382,17114652847),(1383,0x7e03b41d409d),(1384,68725986992188),(1385,0x7102a812405a029),(1386,0x5502280b004401c009004000c004),(1387,0x7f83ac1ce0be),(1388,0x14a02d0138096045),(1389,50583239368729),(1390,0x185031804800c004),(1391,0x3c01cc0c803301840bc05c),(1392,16711950517),(1393,59929558425650),(1394,0x7883ac1ce0c9),(1395,0xfd07803a81c00b5),(1396,0xfc06401f00b8055),(1397,0x7f01c00dc06402f),(1398,69826572460111),(1399,14831755284),(1400,0xf007782c41580a8),(1402,0x13007a03a0160070020004),(1403,0x5f02ec16a0aa),(1404,0xe605f82a014e0a2),(1405,0x7e82f81760aa),(1406,0x7f83f41760aa),(1407,0x5d82e016e099),(1408,12550856857),(1409,8523096095),(1410,0x1f80f007303200fe048),(1411,0xce049022010c052019),(1414,69826169856062),(1415,68725584339012),(1416,69825095778335),(1417,68725584134173),(1418,0x1fa0b805a81880aa049),(1419,0x7382ec16e0a9),(1420,0x6f833817e0ae),(1421,0xe106f03601a0099),(1422,0x7703ac19c0aa),(1423,0xfd07683ac1b80b5),(1424,17114579103),(1425,0x7f839c16c036),(1426,0x18503881b00c205f0248078020006),(1427,0x12603180b8050027),(1428,0xf9073836016a0a9),(1429,0x1cc0b805b82a0144096),(1430,0x3f81d40e605d02d815003a),(1431,0x1e00ef075039819c0bf),(1432,0xfd05f02ec16a0aa),(1433,0xbc05b82d413a099),(1434,0xf107703b01d00a9),(1435,8389484580),(1436,68726725238861),(1437,8389402701),(1438,0x18d00e006002a012),(1440,0xbc05a8290138098),(1441,68727060783189),(1442,7248601156),(1443,17114685647),(1444,0xf005d01f40da03a),(1445,0x5d02d8168033),(1446,0xfe07003501980bc05c02d8078020006),(1447,0x7f833817e0b4),(1448,68726658179157),(1449,0xee074039c16e0af),(1451,0x1e20eb070837c15e0a1),(1452,0xfe07e03c01cc0b4),(1453,0x7f03801740b4),(1455,0xea07302d00fe06f),(1456,0xff073837816e0af),(1457,0x7f83781a20cf),(1458,0x7e83ac1b80b5),(1459,0x7e83e41d60b5),(1461,0x1fe0ce05f02dc13c096),(1462,0xff07c037c15c078),(1463,0xc805d01700aa03a),(1464,0x1e00bc05c02b01500a0),(1465,0x1b409803d01d0070020004),(1466,0x7f839c17c0af),(1467,0xfd05a82b4146094),(1468,0x5f81fc0c205b),(1469,0xf107703b01ce0a9),(1470,13691756725),(1471,0x7d02d815409401a),(1472,0x6602d4158099),(1473,17114710175),(1474,0xdd05f02f017609d),(1475,0x5e02ec1700af),(1476,0xff077839c13c097),(1477,0xf2049014806402c014),(1478,15905644612),(1479,0xff075837819e0be),(1480,0x3a01b00d00648318150098),(1481,0x5d02d8168062),(1482,0x1fe0e705b82b814609e),(1484,0xef075839c13c097),(1485,0x73831c17e0b7),(1487,0xe00508278130095),(1488,0xf1076034017e0af),(1489,0xfc07c03a80f006d),(1490,0x5e02ec16e09a),(1491,12282282143),(1492,0x1e20e7063029814609e),(1493,0x1fc0fc07803981c0060),(1494,0x7e82dc16a094),(1495,0xc205c01c007c032008),(1496,0xfc07803a80f8044),(1497,0x12003f818004201c),(1498,0xfc07803a80f8024),(1500,0x5e02dc16a0a4),(1501,0x6602dc16a0a4),(1502,0x71035819c06e029),(1503,60480321019942),(1504,0x1fc0fc078039817403a),(1505,0xfe07e03a81c007e),(1506,0x1fc0fc078039816c036),(1507,0x7e03c01d406d),(1508,0x19c0bb053029014609e),(1509,0x6602d4148094),(1510,0xfe06782fc1740b6),(1511,0x5e02dc16a094),(1512,0xe807382e016e0a6),(1513,0x3f81d80eb05f82e816c09e),(1514,0x6e82d414809d),(1515,0xf206701f00dc064029),(1516,0x7c82f016a094),(1517,0xf007503980fe06f),(1519,0x1f80ba05b01fc0f803f),(1520,0xf1076039c1a00af),(1521,0xff077038417c0ae),(1522,0x7e838017809c),(1523,0x1dc0ec075833814609e),(1524,0x5e02e015e0a0),(1525,0x3c41c20d80648318188088),(1526,0x1cc0ba05b01fc0cc05e),(1527,0x1e00e605d02d80fe05e),(1528,0xfc07803981c0066),(1529,0xf805b01e0076033),(1530,0xff07883ac1bc0be),(1531,0x1c20df06882f81780b0),(1532,0x7d03881b80d6030),(1533,0xfc07002e80ba03a),(1534,0x5e02d4148015),(1535,0x16c0b405401b80ce062),(1536,0xe705f02e016e0af),(1537,0x1e20e106602f81700b5),(1538,0xe7067029c14609e),(1539,0x73837c19e0a6),(1540,0x7382dc16a099),(1542,0xb603c8150072029),(1544,0x7e03a80f8063),(1545,0xf105e02ec15e0a0),(1546,0x1e20ec07403341920b0),(1547,68725584339017),(1548,0x77039c18c0b7),(1549,0x7e83b01b80b5),(1550,0xfd078838416a099),(1552,0x7083781a0099),(1553,0x1fe0f1076034019e0b0),(1554,0x1e20ee05f02bc1540a6),(1555,0xe006401f40ba048),(1556,0xf007503980fe03e),(1557,0x1740b605401e4074039),(1558,0x5f01c007c032008),(1559,0xb404c01e4072029),(1560,0x2f016c0a805202740f2039),(1561,0xfc078038017403a),(1562,0xce05c02dc16a096),(1563,0x1e20e9070834416e0b5),(1564,0xf107083781b80c9),(1565,0x5f02dc16a0a6),(1566,0x1e20e005c02dc15e098),(1567,68726054101069),(1570,0xc906382dc16a09e),(1571,0x6102e014007a01d),(1574,0x5f02dc16a027),(1575,0x7e83701980b5),(1576,0xe105e02e0160099),(1577,0xe105e02c0152099),(1578,0xf106602f816a0a9),(1579,8389410861),(1580,0x1e20e106e0324140099),(1581,0x5e02ec15e09a),(1582,11208081511),(1583,0xe106f03401920a0),(1584,0x6140c404201d808800c004),(1585,0xf007502d80da036),(1586,0xfd07883b416a099),(1587,0x1f80e603f81f00e205e),(1588,0xf0075039817e07f),(1589,0x7302d81560a7),(1590,59929088270356),(1591,0xff07882e015e0a0),(1593,0x7f83b816e0af),(1594,0x7f83c41c20b7),(1595,0xbc05a82a4146094),(1596,0x7f83b81bc0b7),(1597,0xf007783a81cc09f),(1598,15436513379),(1599,0xff07c033817e078),(1600,0xfe07503980de054),(1601,0xfe075039816806f),(1602,0x1780b805a81880aa049),(1603,0x7c83841920b5),(1604,0x3c016c0a803f81c00d6067),(1605,0x7f03200fc045),(1607,0x7803a816806d),(1610,0x6702dc15c097),(1611,0x7502e816c0b4),(1612,0xfe06401f80b8055),(1613,0xbc05c02d40b8055),(1614,10403119253),(1616,11073806404),(1617,17114579131),(1618,0x7f837819c0ae),(1619,0x7002d00fe05f),(1620,0x3f81e007e03e819c0aa049),(1621,0x74039c19e0a6),(1622,0xf007501fc0de054),(1623,0x1fc0f007783a819c0bf),(1624,0xbc05d82b414609a),(1625,0x1e00ea06401fc0de048),(1626,0x7803a81900b4),(1627,0x74039c1620af),(1628,0x7103601ac0ce050),(1629,0x7f83ac1bc0af),(1630,53332622811205),(1631,0x18901600a004a022),(1632,0x750398076037),(1633,0x15006e03381880a8037),(1634,15101321390),(1635,0x1fa0bb05a81880aa049),(1636,0x7103701b005a029),(1637,0x1f80ea03e01b80ce026),(1638,0xb605702ac1500a7),(1639,6912696375),(1640,0x7e03c00b8054),(1641,0x7f839c1bc0af),(1642,0x7f83781760b7),(1643,15033409596)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2467024,get4 s2467024 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2467024 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d5e3fb85750ff1 0x1642416c9af12d9 0x1b2c4d7882d134e 0x1c9e04287270eae) (w 0x2042173c2e71069 0x214400884312f6 0x1fec2ee872a8eaf 0x2f1c04287570aee)) (q (w 0x1776566811a810b 0x21439385730c22 0x23f42378808810b 0x21441d8837102e) (w 0x20043588810810b 0xb9c26a85450a26 0x29ba393c83d1086 0x1d5e46085010636))) (q (q (w 0x184c308831f0235 0x1c9e3938573105b 0x18d2426c87515cd 0x1894215809f08da) (w 0x10bc26b84d9013a 0x1e441b285e115a6 0x1db440b87a50ff2 0x26ec41b87310dde)) (q (w 0x2f6c28985150572 0x2c52377c727195a 0x9543e98791853a 0x21453482b30772) (w 0x2f6c28987f90bbe 0x1f52460c7270c0a 0x144c65985770f22 0xee412a85df17b6)))) (q (q (q (w 0x2143028a690566 0x23043938cad0dde 0x2163938cad0dde 0xace40c8577102d) (w 0x1814042888d14d1 0x9042ac89648ddf 0x1c9e15689848ab3 0x1e46042888d0f7d)) (q (w 0x140c28283831809 0x20b417348c180da 0xb9e3c886ef0ae6 0x2e0c47184390a11) (w 0x8342f286110c26 0x21452786ef0ae6 0x2b843e2408585ce 0x4ac2608154841b))) (q (q (w 0xab417983430696 0xc94191800a82ab 0x53435a42e7859a 0x20442fb89748647) (w 0x836400820d1056 0x832192c6bd1091 0xc94421420d8dc2 0x83610687c4864b)) (q (w 0x10e640c84971049 0x2f92260c89d13cd 0x14261798b67158e 0x2eac06989d70211) (w 0x1c9c28985090392 0x322084cc87055a 0xa0a35ac0f501f2 0x47205acc01016a))))) (q (q (q (q (w 0x18d432d8625069e 0x15ec0e8411d8c4e 0x18941a788db0a6e 0x135431c86350cda) (w 0x18e626c885c8a6f 0x267413182970fb5 0x18d42f086fd0e82 0x13b40b5877b0dfa)) (q (w 0x20441af87c505e6 0xaa4131465b89d6 0x5ac32d816f0f5a 0xc943e282f309da) (w 0x964056827a8cb7 0x1f143128bbb0fb6 0x90c0b68293035e 0x251c32080650ce6))) (q (q (w 0x172c1f08119043a 0xeec1ee8cbd097e 0x12c1da83c106ba 0x1dec37e87410cb6) (w 0x13b40b584eb1056 0x207a025c843108e 0xaac131411988d6 0x1e5c56d8810835f)) (q (w 0x1f1419282f3035e 0x13b40b5804b0232 0x150c440404b9056 0x876192804b0233) (w 0x17dc415435d8f8a 0x28042038592876b 0x12fa1eec5c50b96 0x3041878301080e)))) (q (q (q (w 0xe413d8277175e 0xf7410c8241164e 0x199433f86ab06ca 0x10ac5718ad50c56) (w 0x177c26c8add0c46 0x1dec37e874106ba 0x211c14888431056 0x13cc408809d013e)) (q (w 0x306408842d0a52 0x8662038495096d 0xc063ed828f0f59 0xc3e3a98af91461) (w 0x15602c80550921 0x31441a48a171741 0x1d821aec24b02a6 0x26dc0d843dd88de))) (q (q (w 0xb1a0d8c6f10b36 0xb1e29e81cb1316 0x2a203cc6f0955 0x12465a3846b8de2) (w 0x12422c9c5a703a9 0x2c6a248c4a71976 0xaac62845f78836 0x19fe37f84b88cb7)) (q (w 0xb6416b86390cc1 0x90a355c5f310fa 0x2e6414246bd9522 0xaac3a246ef8a16) (w 0x172c3b846ff8192 0x295c3ac850f0e4f 0x1d7463680810106 0x1dda3c8c09b14aa)))))) (q (q (q (q (q (w 0x20404182f3154e 0x143c53d850a905b 0x235e03e80830b2a 0x235c3b8882d04d1) (w 0x29540bf816b0f22 0x20403e874d036e 0x20b605d8b988f23 0x20c2868aa70ee1)) (q (w 0xf743ae48d78102 0x26f460343dd8be2 0x30dc5648b1b0016 0x54c1ee85510ee2) (w 0xd941c943dd881e 0x11443ac875d081f 0x1d143a8874d07ba 0x235c3ba8293051e))) (q (q (w 0x1e44145807d0106 0x11a43b043dd8eee 0x23ce3b28a7711af 0x22021eec3dd0eee) (w 0xa343a28a730ada 0x2f940878b1e9213 0x1d441798881175a 0xf743c8874d1212)) (q (w 0x2ad21eec3dd11f6 0x28523c8c75906ca 0x174c1e389098d1a 0xf742ca855f0a72) (w 0x172c08c874c878f 0xf1c3b880810106 0x246e4c6800e878f 0x24e63b2821714ed)))) (q (q (q (w 0x1d641bf889d0689 0x234c0a8828b1862 0x2df402d81b70722 0x1adc0bf83710ac6) (w 0x1dc42ca8ab71486 0x20403e80831552 0x6b4446877511e6 0x1d341e3877707ba)) (q (w 0xf1e2e4877086ff 0x1dda1eec23b0be1 0x8ec2f9456392ba 0x158c1bf826905aa) (w 0x1ade14589568ac7 0x3243a282f3035d 0x158c04d807d00fe 0xa2c37f41af8d6e))) (q (q (w 0x98c04d807d00fe 0x158c31f895505aa 0x10c1bf81af0eee 0x11c02e805f00c2) (w 0x15142e341af808a 0x6be0d7874c8ac7 0xa343a684c10ea1 0xe443ac84550e8a)) (q (w 0x20c2838cab06e2 0x5fc14581ad00fa 0x5ac040807d0366 0x2142b141b3835e) (w 0x20c0d9850d0ee2 0x1741bf863f0102 0x184023805f0086 0x6bc0b58a55008a))))) (q (q (q (q (w 0xdfc59b863e8367 0x18402181af02d6 0x114023805d00be 0x1d94516875c851b) (w 0x2eb460e809b0ec2 0xa3c14987510e8a 0x1dd40d7816b14aa 0x1d3414687770366)) (q (w 0x6cc4cb87708367 0x18fc0d7816b09aa 0x17c021805d06fe 0x6be0228061008e) (w 0x24e20d9ca770ec9 0xa363a688d515c2 0x1d321bfcaa90ee1 0x2a7222ac44f11aa))) (q (q (w 0x1ddc19b87710afa 0x11c0d78925051a 0x17c02280610086 0x2a743b844c180ba) (w 0x158e1468777066e 0x124c3ae84670975 0x20c2b185730c22 0x1d8422a876500fe)) (q (w 0x1d9222ac4c10ef6 0x11543ac88751472 0x158a22ac75d0ec2 0x249422a877b0afa) (w 0x1840218047035e 0x1dc402e805f008a 0xa361468777066e 0x5fc0c4874b0ea1)))) (q (q (q (w 0x2494040807d036e 0x1840218047035e 0x1dec02e805f008a 0x220c3a244558e9a) (w 0x115414782930ea2 0x1dec14687750e9a 0x12ee1798bb888ab 0x1d440bf87530e99)) (q (w 0x20403e81b70312 0x10c02381af124a 0x17402f804500c2 0x2ac54b874c8983) (w 0x1d440bf807f018e 0x20403e81b70312 0x10c02381af124a 0x17402f804500c2))) (q (q (w 0x17da0dbc4c10e8a 0x15f44798771088e 0x1ddc306860b0926 0xc3c17e81630d6e) (w 0x6b43a984050a9e 0x10c02381af124a 0x17402f804500c2 0x1d443a6828b08aa)) (q (w 0x6dc1498745051e 0x24a20d7c28d0eea 0xbd452c41b78926 0x11563c8875c851b) (w 0x23941b8851714f1 0x15f43b4819d0a16 0x6bc3a4807d0106 0x1a45f144c18ae6))))))) (q (q (q (q (q (q (w 0x13043bd4069863a 0x6bc3a4857300d2 0x54442d8c1a80d3 0xbcc0bb89611146) (w 0x11520bbc2510976 0x1a43b8857313a2 0x1762034c1af0e92 0xd0c21082d50e6e)) (q (w 0x1a430582fd1806 0x1dec0bb877704a2 0x13060d7874918ea 0xb542cd81870be5) (w 0xbf44818343029a 0x61e128860b0c12 0x5dc3bd87770982 0x1a40d7874918ea))) (q (q (w 0x20c3a68069078e 0x1db2034c28b0102 0x172c3bb854511f6 0x1dc404080831552) (w 0x13341ec8c2282ef 0x31bc19084ab0016 0xf6421243c78842 0x109445884cc884b)) (q (w 0x2df421083c70ef6 0x944341865b05fa 0x1d343a2815302ee 0x1d2403487510522) (w 0x1152034c28b035e 0x6bc3a48177805a 0xd2c18d8b9e8983 0x9445d682f31242)))) (q (q (q (w 0x235c03481b28ac7 0x1d442b187770eca 0x1a426087450522 0x1d340d787490516) (w 0x17f42a185ca80d3 0x1a43b880810106 0x6cc179874c8367 0x1a6034837e8367)) (q (w 0x1a603481b30eed 0x6ce03e8083081d 0x13ba1bfc71710cd 0xddc002834d02e2) (w 0x190c311866b11d6 0x2284327865302fe 0x9b438086c10166 0x1d2405588dd124a))) (q (q (w 0x1840218047035e 0x23402e805f008a 0x1fc1c380c9018e 0x5c63a2806900fa) (w 0x28c046863b0165 0x1d640d980c9018e 0x17403f804302e2 0x1d14136806900fa)) (q (w 0x1d340d7874902ee 0x23615a8aae80fb 0x64c01585690d19 0x281c27a85e08167) (w 0xc0c12a806910ae 0xd1a064c07d0ea2 0x944437892d0042 0x17f42a187270a3a))))) (q (q (q (q (w 0x20404180c90ef6 0x1db2064c1af0e92 0x15f42ba877b058e 0x172c54e85430ae6) (w 0x1d4412a80810106 0x216c60a417180fa 0x5c43b8851d04a2 0xbdc0d7874910e2)) (q (w 0x32606482d50d1a 0x15cc2cb88570ef5 0x21f42a1804d166a 0x1d3415481c302d6) (w 0x1d24128807d0ea2 0x2aa43b8851d035e 0x6bc3a480c90eee 0x150c0c988f2809b))) (q (q (w 0xaa40e1816b10fa 0x6bc3a482510a3a 0x23dc3a640c98e9a 0xac3b284bf08ca) (w 0x20c064877705ca 0x1d540d7874900fe 0x19c3bd402b809a 0x1dc42e485730afa)) (q (w 0x20c02687550056 0x285c266402b8102 0x168c005814d0c1e 0x12ac4e8819304a2) (w 0x13628e84230492 0x1d24015888b0ed1 0x2a015c455035e 0x250c2f9407f8836)))) (q (q (q (w 0x13cc635853a8193 0x2a742b9802b00fa 0x5de0cb806c82e3 0x1da401581af0e92) (w 0x150c2a2876d02e2 0x20604080830b96 0x290c01581970061 0x1dc40d787490a22)) (q (w 0x31ac16640838102 0x5c6015808300fa 0x31ac0b882e30c3d 0x24944e7857300fa) (w 0x10c015817f0106 0x11c02e805f00c2 0xb9450a4171808a 0xb440808c768367))) (q (q (w 0x6ac43982e30e9a 0x1dc40d7874902e2 0x15cc03e8c6b0102 0x5fc0418925139e) (w 0x17c03080430056 0x5c6022804700ba 0x1d7c503898b0ef5 0x273c2b981710eaa)) (q (w 0x1f43a88083124a 0x184021802b02fe 0x114023805d00be 0x25443aa406980d2) (w 0x18fc26a807d0ea2 0x17402f80610086 0x273a03ec045008e 0x14bc18b89251312)))))) (q (q (q (q (q (w 0x184021802b02fe 0x114023805d00be 0x1dc4034807d0ef6 0x5dc3b4407d8102) (w 0x1a431f807d0e7e 0x17402f80610086 0x1d240bf8045008e 0x1152015c02b035e)) (q (w 0x6bc3a482b713b2 0x2862015c02b0eea 0xcdc40d40438902 0x22043e040459032) (w 0x1b2023c3370abe 0x1b6c3f0405d83c6 0x4d202fc7df0fda 0x1860ce89c70532))) (q (q (w 0x1a6013802911d5 0x1f638484050e29 0x20604d80c50e11 0x1f6149828f00f9) (w 0x46a041c4a90295 0x31616f8ca3170e 0x4d649585a50235 0x52e340829d10cd)) (q (w 0x8c0148a650e41 0x1a43968a4f0e3a 0x6ae63a820882e3 0x2c1e9812b0999) (w 0x17ec66988e3189e 0x1ca439e84a7118e 0x1cb4232846708de 0x14aa0d7c72500d2)))) (q (q (q (w 0x14aa104c5170702 0x299438e42498a2e 0x1cb401180290412 0x25d2014c72100d2) (w 0xa663888721035e 0x2d8403680bb1729 0x1f2163c4a7119a 0x1f60b88739063a)) (q (w 0x254c1a6c95d0e79 0x1ca43928a210e62 0x1156034872d058e 0x143c39a89df0699) (w 0x1c94216809b08aa 0x1ca40da816b035e 0x1cb414c871d058e 0x1c4403e872100d2))) (q (q (w 0x9c014870d0046 0x1bdc2f8873c80fb 0x13a404d82550e32 0x5ac215842d04f6) (w 0x9c0118025036a 0x1c541478711035e 0x1ce4014870d00fa 0x20203ec72102e2)) (q (w 0x8c0128269158a 0x1c440b5871905be 0x1f43a0802504fe 0x960118027036a) (w 0x1b6c16a886b04d5 0x1cf4392872108de 0x6d40b582970976 0x9438a8023004e))))) (q (q (q (q (w 0x302438840238e22 0xa3c14987150e12 0x1ce4034872d0046 0xa4386402382e2) (w 0x186400540238046 0x9e0a98c58804b 0x2aac23284790f46 0xb543cf85f30bea)) (q (w 0xa601682f30f56 0x1a63cf8a2d0f41 0x10b43d584651835 0x1f63d0879f0dae) (w 0x1e7c36680910f41 0x20601680bf0056 0xf4c1ec84fb0f45 0x16c016807d00d2))) (q (q (w 0x98c539809b02ea 0x1b404087ab124e 0xa601682ab0052 0xb4155828d0a01) (w 0xd74662406982a6 0x132a03ec4231636 0x2df45f44081894e 0x13ec252841d0016)) (q (w 0x54c15584cb0106 0x5c602a8b708107 0x11440a9807d14b1 0xd2c1058b7080fb) (w 0x54c2038928835f 0x10744ca84fa836b 0xc7c1a282d516fa 0x82e15581530956)))) (q (q (q (w 0x132c20e8b7d02e1 0xaac0da820b1636 0x1a43ec8153005a 0x6d6014828f08a2) (w 0x24a423288fd0fa9 0x1a43ec81530996 0x82e014828f08a2 0x2af41f8805509a1)) (q (w 0x2dc41a282130272 0x1f32109c1af045a 0x84c16f8c2b0d42 0x1f640a986d5005a) (w 0x1f6c155845100d2 0x16fc105828f036a 0x84e011802b0052 0x296435c89730689))) (q (q (w 0x82c24982130faa 0x6d43ed82ab02a6 0xa3c22880690fb2 0x26c49341b58052) (w 0x24421687d90417 0x119c36a82ab017e 0xa3c3e581b50f9e 0xa3c3e6802b0052)) (q (w 0x31940d740298052 0x53e5f285fd029e 0x1f3c034c45100d1 0x249c04d87cb145a) (w 0x1f320d7c2ab0f9a 0x1f2c36a80bf0122 0x6be0d787d90056 0x6d64088b431085)))))))) (q (q (q (q (q (q (q (w 0x200a109c81f1092 0x41a13dc42d0032 0x41e0118227135a 0xa361798a730301) (w 0xa662f085f51821 0x802163c2df0709 0x52407342018452 0xc5c163898d0453)) (q (w 0x53a163c2ab115a 0xd020a7c2f30556 0xb40a7434d995e 0x1dc5e689e4829f) (w 0x11040658264870b 0x7c429840cb8896 0x19b42f082c90596 0xfb405880650126))) (q (q (w 0xc0c5158aeb043e 0x8c12a88571332 0x256c3ce40938056 0x405843d98fca) (w 0xc0c049821f07da 0xf6412a88571332 0xfb601580230e3e 0xfb21f8c39906e2)) (q (w 0x2f0a203c3710702 0x186a228cb2d0126 0x5d45c0445595e2 0x12fe155806d04c6) (w 0xffc603854108a1 0x1482259c4b307ee 0x46c4dc831f16ea 0x39c1b682d10966)))) (q (q (q (w 0x2fc2f18149019e 0x10ec03681570896 0x46c4dc822c819f 0x39c16884b28877) (w 0x4e41a244b382ae 0x2fc067843b0966 0x33e036816302ca 0x2dc43484070881)) (q (w 0x2f4a203c44b017e 0xdb429083450ac2 0xfb41b88441019a 0x178c22580bf08a2) (w 0xe045d4822c8877 0x101c07382d10876 0x58c0b2815700ae 0x142c5c48440845b))) (q (q (w 0x21b401244078702 0x22dc066836c804b 0xd02066c44b06fa 0x2fc4066802108aa) (w 0x178c20380250a42 0x3a409d40218896 0x8419080b710d2 0x59402c8057045a)) (q (w 0x16bc660402182c6 0xfb418f861b07b2 0xe041be82d10016 0x52406580e706e2) (w 0x9940b280cf0042 0xaac05f806d04c6 0x53c0d78029005a 0x2fc2010c4bf00ae))))) (q (q (q (q (w 0x333c41940599346 0x32e06985f500be 0x110424986090e5d 0x29842b985a1016e) (w 0x2b941cc83570d2e 0x107c06583810a1e 0x1df430f40cb8896 0x24c35d839d0b4e)) (q (w 0x203c14c863915c6 0x95416a80d30bea 0x17c12a80590702 0xbbc16a80bf0196) (w 0x845be82df05e2 0x860d78029029e 0x1fb44198a3b1091 0x14841f840599082))) (q (q (w 0x112c01680bf07aa 0x54c20e88870bc6 0x17e01481af0042 0x117412a82bf17ad) (w 0x207c3f788350d52 0x1aa2065cbef0f5a 0x124c06585f517de 0x221c02c805f0992)) (q (w 0x112c0d7802d083a 0x166010806902a6 0xb415581710105 0x17e03481530896) (w 0x166010805916fa 0x1f402c82df00bd 0xd3202cc2ab0042 0x142c1c28af11732)))) (q (q (q (w 0x39c3a388d305a2 0x1b41318a7302ea 0x1f40a9802d119a 0x17e1c08aa10556) (w 0x124c036890f1185 0x20e252800b0426 0x2a84155807d00be 0x8402c80690702)) (q (w 0x20e1c0808280bf 0x84c2fa8a2b0fd9 0x233426380ab08ca 0x2df416f841d0106) (w 0x6bc014805f05aa 0x2a84155807d00d2 0xa6010844b00b2 0x129c4668b890c21))) (q (q (w 0x8402c8aa10052 0x23ec02a8af08043 0x108c5be85bb125e 0x1d426584cf083a) (w 0x8405e812900e6 0x10745be8b4080b3 0x58c26584cf17aa 0x1bc409480590a16)) (q (w 0x824466806d017a 0x16601083810886 0xbcc4ae810d1681 0x59c58e805f81e2) (w 0x1b41c0850b02c6 0x141c0b1805e80d3 0x1b41c0850f15ca 0x335c0e2891c80bf)))))) (q (q (q (q (q (w 0x1e5a041c2d505e6 0x1f8205ec7db0182 0x18244ea824710ae 0x2f61da80bc8183) (w 0x30412388570fc5 0x178c05e80c18c12 0x2f40f18868817b 0x15cc02f85bb0106)) (q (w 0x164010806d00d2 0x20f2034c07300ea 0x280a039c21d09aa 0x8f42b984150762) (w 0x9a413380f10106 0x1d6199895d1796 0x2f6069842d19a1 0x1f2c3ef88851331))) (q (q (w 0x2f632f80bc8197 0x2f4066c1df01e1 0x1d404d80a717aa 0x16402f806d00d2) (w 0x30403940758042 0x49c3b940738bc6 0x4c408280cc817b 0x2f403982cd05a2)) (q (w 0x58c28585730106 0x1a41c080750e8e 0x8402c805f00da 0x1a628b860280bf) (w 0x17e1c0824900bd 0x1ce3ec86a71075 0x2aec2a5809f0239 0xe5c0398a2d02de)))) (q (q (q (w 0x2ed4608883b0f2a 0x17c43ec881d0f56 0x34c48e8bc719a2 0x2b9c0158023116a) (w 0x8403681571262 0x17c11989a500b2 0x134c02540598bba 0x14741cc404b906a)) (q (w 0x1ce5f6883480bf 0x179c2f484490a45 0x20e5f987ea80eb 0x2f61748acb17c9) (w 0x1a066c1730be1 0xac42940078046 0x3a60158630819f 0x18d2078c02b10c5))) (q (q (w 0xac313410d8056 0x8c0158064823b 0x8c015862880cb 0xac01183d68277) (w 0x8c01586408293 0x8c015884e829f 0x5ce011861c82e3 0x18820d7c0230c49)) (q (w 0xac05841c58046 0x8c50e40b18046 0x84e011870a83bf 0x289210ec02b0909) (w 0x188a116c02b0046 0xac51e423d8046 0x99e015868e8493 0x37e011802b01bd))))) (q (q (q (q (w 0xa6601580230de9 0x28ca15fc0230acd 0x264a177c02b0046 0x118a178c0230056) (w 0x2d32190c02b0046 0x2dca199c0230056 0x8c350434d8056 0xac296436d8056)) (q (w 0x8c56e43858046 0x8c01580da872f 0xac011858e81b7 0xac01186a487af) (w 0xfb60158af487b3 0x18ca1f8c02318c1 0xac2bf44078056 0x10760158660882b))) (q (q (w 0x2b521b5c02b06d5 0x1ea20fc0230056 0x217a03dc02b0046 0xd6221dc0230056) (w 0x14a1acc0230056 0x2a3a029c02b0046 0x4fa225c0230056 0xac0f4413f8046)) (q (w 0x8c01583b683d3 0xac01189f6876f 0x8c015830c88a3 0x8c0158b24861b) (w 0x8c01586c488ab 0x246015809088c7 0x121601580230a6d 0x1aaa0a1c02b0285)))) (q (q (q (w 0x8c4ce402b8056 0x13ac0fe841c8047 0x3a2259c36510fe 0x26641b544bf82e6) (w 0x53a1b5c45d08b6 0x21bc45344c1835e 0x132e50587c0898f 0x20e2274c0830bc1)) (q (w 0x3f410e44f58d9e 0x13d2283c1fb09f7 0x2cc43f044f5810a 0x2d4c00545218f6e) (w 0x2a7a295c9110b42 0x5fc3a5452d8292 0xcbe196832e8a63 0x150229bc64902e1))) (q (q (w 0x14dc1d745418b52 0x5540de87568a6f 0x55619b829d0976 0x63a0dec68d0c01) (w 0x9920c7c14f0cce 0x13a217dc10f05f6 0x8cc41844e989a6 0x43c5e788ad09d2)) (q (w 0x1f042ff8417020a 0x46c1178abe8467 0x1f04309861518f6 0x222441c422f918e) (w 0xc5c18e80831062 0x17f44e18be4882f 0x8cc20b822e89d3 0x31fc30a422f8bfe))))))) (q (q (q (q (q (q (w 0x8bc56688e316da 0x20644d48814845f 0x1edc1ba8b290467 0x112446543758aca) (w 0xdd63db83750fe6 0x1edc15889d90f35 0xdd440e85e3008a 0xcdc2d6884c882f)) (q (w 0x105c2498375103a 0x4644b344178f6e 0x1fcc20b820d0afa 0x114158881513b2) (w 0x1edc1ba881d0bc6 0x204a08cc7b70dba 0x1edc158811913e6 0x18b40a741199006))) (q (q (w 0xe1c0bd42b18022 0xe2440c851b12e2 0x34c43a820d103a 0x19343f9417b8232) (w 0x5ee08c80d302f6 0x145415b82170bd9 0x46440e817b102a 0x85e4bd87f282f7)) (q (w 0x179c32f851f102e 0x200c08c8465056e 0x1160bd85e3008a 0x179a08cc449111d) (w 0xae414e84b502aa 0x144c40a417b8f6e 0x24541c485eb0fe6 0x207410688190a92)))) (q (q (q (w 0x1edc650886686eb 0x288c3f9881506ca 0x27c41518375119e 0x20520bdc4b502f6) (w 0xcea1bac7f3149e 0xae43db86ed08a6 0xdd20bdc17b008a 0x5ec40c838912ea)) (q (w 0x83440e84b501a6 0xcdc25a850882f7 0x2d940858be48677 0xcdc15682f30a02) (w 0x5ec19d87b68217 0x5c219dc80302f7 0x2b843db43758b02 0xc4448d8ba4882f))) (q (q (w 0x2a229c2a311ce 0x176420d84210646 0xcec20b88128647 0x31220bc00d0677) (w 0x16dc40940c5855a 0x154419d88750a03 0x2b9a284c4171032 0x20743db88750216)) (q (w 0x11419d84170a12 0xcee06988fc808b 0x1044be4417903a 0x35a28dc07d0a13) (w 0x158e1b2844712b2 0x146c01087f30082 0xaac022881b1006 0x151415d451b82a6))))) (q (q (q (q (w 0x10e42be87068577 0x15444124565947e 0x15d623283dc8acf 0x5c2007c103001d) (w 0x2ba440741038c8a 0x163e43a857f81a6 0x1d20d4c1630351 0x144c28c851f0546)) (q (w 0xab403a45978b1e 0x1f645de883a80eb 0x147c3d588410b2e 0x14641a985131066) (w 0x8c466645198b1e 0x112428c85e48463 0x52411245198b1e 0x23543e1422587c6))) (q (q (w 0x165e11e81708b1f 0x15fa2d1c6d3101d 0x1f0a222c58f088a 0x233c28c84450212) (w 0x2ef43dd4445888a 0x1ebc50f844f11aa 0x1e6228cc44f11aa 0x146422785e50a3e)) (q (w 0x23ec3de844f11aa 0x20da28cc44f11aa 0x1eec10685191912 0x179428f88d511f6) (w 0xcdc50f844f10ea 0x113e222844f111e 0xeac1d381cd097d 0x1784299853504b6)))) (q (q (q (w 0xcdc47d8cb4839b 0x113e222844f15c2 0x1d6a25fc2e508a5 0x4da28cc04508de) (w 0x335414488e707fe 0x1a6a09bc0670546 0x233c28c457f87e2 0x169644687b88b1f)) (q (w 0x144c2c7851f00e9 0x1d63dc85190b4a 0x233c2f7810916b1 0x277c1954519949e) (w 0x69c0b3853c8b1f 0x2adc2e983eb07de 0xf742a188bb0b2a 0x1f220b3c50d0be2))) (q (q (w 0x59c2c743eb92ea 0x1d4022851908f2 0xfbe4ba858482cf 0x17c41d285430a71) (w 0x15cc23c83ef08b6 0x83403a84970c12 0x59e28c804502ce 0x38604780ed01c1)) (q (w 0x2a2076c5ef16b1 0x2a60768167149e 0x1d4106849702f5 0x83415282a713da) (w 0x23e2076c1670152 0x42608485490a46 0x504074855d1149 0x10240a486f30ef2)))))) (q (q (q (q (q (w 0xc14183897f0972 0x2c1456f874f0c1a 0x42443b89d90772 0xa740768045092e) (w 0x8342f784790152 0x2a054c16700ea 0x16e422940ed8336 0x59a084c3b9008a)) (q (w 0x25cc56041418296 0x4f456481410352 0x22ec15184790972 0x22442868045092e) (w 0x1d410680a902ce 0x2a406e81088153 0x36c00340a982ce 0x36e21f811a800f))) (q (q (w 0x277c3df88cf148d 0x426022807508f2 0x75a006c00d0151 0x2a6194886d0236) (w 0x4e00b80130861 0x50602289df00e9 0x3403a832b0089 0x3608486e10282)) (q (w 0x34643887516b1 0x233c0068a1f0bde 0x1294610407582fa 0x32084c00b0836) (w 0xa1a006c07515c2 0x944629407588fa 0x106c44e8c028283 0x28420a5c2970842)))) (q (q (q (w 0x11b422d4167856a 0x194339417b874e 0x95403c84628337 0x1e2c3f082910606) (w 0xb7c188834483af 0x2932143c1530536 0x54c040429d8526 0x1dbc4254081888e)) (q (w 0x2df4453812b02a2 0xa8e20d842118aa 0x2f5408281650409 0x2f61748be5017a) (w 0x17d40ef83bf0699 0x77e4d684b70be2 0x1f3c382824712fd 0x1f6419b87d5089e))) (q (q (w 0x1f243ed87cb001a 0x343e542058a3e 0x22941a98c62854b 0x179c28f82050f92) (w 0x1f6419b87d1056e 0x81645e87cb001a 0xa9619b82a50fb1 0x1f243ed82470741)) (q (w 0x1f3c3e68a4f1646 0x1f543e5800d089e 0x22343d74247854a 0xcdc12382050a46) (w 0x8163e5800d0fb2 0x81422488d50f5d 0x16c42d9846a840b 0x9740e6424783aa))))) (q (q (q (q (w 0x4ac2d041cd8bc2 0x9441a188a7166a 0x41e4df81068257 0xa964df8a530619) (w 0x9ac04e82ab0f15 0x135c3db841d05e2 0x7ec07d809b09b2 0xd9452b86b105aa)) (q (w 0x5ac37183610be6 0x27421742a78aa2 0x9542f084e7072e 0x2a2c02180e907da) (w 0x9b437180210f16 0x11440d82a70fe6 0xb6a15bc7b703f6 0x4740ae867b07e2))) (q (q (w 0x139c24185e101d2 0x26c217842d06be 0x5ac371829b04d6 0x8402181fb05aa) (w 0x11440d82a70fe6 0x139c01185e08087 0x137c0d7411d86be 0x10e02188028537)) (q (w 0x82182c0f907d9 0x95c13b4329922e 0x944628432b8c8e 0x134c2c58450869b) (w 0x89462384508743 0x207c043858b137e 0x1f34357812d102a 0x1fcc016878b0522)))) (q (q (q (w 0x17d421584e506ca 0x17bc06987b70dc6 0x200c40d8b51102e 0x156c2ae8813008a) (w 0x34c2f885511032 0xb43c5412d8bde 0xfbe022881b0522 0xfc40ab8ae5061d)) (q (w 0x1b8c3f08a8d01d2 0x157420b88190f16 0x13941af855b0476 0x10ac1b287f30be2) (w 0xa2c2f780d31026 0xa4c14787cd1006 0x4b4022881b0f42 0x1e2c3e68aff0f6e))) (q (q (w 0x4b43d08293051e 0x4b614580451036 0xa3c3c582870f99 0x11440d87a10526) (w 0x1fcc453823282af 0xb40a982df162e 0x8ce3db812d02ae 0xa9e2a882a714a1)) (q (w 0x54c16f88a71032 0x8cc3e683ef0fe6 0x8ce3db812d02ae 0x17cc24181fb07d9) (w 0x30fc2a888fd118a 0x248440c430f89a6 0xc4458b8815061e 0x1e2c14887cd05be))))))))) (q (q (q (q (q (q (q (q (w 0x11440d86e30466 0x4b40ab82bd0516 0xa2c07741578f6e 0x245c3f940ef8f16) (w 0x15442f9804314a2 0x1e2c077851b1032 0x1fca021c12d0f6e 0xc6c0388a5100d2)) (q (w 0x205431c89c7083a 0x12042418a890056 0x1b8c2df855111fa 0x15cc0c340698f42) (w 0xd84015881481df 0x17643f985110a86 0x1b8c07789d10bb6 0x55c3f087b70516))) (q (q (w 0x207c3d08251025a 0x20640a58c750057 0x206c021829300d2 0x1f8409687b7008a) (w 0x52420a404382ae 0xa9c3f940699532 0xa443c587b70042 0x11440d80430f9a)) (q (w 0x10841e3802a82af 0x1a0c12888a716fa 0x1e840a981571032 0x1f34148828f0f16) (w 0xa2c022881b0086 0xae401812d0f6e 0xd0453781291869 0x34a021c297113a)))) (q (q (q (w 0x2f3a094c5ef122e 0x200c094842d0136 0x34a094c12912f2 0x4a402085ef12fa) (w 0x4a43f9880312ea 0x20542a1887c8253 0x227440b86ef07f2 0xa045d38b37087a)) (q (w 0x1b0c0b58165050a 0x4b6036829710ce 0x206c0eb825515d5 0x4b20abc7e1008a) (w 0x61e022881b0652 0x25ac18583e107b1 0x75e40b854714ce 0x220447b820f10c9))) (q (q (w 0x8ce40e820f91f6 0xa9e40e82f91031 0xeb41108649057d 0x25ac1f183bb069e) (w 0x253413c853514ce 0x151426a857700d6 0x207447d8817054e 0x2ef402c881480d7)) (q (w 0x1f3416282a90f42 0x200c10b80451036 0x207c47b88811146 0x8cc25d82a700d6) (w 0x207447d82f3102e 0xd7c12d83f080d7 0x87407489bb07da 0x250407e81fb078a))))) (q (q (q (q (w 0x27e44a684d5166e 0xadc27d42178dc6 0x23f42f983c503f6 0x231426985510dc6) (w 0xdbc2c987cd102a 0x1ac25a8217102e 0x85c1c4881e842f 0xf6c64a421d80d6)) (q (w 0x3004454880300d2 0xa5c37182fd060e 0x2a6425a84628467 0x1ac10e88150466) (w 0x3062153c217103e 0xd461642b79736 0x271c20287a10f16 0xa9c0c387f3056e))) (q (q (w 0x8cc305860d0ae6 0x207c015821d102a 0x1f82119c06b042e 0x75a119c2330376) (w 0x1f3412f84b509fe 0x85c40f806b0466 0xef41f641d785be 0x2fe42e180fd03ee)) (q (w 0xacc2a389f9127e 0xa9e2df86e3102e 0x200a0ebc1d70fc1 0x954464821f00d2) (w 0x207c01586e30606 0x8cc3e6806b042e 0xace12f846280d3 0xaca057c0af09c5)))) (q (q (q (w 0x1f3403481d705fa 0x12d410b881f0466 0xacc09084e28567 0xc4c18a860d0016) (w 0x1f8415381d705fa 0x205411987cd00d2 0xac10b881f043a 0x54431e406980d6)) (q (w 0x1e8412888a70646 0x15cc05788150312 0x1f8416f827d0c16 0x1dc090802b1456) (w 0x124c20d8c210f16 0x1a440c830b0c1a 0x1ac428340af80d6 0x2cdc1e2895503af))) (q (q (w 0x29843f9823b07ba 0x1b8c40b8b0d102a 0x85e3058573096a 0x2c18981e11849) (w 0x1f840bf8217015e 0x87c515827d0bbe 0x182c2b981130056 0x2064185860d0242)) (q (w 0x1002057c06b00d2 0x2c40b83b106fa 0x5440a68a2f00b6 0x110c53084cf102a) (w 0x92c1278423198a 0x1a440c82510f42 0x8762ad80f0842f 0x5bc232865d0be2)))))) (q (q (q (q (q (w 0x4f407984cd028a 0x118c13a80c71716 0x277401a829d030a 0x12d43718c210f16) (w 0x206c035802b015e 0x9443d0823f008a 0x92c66282170fe6 0xb3a079c0691032)) (q (w 0x3440ab80e5062a 0x2c5be805b029a 0xac25a841b0842 0x104125824f00d6) (w 0x1a440c8251042e 0x10844c840d181e6 0x39616a8b7d0be6 0x1e84079c1f713b9))) (q (q (w 0x143c28883ed0fe6 0x21f427888150782 0x3f4022881b0dc6 0x2b45fe8098828b) (w 0x135c32a817301c6 0xf1433c85df09b2 0x5ac0fd83ed05b6 0x26607e86e3028a)) (q (w 0x38e40a8a2f102d 0x150c2f880990be5 0xaf43c585db0bb2 0x12d4072865b02ae) (w 0x1ac01580691032 0x3ce0fd80f28133 0x17cc1e080fd07da 0x2ac22041458be2)))) (q (q (q (w 0x4f426284c3018e 0x5142a183231826 0xd4205839106e2 0x1fcc01f82a30f42) (w 0xaf404c84030846 0x39432d878b02ae 0x206c25a86e301a2 0x2064035802b008a)) (q (w 0xf6204cc0af00d2 0x38a063c0351526 0x317a068c59b0b42 0x1fcc21180d1029a) (w 0x124c05784b5018e 0x15cc30583090c12 0x2be03488190132 0xd12063c2a901dd))) (q (q (w 0x2bc0a6878b0556 0xbf406387a101a2 0x1ac03488190c16 0x15cc42b87e105be) (w 0xaa41a140998132 0x7f427740af84a2 0x1a741cb80f10d62 0xe3c04e80d18d36)) (q (w 0xd941b0842f01f6 0x4a43c587a10dc6 0x61c3f940e39006 0x1f3403484b501c6) (w 0x205a071c06b0132 0xbf40a88b0d0c7a 0x144405788a7102a 0x31c2ec85db01ca))))) (q (q (q (q (w 0x1f340a580e304a2 0x1a440c806b0132 0x2640d8881e8133 0x2cda063c0691032) (w 0x8ec1ee895503ae 0x38e4af86e3102e 0x1ac25a84d3018e 0x26440f804d0fe6)) (q (w 0x2052026c0691032 0x26440f804d048e 0xc7c1258bf6809b 0x10840058b7d0c32) (w 0x135407140c78836 0x12d42ed850f0fe6 0x164c40b859d00d6 0x26440f84ad018e))) (q (q (w 0x332071c0691032 0x2f8c19c84cd08ca 0x31c071824b0956 0x1ac2c9859d095a) (w 0x1a440c8099103e 0xc5c50387e0818f 0x2efc40b40e385fa 0x129c30b8bf50ae6)) (q (w 0x31c40a818901c6 0x31d43e6804d0f42 0x1ac0158099103e 0x1daa026c0691032) (w 0x11944ba40698626 0x13602687b680d7 0x28ac03c80ad019d 0x26646881bc80f3)))) (q (q (q (w 0xb4a063c3ff0015 0x1c2007c2e7001e 0x112c1eb407182d6 0x266424e849b15d6) (w 0xac02688130dc6 0x1142015c2550606 0x154428040cf94e2 0x27f4546845081c7)) (q (w 0x33a072c7e114e2 0x127424d80ef951a 0x13440986e30c1a 0x1b40f183f8828b) (w 0x6161c186ee82af 0x182c30688170aca 0xbf45d385bf14ce 0x207c0268c3b113a))) (q (q (w 0x28520c3c2970e96 0x51440e418985e6 0x2e9c0c288150312 0x1f840c38819113a) (w 0x30ec17e82970512 0x5163e6874b103e 0x20540c2c3831831 0x15cc0a28817161a)) (q (w 0x30ec44e82fd0c16 0x5163e6874b103e 0x23b417e8b0d103d 0x46a0d8c0b9080a) (w 0x207c2b98c79187a 0x1340d8873f177e 0x5fc4308819052e 0x6c640a87cd028a))))))) (q (q (q (q (q (q (w 0x68c25d848d02f1 0x1343e68145033a 0x75e35183dc828b 0x29ba10bc04d103a) (w 0x101445483410176 0x5140384233852e 0x1f340d882170976 0x34c2f840718a52)) (q (w 0x13440e8547028b 0x6c42948ae68363 0x26d20d8c04d1032 0xbcc26340bd817a) (w 0x2f435387e0842f 0x2f6038804d0a52 0x46a012cb210049 0x215a012c0251372))) (q (q (w 0x7ec07483ed070a 0xf744aa8b3708fe 0x27fc03a85290dc6 0x9440f804d1026) (w 0x2f440e81b100e2 0xa6415487a080e3 0x134c0b58abb04d6 0x1fcc02c881510fa)) (q (w 0x1f341b3835f06ca 0x43c2a18bad0856 0x2f94232888101d6 0x11440d88f71006) (w 0x9ea02cc04d05e6 0x13b42a1870308ca 0x134c060890102d6 0x15f4026881305e6)))) (q (q (q (w 0x206402c881f102a 0xaa403888170312 0x1e8203ac6e50136 0x20542be80751306) (w 0x1c440b81891032 0x1d63e68059103e 0x49c29080690fc1 0xe0446987470b6a)) (q (w 0x26c3f9895d16ee 0x1b4215842d06ca 0x1e84147881f1006 0x205c02c87cd00ea) (w 0x1194022881b00e2 0x3063498126817b 0x78c189806907ca 0x165a087c2f3123e))) (q (q (w 0x28ac57685e1015a 0x1f8454c825513fa 0xa343c5806d021e 0x1b8c3d0828f017a) (w 0x13440980451036 0x1d43e68059103e 0x1c440b81891032 0xaa438b8900808b)) (q (w 0x1160df804480b3 0x11425d802f030d 0x1c440b81891032 0x1b8c0dd80e4805f) (w 0x205402688130e9e 0x4fa022c02f103a 0x124c08d821501a6 0x136c5468a8918f2))))) (q (q (q (q (w 0x6ec05d878b0fc2 0x28418e88ed080a 0x204c3718045103e 0x9b40388817009a) (w 0xcea022c02f103a 0x4b203ac81d009a 0x1c440b86af0252 0x116022802f103a)) (q (w 0xbc02280751031 0x1d60178074808b 0xc60d380310a15 0x6c29d81e316f6) (w 0x150c0a2401b8b2a 0x1d440c804d0036 0x207c279802b0fc2 0x1143e6802f103a))) (q (q (w 0x1d8a00dc071102e 0x6c56680891706 0x205c03a88190b2a 0xd9433f401b80e2) (w 0x1b8c077402b8866 0xbc40e804d1026 0x13fa03ac01b102a 0xb7c038881700d2)) (q (w 0x99415481788113 0x2512050c2df04d2 0x2240ab88030a86 0x1d43f08071102e) (w 0x27fc00d88150e9e 0x1143e6804d1026 0x9440f802f103a 0x206402680e28037)))) (q (q (q (w 0x6e017881d0036 0x12407c80f50055 0x7fc33c869b05b6 0xbe18488de8057) (w 0x10aa022c2230619 0x13741bb40498492 0x49a026c4f909fa 0x1c617e8069141a)) (q (w 0x22a03ac31109fd 0x2260ce8127113a 0x22e10981430979 0x1eda02ec05d0a75) (w 0x12bc45b401b8036 0x2f6202832f0172 0x95404980010161 0x2cf408640019192))) (q (q (w 0xa143618b2a8127 0x38e10688468163 0x722072c3b90fd5 0x11140068855119e) (w 0x3bc0dd816881df 0x3be09b84bf1602 0x15b450481051369 0x3d603689e903da)) (q (w 0xb4416681010261 0xb7c4828bd90e8e 0x3d4222800d00a2 0x19e2d3806681f3) (w 0x111400680f90f69 0x2144f540f581ea 0xc5c35640f981ea 0x3e457087b48203)))))) (q (q (q (q (q (w 0x1ed207cc101041a 0x13a207cc0f90dda 0xcdc22780f505ca 0x3e607c800d088a) (w 0x1114227848b1369 0x1ed2080c051001a 0x111400681c9018a 0x113c27440c581f2)) (q (w 0x3d406285ef05ca 0x32046618806818b 0x2a408089af040a 0x111400680f901de) (w 0x2a607a80c5066e 0x80a062c10303a1 0x36c49540ef82ca 0xee412a89aa81b7))) (q (q (w 0x144c22488d50152 0x46410240f5915e 0x2b9c3d980f581ea 0x111419b844f06a6) (w 0x3e607a87f1001a 0x83400d88bf11e9 0x113c19b87fb01f2 0x3d43f8800d088a)) (q (w 0x145408584e881f3 0x223417980f90fee 0x342228337089e 0x3d43d980f50fe2) (w 0x3d41c3817c81eb 0x6a080cae101f3 0x3d440588050b7a 0x55406541038202)))) (q (q (q (w 0x2a40818445111a 0x1112054c10101f2 0x2144048675109a 0x202c05480e306a6) (w 0x201407c80f50bc6 0x2a601280858202 0x2a4106888503bd 0x21419b84450d46)) (q (w 0x21608086df100a 0x208441188bd0215 0x2b7a054c10101f2 0x2a424b84670c6e) (w 0xab464284d309aa 0x3d41c382f3066e 0x34222820d0036 0x2b9a054c0f9010a))) (q (q (w 0x111419b80a906a6 0x40407c8085001a 0xe9c003400d8572 0x107a003c0970756) (w 0x216215842d013e 0x25e00d80d308b9 0x1b204fc11b19a9 0x1dc193800f03ba)) (q (w 0x67c036400f813e 0x1f62007c09f001e 0x118204fc833199e 0x2ec48540a9875e) (w 0x34e00685248197 0x20c207ac00d0a4d 0x343e040f9801a 0x40e006880c8203))))) (q (q (q (q (w 0x2112085c00d0ff9 0x3441f410f801a 0x49e00687d68233 0x209a094c00d1071) (w 0x343d4412d801a 0x4de0068ba28263 0x19420a1c00d0e35 0x340254145801a)) (q (w 0x20e00680828097 0x132a0aac00d045d 0xa5c06e400d801a 0x319c42041578502) (w 0x5a628e8b5882cb 0x15ba0bccc2b01c9 0xaa4486417d90b6 0x67650b844c830f))) (q (q (w 0x24da0cfc2971869 0x5420e41a78632 0x6c600b841e802b 0x2e120ddc32f16d5) (w 0x15c38941118222 0xe237800283a3 0x60a095c2a90255 0xf442124005800a)) (q (w 0x4ae288812a8307 0x9120eec2970961 0x8dc20241ed8d7a 0x68c5e842038ea6) (w 0x2d2c5a38670840b 0x26aa106c317169e 0x834109c67115ae 0x85418e8212842b)))) (q (q (q (w 0x44c05581ba8427 0x6bc07b814f024a 0x9740e682c3039e 0x1c57e845d0f62) (w 0x5840f783a90756 0x14d446d84ed0396 0x177c368801b0a8a 0xffc2b9849304da)) (q (w 0x1e495831d0c26 0x1e00389b30f79 0x185411a8133018d 0x2bec17282cf0c26) (w 0x84c003820d1696 0x1c4ef87c2800f 0x11bc3da40c78036 0x6c00387c3127e))) (q (q (w 0x943df84910f7a 0x4bc341800c800f 0x1ee406387be824b 0x31e2003c025000e) (w 0x30ea063c5a70236 0x1c06381a5065a 0xc7445c8bc6818f 0x22e45734133818e)) (q (w 0xf9c0998007018e 0x46c49540c7863a 0x58604e81b08267 0xcb463982391875) (w 0x1782099c0070266 0x11ec56d40838106 0x150c4408100834b 0x125c00d4137826e)))))))) (q (q (q (q (q (q (w 0x73651781268377 0x3be1688c5b01dd 0x3120e7c49703bd 0x72c57b40c58442) (w 0x62e0c5827e841b 0x84e5be84211841 0xa0a10ac85d07e1 0x59a111cc01192a)) (q (w 0x59e2b4885b0d1a 0x6a117c8a309a1 0x2c6404c42358642 0x121c2108bcd1742) (w 0x1a3417b82e510b6 0x125c23481068133 0x7b211bc01b020f 0x17240fc8a910336))) (q (q (w 0x66e24e849b0c0e 0x15542a985830115 0xd0411f85cb0b92 0x23fc09e80f7022e) (w 0xbf4206819b12fe 0x97c0fb84068117 0x3de2f981f30b8a 0x1f0c2e5823f0d65)) (q (w 0x8446294117881a 0x111c3dc413d849a 0x7dc2f94117822e 0x23f423f847d080e) (w 0x10344b385cb0b06 0x136465f84f08337 0x7b44af83630cde 0x13220f6c1f7080e)))) (q (q (q (w 0xfb44cc8493022e 0x1ee40a987c50da2 0xef420180fd08ca 0x7ec52887b4822f) (w 0x1b440cd828b022e 0x1f0c2f985f1035a 0x1ebc00387c50f7e 0x7b42e58543001a)) (q (w 0x6b42f885f301fa 0x160c3e186d10a86 0x1efc00680070f8a 0x120c07b41178f66) (w 0x1f0c08b88fd0f6a 0x1f143df8543035a 0x1ebc368800d000e 0x7441e9805a81ef))) (q (q (w 0x4f422388a3045e 0x45e07b800d02a6 0x18ac3da8011081d 0x10344ff860d08aa) (w 0x259c534804f0116 0x1efc3d980f70a86 0x1c3e281170f72 0x6b43d786d1017e)) (q (w 0x1eea027c28b001a 0x1c3e283210412 0x1ed447d87b90036 0x1eea07bc04f001a) (w 0x299c137820911d2 0x343d780070f8a 0x13c3df80f70f7a 0x3dc1048b5881ef))))) (q (q (q (q (w 0x13e0068007009e 0x59a07bc12f0201 0x25143da411784a2 0x7ec00a412f8a86) (w 0x4f627584f109b2 0x13c08b812f0f85 0x3142097c00d01ee 0x1f0c09787b913b6)) (q (w 0x150c0278251022e 0x13e07b800d0516 0x1f0c097c6db0035 0x3dc09281530132) (w 0x1ee204cc7b5000e 0x4963da809915a2 0xc0c0b3c1bb0c19 0xb940e8c7b10337))) (q (q (w 0x2643dc81250f86 0x2663d780070f8a 0x1c3e288ef03a1 0x4961288c510f72) (w 0x1ee40928ad10f85 0xa2c128809918a2 0x1ed400687af01ee 0x4be09787b48133)) (q (w 0x3428b889f0f65 0x29fc137804c83a3 0x7443dd8a6b0c16 0x18b434586730022) (w 0x2bb44ff814f00ca 0x97c07b80bf035a 0x1efc00680070f8a 0x743d8404d8f5e)))) (q (q (q (w 0x76305885705fa 0x740e8c8fb14d1 0xa2c02687b902a6 0x1f1404c87b501ee) (w 0x1ebc09787c3000e 0x26400381d083db 0x54c00e812f0f86 0x1c3e280f70516)) (q (w 0x763d7812f0f86 0x743dc89d50035 0x267a097c0070f8a 0x8240e8c50306e2) (w 0x1ee4097857314d6 0x1c3e281ed003a 0x2643df87b5001a 0x157423f8450803b))) (q (q (w 0x2662f985f513fe 0x3a4097c2d90055 0x1d3c4ff855d0292 0x74c23c8945010e) (w 0x1b443da81250f86 0x94462887b90b7e 0x7416a828b01ee 0x343d780070f8a)) (q (w 0x29ac4fd41ed8f76 0x1f143dd81ed0f7e 0x228a0f6c7af000e 0x7de6298601049a) (w 0x7416a828b0249 0x49600687af01ee 0xe4c1c880631505 0x18bc33180110486)))))) (q (q (q (q (w 0x19e433e867b0d0e 0x215c0fc85c905ba 0x15cc02681d080c7 0x6b43d9840d00c6) (w 0x17bc0f684f3017e 0x4943df80070f8a 0xb540fb87b90f6a 0x3407b804f003a)) (q (w 0x340f682090f5e 0x13e54d801a809b 0x1343e187bf0aa2 0x3dc145834d0f6a) (w 0x3600e82d5001a 0x1f0c07b80bf046d 0x1ee400387c5009a 0xdd4304400d801a))) (q (q (w 0xdd200ec25f13fe 0xafc305404d8b06 0x1412031c25f0c12 0x3408040f782ee) (w 0x4964ba810a801b 0xfa0bbc5a11181 0x7060e081c30a3a 0xeca0e1ca2d1051)) (q (w 0x15e439887b00ae 0xb8c1fb8acb0999 0x21cc43d81e301fe 0x25d408140ff8836) (w 0x229408541d18216 0x12640b841e38206 0x7641fe8cb083db 0x7de1fa854083b3)))) (q (q (q (w 0x21e200ac15d0029 0x323c39540c5818a 0x10dc3e941f98f7a 0x312108c7c90faa) (w 0x299c2bb83e10246 0x11c456d40c592d6 0x95c1e284b2845f 0x6b407a42378bbe)) (q (w 0x9dc2f08907164e 0x228c0ec806c8473 0x57406241d985d2 0x14b2062c9691376) (w 0x170c4a683e306ce 0x85610a80e8847f 0x90e3f489510fa9 0x2332122c3811831))) (q (q (w 0x3312124c245105a 0x92612282490b56 0xf5a022c1230089 0x331461c424d95d6) (w 0x13ac07581b084cb 0x17f2137c54310b6 0x289c3dc427585d2 0x2b6413c427b8f7a)) (q (w 0x237407a427d929a 0x25bc52f8505087a 0x13b213fc06d0346 0x28e4208428182de) (w 0x26fc112428388ce 0x225896e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,0x3f81bc07c03b01c00dc03c018),(1,0xa501f40d405b02a813002a013),(2,0x1460338120052023),(3,2089140),(4,0x7e83ac1c20b5),(5,13825851550),(6,12215287865),(7,17114292407),(8,0x8400a0030009),(9,6174711813),(10,0x9803301600a004a01c),(12,0x1780bb03f81840b805b),(13,90),(14,0x31007f03881840bc037),(15,1810629),(16,0xc905b02d4132079),(17,0x18d02100dc066004),(18,2089201),(19,0xf10708370192099),(20,0x1fc0c905b02d4132079),(21,0xc201c00da06102e015407a03a),(22,0x6482d4152099),(23,69825901027375),(24,0x1dc0e705b02b81500a2),(27,0x2a00600288138098048),(28,0x840120050009),(29,7181099043),(30,11275534473),(31,13423018121),(32,13423149193),(33,0x38019c0bc05b82d4160098),(34,0xbe04e01f80e806c027),(35,0x7e83c41d6078),(36,0x31206102a8110058004),(37,0x1fc0f007303800fc06c),(38,0x18803f81c40de01e),(39,8389492821),(40,12550742100),(41,0x18803881b80d804901d80e006e019),(42,16913244333),(43,0x1e20ee07583381760a3),(44,12550840489),(45,13691617436),(46,0x7703b01d60bb),(47,0x3c41b00d006483181880a9),(48,0xe807382dc16a0a9),(49,0x31007f03881b80a2037),(50,0xca813805c01e),(51,0x7f83ac1ce0bb),(52,13825990843),(53,14831755337),(54,162),(55,0x3c41ce0b805a82a414c0a3),(56,0x3ac1ce0bf05d80e006e032),(57,0x1fc0e605d02d80cc05e),(58,0x7582f01760b7),(60,0x1fc0ce04e02100ec070037019009c032004),(61,0x1f80de06a033013805c01e),(62,0xf10708324170099),(63,0xf1070834415c09e),(64,0x7f83841b8099),(65,0x5d02d80f0062),(66,0x1700aa02c0110064024004),(67,8523669551),(68,0x75839c16e0a9),(69,0x1780b803f81c40c204901f80a0030004),(70,0xe105f02f0152099),(72,0x7d02d8154030004),(73,0x13005801c00c0054024004),(74,0x700330100064028013),(75,0x7e03800bc01a),(76,0x3f81f40ce06102700f006e004),(79,0xfc07302d80f803b),(80,0xbb05a82b0144094),(81,0x4500a80380100070032008),(83,10470228117),(84,0xa501a80b805b027013008401a),(87,0xf105f02f016a0a9),(88,0x3981700b705a82a0130096),(89,0xfd07883841920a9),(90,0x1ce0ce05f02e016e099),(94,0xff06482dc16a099),(96,0x3ac1ce0cf05b02b81500a5),(97,0x3c41d60e106f82f01760af),(98,0xfe07103601ac07402c),(99,0x7f839c16e06d),(100,0x1600a003f81f40dc06c),(101,0xe705c02dc14609f),(102,0x75039c0fa05c),(103,0x3f81f40ce04e01d8078038004),(104,0xa881540980490220070024004),(105,0x7483981900a8),(109,17114652855),(110,0x7f038016803b),(111,0x5e02d815409404201d80b0044004),(112,0x11a01d0078036015),(113,17046683768),(114,12483231802),(116,0x18402600b0038004),(118,0x3a01ce0ce05c02a413c088),(119,0xea05e02ec14a09a),(120,0x18902600b0038004),(121,0xf204901e80b4052019),(122,0x7803a41900a8),(123,0x7703a01ce0a9),(124,15436021862),(125,5704810525),(127,0x3c41dc0eb070833c1760a3),(128,1474680),(129,983124),(131,0x7f03e81840b6018),(132,0xf107082b813c099),(133,13422755912),(134,0x18c02600b0038004),(135,16912449656),(136,0x6e82f817609d),(138,0x3801b80c804201f),(139,0xfd07883b4152099),(140,16107110512),(141,17114587310),(142,0x31a05502280dc04a004),(143,0x3f01c007c032008),(146,0x6401e00b8055),(147,12214796342),(148,15704457322),(149,0x1e20ec07382f016a0a9),(150,15033368672),(151,0x18403e81c00da06102e015407a01d),(152,11275272232),(153,2089143),(154,17114734775),(155,15704457325),(157,0xcc813805c01e),(158,0xd804c02200f405001c),(159,0x7103081780b802e0160070032004),(160,0xf107082f0152099),(161,13422755909),(162,15704457315),(164,0xc2813805c01e),(165,0xf1070834416e0b5),(167,0xc6013805c01e),(170,0xff07e83c0178078),(171,0x1fc0e005f02dc14c03b),(172,12282306713),(175,6912786467),(176,0x15408a02c0110070032015),(178,0x1f80f007301fc0f805e),(179,8523620414),(180,0x3f81f80e907303241680a9),(184,0xc4013805c01e),(185,0x1850210088024004),(187,0x7883a01ce09e),(188,0xba05b02a0074039),(189,0x6b02f016c0aa04d),(190,0xf1076837414a09c),(192,0xfd075837017809c),(193,0x1e20dd06682c00fe03e),(194,0x77039c19e0b7),(195,0xcc05a82a4138094),(196,0x7e83c41d60b5),(197,0xfe06701d80dc046016),(198,62129319632943),(199,0x13806c02e014009c04401e),(200,0x24c06601700a004e022),(201,0xf107603841920a9),(202,0x5f02e016e0a9),(205,69825498406967),(206,0x76837417c0b8),(207,0x6702dc16a096),(208,0xfe071030816c0aa049),(210,53332018438169),(211,12282355881),(212,0xe605702a014e0a5),(213,0xff07082dc150099),(215,0x18d0210088024004),(216,0xaa0450160088038012),(217,0x7e83c41d60bb),(218,0xfe07801f80fa05b),(219,0xf1070832413205f),(221,8523620447),(222,0x7e83b01b80cc),(223,16980025513),(224,0x3c41700b00548298148098),(225,0x1f80e003e016c0aa014),(226,0x1890210088024004),(227,0x7683801ba09c),(228,0xfe07e03c01cc054),(230,0x16c07f03c01ac0ce029),(231,0xfe07d03081700b6004),(232,13422755932),(233,8389451853),(234,17114710241),(235,15705309309),(236,0x1fa0e106e82ec16a09c),(237,0xfd07582f81760ad),(238,0x1fe0e105f02dc16a0b1),(239,0xfe07d03081780b8004),(241,0x6401e00d8067),(244,0x18403881b4038004),(246,0x31006102f816c09c02e),(249,68727060734029),(251,0x1d60e706782dc1540a3),(252,0x7803a8168044),(256,0x7802c41560a8),(257,0x5b82d415e099),(258,0xe807382e016e0a3),(259,0xf005882b81500a5),(260,15503794345),(261,0x7e82e016a015),(262,0x5f02ec16a02b),(263,0x7e838416a0a5),(264,0xf0075032016c036),(265,0x1e20e106f02f416a099),(266,0x18809804201d80b0038004),(267,0x7e83c416a0a9),(268,0x7103081700b604f),(269,68725181472797),(270,0x31207d03680b0038004),(271,0x7f01c00dc06401f),(273,0xe706702f81700b7),(274,0x3f81c00c205e02e013009002e),(275,8523595823),(276,88521156288665),(278,0x3f813809803f01d80b0038004),(279,50033483554841),(280,0x5b02ac1500a7),(281,0x1c00be05e02dc16a0b0),(282,69825901371477),(283,0x2e815409203701980a0038004),(284,0x24c0f0077039c19003e01c00dc06402e),(285,15704498285),(286,0xc4818c024004),(287,0xfe07103701b00d606002a812005c01e),(289,0xf005d02d80e0062),(290,0x77039c1920b7),(291,17114652897),(292,0xeb07383841920b7),(294,0x7f03801a80cc03e01c00dc06401e),(297,0x3c01c20de06c03381900a0),(303,69826572116015),(306,0xf107083701920ae),(307,0x2f813008e03f01700b0038004),(311,0x7e83c41da06202a80b0044012),(312,53880298070055),(313,0x6102f01700aa04d),(314,0x7e83b01760b5),(316,69826572542026),(317,0x1d40e005a01fc0e205b),(318,0x29407f03881ac0b404e),(319,0xf0077039c16e0b5),(320,59380204937257),(321,0xa801c00c205e02d815409c04c),(323,0xe105d82dc16a099),(326,0xfd075837016a099),(333,0x31a0670318108024004),(338,0x1fc0c205c01f80e806c02e),(343,0x3f41d60dc05e02d4152099),(344,0x9c02e0140078030009),(347,0x77039c17e0b7),(349,62129588461610),(355,0x7f82ec16a099),(356,0x7f01e00ec06e01a),(368,16107602045),(373,0xb605a02a00ce046),(374,0x7e83c41c20bb),(375,0xce04e026010807002900f0070024004),(376,0x980420148094038012),(378,0x1fa0f107083741700a0),(380,0x7e83c41c20b5),(381,0xfd06e82e016a09d),(384,0x1fc0b605401f80f2039),(386,0x9803d01d00b002a004),(390,0x9c03f01d00d805c01e),(400,0x7f03381840b6055),(401,0x3c41dc0ec07082ec1600ae),(402,0xfe07e03c01c007e),(404,0xe106482d4132079),(405,0x6c01f00e006e023),(409,0x3f81c00d406602f01700b601e),(410,0xfc07502a00da039),(414,0x78839c1920b7),(422,0x1e20e105e02e0152099),(424,4631060530),(428,0x3e816c0aa0490160088032004),(429,4899495972),(430,0x3c41c20dd06802e015e099),(432,68725181620297),(436,0x6c03001500a204e026012005201c),(437,0x1fc0fa05e02e016c06e004),(438,0xfe07d038816c076004),(439,0x7f83ac1c20b7),(441,0xff07083701b00d0),(443,0x146027012008e042),(444,0x1460330138090047),(445,0x146033013808e042),(447,0x5c02d4152098),(450,0x18503f81bc0d601e),(454,46734613487686),(455,0xa801c00c004c0248110052019),(458,0x7803a80fa03c),(462,0xff075839c18c0a6),(463,0x1d40b60388154092036),(464,0x1fc0fa0670160078038004),(474,0x7f03800fc05d),(475,0x7f02f812c08a03a01700b0056022),(482,6577430605),(484,0xfc06401f00aa045),(487,0x1f80ea07301fc0f806f),(492,0xc005f02d013805c01e),(494,15704498268),(495,0xc401c00c004c0248110052019),(501,0xc805b01700aa036),(502,0x9803d01d00b0038004),(506,0xe7067832c16e0a3),(508,0x7603ac19e0aa),(509,0xfc064016c0aa014),(514,0x5f02dc16a099),(515,0x13006202e01600a0038004),(517,0x500248110052019),(521,0x2a0070030014409c04c),(531,53880298102827),(532,0x7f838417c0ae),(538,0x1fe0eb073832818c0ba),(540,0xf007001fc0e005f),(541,0x13008403d01980b0044015),(552,0x3f81f40ce04e0160078038004),(559,0x7e83b01b80bb),(561,0xfe06002d00f805c01e),(578,0x1c40d806b026011407402c0110070024004),(583,0x1f80f007501fc0f802a),(584,17114685665),(593,0x64026008a018),(601,0x3101540980490140088038004),(605,0x7e82dc16a0a4),(608,0x13808402e0110078024004),(624,7181197362),(634,0xf007501fc0f006f),(637,0x3001740b405402600f4058004),(644,0xe106402dc150099),(661,0xf1074039c16e09e),(663,0x7f83c41ce0bb),(664,0x7f82dc16a027),(667,0x1a809c04c025810805c01e),(677,7181344845),(679,0x6702dc16a099),(684,0xfa071030812405a029),(689,0x3841700a004c82200aa049),(691,0xf007001f40da060),(693,0xf005d01f40b603a),(694,0x7e83b41d609c),(696,0x7e03c01da09d),(698,15705284733),(703,0x2a206202100ec044004),(708,0x3f81e00ea07002d80c003b),(709,69825901379663),(710,69825901060143),(712,0xf007501bc0ce054),(713,0x7f83ac1ce0e1),(717,0x7883bc1d609e),(721,0x7e03800f8049),(730,0x1ce0c603f80ec070037),(742,0x1fc0fc07803980f806f),(744,0xfd07802e00e0033),(764,0xfe05d02d80a803f),(796,483363),(798,0x7883b41d609c),(805,3252501),(811,3219739),(819,3252519),(833,0xf107082f8152099),(834,0x1fc0fc07801f00ce03e),(835,3187015),(837,3252551),(840,3187019),(851,7181131831),(856,59380205264969),(858,0x3d01c0074032008),(863,12080996517),(865,0xb805a829c146098),(867,0x7e82ec16e09a),(869,0x1f80f007503980f806f),(875,68725584338964),(877,68725584339004),(884,6174711875),(891,0xfd05d82d4148094),(893,0x1e00b604c01e40e0039),(903,0xb805a82a0144098),(907,12148088997),(913,0x700284136098),(917,7248633924),(921,0x1e00ea05d02d80fe05e),(925,0xfc07503800d405d),(927,69826169856038),(929,0x1fc0b604c01f80f2039),(931,11476992165),(933,0x7f82dc16a0a6),(935,69825901371471),(937,0x5b82d414c099),(943,0x7f01d80e006e026),(947,0x3b01c00dc04c016),(959,0xb605402600f2039),(963,0x7783ac1ce09e),(1064,0xfc07002d80ba036),(1067,69826370822199),(1068,0x5f02ec16a09a),(1069,0x7e83c41da09c),(1075,0x5c02d4148098),(1084,62129789820970),(1086,7248601124),(1087,53881774612516),(1088,16980476085),(1089,0x7f82dc16a099),(1092,7181492274),(1097,6912770084),(1098,843781),(1099,1884165),(1100,68725987041340),(1101,69826572509246),(1102,13825990839),(1107,0xf105e02d41520a0),(1109,69825498669118),(1110,0x7f82ec16a09a),(1112,14966317118),(1113,696325),(1114,5),(1115,0xde0678324132096),(1123,17114603710),(1124,8523472958),(1126,0xe70708378192096),(1132,0x7f035816c09e03e),(1136,0x7f038819c0c205b),(1140,69826572509222),(1141,6912786470),(1144,0x1fa0f107403341920b0),(1147,16980345013),(1149,16980467937),(1150,8389533788),(1156,0x7e83c41d60cc),(1160,0x7883a01ce0cf),(1161,0x3f81cc0b603881840b6036),(1163,0xe106482dc16a099),(1164,16040058942),(1167,0xeb05f02f01760a3),(1169,0xf107083701b00cf),(1170,0x73019809c04c01700b003c01c),(1171,0x7e82e016a094),(1172,0xf10708378192099),(1177,0x1f80f007001f00a2049),(1178,0xeb05d828c0fe05e),(1181,0x3a01ce0b805b82c0152088),(1182,0x1d00e705b82c0152088),(1186,68726725288021),(1189,0x7803a817a07d),(1190,7584178244),(1191,68726725288027),(1200,0xbc05b82d41600a0),(1204,7584178212),(1205,69826572542046),(1210,6174711881),(1211,15905603620),(1213,62129588314185),(1214,0x7082dc132088),(1219,0x3c41dc0d005801880aa049),(1223,0xc905d00e8072037),(1228,69825297080375),(1229,69826169856094),(1232,0xf20490148098048019),(1239,15705358435),(1240,0x7682a014a0a2),(1242,16980345019),(1243,17114685615),(1245,876594),(1246,15503646887),(1247,69825498677279),(1248,0xe807382bc1480a3),(1249,0x7803b41d409d),(1251,0xe705f02dc16a0a9),(1252,0x7703ac15406d),(1253,0x1e00ba03e81840b603a),(1254,6912761906),(1255,7382818854),(1256,0xf107703841920a9),(1257,0x7801f40da054),(1258,69826371133531),(1263,68727060832347),(1264,0x1c00ba05b01fc0c005e),(1265,0xbe05e02ec14e0a3),(1268,16980476091),(1271,0x77039c1920a9),(1274,0xf107703a019a0b0),(1278,69825498406943),(1279,69825498374175),(1280,0x6f01c00dc06402f),(1282,0xbe05c02c00fa06c),(1283,0x3e01d80e006e026),(1284,0xeb05e02ec14609a),(1289,884741),(1293,6510256205),(1296,0xff07583a01ce0c9),(1300,0xf107603a00de051),(1301,0x7f01d80e006e016),(1302,53332421550100),(1304,0x5f02e016e099),(1306,0xf107703b01a00ad),(1308,53332421550153),(1309,0x7f038819c076037),(1311,0x1e00e607001fc0de060),(1312,0x7f03881ac076037),(1314,6107603021),(1316,0x6402d00aa045),(1317,0xbc05c02d80fc076033),(1320,59379332751396),(1321,69825498677327),(1323,5704851476),(1325,0xe8073833817e09e),(1327,0x77039c1920a6),(1329,0x1f80e603e0154092024),(1331,69826572542014),(1332,0xfe07803a816806f),(1334,15704948835),(1336,8389091373),(1337,12147990681),(1338,68726389317673),(1342,0x6e8320168055),(1344,0xbe05c02dc15e0a3),(1348,68727060521005),(1349,68725181227033),(1350,68725986779165),(1354,50033483948105),(1356,69826572148783),(1357,68726725238869),(1360,0xe7070832413e099),(1361,0x550248118052019),(1362,0x7e83c41b80b5),(1368,0x1e20e106e036019a0a0),(1369,69826572410959),(1372,69825901322319),(1373,6577119251),(1377,0x5b026c130097),(1378,0x5d82d4148099),(1379,0xfd07803a816a09d),(1383,0x7e03b41d409d),(1385,0x7102a812405a029),(1393,59929558425650),(1394,0x7883ac1ce0c9),(1395,0xfd07803a81c00b5),(1397,0x7f01c00dc06402f),(1398,69826572460111),(1399,14831755284),(1403,0x5f02ec16a0aa),(1405,0x7e82f81760aa),(1408,12550856857),(1409,8523096095),(1410,0x1f80f007303200fe048),(1411,0xce049022010c052019),(1414,69826169856062),(1415,68725584339012),(1416,69825095778335),(1417,68725584134173),(1419,0x7382ec16e0a9),(1422,0x7703ac19c0aa),(1431,0x1e00ef075039819c0bf),(1433,0xbc05b82d413a099),(1436,68726725238861),(1437,8389402701),(1440,0xbc05a8290138098),(1441,68727060783189),(1442,7248601156),(1443,17114685647),(1444,0xf005d01f40da03a),(1445,0x5d02d8168033),(1448,68726658179157),(1451,0x1e20eb070837c15e0a1),(1453,0x7f03801740b4),(1455,0xea07302d00fe06f),(1457,0x7f83781a20cf),(1463,0xc805d01700aa03a),(1468,0x5f81fc0c205b),(1469,0xf107703b01ce0a9),(1470,13691756725),(1471,0x7d02d815409401a),(1472,0x6602d4158099),(1475,0x5e02ec1700af),(1478,15905644612),(1479,0xff075837819e0be),(1480,0x3a01b00d00648318150098),(1481,0x5d02d8168062),(1485,0x73831c17e0b7),(1490,0x5e02ec16e09a),(1491,12282282143),(1493,0x1fc0fc07803981c0060),(1494,0x7e82dc16a094),(1495,0xc205c01c007c032008),(1496,0xfc07803a80f8044),(1497,0x12003f818004201c),(1498,0xfc07803a80f8024),(1504,0x1fc0fc078039817403a),(1506,0x1fc0fc078039816c036),(1507,0x7e03c01d406d),(1508,0x19c0bb053029014609e),(1510,0xfe06782fc1740b6),(1514,0x6e82d414809d),(1519,0x1f80ba05b01fc0f803f),(1520,0xf1076039c1a00af),(1523,0x1dc0ec075833814609e),(1525,0x3c41c20d80648318188088),(1527,0x1e00e605d02d80fe05e),(1528,0xfc07803981c0066),(1533,0xfc07002e80ba03a),(1535,0x16c0b405401b80ce062),(1536,0xe705f02e016e0af),(1537,0x1e20e106602f81700b5),(1542,0xb603c8150072029),(1544,0x7e03a80f8063),(1545,0xf105e02ec15e0a0),(1547,68725584339017),(1548,0x77039c18c0b7),(1549,0x7e83b01b80b5),(1552,0x7083781a0099),(1555,0xe006401f40ba048),(1556,0xf007503980fe03e),(1558,0x5f01c007c032008),(1559,0xb404c01e4072029),(1561,0xfc078038017403a),(1564,0xf107083781b80c9),(1565,0x5f02dc16a0a6),(1567,68726054101069),(1570,0xc906382dc16a09e),(1574,0x5f02dc16a027),(1579,8389410861),(1582,11208081511),(1583,0xe106f03401920a0),(1585,0xf007502d80da036),(1588,0xf0075039817e07f),(1598,15436513379),(1600,0xfe07503980de054),(1601,0xfe075039816806f),(1605,0x7f03200fc045),(1607,0x7803a816806d),(1610,0x6702dc15c097),(1611,0x7502e816c0b4),(1612,0xfe06401f80b8055),(1613,0xbc05c02d40b8055),(1614,10403119253),(1618,0x7f837819c0ae),(1619,0x7002d00fe05f),(1620,0x3f81e007e03e819c0aa049),(1627,0x74039c1620af),(1628,0x7103601ac0ce050),(1634,15101321390),(1635,0x1fa0bb05a81880aa049),(1636,0x7103701b005a029),(1637,0x1f80ea03e01b80ce026),(1639,6912696375),(1640,0x7e03c00b8054)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2467024 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa1621680e108b9 0xa0626a854d0501 0xa264028c8113a9 0x8a139c47704e5) (w 0x5b443f42998dd2 0xd3c29b4005800a 0x10ac22d82271572 0x125c4df833304e6)) (q (w 0x58214ec46704e7 0x41407742a3834a 0xba413a885b17aa 0x38405440ef954a) (w 0x95414c86590d2a 0x10b44598a450bc2 0x7b2054c42b06be 0x8c458e40e1892a))) (q (q (w 0x41628185050706 0x178203dca0100f5 0x12e20f6c9cd0536 0x76208ac499022a) (w 0x83c25d41d98912 0x13ac52487b484eb 0x7644da429b8bbe 0x76435387e883b3)) (q (w 0xa9e3ea88370f7e 0xab640485f914cd 0x15144bd825f047d 0xace3f387c70aee) (w 0x318c1cf8577047d 0x233411c423f8fa6 0x199c12a80ab0ae6 0x8fc1818a2b10ae)))) (q (q (q (w 0x12d41598a99029e 0x306a055c7330926 0x98c232816b12ee 0x1e92131c2f31936) (w 0x13543e9828f037e 0x127c055828b04c6 0xab400d87330942 0x312055c1d9054e)) (q (w 0x323c4b485c503ea 0x31615e87bd14d2 0x2ac64b80ab054e 0xc0c54c823e8157) (w 0x2fbc61484a10566 0x12d400d81d9055a 0x31411fc0ab054e 0x2ac4d78b93054e))) (q (q (w 0x1a9c3f740ab847e 0x1f6c3e281d9018b 0x1782055c0ab107a 0x13543df82970ba2) (w 0x29a11fc0ab106e 0x306c3fc89c30652 0x25a44048aef14ae 0x2eb425d809b02d6)) (q (w 0x7bc16183b684c7 0x21e44dd815b0442 0x253413c8a6712d6 0x1ef4153c57712d2) (w 0x8fe055823f04c6 0x8fc05582750f89 0x1e6455187b28157 0x23ec055423f8f02))))) (q (q (q (q (w 0x98e61787988157 0x13aa156c5890fc5 0x6843d942b3847a 0x22aa0d0c7b90f7e) (w 0xae640280510bf2 0x686055801b0342 0x1f8c3ef8a390fb9 0x6860df81a0857f)) (q (w 0xb0e3ef86b10fb9 0xa1430486570099 0x119c24b89bf04e6 0x14400d804d8f72) (w 0xb1629480ab057a 0x1824167c57313dd 0x1ee424b82d197de 0x2ac16281a10036))) (q (q (w 0x89c0bd8224858b 0x1ee424b846712d6 0x25ac3de417b809a 0xe1c0bd801a844b) (w 0x2ac15e80510342 0x1ccc0dd82ac82f7 0x2ac162817b055b 0x17e4306405980b2)) (q (w 0x68402c82d082f7 0x215c1678820858b 0x125c3e787e31476 0x1f8c51d8820859f) (w 0xb3c00d42d18f9e 0x2ac0d08059058a 0x20bc269824280b3 0xb1402c84388343)))) (q (q (q (w 0x1343da40598156 0x76c64e80a0809b 0xbf402680a190b2 0x14a415e89350c1a) (w 0x329a026c01b0156 0x2820edc04d0156 0xd52050c2e5123e 0x331c22b835f06f2)) (q (w 0x1c42ef82990046 0x28417e889b1042 0x201412f814f0d16 0x128424f88250f9e) (w 0x22d40ed801b092e 0x1643bf80ab009a 0xa040b683b68047 0x97c29984ed0a6a))) (q (q (w 0x1ef40fc879914da 0xaf41128a69191e 0x1efc3d780590046 0xbf41068878809b) (w 0x62038ca670aee 0x76e00d801988ce 0x2ac03888091046 0x8e026802305ca)) (q (w 0x8c41281db1015 0x412011c0ab05ca 0x5fc2b98a5f01ea 0x1f8c168875f10ae) (w 0x7432b8284809b 0x6c00ec46713fe 0x1c60dd817b1332 0x2ac011877f009a)))))) (q (q (q (q (q (w 0xd440d7404d80b2 0x18e4525842b013a 0x183400d8467145a 0x53c3c186d50376) (w 0x1f2c57689fd1532 0x8c02687c70f9e 0x66c3f4404d8156 0x13402cc7d5104a)) (q (w 0x8c15680230156 0x2ac3dc40238156 0x14403582ae809b 0x2ac02680290fea) (w 0x72026c2e50046 0x134028801d892e 0x1f22026c01b057a 0x244c455808b0412))) (q (q (w 0x2fc02686d50f9e 0x8c15a81ad05ca 0x2012026c0ab0036 0xa343fa846512ea) (w 0x1ed2035c7b90052 0x1ac00d82bd003a 0x1a2045c0ab0046 0x15b43a38af707f2)) (q (w 0xa92082ca73158a 0x22ac11387cb08ce 0x414045801b092e 0xaf401180ab00d6) (w 0x9f43de404d809a 0x97c4ff813b0d32 0x1ee413d87af15da 0x1fe452b880880d7)))) (q (q (q (w 0x249c0b5809b12d2 0x1ac01482ab158a 0x13602680230156 0x2ac412829d1015) (w 0x1ae026801b0a52 0x202a045c04d0f7d 0x2b143fd816b10fe 0x20dc26a808b0052)) (q (w 0x136011804d00d6 0x6181800110ad 0x1ae3e787e3043e 0x22e055804d16b5) (w 0x1f3c3f1825500d5 0xa3c0df87a280d7 0x2fc05587cf00d6 0x1ae011808b009a))) (q (q (w 0x18ac0088ad30091 0x10340b881490726 0x1f2454c89fd06ca 0x4636a87c70f96) (w 0x44035804d00e1 0x13405f806b15da 0x164011808b0052 0x1d2008c0ab009a)) (q (w 0x4406e87b105ca 0x21e43de40238156 0xc4457d81cb14d2 0x4401180dd0f62) (w 0xc4457d40238156 0x13638b84ba8093 0x1e1a02cc0110046 0x1b413f806b8196))))) (q (q (q (q (w 0xfe40fb89b080e3 0x300410340758e8e 0xa5c03a889d0086 0x22e17e8c4c8087) (w 0x208451f889b139e 0x2de461d41058156 0xa5c38786c30036 0x16402181050277)) (q (w 0x8c25d82f30156 0x13400841058022 0x1d444e80b482f7 0x80c0d4875280eb) (w 0x14fc1e58b80816b 0x5ec3a3806d02ea 0xbcc599856d0302 0x4140bac0110976))) (q (q (w 0x25a43f341058046 0xbf448c8c1882f7 0x32c61d80f5188a 0xa5c03681a3040a) (w 0x606008802300b2 0x5ec036816302ad 0x1d1c024818118d2 0x12ec0b5810500b2)) (q (w 0x8e05580110046 0x2d202cc22b040d 0x2d60168753137a 0x134082c0230f7d) (w 0x4ec412404d8022 0x44082804d0156 0x2d43fd404d8046 0x20dc40584d510fe)))) (q (q (q (w 0x41425d817502d6 0x460088023009a 0x1f12011c89d0445 0x82c516404d8022) (w 0x44055882b1022 0x2d600d804d0552 0x1bdc03483130181 0x1ec66440a18142)) (q (w 0x2b8c31c811502c2 0x13cc05087ef04aa 0x26c23382190f5a 0x1f6c3cb8811034a) (w 0x126409f407b907a 0x12c0c682ef0aaa 0xbc44b4807b106a 0xd7c3cb81a5013a))) (q (q (w 0x200421582190042 0x28e42338a2d148a 0x210c026882b0dfa 0x1f6c05a87ad051e) (w 0x6c05580111022 0xa5c03a80428097 0x2044516801a8087 0x20ac0258bad0136)) (q (w 0x4602680ab0022 0x2d1c4db811b1949 0x13600380108097 0x134008804b15cd) (w 0xfcc6108b408097 0x231c25381d5165e 0x83c2448009048e 0x134179801111ee))))))) (q (q (q (q (q (q (w 0xd5c5c640118096 0x1d600881008097 0x1ae036806b0489 0x6a03dc1bf00e9) (w 0x2dea050c0f911c2 0x24ea055c5950abe 0x2d614f8159007e 0x22cc21584710965)) (q (w 0xd943d7803b0a96 0x6c53687bd0f66 0x2cc05a80ab035a 0x1ed403d82510a22) (w 0x1ee451c87b28183 0x30408ac01b020b 0x46e5a589ba8183 0x2d406080511012))) (q (q (w 0x1ec055851104a2 0xc6c1a440ab8412 0x29f422f40b5829a 0x1e2060c5e11696) (w 0x2d2c270827711b2 0x1f2c40387890fbe 0x181402888090bf2 0x150c14d400d801a)) (q (w 0x225c00680c10bc2 0x2cc47d89af0036 0x702006c0ab00f6 0x21fc39f816b02fe) (w 0x9443de87b30f76 0x1ed414f89af0166 0x34055807b11f6 0x3603d80250f8a)))) (q (q (q (w 0x111c17a8ab10379 0x340a98117056a 0x41415c400d80f6 0x1ee419087ba80f3) (w 0x183417e81948167 0xa7c0598805092e 0x1ec006802500f2 0x943e2801b0156)) (q (w 0x23c4484407980f6 0x2ca060c2510a3a 0x9414480ab001a 0x1e4060800d0156) (w 0x943e2801b00f6 0x28e4408400d80f6 0x85c00640799002 0xbcc0aa400d80f6))) (q (q (w 0x26643f3407b8022 0x10c05040ab8fa6 0x12ec179812d0232 0x440718075001a) (w 0x8cc02c8c3a8087 0x10c27a860b05fa 0x38c03a82f30976 0x402021c011001a)) (q (w 0x10e008804300f6 0x166021813516b5 0xa22050c0430366 0x24443e287b90032) (w 0x39c088845f0b9e 0x79c4f18ba71792 0x1afc6098347049e 0x124580801b0e46))))) (q (q (q (q (w 0x16417283110d8e 0x10e02181350142 0x23dc44082fb038d 0x2752021c043052e) (w 0x1ed2024c7c51906 0x12429485bf053a 0x1f1402680250f72 0x1302024c04d004a)) (q (w 0x26fc01d808f0756 0x28b4152845d08b6 0x161c11388ab08ce 0x1ed401dc4970c12) (w 0xa7440440598da2 0x16602685bf00b2 0x157c57289e9057d 0x13401280dd00b2))) (q (q (w 0x943e280490f72 0x126080801b009a 0x161c1c2869b0505 0x119c4ea8a1b137e) (w 0x1f3c3e987cb092e 0x1660c480ee809b 0x23e41186a70fc5 0x2ac2fc86d90075)) (q (w 0x23c24b88ab1332 0x31441e403b809a 0x6c2df803b0fb6 0x12400880590312) (w 0xee00880250086 0x10c02480590105 0x2b1c053404d8076 0x13b40b58ac504d2)))) (q (q (q (w 0x2904072405985e6 0x38c026811900b2 0x4dc02181270092 0x13601d81450252) (w 0x124026802500f5 0x40c00c812c809b 0x11c179815501c6 0x6c024803b009a)) (q (w 0x640cd80e48033 0x134023815501c6 0x10c093804905e6 0x17ea00cc03b025a) (w 0x974137808508ca 0x1ed43d889bb0c72 0xbb426a82810da2 0x1e643de87810032))) (q (q (w 0x9c284403b801a 0x343d782a105ea 0xa8403e400d82a6 0xec0068018804f) (w 0x1ef4136811a801b 0x3600c82ed001a 0x1a4005814d0689 0x6447d800c8077)) (q (w 0xbe4008400d80ea 0x32008c00d0032 0x764041801904ea 0x640068009028a) (w 0x144449e40098022 0x8ec027400d84a2 0x3c2008c0090f86 0x5fc4d0816f01f6)))))) (q (q (q (q (q (w 0xe3c1b8869d0a16 0x1e043688799047e 0x3da00cc7b306ca 0x1ecc1b080190a22) (w 0x1ed4008859515ca 0x2425a85bf0f86 0x66048801a8023 0x5da008c0110201)) (q (w 0x62021caa10a1e 0x1b440088047817e 0x463da80090f86 0x6a024c1590a11) (w 0x2540d8404d961e 0x2c0c002804d02c2 0x29d407484510d0e 0x1b4413187991516))) (q (q (w 0x17843dd858b03a6 0x243c08c7d0f86 0x120c0fd8266800b 0x17cc305860909ee) (w 0x8ec5af83dd10fa 0x21c0e98c7d0da2 0x16600487bb0f86 0x13bc5a281fd0029)) (q (w 0x30b408f860c802b 0xdc4475815f031e 0xd5c1d183990066 0x21c0e98a8b002a) (w 0x166a019c5e10b16 0xa2c12889d1016a 0x140d681690066 0x108c3dd8c7d0f86)))) (q (q (q (w 0x1e0402c826d0886 0x1601380090f8a 0x1764125801f04c9 0xe6c1ab8b450a86) (w 0xbac5ff83710ae6 0x108c3dd8c7d007a 0x322013c0110886 0x18f42b9859b028e)) (q (w 0x64c12889d10a86 0x1f0c02c80270067 0xdaa013c0090022 0x2436887c3036e) (w 0x1ebc013801b08de 0x1f1400887c3000a 0xd6400d40058012 0x1ecc368879902da))) (q (q (w 0x9e00487810f86 0x166c0cc807f0bb1 0x94414f80b50382 0x7f40b5802700eb) (w 0x1ecc1b28b450a86 0x34c514840a804f 0x1eec63e879917fe 0x8da03dc7810f66)) (q (w 0x6b44ba85e11516 0x1e0401387af00f6 0x150c43f80590da2 0x31f43e18365168a) (w 0x11c00487bb0f66 0x1f0c36887c5000a 0x3312002c0090022 0x108c61c84d116ae))))) (q (q (q (q (w 0x9400240118886 0x4ba002c1010f6a 0x1eec04384510292 0x26fc36885bf15ca) (w 0x294c2fa855d0476 0x1f0c23c80070f8a 0x1f0c3dc89450012 0x2c5c3ec40078012)) (q (w 0x1a013c0090fda 0x1408a87b5000a 0xb843e140058f6a 0x174a002c009000a) (w 0x28a003c4230a1e 0x43432e864b1766 0x92c005404781e2 0x6e41c5836880b3))) (q (q (w 0x7ec12084f10b96 0xdb44ef847307da 0x15442f980fd1566 0xd4023407b91fa) (w 0xc0c10f824c808f 0x2bac195819080ff 0x199412a83030ebe 0xa92047c0f107da)) (q (w 0x331204ac8ab044e 0xa9c41d40a18186 0x155c59c40a38012 0x175420d80588157) (w 0x17a02cc59b0ba6 0x12e21181930096 0x74c228822d1621 0x17e53884d30b16)))) (q (q (q (w 0x17c059c2d91625 0x30e2ae821c8183 0x1eaa062c0090fd9 0x243ff40c98012) (w 0x396004884881bb 0x20ca073c0091051 0x2442040ef8012 0x406004880e81ef)) (q (w 0x43a082c0090f29 0x243ec410f8012 0x456004883a8223 0x2b3a08bc0090df1) (w 0x245ef411b8012 0x49e0048bc6823f 0x2ec2097c00917f5 0x241e741358012))) (q (q (w 0x4fe0048bf08277 0x2eaa0a2c0090e75 0x240e441478012 0x55e0048bc482ab) (w 0x2ed20afc00914c5 0x2461941618012 0x5a60048cd082c7 0x332a0b7c0091821)) (q (w 0x2442841758012 0x5ee00483c882ef 0x2c120c0c00907f5 0x2449941898012) (w 0x63e0048684831b 0x17320c8c0090d95 0x2419a41958012 0x66e004848e8333)))))))) (q (q (q (q (q (q (q (w 0x15c20d1c0090649 0x242d141a58012 0x25e00480968353 0x2f0204fc009013d) (w 0x240b241af8012 0x6ce00481c282cb 0xb32004c00900a9 0x166419140558622)) (q (w 0x11439f407780ee 0x252022cb0d1336 0x77a04ac49708d2 0x6de2348497116a) (w 0x53421184a918bd 0x54c6098cc48373 0x8245c841bb9252 0x6f621184430702))) (q (q (w 0xe820dfc4691009 0x1220e1ca8d13fa 0x2543f1407d80fa 0x7264e587e2838f) (w 0x3c420380630b91 0x17c4237880480c7 0xc1c58841d5929e 0x77e02f882a83b3)) (q (w 0x73a0e3c1c70fdd 0x2bac49241cf88d2 0x208424b807283cf 0x26fc0a441f78182) (w 0x25143a785f50056 0x1f8c09785bf010e 0x7e60d787e50fbe 0x6a060c0c10035)))) (q (q (q (w 0x201c5a881fb853a 0x7e444b80c11042 0x30c0b842038b7e 0x2a344fe874f0b1a) (w 0x51c0aa813f128a 0x30e44b81f90406 0x24431c82a30855 0x134c62b801b145a)) (q (w 0x204441587ef076a 0x30e44b80c3106a 0x402101c35f0429 0x3bc07280e7046a) (w 0x261c3ee40c38186 0x1f9c05a80330b36 0x1f7c022814b04a2 0x162c14b826d035e))) (q (q (w 0x13ea019c00509a6 0x17cc5a282d90406 0x80e2698c570be2 0x225c06180c10065) (w 0x110c6228bea8067 0x21fc44987dd06ae 0x219c01e80bb02d6 0x6bc3ef807d0162)) (q (w 0x30400284d3052e 0xce44b80c30066 0x150c11d859b0bb1 0x17c423782028163) (w 0x2c205dc4d3187e 0x140a58297016a 0x178412e8084816b 0x1f423787970c72))))) (q (q (q (q (w 0x2ec2a888430036 0x315c01988110fde 0x30c25a84d3112e 0x212019c005052e) (w 0x11bc36b8639013a 0x1f43c7801b0177 0x80e00286eb052e 0x20bc102c36d0035)) (q (w 0x201c3758a710406 0x30c01987e5106a 0x70409d8c5c8067 0xa5c077825100ea) (w 0x15fc2094075800a 0x102c583816d077e 0x5ac2a180750192 0x3740bd815f0d62))) (q (q (w 0x134c2c58117096a 0x1d608285bf01de 0x2d1407d81fd01e1 0xf45f5835709de) (w 0x764522804b02e2 0x110c0dc801b188a 0x163408b807d00ea 0xa5c07784d30b16)) (q (w 0x22c305404b800a 0x3940258195139e 0x314061800501de 0xf62019c0330202) (w 0x278412a804b843e 0x7e40fb81c30f9e 0x22540438c570b16 0x79a03ac03309a6)))) (q (q (q (w 0x27fc59d8a5304aa 0x201c5388479151a 0x1d43f288210fa2 0x333c3ed40758066) (w 0x1d403ec8350fde 0xc1436b40758066 0x1f7c00d808b8db6 0x30e2698c57112e)) (q (w 0x74c06188970181 0x2bac464804a8183 0x1f44181825500e6 0x2ec048404b8fca) (w 0x201c0258a7100e7 0xcc06086eb0fca 0xcc03e8075096a 0x1d666781108097))) (q (q (w 0x12c01980ef018a 0x1b5404887ca8067 0x60ec80bf0002 0x12e30588ab147d) (w 0x12600289170091 0x1f636a836d0fa9 0x3063e786d5039d 0x54c155844701a9)) (q (w 0x315c1f640c3800a 0x706012803282db 0x120e1c0910f11 0x277c3fa40bd817a) (w 0x2440b441e78ff6 0x225c0e0801b08d2 0x70400d81d50ace 0x24440541f7817e)))))) (q (q (q (q (q (w 0x2f404f41f98de6 0x404233842b02f6 0x39c06280330036 0xd3c5bf40bd83ee) (w 0x7b412d843b0582 0x3a408686910006 0x7fc36b842b0786 0x11a4546889902d2)) (q (w 0x75411d85290ace 0x6c0e48897027e 0xddc47540038382 0x1d2c0e2817f0d12) (w 0x27c0d4863906be 0x1408080ef022e 0x6cc2158219013a 0x39c00d810108ce))) (q (q (w 0xc062810501ee 0xe0e08033017a 0xdbc0ee894b0685 0x27e0028297063a) (w 0x23f42f9847502d9 0x225c3f28b4909a6 0x2f60e0801b0156 0x32e2086c1c10341)) (q (w 0xdcc40388090806 0x49c1ee846508de 0x43400d84430922 0x7040018033013e) (w 0x12442ba8080827f 0x14a040c0030066 0x3c440387f10b22 0xb6423782110946)))) (q (q (q (w 0x26bc1ca83dd09d6 0x225c00d80ab024e 0x43405e813f1512 0xcc0e08003013e) (w 0xc01984910102 0x30845b1825280a7 0x2060a984a7088e 0x954088853102e9)) (q (w 0x12440c881151112 0xc019800501de 0xe02981c1018a 0x6a019c0610009) (w 0x2b940eb405383aa 0xcf400140618006 0x2f628781bc8157 0x184055810d8042))) (q (q (w 0x202a030c0050006 0x73c2b340ab86da 0xc12481a303aa 0x4fe45a801b00c2) (w 0x20920bac8b506d9 0x68c0e787e306da 0x15ac2da807c8323 0x2d0c40841a18006)) (q (w 0xe040d081b48367 0x4fc00d80610006 0x204405587de827f 0x2ac23783dc8157) (w 0x18409f88b50036 0x22d423780aa827f 0x31c04f81d48343 0x8c44e4409f8036))))) (q (q (q (q (w 0x169c1ce80c783aa 0x7520dac01b0b26 0x6d40dec23b048e 0x27c00d83810412) (w 0x1860018061027e 0x1f5403fc25500fd 0x7cc1b2813c813f 0x3f43f487dd0fbe)) (q (w 0x4fe5a485f10be6 0x6fa0daca71008d 0x6dc40241bf88de 0x4c03941b79022) (w 0x6fc2fa81ff036e 0x1e7a009c1d5038e 0x1fc440887df036a 0x184237847508e6))) (q (q (w 0x32c1fa8be6836b 0x2f8429c853b03ca 0xa5c009814b146a 0x942ca801b04da) (w 0x1f2a065c0050006 0x13cc40887df00fe 0x1fc1f541c18006 0x326423785bf09e6)) (q (w 0x14a40e0846f16de 0xc01280610196 0x14aa065c01b0b7e 0x300c4b0831b0b9e) (w 0x9b414b801302a2 0x18f400180250036 0x14065856116fa 0x17c423781c08027)))) (q (q (q (w 0x14a406585430026 0x4e01285bf0036 0x13cc421809f0fd1 0x5d40d9409f8006) (w 0x27e00d8529013e 0x7540b48a390acd 0x164c065c1e7037e 0x6b4044813f013e)) (q (w 0xc03080130036 0x1414b80708113 0x6c04f856a80e3 0x27e001801300e2) (w 0x169c2c980c70a09 0x22407a8071013e 0x18400980030036 0x2262a88a128027))) (q (q (w 0x27e3ee8c170fbd 0x5b2055c6df0155 0x3f43f384d5078a 0x8ec50983dd0be6) (w 0x1cac1b1808e818f 0x5140bb83b5184e 0x8ec2f98a130be2 0x5345e680ec811f)) (q (w 0xd3445380af007e 0xb5416c82d7011e 0x18427980c70be6 0xaa40d680130476) (w 0xcc00280030a22 0x2042019c0030a22 0x754237897d0002 0x334020823b0036))))))) (q (q (q (q (q (q (w 0x11a40da81c28003 0xc06680010036 0xcc063823b1426 0x6a000c01300c2) (w 0x8ec00085f10342 0x6f400140018026 0x6000801b0026 0x4e05588b30321)) (q (w 0x22ac26a8a4b0bc1 0x39c24b846704e6 0xcc19e810c8067 0x39406280030036) (w 0x1400081010b7e 0x324068838e8067 0x41401f809d001a 0x5ec06e85bf022e))) (q (q (w 0x60451c8a950092 0x3606e817b01f6 0x44412a89bb00fd 0x37400d81a9001a) (w 0xc27981010066 0x42df80e5018a 0x15cc0bf8a5e801b 0xce08888570ebe)) (q (w 0x5bc0cd842714cd 0x1aa01fc0f7022a 0xc01f8005052e 0x400680e5018a) (w 0x39406280030066 0x1c400140338002 0x39400680f70146 0x19a411c403f8002)))) (q (q (q (w 0x87c464857300ca 0x44408f825510ae 0x3140018a99007e 0x3407b803301ca) (w 0xce012800d8002 0x145c51089bb0229 0x3840f580de807f 0xf3411e805b0202)) (q (w 0x14ec05682ff034a 0x8c41d28767140e 0x297c21a80e702fe 0x5bc26b85930b4e) (w 0x6c08b85e10c72 0xe04062811104aa 0x40018021020a 0x44412a803f000a))) (q (q (w 0x314001800d01b6 0x6a2010c0010066 0x9542f0816f0b26 0x37406280db0222) (w 0xc000800d0042 0xe02180bc8003 0x9b43f180950035 0xb0c0a4802a801b)) (q (w 0x2644ff87df025e 0x263c269874f005e 0x1fbc3f1800d0f8e 0x16fc00087e50db2) (w 0x1e34546805e801b 0x86364878f0f2e 0x11e44df80870291 0x1e3414a87890cee))))) (q (q (q (q (w 0x253a015c78f0f2e 0x16642eb40338a86 0x32540cf403f8832 0xcc01f4043800a) (w 0x29c405d403387ba 0xac01988050dce 0x14740ac801b037e 0xf6c12881ad04da)) (q (w 0x2082015c1a70086 0x73c03c403383be 0x225c00d80b30066 0xae00680010056) (w 0xce3d182930f19 0x840e782930f59 0x2012010c8970066 0xbf4408803f9156))) (q (q (w 0x8405f84050122 0xac00d8005112e 0x24a010c00d0002 0x315c55d8433187e) (w 0x1f6c645881109a6 0xae44b8835076a 0x1b24030c74f019d 0x1964fe8a8d0f1e)) (q (w 0xa443e886d500c1 0x18654689fd00ca 0x1963e782910f19 0xfa030c74300c2) (w 0x2cc048802b0bf2 0x2fc014801b112e 0x84006800100c2 0xa3c3e7400d800a)))) (q (q (q (w 0xa4c36640218f46 0x1f1a015c107039e 0x201a01fc7850522 0x2a6c23a87df00be) (w 0x12030c8970be2 0x1c6024806b86fe 0x3403cc0010516 0x14109834c80ff)) (q (w 0x10841ae8ab0811f 0x23c09c833116fa 0x111c0a98683069a 0xa443c4408f800a) (w 0x67461c40938f96 0x1824305849305fa 0x2564e881930ae6 0xa44059805f0fa1))) (q (q (w 0x27c21580170386 0x1d0c049846f012a 0xa2c03f801b011e 0x1e5a02fc00d0002) (w 0x1b203fc7ad0526 0x248c662889d1502 0x2fac00f84431872 0xf422181b9188a)) (q (w 0x10a00fc0050092 0x2d42e9824b0b32 0x34c03085430332 0x12403f801b003e) (w 0x34000828b0296 0x2ac2030c00500be 0xd245be82fd0306 0x2dc084824b0696)))))) (q (q (q (q (q (w 0x54c020807f81aa 0x1dfc1808029088e 0x4145805f00c2 0x59a006c005001a) (w 0x39c072840505fa 0x1d4024800d000a 0x17e00680c501de 0xa4c064828b00d5)) (q (w 0x34000805f020a 0x17e0d480dc801b 0x18606482930209 0xa2c011859f0309) (w 0x2012011c00d0002 0x1ba035c091039e 0xa2c0368005032e 0x412006c00d0002))) (q (q (w 0x442037c1110522 0x6a03ac0c9051e 0x8403a83010056 0xae0008023001a) (w 0xac0a9844700fd 0x1dfc18080290082 0x8c000828b001a 0xa443e4400d800a)) (q (w 0x125c0e781648047 0x68c0a388970036 0x15cc15b402b801a 0x68c4e382fd0c16) (w 0xae002802b001a 0x1bc009c0130035 0xac00680010052 0x34009407f800a)))) (q (q (q (w 0x2a641588392811f 0x3dc0c689fd1192 0x47c08080dd02f6 0x2fc0b1808f01ce) (w 0x1fc01581a3035a 0xa44060407f801a 0x23f437d408f820e 0x1bc032809308f2)) (q (w 0xac006800100fe 0x12ca032c0790057 0x134c0e981210316 0xc0c10d858d08c6) (w 0x17ca03ccc171332 0x7cc1b28551027a 0x1e4654407f905e 0x1e644b821b00fe))) (q (q (w 0x202a01fc03f0001 0x3405f86f30032 0x6404482048033 0x3401681ad027e) (w 0x120409e4019800a 0x15442f988fd05b2 0x1fbc4088c8b1086 0xb40d6800d0032)) (q (w 0x7c41644019800a 0x52422c80e90596 0x76454a897501f6 0x183412f88c90036) (w 0x5ec07b80dd04aa 0x394088811f0202 0x19400c8117018a 0x66002800d005a))))) (q (q (q (q (w 0x4f41b280230945 0x23f42f984830902 0x1bec049806f0aa2 0x1a742c080368047) (w 0x101c07885c50b96 0x120416b8a131532 0x23f41c385f30906 0xfc37d80230aa2)) (q (w 0x643a1806f0126 0x6b401584b500ca 0x22da00cc00d0002 0x2e42a782fd1162) (w 0x414580291462 0x8e002800d0346 0x28c417e804b0035 0x340d180010516))) (q (q (w 0xac5cd85028057 0x28c417e860b0ae6 0x3d40d180010516 0x8e00680230032) (w 0x1d4010808f0035 0x68c00c80010046 0x4c0304021801a 0x3400c80010042)) (q (w 0x62414780788027 0xca4180807502ae 0x40d781550092 0x4c25a8019001a) (w 0x1240094021800a 0x270413083408047 0x140058a5b196e 0x15cc42b807c8057)))) (q (q (q (w 0x6c01583830a06 0x30c06b806d016e 0x840098153088e 0x1d418081790516) (w 0xa407a80410002 0x1400680190046 0x29c445980728027 0x36006856b0156)) (q (w 0x863c982930f4d 0x4c030800d0035 0x1e9a006c0190002 0x1e7a009c7d5051e) (w 0xa4c3c44019981a 0x4cc00640238f3e 0xfe012800c8057 0x3404080cb0035))) (q (q (w 0x126002802d007e 0x6c0df88fd03f1 0x19651c80e68097 0x12408080dd0102) (w 0xfc016800d0036 0x9437d4049800a 0x1bc049846f11fa 0x124015800d0036)) (q (w 0xfc025402b8002 0x23f40094049817e 0x6ac00c846f007e 0x3400d80010092) (w 0x220c03a40138056 0xac00680010026 0x23f40104013800a 0x6c0198469004a))))))))) (q (q (q (q (q (q (w 0xac009800d00c2 0x66450240218002 0xa2c010836f03ba 0x4c3bf831d00c2) (w 0x14006802b0002 0xf1407e816c8003 0x8ec1ee89af0be6 0x3644b8001057a)) (q (w 0x22d4048806b1021 0xc5408440138036 0x860a98c13068a 0xaac16f80bf0026) (w 0x4e0028001058e 0x41638b010051 0x8402f402b800a 0xaac16f80130056))) (q (q (w 0x7e2009c0050002 0x2fc010c01b1686 0xae009800100a2 0x16042e0837b0719) (w 0x7a412f80630d0e 0xd6c27980270aaa 0x9ac0b5815f14a2 0x2a540c080fb0136)) (q (w 0xb7c15e80e50036 0x3dc08b81ad0556 0xac06e817b0026 0x140008051005a) (w 0xc5c0468064804f 0xac06e80270036 0x416f802d00a2 0x80402a4027800a)))) (q (q (q (w 0xaac16f83110686 0xfb42f9402b800a 0x15642a88b3b08fe 0x1fc440281691016) (w 0x415e86df0f3e 0x2fc01580290042 0x1400980270002 0xb604486f28043)) (q (w 0x1e7c408801900f5 0x6c0fc8b430dbe 0x405f8021050e 0x660028013004e) (w 0x9ac1a080a50451 0xc5c57b87470402 0x1415582df115a 0x7401581108043))) (q (q (w 0x40407b82bd01ce 0x9c010801901ca 0x7600d80010026 0xa4020856301b9) (w 0x40400e8153050e 0x4c01380210032 0x4e00280010556 0x1200cc2a90009)) (q (w 0x9ac002401d85be 0x9e14b80048043 0x12014c8a70009 0x1c3c002402b90ce) (w 0xfe0c380048067 0x12020c8ad0009 0x4ac002404995ee 0x1605780048097))))) (q (q (q (q (w 0x183202fc07b0f3d 0x22a030c4a10616 0x10ac0ff80170786 0x11bc00082bd0bea) (w 0x4028801b002f 0xc4c0f0804880c7 0x144031804e8093 0x18f403b404f8002)) (q (w 0xa4128803b02a2 0x11bc00b85f080a3 0x11a031c01b002f 0x1e7c00887f114ea) (w 0x1e240118811100e 0x11a423984750dbe 0x4c232846f037e 0x5c0db40658036))) (q (q (w 0xd435a845080d7 0x1e7c3f881131572 0x1640118811100e 0x4c06980170386) (w 0xca01ac04f00d6 0x2c426780ff067e 0x108c221859b0016 0x150c0ff80350372)) (q (w 0x12400985f10bea 0x6c03580a100ca 0x225c000801d009e 0x6c00b81548067) (w 0x94019c00d0066 0x12444e981d4806b 0xcc02cc01b00c6 0xfb2006c00d006a)))) (q (q (q (w 0x3cc02340338502 0x17cc2f880eb08e6 0x1e7c02e85430c7a 0x8c40886df0f12) (w 0x1ac00b87f1096a 0x4c000801b15ca 0xd6027800d0b2a 0x11cc40480330f3d)) (q (w 0x3f4027801b002e 0x8ec1ee85f31426 0xce00082bd006a 0x8c408805f1015) (w 0x4c016801b002e 0x8200bc04f0066 0x1540138c9d0e8e 0x860098001174a))) (q (q (w 0x27d2011c0ff00ad 0x2e1c01d803f0b3e 0x64128811b014e 0x7400985110096) (w 0x14bc000402d8002 0x5a019c017001a 0x6c0de803300b2 0x39a006c00d002e)) (q (w 0x34072810103f6 0x1200bc5bf0a52 0x400e80210622 0x5458380dc8067) (w 0x1194238835f0022 0x1840b880a9038a 0x14a408b8ab9005e 0x4c0828a451576)))))) (q (q (q (q (q (w 0x6c26985e104ae 0x3401981110202 0x7400c8050802b 0x5400b402f8092) (w 0xc3200ac00d01ca 0xfa4474808704e2 0x6540c784f70246 0x415e80f702ca)) (q (w 0x3407784d301ca 0x2c341388044806b 0x415e858b139e 0x4ec00684d301ca) (w 0xd400a811501ca 0xc200ac00d01de 0x5c01780330046 0x5400080490b2a))) (q (q (w 0x3940ed80e6802f 0x340808001003a 0x7458b80208047 0x7a415940218002) (w 0x5ec0c080fb013a 0x4040098105022e 0x2b0c5044031801a 0x331401888cd00da)) (q (w 0x97c559814902e2 0x6c010811100c2 0x12400b80f70046 0x7400680e50026) (w 0x37200bc0150002 0xc0d880f107be 0x95c12c808508e2 0x16fc0098105022e)))) (q (q (q (w 0x860068101096a 0xa0401080330221 0xb406489bb0a96 0x5408080230036) (w 0x560068017022a 0x8840f7815b076d 0x66c13c896b14ce 0x5407b8161026a)) (q (w 0x415e8017022a 0x9400ac00d01ca 0x2a40218110802f 0x124c24a8499171e) (w 0x404073809708ce 0x12421481150036 0x10406c8317022a 0xb340e582bb0002))) (q (q (w 0x134c000801d062e 0x5c07b801501de 0x19c0004021801a 0x2eba010c0150042) (w 0x15ec01b814f08ce 0xe42e285cb0af2 0xbc434f81f50c56 0x47412c848502e6)) (q (w 0x26ec088815d06be 0x49c0b0813512f6 0x8bc0108115001e 0x3dc08b8001057a) (w 0x4c0828a45002e 0x5400d800d0202 0x5c007806e802f 0x54009800d0002))))) (q (q (q (q (w 0x4b2006c10f0003 0x22d400680e3039e 0x1c2007c0010036 0x134c04140138032) (w 0x40e840158002 0x3e40098014802f 0x5a009c001001e 0x40c2378027003e)) (q (w 0x134c0418001001a 0x4c00d800f01f2 0x5f401540138002 0x129400c81931872) (w 0x5400081e2802b 0x1409b815100d2 0x3e401780290282 0x2faa002c001003a))) (q (q (w 0xdf40a8805b07aa 0x4400584cf0012 0x108c00e80490142 0x7a004c4430372) (w 0x2409481cd004e 0x4c400e81bb007a 0x5a004c00101f2 0x4006810308de)) (q (w 0x4c00280e30012 0x94000801b001e 0x28e4572810a800b 0x40c00d8005025a) (w 0x40a004c001026e 0x240038143009a 0x1409b85950a86 0x340298001001a)))) (q (w 0x1c0018124800f 0x40c00d846f000a 0x462001c00d0002 0x32001c0030002) (w 0x40a001c0030aa2 0x3400d80031536 0x2 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

set_option maxRecDepth 65536 in
private def yy_s2194715 : Store4 := (node (node (node (node (node (lf 548871) (lf 4228259887) (lf 1777815) (lf 3227907)) (node (lf 1695919) (lf 8120639529) (lf 53332622934048) (lf 3342701)) (node (lf 6241361941) (lf 0x1fc0bf05d02d815c09e) (lf 0x6e03601ac0c402a) (lf 16912449543)) (node (lf 56628540203047) (lf 6241755211) (lf 0x1fc0f007783a81cc0ce) (lf 0x7802d80e0036))) (node (node (lf 1105927) (lf 16040583343) (lf 52233044189211) (lf 3293455)) (node (lf 1677893651) (lf 34638576115755) (lf 876643) (lf 11275378728)) (node (lf 6375596059) (lf 4765294659) (lf 7584194637) (lf 737297)) (node (lf 1384489) (lf 15906611405) (lf 0x7883bc1a20b1) (lf 0x7003200c0048))) (node (node (lf 0x190098048022410c084) (lf 3959873587) (lf 53332555767837) (lf 3195179)) (node (lf 10671562903) (lf 8389107757) (lf 1892455) (lf 16107217008)) (node (lf 0x24002100f0070030010) (lf 0x28c04e024011c084006) (lf 0xfc07803b41980ac) (lf 92369177608216)) (node (lf 96218878664867) (lf 14966972619) (lf 0x7c83a01b00b8) (lf 15435874394))) (node (node (lf 253969) (lf 34638307680295) (lf 69825498701903) (lf 3227975)) (node (lf 0x1b00b80500264128088) (lf 69823216672799) (lf 0x7c83a41ce0c9) (lf 13422362631)) (node (lf 11476967587) (lf 0x1b00d00648318188088) (lf 0x7883bc1d60e7) (lf 11274977320)) (node (lf 4094009381) (lf 0x78834419e0c9) (lf 69826438225983) (lf 0x7f03980fc066)))) (node (node (node (lf 1335429) (lf 7449468971) (lf 14966907031) (lf 3211529)) (node (lf 270353) (lf 12416639129) (lf 0x70837c1ba0d9) (lf 3252619)) (node (lf 14832345243) (lf 12819308721) (lf 0x7703b01d60aa) (lf 10200743953)) (node (lf 96218610196643) (lf 6241755205) (lf 0x1fc0ef075039819c0ae) (lf 0x6402e809003a))) (node (node (lf 581639) (lf 0x26007001880b8058010) (lf 51683154018330) (lf 3227927)) (node (lf 1946361877) (lf 0x3c01d80c805401a) (lf 6913024035) (lf 13422862408)) (node (lf 10805829787) (lf 4899512387) (lf 8389501005) (lf 15435874321)) (node (lf 0x3801800a4048008) (lf 6376005711) (lf 0xf107703b01d00d0) (lf 0x7c03200f0048))) (node (node (lf 630801) (lf 3825623061) (lf 68725718556701) (lf 3244337)) (node (lf 1253401) (lf 12685107357) (lf 0x6e033818808c026) (lf 16912523388)) (node (lf 10805813401) (lf 15503843527) (lf 69826572574823) (lf 10201235480)) (node (lf 0x7582bc1560a3) (lf 0x1dc0de068033c1940c6) (lf 68726792364093) (lf 16912449626))) (node (node (lf 385055) (lf 0x5f02e016e0a6) (lf 0x2bc06002f816809c01e) (lf 3244363)) (node (lf 0x23403a00f0070036012) (lf 12819325087) (lf 0x7c83c41d20a9) (lf 737287)) (node (lf 2751766563) (lf 0x1d00d80680324188088) (lf 0x7f83c41de0e7) (lf 0x7502a00d4028)) (node (lf 11611234469) (lf 0x7883841a20cd) (lf 69826371108926) (lf 0x7f03a80fc06a)))) (node (node (node (lf 73733) (lf 11879702699) (lf 15101272217) (lf 3244301)) (node (lf 1319057) (lf 0x7c82e416e099) (lf 0x7083641a20a1) (lf 1089543)) (node (lf 12684861589) (lf 12685025441) (lf 7584194667) (lf 12214255633)) (node (lf 0x7382bc1520a7) (lf 13758980293) (lf 62129856716849) (lf 0x7302e80cc03a))) (node (node (lf 1630343) (lf 11879686313) (lf 53332555816989) (lf 3277083)) (node (lf 0x4500a801c00c0054024004) (lf 0xbe05e02ec15409a) (lf 7315677221) (lf 1089626)) (node (lf 10671579287) (lf 5167980613) (lf 0x7883b41d60cd) (lf 16107044881)) (node (lf 0x1700b00548298148088) (lf 6375989319) (lf 0xf107703a01a00b0) (lf 15033172052))) (node (node (lf 1417361) (lf 4094107685) (lf 0x7e83841ba0cd) (lf 3277119)) (node (lf 0x3800c8058028008) (lf 16980091053) (lf 0x7703a01ce0c6) (lf 1105937)) (node (lf 1335331) (lf 44535120453641) (lf 69826572574767) (lf 0x7502600d4018)) (node (lf 1417261) (lf 62127843418185) (lf 68726725247036) (lf 0x7803800e0060))) (node (node (lf 1302673) (lf 0x5f02dc14c096) (lf 0x7f83841be0cf) (lf 3211601)) (node (lf 1286173) (lf 17114325175) (lf 0xf007483981900a8) (lf 15435874311)) (node (lf 335909) (lf 58829979607107) (lf 0x7f83c41de0af) (lf 0x7f02a00fc028)) (node (lf 15906250925) (lf 0x1e00e00688338198090) (lf 17114579134) (lf 0x7e03e00f8078)))) (node (node (node (lf 1122437) (lf 11745452199) (lf 0x7c83841b20c9) (lf 3162383)) (node (lf 1812111379) (lf 0x7c82e4152099) (lf 0xe106f03701a00a0) (lf 1187973)) (node (lf 4228128799) (lf 0x5f02f01700a0) (lf 7315742765) (lf 13422362641)) (node (lf 0x7382dc15e0a7) (lf 14832771277) (lf 62129655382064) (lf 0x7e02e80f803a))) (node (node (lf 0x420090018008002400c004) (lf 450611) (lf 68725718605901) (lf 3211559)) (node (lf 30238650343447) (lf 4094124077) (lf 7248560164) (lf 15436128358)) (node (lf 14966841503) (lf 13691822212) (lf 0x7e83c41da0cd) (lf 16912449553)) (node (lf 0x1d00b805802a4148088) (lf 14027448519) (lf 2039929) (lf 16643981396))) (node (node (lf 1417373) (lf 30789681315860) (lf 1826911) (lf 3195205)) (node (lf 0x1b00a004c8258128088) (lf 69823216705591) (lf 0x77039c18c0a6) (lf 11275395112)) (node (lf 2886000675) (lf 43985364631560) (lf 69826438324271) (lf 0x7f02600fc018)) (node (lf 7315234859) (lf 0x5400e00510270130090010) (lf 16980345020) (lf 0x7503980d4066))) (node (node (lf 1433735) (lf 8120639543) (lf 0xfe070037c19c09e) (lf 3277149)) (node (lf 2214830101) (lf 0x7f82fc1760af) (lf 59930565173291) (lf 16107044871)) (node (lf 1368103) (lf 13826097355) (lf 0x7f83bc1d60cf) (lf 12214550582)) (node (lf 0x1d80bc05802b41540a4) (lf 5704810516) (lf 3162371) (lf 0x1d80bc05802b41540a4))))) (node (node (node (node (lf 286739) (lf 7449485359) (lf 14967054535) (lf 3260675)) (node (lf 0xce0570278120086) (lf 8120639513) (lf 0x6102f01700a0020) (lf 3211631)) (node (lf 6241624093) (lf 12819341497) (lf 0x6e03601ac09402a) (lf 16912539772)) (node (lf 0x49806c02e014009c044006) (lf 5436448837) (lf 0x1fc0f007783a81cc0ae) (lf 0x7c02d80f0036))) (node (node (lf 73735) (lf 0x1dc0be05802bc1540a6) (lf 51683221266506) (lf 3326223)) (node (lf 46730922074131) (lf 34638576115739) (lf 811075) (lf 12214255621)) (node (lf 4228112407) (lf 5033730115) (lf 7584194605) (lf 1187930)) (node (lf 0x3801800a404c024) (lf 1695823) (lf 0x7883b41d20b1) (lf 0x7303200cc048))) (node (node (lf 0x1900a8048022410c084) (lf 3691405347) (lf 68725987057741) (lf 3309867)) (node (lf 12282175639) (lf 8389107741) (lf 61029808365607) (lf 16643981317)) (node (lf 0x2400600108078038010) (lf 0x28c066027011c084006) (lf 1957999) (lf 0x5b026006c018)) (node (lf 0x7582bc15a0ab) (lf 14966972615) (lf 0x7c83a01b00b8) (lf 15704342618))) (node (node (lf 385041) (lf 0x3e01c00dc064026) (lf 69825498701855) (lf 3342663)) (node (lf 1269787) (lf 0x27c03f01d00d805c01e) (lf 0x7c83a41ce0a9) (lf 13422878792)) (node (lf 11476983971) (lf 0x1d00d00648318188088) (lf 0x7f83c41de0eb) (lf 11275026472)) (node (lf 7315234853) (lf 0x7883841a20cf) (lf 8523726942) (lf 0x7803a80e006a)))) (node (node (node (lf 1335431) (lf 4228243495) (lf 0x6f036018c096) (lf 3227913)) (node (lf 401425) (lf 16711622839) (lf 0x70837c1a20a1) (lf 3187075)) (node (lf 10805813397) (lf 12819243169) (lf 0xee07603ac1940aa) (lf 10201735192)) (node (lf 0x5b82a414e0a3) (lf 7315497029) (lf 1974385) (lf 12482936890))) (node (node (lf 1122439) (lf 0x26007001880b0050010) (lf 1810525) (lf 3277079)) (node (lf 46731190542357) (lf 0x3e01d80c805401a) (lf 7181459523) (lf 688133)) (node (lf 10805829783) (lf 46734412128323) (lf 8389500973) (lf 15436226662)) (node (lf 0x5c82a414e0a5) (lf 7449747535) (lf 0xf107703b01d00b0) (lf 0x7e03200f8048))) (node (node (lf 630829) (lf 4094058533) (lf 0x5700c005d02d015009801c) (lf 3309873)) (node (lf 18143619768329) (lf 16980091067) (lf 56631426072614) (lf 17046683653)) (node (lf 15100813469) (lf 0xe6067032018e086) (lf 62129856897103) (lf 10201284632)) (node (lf 0x7582ec15e0ab) (lf 1712209) (lf 8389492828) (lf 17046683738))) (node (node (lf 647199) (lf 0x5f02e016e096) (lf 15101321423) (lf 3260747)) (node (lf 0x23405a00f0070036012) (lf 17114325179) (lf 0x7883a41920a9) (lf 1106010)) (node (lf 303139) (lf 1663051) (lf 0x7883bc1ce0cf) (lf 0x7802a00e0028)) (node (lf 15906218155) (lf 0x7883841a20c9) (lf 69826371108926) (lf 0x7c03c00f0070)))) (node (node (node (lf 172037) (lf 11879702695) (lf 16711885001) (lf 3260685)) (node (lf 1450129) (lf 12416524441) (lf 0xe106f03701b00d0) (lf 1106053)) (node (lf 14832607389) (lf 12416589985) (lf 68727060930667) (lf 12215001142)) (node (lf 0x7382dc1520a7) (lf 14832738507) (lf 62129789829200) (lf 0x7502e80d403a))) (node (node (lf 1122313) (lf 16174686381) (lf 51133398294605) (lf 3178785)) (node (lf 10470203524) (lf 0x5e02ec15409a) (lf 6644342821) (lf 15033171973)) (node (lf 14966579355) (lf 5704851525) (lf 0x7883b41d60ad) (lf 16107315312)) (node (lf 0x1d00b00548298148088) (lf 7449731143) (lf 0xf107603a01a00b0) (lf 15435874388))) (node (node (lf 1679505) (lf 3825508373) (lf 0x7e83841ba09d) (lf 3309887)) (node (lf 0x38010006402c008) (lf 16980091037) (lf 0x7703a01ce0a6) (lf 10200743943)) (node (lf 2617548835) (lf 44535120437257) (lf 69826438324327) (lf 0x7802600e0018)) (node (lf 3288703019) (lf 62128917192781) (lf 0x7e83b41ba0bd) (lf 0x7c03800f0060))) (node (node (lf 1433745) (lf 1515577) (lf 0x7f83841be09f) (lf 3342673)) (node (lf 2214830107) (lf 17114325167) (lf 0xf807803a41900a8) (lf 15436144742)) (node (lf 368677) (lf 0x29405a0270130096042) (lf 0x7f83bc1d60e7) (lf 0x5d02d8074036)) (node (lf 12684992677) (lf 51132995510293) (lf 0x7f83b81bc0be) (lf 0x7f03e00fc078)))) (node (node (node (lf 1220741) (lf 16040452267) (lf 0x708364192099) (lf 3211535)) (node (lf 3422724115) (lf 0xf805c82d8150098) (lf 0xe106f03601a00a0) (lf 10200743941)) (node (lf 6375612447) (lf 0x5f02f01600a0) (lf 68726792478797) (lf 13422960712)) (node (lf 0x16c0ae054029c144086) (lf 15906513101) (lf 0x7883bc1da0e9) (lf 0x7f02e80fc03a))) (node (node (lf 0x420090028008002400c004) (lf 483379) (lf 68725718605853) (lf 3227943)) (node (lf 0x22c01e00c005c024006) (lf 4094124061) (lf 6577225764) (lf 15704342533)) (node (lf 0x1bc0be050027c134096) (lf 1630279) (lf 0x7e83c41da0ad) (lf 16912621692)) (node (lf 1400875) (lf 14966989007) (lf 16712007896) (lf 16912449620))) (node (node (lf 1679517) (lf 32988704571412) (lf 53332690034767) (lf 3227973)) (node (lf 0x1b00b8050026412c094) (lf 69823216705583) (lf 0x7c83c41d20e7) (lf 12214255623)) (node (lf 3422871587) (lf 43985364615176) (lf 69826438291535) (lf 0x5b02a006c028)) (node (lf 3288703013) (lf 0x5400e00600288138098010) (lf 0x7e83b01b80bc) (lf 0x7803980e0066))) (node (node (lf 1695879) (lf 66524279136297) (lf 1843297) (lf 3277151)) (node (lf 4093911069) (lf 0x7f82fc17609f) (lf 61030076801099) (lf 16107233392)) (node (lf 30239321546787) (lf 15705145547) (lf 0x7f83bc1d60af) (lf 0x7002d80c0036)) (node (lf 1433647) (lf 50583239688212) (lf 3187075) (lf 1433647))))) (node (node (node (node (lf 548899) (lf 3154468903) (lf 14564253847) (lf 3350935)) (node (lf 1187857) (lf 66524279021593) (lf 53332622835744) (lf 3285391)) (node (lf 10805813403) (lf 12819341489) (lf 0x6e035818809402a) (lf 17046683655)) (node (lf 0x4980cc02e014009c044006) (lf 6241787981) (lf 0x1e00ef075039819c0ae) (lf 0x7e02d80f8036))) (node (node (lf 188423) (lf 1450033) (lf 51683221266458) (lf 3277077)) (node (lf 46731190509587) (lf 0x3e01e00ec06402a) (lf 811043) (lf 12214902838)) (node (lf 6375596055) (lf 6644342851) (lf 68727060930637) (lf 15033171985)) (node (lf 0x380148098048008) (lf 5436465227) (lf 0x7883b41a20b1) (lf 0x7503200d4048))) (node (node (lf 237585) (lf 3691405331) (lf 68725987057693) (lf 3178801)) (node (lf 12282224791) (lf 0x27807c01e80e805801c) (lf 60480052543558) (lf 16644087928)) (node (lf 10805829785) (lf 13893181639) (lf 62129856929895) (lf 0x5d0260074018)) (node (lf 0x7582ec15a0ab) (lf 16040714439) (lf 0x7c83a01b00b8) (lf 16107044954))) (node (node (lf 647185) (lf 0x3e01c00dc064016) (lf 69825364451407) (lf 3162443)) (node (lf 50031738724379) (lf 12819325111) (lf 0x74839c1920a9) (lf 688135)) (node (lf 93469629776035) (lf 0x1d00d80648318188088) (lf 0x7883bc1d60cf) (lf 0x7002a00c0028)) (node (lf 7315365933) (lf 0x70834419a0c9) (lf 8523726910) (lf 0x7c03a80f006a)))) (node (node (node (lf 10872733828) (lf 7449468967) (lf 15101272265) (lf 3178765)) (node (lf 663569) (lf 0x5c82dc152099) (lf 0x7083741b20a1) (lf 3219847)) (node (lf 12684894365) (lf 12685090993) (lf 0x7703ac1940aa) (lf 11274616849)) (node (lf 0x7382a414e0a3) (lf 7315628109) (lf 62129856946257) (lf 12482986042))) (node (node (lf 1237127) (lf 11879702697) (lf 53332555817045) (lf 3195163)) (node (lf 5704458261) (lf 0x5f02f01760aa) (lf 7181459491) (lf 1089620)) (node (lf 12819112095) (lf 5704818755) (lf 0x5b00f807003681a809802c) (lf 15704342545)) (node (lf 0x7482c41520a7) (lf 6375989323) (lf 0x1e20ee07603a01a00b0) (lf 0x7f03200fc048))) (node (node (lf 0x21804c0160070020004) (lf 4094058517) (lf 0x5700f806002e816809801c) (lf 3178813)) (node (lf 18143619751945) (lf 0x7e82f41760ad) (lf 0x7783a41ce0c7) (lf 17046741118)) (node (lf 15100813465) (lf 1646665) (lf 62129856897071) (lf 0x7002600c0018)) (node (lf 0x7582ec1560a3) (lf 62127843434569) (lf 8389492796) (lf 0x7303800cc060))) (node (node (lf 647215) (lf 0x5c02dc14c096) (lf 17114603743) (lf 3293515)) (node (lf 0x5d827c13a09b) (lf 12819292335) (lf 0x7c83a41920a9) (lf 15033171975)) (node (lf 3020234789) (lf 58829979623499) (lf 0x7883bc1ce0af) (lf 0x7c02a00f0028)) (node (lf 11879686309) (lf 0x1c00d10670330190090) (lf 17114710238) (lf 0x7e03c00f8070)))) (node (node (node (lf 303109) (lf 12819243183) (lf 14564270233) (lf 3293453)) (node (lf 1712273) (lf 16711622825) (lf 0x1c20de06e03601a00a0) (lf 1187845)) (node (lf 1302559) (lf 0xbe05e02e01600a0) (lf 8389501035) (lf 12482723857)) (node (lf 0x7382bc14e0a3) (lf 15906480331) (lf 62129789829168) (lf 0x7802e80e003a))) (node (node (lf 40134926082057) (lf 16174686377) (lf 68725718605909) (lf 3211553)) (node (lf 1237015) (lf 0x5f02ec15409a) (lf 7315431461) (lf 15033475168)) (node (lf 12819095703) (lf 5704884293) (lf 0x7e83b41d60cd) (lf 16643981329)) (node (lf 0x1d00b80548298148088) (lf 7449862223) (lf 811059) (lf 15704342612))) (node (node (lf 1286277) (lf 32989107339300) (lf 0x70037419809c) (lf 3350935)) (node (lf 0x380100064028008) (lf 0xfc05e82e815809c) (lf 0x74039c18c0a6) (lf 10201653272)) (node (lf 2885984291) (lf 43985364631620) (lf 61030076833871) (lf 0x7c02600f0018)) (node (lf 3020251173) (lf 62128917192777) (lf 16980476124) (lf 0x7e03800f8060))) (node (node (lf 1695889) (lf 3825655849) (lf 17114587343) (lf 3178845)) (node (lf 1946378261) (lf 17114325151) (lf 1925227) (lf 15704342535)) (node (lf 94569074278532) (lf 0x29406a0270130096042) (lf 0x7783ac1ce0cf) (lf 0x6402d8090036)) (node (lf 15906218149) (lf 6174711876) (lf 0x7f83b81bc0be) (lf 0x7f03f00fc07c)))) (node (node (node (lf 1351813) (lf 12819226791) (lf 0x7c83841b2099) (lf 3244303)) (node (lf 1812127763) (lf 1531963) (lf 0xe106e03601a00a0) (lf 10201636888)) (node (lf 2080595991) (lf 0x5f02e01600a0) (lf 68726792478765) (lf 688145)) (node (lf 0x1cc0ae054029c144086) (lf 14832738501) (lf 0x7883bc1da0d1) (lf 13422461000))) (node (node (lf 0x6482a4132089) (lf 417827) (lf 53332555767885) (lf 3309863)) (node (lf 0x22c03600f005c024006) (lf 8389107771) (lf 59380205125668) (lf 15704563818)) (node (lf 1318945) (lf 56629748359235) (lf 0xf007683a81980ac) (lf 17046683665)) (node (lf 0x25403a01700b0056022) (lf 16040730831) (lf 16712007864) (lf 17046683732))) (node (node (lf 1679533) (lf 32989107224596) (lf 69825498701915) (lf 3342661)) (node (lf 0x1b00b804c8258128088) (lf 69823216705567) (lf 0x7883a41ce0c9) (lf 12214919222)) (node (lf 6644129827) (lf 0x7483441920c7) (lf 69826438291503) (lf 0x5d02a0074028)) (node (lf 4094042157) (lf 0x70834419e0cd) (lf 0x7e83b01b80bc) (lf 0x7c03980f0066))) (node (node (lf 1433759) (lf 66524279136281) (lf 53332555735073) (lf 3318163)) (node (lf 6241394717) (lf 0x7f82fc16e0af) (lf 61030076801067) (lf 16643981319)) (node (lf 56628540153895) (lf 1679437) (lf 0x7f83bc1ce0cf) (lf 0x7302d80cc036)) (node (lf 3288719403) (lf 1827033) (lf 3195139) (lf 3288719403))))) (node (node (node (node (lf 0x204042011004800c004) (lf 4228243499) (lf 1827015) (lf 3178761)) (node (lf 139273) (lf 12416639145) (lf 53332488618016) (lf 3309935)) (node (lf 12684861595) (lf 12819341473) (lf 0x7703b01d60ca) (lf 17046757502)) (node (lf 0x4980cc036017009c044006) (lf 7315529805) (lf 0x1fc0f007783a819c0ae) (lf 0x7f02d80fc036))) (node (node (lf 319495) (lf 0x26003101700b0050010) (lf 50583642390554) (lf 3211543)) (node (lf 5704425491) (lf 0x3e01e00ec06401a) (lf 7181492323) (lf 12483338298)) (node (lf 6375858207) (lf 1613893) (lf 68727060930605) (lf 15033573472)) (node (lf 0x3801800a404c008) (lf 5436465223) (lf 0x7883a41a20b1) (lf 0x7803200e0048))) (node (node (lf 368657) (lf 3959840803) (lf 68725718556749) (lf 3211569)) (node (lf 0xb604f026012e086) (lf 12685107373) (lf 60480052543526) (lf 16912449541)) (node (lf 15100813471) (lf 15503794375) (lf 69826572574827) (lf 0x640260090018)) (node (lf 0x5d82bc1560a3) (lf 16040845519) (lf 2072701) (lf 16643981402))) (node (node (lf 647175) (lf 0x3801b80c804c016) (lf 69825364451359) (lf 3195211)) (node (lf 50031738707987) (lf 12819325103) (lf 0x7c83c41d20c9) (lf 1106004)) (node (lf 1351717) (lf 0x1d00d8068032418c088) (lf 0x7883bc1d60af) (lf 0x7302a00cc028)) (node (lf 11879686315) (lf 0x78834419a0c9) (lf 8523595838) (lf 0x7e03a80f806a)))) (node (node (node (lf 1089541) (lf 7449600047) (lf 16711950553) (lf 3195149)) (node (lf 1187977) (lf 0x7c82e416e0a9) (lf 0x7083741a20a1) (lf 1105925)) (node (lf 14832378013) (lf 12685090977) (lf 1941613) (lf 11275477032)) (node (lf 0x5b82bc1520a7) (lf 14027432139) (lf 62129856946225) (lf 0x7002e80c003a))) (node (node (lf 1368199) (lf 16174686383) (lf 68725987057755) (lf 3244315)) (node (lf 5704491029) (lf 0x5f02f017609a) (lf 7315677253) (lf 737285)) (node (lf 14966595743) (lf 46734412161093) (lf 0x7e83c41da0eb) (lf 15704662122)) (node (lf 0x7482c41520a5) (lf 7449731147) (lf 0xf107703b01a00b0) (lf 737364))) (node (node (lf 1286289) (lf 3422855189) (lf 0x5700f805d02d015009801c) (lf 3277117)) (node (lf 0x38010006402c014) (lf 0x7e82f417609d) (lf 0x74839c18e0a7) (lf 1187847)) (node (lf 0x1c00a104f0270130090) (lf 44535120453701) (lf 69826572574799) (lf 0x7302600cc018)) (node (lf 0xea05702b01560a2) (lf 62128917192783) (lf 8389361724) (lf 0x7503800d4060))) (node (node (lf 0x21c04e0170078020006) (lf 0xbe05c02dc14c096) (lf 15101321375) (lf 3178833)) (node (lf 10604478619) (lf 12819292319) (lf 0xf807803a41cc0c8) (lf 15033491552)) (node (lf 3020234789) (lf 58829979639883) (lf 0x7f83c41de0cf) (lf 0x7e02a00f8028)) (node (lf 12685025453) (lf 0x1e00d10670330190090) (lf 17114710206) (lf 0x7f03c00fc070)))) (node (node (node (lf 565253) (lf 16040468655) (lf 16711884953) (lf 3326221)) (node (lf 1543675923) (lf 16711622809) (lf 0xe106f03701b00a0) (lf 1089553)) (node (lf 2214846487) (lf 0x5f02f01700b0) (lf 7315742797) (lf 12483436602)) (node (lf 0x7382dc14e0a3) (lf 14027432133) (lf 62129789599792) (lf 0x7c02e80f003a))) (node (node (lf 0x420050018008002400c004) (lf 0x1e00b105702b0150090) (lf 51133398294557) (lf 3277089)) (node (lf 30238247673875) (lf 1548349) (lf 7248560196) (lf 15435874309)) (node (lf 14966579351) (lf 0x5100a804c0240114084004) (lf 0x7e83b41d60ad) (lf 16644186232)) (node (lf 0x1d00b805802a414c088) (lf 14027448523) (lf 802866) (lf 16107044948))) (node (node (lf 1679493) (lf 32989107339284) (lf 0x7e037419809c) (lf 3178821)) (node (lf 0x1700a004c8258128088) (lf 1564735) (lf 0xee074039c18c0a6) (lf 11274616839)) (node (lf 3422855203) (lf 40136872591368) (lf 69826438324303) (lf 0x7e02600f8018)) (node (lf 4094009387) (lf 0x5400c00510270130090010) (lf 16980476092) (lf 0x7f03800fc060))) (node (node (lf 1302663) (lf 3825655833) (lf 17114587295) (lf 3195229)) (node (lf 4093878299) (lf 0x7f82fc1760b7) (lf 61030211084363) (lf 15704580202)) (node (lf 94569275629700) (lf 0x75833c19a0cb) (lf 0x7783ac1ce0af) (lf 12214501430)) (node (lf 15906349229) (lf 6174711828) (lf 0x7f83b81bc0be) (lf 15906349229)))) (node (node (node (lf 1613957) (lf 16040452263) (lf 0x7c8364192099) (lf 3260687)) (node (lf 1220629) (lf 34638710399003) (lf 843875) (lf 11274616837)) (node (lf 4228112411) (lf 0x5e02e01600a0) (lf 8389533805) (lf 1187924)) (node (lf 0x1cc0b6057029c144086) (lf 15906480325) (lf 0x7883bc1da0b1) (lf 13422510152))) (node (node (lf 0x150098048022410c084) (lf 417811) (lf 68725987057749) (lf 3162411)) (node (lf 0x5b827c132097) (lf 68723570860077) (lf 7248314404) (lf 16107044869)) (node (lf 53328528793625) (lf 56630151028807) (lf 0xfc07683a81980ac) (lf 17046839422)) (node (lf 0x25406a01700b0056022) (lf 13893198023) (lf 16711876792) (lf 15033172058))) (node (node (lf 0xcc0560270120084) (lf 1499191) (lf 53332690034719) (lf 3211591)) (node (lf 0x1b00b8050026412c088) (lf 69823216672815) (lf 0x7883a41ce0a9) (lf 12483354682)) (node (lf 11208532131) (lf 0x1d00d8068032418c0c4) (lf 0x5b80e006f035019809c02e) (lf 0x6402a0090028)) (node (lf 7315267629) (lf 0x70834419e0c9) (lf 2089087) (lf 0x7e03980f8066))) (node (node (lf 1695903) (lf 3825541145) (lf 53332622934096) (lf 3244397)) (node (lf 4093878293) (lf 0x7f82fc16e09f) (lf 0x6e03601ac0c404a) (lf 16644104312)) (node (lf 56628540137507) (lf 5167996997) (lf 0x7f83bc1ce0af) (lf 0x7502d80d4036)) (node (lf 3288719399) (lf 1777863) (lf 3219847) (lf 3288719399))))))
set_option maxRecDepth 65536 in
private def yy_prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ba3fbc18d09a9 0x1fee2ff87f98c36 0x1bc2fe868d0c35 0xccc3d047fd800e) (w 0x200616c85e48fff 0x14d629b853500bd 0x200e30c868b0cdd 0x1342fc868b0c19)) (q (w 0x1a403c007100b 0x17ec05385f98bf2 0x202e0c882229013 0x134406c5ff0c1d) (w 0x17a408c61b101f 0x142428681f7072a 0x205616785349027 0x201600381731009))) (q (q (w 0x1ec240bc5fd000d 0x5f413147ff8ffe 0x206e04f83f69033 0x17b240ec0ad0e99) (w 0xbe4041481f8ade 0xe542ea482185f6 0x20962a287cc9047 0x20a282c4a10a09)) (q (w 0x15ac04148278442 0x128428885009053 0x20b60e6850c9057 0x6f2413c3c5104d) (w 0x128c00341fd83fa 0x208a417c5ff0bfa 0x149c02648238726 0x127c25c48318a4a)))) (q (q (q (w 0x20d619984ba9067 0x20de11c827504b1 0x20e611d82bd04a9 0x198241dc4a70b6d) (w 0x440d446618d12 0xd1c26a483d802a 0x210614585be907f 0x210e00a801304b1)) (q (w 0x18ea422c28b0b79 0x127c25d463b8d12 0x1adc00b8015108f 0x212e21785ce9093) (w 0x17a426c5490bc9 0x8d40db484f85a2 0x8d418f4851852a 0x215622e85e690a7))) (q (q (w 0x4c42bc23904b1 0x104c2dd4859802a 0x217622c85e690b7 0x217e00b801307f1) (w 0x103c2dd48618d56 0x219614a85bc90c7 0x8d418e486789c6 0x21ae16582ae90d3)) (q (w 0x18b2436c51f1065 0x11d4041462d8d1a 0x21c615b85d890df 0x21ce2f383b50bc9) (w 0x16ea43ac3470815 0x14ec02f487789ce 0x21ee22c85e290f3 0x121443ec3ab0bc5))))) (q (q (q (q (w 0x136c2dd487f88c2 0x220e10e80829103 0x1342442c55d0bc9 0x15f42f64887868e) (w 0x134a445c4751113 0xb94135488d8326 0x127c2a484c6911f 0x224e24f84ca9123)) (q (w 0x21e244ac49f0989 0x14e42d948978a72 0x17a623085e89133 0x178a44dc55b0bc5) (w 0x1164242489d8a92 0x228628f85ca913f 0xa9a451c3d50909 0x181431148a5857a))) (q (q (w 0x8b418a460580de 0x229e0e6800c8c47 0xea443e48a9855a 0x22ae28f85cc90fb) (w 0xb8c30f86850ca1 0x5e4269465180de 0x22be28a86ba915b 0x1362458c19704d9)) (q (w 0x150c2f148b382f2 0x22de2b584d0916b 0x179245cc14d01bd 0x62c13648bb8a86) (w 0x16cc10b85a8917b 0x216613c8858917f 0x21e2460c235062d 0x20a243cc10f0742)))) (q (q (q (w 0x106c24d48298ada 0x22e614988b89187 0x16c2462c2f10be1 0x17d2463c56f07c2) (w 0xc6a2fac2f30ae2 0x352464c12b026a 0x1762465c27f006a 0xe7419c48cd85a6)) (q (w 0x104c20787a0919f 0x17c229853e91a3 0xd2445b453f8742 0x52c2298496916f) (w 0x2356143826891a7 0x235e2b6819509a5 0x6da427c2d3109d 0x236e14388d98326))) (q (q (w 0x19921c8c3910671 0x19f434346658d16 0x2376037855f0c42 0x172a46fc333096d) (w 0x2b412b48e18a26 0x2396178831c91c7 0x17ec2fc48e78e26 0x17ee3fd860e8bf3)) (q (w 0xfda3fdc43f0b95 0x237c38d48e9815a 0x23b6175831a91d7 0x1322477c60d0099) (w 0xd8c2a181790676 0x23c27585b10366 0x17ba0d9c0950126 0xccc38f44c985e2)))))) (q (q (q (q (q (w 0xc9c0d988f18e36 0x59c39784a1096e 0x10ac1fa871e8367 0x23d6054825691e7) (w 0x24c048827911cd 0x1cec47985d491cf 0x6cc2878515096a 0x8e413241b38e5e)) (q (w 0x214323822691e7 0x40c1fb48f783fe 0xcdc11f80a504ae 0x183c32c8007009a) (w 0x9cc47b85ff0bfa 0xc841c1834f0362 0x13142c9859502f2 0x24c0478085098e))) (q (q (w 0x2960d086cf0d2a 0x29232cc41311e1 0x131c2ca815303b6 0x14442a28167096e) (w 0x1cbc25081b30e66 0x6ce11c8266814b 0x1ba478c2b70629 0xcb440b48119022)) (q (w 0x237c38f45ff8bfe 0x9cc0d948178e36 0x13941a383628367 0x17f247bc095011e) (w 0x23dc40b45fd8d1a 0x12d4193872b0942 0x1cca40bc0a50e5e 0x128426f84b70a22)))) (q (q (q (w 0x128428884b691ef 0x24c28785b291f3 0x23dc25084b7012a 0x205c39788f90e66) (w 0x16da052c0a50e56 0x14542e648178482 0x23ee28785dc91ef 0x29605281710e1d)) (q (w 0x131a47ec331096d 0x64c0d848ff8aa6 0x1662480c093011e 0xf542c9490387aa) (w 0x241e25084b8920b 0x1352484c5470bc5 0x65c26c490b832e 0x243e09f8484921b))) (q (q (w 0x179a488c0a50971 0xadc12a491385ae 0x245e19983f4922b 0x24c2b1852f0b5d) (w 0x143c25c4919812a 0x24760b882589237 0x97248fc171108d 0x8e42db492182e2)) (q (w 0x14c02784569247 0x249e06180de924b 0x13ec2a185070e5d 0x108c2db85e306d6) (w 0xa2406f492988b2 0x24ae048808f0186 0x10ac49588e90e15 0x174c489831a9257))))) (q (q (q (q (w 0x10ac04980911252 0x8e4391892508b2 0x1c7c244892b0e26 0x5c425f44898e7e) (w 0x24a60b88254924b 0x131a495c3d508fd 0x2b412c492d82fa 0x24c620985c0925f)) (q (w 0x25404984db0b61 0x13c24484549267 0x11b422a448980a6 0x1226029804f0912) (w 0x17ba49ac1711065 0xb5c2f749378a86 0x24ee28785d69273 0x239249ec23904a9))) (q (q (w 0x1702472c0930122 0xb9438b493f8516 0x250e16b831c9283 0x16ba4a2c2bd0b9d) (w 0x251e2e585430a1e 0x16ba4a4c50f0b95 0x173a4a5c72f0ac6 0x2d4132494d8856)) (q (w 0x254616c85e6929f 0x5024a9c5530bc5 0x1bc30f86850c6e 0x13c029845492ab) (w 0x239e13988e692af 0x241a30ec61d00dd 0x245c38d49598a22 0x10ac4ab840d0e3e)))) (q (q (q (w 0x256e01a81a492af 0x14542d685610e5d 0x257604a80930a1e 0x17b24afc49f0b6d) (w 0x126c22a49618ad2 0x244027805312ae 0x1792029c489012a 0xccc1aa495785ae)) (q (w 0xfea4b2c3d512c7 0x5e446a49678666 0x25ae28f88de92d3 0xc6a4b6c5730bd9) (w 0x147c2c9496f85ae 0x25ce07d848092e3 0x17924bac2d7129d 0x5c441b496f92de))) (q (q (w 0x148c25c4837815a 0x25e617b827092ef 0x25724bdc23b04a9 0x1a2c30c497d89ba) (w 0x127c25087d892ff 0x1e2c40b87769303 0x225c2f882cf05fe 0x1ab404185d508ee)) (q (w 0x26042b8856f0dce 0x1d1a4c1c5690ac6 0x260446f82b711c6 0x9cc28785690ac6) (w 0x26162ea859b0b7a 0xbfc4c3c4770be1 0x1b7c3b9808305ff 0x20c41089869313))))))) (q (q (q (q (q (q (w 0xbc4bc86dc9043 0x25e64c48821005a 0x12f24c4c2cb0bb1 0x166c2dd8659014a) (w 0x296287872f0942 0x1cac27489350e1d 0x143c05289330b62 0x25402989190baa)) (q (w 0xe642d740a58126 0x1a4c44b805f0baa 0xb4416983050106 0x8e43b944bd85e6) (w 0x11dc25e46598476 0x2942f685ef08ea 0x24ce4c28982897b 0x25e611d823912f1))) (q (q (w 0x24ca432c4e910c9 0x17542cd85bb082e 0x12f42b7857112f2 0x9d44944933814a) (w 0xbd404186dd0db2 0x25e415b85f1118a 0x260e052856f0ae2 0x20c37189170dcd)) (q (w 0x2944c18477130b 0x219425e85710ade 0x21da25ec9330856 0xbcc4c248778826) (w 0x17b42f7847508ee 0x10ac05285bb0b36 0x21dc25e85d70bb2 0x24ce4bc85b68b37)))) (q (q (q (w 0x17ba4bcc4751302 0x26162b8898385e6 0x26144bc881f1265 0x100c26849339302) (w 0x15a44b084db12f3 0x175c29780a51266 0x2962cd8877097a 0x17ba25ec475103d)) (q (w 0x220a2cdc57105f2 0x127c46f481f805e 0x24ce1cd83ec9107 0x262e17780bf04d5) (w 0x2636228845300bd 0x25ce22289730b9d 0x14f602d80590a79 0xa9a4c7c19704e1))) (q (q (w 0x9a24c8c24105b2 0x41c40949938326 0x131a4cac2b5055a 0xfac2d84997893e) (w 0x9a40c5800c9333 0x266e37386ad050e 0x24c24cec4ed0b85 0xadc2e6493189da)) (q (w 0x4a4082814e933f 0x268621788a08253 0x21ea4d1c7b10f5e 0x9842db49a58a92) (w 0x89415b8316934f 0x26a628f85950b9a 0x1eea4d5c16704a9 0x73415649a39346))))) (q (q (q (q (w 0x26be22e85e2935b 0x1ba4d1c9a30f6d 0x1eba401c3d91006 0xb240a749b1885e) (w 0x20841168317063a 0x17c41e3847708da 0x150c43d49b38bde 0x26de0bc8266936b)) (q (w 0xd1c27287f70019 0x15cc2fb49b98f66 0x26f619d84d09377 0x5d24dfc1630559) (w 0x14443da416182c2 0xb2c4c685da9383 0x271616585d69387 0xadc4d549c78f76))) (q (q (w 0x95a4d5c3170372 0x257a4e4c2b7013e 0x266c3bb89cb8472 0x8040ff8262939b) (w 0x196e344865a939f 0x2036026880d0c8d 0x1a4e8c83b0f65 0x274e30485fd8bfa)) (q (w 0x27561a384e509a1 0x26e24ebc14b0635 0x26e637386ad139a 0x1ef42a488670f65) (w 0x17a4e6c5430bde 0x16c416482c70736 0x13a411a85ab062e 0x1ab42a189cd0f6e)))) (q (q (q (w 0x25c24e6c2950e3e 0x8942cb497187aa 0x276e20b85be93b3 0x43c02f49dd852a) (w 0xc5c18c81f10742 0x277e16585d70bb2 0x1ec44f0c40f0b7d 0xa544ef87bb12e2)) (q (w 0x1ab44dc879d139a 0x13a42de49718e3e 0x25c614a89710f6e 0x16542e682c1044d) (w 0x16ac1cd85b0939b 0x124624885b293bf 0x204a4f1c5130b99 0x1c7c35682c9114e))) (q (q (w 0x1ed445488a78dce 0x1b9c35685430a8e 0x279607782ae9153 0x1856026867d0c29) (w 0xb0c16083d11019 0x20362e68593139a 0x173c4e6c10104ad 0xb7c40849e78586)) (q (w 0x2a4161825693d3 0x89c1e685968153 0x1a3430c864700de 0x20c4306860f0d16) (w 0xb8440685270152 0x20c2406c5e505be 0x118c2f345fb8bf6 0x98a4f6c2e113d7)))))) (q (q (q (q (q (w 0x1324f7c20f041a 0x172c16182c10886 0xb0c2e749f18b9a 0x1324fac44513e7) (w 0x27c44fbc5290a56 0x1bc30d868d0c1e 0x1c7435586e510fe 0x8e413c89ef13da)) (q (w 0x4f424349f993ea 0x32c4db84d293f7 0xecc3d9835909be 0x27bc23e806f0ab6) (w 0x27b4372854313f2 0x1a2c30c85cb0472 0x1aac38e89f10c1a 0xb7c230806e88fb))) (q (q (w 0x186423e85e50bc6 0x1b944f8860d0d16 0x11f64f6871d0d56 0x186c346860f13ed) (w 0x1aac372860d80de 0x8e44f789f50e3a 0x17240668256936f 0xeac1d9847f06b2)) (q (w 0x27b44fc89b708c2 0x118430640cd8472 0x3342f285e305be 0x27b438e86ab0dca) (w 0x11f623e80cd93ea 0x12142a184590be5 0x227a306c3d50b2e 0x150c18e85f3027a)))) (q (q (q (w 0xf544818593044a 0x8d44cf8316913f 0x26e43ce889f0f6e 0x4f430687b6913f) (w 0xc5c18c8225046a 0x1eec28f889e8c1b 0x26e43ce860d0596 0x17c42cd886e8c1b)) (q (w 0x8d418e89b3028a 0x1b9c38f860d0f6e 0x21be23685f08c1b 0x1ec244fc9c30f75) (w 0x1836306890390de 0x183c4e380a91061 0x273c11386470d1a 0x164c2cb850f03be))) (q (q (w 0x1d2438e86ab07aa 0x11d4410499f8472 0x267c3db85f10b36 0x24dc373871f0342) (w 0xa4c4cd877704e6 0x26e43ce87bd0c1a 0x121a306c7bd1206 0xb2c09e87bb1362)) (q (w 0x17ea410c317063a 0x11522fdc9ed13ea 0x176c18c810f0726 0x141c2fd87bb0596) (w 0x208411285990a1e 0x15442a785470f6a 0x1c7435586e50a86 0x1e741ea847b0c1a))))) (q (q (q (q (w 0x20864cd87771372 0x1eec24284610bf5 0xc5c18e82cb027a 0x164c2cb8225139e) (w 0xf5411c82791042 0x183438e86ab0dca 0x25c43dc89b90f3a 0x1ba2fdc99b0eee)) (q (w 0x21fc4f4482192fe 0x78c4f689f50bca 0x27e412a85cd06fa 0x1eec02f823904f2) (w 0xb2c16482c7027a 0x8d418b831d056e 0x1c7c35685fb0f6e 0x1ddc38e86ab0dca))) (q (q (w 0x25c43dc860d1336 0x17ee1a483c883c7 0x151c3da837708d6 0x240e3d983dd0a86) (w 0x1ed42a188a7062d 0x20a453c60d0a8e 0x52c0a3805f1206 0x1ab42e682b70632)) (q (w 0x147c2a486e70e3e 0x229c118822d0c1a 0x14d2481c1e30f62 0x263418c85db0296) (w 0x8c448187bb0596 0x1ab42a387b5114e 0x78c3d8860d0e3e 0xb2c4d487ba914f)))) (q (q (q (w 0x173a481c8a7062e 0x279c418497f8202 0x1bc30d868d0c1e 0x8e42f282df05c2) (w 0xf34287889f04f2 0x89411885970b2a 0x1c7c35688a71206 0x1e7438e86ab0dca)) (q (w 0x18344cd87771372 0x78c3d889710f72 0x5e425884c69063 0x16bc0d887b30a86) (w 0x26ac287816709be 0x9e41f485cd04aa 0x1eec02f80410472 0xb2c16482c7029a))) (q (q (w 0x8d418b831d056e 0x78c3d888310f6e 0x26e4373871f0d5a 0x266c3bb89710f72) (w 0x20c6454860c83c7 0xab2406c2391019 0x14d42eb489f838a 0x7740ed8254914f)) (q (w 0x18643458645044e 0x164c4e783cd00de 0x49c28882390b2a 0x1c7437289090bca) (w 0x894287859483b7 0x52c229831b0bb6 0x1ec40ed87b5114e 0x20343dd82cb133e)))))))) (q (q (q (q (q (q (q (w 0x1b9438f86ad1062 0x18340d0871d0d56 0x1d244cd877704e6 0x26e43ce81e30526) (w 0x14c4299805e83b7 0xfa40e2805e879b 0x18661e685af055a 0x17c04181eb1015)) (q (w 0x16c44ef85ab07c6 0x18643da480b89be 0x51c40587b30aa6 0x4f44fc87b10296) (w 0x1b9c38f86ad0636 0x25c43dc899b0eee 0x76c3db82350c1a 0xfa43d8480d8a86))) (q (q (w 0x17c28780cd0b5e 0xadc16482c70b9a 0x183438f86ad101a 0x1d244cd877704e6) (w 0x26e43ce81e30526 0x1edc11a89710f72 0x1762066c54303b6 0xc6c406c5d710f2)) (q (w 0x334418c7bb0596 0x1edc11a871f0d5a 0x11f43db40cd83b6 0x159c2b2808288fb) (w 0x1ed441489d090f3 0x8e4373871f10f2 0x186441d87b49053 0x202c3d9871f0d5a)))) (q (q (q (w 0xc6c0a581471052 0x8e4373871f0d5a 0x1edc11a847d0f62 0x9cc149874903b6) (w 0x25c43dc860d03c6 0x266c3bb89b90f3a 0x202e1f484988c33 0xb1c2e7805f0856)) (q (w 0x186415b82c9061e 0x178c22c847d0f62 0x9cc306871f0d5a 0xa4c3a4899b0eee) (w 0x1ee44dc879d03c6 0x3340ed87b712e2 0x76c3db82351062 0xaba066c71f0d5a))) (q (q (w 0x146c02641db8266 0x1a3430789f10a3a 0x27d42ab806f0c36 0x416082831883c7) (w 0xd7a23ec03d01c1 0x164a1afc347081a 0x1ab4006460d870a 0x13640c6860f8dce)) (q (w 0xb9c17480830692 0x98a30cc6e70e3e 0xef42d9461b82f2 0xeec2d843bd8b56) (w 0x52418f46e7878e 0x20c629785d69053 0x1ddc11c895f0f65 0x22a606682e510f3))))) (q (q (q (q (w 0x22a406685430c31 0xbac3de82d70bca 0xd2426c40cd819a 0xe4600f83908c33) (w 0x5d2094c0910251 0x7c19c4175803a 0x676017819c8673 0x5da0cfc02f033d)) (q (w 0xbc0cd4177803a 0x31e01680c68337 0x53a413c031104d 0x74c0fe414f8122) (w 0x106015804083a7 0x8da01fc02b007d 0x6c05941fd8126 0x8de04a83ee8167))) (q (q (w 0xfb21f7c09507e1 0xac02143ed812a 0xd2e018834a8087 0x24ca1f8c01f119d) (w 0x7a40b048a9812a 0xee008803a82c3 0xf6a1ecc08d07b1 0x4401b43db811a)) (q (w 0xe60088038806f 0xcda1ebc08d07ad 0xa41a14337802e 0xd0601483408687) (w 0x60a0c3c027030d 0x9c0c24183804e 0x2f601280bc830b 0x2c2113c08b044d)))) (q (q (q (w 0x2240a140b18026 0x50604481408287 0x8a2115c08b0455 0x9405d42298116) (w 0x2ee144898a804b 0x16da406c0911019 0x180400348cf8942 0x1e30180068c03)) (q (w 0x132301c6130099 0x185c02646118c22 0x184e30f806e809b 0x18fa037c62100dd) (w 0x1a3432046178d16 0x188634686668c3f 0x182a31fc68d0ced 0x1a24314460b8d12))) (q (q (w 0x180634486008c53 0x1a320c6850cd5 0x1a1430140078d0a 0x184e34286128c07) (w 0x1ba333c67d0cd9 0x1954026406f8cfa 0xb6016800c809b 0x3203dc07b0019)) (q (w 0x8400646558d1e 0xae015800c8043 0x32017c02f0019 0x1dc00640318062) (w 0x1e603c800c80ef 0x32335c6d10019 0x1b7c006466d8dd6 0x19f636c800c8cef)))))) (q (q (q (q (q (w 0x32342c6f30019 0x1b8c00646898daa 0x1a3637b800c8d17 0x32347c7070019) (w 0x1bbc00646d18dfe 0x1b66381800c8dab 0x3236ec6dd0019 0x2c041400d8df6)) (q (w 0x20e34980828017 0xda01dc0230075 0x8c01c40378046 0xee043803a8073) (w 0xe201bc087006d 0x640204039810e 0xfe00c803e8083 0x582021c0190085))) (q (q (w 0x3c32a4161803a 0x8634880208cab 0x19aa015c0190055 0x1a64041466b8d2e) (w 0x1a4e172886a8107 0x19da336c6b10cd9 0x1a8433e46778d4e 0x1a1635c86848cfb)) (q (w 0x1a2a344c69d0d11 0x1af4346468b8d52 0x1a3e366868e8d1b 0x1b5234cc6c50da1) (w 0x1b2436c46b18d6a 0x1b4635286dc8d93 0x20ca006c6c10019 0x7ac28646d582de)))) (q (q (q (w 0x5c441c46d98a0e 0x141c36c85408dbb 0xc401784d88dbf 0x19b421786b08dc7) (w 0x7c40f385088dd7 0x1b743cb46ef83fa 0x23c02146f38eda 0x1bee41287ce8def)) (q (w 0x1f8a37fc07d08f1 0x12da381c51f0a2a 0x151427f47078942 0x1e04484877e904b) (w 0x14543f4486b92a2 0x1f3c21787c29207 0x23fe25388fe9267 0x25c63a289510e85))) (q (q (w 0x1e0c3cb89510fe5 0x266e0ca84d89317 0x267e10d821f02c9 0x26a614280350351) (w 0x1d024d5c5150efd 0x1d0a13dc27d04f6 0x9ee13d875b050a 0x20424b8c9710eb1)) (q (w 0x26524d9c3d3079e 0x70c2854995839a 0x26de12082628387 0x26e614082790eb5) (w 0x11fc04c83a50ff9 0x109421184a3094a 0xb6c21685b707ee 0x1a7c38685e705ba))))) (q (q (q (q (w 0xadc4bd43a58dae 0x270e240813d0632 0x18dc0a080f30849 0x11fc240887d0c26) (w 0x1d343a580f3885a 0x24724e3c6d30e12 0x127c3d949cf815a 0x27c619a83f493d3)) (q (w 0x17e447789f7887a 0x129405780a70572 0x16dc12c897b0946 0x190431b49f98476) (w 0x18da320c14106ea 0x18724fec1410c06 0xb4c29a46298c52 0x16fa4ffc5d50bb2))) (q (q (w 0x8ec2db4a01852e 0x1f042b987c29407 0x27e2502c49f0942 0x1f1c4fcc1710502) (w 0x1abc37487210ec6 0x1c8c005866c8dd3 0x23404484848e47 0x282627085ba940f)) (q (w 0x16f2073c0e7100d 0xb6c4084a0b89b6 0x146415d8a0d85ba 0x179c2f185570a2e) (w 0x28461dc83ec941f 0x1712509c2d904c9 0x10b41fb45c5852e 0x1eda50bc0ad142b)))) (q (q (q (w 0x23fa50cc7b51212 0x54c0c34a1b82fa 0x95250ec1a9034e 0x9aa50fc2b902da) (w 0x12ac2db4a218186 0x289611985ae9447 0x289e39486f11021 0x28a61ea85470b25)) (q (w 0xa0425c8a0f12f5 0x1d6a507c1710942 0x1343404a2b92a2 0xe2c40746818a5a) (w 0x1d02516c4bb0ff2 0x11741d24a2f815a 0xe9611d87610ec6 0x245a518c4db0f65))) (q (q (w 0x105c5004a33885a 0x286251bc74b146b 0x286627a85531462 0x179c16b81711385) (w 0x28643da89ff0856 0x16fc20b874904fe 0x1ab43bb88450516 0x270e2f189510e3e)) (q (w 0x23a4420829712e1 0x23a44e349718b7e 0x270c2168971082e 0x179c16d82dd053a) (w 0x1cd450b80f292e3 0xb744b887b90dfa 0x273a4b8c5e705b6 0x105c3a589c384fe))))))) (q (q (q (q (q (q (w 0x1f1c3bc828b0b7e 0x8ec4a889710f5e 0x271e13f892e92e3 0x117411d89c3146d) (w 0x28c62a488009433 0x11743d78a190f8d 0xa2c4ed497192e2 0x285c3c2875713b7)) (q (w 0x1f243f8845d12a2 0x10924b8c9710f76 0x1ed44ff8a198856 0x5c44bd8a0f053e) (w 0x1aac356871f0502 0x1eec2f386e50e3a 0x1902507c3a50f5e 0x19c27d837f015e))) (q (q (w 0xfd41fb84810002 0x285c07985b70846 0x281c2f1823b085a 0x62f382db05ba) (w 0x4033c5b90dd1 0x8ec50f4001941e 0x203a27dc28101e7 0x1eba320c441087a)) (q (w 0x25c4000845d00ce 0x28d43ac4001874a 0x19e3de842d11d2 0x1f2c03389f90fe5) (w 0x1c1439e87710f7a 0x1f42000c0010d96 0x1d32033c7cd0a92 0x9cc13f85bf082e)))) (q (q (q (w 0x2b451a874c874b 0x5c41d2823b04b2 0x151c40043a58eca 0x41d287b08dd3) (w 0x1c162b084d0874b 0x23bc4b8c43313e1 0x129405780a70bf2 0x16dc27d82590946)) (q (w 0x1acc376823b02e2 0xe943e982810e4a 0x43d887650f7e 0xa8e15184248003) (w 0xadc1d2c17112f5 0x24d42ae8a2c8ddb 0x164a4fcc171093e 0xd6a507c52107a6))) (q (q (w 0x2640754a1f806a 0x18b430f81bf0552 0x28e6097831a945b 0x8ec15d80af04ad) (w 0x28f605689669477 0x2b451fca350d39 0x290e2098a089483 0x1d42522c333097d)) (q (w 0x21f423f4a47946a 0x27bc31480249493 0xcac1fa462984ca 0x292e05383f68657) (w 0x23bc320832b0c02 0xcae410861d0ff2 0x23bc320833507f5 0x16da1fdc8210ff2))))) (q (q (q (q (w 0x8340d14325864a 0x12843f24a4d8406 0x21c04581a8949f 0x8c01381a494a3) (w 0x295619983f894a7 0xc7252bc197005d 0x151c3e74a59844a 0xe241fc4a5b8fa2)) (q (w 0x297e2a987ce94bb 0x20ba530c2891441 0x91c2ff482f894a 0x17fe41785b70976) (w 0x221a531c34709b1 0xccc1ab4a6589ba 0x299e2a385e486af 0x2512524c4611491))) (q (q (w 0x6fc1544a69887e 0x29b627385c294d7 0x6fa537c0af04b5 0xa041d244fd89fa) (w 0x26431880ea94e3 0x8ec07982570c06 0x29d606180dc94e7 0x121227cc4f9037d)) (q (w 0x292443e844313fa 0x29de40787f908c2 0x1a6242cc8590d45 0x2c33e4a798016) (w 0x112c301867894f7 0x19e608f8a728897 0x29ce091811901a5 0x47608e809d01d5)))) (q (q (q (w 0x29f63d985490f6d 0x1ebc53fc42f1289 0x1b740004a6994d2 0x2a0e21a89449503) (w 0x2a163b28a7f0ec5 0x26c2540c0011502 0x29a400049b1887e 0x1f4c4ed874c94d3)) (q (w 0xa0413a8a690ef6 0x45428a8104fe 0x29a61c783ec8003 0x284a540c52b0b99) (w 0x14ac36a4a138482 0x21f41d983588dab 0xb7416d87f88767 0x2b411d891c950b))) (q (q (w 0x8ec15d88f4950f 0x2a260b4825891eb 0x2a12545c3590e31 0x1fe236dc2d90db6) (w 0xa9c0eb82090c82 0xaec4e642098556 0x184c33d8468939b 0x273611d89cc951b)) (q (w 0x9c547c1710349 0xe142404a918046 0xe042144a93890a 0x3942124a95884a) (w 0x34c05080bc952f 0x2a5a05ec0351196 0xee41f744318862 0x23d4079880e87df)))))) (q (q (q (q (q (w 0x9fc36e4a9784fe 0x2a6e15e88aa9533 0x2a761548169037d 0x1cb24d9c08d1365) (w 0x6fc32186150a12 0x2a7e0dd85430aa2 0x2a86009801504b5 0x19e641c86791539)) (q (w 0x166254ec27f11c5 0x8ec33c4aa3844e 0x19e630a8643057a 0xcda0aec15d09f1) (w 0x182c30844f98cb6 0x2a9615e8a708cb7 0xfda553c13d0905 0x18a404b809d0412))) (q (q (w 0x173204bc24104ca 0xafe15f82098a4e 0x149e22185250b95 0x1702554c5510bc9) (w 0x2844174aab89b6 0x5c429082590972 0x1c0411d8a97155b 0x2a5e14086c70e72)) (q (w 0x2832557c4650f91 0x2abc556ca85155a 0x1b1c39c87010476 0x2abe14088f509f6) (w 0x1e145578a610ead 0x1eea557c2d705b2 0x2ac6140823b139e 0xa0447a81430179)))) (q (q (q (w 0xa242088926817b 0x2ace3ab8927829a 0x184c3158637017a 0xb7416d87850a9e) (w 0x11ec2f389510bc6 0x1fc439c87010dee 0x287a05ec7ab0fda 0x28341e885930716)) (q (w 0xec41ac462b8bc2 0x18dc0a14a1f90fa 0x2b4465811b0c26 0x18ac2f285510f76) (w 0x11ec01a88f5143e 0x3cc36387390e02 0x10cc1fa41438502 0x19ec234880f065e))) (q (q (w 0xc6a234c6130ff2 0x295c26c4613828e 0x1b042ad87db068e 0x18ae2a182d90f02) (w 0x1edc0568a5d07ed 0x1afc37c862b141a 0xa0447a80f30e62 0xf9424e462b8bc6)) (q (w 0xc64168884f131a 0x1d4c0a6841b0512 0xb5c16c87810c56 0x1fb42f386c10e66) (w 0x1b94556462b8fd6 0x5c45288259015a 0x23d411d884301e6 0x178c2a7863784fe))))) (q (q (q (q (w 0xadc18c467b8bce 0x1ddc0a68289074a 0x2a1250fc2810e92 0x9640538a530bfe) (w 0x153c50f817114a2 0x179c4a885e305ae 0x287e11d82811086 0x294e19a85211249)) (q (w 0x28ec12c880911dd 0x29ba404c23b01e6 0x19ca52ec23b0576 0x8443774a6f809a) (w 0xc6418e82d31026 0xb5c2a187e50512 0x179c2f189091316 0x1d540a687370d8a))) (q (q (w 0x414e867b143e 0xa2452c8a1c8cf7 0x2a5c3ab8039029a 0x18743fc860b0c76) (w 0xb6c3c285490a9e 0x25442f182d705ba 0x1ce43f882810bce 0x4315867b0e02)) (q (w 0x7fc114462b869a 0xe433dc1a9034a 0x29c2ff86090c8e 0x1edc0b88259015a) (w 0x1be41a6823b09f6 0x1bbe3f582810d7e 0x234c45389590f69 0xadc38f86ad081a)))) (q (q (q (w 0xa0422c8171074a 0x24404a849a8e03 0x229c168898c943f 0x9c4044a5993fe) (w 0xe425184a5034a 0x203c05686090b6e 0x5c45298a5104b2 0xd3400087011476)) (q (w 0xa0427d823b1086 0xf941bc86de834b 0x53420d849b07be 0x151c3f38ab10eae) (w 0x69455785e50a86 0x1f920d2c4590002 0x10344698a59119e 0x69436287370fe2))) (q (q (w 0x431584590dde 0x129440441a58476 0x20d4219862b8946 0x1be43e287b7122e) (w 0xa040b887310d7e 0x1c0605687b68ddf 0x1bbe3f586ef0f4d 0x24404a84890939)) (q (w 0x249c3a44489943e 0x1b4a50fc7770c6e 0x203c50686db124e 0x5c431b8a5314a2) (w 0x8ec4218a1f1476 0x153c37b84fb0502 0x18de2f389510bc6 0x262c49389c70ea9))))))))) (q (q (q (q (q (q (q (q (w 0x1bdc11d8001053a 0x1d5449387828da7 0x1ee236dc27f04ea 0x431b81710da6) (w 0x249421588fa8c6f 0xe941998917056e 0x53414483188da7 0x271e0b88a509317)) (q (w 0x2aa2528c33311f1 0x28ec2344a9785b6 0x2340458596955b 0x294c31585b6955f) (w 0x210c370879d02e2 0x1b4c3d7462b8476 0xcc449246d38502 0x1fe415d880f0a42))) (q (q (w 0x8ec42186e5074a 0x2ab414089c709f6 0x11ec1da86d308ce 0x2a5c27d823b1086) (w 0x1b4e1408a91138e 0x11a443e83b112c5 0x8ec421847b1476 0x1eba234c4fb0502)) (q (w 0xb742348a1f08ca 0x18ac36985e51002 0xa0454889c7152e 0x294c40744698dee) (w 0x2aa2315c0f31476 0x1b0c31587f9150a 0x119c23287350dfa 0x11a436d87b90f8e)))) (q (q (q (w 0x11a637b80010c6e 0x8dc05a83b90815 0x1e141cc82d904ca 0x104449384970936) (w 0x11640a18757029a 0x1fc43d580bd0502 0x8ec00086ef08d2 0x296205ec1a50dee)) (q (w 0x1c3c0a1c9ff08a6 0x24243b441a58d42 0x6963b58001034a 0x1da21dcc66f07ad) (w 0x10344698a59119e 0x1c3c11d81a508b2 0x2f43b780010d42 0x11a605683f8834b))) (q (q (w 0x1d043b0862b8666 0x1d7c37b8a2b124e 0xfe4053882e8c6f 0x119423387f90b6e) (w 0x1d8454b83330ec6 0x40d2875f0c6e 0x1b5c34f870d0476 0x256205ec0bd0ed6)) (q (w 0x2b43da41a582e2 0x291c0b8827504b2 0x96231bc8410efe 0xa5c3a9823b0e02) (w 0x1e0413a81710b7e 0x1dfa34fc40f1082 0x12243528143034a 0x50c52086ac8da7))))) (q (q (q (q (w 0x12240b8863704b2 0x210436988010a8e 0x210436982750476 0x1eea31bc69f081e) (w 0x1d5c1398259015a 0x5c411d8a350b7e 0x2f40008637081e 0x1da4374875a8c6f)) (q (w 0x1a8438781431082 0x18dc3b7876b081e 0x1faa05ec001017a 0x22c0d34637954a) (w 0x2734516469f810e 0x8ec15e8257128a 0x3cc34f81870c72 0x1c7234fc83902d2))) (q (q (w 0x8c50e46d39506 0x163c3088a0d0c76 0x25142e689cd0a4a 0x210c16d82d9057a) (w 0x153c2a480f30476 0x3cc369869e81e7 0xb742f189090a92 0x1d52079c2db05b2)) (q (w 0xa0413f87831442 0xb5c16c80f304e6 0x3ce05e86370bce 0x1b7413f84110ea9) (w 0x185c2108a6a8b1f 0x178455788ef0cf2 0x273411d82bd1542 0xa9454f85e48843)))) (q (q (q (w 0x149428981690842 0x95454b89cd0a1e 0x25142e682bf1542 0x5a615e823b0502) (w 0x18dc0b4829d0de5 0x1a641a2800a857f 0x10c17782ed0816 0x1e0c36d8a210186)) (q (w 0x9cc13f82750eaa 0x5a439b8459057e 0x2a743aa42bf8c6e 0x19e63dc84110843) (w 0x18dc15f81690b1d 0x3ce05e800101e6 0x16620b4c8410f01 0x9d40b442bf8a3e))) (q (q (w 0x2a643a941698dba 0x5a654d8169083a 0xafe046808b057d 0x2f4000816901e5) (w 0x5a654d876a81e7 0x5a22c7c40f1081 0x68a05ec0bd01e6 0x10a20b4c1870452)) (q (w 0x18de2f1829f075e 0x1ebc31b8a951419 0xa7e14f82b90576 0x18de3a4898b0eed) (w 0x1b9414f82811085 0x262c3ab429f8476 0xa7c1d2469f8f0a 0x12ea14fc71d0502)))))) (q (q (q (q (q (w 0x283441784b90716 0x2843d78465150a 0xae431b817104b2 0xb5c11d82b70576) (w 0x1b9438e828105b2 0xa0414f83a50d56 0x5a214fc7b90002 0x18e432384a5093e)) (q (w 0x2a4405385ff0b6e 0x8ec0b8884304b2 0x162c15c81698502 0xa041d282db05b2) (w 0x18de1f4849c8bff 0x10a369c2810dd9 0x44424e80e107d6 0xc740f782d50226))) (q (q (w 0x1d52021c14d0512 0x1b6e3c1898b1386 0xfa424e814d0841 0x1b6c15b884f08a2) (w 0x17fc36287370fe2 0x2f411d8001053e 0x263214fc2d905ae 0x14c356831b0466)) (q (w 0x5a416b85d9091a 0xb6c16c858b09f6 0x108436d87b88843 0x108616c82d70476) (w 0x1fc427d81690f75 0xb6c16c858b0842 0xb6e23285e282d3 0x234043835b0e31)))) (q (q (q (w 0x8ec36986788843 0x414f8169056e 0x20ec3bf4169817a 0x2104352877d0286) (w 0x220424482d90476 0x232c3d5429f881e 0x2b414585c309ce 0x1a7c18c813d081e)) (q (w 0x1e143dd828b05ae 0x2aca2ffc29f05b2 0x139c37b892904fe 0xadc207828b0b86) (w 0x5a414f87850bfe 0xb6405e823b0002 0xc640a6875482d3 0x5a214fc2730502))) (q (q (w 0xa7c1d245ff9532 0x5a415e82d70bfe 0x1584269429f8002 0x1a7e53887548cf3) (w 0x226a369c23b1539 0x53407046db88ca 0x17fc021869e8ddb 0xb5c2448a710f06)) (q (w 0x171c14f82bd05b2 0x2f4000829d02d2 0xa7e005802c8087 0x10c54c84110d3d) (w 0x10e0b482bd0002 0x5a6050823f04ad 0x17fe0c9828f0369 0x1a7e132820b04cd))))) (q (q (q (q (w 0xec4377c1270ff1 0x1c0610588908de7 0x147c2c9834f096d 0x1bca1a7c549093e) (w 0xc841a046f3901e 0x198c25b83b111a7 0x127c28f8aaf0c0a 0xa42f28701024e)) (q (w 0x15242f183b1069e 0x181601486f2869f 0x127c2a4834f0989 0x129411e85b6869f) (w 0x1c061608a808de7 0x1ac2402c16b1009 0xcda358c7270016 0xbdc156492986fe))) (q (q (w 0x262e2da825492c7 0x5640de49cd8972 0xfac1b34205840a 0x28ae2738368943f) (w 0x35a516c173120d 0x6c00c8145017e 0xcd419688069483 0xd941f78368900f)) (q (w 0xfbe00f801900ae 0x1a12523c52f0a0d 0x10743764a53869e 0x29ae27086b894b3) (w 0x19f2540c4170b89 0x2a5614a8a83923a 0x29d254cca530019 0x20a53ac01b0032)))) (q (q (q (w 0x17bc23b847505e6 0x2a86450800c953f 0x17e2436c17110d9 0x6e2556c4a3094a) (w 0x4cc1584ab1846a 0x5c425c41338272 0x6400e8ab08563 0x2ace0a6831c9563)) (q (w 0xfd255ac171120d 0x2992257c5b7095e 0xfcc12c4a658ac2 0x2ae64928171156f) (w 0x16dc55dc4b307f1 0x2afe25785ca957b 0x14224c3c2f5130d 0x181444a41cb8396))) (q (q (w 0x17942f1868505be 0x2400785430ac2 0x27bc2f246058d2e 0x2b0e3fc8ac185be) (w 0x1732562c019124d 0x15fc0414ac7857a 0x88e11682229593 0x2b2e2a784610bc5)) (q (w 0x640a6841b01b1 0x153c2f44acd8036 0x2b3e21583f68bd3 0x27aa568c28311c5) (w 0x90441d49eb85ba 0x2b5611c883a95a7 0x242be86850d4a 0x2b5e04185790d7a))))))) (q (q (q (q (q (q (w 0x1a1256cc2cb0559 0x1af411c80091076 0x1a9456b857f0af6 0xbd423985f08d7b) (w 0x1af64c386bc95af 0x1af454f4adb8bda 0xc8c1b946bd95b6 0x1a7452c86c4953f)) (q (w 0x64139827704f2 0x643764adb8036 0x111c2e546ed8036 0x2b7e004860e95bb) (w 0x2a0a570c2970dd9 0x2b424f86b910ce 0x2b7c0048ae10d12 0x9042078adb0b6e))) (q (q (w 0x243364a838d4e 0x2b8e50b860e95b7 0x2a0c35a8adb147e 0x16da541c0090d4a) (w 0x27bc05b87f9105e 0x17944398265024a 0x1a5c348800f12a2 0x1b3413e82d90482)) (q (w 0x25a56dc0090d32 0x3c4f585e510e6 0x25e16c86970d22 0xccc48b838d097d) (w 0x2b3425186a91012 0x98c05a817b0b6e 0x1a44007817104ca 0x1ad416c82410d2e)))) (q (q (q (w 0x1a6413c8adf012e 0x2456d869d0d9a 0xa4c4a780d69013 0x1ad40a688090d42) (w 0x9e434e8adf012e 0xb64541869915b6 0x6400486a70482 0x1a9435e86cd0036)) (q (w 0x1a6609880ee812f 0x2d413282d7055e 0x1a9413c823900aa 0x2792404c0970596) (w 0x6c40bc826305ae 0x1a9402a8019003a 0x27924a7c0970596 0x35c0a2894f0616))) (q (q (w 0x15400d80191012 0xb2c35282790472 0x1ab200dc293012e 0x193a404c42b11d2) (w 0xe244a7c2c50c06 0x3c47483f90206 0x7844f2c0ad0d2e 0x8e405688e304b2)) (q (w 0x38c1574a8384f2 0x11742f3842505ae 0xa74541860e81c7 0x1b2400d86890012) (w 0x6e35280970012 0x16ac26f895f0d09 0x14a428a868d0c0a 0x172c38082c30a1e))))) (q (q (q (q (w 0x181611c80090b9e 0x1812541c0091541 0x1b343528a83046a 0xda2302c01b0d7a) (w 0x7c00c83eb081a 0x2427586eb1507 0x2b3600486ea9543 0x294a56dc2930dd9)) (q (w 0x640048365068e 0x13945294ae5803e 0x34566840d15ca 0x992529c0091542) (w 0x82205cc2e10172 0x18ac30742098582 0x2456d86891543 0x1a72566ca530d52))) (q (q (w 0x1ab43158adb8822 0x6c5668a530d52 0x1bac30286bd0d9a 0x6e004801b0c0a) (w 0x242e48ab90c1d 0x9e40b8823904aa 0x172c2578ade8c0b 0x26407446eb8472)) (q (w 0x181630286ea94a7 0x2494375c3890b95 0x4942f34acd8a52 0x183a56fc2e104ca) (w 0x5c412c8009015a 0x2449d86c895cb 0x17e4053860e9277 0x24ec15884a50946)))) (q (q (q (w 0x8e4348800f04b2 0x1a46004817104f2 0x141c1bc83bf09b1 0x15e02b852f0ac2) (w 0x166443e835307ad 0x2423d8057001a 0xe4056833680af 0x113a1ebc6570c0e)) (q (w 0x504243848508ba 0xf5c4d4833306a6 0x1a3456f80570d6a 0x28b40bc84a30d72) (w 0x68c1588925126a 0x12c0ee81e50352 0x96412a80ff058a 0x1b240b882790472))) (q (q (w 0x19bc32686330012 0x1b2416586910cea 0x15e14e80090c0a 0x19f21ebc5571041) (w 0x1b34004801b00ae 0x6e04b86a50d7a 0x1a8414a84e91561 0x15e1a786c1106e)) (q (w 0x10fc35a840f0b85 0x2ac4006851f0b96 0x113e004829509c6 0x1ae422788370cf9) (w 0x1b1435e86cd00ae 0x15e35280090036 0x341f7834f14d5 0x2420f8ae114da)))))) (q (q (q (q (q (w 0x107457043ef852e 0x245c21f86b5089f 0x15c34e83ef0d52 0x6c36286bd0d9a) (w 0x1aa202bc0090c1e 0x28fc20986ad147a 0xfbe16585d90856 0x1ab40568a950b7d)) (q (w 0x1a2413b82390012 0x1b1435283ef146a 0x2402b86c90036 0x4f424b401b812e) (w 0x21cc5464057819e 0x138c2e040978bce 0xfbe2518600819f 0x1312302c57d1591))) (q (q (w 0x10d41fb46338762 0x1a4621a85ce8ceb 0xc52122c2450b6d 0x672352c289029a) (w 0x30c44746b9843e 0x179a360c2890d7b 0x1bb249dc1190236 0x2b1400d46ed8836)) (q (w 0x28fc1418688947f 0x288400d4a3f8012 0x179c22e866c94d7 0x2416b82f10d9a) (w 0x9cc5358a958036 0x28fc35a82830d3a 0x7427185fe947f 0xfe22ffc01b0032)))) (q (q (q (w 0xccc41a8a6b84a6 0x1a1424f84ed0d52 0x1a722ffc0090bfe 0x16f2562c27f0186) (w 0x28fc36282730bfe 0x2b24562867c9593 0x24139801b04d6 0x1a742278000958b)) (q (w 0x16f42ff867d04fe 0x1a9c2ef800904e6 0x28fc362801b05ca 0xf1c041444f958a) (w 0x63c2f885ef0bff 0x6c13982f104d2 0x2430286b88d8b 0x9a452086c50bde))) (q (q (w 0x181600d827305e2 0x1a8436281370be1 0x9ac302868904fe 0x6c22786cd05e2) (w 0x1ad2227c00904e6 0x113c3074605952a 0xf8c2d4444f8012 0xca425184ba8d43)) (q (w 0xf2c11285ac8d73 0x24742da88348d8b 0x21c412b4a3f82e2 0x290621a83f490e3) (w 0xfe435a80ad15b5 0x1b342f3866d08ba 0x2400d82d705e2 0x2a5635486ad0666))))) (q (q (q (q (w 0x30c562c62b0d11 0x2400d8a9504d6 0x21ba54ac6a90d5a 0x29d45624ac985e2) (w 0x1ab4004801b152a 0x181451046a98d52 0x87c2ff46058036 0xbc446282690bde)) (q (w 0x1bb430245ff8036 0x84c18e46058d52 0x11ac1b080830916 0x6413582690812) (w 0x1164489801b003e 0xf7c4048492803f 0x20e00d82ed0106 0x1ab40568acf00ad))) (q (q (w 0x7c041826b016a 0x1a24354844f0036 0x7e354840d0012 0x6b435383a50cf9) (w 0xc6418e82b70596 0x7c177814704d2 0x113c30280090036 0x17fc09b826a80af)) (q (w 0x6c041c2f1118a 0xbbc062826a8bff 0x6b447846ad8036 0x6b611d800111c6) (w 0x183a376c2cb0631 0x9a437686a7035a 0x17fc00486890036 0x1a1202ac055029e)))) (q (q (q (w 0x13ac272800d109a 0xb5c17286a70002 0x181402b86ad00aa 0x24354844f0036) (w 0x1a1202ac5ff0d9a 0x4a418c40579122 0x1a4c1658131003e 0x181400d82e5111e)) (q (w 0x3200fc5ff0d9a 0x2ac40c9817900ae 0x64004801d036a 0x2b9433e40198036) (w 0x7c353823b0032 0x1b3402a86050d12 0x113c00486c90bfe 0x7e54186b4803b))) (q (q (w 0x15600e844f0db9 0x8a410182010bc9 0x27d40d186150c96 0x3c0b88acd0e02) (w 0x5e400f80578d2e 0x15433b82e504d2 0x1aa4227801b0012 0x16ba00fc58b003a)) (q (w 0x87c10986b507d6 0x9a40bc819d00ae 0xac433b850f05ca 0x1374342849f0dba) (w 0x113c00d858b003e 0x2433e801d0d52 0x197455c8336803f 0x249402685b50946)))))))) (q (q (q (q (q (q (q (w 0x40c3808acd0562 0x1a5c00788a10b9a 0x147c354834d089e 0x19f400f800d003a) (w 0x139454c400f8012 0x24007801909d6 0x1b32007c01d0d52 0x3e00d800f0106)) (q (w 0xfdc0f285c913c9 0x9742da823b0972 0xa1c33e817104b2 0x113c00d8009015a) (w 0x167424c4019801e 0x2400c860e803b 0x662bb81ca8013 0x3c00482890d39))) (q (q (w 0x13a42e140098036 0x6e0568a3e801f 0x9ba00fc4191411 0x8f412c4055850e) (w 0xb944c9405782d6 0xcb44024083850e 0x5640c24131866a 0x50a0cec2ab02b3)) (q (w 0x1b8c34241438012 0x13620d6c5430a92 0xea437741cb8ae6 0x113e13c893c8407) (w 0x6b22ffc10f029d 0x2440a41ad8012 0x14d600485348c0b 0x17a33ec0091025)))) (q (q (q (w 0x24427405f8012 0x1a7600488968d2f 0xf3229fc0090a7d 0x244c643cd8012) (w 0x1aa6004880c8d4f 0xc2356c0090dc5 0x2401740318012 0x1ee004807a805f)) (q (w 0x1da016c0090059 0x2403c40778012 0x1ad6004899480f3 0x295a366c00913fd) (w 0x2445346e38012 0x26004829e8ddb 0xa7e385800b0d11 0x200413185431165))) (q (q (w 0x12c44c5468985b2 0x91412186008ddf 0x20161f5849c848b 0x1b42404c2350b65) (w 0x260a406c7130016 0xbd42f848138afe 0x213e29488fc902b 0x17642ea82cf0d39)) (q (w 0x1a7416685d6912f 0x229e44b84530d4e 0x11fc08f820f1005 0xccc21285e71492) (w 0x11744d783f5066a 0x91e12385b69007 0x13741f583f106bd 0x135c10985ac9167))))) (q (q (q (q (w 0x11ac1e448e38ada 0x4ac20548f18ad6 0x23c4406846f092a 0xce41c8839f11c6) (w 0xd1c206835f1166 0x17a1c8c3eb09ba 0x16da1cfc3a10226 0x80455448b38962)) (q (w 0x23c628884fe91c7 0x96247ec2350b55 0x2a2249ec4bb0b6a 0x2504389498d847a) (w 0xb524a0c2390476 0x23b24cac31d05d6 0x252a476c0930122 0x254049850f0a2a))) (q (q (w 0x279621a85ca9297 0x12e24ffca6f07b1 0x25fc12e4a098a2a 0x14a42e5497f8586) (w 0x2396472873e94af 0x1c2c38f862b0e35 0x12262448411081a 0x29be1d483b50b25)) (q (w 0x179253ac2871325 0x382541c55105be 0x244047804f0166 0x111c19783f49513) (w 0x2a6622485ce952b 0x6e40db815f02e9 0x2ac629188ee9553 0x147c39984db12b9)))) (q (q (q (w 0x143c27388ea9573 0x152439985af0b62 0x127c04a80930a86 0x2444ab831c812b) (w 0x8e44e748eb8126 0x1c4c38789578e16 0x9cc1458295052e 0x1c4a04ac09511d6)) (q (w 0x9cc145829712ae 0xb2c05e871691d7 0x24c04888eb063e 0x1cac433870f0bbe) (w 0x23ac2de4957812a 0x219c387895709b6 0x1fea475c0950e56 0x1cac475873b1572))) (q (q (w 0x1c7c2448727012a 0x210451a80c6812b 0x23ee02988fa91d7 0x35a4abc49f096d) (w 0xadc04f831512ea 0x244047844f04b2 0x1c4a4bac2390126 0x273e4a0823914c2)) (q (w 0xa2406180b301ad 0x2ae6048808f009e 0x2d418a89c901ad 0x5e4131826705ae) (w 0x59c0b8870f0362 0x24c048808f12ea 0x25439b8279139e 0x1a7c43f87f884cf)))))) (q (q (q (q (q (w 0x189c31a80250282 0x2bc05385b7105e 0xa4c387817104b2 0x1c4c13c89ed04ce) (w 0x1b3c04286951572 0x25439b84890e4e 0x5064e7871f0192 0x24414382e50629)) (q (w 0x24bc38f42678126 0xb2c02985d88c6b 0x2e454187f892eb 0x99c18d87131282) (w 0x173422182b7101e 0x21434a851f1142 0x27d436780930122 0x1c9c141873b0e02))) (q (q (w 0x250604a87370912 0x272611c80b91585 0x110c133880f0e26 0x1a542e685cb056e) (w 0x27d414186cf010a 0x27224e7c4890e4e 0x272614186cf010a 0x15742f2820b132d)) (q (w 0x132c0b581828abb 0x29cc1a983510976 0x118c24285e707b2 0x1bbc2ae87f9027e) (w 0x99c4c982b70e56 0x2724389828705ca 0x185440786730c7a 0x25044e78529009a)))) (q (q (q (w 0x68436780850d2a 0x25d439d870113ea 0x1c9c0a0870b0506 0x99e04a87370912) (w 0x5e41d980cb0365 0x221c18a84d30e36 0xb8c4ae85cd056e 0x1854399865309be)) (q (w 0x110c39585430a9e 0x292444d85e305ae 0x1b4230887310fe 0x27d4380826700d6) (w 0x1a5438b89750e76 0x1c9c0498091010a 0x1b60a0870b0912 0x153c46d84df0e65))) (q (q (w 0x25442f1872b0e26 0x24c04784611136 0x1ff2065c4890e4e 0x1ae40a88a970142) (w 0x5d438d873304b2 0x240427284df02ce 0x14434a828711b6 0x1b3c049808f010a)) (q (w 0x8ec0a0870b0506 0x1cdc03680cb13d6 0x5462448727012a 0x18b431d811d0339) (w 0x11744f787f90c3a 0x25444008265136e 0x1cac0a8871305b2 0x8ec0d086cf010a))))) (q (q (q (q (w 0x1c2c14188f513d6 0x1cdc03680cb0282 0x257c2448727012a 0x1212036c06d0476) (w 0x27e41ec813f08c6 0xc8435c84c50ab6 0x13411f85f90ce6 0xd3c37985b711de)) (q (w 0x21434a89f50e02 0x1c2c24487270d9e 0x211c1c5849f0282 0x1b4387893502e2) (w 0x4fe16585dc8197 0x143c065873b00a6 0x438b870f126a 0x32e24485df00da))) (q (q (w 0x1c3c2da88fb0561 0x1b400087170596 0xa0c31a84890bbe 0x1c3c0b881410e16) (w 0x54604a873700da 0x9642db80a107dd 0x184437981710d9e 0x27d4036870f159a)) (q (w 0xa0c0a8873b0e02 0x122439381410e16 0x1a5404280950e6e 0x1ccc4be871a812b) (w 0xac4300851f0d72 0x184404a85b5047e 0x27d43808acd0de6 0x21434a81510e76)))) (q (q (q (w 0x5c424487270d9e 0x32c395806d0e1e 0x21617888d480db 0xf5404ac5110b25) (w 0x12940a984b88197 0x1d450a87228283 0x1c7c056807300e2 0x23b2038c4890e4e)) (q (w 0x17ba039c717056e 0x252c399407585d6 0x546036873f0a3e 0x14c2ea850f1221) (w 0x1cfc48c872f0942 0x29c4e9415380da 0x295425284a3006e 0x1b3c34a88df124a))) (q (q (w 0xf541ad833300e2 0x143c19984890e4e 0x54c39980530baa 0x5c44e641538e3e) (w 0x676036873f11ce 0x3820d9c06d11c9 0x1c2c048808f082a 0x8e4438408f80e2)) (q (w 0x9a2133c09f0e26 0x6cc13343218316 0x1cfc4738053011e 0x1c4385829300da) (w 0x143c15b819c811f 0x1c3c02985d50bb2 0x1cdc0a9871b011e 0x1b7403985cc80a7))))))) (q (q (q (q (q (q (w 0x1ce0a8806d0e7e 0x1440278995063d 0x1c3a027c0930122 0x1c2c027829300e6) (w 0x1cfc473873b00e2 0x13e39b805300da 0x146038870b082e 0x1c438582971511)) (q (w 0x226a027c04f00a2 0x10bc23f405188c2 0xb644db405388ba 0x1c6005802e80db) (w 0x1ab2039c04f103d 0x1a12047c04f0016 0x572048c04f0016 0xc8c494409383b2))) (q (q (w 0x54e046820282a3 0x289a0aec4a111e1 0x2244aa419d8d6e 0x7662ef80008367) (w 0x3ca098c0150261 0x68402140f38bbe 0x80e2da82448087 0x9162c080810b05)) (q (w 0x2f2133c5191459 0x68407940bd8bbe 0xece120868881e7 0x9c21f7c9b10b95) (w 0x20340178489805a 0x160602784770016 0x87c038c04f00e1 0x18d601e81b68b07)))) (q (q (q (w 0x209a342c03d0371 0xe5c19c4689826a 0x1b2219cc36506ce 0x126a1b2c04f0016) (w 0x15ec2f74695829a 0x11d42bc85ec8d93 0x1b3e2bd89828af3 0x160a364c2fd0d91)) (q (w 0x10d43df4137826e 0x22385c9b10f62 0x5c43ae4009809e 0xfc1f88a2a8e1f) (w 0x29b42498297052a 0x1c4e02783eb0832 0x108c10783af11b9 0x5da38bc5e70bc6))) (q (q (w 0x1ca111c15f0446 0x63c46a471b8786 0x52c1e685ae8e3f 0x164a393c04f0916) (w 0xedc534472b8796 0x1a9c34b85da8e5f 0x16ac2d4823307d2 0x8cc18f4733809e)) (q (w 0x1cee27585b28e6f 0x109c211812114a5 0x109e30b88ee8243 0x200a31ac4eb0c69) (w 0x1cfe4d7842d0a92 0xde23fec4e5107d 0xa5400743bf877e 0x200e0b884ba801f))))) (q (q (q (q (w 0x134a0edc13903b5 0x13c13684d50d12 0x20360278a7a8d13 0x207e02785350a11) (w 0x8da41fc0c70815 0x211e24b849b0732 0x3ba438c04f14f1 0x7cc0ba487f820e)) (q (w 0x23962508a0891b7 0x5cc41981e504a9 0x1816027860491cf 0x19f229ac04f0a69) (w 0x13c02f467d809e 0x209e027882680bf 0xfa020c04f0081 0x13c34b403f809e))) (q (q (w 0x1a76027869c8d2f 0xf3229fc04f0a7d 0x13c35343cd809e 0x2e027800a8d4f) (w 0x1b3235ac04f0d69 0x13c37646cd809e 0x50e02781428ddb 0x229a44bc04f112d)) (q (w 0x13c1cf48a7809e 0x179443988dc809f 0xb24163805e873f 0x23762bf85ee858f) (w 0x4e423882f30015 0x2a476c5ed0bde 0x153c16d41c98392 0x227e166889e85b7)))) (q (q (q (w 0x17ba136c19304d9 0x137c40448f185ea 0x2406144888e91f7 0xaba1ebc55907ad) (w 0x7c402f89118212 0x7ac15649198742 0x246418d810f00be 0x84c0fe41eb8742)) (q (w 0x1ecc04187609233 0x37a494c78b0eee 0x7b40fe49418dee 0x252e142895a83db) (w 0xa16142803501a1 0x224aac5690be5 0xc24adc5770aea 0x8542d7495d8016))) (q (q (w 0x1a263448a7492eb 0x9b24bec2e5055d 0xbb44ae426d850e 0x9c24aec34905de) (w 0x9ba4c1c0c505de 0x63c1374993817e 0x30c144826e932b 0x1224204899a84df)) (q (w 0x1c20ccc19904e2 0x39a244c47708ea 0x182401b40e581ca 0x1826060800881cf) (w 0x6da461c3eb1185 0xc724d8c23509be 0x273611689c985da 0x12724e7c51f0971)))))) (q (q (q (q (q (w 0x1a3a1cbc397073a 0x11bc235839d8016 0x1f7c21a87c08d1f 0x206611c881893a7) (w 0x12ea4fcc1a50ec1 0x2ad43b54a098942 0x247c3b74a278fc6 0x200c3b84a2b8fbe)) (q (w 0x1514253892c9007 0x1ed425387b2945b 0x131e25384c694a7 0x37406f810b0165) (w 0x42e11d88a481bb 0x1c0c3f385110fd9 0x29a60e38164914b 0x29b63f488f90fdd))) (q (q (w 0x2ad253cc7030b99 0x9e43c34a7b8a2a 0x1fcc079876c9513 0x2041804ab58f2e) (w 0x25d611089749573 0x1ef255cc07f1571 0x1e6a561c78b017a 0x4d40044ac58002)) (q (w 0x1f6c2a987e295b7 0x15242a387d895c3 0x8bc2d74ae195c2 0x2b9e16c877695cb) (w 0x1df2574c34f0f01 0x1e52575c79112a2 0x2bac2a4878112a2 0x9e4141874295d7)))) (q (q (q (w 0x23c4cd86ac95db 0xfe408083f48d5b 0x41608381049337 0xaa41538207037d) (w 0x165c0ef8592820f 0xb40178054837f 0x1564848794805f 0x1e4a0efcaeb0bc5)) (q (w 0x2f43ca42a7817a 0x21ac02a87928553 0x21ae534800a80ab 0x1dba534c55d1021) (w 0x6943ad4aeb82e2 0x2bc60ca800a95df 0x2b920d6c1ad0bc5 0x2b842f14ae58ae2))) (q (q (w 0x1d9c2a9876895e7 0x254e4a9876895eb 0x2bde1dd83c70b5d 0x136257cc1710ec1) (w 0x28a257dc2190436 0x14543c94a298a22 0x2bfe25087e695fb 0x1da2580c22f0635)) (q (w 0x1dda581c707124a 0x161a582c77b087e 0xb42054b07878e 0x53414d402d8062) (w 0xc6a584c31b062e 0xf543ce4b0b891e 0x8e44974b0d8f62 0xb9c5804b0f84ea))))) (q (q (q (q (w 0x2c4620886949603 0x16ba589c2710da1 0x2b842f24b158ade 0x46e08d80d2962f) (w 0x2c6615e823b0549 0x1dda08dc1250235 0x9e43ba412584f2 0x1e442a987929637)) (q (w 0xfac2068492963b 0x230e0a688c2963f 0x295a590c3ad153d 0xb0c54c4a578886) (w 0x2c8e14089c69533 0x2c9601480270995 0x1bae29486eb12ad 0x121a593c38d096d))) (q (q (w 0x82c0d14b2987b2 0x293652685e50402 0x1e3a595c66f07b1 0xe9c2624b2d8002) (w 0x1fe41ec890e874f 0x243e026880f0ce6 0xa4c597c14d063d 0x2cce38088ee9663)) (q (w 0x16dc59ac24f07f1 0x2ce611d878e966f 0x70a017c321005d 0x1c9a0e1c3cd0ace) (w 0x28e2393c22f0ace 0x52434e4a398272 0x1eea59dc5db063e 0x59259ec7b7069e)))) (w 0x9e44794b3f839a 0x2d061a787d091e7 0x17345a1c24b0b6d 0x168b)))))))
set_option maxRecDepth 65536 in
private def yy_delta0 : List (Nat × Nat) := [(0,0x7f038015003b),(3,0x322042011004800c004),(4,0x6702b813c097),(5,0x6702b814609e),(6,16107454576),(7,0x7c83c41b00a9),(12,0xec075839c1760af),(13,0x5502480e0052019),(14,0x3c41de0ed07083781b80a0),(15,0x7c839c1c20c9),(16,1327111),(18,0x11600f006002e012),(21,1327241),(22,14899937442),(23,0x5f02e016e0a9),(24,1630370),(27,0x8400a0030009),(28,0x840120030009),(29,0x840120050009),(31,11275534473),(32,13423018121),(33,0x1fc0f803f80fc076029),(38,0x33204c0160070020004),(39,0x76837417a0ac),(40,69825901371471),(41,0x7f03e81840b6050),(42,0x1e00ea05d02d80fe05e),(43,3758383124),(47,13691617436),(51,0x1e00e607001fc0de060),(54,0x7f01d80e006e026),(55,0x32a04e0170078020006),(56,0x6702b814e09e),(57,0x6702fc14e09e),(58,17114710203),(59,1327263),(60,1433762),(61,1695906),(65,0x7382ec16e0a9),(66,0x7f82dc1520a6),(71,0xee073833815c09e),(72,0xe606702b813c066),(73,0x12a036818c05c02b),(74,62129789821008),(75,0x3f81800b403e0170078020006),(82,0x7f83f41f20f1),(84,0x7d01c00c803a019),(88,0x22805400e006002a012),(89,1278101),(92,0xfe03801b80c803e019),(93,12282224793),(94,0x7802a00fe03b),(99,0x5b0278130097),(101,0x7103701ac0c2049),(102,12550742100),(103,0xf907383601700a9),(110,0xd805c026412c088),(113,0x1780bb03f81840b805b),(114,0xb604c02100ec05802200d804000c004),(115,0xc400a0030009),(121,0x7801fc076029),(130,0x5f02e013a09b),(131,0x9501a807803b01900b004401a),(133,68723637968922),(141,0x5f01c007c032008),(142,0x11a02d0070036017),(144,0x4680b805b02500e8038015),(146,0x5b01e40a8039),(148,0x700284136098),(152,0x15408a02500e0048020006),(153,0xdf05e02ec15409f),(155,0xef06f833814e097),(159,0x7e83b01b80bb),(160,7248076835),(161,16980467937),(167,0xe00508278138098),(168,0x14402a012c090045),(169,0x31005f02880fc05c006),(172,0x24c06601700ac050027),(174,62129789821002),(176,1400997),(180,32989107134483),(186,11544076450),(187,11544101029),(193,0x24c03601700a004e022),(194,0x24c06601700a004e022),(195,0x24c06601b00b804e022),(204,0x1dc0e706f82f816e0af),(205,0xb605702a014e0a2),(206,0x73019809c04c01700b003c01c),(207,0xe605b02b814e0a2),(210,7584178217),(214,89068965601374),(217,0x13805c02100f0070030006),(223,62129789599789),(225,0x1e20eb06502bc15a09c),(228,0xeb06702ac14609e),(229,0xff075839c18c0a6),(233,0x12a01d00c4056022),(236,0x7002a00fe03b),(237,0x6f82f017609f),(239,0x1e00e605d02d80fe05e),(241,0xfe07d03781ac0c202e00f004000c004),(245,0xed06e82f81780bb),(246,0xf005882b81500a5),(254,0xf005882b81580a8),(257,0x31a04201b80cc00c004),(258,0x12a01d00b0056027),(260,8389533741),(273,0x3b817c0af05602a814a0a3),(275,0x13001880b8058028),(276,0x13003800c405c02c),(277,0x13003800c4058028),(283,0xf006883381980c8),(290,0xfe07803bc1d40e6),(291,6577152035),(307,876589),(310,0x7382dc152096),(311,0x5f02dc14c099),(317,0xb605402600f2039),(322,0xf2049014806402c014),(335,0xce0570278130018),(337,0xbc05c02d80fc076033),(339,0x1e00ea05d02a00fe06a),(340,0xf005d02a00fe070),(344,7248560169),(351,8389533713),(355,13691756731),(365,69826572410959),(383,17114259615),(400,0xbe05c02dc1520a3),(402,4631060530),(405,0x1840aa04e01700b004401e00e004000c004),(411,0x288054026012008a042),(412,0xe806c032418c088),(416,0x146027012008e042),(417,0x146033013808e042),(421,0x7303381900c7),(423,69827377897575),(427,46734143701000),(431,0x1d00e707083401920c4),(434,0xfc06702b813c07c),(456,0x1e20e7070832416c036),(459,0xe106c033418a0a0),(462,0xfe06702b813c07e),(463,0x7f03801a80cc03e0170078020006),(466,32989308715049),(467,0x6e03381880a204f),(473,0x1ce0c603f80ec070037),(476,0x3080600288138098048),(478,0xf107603a019e0b0),(479,13691871431),(486,0x7883b41d609c),(491,0x6140fe06f0358078020006),(492,0x2a00700288138098048),(493,0x2a0070030014409c04c),(502,0xe006883381980c8),(503,8389492833),(504,1810629),(509,0x1840aa04e01700b003c01c00a004000c004),(528,13422329873),(531,0x25604c0160070020004),(536,0x6102f016c07601d),(549,0x6002e81680a804c0160070020004),(551,66524480462884),(564,5704810521),(574,0x3601920b80548280132094),(580,0x7f837c15c0a7),(584,0x3c41d80e807083641600a1),(599,59929558425650),(606,17114734799),(611,60480321019942),(612,17114710199),(636,0x31a054026012008a042),(637,66524413272105),(638,0x4a80de06301700b0056022),(642,60480320782378),(659,68727060832333),(666,0x7e83b41d609c),(670,0x7803b41d409d),(671,0xed07503841ba0ac),(686,8523669551),(700,17114685647),(704,0x1fe0df06702f815c036),(705,0x77833814e09e),(711,16711950519),(717,0x7f83c41760af),(738,0x7c83a01b0099),(756,0x7f038818409e03e),(762,0x7f83c41bc0af),(764,0x30a042011004800c004),(765,0x1dc0e706f034019e0ca),(766,0x312042011004800c004),(767,0xe006e828413c098),(768,0x31a042011004800c004),(769,0x32204c0160070020004),(770,0xfd07683ac17a0bb),(772,0x6702b8132097),(773,3252489),(774,0x7103701b00ba04d),(775,1327188),(776,0x31804c0160070020004),(777,0xe105f02f016009f),(778,0x32a04c0160070020004),(779,3186987),(780,0x77039c19e0a6),(781,0xa701f00e006e032),(782,0x31804e0170078020006),(783,3219755),(784,3219787),(785,0x17c0bc05c02bc1520a0),(788,0x1bc09c03e01c00dc06401e00c0048020006),(789,5704851481),(790,3219739),(793,0x6e03381880be04f),(794,0x3c41920b805802a414c099),(795,0x1e20e106e036019a0a0),(797,3252519),(799,3219805),(800,0x6240c205d02a80b0020004),(808,0x2700fc0740360170078020006),(810,1327109),(812,12483739699),(813,0x21204c0160070020004),(816,3252551),(818,3187019),(819,3318091),(821,1327121),(822,1327194),(826,68725584338964),(827,12483575866),(828,0xf107583a01ce0a6),(829,0x4c00e003801600a4048008),(830,0xee07582f415409c),(832,0x7c03801b40d404c0160070020004),(834,0x3a01920b805802a4148099),(836,0x1d00e705c02dc1520a6),(837,13423099976),(838,15704801386),(839,0xfe070837c15c07e),(840,68725584339004),(841,0x7e82ec16e09a),(842,0xe106f03601a0099),(843,16980213949),(844,10470252695),(846,0x7e83c41da09c),(847,0x3801b80c805e016),(848,0x1e20ee07603a01c20cf),(850,0x1c20be05e02dc160099),(851,0x7e83841ba0ac),(852,0x7e83c41780a1),(854,0xee073833818c09e),(856,0xe006702b813c060),(858,0xee07582f81760a3),(860,4899495972),(862,0x5d82e016e099),(864,12550856857),(866,0x1e20ee07603a00a2031),(868,0x7f83ac16e0af),(870,16980467932),(871,17114685615),(872,12215140406),(873,0x5501e00ec052019),(874,68726389317673),(876,0x7703ac1940ad),(877,69825901322319),(878,68723436617769),(879,0x1f80f007703ac1980ca),(881,15503646887),(883,0xf1074037c19e0b0),(884,0x7f03881ac076037),(885,8389451853),(886,0x7e83ac17809c),(887,59930027982904),(889,35),(891,13423149193),(893,0x1d40e607001c40de060),(895,0xfe070037c19c0af),(896,1024045),(897,0x7803a80fa06d),(898,0xf107583a01ce0c6),(899,7248633924),(901,15033409629),(903,0x5d02a0074025),(905,0xf907883841bc0c9),(907,0xfe07003501980bc05c02d8078020006),(909,0xdf06382fc14e09e),(911,0x5f02dc15e0a9),(913,0x6702b813c05a),(915,0x1e20eb070837c15e0a1),(917,0x6881c40dc06c),(919,0x7003441960c8),(921,0x1fa0f107703b01d00e1),(923,0xf105e02e015a0a0),(925,0x1e20ec06803241600a9),(927,0x1fc0ce06102d8154020006),(1019,0xe807383181520a3),(1020,0x31004e0170078020006),(1021,68726725288021),(1022,0x7383241520a6),(1023,0x7003200c0045),(1024,69826370822199),(1025,0xfe05401f80c4044),(1026,0x1e20e106e03601920a0),(1027,0x5502280b004401c009004000c004),(1028,0xf107603a01a00a9),(1029,0x1e20e106f037019a0a0),(1030,0xce05702a013c028),(1031,0x31204c0160070020004),(1032,0x4e02600b805801e00e004000c004),(1033,17114652847),(1034,17114579103),(1035,6577152055),(1036,0x6701f00e006e029),(1037,9999974485),(1038,0xe004c01800aa015),(1039,0xfd07703ac15409c),(1040,0x30a04e0170078020006),(1041,16980222155),(1042,0xe206c035819c0c404a),(1043,0x77831c17e09e),(1044,0xbc05c02c013a099),(1045,62129789820970),(1046,0xee07583281760a3),(1047,0x189031804800c004),(1048,0x7e83c41d60bc),(1049,7248601124),(1050,53881774612516),(1051,46732935503897),(1052,68723436617764),(1053,7181492274),(1054,30789547139077),(1055,0x1bc0d806302d813c098),(1056,16711876791),(1057,3758505989),(1058,16712007863),(1059,0x3c01c20de06c03381900a0),(1060,1884165),(1061,68725987041340),(1062,69826572509246),(1063,68726054035529),(1064,0x1f20f107402a414c088),(1065,0xf105e02e01520a0),(1066,69825498669118),(1067,30790016860180),(1068,12214804485),(1069,16712007881),(1070,14966317118),(1071,696325),(1072,5),(1073,16712007905),(1074,16712081577),(1075,16711999657),(1076,0xf105f02e01520a0),(1077,0x19c0bb053029014609e),(1078,68727060881449),(1079,17114603710),(1080,0xf806702b813c078),(1081,8523472958),(1082,0xe706f0360192096),(1083,16712081609),(1084,15436529748),(1085,14966317166),(1086,8523489359),(1087,12684869787),(1088,0x7c83c41ce0d8),(1089,59380540809289),(1090,69825901084719),(1091,0x7703a01ce0c9),(1092,0x7f839c1bc0cf),(1093,17114652879),(1094,0xee074039c16e0a9),(1095,0x5d82e016e096),(1096,69826572509222),(1097,6912786470),(1098,7382818886),(1099,0x7e83c41b80bb),(1100,0x1fa0f1074034019a0b0),(1101,69825901346895),(1102,69826572509278),(1103,0xfd07582f81760ad),(1104,8389533788),(1105,0x710308178092020),(1106,0x7e03c01d406d),(1107,0x7e83c41c20bb),(1108,0xed070034419c0c8),(1109,8389533756),(1110,0x7703a01ce027),(1111,0x7501f40da005),(1112,0xe705c02dc146096),(1113,7315275813),(1114,16040058974),(1115,0x7883a01ce0cf),(1116,0x1c20d8054826412c088),(1117,16040058942),(1118,0xb805b82a4146096),(1119,0xf107603a01a00af),(1120,0xf105f02f01700a9),(1121,0xf10708378192099),(1122,17114579127),(1123,0x1fe0f1074033c1920b0),(1124,0x5e02c013e097),(1125,0x490148080032014),(1126,16980344989),(1127,876594),(1128,0x7c83640c0048),(1129,0x146027012008e045),(1130,0x5f02dc1520a6),(1131,0xf1074039c15e0a3),(1132,0x3a01ce0b805b82c0152088),(1133,12684927138),(1134,0x7f839c17c0af),(1135,59380205264969),(1136,68727060914268),(1137,69826572066863),(1138,8389484580),(1139,56628607336493),(1140,6174711833),(1141,0x7c836013c097),(1142,0x7f83b81c20a3),(1143,0x30804c0160070020004),(1144,17114710175),(1145,66524614680598),(1146,32439351353369),(1147,8389484604),(1148,7584178244),(1149,0xf1076039c1a00a9),(1150,0xf107703b01d00a9),(1151,69826169856038),(1152,0x5d82dc132096),(1153,0xfe07501f80fa06d),(1154,0x7103701b00c2049),(1155,7248633892),(1156,69826572542046),(1157,0xe8073831816e0a3),(1158,0xee073831816e0a3),(1159,0x70030817809c04c02400b805801c00c804000c004),(1160,0xdd05f02f017609d),(1161,12818833502),(1162,0x5e80e0064024),(1163,6174711881),(1164,0xf005882b01500a7),(1165,15905603620),(1166,30789681356820),(1167,6912770089),(1168,32989107265556),(1169,802871),(1170,7248314409),(1171,0x7082dc132088),(1172,0x6602a00e806c028),(1173,0x7103081780b8049),(1174,0x6e033818806e029),(1175,0x5501c00c8048019),(1176,0x7c83241700a9),(1177,0xea07001f40d405d),(1178,7248601129),(1179,17114316911),(1180,17114710079),(1181,8523096095),(1182,37387153735700),(1183,0x7c83a01b00b7),(1184,0x3601900b80540280132096),(1185,0x5c02c014003f),(1186,8389361723),(1187,0x1e20d005801f40de05c),(1188,15905824860),(1189,0xf20490148098048019),(1190,14832083004),(1191,0x3e013007a03a0160070020004),(1192,69825297080375),(1193,0x1d40a803f819c0bc028),(1194,0xff078839c1bc0be),(1195,7248601156),(1196,7584178212),(1197,0xef075839c13c097),(1198,0x73831c17e0b7),(1199,843826),(1200,0x7f83c41ce0de),(1201,0xff05e02ec16e0aa),(1202,0x710308154092046),(1203,50583239729172),(1204,0x5f02dc152027),(1205,0x7d03881880aa049),(1206,0x7f83ac1ce0de),(1207,0xbc05802800fe06e),(1208,6107603021),(1209,68725987065885),(1210,0xf1076034017e0af),(1211,62128984006692),(1212,0xee074039c1be0d9),(1213,32989308715044),(1214,0x5e02ec16e09a),(1215,68723235127325),(1216,15705358435),(1217,12282282143),(1218,17114734767),(1219,2089119),(1220,16980345019),(1221,54429852565540),(1222,30789077327892),(1223,0xe705f02dc146096),(1224,0x7f01e00ec06e01a),(1225,0x17c0b805b829813e099),(1226,0x17c0b805b82bc152096),(1227,7382818854),(1228,0x1e20ee07403841920b0),(1229,5704810525),(1230,0xf906c03241700a9),(1231,0x7782bc1480a3),(1232,68727060832347),(1233,0x7e03c01c0054),(1234,0x6f81fc0e2067),(1235,53880298070055),(1236,0xf204901800a4048019),(1237,0xea05b01f40da036),(1238,0xeb05f02f01760a3),(1239,69826371133531),(1240,0x1e20e705c02a414c088),(1241,0x71030814405c02c00f007000c004),(1242,16040845439),(1243,0x3e01d80e006e026),(1244,0x5b02a00f2039),(1245,0xff075839c1bc0be),(1246,0x7703a01ce047),(1247,0xbe05e02ec14e0a3),(1248,0x7501c40da054),(1249,46732599959577),(1250,16980476091),(1251,3758432273),(1252,0xb805b82c015e0a0),(1253,843831),(1254,0xb805b82bc1520a0),(1255,68727060840484),(1256,0x7301ac0a8032),(1257,0xfc07301980ba055),(1258,0x77039c1920a9),(1259,0xe105f02f016009d),(1260,97314363261008),(1261,16711606425),(1262,16711491737),(1263,0xf107703a019a0b0),(1264,16711950520),(1265,68727060914236),(1266,68726725238869),(1267,68723235242013),(1268,15435849812),(1269,69825498406943),(1270,69825498374175),(1271,0x6f01c00dc06402f),(1272,6174711885),(1273,8389361693),(1274,8389402653),(1275,6510256205),(1276,92366560911444),(1277,88517196349520),(1278,0x2600b004201e00e0060020004),(1279,0x7002881380980480160070020004),(1280,16711876761),(1281,802875),(1282,0x7f83bc0c605a),(1283,6510329873),(1284,7181205540),(1285,0x7c83c41ce0b8),(1286,0xfe04e02600fc07602c00e004000c004),(1287,62129789739085),(1288,0xe006883301900c7),(1289,0x7f01d80e006e016),(1290,53332421550100),(1291,53332421550105),(1292,0x6e81780b601a),(1293,0x7f035819c06e029),(1294,0x93019807003601800b8052008),(1295,0x3c41d00e106c032418c088),(1296,0x5f02e016e099),(1297,7181197362),(1298,0xf107703b01a00ad),(1299,0xf007502a00e006c),(1300,0x7f03881ac0c2049),(1301,0xfc07302a00f8044),(1302,0x71035819c06e029),(1303,0xa804c0154050015),(1304,0x7f038819c076037),(1305,53332421550153),(1306,2039961),(1307,16710844440),(1308,0x6f82f016009f),(1309,46733204062237),(1310,50583239729177),(1311,0x5502480e0052014),(1312,68725584339012),(1313,16711999689),(1314,59379332751396),(1315,0xfd07883b81d60ca),(1316,69825498677327),(1317,6174711827),(1318,0x7f01c00bc052024),(1319,0x7c03a80f0063),(1320,62129588314185),(1321,0x7503980c6054),(1322,5704851476),(1323,8389402701),(1324,0x1f20e105c0264128088),(1325,0x1e00ea07001fc0de060),(1326,46733203898397),(1327,0x1d40e003f81bc0ce060),(1328,12752183449),(1329,0x77039c1920a6),(1330,0x7883ac1ce0c9),(1331,69826572542014),(1332,0xfe067027013005801e00e004000c004),(1333,46733808050213),(1334,0xfe07803a80fc044),(1335,62129655504975),(1336,66524480495657),(1337,0x3f01c007c032008),(1338,0x7382f816e0a9),(1339,0x3f81f40c204c01700b003c01c00c004000c004),(1340,0x7803a80fa03c),(1341,8389484585),(1342,0xf007301fc0de054),(1343,68725987041339),(1344,16712007833),(1345,69826572116015),(1346,0x6200fe04e01f80ec020006),(1347,0x5501d80e0052019),(1348,0xfe05b01f80f2039),(1349,0xc80280118022008),(1350,0x30017c0b404e0170078020006),(1351,30789077352456),(1352,3758432263),(1353,53332622811168),(1354,68725181620297),(1355,69826572148783),(1356,8389304349),(1357,8389533755),(1358,0x5501e00c8052019),(1359,0x29405a0270130096045),(1360,10872234009),(1361,0x4c00e206c02800b8058028),(1362,68727597391913),(1363,0xa103081780b8050),(1364,0x1d00b805802b0152088),(1365,0xf9078839c1b00b8),(1366,0x185031804800c004),(1367,7584202769),(1368,0x6100e206d0260070020004),(1369,0xe105f02e0160099),(1370,0x1fc0f807802e8150078),(1371,0xba05502280e0064024),(1372,0xfe06782fc1740b6),(1373,54431530131476),(1374,46732599926804),(1375,68725651447858),(1376,0x7f01c00dc06402f),(1377,0xfe07802e8150054),(1378,0xfe07002e815007e),(1379,8389492795),(1380,17114603703),(1381,69826572460111),(1382,8389238825),(1383,14831755284),(1384,0x7902a80f0064019),(1385,58830784782391),(1386,7181492279),(1387,17114603679),(1388,0x7e82f81760aa),(1389,0x6702fc15c097),(1390,68726725189709),(1391,0x7f01c00dc06401f),(1392,0xf007503980fe06f),(1393,89066952155161),(1394,0xff07883b01a00af),(1395,0xb603f815007e03b),(1396,0x1e00b603f81f40ce036),(1397,0x7e02a00f8025),(1398,0x5b02600f2039),(1399,0xb605401c40d6036),(1400,0xe7067029c14609e),(1401,0xf007503980fe05e),(1402,0x1d40e605401fc0de028),(1403,0xf1076037c19e0b0),(1404,11274977317),(1405,0x73831815e0ab),(1406,0xea05d01f40da03a),(1407,0x7e03a80f8063),(1408,0xf105e02ec15e0a0),(1409,0x7502a00d8044),(1410,0xe005b01f40ba036),(1411,0x1fc0f007783a81be0ae),(1412,0x3e01c20be05e02d81600a8),(1413,0x1c20dd06882f81780b0),(1414,0xe006401c40a8051),(1415,0x5501b80a4048019),(1416,0x7083781a0099),(1417,0xbe053028812c036),(1418,0x1fe0f1076034019e0b0),(1419,0xf007503980fe03e),(1420,68723637968938),(1421,0xc805b01e4090039),(1422,0x1d40e605d01fc0de03a),(1423,0xf107083781b80c9),(1424,0x29405f02d0130096045),(1425,8120508433),(1426,6913015815),(1427,53882311516228),(1428,0xa801c00c205c0270130090020),(1429,0x3080700288138098048),(1430,0xfe07002e8150060),(1431,0xe105e02e0160099),(1432,0xe105e02c0152099),(1433,0x30807d0260070020004),(1434,46733808001061),(1435,53881774571557),(1436,0x7002e80c0033),(1437,0x3f41e20dc05e02e0160099),(1438,0xfc07801fc0ce054),(1439,0xeb05d82981480a3),(1440,0x1e00e003f81f40ce060),(1441,6577168421),(1442,68726725296165)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready0 : fits4 (runProg 6 (evenMask 217) (yy_s2194715,get4 yy_s2194715 0) yy_prog0).1 yy_delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def yy_bank0 : Store4 := carry4 6 yy_s2194715 yy_delta0
set_option maxRecDepth 65536 in
private def yy_prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d1e10c8163033d 0x12da5a4c2830e89 0x2d2e24f88330262 0x4c25a6c6670c95) (w 0x7fc2ca4b4f814e 0x3722a6c54d132e 0x2d4601e8293082a 0xb2c12b823b0f35)) (q (w 0xa4c18e4b53856e 0x2d5e0a5849896ab 0x2d662b882fd0bdd 0xc52499c9330fcd) (w 0x2d341134b5b8462 0x4b409a80de969b 0x4b6253882481bf 0x209603f807d0b09))) (q (q (w 0x1d0a593c389164d 0x2d3a5aec77711d2 0x154c3de4b4f815e 0x154c3d64b5f8f6a) (w 0x2b9c3c54b618f4a 0x2d8e199870695cf 0x286e3b58a1b0f01 0x2d963de83330f59)) (q (w 0x2d9e57085450fd1 0x2da63f685490fe9 0x1d0a10ec21d033d 0x1d625b5c27504fe) (w 0x175a4e1c7711386 0xe642d94b6d83ea 0x245c3d64b6f8742 0x170614c85c096e3)))) (q (q (q (w 0x1f543e68b410fad 0x2dce36e87609683 0x5d418f81f50921 0x6dc0dc815f11b6) (w 0x9fc00d4491846a 0x1d743a2878916eb 0x171620e85c496ef 0x17025bccb3d0f79)) (q (w 0xef41f645c1883a 0x26042db4b7b8b66 0x2dfe04c810696fb 0x13a342c2930d09) (w 0xdfc54f404f83ee 0x1a3e236868e953f 0x26321bfc37f1641 0xa1c4e6498d8502))) (q (q (w 0x289629d8a24939b 0x70a590c4c116cd 0x11d42c041c380b2 0x7ae2e981ea8b03) (w 0x10a0ccc57f0331 0x58411140438bbe 0x174e503890e8447 0x2712487c58b1641)) (q (w 0x11ec0ec41eb83d6 0x66617e81989643 0x78a111c22302e9 0x5cc41941e38ab2) (w 0x2bc1fb42fd8a46 0xbf440786411067 0x11041fb4b6793ee 0xf9c44c4b81815e))))) (q (q (q (q (w 0x2e0e5258b4a9133 0x1a2a5c2c5450f69 0x22a42d5468b8016 0xfac45f48a98b62) (w 0x124400748bf89ce 0xa544ce4491852a 0x26561468994933b 0x1ad2574cae90f09)) (q (w 0x179c2f182d70a86 0xe40b681a88d6b 0x16ca0b6c60711de 0x2de43d943e787ce) (w 0x2e1e474875896f3 0x22f20a7c10d029d 0x7cc0bb48bd8186 0x1dfc28887809713))) (q (q (w 0x173428a89329717 0x2dd43d549338b9e 0x1eec5c6c7570ede 0x2e460f58988971f) (w 0x24ca5c9c277125d 0x1cb44084933856e 0x1eca408c6bb0dea 0x1642a04b9596be)) (q (w 0xbac2f8454180b6 0x1e1c574877c972f 0x1d3c1a787529733 0x2e760fa81749737) (w 0x13a424885c10081 0x170625385008923 0x1e8a5cdcb9b0ead 0xf1426a4b6196c2)))) (q (q (q (w 0x160c2684b9f89a6 0x296c3eb4ba189aa 0x2e8e2a387b494b7 0x1eb43b88b750eb1) (w 0x29143d24ba58f7a 0x1cc41384d2974f 0x6943af4ba99742 0x2e9e4728ba69757)) (q (w 0x14ce0e285330a11 0x2eb619981710ebd 0x1e9a5d1cba30f6d 0x2ebe3a9876b16ea) (w 0x1fc246bc8d70015 0x7e25d8c7e50a2a 0x6ae11883150356 0x7e6179857b0be5))) (q (q (w 0xe0e1c4838308fd 0x1f7a042c18f0109 0x17fc18d4389912a 0x2c3658687b68bff) (w 0x2ece3e781a50ec9 0xb1c0fb810d05a9 0x1e22086c317063a 0x2ed63c5878f12ca)) (q (w 0x1e025dbc3330f51 0x57c0cf4bb984f2 0x58c0cd419f8d0a 0x2ed65da87949777) (w 0x2d525b9cb730f15 0x22b41314b55828a 0x14962928adc915b 0x17c2346c00b0d19)))))) (q (q (q (q (q (w 0x7dc18d4add85ee 0x2edc3dc41f783e2 0x46408b8264977b 0x9962a3815c822f) (w 0x23da5dfcac70f19 0x2f0647284a11686 0xa0c11f80a104b1 0x64411681b69787)) (q (w 0x2f161d084548323 0xa4c01e819f036d 0x1a140c68174833f 0xf411a82931362) (w 0x6ac20a80de82eb 0x5d40fa81e903e6 0x26c43428071028a 0xf41498191046a))) (q (q (w 0x5d627185bc81bf 0x1a9a0c8c4ad0b6d 0x6ae2eb85d5059a 0x1f243ea842d0f75) (w 0x64c3fe41e98e16 0x2f1e06180dc859b 0x2f262ec85370d4d 0x178a558c5211561)) (q (w 0x1eaa5e5c7f516d2 0x19d41fc8bcd8666 0x1f2428a87c2979f 0x240e48187f497a3) (w 0xfd24d5c9ab0f09 0x11743e44bd38ffe 0x15244d74bd58fea 0x2f663be878717af)))) (q (q (q (w 0x16da04dc09b157d 0x23bc04d824d155a 0xfd40f280ff0716 0x267204dc6910b96) (w 0x155427f424d8832 0x2ac1fb436f86de 0xe2e5e683f48157 0x21d22aac11308ad)) (q (w 0x71440f4875881a 0x139c50f41c580b2 0x104c016499d8832 0xc4015899d08f2) (w 0x105c06e402d8016 0x245ba829f052e 0x2c307880d0056 0x2142016c02d0d16))) (q (q (w 0x2c015802d09d2 0x10d448b402d80e2 0x2941b2860f01bb 0x2c273868b0e46) (w 0x104c19c4851805a 0xce448b868a8673 0x2943078365086a 0xac016872310a2)) (q (w 0xe72016c00b0062 0x1164016800d035a 0x2c01880090816 0x28d4474829e805b) (w 0xb423686b1085a 0x183c01880090816 0x1c8a016c00b0e46 0x1a2c005860f1466))))) (q (q (q (q (w 0xb420786b10826 0x6b63028bc8805b 0xce611a84eb1331 0xd9e1f584eb06cd) (w 0x2441b3889d0019 0x102c22c868f0ffa 0xac0048071081a 0x1a42428c00b0062)) (q (w 0x2a8414f4999856e 0xac00488b9133b 0xae428868b0016 0x2c01584111339) (w 0x183a015c8510d16 0xac358800b1466 0x245a848518e46 0xa7a345c8510d16))) (q (q (w 0xac358800b15c6 0x1202015c68b0e46 0x6aa0d9ca490366 0xb9413841ad835a) (w 0x8ec4af429f8da2 0x1b464d787228d17 0x257c428c2391625 0x2c004807105ae)) (q (w 0x267440c829e933b 0x2034140800900e2 0x19dc01688710056 0xfd2438c00b0d16) (w 0x23c048499d8706 0x16da50fc54310e2 0x2403884a110a2 0x287c2f282d70016)))) (q (q (q (w 0x3fc0f2894e90a3 0x1ac2550c25904aa 0x1a3450f81430da2 0x150c04746b190a2) (w 0x10c43880910bca 0xac406800b0cee 0x11943364043805a 0x1494407466d8016)) (q (w 0x19b43fc860f1532 0xb7c2b0800d0412 0x178c093829f011e 0x240388a1f0bca) (w 0x2c33586550042 0x1ac41b288710122 0x146c2e540098086 0x147416085cc8043))) (q (q (w 0x2453d868c8087 0x1ac41b2802b101a 0x2442b4808e8013 0x23e004839d10e2) (w 0x1a3404781a50019 0x1c4004839d0396 0x2c01888710122 0xb2004c02b101a)) (q (w 0x1b3c2bc800b930e 0x1c6528877e801b 0x1d1a047c42d1255 0x2e143db40918666) (w 0x176422986ec8397 0xd961498868853f 0xe762f1820f0bcd 0x146e23b847510e1))))))) (q (q (q (q (q (q (w 0xd9e20d803d06cd 0xc6228ec1e703f9 0x15ac00445258d2e 0x137c33c456d8ada) (w 0xba418d460f8326 0xfa42d44655858e 0xe3c283466b8a62 0x158429885ad0cdb)) (q (w 0x1ec03c80088a63 0x25643e2407780ee 0x151c3f540798f86 0x1de4216877a80f7) (w 0x134c5cf85868cef 0x11541188b308b0f 0x6bc18f445580be 0x1a361748008835f))) (q (q (w 0x11fa358c2e90559 0x17343e446d1961a 0x203622e87b08ddb 0x21463ac85470ea1) (w 0x21a617a82f310e1 0x1f7a438c1cd0565 0x8e45c949879796 0x2b8e23b8008943f)) (q (w 0x237644585f111ba 0x1ec2589c9170f4d 0xa5449846d18da2 0x2e1621687ca96a3) (w 0x1ec25c9c1390011 0x1d9443b87a116ea 0x2e7e51a874d10ca 0x1424286839506f1)))) (q (q (q (w 0x18662ba8618872b 0x61624f84a50309 0xe9e2a583a70b25 0x2f0c12e8103100d) (w 0x2b41418057096a 0x15e056852307f2 0x152e2b285670011 0x22146c28d1325)) (q (w 0x209c205456788e6 0x159e2388566904f 0x15e436482ff0011 0x17645e285d685ff) (w 0x24604887488d93 0x264e0a6841b0939 0x17bc23882170011 0x85e17888c515ae))) (q (q (w 0x2722238c5671189 0x14e42ea49c9845e 0xbbc2928451178b 0xc1457b4bc9829a) (w 0xb4439b4af78bb6 0xf8c208849c8e6f 0x27245e480091797 0x5345e54bdb829a)) (q (w 0x53440289409797 0xb5648082d49283 0x106c37b80d70222 0xc6418e81ef1282) (w 0x2f2c00482ef017e 0x24060a689c917b6 0x44c16ac1ef05a9 0x2fc5e48319063a))))) (q (q (q (q (w 0x1d04480814d05de 0x53416a831c817f 0x16ba16ac1130e82 0xc143b889419176) (w 0x13c16a82d705e2 0x2fc00483e31202 0x2fe3a0814d1392 0xc6417289450eb9)) (q (w 0x2404215876f017e 0x1a9a05fc741029a 0x30c05f42d58e6e 0x1d040a6890105aa) (w 0x1dc405e875c817f 0x9a439bc2f105ca 0xc7418c81ef1232 0x1d040a680bf0e6e))) (q (q (w 0x7be5108740817f 0x9cc4dc8283017d 0x1cde28a8768817f 0xb94139828303dd) (w 0xbc453041ef9372 0x26e40f7875d0002 0x2fe05f82830e82 0x7be11782f30639)) (q (w 0x17c4480c2f50011 0x222c48088dc9233 0x119c1bf48dd9026 0x6f4321866700de) (w 0x84c2d5437f875a 0xc345b74213843e 0x17542eb86970b7a 0x22a645b88a88ccf)))) (q (q (q (w 0x1d42480c9c30f79 0x17aa4e1c8e9119e 0x24044e187af08ba 0x240446787ce9203) (w 0x150c2b682e90cb2 0xb5c20980a51152 0x13c2158a810636 0x43c29d852f0a7e)) (q (w 0x21142dd86670d3a 0x12e44e18af89203 0x220c3bb49c39302 0x17ac5b082390efa) (w 0x17ae18d82d71386 0x11743e089350ec5 0xa5c5d285eb173e 0x10ac287884510b6))) (q (q (w 0x1a74087853f009e 0x14bc48085bd0a76 0x29643280a50cce 0x2409d840509a1) (w 0x270a09dc37b0bf6 0x25e409d44058cb2 0x8bc1848b91080a 0x16ec20b828b10ca)) (q (w 0x10ac29c850f0b7a 0x1a7408781090a5e 0x199c05285a50b3e 0x4ee11d875c814b) (w 0x101603f807d0b11 0x199c34e80a51199 0x1d7400d8788814b 0x20dc3d7401b8f16)))))) (q (q (q (q (q (w 0x1de42f5c7630e96 0x1d0c5ba87748bf7 0x1ef2333c75b0eee 0x20343d7488395ce) (w 0x1d9c5ba874e901b 0x1a5c354831e919b 0x1e7a480c5390b46 0x1ffc1998091142e)) (q (w 0x24042ea842b07ea 0x29427389db0516 0x270e228869692f3 0x24042eb85d512f2) (w 0xb52480c28b014a 0x23343d1448d891a 0x136c273895f119b 0x199c11c80a509d2))) (q (q (w 0x240405284e709d2 0x18ac3a044e9946a 0x25e632c895e9203 0x13a405284db10f1) (w 0xb940f5889690f3 0x1a2c3d941eb90f2 0x1e2c05284db10f3 0x2c1a052c4e903d6)) (q (w 0x285c3e641eb8912 0x1ed2244c74f0f82 0x2e143de44e993a2 0x21041fe88c4912f) (w 0x27462538a029393 0x21a43c785790f9e 0x1f3a4edc5f1172e 0x276c28d86cf1076)))) (q (q (q (w 0x146e3e6877b0472 0x23ac41349db9392 0x21bc207846d11da 0x1f0a413c07715ae) (w 0x16dc2538751142e 0x1eca476c65909d2 0x209c4ed88ed0912 0xbcc0048579172e)) (q (w 0x23b64e485f105ea 0x10b42448ad516b9 0x1ddc11c84e88913 0x2c3c3b144898912) (w 0x13a63a587af0ef2 0x12243da8a170ea1 0x17bc4cf816709d2 0x2414a86cf05e6))) (q (q (w 0xff423b84750b7e 0x272403b89db11da 0x1f421fec8dd104e 0x20fa244c7cf0a22) (w 0x7241ca44e98692 0x2b404841c980ee 0x1d6241fc3f707ea 0x1fc27448ed9736)) (q (w 0xad443f82ac89d3 0x211a0e3c1c705ce 0x21fe03f814708de 0x2e3c2fd89e516e5) (w 0x7240e389db914a 0x102c27484cd0012 0x276a266c0c700ee 0x2435681c70aee))))) (q (q (q (q (w 0x13c4266840708d6 0x9cc431884100ee 0x103c43f85bf052a 0x5dc5c48b6c899b) (w 0x211c18785d88d5b 0x2bec0e084070d4e 0x1dc004819502ca 0x11ac274416590fe)) (q (w 0x133427886ad02ca 0x16fc14a884110c6 0xe842d74165881e 0xf14189814b08ae) (w 0x31c205849b0926 0x31e03f846b07c6 0xfa42d385551191 0x23ac09584970936))) (q (q (w 0x294431840f0816 0x267c0e48b7c8257 0x65632c800900ee 0x1741bc81c316f9) (w 0x71c32c819502ee 0xd2c095846f0012 0x59405284db018e 0x218c42085bf052a)) (q (w 0x1d42063c077081e 0x199c095c769106e 0x5965d2855316be 0x1d120cac8cd0f65) (w 0x2e3c2e782bd0036 0x1ad40b285e28037 0x59622e8195174a 0x2e942fd801b173e)))) (q (q (q (w 0x21042df888104e6 0x2940f483fd00ee 0x2e920e0c865018e 0x1dc5cf84c102ca) (w 0x21942fd80c707fa 0xba449989be82cb 0x22dc3828ba109aa 0x1dc0b2819509b6)) (q (w 0x2945c781c107fe 0x1d920b2c865018e 0x6c5b5875d14fe 0x2945c781e902ca) (w 0x6e43285fb018e 0x223c0008b770f15 0x31c1fe801b0516 0x6e0e0840110ca))) (q (q (w 0x5963e58a170eb1 0x20fa047c45d011d 0x28a43e14195885a 0x23a421581e90d9a) (w 0x6543e2874b0f3e 0x164a0cac01b018e 0x10ac0f485d50a1e 0x203458686d10f6e)) (q (w 0x70e40686d08383 0x70c21586cd03d1 0x31c0ca81c11746 0x5943de401b8036) (w 0xfe200dc3fd0036 0x59605687b10ffe 0x6c3d881958e9a 0x31e51a801b818e)))))))) (q (q (q (q (q (q (q (w 0x70620b8291178d 0x1bda0e1c46d0bd9 0x1dc14881c1117a 0xb3c07741c18036) (w 0x161410d8963056a 0x2b742f783c7104a 0xbec00441c785ee 0x86e0d287708393)) (q (w 0x1eb215ac7e90fde 0x1ef43f487ef14a2 0xbde20e8a00859f 0x1f5a067c299019d) (w 0x10c217dc7cd14be 0x208402681d308be 0x74e32b865d0c2e 0x1f12187ca170f6d))) (q (q (w 0xc4e3db8753142e 0x1f141e2c42d1625 0xc4c14c89310f6e 0xd1c48580768533) (w 0x30c45880768627 0x27c51f42918522 0x1ac2af43fd94b2 0x1ac4077406b80d2)) (q (w 0x9d454742b38566 0x8540f6417d82fa 0x43c0f8805e83db 0x175c1d08319062e) (w 0x7c617282cb1312 0x1e021ffc9ad00ed 0x8ec11c879503e2 0x101e48d85dc8803)))) (q (q (q (w 0x105e0a6841b0929 0x7b618f81ed0631 0xdba218cbd5130d 0x127c1d3436f894e) (w 0x1f7c4b587b2874f 0x29c12c44958f46 0x79437744cd847e 0x249425d8a090d02)) (q (w 0x79415844d58502 0x96412e88070b6a 0x19d2274c281131a 0x24ec240409b8136) (w 0x1bac534455588c6 0x2ae22480aa8bbb 0x17ee23780c110e9 0x28e418d82210055))) (q (q (w 0x14fc5ab814b078e 0x16cc297853b0d3a 0x8d41f584eb0672 0xbc414383168057) (w 0x14fe59389f08a77 0xc7232bc8690be1 0x16fa333c14d0512 0x1e2220fc297083e)) (q (w 0x19642db46ad922e 0x97c4bc87908d63 0x20fe20c88408da3 0x211e368858f0ee5) (w 0xa2c35684130b7d 0x1e2c21686d10ee6 0x1ab63c688470f1e 0x31a368c8630f1d))))) (q (q (q (q (w 0x1b4635686d109c2 0x1e2c368842d0f19 0x211e0d2875c8da3 0x1e243c586d1122d) (w 0x24fa356c6ad1486 0x2ada368c41309c2 0x5341b248b18966 0x233626f88fc9193)) (q (w 0x279a475c289165d 0x2b7a485c23904f2 0x12ea48dc2790472 0x156c319493382d6) (w 0x5cc25f455b9136 0x159a25fc8ef1562 0x1d2319c69515ca 0xf842d4489b8ad2))) (q (q (w 0xeec4b043e189ba 0x17ca49fc5690b52 0x14543a845f38ace 0x1dbc13f875692c7) (w 0x258c13f873692f3 0xbbc004497992f2 0x28d45d8498785da 0x25e43b7898d8502)) (q (w 0x26b628a87a4933f 0x1cda4edc5150f69 0x25e64cf8979131a 0x1f3a4c6c41b1009) (w 0x14ac408499f8a2a 0xe641f649e78a2a 0x1fde3fb807687db 0x1da0c8c2430321)))) (q (q (q (w 0x90e1a480c511ae 0x15b4004822f0b55 0x255617a895491af 0x1a862b686a111ad) (w 0x26a500c0010d59 0x14543ec409b886a 0x16ac1de85889453 0x2f4406e89da8b13)) (q (w 0x13741894a598b8e 0x135a52fc7030627 0x297c4d644d780e6 0x1dc4c3898e94bf) (w 0x15ac2b680c5131f 0x5c44a54a618e06 0x258c0bc828b1762 0x2ec4c1826b0e6e))) (q (q (w 0x29a652f85c704da 0x2984486c90d00ed 0x2a061ce89e694ff 0x2a3e235846f0011) (w 0x29a24aec95d14fd 0x279a534c95d018a 0xe1c08d80f981f2 0xd6443985e701a6)) (q (w 0x2ec439b8035050a 0x9cc26d84df12c6 0x7ec05a82430186 0x1b8c004827104d2) (w 0x297c38185c714d2 0x257453f83490676 0xe1c43e80f88237 0xa141ac80d314e6)))))) (q (q (q (q (q (w 0x258c5d88737006a 0x30c13984db09be 0x9a40fd80b50486 0x171c371800904e2) (w 0xd2419d8a5f0e06 0x3e608d895d14fe 0xd40d386c506b1 0x46c05d89628237)) (q (w 0x9ac13987030a1e 0x297c062827102f2 0x1cdc267833b14c2 0x3e406282710326) (w 0x160205dca7f12ba 0x240c2fb825f0332 0x29842e3895d0176 0x3e611c8ac08177))) (q (q (w 0x137408dca591359 0x27b454041998e06 0x3dc21241a78a52 0x235a0fdc43b0b9e) (w 0xf2c0294243927e 0x240c5e8822f0b5a 0x1a844cf85c70486 0x1c0c2b6850f0332)) (q (w 0x1c0c0cc88b680a7 0x69a029c0530012 0x117421789731492 0x2f442e380bb1356) (w 0x11fa121c5c7034f 0x16a422c842f0796 0x90c481895517a2 0x664381850f0b8e)))) (q (q (q (w 0x11cc4aa424380a6 0xb1c07682ae84d7 0xe7c16b82d915fa 0x1cb4135890301f2) (w 0x8cc28a805f0dea 0x16a42d5897907d2 0x143c121899f11fa 0x26ac26087030b16)) (q (w 0x4540cc85c70176 0xfa432a419980a6 0x279a121c1470b42 0x2f4433a846501fe) (w 0x126421585cf13b6 0x2bf422c82df0486 0x171c40085e30bca 0x1c0c2a181150a52))) (q (q (w 0x14c05d89ab028e 0x1c0c0cc85691206 0x69c48140538b8e 0x171c38181990ad2) (w 0x17b2029c053133e 0x6662cd80bb8ace 0x2e4c284bd0015 0x26b42e380dd17a1)) (q (w 0x90e38188c3034f 0x47c1d781fb13cd 0x179c1ce84250846 0x240c21a85290bc6) (w 0x69c1f5841b0c66 0x1c0c28785c717a2 0x69e4ed824308b2 0x27ca0fdc0531451))))) (q (q (q (q (w 0xfac39d42438876 0x10d44744271846a 0x2f440d3896313b6 0x11d457141a78b8e) (w 0x1c0c2878ae5050b 0xadc553831a855f 0x21a4142822f0b9e 0x116415783cb0776)) (q (w 0x2f44217870303f6 0xabe0d3899f0b8e 0xabc25e865703f5 0x27fc24242af8e06) (w 0x19bc594438792e6 0x118c2ee8821088a 0xe1e2ae8051070e 0x177422280fb0b9d))) (q (q (w 0x14ac39683871276 0x14a4381858b0a2a 0x7ec028834d115e 0x267c2e382af1206) (w 0x14c4c08b25034e 0x22f403b405383f6 0x46a0d3c28701f7 0x834262405380a6)) (q (w 0x7242f8411b8996 0x7ee17282688393 0x8363a580ad0f5d 0x159a134c239119d) (w 0xabe2f785ed05f2 0x72217cc22115b5 0xc5bf41c98ace 0x103c38540b18162)))) (q (q (q (w 0xebe19987b6870f 0x1dec3eb8a5b1001 0x10ee5b487de8777 0x1f7c3f685450fcd) (w 0x1f044d086fa888b 0x2b842a287e1104e 0x1f0a239c4e1088a 0x1fa441386fb1342)) (q (w 0x13842228ae108e6 0x11d62a184c888e7 0x11cc3b589350fb5 0x11ce27084ed114a) (w 0x1ab43f18ad30fb5 0x150c57087ef00ea 0x2b843f784750f02 0x1e8c2a287a488eb))) (q (q (w 0x12564c084948997 0x260424a896b0395 0x11cc23a84cb088a 0x11d648787e0888b) (w 0x1eb43f78a510f79 0xebc383449588e6 0x11cc24a85470f4e 0x204c14243af914a)) (q (w 0x11142a185ed08e7 0x10d43da43af875e 0x1f9c3f187c31142 0x237c3de43af875e) (w 0x128428884e10f5a 0x11163f487ef08ea 0x17bc2f682f30509 0x1114265c543092b))))))) (q (q (q (q (q (q (w 0x133e51a8bae888b 0x16fc29e841d0d91 0xebc14b89c50596 0x1da43d28b750ea2) (w 0x13845d184cf0a8e 0xebe2228ae109c6 0x151c57084e3054d 0x138c26783af088a)) (q (w 0x11145d18ae109c2 0x10765ba8768875f 0x11163e285470f85 0x1da442888371745) (w 0x211443382970efe 0x2b842ef83af0b7a 0x133c5d145818a8e 0xebc2a188870b02))) (q (q (w 0x218c52d829915c2 0xa662c085df075e 0x132e14c84cb0fdd 0x1344269834915e1) (w 0x125423a44cf80ee 0x11d626582990a86 0x23c4445840309ad 0xb3c2dd85ed0bde)) (q (w 0xebc52182990a86 0xa5415a429988ea 0x1dc215ac40f0b7e 0x86a167c7e1126a) (w 0x1f5c06587ad16a2 0xad43f487ef0532 0x22fc34787128437 0x24d4436850f0fde)))) (q (q (q (w 0x50c10d42b58ee2 0x1f8415a87f5014a 0x3743e542b5803e 0x37615a87ad0f7a) (w 0x86c06e81430fe9 0x2d9448f40dd8b16 0x22043f082b50ee2 0x37606e87ef081e)) (q (w 0x1f5c3de8897122d 0xebe3d680dd056b 0x1f5c44b841f170d 0x3763de80dd075e) (w 0x172a1d7c34f0f81 0x100e1a7851f13a6 0x7ce0f9811100bd 0x3ce3b180f30f19))) (q (q (w 0x25dc0ee8aad02d9 0x107e0b88281129e 0x11d611e880707e9 0x12ea123c4a5048d) (w 0x64c3444495966e 0x116c23f44cb89ca 0x11d425743cf879e 0x116e52587010b96)) (q (w 0x292c1fa8b81100d 0x17402c845688eb 0xc74027897480b3 0x12be117814d165e) (w 0x1c744a284350e41 0x41c52e842689af 0x1bcc25184b101ca 0x135c15e823b1406))))) (q (q (q (q (w 0x39628a85290a56 0x1a2c3d986910f81 0x7a44a24427857a 0x9cc0ba44b18b8e) (w 0x83454e82570ec6 0x1ebc15e823b0e96 0x136c54d87c482eb 0x17420bac1750b8a)) (q (w 0x1afc37c843501ca 0x2a6c50582bd0f6e 0x2be2072c42702ea 0x95c41c86dd145e) (w 0x9cc14a82bd0476 0x3962588a3501ca 0x170a034c06901d5 0x212c3e24175852a))) (q (q (w 0xaf4563851f0fa2 0x6ec49c82a4884f 0x6ec28444b18a16 0x143c2f782d71632) (w 0x6ee56380530ac6 0x1b3c53c4427884e 0x29e2294c2bd0376 0x220ddc2bd0376)) (q (w 0x16062bc852b95ae 0x6ee21385290376 0x1602213c5730385 0x22ca0fcc46d03f2) (w 0x24a294cac70476 0x47c58c810b00d2 0x8ec05385b701d6 0x41c21a8a99158e)))) (q (q (q (w 0x18c431286430162 0x1c0437986030c2a 0xe3400984d70476 0xaf42e78101158e) (w 0x14c27a82bd04b6 0x2cca034c23b158e 0xa0c05086fd155a 0x39426b85b700d2)) (q (w 0x2b1c1c6801312f6 0xaf412d85cf0202 0x8d433340698476 0x1dec4648aec8127) (w 0x28614080bf04f2 0x16c4373804f0039 0x2cbc00ec3e3077a 0x106c37b40b1829a))) (q (q (w 0x1a2072c0d701b6 0xad43d640698a52 0x372080c41301d7 0xa542df400f801e) (w 0x40608080dd020f 0x1fd2085c17501b9 0x40446f81430a3e 0x1fbc10d87bd0f5a)) (q (w 0x1f8424f840f001e 0x103c085400f8202 0x40406e800f09c6 0x3e06e8101049a) (w 0x89a06ec23100bd 0x1664398410191c6 0x316062895a8217 0x1c220bac33306b5)))))) (q (q (q (q (q (w 0x9d413f87110522 0x86e5918735138e 0x1082113cb230e69 0x20c212dc7190666) (w 0x16a41c7827f8d2e 0xa462b0852f0a0e 0x172a082c1050d31 0x2b406a42b580a6)) (q (w 0xef638480d58e3a 0x1c2438e80ad1195 0x22443b8719146a 0x108415f87308843) (w 0x16fc13989c6857f 0x152455744218832 0xafc39c80a50e62 0x114024821b033a))) (q (q (w 0x184031804700ca 0x14a622e8af289af 0x1ce40528aaf0e61 0x10b42414581857e) (w 0x150c2f684590e3a 0x1c94044808d0b02 0x135c39e87210842 0x209c51987248843)) (q (w 0x1c7439084210e32 0x1cf42a485808843 0x12410d819d0842 0x18c0238065008a) (w 0x1ce4052873100c2 0x1c7210dc227057e 0x3ec386422784b6 0x2a2a12dc2730436)))) (q (q (q (w 0x1364446833b09ca 0x2342a487290326 0x150c10d870d010e 0x96c1418708857f) (w 0x12641d08b1484b7 0x7bc17a85670012 0x217424c41ef87d2 0x96c13c87108743)) (q (w 0x1cf422e872084b7 0x10865038459118a 0x35215fc2bf155d 0x35612d80870112) (w 0x2d406980c30e11 0x1c3404284708907 0x21621087250436 0x21c04480930779))) (q (q (w 0x1cc21dec21b0e1a 0xafe12d83bd057e 0xef6172868b0e29 0xef4394848304d9) (w 0x1c340438089057e 0x1084392825b0436 0x18d2042c0850e7a 0x14e434b40878526)) (q (w 0xae138802b0113 0x20044db84c30b6d 0x1c4416c824104b6 0x21a418d426d810a) (w 0x13ac11a86a9118e 0x1cf42eb850f0216 0x1c34045808d04da 0x12c4396410b8436))))) (q (q (q (q (w 0x150c2a485450e7a 0x2342cc8aaf0a1e 0x21438882410116 0x8d434e83e684db) (w 0x208c136873109d6 0x1a5c169821b0e1a 0x1ce2085c10b056e 0x21a085c10b00d2)) (q (w 0x3543844087846a 0x35610d870d010e 0x150c2a480750e79 0x1c5406a87310b2e) (w 0x356045808d0216 0x6642cd856f0391 0x3543fe87288217 0x356113821b0e1a))) (q (q (w 0x2142608b470a11 0x666557854301aa 0x1c340e4c18d00ed 0x66439480d50436) (w 0x166428785110e5a 0xc2045c08b011a 0x137c38280d5031a 0x22c398821b0e1a)) (q (w 0x2145a382ac8063 0x19f2046c0d50062 0x2145a3808d0592 0xc40ce89970a86) (w 0x19402280d502f2 0x11c024806100c6 0x6661658830811b 0x23416b823904c5)))) (q (q (q (w 0x3540bc80850e22 0x24e439e408d84b6 0x23438a806d136e 0xc40ce89970a86) (w 0x3540bc80850e22 0x1840318065008a 0xc612d80470092 0x21438888170e29)) (q (w 0x19402288110942 0x11c024806100c6 0x67449b8996810b 0x3540bc889b05d6) (w 0x1840318065008a 0x21439e80470092 0x21604587310062 0x21447f81c90e51))) (q (q (w 0x19402280311022 0x11c024806100c6 0x35410d870d02f2 0xa5449882268063) (w 0xc439a821b0e1a 0x4432d803a8063 0x111c4f840118062 0x6e40c688da8077)) (q (w 0x2943e34045836e 0x137414840478f8a 0x18627588fc8093 0xb2c3cb868b0fb9) (w 0x18e29785d7014a 0x1d5405980c101ad 0xc341888b750012 0xddc1c785af045e))))))))) (q (q (q (q (q (q (q (q (w 0x1ea43dc869705a6 0x233437b80a50eda 0x1242b0852f0a0e 0x126031852f0bae) (w 0x224a031c1cd00ed 0xa12013c0270052 0x245a032c8c516b2 0xd5c3724085887e)) (q (w 0x290c37080230052 0x1fda045c0270de2 0x2ce272808d868e 0xa405983570dc1) (w 0x1b9401386f10046 0x1bf41408a908047 0x8c36b40278116 0x17d40044023804e))) (q (q (w 0xa60a6898c804f 0xfac34a84af151d 0x35623684968117 0x106c0a6808b1009) (w 0xaac07b811c8117 0x25cc0d940d7854a 0x147207bc023073a 0x75c27e419d8422)) (q (w 0x190c2db89910556 0xed4314806f013a 0xb645098ac115be 0x8c120880112a2) (w 0x12f4013409d8062 0x6ce1f88360804f 0x16f42df841309e1 0xc401181e2839b)))) (q (q (q (w 0x78e01888ee83af 0x1842108c031101d 0xc4026421b8062 0x89e0188614809b) (w 0x1ba117c0310c05 0x2082037c0230062 0x187212dc0310046 0x1fe2136c0230062)) (q (w 0x17e2148c0230062 0x8c30042a58046 0xafe01185fc8557 0x18a2003c023000d) (w 0x26ca164c0230062 0xc453b43578046 0xc422543778046 0xc40118a0c876b))) (q (q (w 0x8c0188a84877b 0xc401183fa87cf 0x8c018832a87f7 0x1086011882e8657) (w 0x54a225c0310c81 0xc409841538046 0x8c39f41318046 0xc438b446d8062)) (q (w 0xc41eb44718046 0x8c55643d78046 0xc4011839e8907 0xc40118a8c873f) (w 0x12c601185d2895f 0x12f601880231695 0x130e0188023169d 0x1a020b6c03102d9))))) (q (q (q (q (w 0xc45b344d78062 0x13f60188aa089e3 0x14760118031100d 0x15be01180311705) (w 0x15a2c0c0311561 0xdfa02bc0230062 0x17721bfc0230062 0x19422cdc0310046)) (q (w 0x13a22d0c0230062 0x1352274c0310046 0xc40e944d58062 0xc404b41d38046) (w 0xc425f40978046 0x8c018809a897f 0xc4011841e8137 0x16c601889fc883f))) (q (q (w 0x116e011803108b5 0xc6011803108e9 0x78a011c0230405 0xa940f1420384b6) (w 0x1e003863088eb 0x1e0a2e2c2ab04d9 0x174e4dc876d04ea 0x13f203dc07b0fc9)) (q (w 0x9e43bf45dd8a2e 0x40c1da45ed8fca 0x154c35d410383c2 0x188a2f8c6cb0d6e) (w 0x17d60408287130e 0x165203dc29900f5 0x96c1dc429991c6 0x17de31082908773)))) (q (q (q (w 0xdd22fcc66503c5 0x4e438d45f78bee 0x1fe03f834a8bfb 0x60a1a5c6970bb5) (w 0x1b22300c26d0c76 0x1f0a29ec5d70a7a 0x259c3cf45d794ce 0x1d2a301c0ad16a2)) (q (w 0x180e3d7860313ba 0x1242308c60b04d9 0x1f241a787c5069a 0x180c0f48827001e) (w 0xd3c126879e869f 0x170a1a7c60303d2 0x1f042718295070e 0xd3e30187c9069e))) (q (q (w 0x13b43e18a510f3d 0x10ac14a85bd0d9a 0x16e402387af0c06 0x2dd451b4047869e) (w 0x21021a7c0470ec6 0xd3c3cf83878826 0x11c51a85ea869f 0x11e3d7834f0ef2)) (q (w 0x1d8a1a7c54f0521 0x29ec3b14491834a 0xb94082897c89c7 0x1efa082c28b111e) (w 0xadc29e43ef87de 0x16f637b89268b73 0x283c2ca81d302a1 0x4b62a2812d0b82)))))) (q (q (q (q (q (w 0x2d520a8c2811239 0x137c45441d385ea 0x2bc23a4545846a 0x187c14845c1814e) (w 0x7a41c587ba8b87 0x7322f5c8270717 0x138427384ed0516 0x28b43f341cd8bd6)) (q (w 0x1dbc3f681cd0f0a 0x3427087df09da 0x2eea0e6c5eb09ce 0x7342dd42198432) (w 0x24aa0e6c5eb0826 0x17ae3ea81e917aa 0x12ea301c25b1655 0x21f430146158906))) (q (q (w 0x1eec41b876e8c07 0x187e4af87de8c3b 0x1e143ab81070c39 0x2f340d08a2a8c3b) (w 0x41c3b746238f76 0xff43dd46238c46 0xa5c0d086f70f56 0x1fb40e687ab0bd6)) (q (w 0x2aac3c2861d04ea 0x9d6311861d052e 0x188c13a80cf0edd 0x103c1c540cf8c3a) (w 0xa42067c1c1019e 0x20fc0674275873a 0x187c00f80ce852f 0xa5e14b87850472)))) (q (q (q (w 0xa5c3ea8a430861 0x33c43b80cf039a 0x1f6c0d287d8819f 0x7c5be41cd8ece) (w 0x16ec276875b0472 0xa5e0a181a50832 0xa5c3b488190efd 0x16fc1398143039a)) (q (w 0x7c20c85bb09da 0x286c3f14297814a 0x50c0e6800f052e 0x106441385bb09da) (w 0x1d6a14bc0a5003e 0x1ab416c8b8b126a 0x73414b82d71722 0x7c00780a50286))) (q (q (w 0x10642dd84ed104e 0x33c20c8841052f 0x219c41d87a28717 0x1e9c3d2823b1756) (w 0xff605281430c56 0x1d443a9809111f1 0x50c17b80a507fa 0x1d8414a89e08123)) (q (w 0x1ed405287b7034a 0x2be425c43fd8286 0x128420785bf052a 0x2443db87b51382) (w 0xe2c05281430d5a 0x219c20e4091819e 0x16dc46789810ea2 0x23442df440f85ee))))) (q (q (q (q (w 0x1e940d2875f052a 0x11ec052840f0f4e 0x1dda14ac1ad07fa 0xff63bf877516c6) (w 0x6b41fe82390529 0x41214ac1ab0a1e 0x24414a83fd8596 0x1d7a048c0cf0716)) (q (w 0x10d45e942959202 0xf1c09b438b808e 0xa2c56e81fb111e 0x21dc1c5413780ea) (w 0xa2e521838a83f7 0x174415e81370d59 0x1c2c0fd87d10a3e 0xe2c491877a8717))) (q (q (w 0xa2c3e68b41093e 0x23b20fdc1fb0b8e 0x28d42e3843f11d2 0xa2e0fd8a4310ee) (w 0xf121c5c62d0521 0x58c28543c59342 0x16a4109872f0336 0x143c43285610cf2)) (q (w 0xf1426d85cb056a 0x7ec023828b087e 0x66e48b8b6082c7 0x172c1b5850f0a0d) (w 0x150c21f819b0846 0x3c0fd845d0bc6 0x58e145804702c6 0x3a604c80f501d1)))) (q (q (q (w 0x58c14789310381 0x11c50b88ec8337 0x702109c1fb0b8e 0x28020e0c1631486) (w 0x58c0e082130d82 0x2b43a3419b8336 0x11c4cc81048383 0x58c43280010d5a)) (q (w 0x1d4a005c00b0336 0x268451a810591d2 0x2c02381fb087e 0x4861ba81208017) (w 0x28d43a988370ed5 0x209c0078b990806 0x2c2c785c70016 0x2c126800b003e))) (q (q (w 0x1d42005c0c710ee 0x110c0104163815a 0x66e4a987668043 0x1f643da846d0f85) (w 0xa24429800083f7 0x84e2ef89510efa 0x84c58e89131221 0x1f0422e810f009e)) (q (w 0x114c17d81fb0aa6 0x43e2ef8ae10d3a 0x154c3d9842b11d1 0x1a7422982fb03f6) (w 0x1d3a109c5df15c2 0x7ec2a98213021e 0x177c34e845305f6 0x8d4598410f95c2))))))) (q (q (q (q (q (q (w 0x12b425487d88427 0xfdc192832f0b82 0x17c42db8a5307ea 0x2894353424d8bbe) (w 0xa3e1f588050517 0xc6c3bf82d71031 0xb5434b82330512 0x2b842a984510d4e)) (q (w 0x260446f432f829a 0xcbc31b834b0a1e 0x534208828f16c2 0xcbe57085430bbe) (w 0x176c28789810561 0x2f1434b436b8d2e 0x2b8411a82931676 0x5342088636878b))) (q (q (w 0xb2c58e8b2105f6 0x2b842ef85390bb6 0xdae1e28af506d6 0x16bc17d82351641) (w 0xb2c1cc8451163a 0x2b842a185df0d2e 0x1bcc018410f821e 0x2e542f881fb04ce)) (q (w 0xdac21585df05f6 0x1df411c824c83f7 0x9cc1448b61065e 0x2e541478af503a2) (w 0x104410986a705aa 0x10ac08781fb029a 0x2b842a185df06d6 0x7ee1498828821f)))) (q (q (q (w 0x9361b684330845 0x1a7a147c06f0c95 0x13c58a42fb8472 0xbcc17a8009060a) (w 0x13541f984e885eb 0x25a197c1710882 0x9f416c82410172 0x35205cc74b0f1a)) (q (w 0x1f0a06ac411029a 0x9f6287852f16c6 0x8f415282c103c5 0x2b44978bc304ba) (w 0x22c42db436b8506 0xa0c1fb83f90496 0x55c152424b815a 0x78c125825702d2))) (q (q (w 0x112422382830412 0xfe419680ad07ee 0x1f1c3d780ad0d5e 0xcb41b54157808e) (w 0x112422386af02ae 0x1ebc05683f907ee 0x8420abc0470f8e 0x5a635787af088e)) (q (w 0x10e421a86ab0421 0xdbc096416982d2 0x19dc51a8b5c825b 0x92e3bb800b0122) (w 0x14aa1b5cbd90ef1 0xdbe0e1857d0afe 0x168207bc55501ed 0x16b21ccc5551492))))) (q (q (q (q (w 0x8c2db43c58ac2 0x1f2a011c32d0966 0x8d4597410b8216 0x103e034878c8807) (w 0x9e43bc82730d7a 0x11c3e382830e96 0x152453a87c08833 0x179c16b88c90f8a)) (q (w 0x11642b387cb0bc6 0x12e412885cc883b 0x2e41208ac084a3 0x2e63c680470f8e) (w 0x23dc47288df0205 0x1abc3e18053056a 0x116a081c4a1109e 0x10ac3e487af1532))) (q (q (w 0x1abc24d8499091a 0x1f2a184c30b0612 0xc2422c85670bce 0x1f0a184c21505ae) (w 0x1f1414fca67053e 0x10c60e187ca8617 0xe14101430b8616 0x246c11c890b1582)) (q (w 0x1de43e588a10412 0x166417282eb0756 0x1f2428f8bbf0b2a 0x1abc18487c50616) (w 0x89416b80470f8e 0x79c3534203860a 0x11143e485db0a12 0x16642cb850f0a3e)))) (q (q (q (w 0x1e320f3c2250f8a 0x1ccc17487c9154a 0x169c2d287630012 0x1f1c0f3823507c6) (w 0xf2c1828215008e 0x85405d87cb0406 0x2ee17980ba8407 0xf743e28697053d)) (q (w 0xd7426c421587c6 0x8e4131817909a6 0xb9e173868c853f 0x213411b829f0f81) (w 0x10ac48b429f8b16 0xfac3cf827d0bb6 0xe6c2ed427d8f5e 0x9f43e2430588a2))) (q (q (w 0x47213ec305053e 0x21cc47980f50716 0x95c4c88adf152e 0xadc34b83e90f8a) (w 0x8e4173878d04fa 0x1f1c10a89870ef2 0x2ec3e582d7008e 0xc1c22883a081eb)) (q (w 0x175a08ec2d70d2e 0x16c22885db0a6a 0x12640a58534842b 0x64c3bc427d8bb6) (w 0x3cc1df84d90766 0x1a9c0e286d90f1a 0x179c3e1845904fa 0x1f0410a858b14ce)))))) (q (q (q (q (q (w 0xb5c08e81c5909a 0x47607a80bb0f96 0xa2c34e885d16ad 0x3d408e87c50b5e) (w 0x2ec3e5820305ae 0x2b7c4f7809681eb 0x179417287790472 0x11ec2d7850f177e)) (q (w 0x3d43e4820305ae 0x25a08ec0bb0f96 0x15443bc823915be 0x2a6c3c685e505ca) (w 0x1f143e482d708f6 0x2ec07a87cb023a 0xedc1ee86de823b 0x1e342f282e7088a))) (q (q (w 0x1f2416b858b1536 0x47405d87cb01ea 0xf8c173840e8177 0x1f2408e80bb0f8a) (w 0x22410940bb81ea 0x22611a83e30b5e 0x3d60a6841d0931 0x1a9c22882d108a9)) (q (w 0x8942cc411d88a6 0x1a5c1a5831f0a1e 0x47407a83cb07ba 0x261c0a680890f8a) (w 0x1de43b1874b05da 0x9e414082830f92 0x1f1c05d82730832 0x62c03b4089808e)))) (q (q (q (w 0x2f41168009051a 0xb2c1ee87cb0f1a 0x199c18c8525042e 0x162c0448289029a) (w 0xc7422289d88177 0xe3c00481470a0e 0x162c04483dd0736 0x52c06e418b8796)) (q (w 0x37634b8525062e 0x8b40c782230361 0x63e14380dd00ba 0x63c2f9818b0f95) (w 0xa1c06e83e50082 0x17a05dc0bb0112 0xc6c3e1814b113e 0xb2c18281e7034a))) (q (q (w 0x1d8c26487cb01e6 0xf2c2c580890176 0xb2c0f38b088177 0x63e023808901e6) (w 0x1e3428386e90f85 0xc641cd838f0596 0x2240a6829301ba 0xf2c05d818f0ef2)) (q (w 0xc340c542038b16 0x2ec0c7822d0d2e 0xf2c0f3858b0796 0x111404a418b8b16) (w 0x176c29b818f8f86 0xc6c0a5848f00be 0x79e1e5858b060a 0x62c0f382cb0171))))) (q (q (q (q (w 0x22423d87cb0406 0x1de402387c704f2 0x1e3205dc1c30176 0x2ec3e481bb055e) (w 0x1b641db83788317 0xebc3e5405f80be 0x4540b482908377 0x242a0801882d3)) (q (w 0xedc36f401982d2 0x8242c5805b0032 0x153c2e682c30b96 0x6ec28f85930aa2) (w 0x62c3e58a9b0f1a 0x661e580bb0f92 0x6402f839b0cd9 0xf2c0c587cb031e))) (q (q (w 0x17bc3e540198b16 0xeb42fc837280b7 0x140428184ab0702 0x8440a9859280bf) (w 0x17c103860d0177 0x238453389090586 0x10c4222820913c6 0x162c35787c30a26)) (q (w 0x183414c80ba80bf 0x2ee35785e30bca 0x67435281570e95 0x246c3bc8083055a) (w 0x162c35781e304b6 0x55e15b80470f8e 0x5a60418acd0ec5 0x1bc3258acd1545)))) (q (q (q (w 0xe140b487791236 0x153c2a887c102ae 0x17342e580bb0a92 0x1e3428f80470f8e) (w 0x17a037c0891536 0xb0c455405f83f2 0x55c104806e82af 0x1de202fc05f0f96)) (q (w 0x9cc14382930172 0x17c0a187c880df 0x12e426187ae8173 0x128428888f904ae) (w 0xef410a41578f86 0xadc15c82bb0752 0x11140ab80950bc6 0x1abc06e837d0862))) (q (q (w 0x17c3e4858b0112 0x1e3411d80b90f86 0x25423d806e812b 0x1f0c248808900b6) (w 0x273407a405b8172 0x1d8c3a5814d023a 0x9e414082830ef2 0x1f2400c80470f8e)) (q (w 0x16e02d809580be 0x574415820706fd 0x178c0b58173038a 0x111404a84b911f2) (w 0x70c3e584a10a22 0x1f0c02d829d0596 0x6402f87c90172 0x2d5c34e40198b16)))))))) (q (q (q (q (q (q (q (w 0x2c2a02dc28b0bb6 0xfa4399834b0b4e 0x1a742d289d680bf 0x16ba04ac05b00be) (w 0xfa429c84990622 0x25604a869708a2 0x16bc11a8a710ec5 0x1a5c3c683e90a72)) (q (w 0x11c3e382b70596 0x1d8a05cc0190f8a 0x128418d82350562 0x14bc34e87c30296) (w 0x22414585db0a1e 0x3d605c80190f8a 0x17c24585a50635 0x1f1404a80b901ea))) (q (q (w 0xed202fc0890032 0x9744bf84bb07e6 0xdf40b887010dde 0x2a943c682c70b9a) (w 0x16bc11a87630b9e 0x11c3e3847b0d5e 0x1f1402f87c90832 0x1bb205cc2b70032)) (q (w 0xadc05c850f00be 0xfa4163840e8173 0x1f2400c87c50172 0xffc3e140b980be) (w 0x1a453d878d01eb 0x1f2404483390ec6 0x2e400c87c500be 0x1e3405c83fe8033)))) (q (q (q (w 0x17c3e4808900d2 0x2e608187c28113 0x11ec00c879f0112 0x12ba00cc05f0f92) (w 0x178c2f281270416 0x131c262833f0216 0x150c23d80690f1a 0x1f043e184a70032)) (q (w 0x17e00c85690ac6 0x127c2ae855b095d 0x2e2044c5e5024e 0x178c04487c10ac2) (w 0x150c23d805f0f96 0x202c1a5405f8032 0x10ac48b87ae8113 0x23ec1d287628173))) (q (q (w 0xadc16583e90f1a 0x1f2405c85db0696 0xbbc049410380be 0xa0c3bc87630e96) (w 0x15b408182790502 0x40e00c80470f8e 0x4744c38af70111 0x1d8c3a58093029a)) (q (w 0x9e414082830ef2 0x222049c0470f8e 0xf1c05c85db060e 0x17c3e48019130e) (w 0xc1c05c85da82af 0x1d2a05cc05f0f92 0x10ac08e87af147a 0x7bc09c8300823b))))) (q (q (q (q (w 0x55c05c80890606 0xd2c11a80190442 0x1f2408e85db0596 0x83412b40b980be) (w 0x1e3405c823b1192 0x4742ed82b70596 0x17e02f87c90126 0x1d8c0b888350f5d)) (q (w 0x40c3e0849f00be 0x1d2c475877880bf 0x642a188e9125a 0x16cc26e87c1093e) (w 0x1a9c3d782d10466 0x9c43b183eb0856 0x1eba049c05f0f3e 0xb2c3a5878d0da6))) (q (q (w 0x24c2ed8993056e 0x1e7c138876307d6 0x21ec249409380be 0x642a1840d0216) (w 0x1e3402f879f07d6 0x24e04987c900d2 0x2e63d788e90e95 0x18cc22c85e30f95)) (q (w 0x642a188c30836 0x2e402f879f07d6 0x252402fc0930856 0x4e41e380088127) (w 0x52c18d84990442 0x14e434e869708a6 0x62081c59d0b3e 0x15c42b3410b916a)))) (q (q (q (w 0x6422c810b0f96 0x17345a184b88217 0x51c1e6856d1302 0x10ac085849916ae) (w 0x167408187c90126 0x17e00c805f0a1e 0x8242e682c30175 0x1f1400c85430b96)) (q (w 0xb5c533409380be 0x1a9c29a81f70f86 0x2ee02f87c508a6 0x150c05d872b0931) (w 0x1f2402f87c50032 0x40205dc50f0126 0x29bc0938201051e 0x242453382670b2a))) (q (q (w 0x52c29a87c3034a 0x1f1400c85430176 0x143c04987c900be 0x179411289428177) (w 0xb2c1e5806f0b2e 0x150c23d85db0932 0x2ec02f87c50032 0xb44118896e80df)) (q (w 0x642a1806f0d4e 0x1bc0d580f280df 0x2e2037c0bb00be 0x2e6037814d0856) (w 0x1e3411d8ad10f5d 0x2e42ed82b70596 0x1f1c037814d0e96 0x24a037c0bb008e)))))) (q (q (q (q (q (w 0x1f1403787c90a3e 0xdbc3e5406f80be 0x2d3454f409380de 0x13fc2ca83a70a9a) (w 0xbf40d2851111f2 0x2e40fc87c28173 0x1f2c00c8543140a 0x1f1404987c100de)) (q (w 0x129c05c406f80be 0x15fc2bd87c10f86 0x1f1400c85430ace 0x1ba02fc06f00be) (w 0x17c3e58019136a 0x2f0c24189ce8033 0x17e380817103c6 0xfba037c9510ef1))) (q (q (w 0xf5c2f140938a3e 0xccc3d740b98f86 0x9e40a80268177 0x9e01389850509) (w 0x2212049c0190125 0x9c3e2410b85be 0x25a43b1411d8126 0x34c1a880351126)) (q (w 0x12141ec86c10e96 0x179c3bc82d70246 0x118c4f6893b0ce2 0x295c380859b0422) (w 0x4743e589f500a2 0x10643df86af0126 0x1e32049c40f0032 0x47624f80d39406)))) (q (q (q (w 0xd6c02b844b01cd 0x255c0b8817307ea 0xccc24f83d5106a 0x1b24488898881cf) (w 0x1f2408e80190596 0xb2c1ff40938126 0x2e04473832a8247 0x5fc0c0891308c6)) (q (w 0xe8c11c827904c6 0xb9417387cb0ef2 0x1ebc04982d705d6 0x643df86af023a) (w 0x1862049c0470f8e 0xffc16b82e70c36 0x1f1c11c8279023b 0xb2c04987c1008e))) (q (q (w 0x57617283fe82af 0x5a616581570ef2 0x64c30c898714e9 0xe7c4b2879e82ff) (w 0xecc560833b068e 0x55c231878d05b2 0x13d400c87bf0f96 0x60611c80930f82)) (q (w 0x1de43c6817f03b1 0x25b43e5818102d2 0x116404987c10032 0x204c444891882d3) (w 0x99c5c0851c8303 0x5c425d84cd0de6 0x20c069418b8942 0x1abc250818b0ec6))))) (q (q (q (q (w 0x24c3e080190f7e 0x34c491877881a7 0x34e3e187af0942 0x1f120b4c7af02d2) (w 0x35a0c5c4450196 0x26c40c540d782b2 0x5fc14381930f86 0x24c3e080190f7e)) (q (w 0x1d8c07d874a82b3 0x9e414082830ef2 0x3ee02387c704e6 0x2884020416982d2) (w 0x1e7c2f3815905ae 0x24c3e08287059a 0x1f1448480f482b3 0x43c682e50596))) (q (q (w 0x6040b487cb02b2 0x3d600c80930f82 0x8fc1fb89f7065d 0x162c3d7820d02a2) (w 0x43c686c101ea 0x1efc35781590ec6 0x1f2c0b485c70032 0x1f1c04987c10302)) (q (w 0x55c06940f5808e 0x3d43bc89510f1a 0x6043e5816901f6 0x1212069c0930f82) (w 0x178a07ac3570b62 0x34c23987cb02d2 0x47207dc0930f82 0x9e44a8878d0596)))) (q (q (q (w 0x11140bf87790472 0x5a402387c701f6 0x1f0406984730f96 0x76a07dc58b0126) (w 0x1f2c2c580f30596 0x1f0407d80d308e6 0x20b403b411d8126 0x47423c83c70782)) (q (w 0x1d8c07981a50f86 0x1f2c00c858b01f6 0x24c3e080d308e6 0x1e34174812281e7) (w 0x15141e080010e46 0x642b08a65148e 0x24c3e080d308e6 0x271207dc0f30f8a))) (q (q (w 0x4158878d0a1e 0x34c23980190ec6 0x1e3208ec0930f82 0xc74165828700de) (w 0x4bc08e82351472 0x11cc3e581690272 0x1be04987c101a6 0x47611a84df0dcd)) (q (w 0xf8425d80bb0f3d 0x1d8c0b882b10a1e 0x1bc23c856d023a 0x1f1407d87c30942) (w 0x34c239801901e6 0x1bfa037c0930f82 0x34c239806f0102 0x1be04987c10032))))))) (q (q (q (q (w 0x2ee04984730f81 0x1d2c53d805f0abd 0x1de404186c10ec6 0x844343829113da) (w 0x295c4fa878d044e 0x178c10780690e02 0x1f1c3df86af0bce 0x11c00c806f0f92)) (q (w 0xe8c069c0930f82 0x6405d87cb08f2 0xb1c1ff40f388b2 0x1f1411a84df0a62) (w 0x34c0f1854f0172 0x295c38089f50bc6 0x24c3e087bf0d5e 0x3cc09c811508b2))) (q (q (w 0x1f2400c80690f1a 0x11dc3e540b980de 0x2e607987630172 0xb8c22782b707fd) (w 0x1c044fa82270ca6 0x1f2c52b85e7149a 0x29ec0b887c30176 0x1abc034878d0172)) (q (w 0x1f2420c87bf0f8e 0x1164023801900de 0x2e60798139022a 0x9d205dc1d70bc5) (w 0x643df87cb1596 0x3ce17589ba81a7 0xd5c108844308fd 0x1efc4fa86af01a6)))) (q (q (q (w 0x1f243e5839d0412 0xe2069c01900de 0x182c31d8a1d00be 0x20c10d85910ec6) (w 0x1de454984851146 0xe7406989ed1276 0x1a43c686af0bc6 0x8243df89f50f96)) (q (w 0x1f1c20c80930f82 0x1bc3e480470032 0x1d8c02f874a81a7 0x2a0c3bc80830d82) (w 0x1e3435782110522 0x82456589f500d2 0x1bc3e480470f8e 0x34c3df87cb08c6))) (w 0x149c04987c10032 0x1bc3e480190f7e 0x8f 0x0))))))
set_option maxRecDepth 65536 in
private def yy_delta1 : List (Nat × Nat) := [(0,0x7f038015003b),(3,0x11b0210088024004),(4,13825851550),(5,16711131221),(6,17114800363),(7,17047691390),(8,0x9804801600a0038009),(12,1843290),(13,16711745688),(14,0x3c41d00e106782f41600a0),(15,0x7c839c1c20c9),(16,68726658179149),(17,0x31a05502280dc04a004),(18,0x11600f006002e012),(19,2089201),(20,0xf10708370192099),(21,0xfd07883841920a9),(22,0x7c833815c09e),(23,0x5f02e016e0a9),(24,0xc205c02a80b0044004),(27,0x8400a0030009),(28,0x840120030009),(29,8389304397),(31,11275534473),(32,13423018121),(33,8389484589),(34,0x3a01ce0bd05c02c0152088),(35,17046577242),(36,0x7e83c41d6078),(38,0x19902600b0038004),(39,15906611389),(40,69825901371471),(41,15704498285),(42,0x1e00ea05d02d80fe05e),(43,0x1e40e206d02e8154032004),(44,16913244333),(45,0x3f41e20ee07083781a00bc),(48,0xf107703b01920a9),(49,15772115115),(50,17114734775),(51,0x1e00e607001fc0de060),(52,1024059),(53,0x2dc07003781a80cc01f),(54,0x7f01d80e006e026),(55,2072666),(56,0x1d40b60388154092036),(57,0x6702fc14e09e),(58,17114710203),(59,162),(60,0x7803a80b4024),(61,0xf007501fc0f006f),(63,0x73032018e09f),(65,0x7382ec16e0a9),(66,68725986992201),(67,0xf106482a414c099),(68,0x3f41e20ec07083781b80a0),(69,0xf10708324170099),(70,0x74039c1920a9),(71,0xfe071030816c0aa049),(72,16711950460),(73,843866),(74,0x1fa0f107703841bc0be),(75,0xfe06002d00f805c01e),(77,68725584338948),(78,0xfe03b01c00dc044018),(80,0x1e20be05b01e40c0039),(82,16980582641),(84,0x7d01c00c803a019),(85,68725181227033),(88,0x3c41d00e106782e0160099),(89,15503794345),(92,1826906),(93,0x1fc0fa06b030817803c004),(94,0x7802a00fe03b),(95,92367097372712),(98,0xef075839c16e097),(99,2040008),(101,0x7103701ac0c2049),(102,12550742100),(103,16913473660),(106,0x7f83841b8099),(107,0x49823406602d00f807603201700a004e017),(110,0x1fa0e106602f81700a9),(111,0x3c41d00e70670324152099),(113,0x1780bb03f81840b805b),(114,0x3841700a8050026412c094),(115,0x1e40e20670308154092004),(116,0x11a01d0078036015),(117,0x7f038019007e),(121,0xff075839c1bc0bb),(122,0xe206102f013005c02c00f0070030004),(123,0xfe07d03081780b8018),(124,69822746910767),(128,0x26007f03880c4058028),(129,0xfd07883bc1da0e1),(130,0xf004c01c00b8055),(131,16711876777),(133,69825901027375),(134,0x1f80ed06602f81700b0),(135,0x1fa0ea07302640fe06f),(139,0x3801b80c804201f),(141,56631426072623),(144,0x52823406a02e016c09c04c02100e8038015),(146,0x5b01e40a8039),(148,0x700284136098),(149,0x1d40a804c01a80aa037),(150,0x7103601ac0ce06102d815009004501700b0044004),(152,0x550228094038012),(153,0xdf05e02ec15409f),(155,0x7f83e41760b7),(157,0x5d02a0066028),(159,0x7e83b01b80bb),(160,7248076835),(161,16980467937),(167,0xe005e828413c098),(168,66523809259540),(169,0x18802f814407e02e),(174,0x7582f01760b7),(176,1400997),(177,0xea04c01a80aa015),(178,0xe006401800aa019),(182,0x18402601200700300148070030004),(186,46734613487624),(187,11544101029),(190,56628540153864),(191,0x75839c16e0a9),(192,17114652894),(193,0x24c03601700a004e022),(194,0x12603180b8050027),(195,0x24c06601b00b804e022),(200,7181099043),(202,0xe006402600c0055),(204,0x7e83c41d60bb),(205,0x1d40e605401fc0bc028),(206,0x7802c41560a8),(207,0x7403981920b605802b8152099),(210,7584178217),(211,12282306713),(214,0x7e83ac1c20bb),(215,0x1d20bc05c02a414a0a0),(217,0x1ba0d8068032418c088),(223,62129789599789),(224,0xc804c0154090015),(227,0x3fc1fa0f007503981760b7),(228,15503532199),(229,0xf007501bc0ce054),(230,0xf00750398150066),(233,0xff05802a413e099),(236,0x7002a00fe03b),(239,0x1e00e605d02d80fe05e),(241,0x18402600b0038004),(244,16913268829),(245,0x1e00ef075037c15c0a7),(246,0x1e00bc05c02a014a0a0),(248,0x7e82ec1700b7),(249,0x6602f414a095),(252,17114685665),(253,0xbc05802a413a099),(254,0xf005882b81580a8),(258,0x12a01d00b0056027),(260,8389533741),(264,0x18902600b0038004),(268,0x5b02ac1500a7),(269,0x18c02600b0038004),(270,0xe605f82d814e0a2),(275,0x19502600b0038004),(276,0x13003800c405c02c),(277,0x13003800c4058028),(279,0x19102600b0038004),(283,0xf006883381980c8),(289,8389353501),(290,0xfe07803bc1d40e6),(291,483363),(293,16711598134),(294,0x6b02f016c0aa04d),(296,68726725296185),(301,0xc2813805c01e),(306,69826572542026),(307,876589),(308,876599),(309,0xff078839c1c209f),(310,0xc6013805c01e),(311,0x5f02dc14c099),(312,0xf107603841920a9),(317,0xb605402600f2039),(319,0x7e83c41d60cc),(322,17114587310),(325,0x1fa0f107703841ba0d0),(327,0x98813805c01e),(328,0xc4013805c01e),(330,0xc805402600aa028),(331,0xfd07c83841920b6),(337,0xbc05c02d80fc076033),(338,0x1850210088024004),(339,0x1e00ea05d02a00fe06a),(340,0xf005d02a00fe070),(341,0x18d0210088024004),(344,7248560169),(345,0x5e02ec15409c),(346,15704498268),(351,0x1890210088024004),(355,13691756731),(356,0x6f02700f80700370190078030012),(358,0x73832416e0a9),(359,0xfe07302a00fc06c),(362,0x1fa0f107083741700a0),(365,69826572410959),(371,13825990843),(378,0x1fe0f106e834017e0bd),(379,16711950489),(380,0x77833817e097),(381,30790016950294),(382,7584145453),(383,17114685623),(391,0xf003801840b6019),(393,0x78839c1920b7),(400,0xbe05c02dc1520a3),(402,4631060530),(405,0x6102a813805c02c0110078038004),(411,0x288054026012008a042),(416,0x146027012008e042),(417,0x146033013808e042),(421,0x7e83b01b80cc),(423,0x31007f03881bc05c01e),(431,0x1d00e707083401920c4),(434,0xf105f02a4140099),(435,0x1e20e10648318152099),(437,0x1fc0e605b01c40c2036),(439,17114652897),(443,0xfe07d030813005c02c00f0070030004),(447,0x7f02f812c08a03a01700b0056022),(449,53332622811205),(451,16711753911),(452,0xfc07301f00dc046),(456,0x1e20e7070832416c036),(458,0x7703ac19c0aa),(459,0xe106c033418a0a0),(460,0x1fc0c205c01f80e806c02e),(462,8523595823),(464,0x1c20dc06802800fe03e),(474,0x3001740b405402600b0038004),(476,0x1800a204e026012005c01e),(477,0x3f81e00ea07002d80c003b),(478,0x3f813809803f01d80b0038004),(479,13691871431),(482,0x3c41d80eb074039c1a00b0),(487,0x7103081700b604f),(493,0x2a0070030014409c04c),(499,0x18803f813807e03b),(502,0xe006e834419c0c8),(504,1810629),(509,0x6102a813805c02c00f0070028004),(510,0x7e83e41760b7),(512,0xfd07802e00e0033),(513,0x1e20e105e02e0152099),(514,0xfe07783a81cc09f),(515,0xfd06e02f00c4024),(523,0x1c20de06e0340192099),(524,8389345337),(527,0x3e01e40e204c02400f407402900e0060024004),(528,0xc4818c024004),(531,0x7f83ac1ce0e1),(541,0x1fc0fc07803980f806f),(551,66524480462884),(564,5704810521),(566,0x7f03381840b6055),(568,0x3f81c00d406602f01700b601e),(570,0x13008402c0110070024004),(574,0x3601920b80548280132094),(577,0xc2818c024004),(580,0xf007503800da060),(586,6577365060),(600,0x1c00c205e027013009002e0160070032004),(606,0x6c0338154038012),(607,0x3080710260110038004),(609,46733874995221),(612,17114710199),(613,0xe706482e016e0a9),(614,46733002571795),(615,0x7703a01ce09e),(619,0x3e01c00da06a02600b0038004),(625,92367366217818),(632,0x31207103381840aa004),(636,0x31a054026012008a042),(637,66524413272105),(638,0x3e01b409803a01c00c8048004),(642,60480320782378),(653,0xff073038016c060),(654,0x15408a02c0110070024004),(660,0x1e00ea07301fc0c205b),(664,0x1e20eb074039c19a0b0),(665,0xf107703ac1760ad),(666,0x7e83b41d609c),(669,0xff05e02dc1600a9),(670,0xfd07803a81c00bc),(671,6577365069),(672,0x7e03c01da09d),(677,0x7883bc1d609e),(678,62129655570479),(682,69825498677279),(685,69825901379663),(686,8523669551),(691,0x7f83841be0ae),(694,0x7883bc1ce09e),(695,0x6c03381700aa01c),(700,17114685647),(704,0x18403881b4038004),(705,0x77833814e09e),(707,0x3f81e00ea074039c15c0a6),(708,0x7f03c41d80ea07403981600ae),(717,0x3f81f40ce04e0160078038004),(720,0x9c03f01d00d805c01e),(732,0xfd07803a81c003d),(734,0xe106402dc150099),(736,0x154098042016008802a004),(737,0x95813805c01e),(738,0x13808402e0110078024004),(745,0x7c02d8150039),(750,0x3e01b40d603a01c00c8048004),(756,0x7f038818409e03e),(758,0xf807502d80d4039),(762,0xbc05b82bc1520a0),(763,0x1a809c04c025810805c01e),(765,0xe7070832413e099),(766,0x6f831c17e0a7),(767,0x3801ba0be05e02c013c098),(768,0x13806c02e014009c04401e),(769,0x1fc0e0051026012005c01e),(770,0xfd07683ac17a0bb),(772,0x6702b8132097),(773,3252489),(775,0xf1075839c16e0a9),(776,0x84813805c01e),(777,0xe105f02f016009f),(778,0x1850220090024004),(779,3186987),(784,3219787),(789,5704851481),(790,3219739),(795,0x1e20e106e036019a0a0),(797,3252519),(799,3219805),(812,12483739699),(816,3252551),(818,3187019),(821,0x1e20ee07583a01c20cd),(826,68725584338964),(829,0x4c00e003801600a4048008),(830,0xee07582f415409c),(834,0x1d00c905802a4148099),(837,843835),(841,0x7e82ec16e09a),(842,0xe106f03601a0099),(843,16980213949),(846,0x7e83c41da09c),(851,0x7e83841ba0ac),(854,16711630906),(856,12483739746),(858,0xeb05d828c0fe05e),(860,4899495972),(864,12550856857),(871,17114685615),(872,0x7c839c1920b7),(874,68726389317673),(877,69825901322319),(885,8389451853),(889,35),(891,13423149193),(896,1024045),(898,0xf107583a01ce0c6),(903,0x5d02a0074025),(911,0x5f02dc15e0a9),(915,0x1e20eb070837c15e0a1),(1021,68726725288021),(1023,0x7003200c0045),(1024,69826370822199),(1025,0xfe05401f80c4044),(1028,0xf107603a01a00a9),(1030,0x7001fc0be054),(1037,9999974485),(1038,0xe004c01800aa015),(1039,0xfd07703ac15409c),(1042,0xf007783a81cc09f),(1043,17114800353),(1045,62129789820970),(1049,6174711837),(1050,53881774612516),(1051,46732935503897),(1054,30789547139077),(1057,3758505989),(1059,0xba05401c40d603a),(1060,1884165),(1062,69826572509246),(1065,0xf105e02e01520a0),(1066,69825498669118),(1067,30790016860180),(1068,12214804485),(1069,16712007881),(1071,696325),(1072,5),(1075,16711999657),(1076,0x7f833817e067),(1077,0x19c0bb053029014609e),(1079,17114603710),(1080,0xeb05e02ec14609a),(1081,8523472958),(1082,0xe70708378192096),(1083,16712081609),(1084,15435726907),(1086,8523489359),(1087,0xf0070836019009f),(1089,0xfe05d02d80a803f),(1094,0xee074039c16e0a9),(1096,69826572509222),(1097,6912786470),(1098,7382818886),(1100,0x1fa0f107403341920b0),(1102,69826572509278),(1104,8389533788),(1105,0x710308178092020),(1106,0x7e03c01d406d),(1107,0x7e83c41c20bb),(1109,8389533756),(1110,0x3b81d00e701f00e006e032),(1112,0xc605d02a8114070032),(1115,0x7883a01ce0cf),(1116,0x1c20d8054826412c088),(1117,16040058942),(1120,0xf105f02f01700a9),(1121,0xf10708378192099),(1122,17114579127),(1123,0x1fe0f1074033c1920b0),(1124,0xf107082f8152099),(1126,0xf107703b01ce0a9),(1127,876594),(1129,0x146027012008e045),(1130,0x5f02dc1520a6),(1132,0x3a01ce0b805b82c0152088),(1133,12684927138),(1134,2089191),(1137,69826572066863),(1139,56628607336493),(1140,6174711833),(1142,0x1fc0fc0780398130018),(1146,32439351353369),(1148,7584178244),(1149,0xf1076039c1a00a9),(1150,0xf107703b01d00a9),(1151,69826169856038),(1154,0x7103701b00c2049),(1155,7248633892),(1156,69826572542046),(1158,0x77039c18c0b7),(1160,0xdd05f02f017609d),(1161,12818833502),(1162,0x5e80e0064024),(1163,6174711881),(1164,0x7f837819c0ae),(1165,69827108986911),(1168,32989107265556),(1169,802871),(1170,7248314409),(1172,0x6602a00e806c028),(1173,0x7103081780b8049),(1175,0x5501c00c8048019),(1177,6577225763),(1178,7248601129),(1182,37387153735700),(1184,0x1e20ec06802c00fe03e),(1187,0x1e20d005801f40de05c),(1189,0xf20490148098048019),(1190,14832083004),(1192,69825297080375),(1195,7248601156),(1196,7584178212),(1199,843826),(1200,0x7f83c41ce0de),(1208,6107603021),(1210,0xf1076034017e0af),(1211,62128984006692),(1213,32989308715044),(1215,68723235127325),(1216,15705358435),(1217,12282282143),(1219,13825990839),(1220,16980345019),(1221,54429852565540),(1223,0x73833816e096),(1226,0x17c0b705782a4132096),(1227,7382818854),(1229,5704810525),(1230,0x6102f01700aa04d),(1232,68727060832347),(1233,0x7e03c01c0054),(1234,0x6f81fc0e2067),(1235,53880298070055),(1236,0xf204901800a4048019),(1239,69826371133531),(1246,0x7703a01ce047),(1247,0xbe05e02ec14e0a3),(1248,0x7501c40da054),(1249,0x7e83841ba0bd),(1250,16980476091),(1252,17114800311),(1253,843831),(1254,0x5b82bc1520a0),(1256,7181492283),(1258,0x77039c1920a9),(1263,0xf107703a019a0b0),(1266,68726725238869),(1268,15435849812),(1269,69825498406943),(1270,69825498374175),(1274,8389402653),(1275,6510256205),(1276,92366560911444),(1277,88517196349520),(1281,802875),(1284,7181205540),(1288,0xe006883301900c7),(1289,0x7f01d80e006e016),(1290,53332421550100),(1291,53332421550105),(1292,0x6e81780b601a),(1295,46732935462937),(1297,7181197362),(1299,0xf007502a00e006c),(1304,0x7f038819c076037),(1305,53332421550153),(1306,2039961),(1309,46733204062237),(1311,0x5502480e0052014),(1312,68725584339012),(1313,16711999689),(1314,59379332751396),(1317,6174711827),(1318,0x7f01c00bc052024),(1319,0x7c03a80f0063),(1320,62129588314185),(1322,5704851476),(1323,8389402701),(1325,0x1fc0f007503800de060),(1329,0x77039c1920a6),(1330,0x7883ac1ce0c9),(1331,69826572542014),(1333,46733808050213),(1334,0xfe07803a80fc044),(1335,62129655504975),(1341,8389484585),(1342,0xf007301fc0de054),(1345,69826572116015),(1347,0x5501d80e0052019),(1348,0xfe05b01f80f2039),(1351,15101321390),(1354,68725181620297),(1355,69826572148783),(1356,8389304349),(1359,0x14a02d0138096045),(1364,0x1d00b805802b0152088),(1369,0xe105f02e0160099),(1370,0x1fc0f807802e8150078),(1372,0xfe06782fc1740b6),(1373,54431530131476),(1374,46732599926804),(1375,68725651447858),(1377,0xfe07802e8150054),(1378,0xfe07002e815007e),(1379,8389492795),(1380,17114603703),(1381,69826572460111),(1382,8389238825),(1383,14831755284),(1384,0x7902a80f0064019),(1386,7181492279),(1388,0x7e82f81760aa),(1391,0x7f01c00dc06401f),(1392,0xf007503980fe06f),(1396,0x1f80f005b01fc0ce036),(1397,0x7e02a00f8025),(1398,0x5b02600f2039),(1399,0xb605401c40d6036),(1401,0xf007503980fe05e),(1404,11274977317),(1407,0x7e03a80f8063),(1408,0xf105e02ec15e0a0),(1409,0x7502a00d8044),(1410,0xe005b01f40ba036),(1416,0x7083781a0099),(1419,0xf007503980fe03e),(1421,0xc805b01e4090039),(1423,0xf107083781b80c9),(1424,92367500353595),(1430,0xfe07002e8150060),(1431,0xe105e02e0160099),(1432,0xe105e02c0152099),(1434,46733808001061),(1436,0x7002e80c0033),(1437,0x3f41e20dc05e02e0160099),(1438,0xfc07801fc0ce054),(1439,0xeb05d82981480a3),(1442,68726725296165),(1444,0xba04c01e4074039),(1449,0x1fc0fd05e81f8070014),(1453,0x17c0bc05c02b41520a0),(1457,59380809244745),(1458,0x7f03200fc045),(1464,0xfe06401f80b8055),(1467,0x1900ba05402600aa03a),(1468,0xfe07e03c01cc054),(1469,0x3c41d80e807003301900b0),(1472,6510256157),(1477,0xf007502d80da036),(1478,0x1f80c805402600f8055),(1481,0x6f833817e0ae),(1482,0xfe07503980de054),(1486,15906152610),(1489,0xf007501fc0de054),(1491,0x1d40c803e81b00aa024),(1492,0xe8073833817e09e),(1494,0xc8054015408a025),(1496,0xfc07c03a80f006d),(1497,0xea07002a00e2060),(1498,0x1e00e006402e808c03a),(1499,0xf806401e00aa045),(1500,0xf005b01e40e0039),(1502,0x7c03200f0045),(1504,1024107),(1505,66522869604371),(1510,0xfc06401f00aa045),(1511,0xfc064016c0aa014),(1515,0x7f038819c0c205b),(1516,0x3f81cc0b603881840b6036)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready1 : fits4 (runProg 6 (evenMask 217) (yy_bank0,get4 yy_bank0 0) yy_prog1).1 yy_delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def yy_bank1 : Store4 := carry4 6 yy_s2194715 yy_delta1
set_option maxRecDepth 65536 in
private def yy_prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x143c02fc0630a11 0x11c3e285610b96 0x1f24034878d01e6 0x24c3e080b900de) (w 0x11e037801903d2 0x1ae231806b0bc5 0x2ee05d84610521 0x34e3bc808309c5)) (q (w 0x1a43c680bb13da 0x1f0c01080430422 0x1f0402389f50d5e 0x1efc03787c90126) (w 0x3e406940198032 0x1f04034878d0032 0x11c3e184190126 0x2d1200cc06f0f92))) (q (q (w 0x1f1428980790942 0x1f0c00c87cb12c2 0x1bc3e480b9008e 0xaaa00cc0930f82) (w 0xc1644021847e 0xe4398241013a 0x54412a80ff0b01 0x11d2021c1710562)) (q (w 0x1fca023c37106da 0x1ab43cb406f801e 0x1b4443b8b7880f3 0x1b0400d80cf0016) (w 0x2de200dc13707fa 0x2622049c0cf0016 0x181429a88710212 0x1d204ec077138a)))) (q (q (q (w 0x1ad403b40b98ae6 0x1ecc05c800f101a 0x27604e80cf0016 0x2e610c83bf0a19) (w 0x6c12589cb0139 0x1d2401a817c813b 0x92c43b82f70f3a 0x3c59e87610036)) (q (w 0x24400581ad104e 0x2e4269400f813a 0x158426d866b09a2 0x150433e82b28173) (w 0x1ecc05c81ad0a12 0x244005801b001e 0x184a031c063013a 0x6742e682b705ce))) (q (q (w 0x6c05c87b70a3e 0x18c2bb8575005a 0x244005800f0f66 0x8dc24c40bb813a) (w 0x7f400f805d00b2 0xb9c0a381330636 0x147c0d685cd056e 0x2c00d80b90f6e)) (q (w 0x2ec016809d0122 0x1ecc03185750aee 0x274048800b001e 0x274048800b019a) (w 0x1ed40d287b6801f 0x6e0668761001e 0x33c0078a7b0f69 0x3343b0801b014a))))) (q (q (q (q (w 0x3c165853c8037 0x2c06780a50122 0x170c0de400f8036 0x7e0d781ec8037) (w 0x24c08382970001 0x290c209800f0d5a 0x732016c877070e 0x3c356824112be)) (q (w 0x139c00684e109da 0x92a016c02d10b6 0x92a016c02d070e 0x16e412b40599392) (w 0x33c05281c104ee 0x3c35680590482 0x2c0488a350e8e 0x36006802d0f3a))) (q (q (w 0x24400688670001 0x1ab4016879d0016 0x1a2c3d1400b801e 0x3c356802d0016) (w 0x2c1a680c68017 0x1eec5e688f88017 0x13ca006c7e70fda 0x2c277400f8016)) (q (w 0x16600587dc805b 0x1ee202ec00b0ea9 0x2c3d440638016 0x24e00587f08123) (w 0x1e0a04ec00b0fd5 0x2c14d40a58016 0x2ee00587e48173 0x1f4a063c00b0d85)))) (q (q (q (w 0x2c3b640cf8016 0x3ce0058ab481a7 0x2eda07dc00b1761 0x2c5de41078016) (w 0x4560058a4e8213 0x17b208ec00b0ba5 0x30c4ca400b8016 0x15b426f888c8247)) (q (w 0x2fe05f80d2825f 0x18a099ca8900dd 0x2c6c0484125824a 0x55e5a48078826f) (w 0xe420acc859018d 0x87c0f541698626 0x62e176871e82fb 0x37a0c7c0170a39))) (q (q (w 0x4c2e040df89ca 0x44e08989108327 0x5b207cc27901f1 0x16d4458416d907a) (w 0x406080822a833b 0xa4c18f811101b5 0x9cc5598aec81b7 0x474179822d0223)) (q (w 0x2bb4464811c8357 0x6be4e087b6835b 0x6ee05d84a11405 0x10b448b83130121) (w 0x70622e8018837b 0x23ec2ed856b07d9 0x1e20e1c2cb119a 0x3ec0dd850f138a)))))) (q (q (q (q (q (w 0x6e103801a81f7 0x9ba0ddc32707e9 0x231417884c902fa 0x71613b805c82fb) (w 0x73634b84510ba9 0x7ea05fc281017d 0x75e29c869d0d2e 0x3820edc2351012)) (q (w 0x12040f3c13d1036 0x2bb413981e683d3 0xcb41a0889483cf 0x13425d858d0cc6) (w 0xfdc05782530ade 0x79c24383a907a6 0x1a8c13982fd03d2 0x105408e803d069a))) (q (q (w 0x21a0f3c49f15da 0x6b446183670bfa 0x126a0f4caed023a 0x1cc11681b706ba) (w 0x4d41a284090012 0x106c139814d1172 0x105a0f5c11d007a 0x6ce20d803d0366)) (q (w 0x6dc0d881f3003d 0x241168073003f 0x47413983e507be 0x8b41cb801e8363) (w 0x6cc2358a8f00e6 0x4d40f581b106c2 0xf40a680e11172 0x7e20d8273023a)))) (q (q (q (w 0x2ba4039c6a70939 0x106c0a6831d0462 0x6ac2b3869481c3 0x2cc3be413595da) (w 0x9cc09a813301c2 0x7a400f811d0836 0x8b418e40e195da 0x53413980c10012)) (q (w 0x47401e841b1172 0x3841ef81e9003e 0x105423e401f814a 0x492060c11d04e6) (w 0x64060809f142a 0x1df2060c01f0ef6 0x120422c81e70302 0x38600c80a5085a))) (q (q (w 0x5ac0b9854d0259 0x1dda096c95912ae 0x2ee400f877b01c2 0x29457680c1027a) (w 0x57c5ce88fc8183 0x74c46381b90b06 0x30411a84eb010e 0x2bb408e803d04e6)) (q (w 0x5142b640c1814a 0x230418f8061043a 0x8d427581b902be 0x1dca070c087007a) (w 0x15ac06f413580d2 0x13ac11a821f033e 0x2e7407040df810e 0x8d40dc815f11b6))))) (q (q (q (q (w 0x9cc2758087007a 0x38608e80a515da 0x1dec070836b1771 0x3040528aed003e) (w 0x1e1200fc11d0166 0x150c40f40c19156 0xf544ac800b0b2e 0x2945dc801f026e)) (q (w 0x25640a1800a81c3 0x59c0b080e10ef6 0xb4c03b818d036a 0x89411a8bb90182) (w 0x29408e8273008a 0x50c2c34045856e 0x1dc08e818d06de 0x2945dc82b70182))) (q (q (w 0x36c34b845681c3 0x2c4420883e9092e 0x22ec2d540db846a 0x5d4092415f809e) (w 0x57c24c83cb02cf 0x2413581390266 0x6b411a801d05ae 0x4dc052811d01c2)) (q (w 0x3860228033003e 0x44403e80811751 0x29408e80e1045a 0xd6c199877680fb) (w 0x2940198bb907aa 0x4ca040c01f026e 0x277c2a185690bca 0x1e12070c11d046a)))) (q (q (q (w 0x2dec34b850f0b9a 0x8d415b801f01c2 0x2041b282d7023a 0x2bb408e807d0ef6) (w 0x43203ec045014a 0x15b446689df0d3a 0xc1c188877b0102 0x1f40a681450292)) (q (w 0x2bb408e8273008a 0x2c142e74045814a 0x1f63c282b708f6 0x53400e82e70269) (w 0x1e1403e877b0142 0x47411a80a515da 0x2aa40198166803b 0x740ed82d10796))) (q (q (w 0x2bb408e8273046a 0x7600f8137014a 0x35424b89a50265 0x294576814d0822) (w 0x1dec07387768067 0x4dc05286a30066 0x492019c77d003e 0xcc4e1877b01ce)) (q (w 0x7c09b86a3014a 0x745dc80c10efa 0x7615b80a5008a 0x442022c2b70181) (w 0x2422c822d1226 0x1cc43f849707ba 0x53400f811d0822 0xdbc09980a515da))))))) (q (q (q (q (q (q (w 0x11434b82d11386 0x7400f858b005a 0xd641928342808b 0x181c330803706b6) (w 0x27ac54b825b04da 0x1dcc46e81331596 0xf5406082cb0cb2 0xb426080450ef6)) (q (w 0xa0c08e81a10b16 0xadc00f8137014a 0x28cc092402d803a 0x11600f81370032) (w 0x21a41f182f50931 0x2bb40a681ab0ace 0x25d45c9808880e7 0x1a744e183e91572))) (q (q (w 0x1f634b82d30596 0x244c22c8411092d 0x1f43c2894d029a 0x2840a680730266) (w 0x137c3be80450ef6 0xadc00e802d0f02 0x760528aed023a 0x9cc00e88530239)) (q (w 0x1e144a385e4805b 0x11434e8940808b 0x10ac08e823505ae 0x23040528aed0292) (w 0xb409e84870796 0x8d4597877b0856 0x2bb4139801d023a 0x10bc07b402d814a)))) (q (q (q (w 0x2cec3c2801908ba 0x8d4597877b005a 0x2bb4139801d023a 0x1e1a016c0a50506) (w 0x1dca016c02d004e 0xc6417580c1057a 0x171c4d0877b029a 0x2ee400e8aed04e6)) (q (w 0x11600c80a5005a 0x2cc411886a70065 0x74576811d06de 0x1e14052802d1772) (w 0x28cc3bb4033808a 0x4dc00c80330ef6 0xa3c0804033803e 0x17842cb81bf11c6))) (q (q (w 0x3d2022c46308c2 0x165c29185210aa2 0x46418a82250b32 0x24ac451813d01fa) (w 0x1842022c3d5008a 0xd6c2f280370aa2 0x179c23181250666 0xa0c08e81a10bd2)) (q (w 0x1dec1ea80330266 0x7c09b802d1772 0xb5c0224073814a 0x9cc3bd8073008b) (w 0xa0c351811d0342 0x4cc00e801f026e 0x2940168bb90066 0x84416185cc80e7))))) (q (q (q (q (w 0x147c080859907a2 0x21cc12d86450522 0x4740d085e50aa2 0x4dc3c287010d46) (w 0x2ee40198133003e 0x6200fc0a5005a 0xcc099801f08ce 0x7e01981330bce)) (q (w 0x143c2cc83cb0741 0x89411886a70bb6 0x7408e801f1662 0xb45dc80330266) (w 0x2945768073029a 0x7c16b8318803f 0x9cc00e8073029a 0x9e400ec0a515da))) (q (q (w 0x257c0598058803f 0xb600e801f0472 0x29ac5224033823a 0x1f6034807880e7) (w 0x143c092810900e5 0x1ce00f80330122 0x20600e8aed0389 0x13ac55481f50371)) (q (w 0x8d40eb4089807a 0x30608a82508143 0x38616c81c10bcd 0x1a9a073c0df00c1) (w 0x3d659885db0462 0x147c07bc9e50031 0x27b41a785e281fb 0x15441a741019506)))) (q (q (q (w 0x4461048092821b 0x2a0c2f181530bc9 0x4442e682c30422 0x147c04880c707a2) (w 0x7428f85930126 0x4cc00f8093013a 0x4660e484d28223 0x150c03d805f00f9)) (q (w 0x24c03981330222 0x1f4049405f803e 0x147c0604111803e 0x30600f8093013a) (w 0x33c482854300e9 0x3040fc8091013a 0x24c04e81110a3e 0x35202fc05f003e))) (q (q (w 0x20408e80f51386 0x245c048407580e6 0x49403a80cf085a 0x1d600c801f00be) (w 0x10f4162822f0c9d 0x23c00c40c18882 0x4cc00f809d0122 0x1d600f806300ea)) (q (w 0x1cc08e81cd01e9 0x17c03a80cf0102 0xb608e802d003e 0x15b417c846f01b5) (w 0x100c46488fd0162 0x1d626f8235029a 0x2e00e82690015 0xf12058c56d099d)))))) (q (q (q (q (q (w 0x1d438285311422 0x84206ac23509be 0x42c4f682910e02 0x33c0288a5713ea) (w 0x24c09980c7003a 0x2c06a80590092 0x204039802d0066 0x7600f8273023a)) (q (w 0xbe4237807f0815 0x1044464854b0aca 0xfa4163807c80ff 0x74201807f0b5e) (w 0x2c024809301aa 0x7c039808104e6 0xcc08e802d046a 0xdea005c02d004e))) (q (q (w 0x248c052401d8726 0xb64538078803f 0x20aa019c16307f1 0x8f4010401b8036) (w 0x29bc093801a8043 0x6e4848a670a8e 0x22b40c281a1001d 0x1132039c2630b6e)) (q (w 0x245c1ad899b07a2 0x2cd441a407d8666 0x99c00d407f8b6e 0x128c0c940818de6) (w 0x21f419a83b881ab 0x60a06dc59311f2 0xcd44ab40f582b6 0xa4412d82110b02)))) (q (q (q (w 0x4461a3890c8217 0x31608880c510e9 0x4440628577151d 0x47625087b4818b) (w 0x1dfc19984a10929 0x4960b487750eee 0x12e425b80f10261 0x64a099c50f0d3a)) (q (w 0x2b3c1fa81d1065a 0x20ca09ac42b0d4e 0x99c0f14137886e 0x141209cc13712e2) (w 0x23fc0238617040a 0x99c09b8139047e 0x11e2a985b70de6 0x63a09ec1a70e9d))) (q (q (w 0x8fc13384bb026e 0x5c425088cf047a 0x63c59a84ba828b 0x2a7c1324149847e) (w 0x5449e415391f2 0x1682009c0170026 0x16dc130820b0476 0x127c23184610bca)) (q (w 0x5bc25c40159122 0x11fc2aa8602802f 0xfdc074842482b7 0x128428c801681d3) (w 0xfe41278a08802f 0x1bcc2db823f031e 0x26ba0afc2670942 0x26720b3c7b1172a))))) (q (q (q (q (w 0xc8c2fb4169887a 0xfd4211839d0db6 0x11742aa847102d2 0x3a20b5c42d02d3) (w 0xfd419686f3000e 0x8641ca40079496 0x5be26884d30692 0x8fc5c584bd0ef9)) (q (w 0x1dfa0bac5b70472 0x9620c0c23902be 0x4b20c2c1931576 0x1edc35587b5035e) (w 0x63609b815e825b 0x6ae02c8ad50149 0x189c148802505f5 0x117c08b8480804b))) (q (q (w 0x6b642382a6822f 0xb6404b40bd817a 0x176a04bca9715be 0x6c628784b5122a) (w 0x1dac1658171080d 0x100411d82870f2a 0x2020d9c4a1119e 0x1ed40d784a11406)) (q (w 0x2062888080836b 0x176c3b4850f0561 0x2043c982cb0106 0x58a0dbc5b50476) (w 0x1da40f881510512 0x2f646782cd017a 0x233c20082890209 0x1edc3f181b30856)))) (q (q (q (w 0x1dc414381f0820b 0x1fbc50181a50f36 0x1e0413487e28367 0x294454180da8373) (w 0x1e4c3b985470a22 0x1c42a380da837f 0x1ca038c77f1716 0x90405a854310ea)) (q (w 0xb6450988010c76 0x6fc54b826d00e2 0x1c602a845908f6 0x108425f80230999) (w 0x16dc148825b04da 0x60448d8a830047 0x4dc3bf800b02b2 0x6416d89710102))) (q (q (w 0x1ce0dc81b5053a 0x246c04b82db00e1 0x1964467877f0f26 0x2c23d81b500e6) (w 0x3344fc40718372 0x78416240738f6a 0x171c05384cd04ae 0x26044918780812f)) (q (w 0x248c3bf40b580e2 0x260405a829d0102 0x1c44c086b100e2 0x2d4c56785d880e3) (w 0x2c53689070986 0x1fbc3f485110f7a 0x2d6082807180e2 0x81c0ea82a106fd)))))))) (q (q (q (q (q (q (q (w 0x242441588cf02aa 0x256447c826514ce 0x29543d240db8a8e 0x69c072410582c6) (w 0x27c0a682890186 0xce1998a550066 0x1bcc05e8135036d 0x644b880330f4a)) (q (w 0x24d2019c1b501b6 0x1d443b483f700ae 0xb9436088d502c6 0x280c4cb879302f2) (w 0x212457080db0fb2 0x2d40da80331302 0x6cc038403380e2 0xce01987e90942))) (q (q (w 0x1c625f80a70905 0xfe205ac33314aa 0x50c019407180e2 0x1f6c4e887948067) (w 0x261c06e40bd8fc6 0x36e14383df07ca 0xf22072c18b151d 0x3744c38345003a)) (q (w 0x91406d849308a2 0x760728287059a 0x59206dc3bb0f1d 0x23c3a340dd942e) (w 0x23e06e87530e9a 0x1ec4066888310a9 0xcc00c808f01bb 0x1d0c3158774811f)))) (q (q (q (w 0x28cc3c441658eee 0x24ba0c0c78f0f16 0x207411c81b3957a 0x6d6005877b0e9a) (w 0x3a42f1862d0219 0x10b422e855502d2 0x33400c8169836a 0x6de27a8033053a)) (q (w 0x77c2f1854313a9 0x6d60da87b0837f 0x6fe0da845d037d 0x1e543c885490029) (w 0x7164af87da802b 0x6dc04781bf0031 0x9340ad41b78066 0x11742168909073a))) (q (q (w 0xd3400c8169036a 0xcc14e80cd011e 0x1540e080da811f 0xcc0db808f00ab) (w 0x36e44185e6811f 0x1dec3c78a310f99 0x90416c80d682b7 0x35e518806d1426)) (q (w 0x2f0c12d84210085 0x2be408082e10472 0x6d43bb87610e92 0xe742f3886102d2) (w 0x5a43db827b05b6 0x23c01984f5053a 0x1d3441b87648087 0x620b4c77b0f62))))) (q (q (q (q (w 0x7040b440438086 0x10e0218033011e 0x4aa02bc0570561 0x10c14e80730102) (w 0x2bbc3bf412b811e 0x4ae04780430256 0x289c20081710bb9 0x4ac35f87e30ed6)) (q (w 0x23c13d85c70172 0x38a021c043053a 0x38e00c80b9885a 0x150c531800f02dd) (w 0x56c036880102f2 0x18b4074406d8f1e 0x3a621689ed0202 0x70406d89510032))) (q (q (w 0xcc021827b00da 0xc94155406d811e 0x91c15183f50146 0x179c00c842d142a) (w 0x9b43a186a30382 0x1ddc56589eb152e 0x10c03687730ef6 0x3843ca406d8066)) (q (w 0x1b4047c7810fa2 0x10c02a80430066 0x10cc03e40438066 0xdc48b899b097e) (w 0x18fc30387a10ffe 0x19c086825b0166 0x1acc0d080c90a9e 0x25c409b8022806f)))) (q (q (q (w 0x246c11c8a8308ca 0xdc2f180190047 0x246c54186b30b8e 0xde0218033019a) (w 0x33402ac45d01d1 0xde00c829d006e 0x215402280b30ee9 0xdc351877b17b2)) (q (w 0xa4c0d082cb0192 0x2c01980190086 0x24941a9816c806f 0x160402581a90b32) (w 0x3fc32682c503ba 0x5c40a8825b089e 0x2a0c2e382391236 0x164c29084fc808b))) (q (q (w 0x5c4022854f10fa 0x1dec35987650472 0x12e14e80c90b8e 0xb6c02a80450ec1) (w 0x116009829d0192 0x2e042db80970841 0x11400c406d8472 0xcc02180370096)) (q (w 0x1ddc2168398808b 0x6422e8855073a 0x10c019804b008a 0xde0058037053a) (w 0x20ac48381550035 0x1f3c52d848904ce 0x1f440b587b68037 0xdc00c84f50066)))))) (q (q (q (q (q (w 0x200201bc0370372 0x1e3c56f82d90006 0x15444140038ef6 0x11622e885512a2) (w 0x18ec06b806d0f15 0xa44136864d0c5a 0x2b2c5418adf04b6 0xc02281a10026)) (q (w 0x2c02180c90cb2 0x107a022c033006e 0x27dc5c085b7016a 0x2b0c3ae844f099a) (w 0x171c02280010e1e 0x2c32c80130006 0xcc02180c9006e 0xae40b9897a808b))) (q (q (w 0x27ac56586f30656 0x1dcc3bb8a3b152e 0x19640098003008a 0x10c06480370016) (w 0x28ec0af40038066 0xdc001808e8087 0x14840a040038066 0x156c1de82dd0c02)) (q (w 0xbf424f884d1122 0x118c2d04037952e 0x1e44448889d0416 0x116565825f02fe) (w 0x156c10581270c01 0x127c4268997113a 0x65426587cd00ce 0x68412f87b10de6)))) (q (q (q (w 0x6405c80cc8097 0x2b40d940558596 0x29f4022874f0476 0x5fc2f185e7113a) (w 0x1ecc47a8036808b 0xae41fd40378e92 0x8ec51d80ad15a2 0x8ec4af874f00cf)) (q (w 0x118c00a8a97006e 0x21240d0825f008a 0x12c565805502fe 0xde0198003050e) (w 0x1d3a022c2830e91 0xa0c11d806d92be 0x1540bf803702ae 0xcc00182870096))) (q (q (w 0x16d402b88e8806f 0x156165815c8097 0x1d743a2804b125d 0x12e05f870f1586) (w 0x2fc000801300aa 0xde0198003006e 0x1ec400d82830085 0x1e4a00dc7cf0e9a)) (q (w 0x26bc0a940438102 0x1d4202ac7b51746 0x28ec033805782be 0xa44310801300aa) (w 0x1564f58acb152e 0x1a6c3a8813902a5 0x188402a80450506 0x2a5c4f5829104b6))))) (q (q (q (q (w 0x10e0418acb0086 0x17d45ad8321039d 0xb94349812915b2 0x52022c2870596) (w 0x10c0228af300aa 0xcc01b80030036 0x54c141875080ab 0x1540ab83e70c42)) (q (w 0x14a40228acb162e 0xdc00d80030086 0x25dc06040438066 0x24840b885b507ee) (w 0x2040b1876902a2 0x1cc05f80130b8e 0x2fc00080130096 0xcc01b801b0086))) (q (q (w 0xde0d380008037 0xc01986c10f1e 0x26f45da40438036 0x263a007c111001e) (w 0x3e061800f0aea 0x3c3c880151139 0x6c02186c1034e 0xcc01b80330006)) (q (w 0x6a007c01b0006 0x6b200ac003034e 0x6c00180150d82 0xc0198037001e) (w 0xb9456c400f8036 0x6e4d787ce802b 0x1d4c3e8830f0031 0x69c01bc033001e)))) (q (q (q (w 0x1b0415440438006 0x3c00180370086 0x3e0bd84748007 0xcc3eb8a170f79) (w 0xde00c80030eb2 0x2cc01284f10fc1 0x45c1e780c90d96 0x285421687ad014e)) (q (w 0x2c3eb87bd1466 0x1fbc01987870472 0x133420f40258006 0x3fc3de8a3312e2) (w 0x40b8815104aa 0x1b2c2e380250ee2 0x1e1c11c800b0fae 0x32400187ef0066))) (q (q (w 0x57a012c0370032 0x285c00c40439702 0x940d380368097 0x1543608ac480ab) (w 0xc0198037004a 0x1f32012c8dd0007 0xa019c77b1396 0xa1448c40378a36)) (q (w 0x241202ac5790d9e 0x1ecc0d7812d0396 0x19c5c0817480cf 0xdc02a89810032) (w 0xbac35840378006 0xdc0fc898110de 0x71201bc0250006 0xdc3c08239004a))))))) (q (q (q (q (q (q (w 0x27340a7853a806f 0x20942c28123045a 0x17bc1e388dd05fe 0x2b24039c8c505e2) (w 0x1d3a03ec003006e 0x2063e687b3142e 0x20e00182ff006d 0x10b4474813700ad)) (q (w 0x5f405e8bb300ce 0xdc0e3807d0032 0x2b240418003004a 0x172001c003006e) (w 0x2e0403840258096 0x2cc08385b713ee 0x18c067809d018e 0xde00180a50472))) (q (q (w 0xdc00189cb00b1 0x27201bc003014a 0x16400c800317ae 0x1bc01b80cf02fe) (w 0xb2c07140378006 0x18c001806f01e6 0xdc001804b819e 0x15e08a801e806f)) (q (w 0x1e2033c003006e 0x69c02c80450d16 0x32c0488067059a 0xdc03d80bb019e) (w 0x19e001809d00de 0x2ec2538073003d 0x19c46e805900aa 0x6ac05d401f8006)))) (q (q (q (w 0x23740fc8ac900cf 0x19e001806680e3 0x2944048840d0039 0x2ec04e806300ce) (w 0x76001801f00e2 0x2740598a510121 0x18c00e80030176 0x7600f81430006)) (q (w 0x7e2b0852f1199 0xa1c0d3804111b1 0x19e25081048083 0x1c603389230249) (w 0x1ce050829300e9 0xac020801f00e1 0x74039823509be 0x1ed4134877680e3))) (q (q (w 0xac020801f00e2 0x1c600e823509be 0x248c3bd8a170e85 0x7c00c806700e7) (w 0x19e11a84df0082 0x1e1a00dc8cf0035 0x6400d87e904d2 0x70c46686590a86)) (q (w 0x7c46e80670142 0x7411a84df0082 0x1964467401b80e2 0x6c06687b500cf) (w 0x7c26f82350082 0x2dc068401b803a 0x287c0b981310022 0x23a421e844107f2))))) (q (q (q (q (w 0x2cc00d4011815a 0x51c177831c8037 0x2d942348758803f 0x8e40b240418f7a) (w 0xac0a189810b6e 0x1e42038c01b003a 0x280c09a8047027e 0xac08289710de6)) (q (w 0x11e08189811092 0xa2c02d83070931 0x11c004809507c6 0x8d4143801f0316) (w 0x33443c878a808f 0x6c00e8143008e 0x10400c807101ca 0xae00e802b004e))) (q (q (w 0x104416a86370695 0xac0a680a10526 0x127c040402b803a 0x652023c0dd00e6) (w 0xba02dc08108da 0x1ec422e85e705ae 0x9c023828700b6 0x6400d801d0056)) (q (w 0x10600e80270082 0x8d4275889904fd 0x16e11f8132808f 0x26042db8659138a) (w 0x215459c85b680e3 0xa1c02288c105ae 0x2604015801d00e2 0x6c01381670036)))) (q (q (q (w 0x13ac44c86970056 0x740208047046a 0x101411085fe808b 0x1a5c03085890bb6) (w 0x18611a84eb1132 0x302022c0450031 0x16c13382571406 0x1f8414180ad0ade)) (q (w 0x1bc36587bd0eb2 0x3c402287e90fae 0x2604030850f0d3a 0x9c2e38041008e) (w 0x106015801b003a 0x257a022c16b0065 0x5ac02dc7cd1672 0x220a022c0450d82))) (q (q (w 0x11742f382d7005e 0x162c02287b1019a 0x6427a8293004e 0x7400d802b0082) (w 0x1eb451987bc805f 0x11c00c802f0fae 0xbe015801d004e 0xca022c1a701cd)) (q (w 0xce0878019135e 0x1b0400c89af00b5 0x6c017810f0066 0x6200dc02b0082) (w 0x6c075402f9466 0x9c02080a1008a 0x2ea00dc02b003a 0x6c025401d834a)))))) (q (q (q (q (q (w 0x45425c402b8006 0xac0b8805501f6 0xae001801b01a6 0x18a019c93500b1) (w 0x6c0698033037a 0x33c00c804901f6 0x5ac3c540338056 0x13d42c58b2d1642)) (q (w 0x292c27d818e8083 0x10b437983f5026e 0x1f5c3b8879b0f7a 0x6c00c80418082) (w 0x66401580650066 0x47c21440338056 0x155c27b88550b42 0x12842f182b10ab2))) (q (q (w 0x2c8422e875d0f26 0x192c33d40458036 0x2cb2023c227006a 0xac032825f008a) (w 0x11600d80190066 0x1fa43b881450f79 0x19400d80450097 0x11600c80330056)) (q (w 0x16e3b289350f99 0x16c16780b902cd 0x4fc28785a3116e 0x260c43580ef0226) (w 0xc6c11981cf137e 0x6409481611602 0xb9434980150d82 0x19401980450596)))) (q (q (q (w 0x2e5200ac02b0036 0x102015c9af142a 0x5143e7852f138a 0x9c00d87650f62) (w 0x5140b140338006 0xac0b3819b021e 0x12c00d845d135e 0xe0c27e402b8036)) (q (w 0x2be425c84bb0472 0x5ac000877713d2 0x13d42c585c708ba 0xc01380330056) (w 0x6c00a800b1092 0x24d447384d68083 0x1f8411c813712e2 0x1043c387710f7a))) (q (q (w 0x6c2c585c71092 0x9c019802b09ea 0xae00a800b0006 0x64404c83710b89) (w 0xe6421284230aaa 0xe7442a842d142a 0x10622e85e30aae 0x8e457c85dd0561)) (q (w 0x1043b08777023a 0x2c0ac801b0b8e 0x1040b587b48083 0x602020c0030b16) (w 0x1042978a65138a 0x9c00a801b0002 0x601580330006 0x12c2168a6516e1))))) (q (q (q (q (w 0x9c00d80010f7a 0x6401580330006 0x400a80568003 0x540248036802b) (w 0x15400a40018002 0x8432440018002 0xca40ff822909fa 0x12e44a589a90662)) (q (w 0x5140b884bb0f3a 0x5600b84a10b8e 0x242d183c306c5 0x3b41938b010636) (w 0x1a741fc80950296 0x23a4215813f0206 0x261f580ad0596 0x11a015c1450e91))) (q (q (w 0x12ec3ce88f50662 0x12840b88145002a 0x6c05f8013002e 0x288c27c821a802b) (w 0x1e2c28b823b11ea 0x5c40a284bb0972 0xd3400980170942 0x6c05f858b002a)) (q (w 0x4e0158001114e 0x1ed43c98a870ea1 0x2fc00088a70026 0x2414a40138036) (w 0x1a4c00d8741007e 0x12842db813b05ca 0x4c3b4875b0ec2 0x16f2004c0010036)))) (q (q (q (w 0xa24009c2d50052 0x8ec16a81b0802b 0x12e43bb878b0512 0x5340b881450976) (w 0xa2404540178942 0x5e00b80008057 0x5c13980130015 0x4004814d0036)) (q (w 0x4c00a877e8027 0x4004814d0036 0x1d6a009c001114e 0x240a68013002a) (w 0x19a004c0010036 0x35412c401384be 0x1bcc501897109f6 0x4c3da879302e2))) (q (q (w 0x2412f800b0cb2 0x1da2009c001114e 0x6c004801304d2 0x4e01387bc8013) (w 0xb2004c0090031 0x2408a80011406 0x34a004c0010286 0xc04e801b003a)) (q (w 0x600081430012 0x2ac11e823f031d 0x7c09740038b6e 0xa004c235050e) (w 0xe05683f9033a 0x1d8456380cd0f15 0x1eec28a80158562 0x11a200bc7b5023a))))))))) (q (q (q (q (q (q (q (w 0x6e0008757179a 0x173416080030569 0x1d1a00ec0530506 0x14c00e875116c6) (w 0x76189801b8036 0x2cfa00fc0011719 0x14cc03b8177032e 0x2dda016c5610c1e)) (q (w 0x183c016801f00d2 0x1e2a00ec313003a 0x2f0403487b5005a 0x76000801d0f76) (w 0x46200fc05301ed 0x2bfc491403389be 0x7400f80010f0a 0x20dc019876e803f))) (q (q (w 0x42b087850eae 0x2b433a8018806f 0x1a6c04d8018807f 0x7c00e8037007e) (w 0x5e0008016803f 0x2f0c4a586b9001d 0x3343b08af9159a 0x1a438080a90f16)) (q (w 0x8e400b8a650f3a 0x1aac3a487bb0eee 0x400e800b003e 0x765e78018801f) (w 0x641af84350375 0x7200fc4dd07d6 0x18c049801f015a 0x3e000800f00ba)))) (q (q (q (w 0x2c200ec42b0051 0x2fa00fc5fb09ba 0xad2004c00b0012 0x2eb4581401d803a) (w 0x6201bc053174e 0xfe000876f028a 0xfc0d389230f09 0xfe00087e715fe)) (q (w 0x26a00ec01d006d 0x69c01bc01902b2 0x76007803f003a 0x262c1c681e50325) (w 0x249441a89170d72 0x43b78aeb147e 0xce2b08032807f 0x1eac5e686f3007d))) (q (q (w 0xcc2de40418002 0xcc0208037003e 0x24007801f003a 0x78c0c78614803b) (w 0x1c0454c8acd099a 0x1822019c1710de6 0x5341d180d91602 0x113c12d809f056e)) (q (w 0x1bdc3bb891b10ae 0x78c208801f005a 0x2be4566897f149a 0x1c043c580cd0ec2) (w 0x1aac007801700d2 0x743dd87bd0012 0x62004c0270002 0x42400080931482))))) (q (q (q (q (w 0x24031800f003e 0x2a640a485b68013 0xc3a7400f8e02 0x3c2da849f157e) (w 0xa0c001c7010de6 0x6200ec7f50eb2 0x7e00087e7031a 0xac449081e50a59)) (q (w 0x234c449811b01ea 0xafc33f86390cbe 0xfe411f832d0042 0x2b436385b70a7e) (w 0x414186f3093e 0x156c00f84f5005b 0x1f7c24f825f069a 0x1c9c54740378002))) (q (q (w 0x10341f58b1f093a 0x162c01b87568083 0x127c12840378002 0xa0c138813d0a1e) (w 0x7401b8003017e 0x272c3c2401d8002 0x2c00180010fbe 0x9c2001c009003a)) (q (w 0x2fc2018029009e 0x1bcc007401d84e6 0x1e643608784801f 0x16dc000823b0472) (w 0xde00087df093e 0xf41b483f10051 0x106c1f5876709d6 0x4ec360875a8053)))) (q (q (q (w 0x16dc449833b06ce 0x166c31e891b0306 0x1bac2ae855b044e 0x2a640198029093e) (w 0x2437988490e02 0x69c401401d803a 0x8e411f8787031e 0x1bcc3808a990b6e)) (q (w 0xdc00e87e1093e 0x1fa001c0090006 0x2f343ef801d893e 0x64a014c0010f56) (w 0x128c52a8a950e02 0x1e8c199807f094a 0x11624f800e806f 0x240018029006e))) (q (q (w 0xcdc4994003804e 0x1340f1865d054a 0x10408f8a188053 0x90c2cd84670bce) (w 0x1aac5e087b50e02 0x156c00c80010f76 0x243d989e90026 0xcf41aa40378006)) (q (w 0x19cc15283db0652 0x62020c04d03c6 0x8fc02040478486 0x1bac02385b70de6) (w 0x1ecc3ce855b0e02 0x162c23d86ab0f76 0x33405f40418002 0xdc0208012808f)))))) (q (q (q (q (q (w 0xe004800313d2 0x2b41fc8a99031d 0x8f4049802b00ba 0x411c80a5047e) (w 0x257c00080930e02 0xc004806300b2 0x8d414980888027 0x42400e80588057)) (q (w 0x2403180130122 0x10c3f340038006 0x42da800f0faa 0x4e3fd87648013) (w 0x760018a650011 0x120c0b681dd0325 0x133405784a313ee 0x54412a85b7125e))) (q (q (w 0x1f543b78aeb0de6 0x61201bc0011086 0x4a01dc4a30076 0xdc53280530066) (w 0x4e0018843069a 0x7400984dd0119 0x16dc252803a8027 0x1b040168756803b)) (q (w 0x243cc878509ea 0x1f54028823b0472 0x1f7c4af80010fea 0x16d400740098002) (w 0x24007c701003a 0xd34009858b004e 0x118c25840098006 0x8e40c380510b36)))) (q (q (q (w 0x12ec0148005064a 0xe40d18bc30906 0x2be4526867b0452 0x1a43c580cd0ec2) (w 0x86c31d860b03c6 0x1aac38082110c8e 0x43dd89f514ae 0xd342c580270f7a)) (q (w 0x1600480030f62 0x4004c1a70ead 0x760d3874c8027 0xa621f824907ed) (w 0x7401481a700d9 0x2c05f82cd0506 0xa0c00980050006 0x4e002800b017e))) (q (q (w 0x2fc06680690f15 0x400280130f76 0x1eac01787d4800b 0x4e0008003000a) (w 0x1b043c7401d801e 0xa455f402d8e9a 0xa0c034802d087e 0x7400580130053)) (q (w 0x172449a40138006 0x84035855504aa 0x293435c803506ee 0x3343b08af90cf6) (w 0x191c10d80690f16 0x1aac52b82110d06 0x43dd870113ea 0x5c27a80270f7a))))) (q (q (q (q (w 0x1ec4002879d0b16 0x1e2c02380130006 0x400987bb00d2 0x10fc53282b4800b) (w 0x4e0008093019e 0x8fc54c818f07e9 0x10fc36a85b7047a 0x23a402e4017893e)) (q (w 0x5c069843f034e 0x404980cf00b2 0x44067401d8026 0xf2c4fd8b5a8023) (w 0x2aa40c4821d11b6 0xa4c0cf86850b5a 0x37c015803d010e 0x74052801100ba))) (q (q (w 0x5c06984eb046a 0xd3404980cf087e 0x46000801300b2 0x4e36081d900f1) (w 0x1403180030021 0x24404280928023 0x1406780630022 0x4a008c0010006)) (q (w 0x33c0318025034e 0xc03780110016 0x440058065000a 0x27940c687e68007) (w 0x400c80c5114a 0x16dc0ce84be800b 0x8e44a8800704b6 0x8c16d80f91236)))) (q (q (q (w 0x25c43f687f50f0a 0x1e000885f026e 0xc00c8005001e 0x2c16680be800b) (w 0x5fc01f4005800a 0x1bcc00687ab179a 0x3600780010006 0x3400780070031)) (q (w 0x6a003c003000a 0x17c05f817f034e 0x40028003000e 0x269c51d85a0800b) (w 0x157409383b10216 0xe242f1849f05fa 0x1fd43ef89970bca 0x4424843b0fda))) (q (q (w 0x69c4764007801e 0x1400580bf0506 0x1400380010006 0x1e1b780058006) (w 0x1f6a006c1f9003d 0x6421a88a1008a 0xc0038005001a 0x2642338428800b)) (q (w 0xa44332815106ea 0x16d4251848305b6 0x29341da821103c6 0x2be43de8acd0562) (w 0xb0c06684270ec2 0x1c042e6878b0f6a 0x11ec45080691782 0x43dd851f0d56))))))) (q (q (q (w 0x9e40348928800f 0x1edc26080070502 0x400287bb0006 0x1c4f48014800f) (w 0x143dd87b70a3e 0x482002c0010006 0xaac15c862f0cd2 0x130c19689771316)) (q (w 0xf3c52583f50062 0x285409b818d12e2 0x1b1c00c86f3085a 0xc00287d50fda) (w 0xa0c00440078002 0x4003800b017e 0x3c014800a800f 0x144d18005000e))) (w 0x24a002c0010006 0x274031800101fa 0x50006 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready2 : (runProg 6 (evenMask 217) (yy_bank1,get4 yy_bank1 0) yy_prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  let occ := fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
  by_cases h26 : occ 26
  · have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
    have u90 := (R u26 Z1269 26)
    have u154 := (R Z3564 u207 207)
    have good : Claims4 f yy_s2194715 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u7 Z1118 7),(R u107 (R u105 Z2200 105) 107),Z3321⟩,⟨(R u71 Z313 71),(R u26 Z1390 26),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3817⟩,⟨(R u6 Z651 6),Z1586,(R (R Z2722 u61 61) u181 181),Z3975⟩,⟨Z916,(R u6 Z1914 6),Z2853,Z4073⟩⟩,⟨⟨Z88,(R u71 Z1156 71),Z2280,Z3388⟩,⟨(R u26 Z424 26),Z1439,(R u57 (R u50 Z2493 50) 57),Z3906⟩,⟨(R u7 Z701 7),(R u1 Z1644 1),(R u50 Z2765 50),(R Z3997 u109 109)⟩,⟨Z951,(R u70 Z1951 70),Z2895,Z4105⟩⟩,⟨⟨Z189,(R u57 Z1229 57),Z2342,Z3519⟩,⟨(R u107 Z507 107),(R u26 Z1499 26),Z2594,Z3932⟩,⟨(R Z760 u32 32),(R Z1768 u43 43),(R Z2805 u114 114),Z4015⟩,⟨Z1031,(R u71 Z1999 71),(R (R Z3102 u122 122) u123 123),(R Z4134 u109 109)⟩⟩,⟨⟨(R u7 Z285 7),Z1333,Z2390,Z3645⟩,⟨Z579,Z1553,Z2681,Z3955⟩,⟨(R u65 Z824 65),Z1847,Z2833,(R Z4037 u106 106)⟩,⟨(R u6 Z1074 6),Z2043,Z3231,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u7 Z1126 7),(R u107 Z2214 107),Z3352⟩,⟨(R u7 (R u6 Z317 6) 7),(R u96 Z1407 96),Z2462,Z3854⟩,⟨(R u70 Z668 70),(R u96 Z1618 96),(R (R Z2748 u113 113) u125 125),Z3979⟩,⟨Z925,(R u6 Z1923 6),Z2858,Z4078⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1187 u32 32),(R (R (R Z2302 u41 41) u61 61) u173 173),Z3425⟩,⟨(R u26 Z433 26),(R (R Z1453 u61 61) u157 157),(R u57 Z2503 57),Z3916⟩,⟨(R u71 Z714 71),(R u50 Z1696 50),(R u50 Z2770 50),Z4003⟩,⟨(R (R Z977 u52 52) u148 148),(R u7 Z1967 7),(R Z2906 u128 128),Z4110⟩⟩,⟨⟨(R u6 Z257 6),(R u26 Z1272 26),Z2348,Z3547⟩,⟨Z527,(R u96 Z1510 96),(R (R Z2617 u52 52) u179 179),Z3936⟩,⟨(R u96 Z777 96),(R u107 Z1789 107),Z2811,(R Z4021 u106 106)⟩,⟨Z1043,Z2005,Z3178,(R Z4138 u109 109)⟩⟩,⟨⟨(R u7 Z295 7),(R (R Z1370 u89 89) u123 123),(R Z2404 u43 43),Z3665⟩,⟨(R Z601 u5 5),(R u96 Z1563 96),Z2691,(R Z3961 u109 109)⟩,⟨(R u26 Z847 26),Z1851,Z2837,Z4043⟩,⟨(R u70 Z1089 70),Z2051,(R (R (R Z3236 u59 59) u64 64) u191 191),Z4161⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u71 Z1139 71),(R u107 Z2256 107),Z3375⟩,⟨(R u71 (R u70 Z343 70) 71),Z1411,Z2479,Z3897⟩,⟨(R u70 Z676 70),(R u96 Z1627 96),(R u50 Z2754 50),Z3985⟩,⟨Z931,(R u70 Z1938 70),Z2869,Z4084⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u96 Z1200 96),Z2333,Z3446⟩,⟨Z443,(R Z1478 u125 125),(R u50 Z2548 50),(R Z3922 u109 109)⟩,⟨(R u71 Z723 71),(R u50 Z1705 50),Z2782,Z4007⟩,⟨Z998,(R u7 Z1976 7),(R Z2910 u128 128),(R Z4115 u106 106)⟩⟩,⟨⟨(R u70 Z272 70),(R u26 Z1280 26),Z2369,Z3610⟩,⟨(R (R Z551 u44 44) u140 140),(R u96 Z1522 96),(R (R Z2641 u113 113) u123 123),Z3941⟩,⟨Z792,Z1806,Z2815,Z4027⟩,⟨Z1057,Z2023,(R (R (R Z3183 u58 58) u61 61) u190 190),Z4143⟩⟩,⟨⟨(R u71 Z301 71),(R (R Z1374 u89 89) u123 123),Z2416,Z3690⟩,⟨Z633,(R u96 Z1567 96),(R Z2696 u114 114),Z3967⟩,⟨(R u50 (R u26 Z860 26) 50),Z1869,Z2841,Z4047⟩,⟨(R u70 Z1099 70),Z2061,(R (R (R Z3260 u123 123) u125 125) u128 128),Z4165⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u71 Z1148 71),Z2266,Z3382⟩,⟨(R u1 Z373 1),Z1421,(R Z2485 u128 128),Z3902⟩,⟨(R u7 Z694 7),(R (R u96 Z1636 96) u128 128),(R u50 Z2760 50),Z3991⟩,⟨Z942,(R u70 Z1946 70),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4088⟩⟩,⟨⟨Z163,(R u57 (R u26 Z1220 26) 57),Z2337,Z3500⟩,⟨Z480,(R u26 Z1486 26),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3928⟩,⟨(R u71 Z732 71),(R (R (R Z1744 u97 97) u106 106) u114 114),Z2793,Z4011⟩,⟨Z1003,(R u71 Z1991 71),Z3052,(R Z4120 u106 106)⟩⟩,⟨⟨(R u70 Z277 70),(R (R (R u26 Z1293 26) u58 58) u154 154),Z2382,Z3633⟩,⟨Z575,Z1547,(R (R Z2646 u113 113) u123 123),Z3946⟩,⟨(R u1 Z804 1),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2821,Z4031⟩,⟨(R u6 Z1067 6),Z2034,(R (R (R Z3207 u122 122) u125 125) u128 128),Z4153⟩⟩,⟨⟨(R u71 Z309 71),(R u26 Z1379 26),(R Z2432 u109 109),Z3746⟩,⟨(R u6 Z644 6),Z1575,Z2707,Z3971⟩,⟨Z898,(R (R (R Z1900 u69 69) u97 97) u109 109),Z2846,(R Z4068 u109 109)⟩,⟨Z1105,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3317,Z1105⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u7 Z1120 7),(R u107 Z2201 107),Z3323⟩,⟨(R u71 (R Z314 u69 69) 71),(R u26 Z1391 26),(R (R Z2459 u64 64) u176 176),Z3820⟩,⟨(R u6 Z653 6),(R u96 Z1614 96),(R (R Z2724 u61 61) u181 181),Z3976⟩,⟨Z919,(R u6 Z1918 6),Z2854,Z4074⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1158,(R (R (R Z2297 u41 41) u61 61) u173 173),Z3390⟩,⟨Z425,Z1440,(R u57 (R u50 Z2496 50) 57),Z3909⟩,⟨(R u7 Z703 7),(R u1 Z1647 1),(R u50 Z2766 50),(R Z3998 u109 109)⟩,⟨(R (R Z973 u52 52) u148 148),Z1958,Z2898,Z4107⟩⟩,⟨⟨Z190,(R u57 Z1231 57),Z2343,Z3524⟩,⟨(R u107 Z510 107),(R u26 Z1500 26),Z2607,Z3933⟩,⟨(R Z763 u32 32),(R Z1772 u43 43),Z2806,Z4017⟩,⟨Z1034,(R u71 Z2002 71),(R (R Z3103 u123 123) u128 128),(R Z4135 u109 109)⟩⟩,⟨⟨(R u7 Z286 7),(R (R Z1344 u59 59) u155 155),Z2392,Z3651⟩,⟨Z580,(R Z1555 u32 32),Z2682,Z3956⟩,⟨(R u65 Z830 65),Z1848,Z2834,(R Z4039 u109 109)⟩,⟨(R u6 Z1076 6),Z2045,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u7 Z1127 7),(R (R u107 Z2221 107) u123 123),Z3353⟩,⟨(R u7 (R u6 Z318 6) 7),(R u96 Z1408 96),Z2470,Z3866⟩,⟨(R u70 Z670 70),(R u96 Z1621 96),(R Z2750 u125 125),Z3980⟩,⟨Z926,(R u6 Z1924 6),Z2859,(R Z4079 u106 106)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1189 u32 32),Z2329,Z3427⟩,⟨Z434,(R (R Z1454 u61 61) u157 157),(R u57 Z2505 57),(R Z3917 u106 106)⟩,⟨(R u71 Z717 71),Z1698,(R u50 Z2771 50),Z4004⟩,⟨Z979,(R u7 Z1968 7),(R Z2907 u128 128),Z4111⟩⟩,⟨⟨(R u6 Z263 6),(R u26 Z1274 26),Z2351,Z3550⟩,⟨Z532,(R u96 Z1511 96),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3937⟩,⟨(R u96 Z781 96),(R Z1795 u97 97),Z2812,(R Z4023 u109 109)⟩,⟨Z1045,Z2011,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R Z4139 u109 109)⟩⟩,⟨⟨(R u7 Z296 7),(R (R Z1371 u89 89) u123 123),(R u107 Z2413 107),Z3666⟩,⟨(R Z602 u5 5),(R u96 Z1564 96),Z2692,(R Z3962 u109 109)⟩,⟨(R u50 (R u26 Z854 26) 50),Z1852,Z2838,Z4044⟩,⟨(R u70 Z1093 70),Z2054,(R (R (R Z3237 u59 59) u61 61) u191 191),Z4162⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u71 Z1142 71),(R u107 Z2257 107),Z3376⟩,⟨(R u71 (R u70 Z344 70) 71),(R u96 Z1418 96),(R Z2482 u128 128),Z3898⟩,⟨(R u70 Z679 70),(R u96 Z1630 96),Z2755,Z3986⟩,⟨Z933,(R u70 Z1940 70),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4085⟩⟩,⟨⟨Z141,(R u96 Z1204 96),Z2334,Z3469⟩,⟨(R (R (R Z472 u73 73) u90 90) u106 106),(R (R Z1479 u89 89) u125 125),(R u50 Z2551 50),Z3923⟩,⟨(R u71 Z727 71),(R u50 Z1707 50),Z2783,Z4008⟩,⟨Z1000,(R u7 Z1977 7),(R Z2911 u128 128),(R Z4117 u106 106)⟩⟩,⟨⟨(R u70 Z273 70),(R u26 Z1283 26),Z2371,Z3611⟩,⟨(R (R Z552 u44 44) u140 140),(R u96 Z1523 96),(R (R Z2642 u113 113) u123 123),Z3943⟩,⟨(R u1 Z795 1),Z1812,Z2817,Z4028⟩,⟨(R u6 Z1060 6),Z2025,Z3204,Z4144⟩⟩,⟨⟨(R u71 Z302 71),Z1375,Z2418,Z3696⟩,⟨(R u6 Z635 6),(R u96 Z1569 96),(R Z2699 u114 114),Z3968⟩,⟨(R u50 (R u26 Z863 26) 50),(R Z1874 u5 5),Z2843,Z4063⟩,⟨(R u70 Z1100 70),Z2135,(R (R Z3261 u125 125) u128 128),Z4166⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u71 Z1152 71),Z2267,Z3384⟩,⟨(R u1 Z376 1),(R Z1425 u90 90),(R Z2486 u128 128),Z3903⟩,⟨(R u7 Z695 7),(R (R u96 Z1637 96) u128 128),Z2761,Z3992⟩,⟨Z945,(R u70 Z1947 70),Z2886,Z4089⟩⟩,⟨⟨Z164,(R u57 (R u26 Z1223 26) 57),Z2339,Z3501⟩,⟨(R Z496 u43 43),(R u26 Z1487 26),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3929⟩,⟨Z735,Z1746,Z2794,Z4012⟩,⟨Z1004,(R u71 Z1993 71),(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z4121 u106 106)⟩⟩,⟨⟨(R u70 Z278 70),(R (R (R u26 Z1294 26) u58 58) u154 154),Z2384,Z3635⟩,⟨Z576,Z1549,Z2678,Z3949⟩,⟨(R u1 Z806 1),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2823,Z4033⟩,⟨(R u6 Z1069 6),Z2035,(R (R Z3208 u125 125) u128 128),Z4154⟩⟩,⟨⟨(R u71 Z310 71),Z1384,Z2435,Z3754⟩,⟨(R u6 Z647 6),Z1576,Z2712,Z3972⟩,⟨Z900,(R (R (R Z1903 u69 69) u97 97) u109 109),Z2847,Z4069⟩,⟨Z1110,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3318,Z1110⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u7 Z1122 7),(R u107 Z2205 107),Z3328⟩,⟨Z315,Z1395,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3823⟩,⟨(R u70 Z661 70),(R u96 Z1615 96),(R (R Z2726 u61 61) u181 181),Z3977⟩,⟨Z921,(R u6 Z1920 6),Z2855,Z4075⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1163,(R (R (R Z2299 u41 41) u61 61) u173 173),Z3417⟩,⟨Z428,(R (R Z1450 u61 61) u157 157),(R u57 (R u50 Z2497 50) 57),Z3910⟩,⟨(R u7 Z704 7),(R u1 Z1650 1),Z2767,Z3999⟩,⟨(R (R Z975 u52 52) u148 148),(R u7 Z1962 7),Z2901,Z4108⟩⟩,⟨⟨(R u6 Z255 6),(R u57 Z1232 57),Z2345,Z3545⟩,⟨(R u107 Z519 107),(R Z1505 u32 32),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3934⟩,⟨(R u96 Z771 96),(R u107 Z1777 107),Z2807,Z4018⟩,⟨Z1039,(R u71 Z2003 71),(R (R Z3104 u122 122) u128 128),(R Z4136 u109 109)⟩⟩,⟨⟨(R u7 Z287 7),(R (R Z1345 u59 59) u155 155),Z2396,Z3661⟩,⟨Z590,(R u96 Z1561 96),Z2683,(R Z3957 u106 106)⟩,⟨(R (R Z840 u89 89) u113 113),Z1849,Z2835,Z4040⟩,⟨(R u6 Z1077 6),Z2048,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z4159⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R u7 Z1129 7),(R u107 Z2254 107),Z3372⟩,⟨(R u7 (R u6 Z319 6) 7),Z1409,Z2474,Z3868⟩,⟨(R u70 Z673 70),(R u96 Z1624 96),(R (R Z2752 u113 113) u125 125),Z3981⟩,⟨Z928,(R u6 Z1925 6),Z2862,(R Z4081 u109 109)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u96 Z1194 96),Z2330,Z3443⟩,⟨(R u26 Z437 26),(R (R Z1476 u89 89) u125 125),(R u57 Z2506 57),(R Z3918 u106 106)⟩,⟨(R u71 Z720 71),(R u50 Z1701 50),Z2777,Z4005⟩,⟨Z984,(R u7 Z1973 7),Z2908,Z4112⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u26 Z1275 26),Z2353,Z3598⟩,⟨Z538,Z1516,Z2626,Z3938⟩,⟨(R u96 Z784 96),Z1799,Z2813,Z4024⟩,⟨Z1048,Z2017,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z4141⟩⟩,⟨⟨(R u7 Z297 7),(R (R Z1372 u89 89) u123 123),(R u107 Z2414 107),Z3668⟩,⟨Z609,(R u96 Z1565 96),Z2693,Z3963⟩,⟨(R u26 Z856 26),Z1860,Z2839,Z4045⟩,⟨(R u70 Z1095 70),Z2059,(R (R (R Z3258 u123 123) u125 125) u128 128),Z4163⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u71 Z1144 71),(R u107 Z2258 107),Z3378⟩,⟨(R u71 (R u70 Z345 70) 71),(R u96 Z1419 96),Z2483,Z3900⟩,⟨Z686,(R u96 Z1634 96),(R u50 Z2758 50),Z3987⟩,⟨Z937,(R u70 Z1941 70),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4086⟩⟩,⟨⟨Z161,(R u96 Z1207 96),Z2335,Z3470⟩,⟨Z474,(R (R Z1480 u89 89) u125 125),(R u50 Z2560 50),Z3924⟩,⟨(R u71 Z729 71),(R u50 Z1710 50),Z2787,Z4009⟩,⟨Z1001,(R u7 Z1978 7),(R u57 Z2927 57),(R Z4118 u106 106)⟩⟩,⟨⟨(R u70 Z274 70),(R (R (R u26 Z1291 26) u58 58) u154 154),(R (R Z2377 u106 106) u109 109),Z3613⟩,⟨(R (R Z553 u44 44) u140 140),(R Z1532 u90 90),(R (R Z2644 u113 113) u123 123),Z3944⟩,⟨(R u1 Z798 1),(R (R (R Z1820 u44 44) u52 52) u164 164),Z2818,Z4029⟩,⟨(R u6 Z1063 6),Z2028,(R (R (R Z3205 u122 122) u125 125) u128 128),Z4145⟩⟩,⟨⟨(R u71 Z303 71),(R u26 Z1377 26),(R u107 Z2425 107),Z3742⟩,⟨(R u6 Z638 6),(R u96 Z1570 96),Z2700,Z3969⟩,⟨(R (R Z896 u90 90) u114 114),(R Z1875 u5 5),Z2844,Z4065⟩,⟨(R u70 Z1102 70),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),(R (R Z3262 u123 123) u128 128),Z4167⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u71 Z1153 71),Z2268,Z3385⟩,⟨(R u1 Z379 1),Z1428,(R Z2487 u128 128),Z3904⟩,⟨(R u7 Z697 7),(R (R u96 Z1638 96) u128 128),Z2762,(R Z3993 u106 106)⟩,⟨Z947,(R u70 Z1949 70),Z2888,(R Z4102 u106 106)⟩⟩,⟨⟨Z187,(R u57 (R u26 Z1225 26) 57),Z2340,Z3505⟩,⟨(R Z500 u43 43),(R u26 Z1488 26),(R (R (R u50 Z2566 50) u58 58) u178 178),Z3930⟩,⟨Z739,Z1749,(R Z2802 u114 114),Z4013⟩,⟨(R Z1025 u5 5),(R u71 Z1994 71),(R (R (R Z3100 u122 122) u123 123) u128 128),(R Z4122 u106 106)⟩⟩,⟨⟨(R u70 Z279 70),(R (R (R u26 Z1295 26) u58 58) u154 154),Z2385,Z3641⟩,⟨Z577,Z1550,Z2679,Z3950⟩,⟨(R u1 Z811 1),Z1831,Z2824,Z4034⟩,⟨(R u6 Z1071 6),Z2039,(R (R Z3209 u122 122) u125 125),Z4155⟩⟩,⟨⟨(R u71 Z311 71),Z1385,Z2450,Z3756⟩,⟨(R u6 Z648 6),Z1578,Z2713,Z3973⟩,⟨Z907,Z1905,Z2849,Z4071⟩,⟨(R u7 Z1113 7),(R u107 (R u105 Z2197 105) 107),Z3319,(R u7 Z1113 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u7 Z1124 7),(R u107 (R u105 Z2207 105) 107),Z3351⟩,⟨(R u7 (R u6 Z316 6) 7),(R u96 Z1406 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3824⟩,⟨(R u70 Z667 70),(R u96 Z1616 96),(R (R Z2747 u113 113) u125 125),Z3978⟩,⟨Z924,(R u6 Z1921 6),Z2856,Z4076⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1184 u32 32),(R (R (R Z2301 u41 41) u61 61) u173 173),Z3424⟩,⟨(R u26 Z431 26),(R (R Z1451 u61 61) u157 157),(R u57 Z2499 57),Z3912⟩,⟨(R u7 Z706 7),Z1693,Z2768,Z4000⟩,⟨(R (R Z976 u52 52) u148 148),(R u7 Z1965 7),Z2904,Z4109⟩⟩,⟨⟨(R u6 Z256 6),(R u57 Z1234 57),Z2346,Z3546⟩,⟨(R Z521 u73 73),(R u96 Z1509 96),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3935⟩,⟨(R u96 Z775 96),(R u107 Z1780 107),Z2808,Z4020⟩,⟨Z1041,(R u71 Z2004 71),Z3158,(R Z4137 u109 109)⟩⟩,⟨⟨(R u7 Z294 7),(R (R Z1346 u59 59) u155 155),Z2398,Z3663⟩,⟨Z599,(R u96 Z1562 96),Z2690,(R Z3958 u106 106)⟩,⟨Z845,Z1850,Z2836,Z4042⟩,⟨(R u70 Z1086 70),Z2049,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z4160⟩⟩⟩,⟨⟨⟨Z35,(R u7 Z1130 7),(R u107 Z2255 107),Z3373⟩,⟨(R u71 (R u70 Z342 70) 71),Z1410,Z2476,Z3896⟩,⟨(R u70 Z674 70),(R u96 Z1625 96),Z2753,Z3982⟩,⟨Z929,(R u70 Z1935 70),Z2863,Z4082⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u96 Z1198 96),Z2332,Z3445⟩,⟨(R u26 Z440 26),(R (R Z1477 u89 89) u125 125),(R u50 Z2547 50),(R Z3921 u109 109)⟩,⟨(R u71 Z721 71),Z1704,Z2781,Z4006⟩,⟨Z990,(R u7 Z1974 7),(R Z2909 u128 128),(R (R Z4114 u106 106) u109 109)⟩⟩,⟨⟨(R u70 Z271 70),(R u26 Z1277 26),Z2354,Z3602⟩,⟨(R (R Z550 u44 44) u140 140),Z1517,Z2630,Z3940⟩,⟨Z787,Z1800,Z2814,Z4026⟩,⟨(R Z1053 u69 69),Z2019,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z4142⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z1373 u123 123),(R u107 Z2415 107),Z3689⟩,⟨(R (R (R Z628 u69 69) u73 73) u109 109),(R u96 Z1566 96),(R Z2694 u114 114),Z3964⟩,⟨(R u50 Z858 50),Z1866,Z2840,Z4046⟩,⟨(R u70 Z1097 70),Z2060,(R (R (R Z3259 u123 123) u125 125) u128 128),Z4164⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u71 Z1146 71),(R u107 Z2259 107),Z3380⟩,⟨(R u1 Z370 1),(R u96 Z1420 96),(R Z2484 u128 128),Z3901⟩,⟨(R u7 Z691 7),(R (R u96 Z1635 96) u128 128),(R u50 Z2759 50),Z3988⟩,⟨Z939,(R u70 Z1944 70),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4087⟩⟩,⟨⟨Z162,Z1212,Z2336,Z3472⟩,⟨Z477,Z1481,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3927⟩,⟨(R u71 Z730 71),Z1715,Z2788,Z4010⟩,⟨Z1002,(R u71 Z1988 71),(R (R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61) u185 185),(R Z4119 u106 106)⟩⟩,⟨⟨(R u70 Z276 70),(R (R (R u26 Z1292 26) u58 58) u154 154),(R (R Z2380 u106 106) u109 109),Z3632⟩,⟨Z574,Z1534,(R Z2645 u123 123),Z3945⟩,⟨(R u1 Z800 1),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2820,Z4030⟩,⟨(R u6 Z1065 6),Z2033,(R (R (R Z3206 u122 122) u125 125) u128 128),Z4146⟩⟩,⟨⟨(R u71 Z308 71),(R u26 Z1378 26),(R u107 Z2427 107),Z3743⟩,⟨(R u6 Z641 6),Z1573,Z2703,Z3970⟩,⟨(R (R Z897 u90 90) u114 114),Z1881,Z2845,(R Z4066 u106 106)⟩,⟨(R u70 Z1103 70),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),(R (R Z3263 u123 123) u125 125),(R u70 Z1103 70)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u71 Z1155 71),Z2269,Z3386⟩,⟨Z421,Z1431,(R u57 (R u50 Z2490 50) 57),Z3905⟩,⟨(R u7 Z700 7),(R (R u96 Z1639 96) u128 128),(R u50 Z2764 50),(R Z3994 u106 106)⟩,⟨Z950,(R u70 Z1950 70),Z2889,(R Z4104 u109 109)⟩⟩,⟨⟨Z188,(R u57 (R u26 Z1226 26) 57),Z2341,Z3517⟩,⟨Z506,Z1490,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3931⟩,⟨Z746,Z1752,(R Z2804 u114 114),Z4014⟩,⟨(R Z1027 u5 5),(R u71 Z1997 71),(R (R (R Z3101 u122 122) u123 123) u128 128),(R Z4132 u109 109)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1322,Z2386,Z3644⟩,⟨Z578,Z1552,Z2680,Z3952⟩,⟨(R u65 Z821 65),Z1846,Z2829,Z4036⟩,⟨(R u6 Z1073 6),Z2042,Z3211,Z4156⟩⟩,⟨⟨(R u71 Z312 71),(R u26 Z1389 26),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3813⟩,⟨(R u6 Z650 6),Z1579,(R (R Z2721 u61 61) u181 181),Z3974⟩,⟨Z913,(R u6 Z1912 6),Z2850,Z4072⟩,⟨(R u7 Z1116 7),(R u107 (R u105 Z2198 105) 107),Z3320,(R u7 Z1116 7)⟩⟩⟩⟩⟩
    have baseGood := init4 good
    have checked0 : Good4 f yy_bank0 := spliceBase (depth:=6) (n:=217) (p:=yy_prog0) (a:=yy_delta0) baseGood baseGood yy_ready0
    have checked1 : Good4 f yy_bank1 := spliceBase (depth:=6) (n:=217) (p:=yy_prog1) (a:=yy_delta1) baseGood checked0 yy_ready1
    exact refute (finish_target 6 217 checked1 yy_prog2 yy_ready2)
  · have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
    have u137 := (R Z3401 u205 205)
    have u143 := (R Z3460 u205 205)
    have u161 := (R Z3621 u205 205)
    have good : Claims4 f s2467024 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4112,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1086 70),Z2005,(R (R Z3208 u125 125) u128 128)⟩,⟨(R u7 (R u6 Z318 6) 7),(R (R Z1370 u89 89) u123 123),Z2346,Z3610⟩,⟨(R u70 Z664 70),Z1546,Z2630,Z3939⟩,⟨Z900,(R u107 Z1780 107),Z2814,(R Z4016 u26 26)⟩⟩,⟨⟨⟨Z88,Z4141,Z88,Z88⟩,(R u7 Z1124 7),Z2051,Z3319⟩,⟨(R Z442 u26 26),(R u96 Z1407 96),Z2398,Z3696⟩,⟨(R u7 Z704 7),(R u96 Z1570 96),(R Z2695 u114 114),(R Z3957 u106 106)⟩,⟨Z937,Z1850,Z2839,(R Z4039 u109 109)⟩⟩,⟨⟨⟨Z190,Z4163,Z190,Z190⟩,Z1176,(R (R u107 Z2221 107) u123 123),Z3385⟩,⟨Z528,Z1434,Z2465,Z3899⟩,⟨Z752,(R u96 Z1634 96),(R (R Z2752 u113 113) u125 125),Z3977⟩,⟨Z998,(R u6 Z1923 6),Z2862,(R Z4060 u26 26)⟩⟩,⟨⟨(R u7 Z287 7),Z1312,(R (R (R Z2301 u41 41) u61 61) u173 173),Z3489⟩,⟨(R Z601 u5 5),(R u96 Z1509 96),(R u57 Z2505 57),(R Z3918 u106 106)⟩,⟨(R u1 Z809 1),Z1704,Z2782,(R Z3997 u109 109)⟩,⟨Z1045,(R u7 Z1967 7),(R (R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61) u185 185),(R Z4081 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4118 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1097 70),Z2022,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u71 (R u70 Z344 70) 71),(R (R Z1374 u89 89) u123 123),Z2371,Z3644⟩,⟨(R u70 Z673 70),Z1552,(R Z2645 u123 123),Z3943⟩,⟨Z907,Z1800,Z2821,(R Z4021 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4145,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1139 71),Z2061,Z3328⟩,⟨(R (R Z472 u73 73) u106 106),(R u96 Z1412 96),(R u107 Z2415 107),Z3757⟩,⟨(R u71 Z717 71),Z1575,Z2700,Z3963⟩,⟨Z947,Z1866,Z2844,Z4045⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4167,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1196,(R u107 Z2257 107),Z3413⟩,⟨(R (R Z553 u44 44) u140 140),(R (R Z1451 u61 61) u157 157),Z2483,Z3903⟩,⟨(R u96 Z771 96),(R (R u96 Z1638 96) u128 128),(R u50 Z2758 50),Z3981⟩,⟨Z1003,(R u70 Z1938 70),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4065⟩⟩,⟨⟨(R u71 Z302 71),(R (R Z1320 u89 89) u122 122),Z2332,Z3505⟩,⟨(R (R (R Z631 u69 69) u73 73) u109 109),Z1514,(R u50 Z2560 50),Z3924⟩,⟨(R (R Z840 u89 89) u113 113),Z1715,Z2793,Z4003⟩,⟨(R Z1054 u69 69),(R u7 Z1976 7),(R (R (R Z3101 u122 122) u123 123) u128 128),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4122 u106 106),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1103 70),Z2034,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨(R u1 Z376 1),Z1385,(R (R Z2380 u106 106) u109 109),Z3661⟩,⟨(R u70 Z679 70),(R u96 Z1561 96),Z2680,(R Z3947 u26 26)⟩,⟨Z921,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2830,Z4027⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4155,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1148 71),(R (R (R Z2142 u41 41) u58 58) u170 170),Z3372⟩,⟨(R Z496 u43 43),Z1416,(R u107 Z2427 107),Z3824⟩,⟨(R u71 Z726 71),Z1586,Z2713,Z3969⟩,⟨(R (R Z973 u52 52) u148 148),Z1881,Z2849,(R Z4049 u26 26)⟩⟩,⟨⟨(R u70 Z273 70),(R u96 Z1207 96),Z2267,Z3425⟩,⟨Z574,(R (R Z1479 u89 89) u125 125),(R Z2487 u128 128),(R Z3907 u26 26)⟩,⟨(R u96 Z781 96),(R u1 Z1650 1),(R u50 Z2764 50),Z3985⟩,⟨(R Z1025 u5 5),(R u70 Z1946 70),Z2904,Z4071⟩⟩,⟨⟨(R u71 Z310 71),Z1333,Z2336,Z3548⟩,⟨(R u6 Z642 6),(R u96 Z1519 96),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3930⟩,⟨(R Z866 u26 26),Z1746,(R Z2805 u114 114),Z4007⟩,⟨(R u6 Z1065 6),(R u71 Z1993 71),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R Z4102 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4136 u109 109),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1116 7),Z2043,(R (R Z3262 u123 123) u128 128)⟩,⟨(R (R Z391 u41 41) u137 137),Z1403,Z2386,Z3670⟩,⟨(R u7 Z695 7),(R u96 Z1565 96),Z2690,Z3951⟩,⟨Z929,Z1846,Z2835,(R Z4032 u26 26)⟩⟩,⟨⟨⟨Z164,Z4159,Z164,Z164⟩,(R u71 Z1155 71),(R u107 Z2201 107),Z3378⟩,⟨(R u107 Z510 107),(R u96 Z1420 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3868⟩,⟨(R u71 Z732 71),(R u96 Z1621 96),(R (R Z2747 u113 113) u125 125),Z3973⟩,⟨(R (R Z977 u52 52) u148 148),(R u6 Z1915 6),Z2855,(R Z4055 u26 26)⟩⟩,⟨⟨(R u70 Z279 70),(R u57 Z1232 57),Z2280,Z3445⟩,⟨Z580,Z1491,(R u57 (R u50 Z2497 50) 57),Z3911⟩,⟨(R u1 Z795 1),Z1695,Z2768,Z3991⟩,⟨Z1035,(R u70 Z1951 70),(R Z2909 u128 128),Z4075⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z1345 u59 59) u155 155),Z2341,Z3598⟩,⟨(R u6 Z650 6),Z1525,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3935⟩,⟨(R Z894 u114 114),(R Z1771 u43 43),Z2809,Z4012⟩,⟨(R u6 Z1073 6),(R u71 Z2000 71),Z3204,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4114 u106 106) u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1089 70),Z2011,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u7 (R u6 Z319 6) 7),(R (R Z1371 u89 89) u123 123),Z2348,Z3613⟩,⟨(R u70 Z667 70),Z1547,(R (R Z2641 u113 113) u123 123),Z3940⟩,⟨Z902,(R u107 Z1789 107),Z2815,Z4017⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4142,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1127 7),Z2054,Z3320⟩,⟨(R Z446 u26 26),(R u96 Z1408 96),(R Z2404 u43 43),Z3746⟩,⟨(R u7 Z706 7),Z1571,(R Z2696 u114 114),(R Z3958 u106 106)⟩,⟨Z939,Z1851,Z2840,Z4040⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4164,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1184 u32 32),(R u107 Z2254 107),Z3386⟩,⟨(R (R Z550 u44 44) u140 140),Z1439,Z2470,Z3900⟩,⟨(R Z760 u32 32),(R (R u96 Z1635 96) u128 128),Z2753,Z3978⟩,⟨Z999,(R u6 Z1924 6),(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4061 u26 26)⟩⟩,⟨⟨(R u7 Z297 7),(R (R Z1317 u89 89) u122 122),(R (R (R Z2302 u41 41) u61 61) u173 173),Z3491⟩,⟨(R Z604 u5 5),(R u96 Z1510 96),(R u57 Z2506 57),(R Z3921 u109 109)⟩,⟨(R u65 Z821 65),(R u50 Z1705 50),Z2783,(R Z3998 u109 109)⟩,⟨Z1048,(R u7 Z1968 7),Z3052,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4119 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1099 70),Z2025,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u71 (R u70 Z345 70) 71),Z1375,(R (R Z2376 u106 106) u109 109),Z3645⟩,⟨(R u70 Z674 70),Z1553,(R (R Z2646 u113 113) u123 123),Z3944⟩,⟨Z913,Z1812,Z2823,(R Z4023 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4146,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1142 71),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z3351⟩,⟨Z474,(R u96 Z1413 96),Z2416,Z3820⟩,⟨(R u71 Z720 71),Z1576,Z2703,Z3964⟩,⟨Z950,Z1869,Z2845,Z4046⟩⟩,⟨⟨(R u6 Z263 6),(R u96 Z1198 96),(R u107 Z2258 107),Z3415⟩,⟨Z554,(R (R Z1454 u61 61) u157 157),(R Z2484 u128 128),Z3904⟩,⟨Z772,(R (R u96 Z1639 96) u128 128),(R u50 Z2759 50),Z3982⟩,⟨Z1004,(R u70 Z1940 70),(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z4066 u106 106)⟩⟩,⟨⟨(R u71 Z303 71),(R Z1321 u122 122),Z2333,Z3519⟩,⟨Z633,Z1516,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3927⟩,⟨Z845,(R (R (R Z1743 u97 97) u106 106) u114 114),Z2794,Z4004⟩,⟨Z1057,(R u7 Z1977 7),(R (R Z3102 u122 122) u123 123),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4132 u109 109),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1105,Z2035,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨(R u1 Z379 1),Z1395,Z2382,Z3663⟩,⟨Z686,(R u96 Z1562 96),Z2681,(R Z3948 u26 26)⟩,⟨Z925,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2832,Z4028⟩⟩,⟨⟨⟨Z141,Z4156,Z141,Z141⟩,(R u71 Z1150 71),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3373⟩,⟨(R Z500 u43 43),Z1417,(R Z2432 u109 109),Z3825⟩,⟨(R u71 Z727 71),(R u96 Z1614 96),(R (R Z2721 u61 61) u181 181),Z3970⟩,⟨(R (R Z974 u52 52) u148 148),(R (R (R Z1900 u69 69) u97 97) u109 109),Z2850,(R Z4051 u26 26)⟩⟩,⟨⟨(R u70 Z275 70),Z1212,Z2268,Z3427⟩,⟨Z577,(R (R Z1480 u89 89) u125 125),(R u57 (R u50 Z2490 50) 57),(R Z3908 u26 26)⟩,⟨(R u96 Z784 96),(R u1 Z1653 1),(R u50 Z2765 50),Z3986⟩,⟨(R Z1027 u5 5),(R u70 Z1947 70),(R Z2906 u128 128),Z4072⟩⟩,⟨⟨(R u71 Z311 71),Z1336,Z2337,Z3550⟩,⟨(R u6 Z644 6),(R u96 Z1520 96),Z2594,Z3931⟩,⟨Z873,Z1749,Z2806,Z4008⟩,⟨(R u6 Z1067 6),(R u71 Z1994 71),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R Z4104 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4137 u109 109),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1118 7),Z2045,(R (R Z3263 u123 123) u125 125)⟩,⟨Z421,Z1404,Z2390,Z3689⟩,⟨(R u7 Z700 7),(R u96 Z1566 96),Z2691,Z3952⟩,⟨Z931,Z1847,Z2836,Z4033⟩⟩,⟨⟨⟨Z187,Z4160,Z187,Z187⟩,(R u71 Z1156 71),(R u107 (R u105 Z2207 105) 107),Z3380⟩,⟨(R u107 Z519 107),Z1421,(R (R Z2459 u64 64) u176 176),Z3896⟩,⟨Z735,(R u96 Z1624 96),(R (R Z2748 u113 113) u125 125),Z3974⟩,⟨Z978,(R u6 Z1918 6),Z2856,(R Z4057 u26 26)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z1234 57),(R (R (R Z2297 u41 41) u61 61) u173 173),Z3446⟩,⟨Z590,(R (R Z1502 u26 26) u32 32),(R u57 Z2499 57),Z3912⟩,⟨(R u1 Z798 1),(R u50 Z1696 50),(R u50 Z2770 50),Z3992⟩,⟨Z1039,Z1958,(R Z2910 u128 128),Z4076⟩⟩,⟨⟨Z315,(R (R Z1346 u59 59) u155 155),Z2342,Z3602⟩,⟨(R u6 Z651 6),Z1526,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3936⟩,⟨(R Z896 u114 114),(R Z1772 u43 43),Z2810,Z4013⟩,⟨(R u6 Z1074 6),(R u71 Z2002 71),(R (R (R Z3205 u122 122) u125 125) u128 128),Z4109⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4115 u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1093 70),Z2017,Z3211⟩,⟨(R u71 (R u70 Z342 70) 71),(R (R Z1372 u89 89) u123 123),Z2351,Z3633⟩,⟨(R u70 Z668 70),Z1549,(R (R Z2642 u113 113) u123 123),Z3941⟩,⟨Z903,(R Z1795 u97 97),Z2817,Z4018⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4143,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1129 7),Z2059,Z3321⟩,⟨Z459,Z1410,(R u107 Z2413 107),Z3754⟩,⟨(R Z709 u143 143),Z1572,(R Z2697 u114 114),(R Z3961 u109 109)⟩,⟨Z942,Z1852,Z2841,Z4043⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4165,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1189 u32 32),(R u107 Z2255 107),Z3388⟩,⟨(R (R Z551 u44 44) u140 140),Z1440,Z2479,Z3901⟩,⟨(R Z763 u32 32),(R (R u96 Z1636 96) u128 128),(R u50 Z2754 50),Z3979⟩,⟨Z1001,(R u6 Z1925 6),(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4062 u26 26)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z1318 u89 89) u122 122),Z2329,Z3500⟩,⟨Z609,(R u96 Z1511 96),(R u50 Z2547 50),(R Z3922 u109 109)⟩,⟨(R u65 Z824 65),(R u50 Z1707 50),Z2787,Z3999⟩,⟨(R Z1051 u69 69),(R u7 Z1973 7),(R (R (R Z3099 u122 122) u123 123) u128 128),Z4084⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R Z4120 u106 106),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,(R u70 Z1100 70),Z2028,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u1 Z370 1),Z1383,(R (R Z2377 u106 106) u109 109),Z3647⟩,⟨(R u70 Z676 70),(R Z1555 u32 32),Z2678,Z3945⟩,⟨Z916,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2824,Z4024⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4153,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1144 71),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3353⟩,⟨Z477,(R u96 Z1414 96),Z2418,Z3821⟩,⟨(R u71 Z721 71),Z1578,Z2704,Z3967⟩,⟨Z951,(R Z1874 u5 5),Z2846,Z4047⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u96 Z1200 96),(R u107 Z2259 107),Z3417⟩,⟨Z555,(R (R Z1476 u89 89) u125 125),(R Z2485 u128 128),Z3905⟩,⟨(R u96 Z775 96),(R u1 Z1644 1),(R u50 Z2760 50),(R Z3983 u26 26)⟩,⟨Z1013,(R u70 Z1941 70),Z2895,(R Z4068 u109 109)⟩⟩,⟨⟨(R u71 Z308 71),Z1322,Z2334,Z3524⟩,⟨(R u6 Z638 6),Z1517,(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3928⟩,⟨(R u50 Z849 50),(R (R (R Z1744 u97 97) u106 106) u114 114),(R Z2802 u114 114),Z4005⟩,⟨(R u6 Z1060 6),(R u7 Z1978 7),(R (R Z3103 u123 123) u128 128),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4134 u109 109),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1110,Z2038,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨(R u1 Z382 1),(R (R Z1396 u26 26) u32 32),Z2384,Z3665⟩,⟨(R u7 Z691 7),(R u96 Z1563 96),Z2682,Z3949⟩,⟨Z926,Z1828,Z2833,Z4030⟩⟩,⟨⟨⟨Z161,Z4157,Z161,Z161⟩,(R u71 Z1152 71),(R u107 (R u105 Z2197 105) 107),Z3375⟩,⟨Z506,(R u96 Z1418 96),Z2435,Z3854⟩,⟨(R u71 Z729 71),(R u96 Z1615 96),(R (R Z2722 u61 61) u181 181),Z3971⟩,⟨(R (R Z975 u52 52) u148 148),Z1905,Z2853,(R (R Z4052 u26 26) u106 106)⟩⟩,⟨⟨(R u70 Z277 70),(R u57 Z1229 57),Z2269,Z3441⟩,⟨Z578,Z1481,(R u57 (R u50 Z2493 50) 57),Z3909⟩,⟨Z787,(R (R Z1661 u41 41) u161 161),(R u50 Z2766 50),Z3987⟩,⟨Z1031,(R u70 Z1949 70),(R Z2907 u128 128),Z4073⟩⟩,⟨⟨(R u71 Z312 71),Z1339,Z2339,Z3559⟩,⟨(R u6 Z647 6),(R u96 Z1522 96),Z2607,Z3932⟩,⟨Z876,Z1752,Z2807,Z4009⟩,⟨(R u6 Z1069 6),(R u71 Z1997 71),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4138 u109 109),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1120 7),Z2048,Z3317⟩,⟨Z425,Z1405,Z2392,Z3690⟩,⟨(R u7 Z701 7),(R u96 Z1567 96),Z2692,Z3955⟩,⟨Z933,Z1848,Z2837,Z4034⟩⟩,⟨⟨⟨Z188,Z4161,Z188,Z188⟩,Z1158,(R u107 (R u105 Z2211 105) 107),Z3382⟩,⟨(R Z521 u73 73),Z1428,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3897⟩,⟨Z739,(R u96 Z1625 96),(R Z2750 u125 125),Z3975⟩,⟨Z990,(R u6 Z1920 6),Z2858,(R Z4058 u26 26)⟩⟩,⟨⟨(R u7 Z285 7),(R u57 Z1235 57),(R (R (R Z2299 u41 41) u61 61) u173 173),Z3470⟩,⟨Z596,(R (R Z1503 u26 26) u32 32),(R u57 Z2502 57),Z3916⟩,⟨(R u1 Z800 1),(R u50 Z1699 50),(R u50 Z2771 50),(R Z3993 u106 106)⟩,⟨Z1041,(R u7 Z1962 7),(R Z2911 u128 128),Z4078⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z1347 u59 59) u155 155),Z2343,Z3603⟩,⟨(R u6 Z653 6),Z1534,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3937⟩,⟨(R Z897 u114 114),(R u107 Z1777 107),Z2811,Z4014⟩,⟨(R u6 Z1076 6),(R u71 Z2003 71),(R (R (R Z3206 u122 122) u125 125) u128 128),Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4117 u106 106),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1095 70),Z2019,Z3231⟩,⟨(R u71 (R u70 Z343 70) 71),(R Z1373 u123 123),Z2369,Z3642⟩,⟨(R u70 Z670 70),Z1550,(R (R Z2644 u113 113) u123 123),Z3942⟩,⟨Z905,Z1799,Z2820,Z4020⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4144,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1130 7),Z2060,Z3323⟩,⟨(R (R Z469 u73 73) u106 106),Z1411,(R u107 Z2414 107),Z3756⟩,⟨(R u71 Z714 71),Z1573,(R Z2699 u114 114),(R Z3962 u109 109)⟩,⟨Z945,Z1860,Z2843,Z4044⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4166,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u96 Z1194 96),(R u107 Z2256 107),Z3390⟩,⟨(R (R Z552 u44 44) u140 140),(R (R Z1450 u61 61) u157 157),(R Z2482 u128 128),Z3902⟩,⟨(R u96 Z768 96),(R (R u96 Z1637 96) u128 128),Z2755,Z3980⟩,⟨Z1002,(R u70 Z1935 70),(R (R Z2883 u64 64) u184 184),Z4063⟩⟩,⟨⟨(R u71 Z301 71),(R (R Z1319 u89 89) u122 122),Z2330,Z3501⟩,⟨(R (R (R Z628 u69 69) u73 73) u109 109),Z1513,(R u50 Z2551 50),Z3923⟩,⟨(R u65 Z830 65),(R u50 Z1710 50),Z2788,Z4000⟩,⟨(R Z1053 u69 69),(R u7 Z1974 7),(R (R (R Z3100 u122 122) u123 123) u128 128),Z4085⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4121 u106 106),Z35,Z35⟩,(R u70 Z1102 70),Z2033,(R (R (R Z3237 u59 59) u61 61) u191 191)⟩,⟨(R u1 Z373 1),Z1384,(R (R Z2378 u106 106) u109 109),Z3651⟩,⟨(R u70 Z677 70),(R Z1558 u32 32),Z2679,Z3946⟩,⟨Z919,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2829,Z4026⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4154,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1146 71),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3357⟩,⟨Z480,Z1415,(R u107 Z2425 107),Z3823⟩,⟨(R u71 Z723 71),Z1579,Z2712,Z3968⟩,⟨Z952,(R Z1875 u5 5),Z2847,(R Z4048 u26 26)⟩⟩,⟨⟨(R u70 Z271 70),(R u96 Z1204 96),Z2266,Z3424⟩,⟨Z564,(R (R Z1477 u89 89) u125 125),(R Z2486 u128 128),Z3906⟩,⟨(R u96 Z777 96),(R u1 Z1647 1),Z2761,(R Z3984 u26 26)⟩,⟨Z1019,(R u70 Z1944 70),Z2898,Z4069⟩⟩,⟨⟨(R u71 Z309 71),Z1327,Z2335,Z3546⟩,⟨(R u6 Z641 6),(R u96 Z1518 96),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3929⟩,⟨(R u50 Z858 50),(R (R Z1745 u106 106) u114 114),(R Z2804 u114 114),Z4006⟩,⟨(R u6 Z1063 6),(R u71 Z1988 71),Z3158,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4135 u109 109),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1113 7),Z2039,(R (R Z3261 u125 125) u128 128)⟩,⟨(R u1 Z385 1),(R u96 Z1402 96),Z2385,Z3668⟩,⟨(R u7 Z694 7),(R u96 Z1564 96),Z2683,Z3950⟩,⟨Z928,Z1837,Z2834,Z4031⟩⟩,⟨⟨⟨Z162,Z4158,Z162,Z162⟩,(R u71 Z1153 71),(R u107 (R u105 Z2200 105) 107),Z3376⟩,⟨(R u107 Z507 107),(R u96 Z1419 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3866⟩,⟨(R u71 Z730 71),(R u96 Z1618 96),(R (R Z2725 u61 61) u181 181),Z3972⟩,⟨(R (R Z976 u52 52) u148 148),(R u6 Z1912 6),Z2854,(R (R Z4054 u26 26) u109 109)⟩⟩,⟨⟨(R u70 Z278 70),(R u57 Z1231 57),Z2278,Z3443⟩,⟨Z579,Z1490,(R u57 (R u50 Z2496 50) 57),Z3910⟩,⟨Z792,Z1693,Z2767,Z3988⟩,⟨Z1034,(R u70 Z1950 70),Z2908,Z4074⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1344 u59 59) u155 155),Z2340,Z3581⟩,⟨(R u6 Z648 6),(R u96 Z1523 96),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3934⟩,⟨Z882,(R Z1768 u43 43),Z2808,Z4011⟩,⟨(R u6 Z1071 6),(R u71 Z1999 71),(R (R (R Z3183 u58 58) u61 61) u190 190),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4139 u109 109),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1122 7),Z2049,Z3318⟩,⟨Z434,(R u96 Z1406 96),Z2396,Z3691⟩,⟨(R u7 Z703 7),(R u96 Z1569 96),Z2693,Z3956⟩,⟨Z935,Z1849,Z2838,(R Z4037 u106 106)⟩⟩,⟨⟨⟨Z189,Z4162,Z189,Z189⟩,Z1163,(R u107 Z2214 107),Z3384⟩,⟨Z527,Z1431,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3898⟩,⟨Z746,(R u96 Z1630 96),(R (R Z2751 u113 113) u125 125),Z3976⟩,⟨Z992,(R u6 Z1921 6),Z2859,(R Z4059 u26 26)⟩⟩,⟨⟨(R u7 Z286 7),(R Z1237 u26 26),(R (R Z2300 u61 61) u173 173),Z3472⟩,⟨Z599,(R u96 Z1508 96),(R u57 Z2503 57),(R Z3917 u106 106)⟩,⟨(R u1 Z806 1),(R u50 Z1701 50),Z2781,(R Z3994 u106 106)⟩,⟨Z1043,(R u7 Z1965 7),(R u57 Z2927 57),(R Z4079 u106 106)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z1348 u59 59) u155 155),Z2345,Z3608⟩,⟨(R u70 Z661 70),Z1545,Z2626,Z3938⟩,⟨Z898,Z1778,Z2813,Z4015⟩,⟨(R u6 Z1077 6),(R u71 Z2004 71),(R (R (R Z3207 u122 122) u125 125) u128 128),Z4111⟩⟩⟩⟩⟩
    have baseGood := init4 good
    have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
    have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
    exact refute (finish_target 6 217 checked1 prog2 ready2)
