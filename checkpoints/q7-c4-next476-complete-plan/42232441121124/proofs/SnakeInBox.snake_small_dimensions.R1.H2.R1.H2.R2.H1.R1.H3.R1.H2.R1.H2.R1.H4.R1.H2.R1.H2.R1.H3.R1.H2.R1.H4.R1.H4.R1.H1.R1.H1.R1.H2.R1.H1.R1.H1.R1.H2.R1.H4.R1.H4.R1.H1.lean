import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s2107561 : Store4 := (node (node (node (node (node (lf 548883) (lf 33539064487979) (lf 811075) (lf 548883)) (node (lf 119309428007063) (lf 565315) (lf 62129856897103) (lf 119309428007063)) (node (lf 1351717) (lf 981897982156300482) (lf 141304358887615) (lf 1351717)) (node (lf 11879686309) (lf 122060287959238) (lf 3178833) (lf 11879686309))) (node (node (lf 1679533) (lf 4094124061) (lf 60480052543526) (lf 1679533)) (node (lf 120407060603027) (lf 12027664488512367419458) (lf 140203907735783) (lf 120407060603027)) (node (lf 127005338443943) (lf 6376005711) (lf 3350935) (lf 127005338443943)) (node (lf 16040452267) (lf 122610245001371) (lf 100066832859176) (lf 16040452267))) (node (node (lf 1677893651) (lf 69823216705591) (lf 131957033337000) (lf 1677893651)) (node (lf 14832345243) (lf 44535120453701) (lf 1974385) (lf 14832345243)) (node (lf 8560118005452542083208) (lf 5436465225) (lf 3178773) (lf 8560118005452542083208)) (node (lf 131953275027628) (lf 6376087639) (lf 126456051843126) (lf 131953275027628))) (node (node (lf 118208171548823) (lf 34088887451680) (lf 7315742797) (lf 118208171548823)) (node (lf 14966841503) (lf 1663051) (lf 6577340466) (lf 14966841503)) (node (lf 837765199746654370) (lf 5839151123) (lf 3162411) (lf 837765199746654370)) (node (lf 104465954168982) (lf 140202699612367) (lf 139652339056726) (lf 104465954168982)))) (node (node (node (lf 1597587) (lf 279256166205636634) (lf 6913024035) (lf 1597587)) (node (lf 7969822186296669536392) (lf 112163609419970) (lf 69826438324327) (lf 7969822186296669536392)) (node (lf 95119098552483) (lf 5436448837) (lf 140754603065534) (lf 95119098552483)) (node (lf 3288719399) (lf 122060220711062) (lf 3342701) (lf 3288719399))) (node (node (lf 1695903) (lf 1564735) (lf 130857454854342) (lf 1695903)) (node (lf 120409073901723) (lf 127007083520195) (lf 140203907735727) (lf 120409073901723)) (node (lf 127005875298467) (lf 7449731143) (lf 3178765) (lf 127005875298467)) (node (lf 8781505959783715651750) (lf 120960977551514) (lf 139649252048936) (lf 8781505959783715651750))) (node (node (lf 10470203538) (lf 69823216672799) (lf 486447590205374506) (lf 10470203538)) (node (lf 1302559) (lf 128106595147973) (lf 62129722499121) (lf 1302559)) (node (lf 58827831894059) (lf 7583965257) (lf 3277079) (lf 58827831894059)) (node (lf 3691405331) (lf 6376054863) (lf 109963645616186) (lf 3691405331))) (node (node (lf 118209782210711) (lf 4765294659) (lf 13429734148749316948012) (lf 118209782210711)) (node (lf 270365) (lf 12175256455500821782594) (lf 17248919773) (lf 270365)) (node (lf 3020251173) (lf 5570600981) (lf 3195187) (lf 3020251173)) (node (lf 1515577) (lf 1004422578034032798) (lf 139653412798566) (lf 1515577)))) (node (node (node (lf 145140366901257) (lf 105015911211163) (lf 6644342821) (lf 145140366901257)) (node (lf 32437673631771) (lf 1630279) (lf 69826438324271) (lf 32437673631771)) (node (lf 56628003282983) (lf 14027432139) (lf 17249059056) (lf 56628003282983)) (node (lf 4228243495) (lf 1794139) (lf 3187075) (lf 4228243495))) (node (node (lf 1543675923) (lf 8523341883) (lf 130857387475110) (lf 1543675923)) (node (lf 2214830101) (lf 118211393151171) (lf 140203773485263) (lf 2214830101)) (node (lf 1384489) (lf 13893198023) (lf 3293453) (lf 1384489)) (node (lf 3288703017) (lf 6241869901) (lf 1753174) (lf 3288703017))) (node (node (lf 47832447000599) (lf 140200551866543) (lf 130857723322570) (lf 47832447000599)) (node (lf 6375596055) (lf 128107132035269) (lf 62129655382064) (lf 6375596055)) (node (lf 129204361732267) (lf 114912791199944) (lf 3178789) (lf 129204361732267)) (node (lf 1499191) (lf 8523603999) (lf 131953878499386) (lf 1499191))) (node (node (lf 18143619768341) (lf 6644359235) (lf 15906726093) (lf 18143619768341)) (node (lf 1335331) (lf 129206509478091) (lf 140753327849660) (lf 1335331)) (node (lf 4094009381) (lf 6174572564) (lf 3162439) (lf 4094009381)) (node (lf 3825655849) (lf 6376005665) (lf 3825655849) (lf 3825655849)))) (node (node (node (lf 630829) (lf 103366643761306) (lf 7248314404) (lf 630829)) (node (lf 10404368998033204142098) (lf 56630151028807) (lf 132507192090855) (lf 10404368998033204142098)) (node (lf 10846928735012546469922) (lf 14027432133) (lf 3219847) (lf 10846928735012546469922)) (node (lf 11879702695) (lf 414381199000682522) (lf 102264782405656) (lf 11879702695))) (node (node (lf 3025491222364862709779) (lf 8523341871) (lf 132506789159081) (lf 3025491222364862709779)) (node (lf 6241361941) (lf 963883583378350274) (lf 9372026984762366017742) (lf 6241361941)) (node (lf 252227970163572744) (lf 16040714439) (lf 3244303) (lf 252227970163572744)) (node (lf 97318524526761) (lf 761885) (lf 1966192) (lf 97318524526761))) (node (node (lf 47832447049751) (lf 860289795624386718) (lf 130857655943338) (lf 47832447049751)) (node (lf 12819095707) (lf 7969930299079227113608) (lf 9445818464107209818288) (lf 12819095707)) (node (lf 102816082649251) (lf 680003) (lf 3162407) (lf 102816082649251)) (node (lf 279253966913847318) (lf 69825364418591) (lf 119861129461846) (lf 279253966913847318))) (node (node (lf 252219172996677640) (lf 13624729795) (lf 69826572574827) (lf 252219172996677640)) (node (lf 3422871587) (lf 120410416439491) (lf 8523726910) (lf 3422871587)) (node (lf 11879686315) (lf 51682885648406) (lf 3342663) (lf 11879686315)) (node (lf 101717107875993) (lf 6308888608) (lf 101717107875993) (lf 101717107875993))))) (node (node (node (node (lf 548899) (lf 33539064487963) (lf 811043) (lf 548899)) (node (lf 119309428007061) (lf 598085) (lf 62129856897071) (lf 119309428007061)) (node (lf 2751766563) (lf 1053955576194228418) (lf 141304358756543) (lf 2751766563)) (node (lf 15906349229) (lf 122060287959190) (lf 3211601) (lf 15906349229))) (node (node (lf 13691617436) (lf 1423171021246398492) (lf 56631426072614) (lf 13691617436)) (node (lf 120409073885339) (lf 12027736546106405347394) (lf 132507192058063) (lf 120409073885339)) (node (lf 127005875314855) (lf 7449747535) (lf 3178761) (lf 127005875314855)) (node (lf 12819226791) (lf 122060556427466) (lf 102265856147496) (lf 12819226791))) (node (node (lf 1946329107) (lf 69823216705583) (lf 1925227) (lf 1946329107)) (node (lf 10805813397) (lf 43985364631620) (lf 62129856946257) (lf 10805813397)) (node (lf 8560118009301034123400) (lf 7583965263) (lf 3227925) (lf 8560118009301034123400)) (node (lf 131953275027624) (lf 6376087631) (lf 128655075131446) (lf 131953275027624))) (node (node (lf 118209782161559) (lf 34088618950688) (lf 7315742765) (lf 118209782161559)) (node (lf 1318945) (lf 58829979623499) (lf 2105581) (lf 1318945)) (node (lf 1053937981860438178) (lf 6107586627) (lf 3195179) (lf 1053937981860438178)) (node (lf 101167352037526) (lf 140202699612319) (lf 126458467762266) (lf 101167352037526)))) (node (node (node (lf 1597603) (lf 279256166205571098) (lf 7181459523) (lf 1597603)) (node (lf 7969822190145161576584) (lf 13423386818) (lf 61030076833871) (lf 7969822190145161576584)) (node (lf 1368103) (lf 7315529805) (lf 140754602934462) (lf 1368103)) (node (lf 4228259887) (lf 119311441666201) (lf 3285391) (lf 4228259887))) (node (node (lf 1695919) (lf 4228341815) (lf 130857454854310) (lf 1695919)) (node (lf 120409073868947) (lf 118211393167559) (lf 140203773485287) (lf 120409073868947)) (node (lf 127005875364007) (lf 7449862223) (lf 3195149) (lf 127005875364007)) (node (lf 1450033) (lf 122060489179290) (lf 1490998) (lf 1450033))) (node (node (lf 1237015) (lf 105015911309487) (lf 495454789460115498) (lf 1237015)) (node (lf 4228128799) (lf 119311039013063) (lf 62129789829200) (lf 4228128799)) (node (lf 58827831861283) (lf 12396716465226540220488) (lf 3162395) (lf 58827831861283)) (node (lf 3959840803) (lf 8523604055) (lf 117660227125306) (lf 3959840803))) (node (node (lf 819742003801809042) (lf 5033730115) (lf 16175177963) (lf 819742003801809042)) (node (lf 270361) (lf 12175328513094859710530) (lf 17248788669) (lf 270361)) (node (lf 3288703013) (lf 6174687300) (lf 3277117) (lf 3288703013)) (node (lf 3825655849) (lf 1144036915261587614) (lf 131957099724906) (lf 3825655849)))) (node (node (node (lf 110512261243017) (lf 104466222637226) (lf 7248560196) (lf 110512261243017)) (node (lf 50031738724379) (lf 47833655337027) (lf 69826438291535) (lf 50031738724379)) (node (lf 56628540153895) (lf 13758980293) (lf 3162371) (lf 56628540153895)) (node (lf 7449468967) (lf 423388948615282762) (lf 3219847) (lf 7449468967))) (node (node (lf 3422724115) (lf 4228309039) (lf 132506789404873) (lf 3422724115)) (node (lf 4093911069) (lf 127007486173379) (lf 140203773485231) (lf 4093911069)) (node (lf 26940786663461) (lf 14966972619) (lf 3326221) (lf 26940786663461)) (node (lf 7583703085) (lf 6241869853) (lf 1785946) (lf 7583703085))) (node (node (lf 30238650327059) (lf 140200551866527) (lf 130857723322538) (lf 30238650327059)) (node (lf 6375858207) (lf 128107668906181) (lf 141303419363561) (lf 6375858207)) (node (lf 102815948431523) (lf 131955422773452) (lf 3195173) (lf 102815948431523)) (node (lf 279253966913945638) (lf 69825364451407) (lf 139650460008506) (lf 279253966913945638))) (node (node (lf 18143619751945) (lf 3615931174303144902723) (lf 15906726061) (lf 18143619751945)) (node (lf 2617548835) (lf 120410282221763) (lf 2089087) (lf 2617548835)) (node (lf 7315234853) (lf 1761367) (lf 3211591) (lf 7315234853)) (node (lf 3825541145) (lf 6241787937) (lf 3825541145) (lf 3825541145)))) (node (node (node (lf 147339658756124) (lf 104466155389082) (lf 1892455) (lf 147339658756124)) (node (lf 102815008792731) (lf 56630687899719) (lf 140203907735787) (lf 102815008792731)) (node (lf 10847144907794660253730) (lf 14832738501) (lf 3227907) (lf 10847144907794660253730)) (node (lf 12819243183) (lf 423388398255423514) (lf 131951596797976) (lf 12819243183))) (node (node (lf 10403111059) (lf 8523341855) (lf 131957033582792) (lf 10403111059)) (node (lf 6241624093) (lf 1035941177416278210) (lf 9372026984762366017710) (lf 6241624093)) (node (lf 128104447402149) (lf 16040845519) (lf 3260687) (lf 128104447402149)) (node (lf 132503030849709) (lf 14832853197) (lf 2080894) (lf 132503030849709))) (node (node (lf 10256632915856673923090) (lf 1144019320927797406) (lf 1941613) (lf 10256632915856673923090)) (node (lf 14966579355) (lf 8560226109437932765320) (lf 811091) (lf 14966579355)) (node (lf 129204361715875) (lf 679955) (lf 3211559) (lf 129204361715875)) (node (lf 101717107859607) (lf 122610245099727) (lf 126458199326806) (lf 101717107859607))) (node (node (lf 88520954929289) (lf 111063963566275) (lf 62129856929871) (lf 88520954929289)) (node (lf 11476967587) (lf 129206509461699) (lf 8523595838) (lf 11476967587)) (node (lf 11611234469) (lf 47834259308566) (lf 3195211) (lf 11611234469)) (node (lf 12416516248) (lf 6174670880) (lf 12416516248) (lf 12416516248))))) (node (node (node (node (lf 141841429446674) (lf 2287666513556575436826) (lf 7181492323) (lf 141841429446674)) (node (lf 6789122479188201341064) (lf 630853) (lf 69826572574799) (lf 6789122479188201341064)) (node (lf 3020234789) (lf 5167996997) (lf 140203773386943) (lf 3020234789)) (node (lf 8707709976289488486564) (lf 118761685827734) (lf 3342673) (lf 8707709976289488486564))) (node (node (lf 148439304618014) (lf 12685107373) (lf 60480052314150) (lf 148439304618014)) (node (lf 102815008776339) (lf 12027736550504854511682) (lf 132507192058031) (lf 102815008776339)) (node (lf 100617059360931) (lf 7449731147) (lf 3211529) (lf 100617059360931)) (node (lf 16040452263) (lf 122060556427418) (lf 109962437656616) (lf 16040452263))) (node (node (lf 1946361877) (lf 69823216705567) (lf 495455339820105802) (lf 1946361877)) (node (lf 14832607389) (lf 43985364631560) (lf 62129856946225) (lf 14832607389)) (node (lf 1400875) (lf 5436448841) (lf 3277077) (lf 1400875)) (node (lf 3959873587) (lf 8523604059) (lf 131953610063926) (lf 3959873587))) (node (node (lf 118208171532435) (lf 32989107322912) (lf 7584194637) (lf 118208171532435)) (node (lf 2214846493) (lf 58829979639883) (lf 2105565) (lf 2214846493)) (node (lf 1417261) (lf 6107586579) (lf 3309867) (lf 1417261)) (node (lf 855785096552431766) (lf 140202699579599) (lf 128658296356966) (lf 855785096552431766)))) (node (node (node (lf 13020446866) (lf 279255615845777434) (lf 7181459491) (lf 13020446866)) (node (lf 1269787) (lf 13691822274) (lf 61030076833839) (lf 1269787)) (node (lf 30239321546787) (lf 6241755205) (lf 140203706269886) (lf 30239321546787)) (node (lf 7449485359) (lf 14564376728) (lf 3309935) (lf 7449485359))) (node (node (lf 13825851550) (lf 4228341807) (lf 127558852591782) (lf 13825851550)) (node (lf 837756402579759250) (lf 127007486189767) (lf 131407411994831) (lf 837756402579759250)) (node (lf 819750800968704162) (lf 14027448523) (lf 3244301) (lf 819750800968704162)) (node (lf 3288719401) (lf 1810525) (lf 1523770) (lf 3288719401))) (node (node (lf 30238650343447) (lf 105015911309471) (lf 131407546245323) (lf 30238650343447)) (node (lf 6375612447) (lf 128107132035271) (lf 62129789829168) (lf 6375612447)) (node (lf 10994520702001000833058) (lf 114912858317001) (lf 3244315) (lf 10994520702001000833058)) (node (lf 3959840787) (lf 6376054815) (lf 126456320278586) (lf 3959840787))) (node (node (lf 963857191877664914) (lf 5033746499) (lf 132507057873101) (lf 963857191877664914)) (node (lf 10805821596) (lf 12175328519692063703115) (lf 1941725) (lf 10805821596)) (node (lf 4094042157) (lf 6174687252) (lf 3309885) (lf 4094042157)) (node (lf 3825655833) (lf 6376104017) (lf 139653681234026) (lf 3825655833)))) (node (node (node (lf 368669) (lf 104466222637210) (lf 7248560164) (lf 368669)) (node (lf 50031738740763) (lf 56629748359235) (lf 69826438291503) (lf 50031738740763)) (node (lf 56628540137507) (lf 14832738507) (lf 3187075) (lf 56628540137507)) (node (lf 7449600047) (lf 423388948615282714) (lf 1245208) (lf 7449600047))) (node (node (lf 1812127763) (lf 4228309023) (lf 132506789404841) (lf 1812127763)) (node (lf 6241394717) (lf 127008023044291) (lf 140203773452495) (lf 6241394717)) (node (lf 252227970163589156) (lf 16040714443) (lf 3162383) (lf 252227970163589156)) (node (lf 7583703081) (lf 6241869901) (lf 1884262) (lf 7583703081))) (node (node (lf 47830836371475) (lf 140200551833775) (lf 1071986469458493610) (lf 47830836371475)) (node (lf 14966595743) (lf 128106595131529) (lf 132506789224625) (lf 14966595743)) (node (lf 129204227498147) (lf 712787) (lf 3227941) (lf 129204227498147)) (node (lf 279253966913945622) (lf 69825364451359) (lf 128656283091016) (lf 279253966913945622))) (node (node (lf 252219172996694036) (lf 13356277955) (lf 1957999) (lf 252219172996694036)) (node (lf 3422855203) (lf 129206375243971) (lf 69826438225983) (lf 3422855203)) (node (lf 7315365933) (lf 52232641470535) (lf 3227975) (lf 7315365933)) (node (lf 466985) (lf 6308986960) (lf 466985) (lf 466985)))) (node (node (node (lf 1417373) (lf 1548349) (lf 61029808136231) (lf 1417373)) (node (lf 120407194837147) (lf 56630687883331) (lf 132507192090831) (lf 120407194837147)) (node (lf 127004935774371) (lf 8707854109071898132676) (lf 3260675) (lf 127004935774371)) (node (lf 11745452199) (lf 122610379350219) (lf 139648178307096) (lf 11745452199))) (node (node (lf 84672462880915) (lf 34638576148527) (lf 131957033582760) (lf 84672462880915)) (node (lf 3394471143134332141588) (lf 1035945575865442498) (lf 8855513644349823500462) (lf 3394471143134332141588)) (node (lf 128104984289447) (lf 8781650092566125297862) (lf 3293455) (lf 128104984289447)) (node (lf 132503030849705) (lf 14832853149) (lf 102266795671606) (lf 132503030849705))) (node (node (lf 118207768879251) (lf 4228259873) (lf 7584194667) (lf 118207768879251)) (node (lf 12819095703) (lf 8560262138234951729288) (lf 811059) (lf 12819095703)) (node (lf 129205167055019) (lf 6107619411) (lf 3227943) (lf 129205167055019)) (node (lf 105015642742935) (lf 140202699612375) (lf 128657222615126) (lf 105015642742935))) (node (node (lf 119307817394327) (lf 1613893) (lf 62129856929839) (lf 119307817394327)) (node (lf 11476983971) (lf 129207314800843) (lf 69826371108926) (lf 11476983971)) (node (lf 12684992683) (lf 51682885550102) (lf 3244363) (lf 12684992683)) (node (lf 1531963) (lf 843875) (lf 1531963) (lf 1531963))))) (node (node (node (node (lf 1335443) (lf 279256166205636650) (lf 6913024067) (lf 1335443)) (node (lf 7969714099905612644488) (lf 112713432342723) (lf 69826572574767) (lf 7969714099905612644488)) (node (lf 1315075283132653602) (lf 7315497035) (lf 140754603065566) (lf 1315075283132653602)) (node (lf 1433647) (lf 999917878962077846) (lf 3318163) (lf 1433647))) (node (node (lf 1433759) (lf 12685107357) (lf 131407143297191) (lf 1433759)) (node (lf 120407194820755) (lf 113812943986883) (lf 140203907735759) (lf 120407194820755)) (node (lf 127005338427555) (lf 6375989319) (lf 3227913) (lf 127005338427555)) (node (lf 16040583343) (lf 999920078253801626) (lf 126455112319016) (lf 16040583343))) (node (node (lf 1243008891927830546) (lf 69823216672815) (lf 495455339820105770) (lf 1243008891927830546)) (node (lf 8117414157133615939732) (lf 43985364615176) (lf 62129856716849) (lf 8117414157133615939732)) (node (lf 58827831877675) (lf 7583965261) (lf 3326229) (lf 58827831877675)) (node (lf 3691405347) (lf 6376087583) (lf 139650191573046) (lf 3691405347))) (node (node (lf 118209782145171) (lf 1597507) (lf 7584194605) (lf 118209782145171)) (node (lf 270367) (lf 58829979607107) (lf 2105533) (lf 270367)) (node (lf 3288703019) (lf 6241804357) (lf 3178801) (lf 3288703019)) (node (lf 104465886920854) (lf 140202699579551) (lf 131956831289446) (lf 104465886920854)))) (node (node (node (lf 40134926082057) (lf 103916399583387) (lf 7315677253) (lf 40134926082057)) (node (lf 17044376608787) (lf 13691846853) (lf 69826438324303) (lf 17044376608787)) (node (lf 56627600613411) (lf 7315628109) (lf 17249067249) (lf 56627600613411)) (node (lf 3154468903) (lf 14564262040) (lf 3252619) (lf 3154468903))) (node (node (lf 1204243) (lf 4228341791) (lf 1071984270166769830) (lf 1204243)) (node (lf 1286173) (lf 127008023060679) (lf 131407411994799) (lf 1286173)) (node (lf 1035923583082487970) (lf 14966989007) (lf 3260685) (lf 1035923583082487970)) (node (lf 7583703087) (lf 761947) (lf 1638472) (lf 7583703087))) (node (node (lf 47830836387863) (lf 140200551866551) (lf 131407411765419) (lf 47830836387863)) (node (lf 4228112411) (lf 128107668906183) (lf 62129789599792) (lf 4228112411)) (node (lf 102816082665643) (lf 132505178579145) (lf 3277083) (lf 102816082665643)) (node (lf 11289668611578869858322) (lf 8523604047) (lf 128655343566906) (lf 11289668611578869858322))) (node (node (lf 1253401) (lf 5570617411) (lf 132507057873069) (lf 1253401)) (node (lf 10805821592) (lf 120410416455883) (lf 1810621) (lf 10805821592)) (node (lf 7315267629) (lf 5503483924) (lf 3350935) (lf 7315267629)) (node (lf 466999) (lf 6376103969) (lf 139654083887216) (lf 466999)))) (node (node (node (lf 630813) (lf 855787295844155546) (lf 6577225764) (lf 630813)) (node (lf 10404224882845128286226) (lf 47834058006599) (lf 110620845065368920025317422) (lf 10404224882845128286226)) (node (lf 56628540203047) (lf 15906480331) (lf 3195139) (lf 56628540203047)) (node (lf 11879702699) (lf 423388948615217178) (lf 100065759117336) (lf 11879702699))) (node (node (lf 3422740499) (lf 8523341879) (lf 128108608430249) (lf 3422740499)) (node (lf 4093878293) (lf 127008023109831) (lf 140203773452463) (lf 4093878293)) (node (lf 252227970163589128) (lf 14966972615) (lf 3211535) (lf 252227970163589128)) (node (lf 11216124826914795126824) (lf 761933) (lf 1917034) (lf 11216124826914795126824))) (node (node (lf 47832446984211) (lf 140200551833759) (lf 129758144315562) (lf 47832446984211)) (node (lf 10671579287) (lf 8560262142083443769540) (lf 8892402629997261095088) (lf 10671579287)) (node (lf 129205167038635) (lf 745555) (lf 3309861) (lf 129205167038635)) (node (lf 252231819058266134) (lf 69825364418639) (lf 131954818023496) (lf 252231819058266134))) (node (node (lf 252219172996694024) (lf 13624713411) (lf 62129856929895) (lf 252219172996694024)) (node (lf 2886000675) (lf 129207314784459) (lf 8523726942) (lf 2886000675)) (node (lf 3984766962290204688420) (lf 51682885648454) (lf 3293511) (lf 3984766962290204688420)) (node (lf 466969) (lf 6308986912) (lf 466969) (lf 466969)))) (node (node (node (lf 1679517) (lf 4094124077) (lf 60480052543558) (lf 1679517)) (node (lf 102814874558611) (lf 56630687948871) (lf 132507192090799) (lf 102814874558611)) (node (lf 100617059377319) (lf 1695823) (lf 3326211) (lf 100617059377319)) (node (lf 12819226795) (lf 122610379350171) (lf 1376296) (lf 12819226795))) (node (node (lf 1220629) (lf 34638576148511) (lf 128108541313192) (lf 1220629)) (node (lf 12684861595) (lf 1646665) (lf 9372026984762097385646) (lf 12684861595)) (node (lf 6789194545579406164104) (lf 1712209) (lf 3326223) (lf 6789194545579406164104)) (node (lf 97318457409704) (lf 1826911) (lf 117659958689846) (lf 97318457409704))) (node (node (lf 100615985504407) (lf 34088887451696) (lf 62129722712109) (lf 100615985504407)) (node (lf 14966579351) (lf 8560262142083443769480) (lf 679987) (lf 14966579351)) (node (lf 129205167022243) (lf 5839151171) (lf 3309863) (lf 129205167022243)) (node (lf 104465954168998) (lf 122610245099679) (lf 131955757547606) (lf 104465954168998))) (node (node (lf 101715094462601) (lf 5167947843) (lf 69826572574823) (lf 101715094462601)) (node (lf 93469629776035) (lf 129207314768067) (lf 141304358887647) (lf 93469629776035)) (node (lf 15906218155) (lf 122609976533143) (lf 3342667) (lf 15906218155)) (node (lf 34638710399027) (lf 876643) (lf 34638710399027) (lf 34638710399027))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe122f8c1ef0b55 0x9dc22845f380c6 0x17de29b80248beb 0x9428b85930a6d) (w 0x45408b85f9800a 0x17f617c827a8bf7 0x90427c42a7854e 0x18061f083a28bff)) (q (w 0x11c4011460385fa 0x16442c0447188e6 0x164429446058a6a 0x181e002801b0a26) (w 0x12304c2ff08ad 0x11dc21045138a26 0x6c28c852a8c17 0x8a29bc5370a57))) (q (q (w 0x114c22c8183062e 0x18361dd80228307 0x74a307c5170009 0x1440ea46118226) (w 0x185614084128c27 0x17ea30bc0ab0749 0x141a30cc05900ae 0x1876253861b8a1e)) (q (w 0x112a10bc14f042d 0x69c016461f87fe 0xffc22e84468c43 0x188619c86208c47) (w 0x146428b84010009 0x189e1fe84148c4b 0x15d2314c283082d 0xabc21645758b1e)))) (q (q (q (w 0xddc195841e8c57 0x163c2ae462d853e 0xa6614c841e8abb 0xe22317c3dd0711) (w 0xf1427d463187be 0x18d61df84fa8c67 0x13da31bc48509ed 0x13e231cc3770652)) (q (w 0x96a31dc4fb0656 0x16442a5425b81c2 0xc8e19184f68a97 0x10a231ec1a30059) (w 0x12d4283463f855e 0x13ea321c3e50c83 0x11fc21046458796 0xff420f464787fa))) (q (q (w 0x13da325c47f0c93 0x2ac10d44938926 0x193e1a483f88c9b 0x14fa328c2290c89) (w 0xc8a290c0250a42 0x8dc27d43238642 0x194e11b84f88a7f 0xfda32ac2910861)) (q (w 0x42c21846578782 0x196e23a84f88cb3 0xe1232ec12303c5 0x136c3144385855e) (w 0x198615684288cbf 0xe22306c3bd0c19 0x2b2165c3830596 0xe8c1c4803b077a))))) (q (q (q (q (w 0xc6c14646638756 0x199e09181428ccb 0x9dc334c3130519 0x14f42c3858c8cd7) (w 0x104a336c025092e 0xa6c1bb466f8506 0x144e28a85128ce3 0x10a228ac5290035)) (q (w 0x11743374529886e 0x111c18382e88ce7 0x5ac13243078896 0x5ac12f467582e2) (w 0x14dc012467782e2 0x1464140860e8a6f 0x145e2c985168a33 0x104a307c0050ab6))) (q (q (w 0x138233cc3ff08ba 0xa14209467b838a 0x108a33ec3ff08c2 0x8ac0ea467f8226) (w 0xe8a341c0510d03 0x12242104685877e 0x1a261a484d08d0f 0x13da345c1c503a9)) (q (w 0x122420f468d8796 0x1a4618183aa8d1f 0x1382349c3ff0829 0xd541b6469586aa) (w 0x1a6623c84f68d2f 0xdaa34dc3c107e9 0xa0c1b5469d86aa 0x1a860da84cc8d3f)))) (q (q (q (w 0x19ca351c05106f1 0xd541bc467387fe 0x1a9e07583f68d4b 0x1082354c3550ce1) (w 0x22a355c3fd022a 0xd241fa46ad80c6 0x1ac608984208d5f 0x1ace23b8405083d)) (q (w 0x108235ac47f09ed 0xff433f46b789ba 0x1ae602583788cff 0xfea35dc48909ed) (w 0x9235ec34901d6 0x18640e945398a72 0x117434946bf83aa 0x1b0614d86488d27))) (q (q (w 0x141a361c23109f1 0x142a362c50f0942 0x8a427c46c789ca 0xb0e14182c28d93) (w 0xa4416146cb8692 0x2401d86908d9b 0x1b3e0da84d08d23 0x1522368c4670829)) (q (w 0x9402d853b0b16 0x1b561e083768da7 0x14d236bc2770605 0xffc2f245358b22) (w 0x94428446d987fa 0xd5c27046db8952 0x1b7e11581d28dbb 0xf6427d46e1838a)))))) (q (q (q (q (q (w 0xa6c1be42498492 0xf6609481e686fb 0x15c2371c12303bd 0x2fc0c145718b22) (w 0x10820c1c21b0426 0xf7428646e587fa 0x1ba60af82128dcf 0x92375c3c509ed)) (q (w 0x1432302c34b0c0a 0x57410946ed8956 0x1bc61d683a28ddf 0x104a28bc5170009) (w 0x161c29846f389b6 0xf4427d45318036 0x6540c981d28deb 0x14d629a80248def))) (q (q (w 0x8a37cc1570425 0x852236c46d08de 0x12b422846fb81b6 0xadc21844ad85fa) (w 0x1bfe0bc81c08dfb 0x13740e381070829 0x1b5e18986d68e03 0x1228dc51b0009)) (q (w 0x147c002451d8a3a 0x147e297801a800b 0x6a296c52d0035 0x14ec012401b8a66) (w 0x9629e80248a5f 0x15620e7c569039d 0x16442b045338b22 0x14f62c985528a77)))) (q (q (q (w 0x15ea2a9c5930ac5 0x164c0e745598b26 0x149e2c78526839f 0x15522a1c58f0a85) (w 0x163c28d45558b1e 0x14762c5851c8a37 0x14ba28fc58b0a3d 0x161c2bb452f8b16)) (q (w 0x962c380248ac3 0x122a3c56f0a8d 0x15bc00d40058ade 0x65e0cb86fe8037) (w 0x18422b1c1050c4d 0x7cc132456983d6 0x5fc22c456f81d6 0xbfc13d417f88a2))) (q (q (w 0x15ee00f80ac8aef 0x16a42f4867f0b8d 0x162e12084fa8b0f 0x170a2c7c3ff0825) (w 0x16462c585c50d32 0x1a1a2c9c23109f5 0x10cc2144611880a 0x1a1e23684508cff)) (q (w 0x11b60af846d08a5 0x14da37fc1270861 0x60a381c3470686 0xcdc16f418382be) (w 0xf9c0164705865e 0x74a384c3e50e0f 0x7c42d5470b838a 0x7d42cf470d8b3e))))) (q (q (q (q (w 0x1c461e085b08e1f 0xff427047138b66 0x1c5e28d857c8e2b 0xedc38cc28506d5) (w 0x1c7623185628e37 0x173a0bbc46302ed 0xff41ff85cd0956 0x1c8611585c68e3f)) (q (w 0x87c0d8814702ed 0x14742a24177820a 0x1c603883f68a3b 0x1382391c3ff09c1) (w 0x150c2a64725880a 0x15361d7836c8a87 0x1842393c1b5099d 0x18c0f047298226))) (q (q (w 0x1cb60da825e8e57 0xec4397c34507e9 0x1cce1b184e08e63 0xa9239ac0630705) (w 0xd9428d42a584d2 0x1a7e1d7869e8e6f 0xedc397473986ae 0xd641ad85128e5f)) (q (w 0x136c1b484168e77 0xee41db852a8e7b 0x1d0619986d68e7f 0x1d0e23283470995) (w 0x1d161dc80e907ed 0xfd23a3c15508a5 0x9fc1b543238646 0xa141b8427f86b2)))) (q (q (q (w 0x14d42fb85150e7e 0x6340c981348e93 0xa0c32f836a831b 0x1cfc23384968cbf) (w 0x197c20c83ff07fa 0xb220cc2830c52 0xe2c1c24497856e 0x197e1488648870b)) (q (w 0x5823a5c3550bc1 0xd6c28b474d81fa 0xf2c352474f86b2 0x189620186248ea3) (w 0x138420b81cb0a31 0xabc21845198c4a 0x1d562ac85f68ea7 0x9fe28a827f0a2d))) (q (q (w 0x12c031868b0b55 0x18fa345c38b0706 0x1a2c2d747578866 0x10439e85188eb3) (w 0x984110821f0e92 0x10643ac859501d6 0x6342fb80250b1a 0x145402185168833)) (q (w 0xdb41b582850502 0x14d42fb873f0e9e 0x16bc36683888a33 0x16522c6c68b00c6) (w 0x16ac2c6868b81d6 0x64c131870b07e2 0x40c0828519035a 0xf442d8870f0832))))))) (q (q (q (q (q (q (w 0x13ec322832b077e 0x10662cf823109f2 0x16362db84790b71 0x1b362dc847f0b69) (w 0x16ea3acc3ff0b6d 0x9fc2fb475b8832 0xf3c191427f8a6a 0x1d7619483768647)) (q (w 0xde231cc3d70c71 0xfe201ac361006a 0xd841bc43418682 0xa94163475f8062) (w 0x10c2152c00f058a 0x36c1d442c58256 0x1d86049839481b7 0xd2435780b507f1))) (q (q (w 0x1d861d987608d5f 0xe8a3b1c34707e9 0xb2414440db81b6 0x13a41d1428984ea) (w 0x9c4151476588a2 0x1d3c2b982a084e3 0x1da61aa83768ecf 0x8b6116822f0bf1)) (q (w 0x1dae204810f0841 0x7cc3b6c0eb04c5 0x107c26d83768edf 0x1dce22084288ee3) (w 0x90c3bac48709f1 0x1de61ab83948eef 0x10aa1e9c3d309ed 0x1014305477b8932)))) (q (q (q (w 0xd7c149837a8c17 0xc9c06985f68527 0x1df606b806a86bf 0x1dfe1f284b50a19) (w 0xeac06283150045 0x3dc0a640c5874a 0x5f410d4781831e 0xa7c2fc417d842a)) (q (w 0xd543514783853a 0x1e1e25585088f0b 0x41a3c4c1b50269 0x2123c5c73b0aa2) (w 0x103c1b5408581c6 0x8dc0e940e389c2 0x1e360ae8452881f 0x91e12386f709f1))) (q (q (w 0x13321ebc3d70c6d 0x13da31bc1af0dee 0x1a5a3c7c485079e 0x1a5a3c8c0bb016e) (w 0x1e4413080b50162 0x98c059825e8163 0x91612286f4816b 0xba237ac05906f1)) (q (w 0x147c2b5479384d6 0x84c0ce81628a3f 0x1e5624785348ad7 0x86a3cbc3c10d45) (w 0x86a3ccc15d04a2 0x484217479b82ba 0x183e307811a8f3b 0xd2a3cfc2510425))))) (q (q (q (q (w 0x13823d0c3fb0642 0x97a3d1c1c906b6 0x14323d2c1910312 0x134c28547a7849e) (w 0x66c0e047a98a1a 0x32c06684fa8337 0x12c41f0850c8197 0x1eae19d84508383)) (q (w 0xd541bd47ad8746 0x1ec624e84508f5f 0xf041bc47b385fa 0x143c28547b586ba) (w 0x1ee611d85368f6f 0x1c0a3ddc24f0a11 0xcfc16d47bd835e 0x1efe24484f885b7))) (q (q (w 0x4d23e0c06903cd 0x1b523e1c1b1020a 0x1f1614d86d586ba 0x1f0a3e3c50f0a11) (w 0x12bc3c647c98216 0x4140818606895f 0x1f2e25584308f1b 0x10c20bdc17b02c1)) (q (w 0x2fc05647cd88ea 0x1f3e0d98536817f 0x146a3e8c4770b6d 0x10aa3e9c7a3038e) (w 0x1f5e21a87d58242 0xfd406781950c09 0xa0c3bc84fb0646 0xf14375836b050a)))) (q (q (q (w 0x18160e584e0819f 0x1dd21b1c3630e6d 0xca4151418b8316 0x1cde1e584f706ee) (w 0x4623bac45d0889 0xea23ecc0250abe 0x160c1a547db8156 0x1f7605582188b07)) (q (w 0xe8a3efc16f04bd 0x8dc30947e185fe 0xc8419584ca8c27 0x1d76195875c8643) (w 0x10523e7c1af0f9d 0x9e415d47e381e6 0x1f9e1e2853e8fcb 0x14523f4c3fd0d61))) (q (q (w 0x8ec27d47eb88ce 0xd023f7c3d10fdb 0x5b40db4341879e 0xc3c18583fa8fe3) (w 0x5bc0ba82648fe7 0x1bce379836a8feb 0x13323fbc3fd0825 0x117426547f988ba)) (q (w 0x1f8a3fec3490ff7 0xe8410a47e38806 0x200639f836a8fff 0x88a401c15f08a5) (w 0x5b409a451f8a3e 0x150c04b413582e2 0x93c0ef416d808e 0x1986330802c8a87)))))) (q (q (q (q (q (w 0x5ea3bec03b0ef9 0xcc43f240fb81f6 0x1d360ce874c82f7 0x1a3a3ebc4a50fad) (w 0xffc3ba468f880a 0x1f4e26e87d28eeb 0x12e625c802b0975 0xb225dc1ed0c25)) (q (w 0xc6414641a5834a 0xde2309c2dd05be 0xa7435f46198c32 0x20160d384bc8fcb) (w 0x222403c3fd0d29 0x3b407780c30026 0xcb418883528113 0x16e43e885b48187))) (q (q (w 0xc4601d80ac81db 0xeac1d180c10159 0x1f4618a8302865b 0x20262d681c50b55) (w 0x19b2405c5930b59 0x13dc1c98195064a 0x114c2db480d89f6 0x10a419b863c901f)) (q (w 0xf2408c0e10856 0x16ca032c065014e 0xd541ab85b107ba 0x20561aa867a9027) (w 0x141a0ddc1bb09b1 0x1c0431b44a7894e 0x145429685350aaa 0x44c08a8106902f)))) (q (q (q (w 0xe4c1c487109033 0x10c41d7835703ba 0x12b417083310b66 0x39c28c471188a2) (w 0x1a84081826308fa 0x1c3c2cf81b50f86 0x10a421884370216 0x19cc22e85af055a)) (q (w 0x4b240dc31f0d26 0xa0c2d784370e22 0xebc1ab80fd06d6 0xcc42d984290862) (w 0x16dc2288453095a 0x12d428384e31036 0x1b142dc82290056 0x87c19085188e23))) (q (q (w 0x81c1c984030c6e 0xebc1ab84e101c6 0x16ac2d981c503de 0x94c12b83a50b5a) (w 0x67c01680c901b2 0x114422982e1028a 0x141c27284e30452 0x16cc0e286dc81c7)) (q (w 0x95c1d285ad0b56 0x1e32103c0d904a6 0x167c2d887a30162 0x16ac21b82af03de) (w 0x18f412a842b0862 0xa042d78207005a 0x1a4c33e86790ce6 0xffc28384e50452))))) (q (q (q (q (w 0x16e438880e30b6e 0x95401642078d8a 0x183a40dc2570643 0x1c2c0d787a30fc6) (w 0x16b435084cd0502 0x94c1ff845d0cf2 0x69c255802d0b6e 0x16ac0f7820708ea)) (q (w 0x106c11487111036 0xe2103c6c50b72 0x16404781c90086 0x1cec28985310542) (w 0x15442ab85710a6a 0x107c0b581af020e 0xa0431384cd0d56 0x1ac433c82850506))) (q (q (w 0x1542021c45d07fa 0x1b9408381190a66 0x51c0a5808f8d42 0x16b434984470292) (w 0x117402185ab049e 0xff423a84b10b6e 0x16e418f82070b6a 0x6cc047460f8c3a)) (q (w 0x133422387e3031e 0x11dc22e86930dca 0x120c266408f87fa 0x14542fb84670366) (w 0x73404985130a2e 0xf1c14282810396 0xe4c1b584e10732 0xb842d983af06ae)))) (q (q (q (w 0x23c2db84510c06 0xff42d5824f0b5a 0x141c27284e3063e 0x16d430e85b90c1e) (w 0x1f416c408f840e 0x31c01e80ef00f6 0xdb4141803f0b5e 0x341d7835706d6)) (q (w 0x55c0af85b30046 0x19ac17882fb0422 0x114422986030186 0x141c27284e709c6) (w 0x74412c861d0c1e 0x1ee0158029011e 0x16d42db80ed0085 0xcc403d40438b72))) (q (q (w 0x138c047804308a2 0xc7c30e860f0a0e 0x18b43f2407b840e 0x16b42d881c506aa) (w 0xa4406e82530712 0x11d40d3841f005a 0x206c2d583fd0452 0x1f610385b500f6)) (q (w 0x141c071850f0b71 0x206c2d581ef00fa 0xd0c265408f80f6 0x16e402180ed08ba) (w 0x1f42db85070a1e 0x206c2d581ef011e 0x1c8a021c20700f6 0x9442d681c51026)))))))) (q (q (q (q (q (q (q (w 0x16ac02180e1005a 0xddc2d8407b9036 0x9e418083dd00fb 0x16d2047c3bf0522) (w 0x23c21880938e2a 0x16b40e2863d1026 0xc5c40d85ab04a2 0x1ec2db845908a6)) (q (w 0x384016819f0a0a 0x120c3c1407b8086 0x1afc2dc86e5038e 0x16414e846b0bf6) (w 0xd741bc837700ae 0xefc11481ef0b6a 0x16c41f085b3063e 0xccc282845107ca))) (q (q (w 0x78a047c04300f6 0x4c09f40c78d72 0x1e342ca859f03f2 0x1a9c2d782850502) (w 0xebc354836b082a 0x65c05784dd039a 0x1d3423584710126 0x16ac12785ad01f6)) (q (w 0xac1df85b5011e 0x16c41f085b306ba 0x116c0bf845907ca 0x1ec199850508a2) (w 0x6cc40b408f8086 0x16434486af0e62 0x10dc0ec85b90b5e 0x4b40f78131086a)))) (q (q (q (w 0x3f43a6824f0b56 0x23c40884310216 0x1164228817f08b6 0xac28283bf0452) (w 0x16cc1998337063e 0x1ec1f285b107c2 0x5b43bc408f8086 0x1643a283af06da)) (q (w 0x7f41bc86a300ae 0xac07083bf04b2 0x16cc1f285b106ba 0x744021807b07c2) (w 0xa0428e80468127 0xebc34e836d0d4e 0x1c8c3b081cb039a 0x24c2d5824f0b5a))) (q (q (w 0xf842d9835d077e 0x10c03d83e50b62 0xe92021c08f0b6e 0x12242db407b81b2) (w 0x24e1018394811f 0xe02071c0dd0705 0x192c27e8291077e 0x16dc23585b908fe)) (q (w 0x10c2dd82290f7e 0x16d43df85b708a6 0x69c0d1819f0ea6 0x3be02185bb0452) (w 0x3bc01680e101c5 0x135c0d5876c81c7 0x16dc32585b908d6 0x10c2dd82290f7e))))) (q (q (q (q (w 0xb3c2da865b03ee 0xe241658291055e 0x8a401680e101ba 0x3be07180430b76) (w 0x132c1e8816b0e05 0x2bc23f84fd099a 0x189c23584710b72 0x1efc2db845308b6)) (q (w 0x68c0cf87530b6a 0x16ec1148187034e 0x3bc2ca40fb8086 0x38e07180fb0716) (w 0x3be02186510b75 0x16c207dc0a30431 0x17da071c0e301de 0x118c407413f87a2))) (q (q (w 0x38403d416d88b6 0xb0c31e865480f7 0x16cc23a83ed00f6 0xebc27c84fb0b6a) (w 0x19bc37983fd075a 0x10c2dd82290506 0x13ea0bfc0e30b5e 0x16dc27c848f027e)) (q (w 0x67c0b684530e7e 0x1ec0168187034e 0x8a41d683af0b66 0x5fc22d80430b76) (w 0x16d43eb85b8827f 0x40c3df86730b3e 0x17dc22985170b6e 0x5fc22d8187033e)))) (q (q (q (w 0x1cf41ac835b0646 0x11d4141836b06e2 0x4fc27d83d109f2 0x16ec11480e30b5e) (w 0x1d1c006416d8086 0xc5430682790606 0x1ec03283890756 0x5b401680dd01b2)) (q (w 0xfc23a83bf0b66 0xdc427c84fb06ae 0x8a4141813f06d6 0x38c2d780430b76) (w 0x5fc22d80ef0b62 0x10c36485ba80cb 0x8a431a83a281c7 0x4fe27680430b76))) (q (q (w 0x4fc0b6c6330b65 0x4fe02185bb0452 0x10c2dd82290c65 0x18a4080818482ff) (w 0x10a419e85af09aa 0x16d423a85b90cfe 0x1efc27c847907fe 0x183410884570b6e)) (q (w 0xe8c33183ab09de 0x10c2dd822907b6 0x16cc09f80650052 0xefc378419782fe) (w 0x16bc14184fb06d6 0x16ec11484a30cfe 0x5fc2d980650086 0x5fe0cb85b106aa)))))) (q (q (q (q (q (w 0x16d43df87b10b6d 0x10c2dd822902fe 0x16da0bfc13f00ca 0x38c23a847908a2) (w 0x10c2dd817f0b72 0xadc2d840e3827e 0x16dc3df85b50c8a 0x4fc071833908a2)) (q (w 0x19402185bb0452 0x16ac38681d881c7 0x16e408581dd086a 0x16d423c84310852) (w 0x16ec11487bf09f2 0xe2402583350086 0xccc19880ef0b62 0x5b2077c06501c6))) (q (q (w 0x38c07785b705fa 0x8a402185bb00ca 0x3be06b831081c7 0xebc1ab847f019d) (w 0x12dc28640cf8dd6 0x5fe03381e6827f 0x58a0cbc4370c55 0xc020d5c00b05f6)) (q (w 0x1afa101c33104f2 0x846115820783de 0x115c22881a102c1 0xb0e07086fa82c3) (w 0xe8c060c0c101dd 0xcd4165c3ab0c5e 0xe241c5806a85b3 0x11c422942fb8702)))) (q (q (q (w 0x190c07083208603 0x1caa188c5090a0e 0x24429c432183f2 0x7e435640918a5a) (w 0xcde156842e8647 0x8a1ccc4330946 0x8540ab83ed8146 0xd6c2fd44d58426)) (q (w 0x127c01644d786b2 0x434207449d893a 0x1f7a24fc1eb038e 0x18ec33644ed82ea) (w 0x89401144ef89f2 0x56c0164505844e 0x14760da876e82b7 0x165a307c3af0d35))) (q (q (w 0x1be22cbc1f703de 0xbdc011462b844a 0x18ce1d283a30146 0x1e522a6c3570a99) (w 0x1c241c446358922 0x195625b802c8ca3 0x12d437e465b896a 0x14b2094c129005a)) (q (w 0x19c1c4467f8aaa 0x19dc0d8813880cf 0x1a6e15a84308363 0xadc125824d0059) (w 0x1abe12b87c08d5b 0x5fc32d869b0019 0x1a432d469b8d5e 0x1ac615a800c8d5f))))) (q (q (q (q (w 0x1ae612b805f03c9 0xcda0cbc123032d 0xac43284337896a 0xebc2f142b1805a) (w 0xcde21b83368bc7 0x792364c1f90d71 0x95c01646eb823e 0x1be625487c68de3)) (q (w 0x142a37dc0a90059 0x1c3632186fd9036 0xac40eec1dd0861 0x14040948497001a) (w 0xe22094c25504ae 0x143435783d90d62 0x109c0bf41298252 0x125a158c0670a1a))) (q (q (w 0x19c158825504ae 0x19c094870c80cf 0xf941f3865480cf 0x1bfa094c31100ce) (w 0x4ac0f3869b06fe 0x4a428184ff0e0e 0x1cb2033c06707ca 0x6d4344412983ea)) (q (w 0xc46255863e8563 0x17da213c1cd09c1 0x1a1a11ec23d047e 0x8a11fc02305ee) (w 0x19e42db44ff844e 0x19e42ee45018b72 0xa6c2eb45038bbe 0xf2c2ed463f8bce)))) (q (q (q (w 0xb4c16483808cab 0x1a1e1aa85ca8593 0x114a34dc3550bbd 0x17ba357c1a7033e) (w 0xb22f6c5ed0cf2 0x1ac612885ef84a6 0x1c1e1688319051d 0xa2c14780090af5)) (q (w 0x1c36089860a8af7 0xea4388c0ab0019 0xd42396c66b0e2b 0x1b2168c2d10632) (w 0x23c2da43518076 0x1cc613b800c811f 0x166239ec02b04b1 0x166634385cb0d46))) (q (q (w 0xe8a2c6c58d0b75 0x1b62351c6170e62 0x3bc1d547318862 0x1a1c1b54747870e) (w 0xbf425f474d8eb6 0x1abc0ab845308ae 0x1e561ee83808ef3 0x115a3d8c33d0059)) (q (w 0xf8401647c182ae 0x1f7e34e85028f8f 0x1f962f384890bd5 0x1f9423f84790bc9) (w 0x1f1e1f187c688f3 0x1f9607187a90df2 0x79a407c2310b9d 0xca411e48118256))))))) (q (q (q (q (q (q (w 0x1b940e981030a2e 0x138420b83590b0e 0x171c0e2811303e2 0x7c62e985e90b52) (w 0x1f9421c875b0b59 0x1c0b0423d8516 0x56e0ad8452800f 0x1b5a194c2370b79)) (q (w 0x11e427b4587866a 0xe8a2f4c5ed0b53 0x10c22c3c50d0b0e 0xd42090c4b70242) (w 0x47c0ef81e703f2 0x5442294351805a 0x68422b41518966 0x9f428047e588a2))) (q (q (w 0x2b211ec23d102f 0x7c01083a9000e 0x8f4332828d0cd6 0x8f62cc85bc800f) (w 0x17842e387850b39 0x36a11ec23d0b26 0x1e33280070cd6 0x2e61b780b906d5)) (q (w 0x41a2ccc22b0b89 0x28400645c78cfe 0x49609281e68cff 0xb405081510045) (w 0xea41f086d682a3 0xbf43d546d7874a 0x1eae17e87ac8f0b 0x17323d6c6990ba1)))) (q (q (q (w 0x1c842e9481d8462 0x16443d685ce8ba7 0x203c244881c8b23 0x8ac2e0472189f6) (w 0x11443f284be8f5b 0x1a36244868c897f 0x6a2407c15f0435 0x10cc145413b8276)) (q (w 0x19a41d141a9902e 0x19a639680068517 0x1cb601680a90435 0x12b4257866902be) (w 0x6a600380e30352 0xe8c1d2831307d9 0x1a8c3a0871487db 0x38c2c344ad800e))) (q (q (w 0xf8437c802c8b0f 0x1b5c05480e30b0e 0x84a2c3c817000e 0x38c1f68153044a) (w 0x13da0a9c007095a 0x12b62dd83ed811e 0x54c1df81a90b0e 0xea4107845682a7)) (q (w 0x38c3ff87148353 0x38c374828b000e 0x1412107c153000e 0x1c0a981a90626) (w 0x136c3384153841e 0x1f9401641a98846 0x1362107c0db0f56 0x84a145c32f0676))))) (q (q (q (q (w 0x6fc1454313829e 0x4ec0c241bf805a 0x484220413b829e 0x83c1df84ac8243) (w 0x10cc145c15304ee 0xa3c11284f10a22 0x9dc1d480a30046 0x15ac218432f82a6)) (q (w 0x6fa19dc4f109a6 0x139c26c41bf89ce 0x6fc25284310332 0x38c14584350676) (w 0x83c06d82750016 0xcbc01082770e0e 0x83c13e850102a6 0x1402010c15304ee))) (q (q (w 0x841f0802d0df2 0x83c06d80e304fa 0x13da010c15304ee 0x10cc25641998e42) (w 0x15ec28083bf0a1e 0x36c10780bf09e2 0x2413e80210752 0x9dc1d1815304ee)) (q (w 0xf7c016402182a6 0x199401040bf87b6 0x54e0ab860c81b7 0x21c09781e70479) (w 0x12416982d50872 0x58400e8499051e 0x12613e874c803b 0xa3c21b8087875a)))) (q (q (q (w 0x3540a9801d097e 0x2fc01683e301be 0x17d430487850fca 0xe741df831b01c6) (w 0x36c00580090042 0x66434e85e0803b 0x9f4147843302fa 0x12a40dd412f877e)) (q (w 0xf8c28782d1005a 0x54e010860d07c2 0xc6c1d680e3025d 0x84306801d073e) (w 0x89410b412f82a6 0x16742f981f082c3 0xefc1b586a706b6 0x1b641df827d07da))) (q (q (w 0xa3c16984330872 0x58413a831b075a 0x183406d812f017e 0x54c0718021073e) (w 0x9f43ef412f803a 0x84097801d075a 0x6661df85e882a7 0x164427b84750589)) (q (w 0x9f40cc83bf0bda 0x2fc0b0812f04ea 0x841cf860d01b6 0x740a983dd01c6) (w 0x36e18d828e803b 0x1452097c14f0f61 0x8c42e94153816e 0x134c09782128333)))))) (q (q (q (q (q (w 0x1a743b3836a825f 0x105c372841f01e6 0x16ec36c83ed0caa 0x13640168475063e) (w 0xe041098179029e 0xeb4071827d025e 0xb4c15f87070512 0x1f041128267051e)) (q (w 0x741d580a90c1a 0x19ac010831b051a 0xb40dc813a825f 0x4bc21e84b9067a) (w 0x38c11287c10152 0xeac30687070512 0x19ac010831b003a 0xa3c21c8048825f))) (q (q (w 0xa3c1698747075a 0x741de812f0512 0x12633580210636 0xa402484bf0fbd) (w 0x9f40978747015a 0xa3c1698289075a 0x741d583bd0012 0x19ac010831b051a)) (q (w 0x8400e80e30d8e 0x10cc1c087de8093 0x19ac14787c105a6 0xc6c1d6827d0512) (w 0x843068049003a 0x2b43188086825f 0x9dc1d580ef0012 0x1c13a83bd003a)))) (q (q (q (w 0xc6c1478437025e 0xeaa003c0490042 0x1f7a043c02d0152 0x1bb43d4828f0592) (w 0xeb4071827d000e 0x12400e80210636 0x7617c802c800f 0x1bba010c17b0711)) (q (w 0xa9c00640498d5e 0x5f40628214825f 0x28c1798022818b 0x129a09dc3a50746) (w 0x9ec006417987c2 0x34406680768373 0x28605083a481a3 0x6ee1c482cf0705))) (q (q (w 0x16820dfc407083d 0x16b20f8c5c50252 0x118c3c0420f8d86 0x417484450896) (w 0x15643a784e1039e 0x1dac118867d0aa6 0xe442cf835f0e52 0x13dc34783270db2)) (q (w 0x18443df81910912 0xa820e7c5b70b6a 0x85e193837504de 0x108a11ec3d10a31) (w 0x43e001810f0542 0x149c09c856f0021 0x158c082816f02ea 0x8e43b5823d0a72))))) (q (q (q (q (w 0x7d41e883cf09ea 0xd2c06583f882df 0x6c29585850bee 0x43e2ba810e8037) (w 0x18ca0bac2f70639 0xc3c20942678c1a 0x44424a86e484df 0x8f408785388223)) (q (w 0xff41e583cf07a2 0x13b2087c2bf0222 0xafc087856302de 0xfec18487f6821f) (w 0x99a088c0eb0fe6 0x7d4087416f8c56 0x12437d8218821f 0x99c0ab82250f66))) (q (q (w 0x10642d1404988d6 0x43e1df810f0092 0x149439d87190a55 0x4dc1f780110a46) (w 0x2d4131876f0206 0x13e40d6818d0326 0x207209bc3d109de 0x6320b7c22902de)) (q (w 0x1b0c09b84ef020a 0xf441df844302de 0x169c0fa80490b9a 0xafc26083bf021e) (w 0x4e2024c1cf087e 0x97400885190206 0x18341fb86a702ca 0x14d429181f5075a)))) (q (q (q (w 0x135431584fe821f 0xc7209cc5ad026f 0x43c09c82f7069e 0x11ac15f85930476) (w 0x43e27d82290926 0xd2c142830b0825 0xfd406585350b02 0xeec18e413987ee)) (q (w 0x5be23582f7069e 0x1c27b8495021d 0x89c26a410f88d6 0x1d6c0b285a30046) (w 0x4e41db83b90036 0x124c27d84950452 0x130408783fd09ee 0x11ac003816f057e))) (q (q (w 0x6e02481cf087e 0x8a43ad81370b99 0x11ac003816f09f6 0x73c21f80490036) (w 0x1260e687828037 0x8fa087c34b07e9 0x5540c24139803e 0x5a420a41558212)) (q (w 0x464120878108c6 0x15642ae830701ee 0xa5406985390aa6 0x1efc0c8832706be) (w 0x13ea0b7c6110d1e 0x15e410b418d903a 0x1cc02341cf8a42 0x5c1a287f3058e))))))))) (q (q (q (q (q (q (q (q (w 0xdac1b8846906b6 0x16241fe82830cde 0x14842fb873f0a8a 0x18a433781730a5e) (w 0x1304195849507a2 0x5e2d783fd0886 0x5cc2fb874f1001 0xa0c314866f01e6)) (q (w 0x1b940698191064e 0x16bc00b84f9083e 0x6c21c85b507fa 0x1cbc3a287b8802f) (w 0x1724337862902e6 0x125424983fd0b26 0x4e2039c4fb09ee 0x11d411481370c56))) (q (q (w 0x1cc069c4f709f6 0x34c0c640738872 0x5e00b801b00e6 0xa8410b82810171) (w 0x14d428a857900e7 0xf4433e81910a42 0x1a3c30883cb079e 0x5ba05cc5d50f7e)) (q (w 0x34e05c85b70912 0x34c09cc6bb0b6d 0x18340b286d90b6a 0x2e20b7c1310722) (w 0xe8c170844508c6 0x34a05cc5d50912 0x2e4314866f02e6 0x1b6421c81310722)))) (q (q (q (w 0x6c21c801702de 0x6e2da80170272 0x6c2da83bf0271 0x67c10a4017802e) (w 0x2e607d80a30037 0x144a00bc0170b75 0x1454069c73b084e 0x6361ad804682df)) (q (w 0x13840c880f90fb1 0x1de409b419189f2 0x7d630684730776 0x85e36186530b79) (w 0x5ac18487e30b8d 0x1fdc26684cb0c8e 0x5143114225882a 0x89e07185b70426))) (q (q (w 0x1a1211ec4df06d9 0x8fe3ba869905c2 0x642120c1570fb9 0xf443bb85ff039e) (w 0x192c40583270b5a 0x16e423f81918c8e 0x10f409883fd03ea 0x73e00b843b057e)) (q (w 0x16e4282847f041d 0x12fa0fac51109e2 0x7d417b8175069a 0x5c21d8007039e) (w 0x89c2dc40078b6a 0x16e20bac4790a0a 0x11e409881750322 0xafc21e83bb0b6a))))) (q (q (q (q (w 0x5c00386d90876 0x16e411f85b682eb 0x1c0ba819188f2 0x15641af4007802e) (w 0x1efc3c787930316 0x1dd4266864b0b52 0x16e42db86f30cfa 0x183423985b508f2)) (q (w 0x5d622d8391075a 0xff42dc86cd0449 0x116c0988471015e 0x64400b843d000e) (w 0x16d400b800702ea 0x5e1708774800f 0x16ea057c71705d1 0x6242664007800e))) (q (q (w 0x141a0bac4830dca 0x143c003418987ba 0x64624d85068317 0x32056c67f0159) (w 0x820c1c2510306 0x5dc29640218376 0x36401083aa82ef 0x1422010c3dd01ba)) (q (w 0x1ea20ddc4a904aa 0x1c0c5817900ca 0x73e254802c82f3 0xf8c0e780650a11) (w 0x1c0c5817907c2 0x5e60e5816e80cb 0x1aba0c5c50f0321 0x94437c419188d6)))) (q (q (q (w 0x7d61778022839f 0x42407f813d02a9 0x1a6c33d85c481ff 0x4f60e282108213) (w 0x8431082d90059 0x1e52010c50b034e 0xc541d241558556 0xee01d86910756)) (q (w 0x5ba0d3c33905b1 0xa040bc416f8296 0x1a7405886950e36 0x16d42d883fd06aa) (w 0x201c2e5417982ca 0x41c31342118b9a 0xff42da42258b6a 0x8fe186826e844f))) (q (q (w 0xbdc0a8815b0159 0xe943f0860300f6 0x143427284e30eca 0xfd2056c0070a0e) (w 0x107c28c8343064e 0x3243728115022e 0x174438f802d0b7a 0x17c40bc84750b9a)) (q (w 0x8428582290dfa 0xeb430684e502ca 0x1c25984b100ca 0x8c07f800c82a3) (w 0x142a04ec09d014e 0xb403d809d09ce 0xe8c17b844d089e 0x12c40a883a50fc2)))))) (q (q (q (q (q (w 0x10f400380ad0966 0x11dc3ba409d80ca 0x3b43fc85b8814f 0x3fe12b850c815b) (w 0x16c20a8c2550a19 0xa439e41798d2a 0x176c23b85de84df 0xa260f785c284ef)) (q (w 0x1432145c6930ba1 0x82021c0070086 0x34c2a8402189ca 0x1a4c22e80f3044a) (w 0x16e42da86e50502 0x1f7c36c85ad0b6e 0xeb430681650042 0x10f4098809d000e))) (q (q (w 0x1e021847500ca 0xb842db87750b71 0x10c23a80070746 0xeaa003c065013a) (w 0x2012010c3a30182 0x10e283850b034e 0x167a047c08f0b75 0x11742db409d8d42)) (q (w 0xa4419f82d68183 0x7140f6868281a7 0x7b6137850c82cb 0x1382112c29105b5) (w 0x206c3db426f8db2 0xf24176428d8c3a 0x17da139c27306ee 0x1e94210428f8902)))) (q (q (q (w 0x39c1fb42958906 0x1342162c3cd054f 0x5ac0b9867507e2 0xb1e1f8826282e7) (w 0x6aa164c3050f25 0x7f40cc41ab8056 0xb3e09584968333 0xb2a0c1c4b30305)) (q (w 0xc5c10142cb87ba 0xb40cf84590d5e 0x141c1f3863d0862 0x12ac0c487870c86) (w 0xb4623b87fc8407 0x1baa0c8c1910df1 0x19f417442d383f2 0xbfc22c42d58eea))) (q (q (w 0x60e259815d0306 0x1e62043c2ff010d 0x13320c1c1830156 0x97426742d9835e) (w 0x39c1fc425d89fa 0x97612e83f885b7 0x58a0dfc29d037d 0x1adc0e9416382fa)) (q (w 0x141417b87da82fb 0x1df41d542e989d6 0xbbe06085b885db 0x16920f5c1eb0b3d) (w 0xb4622e82d10d42 0xbce1d587d10749 0x189c0a3878b09c1 0xd4a0a3c45d0c46))))) (q (q (q (q (w 0xb7616f82dd0632 0xe041c1817b05d9 0x6e00d821882f7 0x6f60de811f0285) (w 0x21e0138029010d 0x5640a7813b0019 0xc4c011413b8c2e 0x10b40d28428829f)) (q (w 0xbb636585d485bf 0x10ac09380fd0e59 0xa400e83a2824f 0xacc2fe401d8056) (w 0xbb617685ea8567 0x16ba062c0a90189 0x11bc22942f98ce6 0x58c10d430582ae))) (q (q (w 0x94409f4163804e 0x341548428861f 0x12dc09342a9896e 0x1bfa093c02d0d62) (w 0x2c01682b9096e 0x2a412981628573 0x174438585c482c7 0xc5e17f832c862b)) (q (w 0x204218cc3e10c81 0x12d40f6431b84aa 0xbcc00f80ee83db 0x16ba00fc0210606) (w 0xacc01640ef8d12 0x48609082de8567 0xb40ac86b10425 0x8541d081b882b3)))) (q (q (q (w 0x564128801b0156 0x1f3a0acc3e107c6 0x8d42fd41b981ce 0x13340b5881885bf) (w 0x53a181c4770c16 0xc241fa40b98172 0x10dc3ea414f861a 0x4ee09d879e861b)) (q (w 0xbca189c2510625 0x6f2193c33104f2 0x492195c1f90026 0x10cc032412584aa) (w 0xcbe129850c80cb 0x2e2193c3270755 0x139c00d40b98a0a 0x6e05c831d0742))) (q (q (w 0x2e6306839f02c1 0x5862dc82f90b6d 0x6e05c84e30035 0x9f41df83f5067e) (w 0x94428483dd0fbe 0xb340ac40b9896e 0x9f412884e70036 0x19e412884b70a12)) (q (w 0x1f61b3807c8037 0xa4403e87690a05 0xaa4326819d085e 0xf8c1f0801b024e) (w 0xefc1ee8251096e 0x1f621b879c8037 0x58405c801b0b6d 0x11ec393401b8b72))))))) (q (q (q (q (q (q (w 0x12c18d88088173 0x204c1ff86a509c2 0xf741df85b70b62 0xd54391401b8036) (w 0x145402a8512824f 0x1a940d987cf0fc6 0x6fc3b88745053e 0x16c405684210e86)) (q (w 0x16dc07680c10b6a 0x5662dc80ad8db2 0x6e1ee801b077e 0x1b3c08280550e05) (w 0xa0403e85a30f1a 0x19cc33c867d0b92 0x1560c3828b08ba 0x7143c6831b0b41))) (q (q (w 0x19f42708281039a 0x1f41ff86930cf2 0x12dc3a280550242 0x12c3b4829106aa) (w 0x6e41fc407d8d4a 0x4161a482970d12 0x137c0f782df0d7d 0xffc0bc412186c2)) (q (w 0x5e61ee88090b6e 0x73c0bc82550df1 0x4242e8401b8036 0x5e627184528213) (w 0x1da414887cb033a 0x73e00d84b3077e 0x16c2145c3dd0b61 0x6c1ee8787039e)))) (q (q (q (w 0xa2e3b4828a839f 0x73c0d187cb0522 0x1a520e7c01b077e 0x1643c18409038e) (w 0x16f41bb837900ae 0xa5e34385cd0b96 0xa2a154c7690b61 0x4f42d5428b877e)) (q (w 0x16d4166c29f053a 0x61c00d8183052e 0xf742d883bf07ba 0x60c2d6428b8516) (w 0x9f42bb42df8036 0xbc3af800d06de 0xb4c04e431b86aa 0x98c2ca84c9098e))) (q (q (w 0x39c117804f07f2 0x87c132404f8096 0x3ac1db873f0f9e 0x13c2fb86d30d4e) (w 0x13e3a281d1030e 0x2760f486eb0e1d 0xc6c04e804f0b71 0x12c09285b5053e)) (q (w 0x16c414882550d4a 0xa2c1df83dd0552 0x6440e782df0036 0xcb200dc7c70036) (w 0x13a4050404f84f2 0x1542e7409d8602 0xa443528745102a 0x1f2c39881090ed2))))) (q (q (q (q (w 0x12dc1b987690522 0x1f2c03e85c280ab 0x1542e287690522 0x1b1418780270056) (w 0x6c09f82550346 0x24027843080ab 0x1c6c0d8852a80fb 0x1cfc13f40a18b46)) (q (w 0x284385811b0362 0x14e42af85270022 0x14405880250bee 0x461aa81ef00ae) (w 0x1c6c3c8821f0a55 0x442de81f10bee 0xa4415f830d0f5e 0x3421880f10572))) (q (q (w 0x8a420d8187004e 0x12dc0d1835504aa 0x1b42008c02b06e6 0x189429580a182e6) (w 0x97a078c5d10e36 0x4263e7852b043e 0x15141db804706d9 0x59c10241258a5e)) (q (w 0x14520c8c21f04be 0x7140c88165024a 0x14d42a7809901e2 0x7bc058852f0bee) (w 0x2661e483cd06aa 0x17c4078c0b10211 0x17142de85f70e36 0xe44008802f0132)))) (q (q (q (w 0xd5412a8229030e 0x3c2008c3c9079a 0x152017c3550e36 0xc3c03e86c50022) (w 0x6c09f81a3004e 0x48430c4011896e 0x183202ac29d053e 0x122078c13b0626)) (q (w 0xdd418384e10296 0x12623b86b3037e 0x186a084c1bf0279 0xdcc0ac41218952) (w 0x4ee00d850c824b 0x5cc083416584a2 0x1c3435581738d26 0x17c401285570b56))) (q (q (w 0x16d431685b9079a 0x18fa0e7c6d906aa 0x1fc21e82dd05a2 0x86c03683510102) (w 0x16dc0e7854303ce 0x4942da841f0522 0x11d40d281a10c9a 0x9c01586d902ca)) (q (w 0x60c1b98011030e 0x1242d6406d84a2 0x5641e685210afe 0xd5436c862d030e) (w 0x1b41c885b506e6 0x8ac01740498022 0x16e402485b6805f 0xddc16682968093)))))) (q (q (q (q (q (w 0x16aa03fc35506e6 0xdcc2fb8211005e 0xf241e685f11012 0x9ca017c5b500fe) (w 0x71c3e987830502 0x1c6c10887a300ff 0xd541b985bd07fa 0x4f400080988103)) (q (w 0xba000c3c90456 0x6c02484b302a2 0xbe0c3801100da 0x1b7c000805506ed) (w 0x17442e281ef038a 0x12cc0a8802f0bce 0x61c00d83910092 0x46008806d06aa))) (q (q (w 0x17dc08d83430171 0x102c20685170ab6 0x754270805700b2 0x7bc11581c50dbe) (w 0x6c0908010805f 0x17040e2826e8023 0x1561e686f48093 0x6c28584e701e1)) (q (w 0x442d8405784a2 0x16633985c88023 0x5ba036c2f905d9 0x8341ac86770442) (w 0x7bc270867d0412 0x175c1ff8629038a 0x1b42e885eb0b8a 0x18bc0468291055e)))) (q (q (q (w 0x68c03e801f05e6 0x4fc25b822904aa 0x15c013802b0036 0xec17d406d8022) (w 0x16435982910c5e 0xee013802b0b9a 0x1acc14880170cc5 0x2ba02cc7ad002f)) (q (w 0x74c07983430502 0x1fec33c867d0eea 0x7140f787a30d26 0x16400b807d8b82) (w 0x1b64013839108ea 0x2f202cc01b0076 0x145404880e90442 0xda41b3873b0a36))) (q (q (w 0x74c33b80f30502 0x19e433e847b09c2 0x7140f787a30d26 0x5a03ec5c100fa) (w 0x1b9c114807d08ee 0xe4436c803b00b2 0x5e00d8187004e 0x5a004c009009d)) (q (w 0x16dc02b801100da 0x166c0db876c802f 0xaec046838b0322 0xe0c2b3800905e6) (w 0x454025873b0c5e 0x15a4270831503aa 0x166420281c503de 0x179c2e885eb0b8a))))) (q (q (q (q (w 0x1b40c38027002e 0x6c01580570022 0xb8423a87748013 0x5440d2817f065a) (w 0x15c008800904aa 0x16dc01580270036 0x1b2c2d740098b72 0x9c18b800c8023)) (q (w 0x67c04e86ae802f 0x5c259850d0a0e 0xac271815a802f 0x12cc2838017004e) (w 0x6c02b81210012 0x5e25a802c8013 0x6c2868009018a 0x7406d82b28057))) (q (q (w 0xee27283a2803b 0x3408e84310662 0x58200ec507003a 0x1982027c01b0d8a) (w 0x7d202bc009086e 0x139c0c283a301f6 0x3f428384e309ca 0x166156812f0862)) (q (w 0x86417081450891 0x185c05584eb0756 0x40413e805907fe 0x141c22e86930cf2) (w 0x17bc2db86c50386 0x94c02780570012 0x1052027c01b0056 0x16e202bc4630cee)))) (q (q (q (w 0x5c00d86c5009e 0x5e01582530012 0x1332015c637005d 0xbe22e87fb0f7a) (w 0x16dc2d583550055 0x20242d885ad0182 0x17da015c41b0be2 0xbc295847d0eba)) (q (w 0x19dc33e83550162 0x5c015402f8d26 0x13e1e487688057 0x17ac2e281c5024d) (w 0x1b1401585df0ba2 0xcda015c0170036 0x39c13140598246 0x1642cf802f036a))) (q (q (w 0x8a42db85b105f2 0xac00d84b50a1a 0x1b609186c8805f 0xd0c16481490ea9) (w 0x19e43fd87750c46 0x11d42d685b70192 0xbc01682570a1a 0x5c00d80090722)) (q (w 0x1b42ca40178056 0x143425a802d0e1e 0xb402c82f8805f 0xbc12b85b70e1e) (w 0x2400d801703ee 0x6c36285b90056 0x12f4197802c802f 0xbe23b85b48057)))))))) (q (q (q (q (q (q (q (w 0x13340d781cf0159 0x5c01784c108ba 0x17dc29e8172805f 0x6cc22f84cc80b3) (w 0xa842b0855680db 0x1a4c33982810606 0x1acc260850308ba 0x16fc2ed802b063e)) (q (w 0x5c004801b005e 0x1242e6402b8982 0xc0c349402f86aa 0x45c2fb853d08ba) (w 0x1014316860b00aa 0x15f416a404986aa 0x13840e681cb0a36 0x6fc31680490b7a))) (q (q (w 0xd540178477080a 0x15a43558146805f 0x176c0e2822b080a 0xbc2e585bf04ee) (w 0x130400b83910056 0x1e8c38d807e8057 0xd542f286d909c2 0xbe2fb85390ab2)) (q (w 0x1542f283910906 0x154017404986aa 0x8cc0be402f86aa 0xe44024802f022e) (w 0xa7c027402f8bca 0xa242f2802f0093 0x5c01585dd0b86 0x16e407187b68057)))) (q (q (q (w 0x1802015c01b0056 0x162017c2c5075a 0x30435081750fc6 0x12c01786a50c16) (w 0x42c2a181e703d2 0x12f418f83350c16 0x6c3d385b508ea 0xac004824f0982)) (q (w 0xbe2d885b7002e 0x12f4027c0ff0059 0x11f41e6853880b3 0x15fc15182d50ed2) (w 0x145c002851b0ae6 0x19cc0e681cb0502 0x17941aa826f0cf2 0x16418f85cd0722))) (q (q (w 0x1f600d84c10012 0x46203fc4c100b1 0xc1c0a482010252 0x145c002855b0afe) (w 0x72c11681cd0396 0x16b4002c4e1039a 0x101423b860b037e 0xe440e8831f06aa)) (q (w 0x1f4004807f0b6e 0xac00d8017005e 0x1f8c3c5800480fb 0x117434982810d42) (w 0x1b420284c10a06 0x182c02c831f0bba 0x177413b85db0b96 0xe44260802f00fa))))) (q (q (q (q (w 0x74400b80090036 0xa3402c40058056 0x16e2017c01b0012 0x6c00b802f0c3a) (w 0xbca002c0050056 0x2e0b180a90016 0x99c274815708a9 0xb400bc2fd0c02)) (q (w 0x24016402b865e 0x240158506805f 0x902015c01b000a 0x203c006826705d2) (w 0x142c01680870152 0x242f7801b0012 0xae002802b0962 0x183417b80a9074d))) (q (q (w 0x7043158137005a 0x12c400b850680b3 0xb41298058802f 0x14e42ac808080b3) (w 0x1b611582330bee 0x45c20e80010ed1 0x124036870b0212 0x139403d400183de)) (q (w 0x96403ec50700f7 0x4ec00d80090056 0x17ec0e4820680ff 0x1240df86e500da) (w 0x1261aa80550b9a 0xd5402a80010b69 0x9f41b540018092 0x1263f08577075a)))) (q (q (q (w 0x110c1c880010b55 0x1fc255802b08ea 0x6002801b0316 0x13a02ac6f10dd9) (w 0x16d2027c01b0012 0x1b600d800900aa 0x1261aa865f0091 0x30c33582d70b5d)) (q (w 0x79c02f838d0042 0x62c36086e50216 0x12415e802f08ea 0x13c23a800700da) (w 0x2400080550056 0x2437880050036 0x141a000c5b10002 0x12c400d82fd0eca))) (q (q (w 0x4b2000c0050002 0x2c016400581fa 0xe92003c0090036 0xad431880d709ca) (w 0x1edc25e850b005a 0x2400086e70036 0x18bc15781608017 0x12f4003800b003e)) (q (w 0x4373801b0f6e 0xc9c31740078012 0xb400380dd01b2 0x1e00d80010012) (w 0xb4376807b0405 0x6c0048001000e 0x7e32485b48017 0x1b9c23a80218522)))))) (q (q (q (q (q (w 0x16aa015c00b0002 0x165c40485ad0d02 0xac318804b00c2 0x40048059005a) (w 0x16d2003c0070036 0xa440f3810b084a 0xb400380690c5e 0x1b9c23a800b0012)) (q (w 0xb403e80078002 0x7a015c01b0012 0x18bc148802b08ea 0xb4003800b01ba) (w 0x1dca003c0010012 0xa402e838b003a 0xe0431784b50c3a 0x139430b400b856e))) (q (q (w 0x240f6800b00d6 0xadc31783190052 0x774000801b000e 0x1dfc15b84b50c5e) (w 0xea005c0070002 0x58200ec50b066a 0x7e00d80070c3a 0x400f838b02a9)) (q (w 0xe3c0bd401f800e 0x139419a81888057 0xbec3be86170756 0x7c01582ab0c5e) (w 0x1c01480010036 0x964373401f8016 0xa4004801f034e 0x2600380010036)))) (q (q (q (w 0x1c127801d0f4d 0x16d2004c01b0012 0xb842dc85b7014e 0x2c00480430076) (w 0x1c000801b0c3a 0xaac00885b88013 0xbf400b82cb0522 0x400d861d0012)) (q (w 0xd743cb4001800e 0xfd413e8224800f 0xebc1e0869d0daa 0xd5c1aa85d88013) (w 0xfa400083ea8017 0x5e34985b68023 0x171a00dc0df0021 0x13343f1816b0266))) (q (q (w 0x11943f5401d8c4e 0x174c0cc8328803f 0x1d2c000800a8053 0xbe1cc802c8057) (w 0xee172848b0889 0x10e27b819509f5 0x18c19180d50111 0xb2024c0130e6a)) (q (w 0x1dea027c4a50946 0xe3a02ac123086a 0x1661c48383055e 0x13e202ec4070e65) (w 0x16c2035c4950486 0x16ba036c5af0d52 0x1ee2dc85950d7a 0x7203ec2290dc5))))) (q (q (q (q (w 0x92c3cd401d88ce 0x1b6c070802c80ff 0x1472040c5070a12 0x38400840878452) (w 0x23600085ba8113 0x2462d887130796 0x3204cc1b501dd 0xd5c2d9403d807a)) (q (w 0x12c4259802c813b 0x2ae1f284a6814f 0xfe2056c2370b75 0x2ec1fb40af81d2) (w 0xfc04240b18166 0x2162b882a2807f 0x16aa059c3550c71 0xebc15340ad815a))) (q (q (w 0x296052800c8173 0x1142006c09f0019 0x101401d409f8956 0x7600c801c8077) (w 0x1260fc838b0091 0xfda05dc0b706e1 0x13da061c3d10196 0x3161df837f0f9a)) (q (w 0x7a064c23f0e31 0x41424380e70a6a 0xf5c3b4825d07f2 0xb6a065c3490796) (w 0x1fd428f40d987a2 0x7cc0da80eb0ade 0x226199808881b7 0x1fb206ec2910da9)))) (q (q (q (w 0x71439140df87aa 0x10d4091842e81c3 0x3be2f7850a81c7 0x13e2078c483051d) (w 0x3f627980fb815a 0x54a07fc51d0b71 0xa9403c8261068a 0x18d4290857901d6)) (q (w 0x3c27d81b101a2 0x124424787570b5e 0x7ac2cf85b70b1a 0x42dd841b0b56) (w 0x1e62d884750b66 0x19b2068c75701fd 0x1dc1a081ad009a 0x3c28e80eb0ede))) (q (q (w 0x1e422180d10b5e 0x11d4056841b0b2a 0x16c42d581eb01fa 0x167c2d980010b76) (w 0x104c05a801e801f 0x16bc03285b9036a 0x145c21782690526 0xdec2fb85350522)) (q (w 0x42c0c986390492 0x76426e84df0392 0x11d405684bb093e 0x14400085bb01fa) (w 0x16cc00785ab0b2a 0x3e2d581eb0b3e 0xec41d9836302ed 0x1b8408686a701c2))))))) (q (q (q (q (q (q (w 0x80c04085b70b5a 0x12842878643077e 0x16ea026c5950d8a 0x167c02680658fce) (w 0x13600785ab03d6 0x1de00780650b55 0x1ec3f983b301b5 0x165407585b90132)) (q (w 0x42c3e5801680f3 0x5e157813502e2 0x147c38187f30d9d 0xecc04e836c80f7) (w 0x1e400b807b016e 0x8d4119822b0ade 0x6d403b80eb0a3a 0x7ac2cf804d0b72))) (q (q (w 0x3c1c885950b56 0x5c00385b0802f 0x1e00785950b56 0x12c02883890b61) (w 0x108c0ec83bf0522 0x16542b484dd0a7e 0x16ec05685ab0226 0x16ac0f5859f0002)) (q (w 0x16aa007c0070b6a 0x21c2dc40178fd2 0x1a9c1df861b0a1a 0x5c23a859f075e) (w 0x167c00385b50b2a 0x16cc032800f0b66 0x1ed2003c5ab001e 0xf4a007c3c100e2)))) (q (q (q (w 0x5e06f85350c6a 0x1da2026c4370ccd 0x1a7413e83f501a6 0x196201860480a3) (w 0xbaa038c3c70171 0xf0c1fa407784d6 0x100427040798686 0x2063d083f680f7)) (q (w 0x8a006c00d0045 0x55c052809b05ea 0x244036408782be 0x1944005836b0bc6) (w 0x413e8275050e 0x1b4010827a80db 0x11d406b86ed004e 0x29404d847108a2))) (q (q (w 0x21c16182530dd2 0x55c10a809b0046 0x1c22010c2530426 0x1abc38440278376) (w 0x105a036c5090a0e 0xecc29640999032 0x26e1cd839706c6 0x1a2204ec80b0b75)) (q (w 0x167a05cc64f0372 0x76c01e40d1836a 0x14240448450807b 0x34e24285f68113) (w 0x6c00880d50115 0x6040a140118e0a 0x674002401b8282 0x2ac38480ee800b))))) (q (q (q (q (w 0xc40ea408b8db6 0x3561b285fa8157 0x35e27686770c4d 0x36e17183b50725) (w 0xa0420887d309c1 0x1f8c0e381d281c3 0xbc40d5800c81d7 0x5740ab8087005a)) (q (w 0x340538450801b 0x1ba410a82130042 0x8601980aa801b 0x20c01e80a5059d) (w 0x1ab439581e707b2 0x18c39a8389056a 0x3dc0018306807b 0x14ac2c140038232))) (q (q (w 0x21e23e82d88107 0x29617382e30c0d 0x26e04d83b1072d 0x16ca053c0e90371) (w 0x1b404440ab8002 0x11ac287849b0c36 0x18c0fc81e280db 0x6c0cd86e28113)) (q (w 0x27200dc123009a 0x136279838b0122 0x1ecc016824d03c1 0x16cc352804b08d6) (w 0xcac0f4804d019e 0x2442f8870f0872 0x24409c838b0b62 0x242d9404d8716)))) (q (q (q (w 0x16c402685bb0002 0x1c3c00984390716 0x124008828c8013 0x184a026c4390026) (w 0x16cc14883ad0fc2 0x16dc067876900a2 0x2442d880110d1a 0x16ec00984390092)) (q (w 0x1c3c2da8009009a 0x272004c1e90be2 0x1ae40f285f1049a 0x7dc2ca805f03d2) (w 0xfc32b40118be2 0x1ed402583af0d2e 0x7dc2ca801303d2 0xfe00085b30e1e))) (q (q (w 0x16e401f86b50b75 0x16541b980910012 0x17c409185b503ee 0xa6c0d4403f8e1e) (w 0x48c2da803f0b5e 0x24438785f10216 0x1914046403f86e6 0x79433882290016)) (q (w 0x1261b9837d0096 0x42dd807d09f5 0x1c3c2f881e90016 0xde4025865c809b) (w 0x1c3c2f881e9009a 0x24402485b506e6 0x1262f881e906e6 0x1c3c0fb80890b29)))))) (q (q (w 0x5b42dd404d8be2 0x18c1c48709017e 0x14638785f1023e 0x14414882270845) (w 0x18c32e85b50452 0x42c0f481f70b2a 0x1654190870f0be2 0x1c3c2f8804d03ee)) (w 0x9b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2089179),(1,449221575695813872622077860534568731607079),(2,100067035119783),(3,12215189656),(4,1085493967523618873),(5,14631485523),(6,9408902456309299249339),(7,414381199335825429),(8,91270136184889),(11,1751970081216880686),(13,594281345077821267189978964104),(14,4169459613245238468636),(15,213312839983132),(16,279253966913708051),(18,222656339492894),(19,9445881516150388089015),(20,139650460467263),(21,14362329171),(23,8892371085554523357342),(26,51682885197843),(29,486447590541058127),(30,8523395679381139939481),(31,11207893049),(33,8523595823),(36,91265304174649),(38,1761337),(39,132507192058014),(42,1085496718316200105),(43,481939040359612461),(44,1040453574142918806),(46,56630956286002),(50,5503410211),(51,140203236450487),(53,69825901060143),(54,17114734827),(56,745503),(57,98530959567318736293126173),(59,12175328513094859710533),(60,62128581730383),(61,5503475762),(63,1058448729051619482),(64,12396716471273719922720),(65,33852911673072115048087580),(66,14352026299393808851010),(67,62129655603247),(69,1153061708514386107),(71,139653682085999),(72,1753183),(73,28413151371725998324670515),(76,88255385302537264490184743),(77,3468397754108369715226),(79,1148547663124029642),(80,508960640338427949),(82,32342123319906909152313362),(83,508949643947024417),(85,2089050),(86,17047142463),(87,6308888605),(88,6308732957),(89,8523538511),(90,34088618950685),(92,34156139324214446475780124),(93,50582098780189),(96,15704399981),(97,8523579423),(98,8523400182979357761663),(99,6789226069122697846866),(100,6577340493),(101,4685981949313975656476),(103,8523669595),(104,11275214897),(105,14462819373070820950046),(106,255043154217695402737239646238),(107,56629010038829),(108,8523481119),(109,481936843282726989),(110,13355409495),(111,8523571231),(112,1787974136673787941),(113,8892402627246200119465),(117,486422848375021603),(118,131957100691567),(120,1765473183786131486),(125,139650191581294),(135,101553901341690309357699144),(136,56631023476761),(167,6308864069),(186,62129655570479),(188,141303218004138),(198,1243039128766054421),(203,1040449724912951465),(222,72846340749794557503545480),(223,60480052453443),(257,1153061708111864023),(263,12483289198),(267,102266796236910),(275,1884259),(286,6174433300),(287,6577430605),(290,8523309087),(291,571987942693027887),(301,1144036913717887150),(302,572019282465767504),(312,12027736557651680100423),(326,140203907596471),(330,4169428085300074577967),(332,495452590436900937),(344,62129655324713),(355,427886498982330416),(375,16108044397),(386,1085498367852109997),(387,817073675336435017756311044138),(392,9408897951063156121801),(450,1040449724912705686),(502,128658296528990),(519,571987942693027878),(566,8892402629444485013660),(590,132507192090782),(599,1062978720179380399),(619,3800403120837884174366),(631,38387527320874626991898654),(642,13691756731),(649,213859441066002),(650,213310356422684),(651,216058464321554),(653,218257487577106),(655,342307110677479452),(656,224855362748446),(660,1071983718397690025),(661,216059135492124),(663,220457316237342),(664,222656205258780),(665,3186983),(666,213860246470686),(667,2878034374362090684444),(668,217708537167902),(669,3186987),(670,3219749),(671,8523595831),(675,3350805),(677,3186971),(678,745492),(681,3219755),(682,3252517),(684,3219787),(709,69825297080375),(711,7248633924),(713,8523595835),(739,2804103279580172009500),(760,1491001),(763,215509513912350),(764,2877989338365145890834),(765,31132717844420014532444178),(771,2804202360970796040210),(775,6107619408),(778,7248560195),(781,140203907727582),(783,60480320782378),(785,62129789820970),(786,26374594578),(794,1751970081485447198),(797,8523472958),(804,7382818886),(805,69826572509254),(812,130857387474983),(813,140203773452446),(822,33854018603831621241389086),(826,30789345779744),(828,7584178244),(830,876621),(836,62129655324720),(837,1245217),(839,69826169856070),(842,6577381426),(847,6107578441),(848,62129789829161),(851,6308986905),(857,62129588461638),(858,69826572509278),(865,8523726907),(866,140203907670238),(870,131956831412335),(871,62129655382057),(874,6107619398),(876,15705358435),(878,6577414194),(880,32439351566374),(882,7382818854),(889,7248511044),(891,499930348655099951),(896,10773384958046126833704),(903,1376313),(904,986394983572717723),(910,58830784667689),(913,7181320242),(914,58830784970802),(915,62129789599785),(923,98532140231001996215779394),(924,745545),(927,26374545452),(929,7584202829),(930,770077),(932,2877899265272818401300),(936,8523538454),(937,1071983719337238694),(939,1085498367583903945),(940,1917027),(941,17047027771),(942,61028734484559),(944,423388398255300637),(945,62128715956301),(948,6308945990),(954,62129789821002),(960,1342104577746755623),(964,508937546970218532),(986,6107619350),(989,1153061708312830135),(993,30789345812518),(994,56630956449865),(996,91812979384361),(997,1148547113099509926),(999,4169315483214023999516),(1003,132506654728361),(1004,23576045938032805247467550),(1015,1040415),(1016,11216124833512066236456),(1019,7248601156),(1025,1071986469458370723),(1028,12483739699),(1030,2576143350272859847990536810676254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2107561,get4 s2107561 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2107561 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x1342d8803f0091 0x2440f480c68093 0x2c2f885b1007e 0xba000c04d0002) (w 0x2e21b801b037a 0x16d400486b50b71 0x4c00085bb0016 0xfc00880490b5e)) (q (w 0x165402685b10122 0x1c3c2f881e903ee 0x261ab80da8003 0x16ca005c3fd0131) (w 0xbfc2d9401185ee 0x6e1ed85b28027 0x16ca017c2fd0b65 0xeec2d9403f87be))) (q (q (w 0x13605485b28093 0x16ca028c0a30b65 0x1c442d9405f877a 0x1f61d285b280c7) (w 0x72044c3a90b65 0xc2c2674015802a 0x1d64270401d899a 0x10142458298811b)) (q (w 0x334052839a8133 0x52c26f81cd01ca 0x82412f826102ce 0x27611780950416) (w 0x11d407683bf0c35 0x804052844b0736 0x16d43928065039a 0x87c05585b7044e)))) (q (q (q (w 0x26a051c5ad0442 0x8340a580a5078e 0x88405184df06ca 0x2542db809d043e) (w 0x42d6822f0156 0x1acc16086788137 0x16e407682ef0996 0x1a7a04ec5b70b6a)) (q (w 0x13cc287808b0056 0x2aa015c09d0156 0xa32051c5b50f8a 0x352013c50f004e) (w 0x2024370872500ba 0x28c2d880270b56 0x2742d680ab0b6a 0x26c2da85b70132))) (q (q (w 0xe2015c0010056 0xd940e4802100a6 0x4640a68095045e 0x14cc29d85350a26) (w 0x1a8408382e70aa2 0x543ba86230076 0x1b9420a80f302ea 0x89c2dc80ed05de)) (q (w 0x2aa010c5b70b6a 0x7340a6403980e2 0x5a42fb85530a2e 0xec2238269031e) (w 0xee07c858f082a 0x16c43b081bf0c0d 0x20241468027077e 0x16d405581fd039a))))) (q (q (q (q (w 0x183c14f808280a7 0x22c2d880910e8a 0x118423180530b5a 0x1b9432480f90076) (w 0x143c260802b044e 0x2ac39280390042 0xee2da80010b6e 0x130439f80e90101)) (q (w 0x14e23084630a56 0x9c13486d50b61 0x7f40e688090a36 0x3842d540278156) (w 0x3d401385ad0f76 0x1604029858f082a 0x12342fb85350a72 0x1c9401d84750916))) (q (q (w 0x143c01585b7044e 0x16d400080ab0042 0x8605583570072 0x89c27083570155) (w 0x2ac1d78078804f 0xae010806d0b72 0xfdc01cc3b30b8d 0x14d407383c7029e)) (q (w 0x104c07a81070aa2 0x6d40d781b3082a 0x2ac1e383f88077 0x17ec134800a80a7) (w 0x14e43ec85550392 0x1b9432480f900a6 0x119426284c9014e 0x6cc0d781b50076)))) (q (q (q (w 0x16e42da82270156 0x2e013802100da 0x7fc10e800d0b59 0x413182650452) (w 0x36010845b004e 0x88c1f983f10125 0x17dc0788295099e 0x15b407380e909be)) (q (w 0x34074852b0a62 0x89c055846508ce 0x1b42dc80010b6a 0x3600580270042) (w 0x17dc1c9855900ed 0xc2407383f307e2 0xecc05b823c8077 0x99433a81ff0a3e))) (q (q (w 0x1344184803b04c6 0x3420a81750826 0x16d411380ab0016 0x1b42dc80010886) (w 0xac01384df0042 0x361d783928017 0x116c177809f05c2 0x13041e184df0016)) (q (w 0x8fc01c40218156 0x3d40d983250726 0x105426886cf0996 0xf0c26f84dd0042) (w 0x32010c3430156 0x16e403685b705ca 0x137c05583c30042 0x144c0328096801b)))))) (q (q (q (q (q (w 0x11c17385410a96 0x1a9c1c983950e8a 0xcc03886c5077e 0x1b42db854d075e) (w 0x8626f800b0156 0x9e14080710bf1 0x19e401380330479 0x21c26e841501ea)) (q (w 0x16dc2dc80c1075e 0x86010800d0156 0x15e2013c7390155 0x1d1415180470a8e) (w 0x16c40488769001e 0x5e2007c3af0a9a 0x10dc3e58067000a 0x3c1018311055e))) (q (q (w 0xebc1b582810066 0x12ac01385af0a9a 0x2c20d80ab0042 0x16c2002c00d09be) (w 0x12ac188842901ba 0x2c01385af0156 0xc443ac86dc801b 0x9c2d780050156)) (q (w 0x34046400f8016 0x2ac00785b106ba 0x196c32c400d800a 0x3e025806103ae) (w 0x16ac003838b070e 0xefc04882af00ce 0x340008437000a 0x8600580270b5e)))) (q (q (q (w 0x16ac003800f0709 0x10dc00282af00ce 0x9c2d7800d0002 0x2c405e400f8016) (w 0xc401a80e90766 0xa8c2b985170a56 0x1b543da8343068e 0x7c3ae80848057)) (q (w 0xac05786cf0e4e 0x40c03d86d506ba 0x1f2c08587c30f12 0x1b5414887230b6e) (w 0x8400785b106ba 0x10cc21b85b90b3e 0x1401385af001a 0x2c20d80ab0002))) (q (q (w 0x3a40738536800b 0xfc00d802c8017 0x3e1c78380801b 0x92c09581fb03bd) (w 0x9b4347401b8fae 0x15641ff861f060e 0x18ec2fb40218bee 0x9e27c84910fde)) (q (w 0x222015c06300f9 0x44011403180a2 0x34a019c451060a 0x4c2284035890e) (w 0x4c23680628027 0x13424e403980a2 0x4404480398072 0x1f3c00f84cc8077))))) (q (q (q (q (w 0x7428f403f8a6a 0x8e40d78295016a 0x7c14287f6803b 0x7e2fb85350a56) (w 0x11e13187f104c1 0x1d8a026c24709dd 0x1463a28515076e 0xfe2029c2710c29)) (q (w 0x17623284c30016 0x157c380811b081d 0x6cc01a80250a7a 0xd24158868901b2) (w 0x1860f78487090a 0x16ec2d580910a7d 0x2c39f83fa80c7 0x130c06c803500cb))) (q (q (w 0x1a033c46708ca 0xabc29483810716 0x14fc23a83bf0b5e 0x8dc20d80eb00c2) (w 0x2c131400783de 0x1c2338465098a 0x121c242823703de 0x16e403185bb0b56)) (q (w 0x32c0298736800f 0x16c400c83550ed2 0x14d429080510af2 0x121c24284fb0476) (w 0x172029c0910e8a 0x1214048805308ce 0x2d2029c41b090e 0x16bc295819701a2)))) (q (q (q (w 0x1cfc3798283050a 0x6cc16384d080bb 0xf4427a803500ba 0x1d4c3e4859e806b) (w 0x6405c85af032e 0x13ec11d853500a2 0x121423a80350e8a 0x121c2428067090e)) (q (w 0x16ec003800100a6 0xd0c12e40078b72 0x8e401f4019879e 0x24427e87450476) (w 0x662dd80190e86 0x28201ac0070b72 0x10402285370c4a 0x1a2c02c804b00ea))) (q (q (w 0x17dc107803d0b2a 0x1d0c00084f90472 0x1061e883cf077e 0x8ec11c8343007d) (w 0xfe27e825d0e8a 0x16ec3a180fb0082 0x1e01a80070b72 0x1ca01ac5bb0d9a)) (q (w 0x148403285790692 0x5400e801f0bee 0x16d411386e50c96 0xf441e787430d86) (w 0x1d0c00c8373007e 0x1c00080350b72 0xa0c05d40078b76 0x194005834b04c2))))))) (q (q (q (q (q (w 0x19f402b873f0a2a 0x9c1ff84c10b02 0xf441e784910c6a 0x1c00085b709ea) (w 0x1d5c15b800e8017 0x6c034804f005a 0x3e2d6803d00b2 0x1c00586c301f6)) (q (w 0x1e02005c091077e 0xe00180210e3a 0x1b9200ac08f01f5 0x15942bf85b50006) (w 0x8e401285210abe 0x16dc36181d109f2 0xf4400a86d9011e 0xe1e2800b079e))) (q (q (w 0x7ea005c0ad09f5 0x12c14881e101c6 0x562d887510ed2 0x1d4434a803700b5) (w 0xffc0e8806f0b62 0x123c2978549002a 0x10c3f7822908ea 0x5600384fb09ee)) (q (w 0x10c3f780b30cd9 0x130400a85dd09ee 0x56001841b000e 0x3409580c503cd) (w 0x1c27d8229001e 0x2c2c980150006 0x2e00183ed0006 0x241d78739021d)))) (q (q (q (w 0x130400b848f0b02 0x2602184f7000e 0xd5c1d780cf1019 0xc00384c10012) (w 0xe2dd800b01be 0x7142c583d10099 0x262e085cd03de 0x85412d805f0055)) (q (w 0x12bc40180330a0a 0x114400880130072 0xc003846b0932 0x13bc37b85aa8017) (w 0x202400082170fde 0x130420d800b0052 0x2e00380030886 0x200c015805f0065))) (q (q (w 0x13ec23a83bf0026 0x1c056846b09f2 0x135c0e9400d8006 0x241fe84e10b56) (w 0x440487ef0c76 0x1304005800d0052 0x260018443000e 0x2e074822104c1)) (q (w 0xc2004c0090b75 0xb4011802f00be 0x85410c824d02ae 0xea006c07f0a0a) (w 0x11ac01c800d0092 0x16b402a875a801b 0xc00485b5001a 0x4440c6400f800e))))) (q (q (w 0xff43a485150192 0xfbc06b85350a82 0x4c429a8567008e 0x914035800b0c76) (w 0x42d6875b0b26 0x2400684c1001e 0x16b2000c0070006 0x24000800d0462)) (q (w 0x62dd80070006 0x33c1d780c31019 0x110c26083c506ae 0x400380030b76) (w 0xa 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h26 h32 h44 h48 h50 h52 h58 h59 h61 h64 h114 h122 h123 h125 h126 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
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
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3907 u26 26) u90 90)
  have u66 := (R (R Z3908 u26 26) u90 90)
  have u3 := (R (R Z3947 u26 26) u90 90)
  have u67 := (R (R Z3948 u26 26) u90 90)
  have u8 := (R (R Z3983 u26 26) u90 90)
  have u72 := (R (R Z3984 u26 26) u90 90)
  have u42 := (R (R (R Z4052 u26 26) u90 90) u106 106)
  have u60 := (R (R (R Z4060 u26 26) u90 90) u124 124)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2107561 := ⟨⟨⟨⟨⟨(R u1 Z16 1),Z1433,(R u57 (R u50 Z2496 50) 57),(R u1 Z16 1)⟩,⟨Z563,(R u50 (R u42 Z1701 42) 50),Z2812,Z563⟩,⟨Z845,(R Z1900 u69 69),Z3246,Z845⟩,⟨(R u70 Z1095 70),(R (R Z2217 u105 105) u123 123),Z3689,(R u70 Z1095 70)⟩⟩,⟨⟨(R u70 Z279 70),(R u32 Z1484 32),(R (R (R Z2616 u52 52) u59 59) u179 179),(R u70 Z279 70)⟩,⟨Z613,(R Z1768 u3 3),Z2837,Z613⟩,⟨Z931,(R u7 Z1967 7),Z3328,Z931⟩,⟨(R u71 Z1152 71),Z2317,Z4033,(R u71 Z1152 71)⟩⟩,⟨⟨(R u42 Z425 42),Z1547,(R (R Z2699 u114 114) u124 124),(R u42 Z425 42)⟩,⟨(R u70 Z668 70),Z1800,Z2859,(R u70 Z668 70)⟩,⟨Z1001,(R u48 Z2016 48),Z3412,Z1001⟩,⟨(R (R Z1213 u72 72) u96 96),(R u48 Z2383 48),Z4071,(R (R Z1213 u72 72) u96 96)⟩⟩,⟨⟨Z507,(R (R (R u32 Z1610 32) u64 64) u160 160),(R u50 Z2759 50),Z507⟩,⟨(R u71 Z732 71),Z1852,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u71 Z732 71)⟩,⟨(R Z1051 u69 69),(R u57 Z2080 57),Z3517,(R Z1051 u69 69)⟩,⟨(R (R Z1371 u89 89) u123 123),Z2422,Z4131,(R (R Z1371 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1451 u61 61) u157 157),(R u57 Z2503 57),(R u65 Z32 65)⟩,⟨Z577,(R (R Z1742 u66 66) u114 114),Z2817,Z577⟩,⟨Z872,(R u6 Z1918 6),(R (R Z3259 u123 123) u125 125),Z872⟩,⟨(R u7 Z1116 7),(R (R Z2222 u105 105) u123 123),Z3817,(R u7 Z1116 7)⟩⟩,⟨⟨(R u71 Z312 71),Z1534,(R (R Z2641 u113 113) u123 123),(R u71 Z312 71)⟩,⟨Z622,Z1775,Z2841,Z622⟩,⟨Z939,(R u7 Z1977 7),Z3372,Z939⟩,⟨Z1158,(R (R Z2327 u105 105) u125 125),Z4047,Z1158⟩⟩,⟨⟨(R (R (R Z472 u66 66) u90 90) u106 106),Z1553,(R (R Z2725 u61 61) u181 181),(R (R (R Z472 u66 66) u90 90) u106 106)⟩,⟨Z686,Z1828,Z2875,Z686⟩,⟨Z1019,(R u48 Z2028 48),Z3427,Z1019⟩,⟨(R u57 Z1232 57),(R u48 Z2387 48),Z4078,(R u57 Z1232 57)⟩⟩,⟨⟨Z519,(R u1 Z1644 1),(R Z2777 u62 62),Z519⟩,⟨(R u48 (R u32 Z755 32) 48),(R Z1874 u5 5),(R u126 Z3198 126),(R u48 (R u32 Z755 32) 48)⟩,⟨(R u6 Z1063 6),(R u42 Z2126 42),Z3555,(R u6 Z1063 6)⟩,⟨Z1375,(R Z2430 u112 112),Z4157,Z1375⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z1468,(R u50 Z2551 50),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z583,Z1746,Z2821,Z583⟩,⟨Z905,(R u70 Z1935 70),(R (R (R Z3315 u96 96) u112 112) u124 124),Z905⟩,⟨(R u7 Z1127 7),Z2276,Z3866,(R u7 Z1127 7)⟩⟩,⟨⟨(R u1 Z370 1),(R u32 Z1538 32),(R (R Z2646 u113 113) u123 123),(R u1 Z370 1)⟩,⟨(R u6 Z644 6),Z1783,Z2846,(R u6 Z644 6)⟩,⟨Z951,(R u71 Z1997 71),Z3378,Z951⟩,⟨(R u32 Z1174 32),(R u48 Z2331 48),(R (R Z4053 u26 26) u90 90),(R u32 Z1174 32)⟩⟩,⟨⟨Z484,Z1575,(R (R Z2747 u113 113) u125 125),Z484⟩,⟨(R u7 Z704 7),Z1837,(R (R (R Z2885 u52 52) u64 64) u184 184),(R u7 Z704 7)⟩,⟨Z1034,(R (R Z2059 u72 72) u112 112),Z3488,Z1034⟩,⟨Z1322,(R u48 Z2392 48),Z4086,Z1322⟩⟩,⟨⟨Z528,(R u1 Z1656 1),(R u126 Z2787 126),Z528⟩,⟨Z792,Z1881,(R u126 (R Z3208 u125 125) 126),Z792⟩,⟨(R u6 Z1074 6),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3642,(R u6 Z1074 6)⟩,⟨(R u60 Z1384 60),(R u48 Z2444 48),(R u60 Z1384 60),(R u60 Z1384 60)⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z1479 u89 89) u125 125),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),(R u6 Z263 6)⟩,⟨(R Z602 u5 5),Z1752,Z2833,(R Z602 u5 5)⟩,⟨(R Z919 u3 3),(R u70 Z1944 70),Z3320,(R Z919 u3 3)⟩,⟨(R u71 Z1142 71),(R (R Z2301 u61 61) u173 173),Z4018,(R u71 Z1142 71)⟩⟩,⟨⟨(R Z391 u137 137),(R u32 Z1543 32),Z2692,(R Z391 u137 137)⟩,⟨(R u6 Z651 6),(R Z1794 u67 67),Z2853,(R u6 Z651 6)⟩,⟨(R (R Z977 u52 52) u148 148),(R u71 Z2003 71),Z3385,(R (R Z977 u52 52) u148 148)⟩,⟨Z1190,(R u48 (R u42 Z2342 42) 48),(R (R Z4059 u26 26) u90 90),Z1190⟩⟩,⟨⟨Z493,(R Z1581 u96 96),(R (R Z2752 u113 113) u125 125),Z493⟩,⟨(R u71 Z726 71),Z1847,Z2909,(R u71 Z726 71)⟩,⟨Z1041,(R u57 (R u42 Z2072 42) 57),Z3498,Z1041⟩,⟨(R (R Z1347 u59 59) u155 155),Z2401,Z4123,(R (R Z1347 u59 59) u155 155)⟩⟩,⟨⟨(R (R Z553 u44 44) u140 140),(R u65 Z1679 65),Z2808,(R (R Z553 u44 44) u140 140)⟩,⟨(R u1 Z806 1),Z1889,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u1 Z806 1)⟩,⟨(R u70 Z1086 70),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3651,(R u70 Z1086 70)⟩,⟨Z1409,(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z1409,Z1409⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1434,(R u57 (R u50 Z2497 50) 57),(R u1 Z17 1)⟩,⟨Z569,(R u50 (R u42 Z1707 42) 50),Z2813,Z569⟩,⟨(R u50 Z849 50),(R Z1901 u69 69),Z3247,(R u50 Z849 50)⟩,⟨(R u70 Z1103 70),(R (R Z2219 u105 105) u123 123),Z3690,(R u70 Z1103 70)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z1506 u26 26) u62 62),(R (R (R Z2618 u52 52) u59 59) u179 179),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z616,(R Z1769 u3 3),Z2838,Z616⟩,⟨Z933,(R u7 Z1968 7),Z3351,Z933⟩,⟨(R u71 Z1153 71),(R (R Z2323 u105 105) u125 125),Z4034,(R u71 Z1153 71)⟩⟩,⟨⟨(R u42 Z428 42),Z1549,Z2700,(R u42 Z428 42)⟩,⟨(R u70 Z670 70),(R (R (R Z1820 u44 44) u52 52) u164 164),Z2862,(R u70 Z670 70)⟩,⟨Z1002,(R u48 Z2019 48),Z3415,Z1002⟩,⟨(R (R Z1214 u72 72) u96 96),(R u48 Z2384 48),Z4072,(R (R Z1214 u72 72) u96 96)⟩⟩,⟨⟨Z510,(R (R (R u32 Z1612 32) u64 64) u160 160),(R u50 Z2760 50),Z510⟩,⟨Z739,Z1860,(R u126 (R u122 Z3195 122) 126),Z739⟩,⟨(R Z1053 u69 69),(R u57 Z2081 57),Z3519,(R Z1053 u69 69)⟩,⟨(R (R Z1372 u89 89) u123 123),Z2424,Z4134,(R (R Z1372 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1452 u61 61) u157 157),(R u57 Z2505 57),(R u65 Z33 65)⟩,⟨Z578,(R (R (R Z1743 u66 66) u106 106) u114 114),Z2818,Z578⟩,⟨Z898,(R u6 Z1921 6),(R (R Z3260 u123 123) u125 125),Z898⟩,⟨(R u7 Z1118 7),Z2258,Z3823,(R u7 Z1118 7)⟩⟩,⟨⟨(R u71 Z313 71),(R u32 Z1535 32),(R (R Z2642 u113 113) u123 123),(R u71 Z313 71)⟩,⟨Z625,Z1777,Z2843,Z625⟩,⟨Z942,(R u7 Z1978 7),Z3373,Z942⟩,⟨Z1163,(R (R Z2328 u105 105) u125 125),(R (R Z4048 u26 26) u90 90),Z1163⟩⟩,⟨⟨Z474,Z1571,(R (R Z2726 u61 61) u181 181),Z474⟩,⟨(R u7 Z694 7),Z1830,(R (R (R Z2880 u52 52) u64 64) u184 184),(R u7 Z694 7)⟩,⟨Z1022,(R Z2034 u8 8),Z3441,Z1022⟩,⟨(R u57 Z1234 57),(R u48 Z2388 48),Z4080,(R u57 Z1234 57)⟩⟩,⟨⟨(R Z521 u67 67),(R u1 Z1647 1),(R u126 Z2781 126),(R Z521 u67 67)⟩,⟨(R u48 (R u32 Z758 32) 48),(R Z1875 u5 5),(R u126 Z3200 126),(R u48 (R u32 Z758 32) 48)⟩,⟨(R u6 Z1069 6),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3602,(R u6 Z1069 6)⟩,⟨(R u32 Z1380 32),(R Z2433 u112 112),Z4158,(R u32 Z1380 32)⟩⟩⟩,⟨⟨⟨Z187,(R (R Z1476 u89 89) u125 125),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z187⟩,⟨Z590,Z1748,Z2823,Z590⟩,⟨Z907,(R u70 Z1938 70),Z3317,Z907⟩,⟨(R u7 Z1129 7),(R (R Z2297 u61 61) u173 173),Z3868,(R u7 Z1129 7)⟩⟩,⟨⟨(R u1 Z376 1),(R u32 Z1539 32),Z2679,(R u1 Z376 1)⟩,⟨(R u6 Z647 6),Z1784,Z2847,(R u6 Z647 6)⟩,⟨Z952,(R u71 Z1999 71),Z3380,Z952⟩,⟨(R u32 Z1178 32),(R u48 Z2333 48),(R (R Z4054 u26 26) u90 90),(R u32 Z1178 32)⟩⟩,⟨⟨Z486,Z1576,(R (R Z2748 u113 113) u125 125),Z486⟩,⟨(R u7 Z706 7),Z1839,Z2890,(R u7 Z706 7)⟩,⟨Z1035,(R (R Z2061 u72 72) u112 112),Z3489,Z1035⟩,⟨(R (R Z1344 u59 59) u155 155),Z2396,Z4089,(R (R Z1344 u59 59) u155 155)⟩⟩,⟨⟨Z538,(R Z1661 u161 161),(R u126 Z2788 126),Z538⟩,⟨(R u1 Z795 1),Z1883,Z3211,(R u1 Z795 1)⟩,⟨(R u6 Z1076 6),Z2170,Z3644,(R u6 Z1076 6)⟩,⟨(R u32 Z1392 32),(R u48 Z2450 48),(R u32 Z1392 32),(R u32 Z1392 32)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z1480 u89 89) u125 125),Z2594,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z609,Z1754,Z2834,Z609⟩,⟨(R Z921 u3 3),(R u70 Z1949 70),Z3321,(R Z921 u3 3)⟩,⟨(R u71 Z1144 71),(R (R Z2302 u61 61) u173 173),Z4028,(R u71 Z1144 71)⟩⟩,⟨⟨(R u65 Z405 65),(R u32 Z1544 32),(R (R Z2694 u114 114) u124 124),(R u65 Z405 65)⟩,⟨(R u6 Z653 6),(R Z1795 u67 67),Z2854,(R u6 Z653 6)⟩,⟨Z981,(R u71 Z2004 71),Z3386,Z981⟩,⟨Z1193,(R u126 Z2363 126),(R (R Z4062 u26 26) u90 90),Z1193⟩⟩,⟨⟨(R Z495 u3 3),(R Z1585 u96 96),Z2753,(R Z495 u3 3)⟩,⟨(R u71 Z727 71),Z1848,(R u57 Z2926 57),(R u71 Z727 71)⟩,⟨Z1043,(R u57 (R u42 Z2074 42) 57),Z3500,Z1043⟩,⟨Z1356,Z2419,Z4126,Z1356⟩⟩,⟨⟨Z558,(R (R Z1687 u105 105) u113 113),Z2809,Z558⟩,⟨(R u65 Z824 65),Z1890,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u65 Z824 65)⟩,⟨(R u70 Z1089 70),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3663,(R u70 Z1089 70)⟩,⟨(R (R (R Z1427 u90 90) u96 96) u124 124),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),(R (R (R Z1427 u90 90) u96 96) u124 124),(R (R (R Z1427 u90 90) u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z1449 u157 157),(R u57 Z2499 57),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z574,(R u50 (R u42 Z1710 42) 50),Z2814,Z574⟩,⟨(R u50 Z858 50),(R u6 Z1912 6),Z3257,(R u50 Z858 50)⟩,⟨Z1105,(R (R Z2220 u105 105) u123 123),Z3696,Z1105⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u126 Z1516 126),(R (R (R Z2619 u52 52) u59 59) u179 179),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z618,(R Z1772 u3 3),Z2839,Z618⟩,⟨Z935,(R u7 Z1974 7),Z3352,Z935⟩,⟨(R u71 Z1155 71),(R (R Z2325 u105 105) u125 125),Z4036,(R u71 Z1155 71)⟩⟩,⟨⟨(R u42 Z434 42),Z1550,(R (R Z2721 u61 61) u181 181),(R u42 Z434 42)⟩,⟨(R u70 Z679 70),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2863,(R u70 Z679 70)⟩,⟨Z1004,(R u48 Z2022 48),Z3417,Z1004⟩,⟨(R u57 Z1229 57),(R u48 Z2385 48),Z4073,(R u57 Z1229 57)⟩⟩,⟨⟨Z513,(R (R (R u32 Z1613 32) u64 64) u160 160),(R u50 Z2765 50),Z513⟩,⟨(R u32 Z742 32),Z1866,(R u126 (R u122 Z3196 122) 126),(R u32 Z742 32)⟩,⟨Z1057,(R u57 Z2083 57),Z3524,Z1057⟩,⟨(R Z1373 u123 123),Z2425,Z4153,(R Z1373 u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z1454 u61 61) u157 157),(R u57 Z2506 57),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z580,(R (R (R Z1744 u66 66) u106 106) u114 114),Z2819,Z580⟩,⟨Z900,(R u6 Z1923 6),(R (R Z3263 u123 123) u125 125),Z900⟩,⟨(R u7 Z1120 7),(R (R (R Z2272 u106 106) u112 112) u124 124),Z3824,(R u7 Z1120 7)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u32 Z1536 32),(R (R Z2644 u113 113) u123 123),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R Z627 u69 69),Z1778,Z2844,(R Z627 u69 69)⟩,⟨(R Z945 u67 67),(R u71 Z1988 71),Z3375,(R Z945 u67 67)⟩,⟨(R u32 Z1168 32),Z2329,(R (R Z4049 u26 26) u90 90),(R u32 Z1168 32)⟩⟩,⟨⟨Z480,Z1572,Z2729,Z480⟩,⟨(R u7 Z695 7),Z1831,(R (R (R Z2881 u52 52) u64 64) u184 184),(R u7 Z695 7)⟩,⟨(R Z1025 u5 5),Z2038,Z3445,(R Z1025 u5 5)⟩,⟨(R u57 Z1235 57),(R u48 Z2389 48),Z4084,(R u57 Z1235 57)⟩⟩,⟨⟨(R Z522 u67 67),(R u1 Z1653 1),Z2782,(R Z522 u67 67)⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R Z1876 u5 5),(R u126 (R u122 Z3201 122) 126),(R (R (R Z789 u72 72) u96 96) u112 112)⟩,⟨(R u6 Z1071 6),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3603,(R u6 Z1071 6)⟩,⟨(R u32 Z1381 32),(R u48 Z2437 48),Z4161,(R u32 Z1381 32)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z1477 u89 89) u125 125),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),(R u6 Z261 6)⟩,⟨Z596,Z1749,Z2824,Z596⟩,⟨Z913,(R u70 Z1940 70),Z3318,Z913⟩,⟨(R u7 Z1130 7),(R (R Z2299 u61 61) u173 173),(R (R Z4016 u26 26) u90 90),(R u7 Z1130 7)⟩⟩,⟨⟨(R u1 Z379 1),(R u32 Z1540 32),Z2680,(R u1 Z379 1)⟩,⟨(R u6 Z648 6),Z1786,Z2849,(R u6 Z648 6)⟩,⟨(R (R Z973 u52 52) u148 148),(R u71 Z2000 71),Z3382,(R (R Z973 u52 52) u148 148)⟩,⟨(R u32 Z1181 32),(R u42 Z2334 42),(R (R Z4057 u26 26) u90 90),(R u32 Z1181 32)⟩⟩,⟨⟨Z487,Z1578,(R Z2750 u125 125),Z487⟩,⟨(R u71 Z721 71),Z1841,Z2904,(R u71 Z721 71)⟩,⟨Z1037,(R u57 (R u42 Z2067 42) 57),Z3491,Z1037⟩,⟨(R (R Z1345 u59 59) u155 155),Z2398,Z4108,(R (R Z1345 u59 59) u155 155)⟩⟩,⟨⟨(R (R Z550 u44 44) u140 140),(R u65 Z1670 65),Z2806,(R (R Z550 u44 44) u140 140)⟩,⟨(R u1 Z800 1),Z1884,Z3231,(R u1 Z800 1)⟩,⟨(R u6 Z1077 6),Z2181,Z3645,(R u6 Z1077 6)⟩,⟨(R u60 (R u32 Z1393 32) 60),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),(R u60 (R u32 Z1393 32) 60),(R u60 (R u32 Z1393 32) 60)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1481,Z2613,(R u70 Z277 70)⟩,⟨Z610,Z1760,Z2835,Z610⟩,⟨Z928,Z1952,Z3323,Z928⟩,⟨(R u71 Z1148 71),Z2304,Z4031,(R u71 Z1148 71)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1545,(R (R Z2695 u114 114) u124 124),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z656 u142 142),(R Z1798 u67 67),Z2855,(R Z656 u142 142)⟩,⟨Z984,Z2005,Z3388,Z984⟩,⟨Z1196,(R u126 Z2365 126),Z4063,Z1196⟩⟩,⟨⟨Z504,(R u32 Z1595 32),(R u50 Z2754 50),Z504⟩,⟨(R u71 Z729 71),Z1849,(R u57 Z2927 57),(R u71 Z729 71)⟩,⟨Z1045,(R u57 Z2076 57),Z3501,Z1045⟩,⟨Z1365,Z2420,Z4127,Z1365⟩⟩,⟨⟨Z560,Z1693,Z2810,Z560⟩,⟨(R u65 Z830 65),Z1892,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u65 Z830 65)⟩,⟨(R u70 Z1091 70),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3665,(R u70 Z1091 70)⟩,⟨Z1428,(R u57 (R u50 Z2490 50) 57),Z1428,Z1428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z1450 u61 61) u157 157),(R u57 Z2502 57),(R u65 Z31 65)⟩,⟨Z575,Z1720,Z2815,Z575⟩,⟨(R (R Z866 u2 2) u26 26),(R u6 Z1915 6),(R (R Z3258 u123 123) u125 125),(R (R Z866 u2 2) u26 26)⟩,⟨Z1110,(R Z2221 u123 123),Z3756,Z1110⟩⟩,⟨⟨(R u71 Z311 71),(R u126 Z1517 126),Z2639,(R u71 Z311 71)⟩,⟨Z619,Z1773,Z2840,Z619⟩,⟨Z937,(R u7 Z1976 7),Z3353,Z937⟩,⟨(R u71 Z1156 71),(R Z2326 u125 125),Z4042,(R u71 Z1156 71)⟩⟩,⟨⟨(R (R Z442 u2 2) u26 26),Z1552,(R (R Z2722 u61 61) u181 181),(R (R Z442 u2 2) u26 26)⟩,⟨Z682,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2869,Z682⟩,⟨Z1013,(R u48 Z2025 48),Z3420,Z1013⟩,⟨(R u57 Z1231 57),(R u48 Z2386 48),Z4076,(R u57 Z1231 57)⟩⟩,⟨⟨Z516,Z1640,(R u50 Z2766 50),Z516⟩,⟨(R u48 (R u32 Z749 32) 48),Z1869,(R u126 (R u122 Z3197 122) 126),(R u48 (R u32 Z749 32) 48)⟩,⟨(R u6 Z1060 6),(R u42 Z2122 42),Z3545,(R u6 Z1060 6)⟩,⟨(R (R Z1374 u89 89) u123 123),Z2427,Z4154,(R (R Z1374 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨Z161,Z1462,(R u50 Z2547 50),Z161⟩,⟨Z581,(R (R (R Z1745 u66 66) u106 106) u114 114),Z2820,Z581⟩,⟨Z902,(R u6 Z1925 6),(R u126 Z3292 126),Z902⟩,⟨(R u7 Z1122 7),(R (R (R Z2275 u106 106) u112 112) u124 124),Z3854,(R u7 Z1122 7)⟩⟩,⟨⟨Z368,(R u32 Z1537 32),(R Z2645 u123 123),Z368⟩,⟨Z633,Z1780,Z2845,Z633⟩,⟨(R Z947 u67 67),(R u71 Z1993 71),Z3376,(R Z947 u67 67)⟩,⟨(R u32 Z1172 32),(R u48 (R u42 Z2330 42) 48),(R (R Z4051 u26 26) u90 90),(R u32 Z1172 32)⟩⟩,⟨⟨Z481,Z1573,Z2742,Z481⟩,⟨(R u7 Z700 7),Z1833,(R (R (R Z2884 u52 52) u64 64) u184 184),(R u7 Z700 7)⟩,⟨Z1032,Z2049,Z3446,Z1032⟩,⟨(R Z1237 u26 26),(R u48 Z2390 48),Z4085,(R Z1237 u26 26)⟩⟩,⟨⟨Z527,(R u1 Z1655 1),Z2783,Z527⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),Z1880,(R u126 (R u122 Z3203 122) 126),(R (R (R Z790 u72 72) u96 96) u112 112)⟩,⟨(R u6 Z1073 6),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3613,(R u6 Z1073 6)⟩,⟨(R u60 (R u32 Z1382 32) 60),(R u48 Z2439 48),Z4164,(R u60 (R u32 Z1382 32) 60)⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z1478 u125 125),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),(R u6 Z262 6)⟩,⟨(R Z601 u5 5),Z1751,Z2829,(R Z601 u5 5)⟩,⟨Z916,(R u70 Z1941 70),Z3319,Z916⟩,⟨(R u71 Z1139 71),(R (R Z2300 u61 61) u173 173),Z4017,(R u71 Z1139 71)⟩⟩,⟨⟨(R u1 Z382 1),(R u32 Z1541 32),Z2683,(R u1 Z382 1)⟩,⟨(R u6 Z650 6),Z1789,Z2850,(R u6 Z650 6)⟩,⟨(R (R Z976 u52 52) u148 148),(R u71 Z2002 71),Z3384,(R (R Z976 u52 52) u148 148)⟩,⟨(R Z1186 u8 8),(R u48 (R u42 Z2340 42) 48),(R (R Z4058 u26 26) u90 90),(R Z1186 u8 8)⟩⟩,⟨⟨Z490,Z1579,(R (R Z2751 u113 113) u125 125),Z490⟩,⟨(R u71 Z723 71),Z1846,Z2908,(R u71 Z723 71)⟩,⟨Z1039,(R u57 (R u42 Z2070 42) 57),Z3495,Z1039⟩,⟨(R (R Z1346 u59 59) u155 155),Z2399,Z4109,(R (R Z1346 u59 59) u155 155)⟩⟩,⟨⟨(R (R Z552 u44 44) u140 140),(R u65 Z1673 65),Z2807,(R (R Z552 u44 44) u140 140)⟩,⟨(R u1 Z804 1),Z1886,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u1 Z804 1)⟩,⟨(R Z1079 u150 150),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3649,(R Z1079 u150 150)⟩,⟨(R u60 (R u32 Z1394 32) 60),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),(R u60 (R u32 Z1394 32) 60),(R u60 (R u32 Z1394 32) 60)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u32 Z1483 32),(R (R (R Z2615 u52 52) u59 59) u179 179),(R u70 Z278 70)⟩,⟨Z612,Z1763,Z2836,Z612⟩,⟨Z929,Z1958,Z3327,Z929⟩,⟨(R u71 Z1150 71),Z2306,(R (R Z4032 u26 26) u90 90),(R u71 Z1150 71)⟩⟩,⟨⟨Z421,Z1546,(R (R Z2697 u114 114) u124 124),Z421⟩,⟨(R u70 Z667 70),Z1799,Z2857,(R u70 Z667 70)⟩,⟨Z998,Z2011,Z3390,Z998⟩,⟨(R (R Z1210 u72 72) u96 96),Z2382,Z4067,(R (R Z1210 u72 72) u96 96)⟩⟩,⟨⟨Z506,(R (R (R u32 Z1609 32) u64 64) u160 160),Z2757,Z506⟩,⟨(R u71 Z730 71),Z1850,(R u57 Z2928 57),(R u71 Z730 71)⟩,⟨Z1048,(R u57 Z2078 57),Z3505,Z1048⟩,⟨(R (R Z1370 u89 89) u123 123),Z2421,Z4128,(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨Z561,(R u42 Z1698 42),Z2811,Z561⟩,⟨(R (R Z840 u89 89) u113 113),Z1895,Z3245,(R (R Z840 u89 89) u113 113)⟩,⟨(R u70 Z1093 70),Z2214,Z3670,(R u70 Z1093 70)⟩,⟨Z1429,(R u57 (R u50 Z2493 50) 57),Z1429,Z1429⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
