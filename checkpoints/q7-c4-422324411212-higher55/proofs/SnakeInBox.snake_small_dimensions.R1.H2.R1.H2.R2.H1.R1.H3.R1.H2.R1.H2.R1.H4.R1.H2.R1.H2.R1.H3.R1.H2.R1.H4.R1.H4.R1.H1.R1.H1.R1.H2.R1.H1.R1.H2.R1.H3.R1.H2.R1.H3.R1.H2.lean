import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s2473701 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 16643981319) (lf 286725) (lf 286725)) (lf 96218610196643) (lf 15503777987) (lf 59930565173323)) (node (node (lf 9961593105864873607174) (lf 131953475846196) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15906349229) (lf 7449731147) (lf 132507192074449)) (node (lf 100615985504407) (lf 12148048020) (lf 1794139) (lf 3244303)) (node (lf 12819112095) (lf 106115691405487) (lf 123710025113761) (lf 3252619))) (node (node (node (lf 1089541) (lf 14227767313) (lf 1089541) (lf 1089541)) (lf 252227970163589156) (lf 128107132035269) (lf 7315742797)) (node (node (lf 1319057) (lf 123157785346106) (lf 1319057) (lf 1319057)) (lf 12819226795) (lf 62128917192783) (lf 811091)) (node (lf 88520954929289) (lf 104465886920854) (lf 6510321755) (lf 3277089)) (node (lf 123705863954585) (lf 141300197728417) (lf 6913024067) (lf 12482723845))) (node (node (node (lf 1630343) (lf 100065759117336) (lf 1630343) (lf 1630343)) (lf 10994520702001000833058) (lf 129206375243971) (lf 7584211051)) (node (node (lf 84672462880915) (lf 126457259802696) (lf 84672462880915) (lf 84672462880915)) (lf 132503030833321) (lf 8265082710607389065360) (lf 884796)) (node (lf 120407194820755) (lf 279256166205636650) (lf 121510733455517) (lf 3195197)) (node (lf 3615787041520735256611) (lf 13624713411) (lf 60480052543558) (lf 16107044869))) (node (node (node (lf 9887797121271134814212) (lf 116559507521576) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4094009387) (lf 14027432139) (lf 131407411994831)) (node (node (lf 99516339626131) (lf 128657893703776) (lf 99516339626131) (lf 99516339626131)) (lf 31339638579237) (lf 50583239802900) (lf 3187075)) (node (lf 12684894365) (lf 106115557187757) (lf 15101321423) (lf 3342667)) (node (lf 99517413499043) (lf 918844288368394372) (lf 132506789404841) (lf 12483354682)))) (node (node (node (node (lf 548899) (lf 11274616849) (lf 548899) (lf 548899)) (lf 127005338443943) (lf 44535120453701) (lf 495455339820105770)) (node (node (lf 1302663) (lf 109963377180726) (lf 1302663) (lf 1302663)) (lf 4228259887) (lf 14027448523) (lf 132507057856721)) (node (lf 10671546515) (lf 34638441930791) (lf 52232909905947) (lf 3195157)) (node (lf 14966579355) (lf 105015911309487) (lf 141302345474209) (lf 1089543))) (node (node (node (lf 565253) (lf 15033171985) (lf 565253) (lf 565253)) (lf 128104447402149) (lf 936859236700815496) (lf 7584194605)) (node (node (lf 1543675923) (lf 136351925076026) (lf 1543675923) (lf 1543675923)) (lf 16040583343) (lf 62128917192777) (lf 2039929)) (node (lf 87971199107220) (lf 31339772715033) (lf 53332555767885) (lf 3211559)) (node (lf 123708011454621) (lf 9445602264933595480224) (lf 7315677253) (lf 13422362629))) (node (node (node (lf 79791760533807327459983364) (lf 116558433779736) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 102816082665643) (lf 1053962173398221003) (lf 7449960551)) (node (node (lf 46731190509587) (lf 119860995244116) (lf 46731190509587) (lf 46731190509587)) (lf 8855301943827363070096) (lf 6107603027) (lf 901214)) (node (lf 1286173) (lf 279255615845777434) (lf 995415378645057692) (lf 3277119)) (node (lf 93469629776035) (lf 46734143692867) (lf 131407277777095) (lf 139271))) (node (node (node (lf 1679493) (lf 128654135607336) (lf 1679493) (lf 1679493)) (lf 7315267629) (lf 14027432133) (lf 1080995317913600174)) (node (node (lf 117110136316053) (lf 131956831289446) (lf 117110136316053) (lf 117110136316053)) (lf 29140480991253) (lf 121510330671253) (lf 3350935)) (node (lf 14832607389) (lf 106115557138605) (lf 1008928926708908190) (lf 3342673)) (node (lf 810742502202318980) (lf 1630279) (lf 136905372803273) (lf 13422878792)))) (node (node (node (node (lf 1597573) (lf 12214255633) (lf 1597573) (lf 1597573)) (lf 127005875298467) (lf 360328107062231048) (lf 131407411765419)) (node (node (lf 1695919) (lf 126456051843126) (lf 1695919) (lf 1695919)) (lf 4228243495) (lf 13893198023) (lf 141303419314353)) (node (lf 1253401) (lf 252231819058266134) (lf 414381199000682522) (lf 3227927)) (node (lf 8191210140627843104918) (lf 864796144299262110) (lf 9445746397716005126304) (lf 10200743941))) (node (node (node (lf 1613957) (lf 15704342545) (lf 1613957) (lf 1613957)) (lf 792726454291169416) (lf 1044949476249731208) (lf 892973)) (node (node (lf 1812127763) (lf 15033958496) (lf 1812127763) (lf 1812127763)) (lf 11215841098488869093392) (lf 114912858317001) (lf 2040040)) (node (lf 50031738724379) (lf 66524279119913) (lf 6510321693) (lf 3195179)) (node (lf 8265006124671624773776) (lf 4765294659) (lf 7248560196) (lf 14630469637))) (node (node (node (lf 7379382255801213173892) (lf 128653061865496) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 102816082649251) (lf 6241755211) (lf 7449927759)) (node (node (lf 46732801155093) (lf 131955623329876) (lf 46732801155093) (lf 46732801155093)) (lf 3557187603) (lf 6107586579) (lf 141303956250817)) (node (lf 4093911069) (lf 33539064504349) (lf 6510338127) (lf 3227973)) (node (lf 3557072931) (lf 5167980613) (lf 130857454854342) (lf 10201653272))) (node (node (node (lf 918828892453732484) (lf 102266661453876) (lf 918828892453732484) (lf 918828892453732484)) (lf 11879686315) (lf 15906480325) (lf 62129789829200)) (node (node (lf 1237015) (lf 136355548954736) (lf 1237015) (lf 1237015)) (lf 270246767524986916) (lf 14295793812) (lf 3178765)) (node (lf 2080595991) (lf 1564735) (lf 53332622934096) (lf 3195229)) (node (lf 30239724216359) (lf 12027736546106338197510) (lf 1117024664621465800) (lf 14630838362)))) (node (node (node (node (lf 1335443) (lf 1572881) (lf 1335443) (lf 1335443)) (lf 8486322021408760414342) (lf 43985364615176) (lf 7584194667)) (node (node (lf 270353) (lf 12886425658) (lf 270353) (lf 270353)) (lf 11879702695) (lf 16040714439) (lf 8892402629997261095088)) (node (lf 252219172996694024) (lf 12752183462) (lf 14967070875) (lf 3244315)) (node (lf 10625473221738958618640) (lf 141300197744829) (lf 876643) (lf 12080021509))) (node (node (node (lf 581639) (lf 16643981329) (lf 581639) (lf 581639)) (lf 1044931881915957384) (lf 113813212455107) (lf 131957302050988)) (node (node (lf 3025491222364862709779) (lf 16644571256) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 106114751783081) (lf 123709085556937) (lf 1794235)) (node (lf 10404368998033204142098) (lf 1531963) (lf 123709890978005) (lf 3211569)) (node (lf 3422855203) (lf 5570617411) (lf 7248314404) (lf 15435874309))) (node (node (node (lf 630801) (lf 100066832859176) (lf 630801) (lf 630801)) (lf 837765199746654370) (lf 7315529805) (lf 132507192090831)) (node (node (lf 83418980840616371454885892) (lf 128657491050586) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3959840803) (lf 51132995624981) (lf 141303889133760)) (node (lf 6241624093) (lf 4094074925) (lf 12913153249393756454942) (lf 3260743)) (node (lf 3557138469) (lf 112713432342723) (lf 1071984270166769830) (lf 12080701492))) (node (node (node (lf 253959) (lf 119858847760436) (lf 253959) (lf 253959)) (lf 12685025453) (lf 5436465223) (lf 62129655382064)) (node (lf 10256632915856606773254) (lf 103915996881045) (lf 1818774) (lf 3293453)) (node (lf 6375596055) (lf 4228309039) (lf 53332488618016) (lf 3211631)) (node (lf 56628540203047) (lf 13893181639) (lf 1117024664621220008) (lf 15704342535))))) (node (node (node (node (node (lf 155655) (lf 16644104312) (lf 155655) (lf 155655)) (lf 100616656707747) (lf 15503843527) (lf 59930565173291)) (node (node (lf 1302673) (lf 136351522422836) (lf 1302673) (lf 1302673)) (lf 8707709976289488486564) (lf 6375989319) (lf 141303419363505)) (node (lf 10671562903) (lf 103366241058964) (lf 52233044189259) (lf 3260687)) (node (lf 14966595743) (lf 106115691405471) (lf 141302345490593) (lf 3187075))) (node (node (node (lf 73733) (lf 14228267092) (lf 73733) (lf 73733)) (lf 252224121671548936) (lf 128106595131529) (lf 7315742765)) (node (node (lf 1450129) (lf 126456320278586) (lf 1450129) (lf 1450129)) (lf 16040452267) (lf 53331750395977) (lf 811059)) (node (lf 88520954912905) (lf 31339772813353) (lf 6241869909) (lf 3178789)) (node (lf 123708011454623) (lf 869299194305052832) (lf 6913024035) (lf 12483338298))) (node (node (node (lf 1122313) (lf 102264782405656) (lf 1122313) (lf 1122313)) (lf 10994736874783114616866) (lf 129206509461699) (lf 7584211047)) (node (node (lf 1220629) (lf 128656283091016) (lf 1220629) (lf 1220629)) (lf 132504104607917) (lf 8855378520966094717072) (lf 753724)) (node (lf 120409073901723) (lf 279256166205636634) (lf 123709890928845) (lf 3277117)) (node (lf 11208532131) (lf 13624729795) (lf 60480052543526) (lf 16107217008))) (node (node (node (lf 1286289) (lf 119858042454056) (lf 1286289) (lf 1286289)) (lf 7315234859) (lf 13758980293) (lf 131407411994799)) (node (node (lf 117110136283283) (lf 131956428636256) (lf 117110136283283) (lf 117110136283283)) (lf 31339638579221) (lf 46734747664404) (lf 3195139)) (node (lf 14832378013) (lf 106115557187741) (lf 15101321375) (lf 3178833)) (node (lf 99517413531813) (lf 954873085387358340) (lf 136904835915977) (lf 1572871)))) (node (node (node (node (lf 9518817198302440767492) (lf 11275477032) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875314855) (lf 44535120453641) (lf 495455339819909162)) (node (node (lf 1433735) (lf 116560447045686) (lf 1433735) (lf 1433735)) (lf 7449485359) (lf 14027448519) (lf 132507057856689)) (node (lf 12282159251) (lf 34638307581975) (lf 423388948615282762) (lf 3227925)) (node (lf 12819095703) (lf 105015911309471) (lf 1153045214564942032) (lf 139269))) (node (node (node (lf 1122437) (lf 15033573472) (lf 1122437) (lf 1122437)) (lf 97318121824393) (lf 8560226109437932765320) (lf 7584194637)) (node (node (lf 1812111379) (lf 13423345736) (lf 1812111379) (lf 1812111379)) (lf 8781505959783715651750) (lf 101553310987325458780586000) (lf 17181909224)) (node (lf 84122707067016) (lf 66524279136297) (lf 6510321749) (lf 3227943)) (node (lf 123708011454617) (lf 1153027620231053472) (lf 7315677221) (lf 13422862408))) (node (node (node (lf 79791760605864921497911300) (lf 119856968712216) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 129204361732267) (lf 1053962173263995074) (lf 61030076833839)) (node (node (lf 46732801122323) (lf 123159530176596) (lf 46732801122323) (lf 46732801122323)) (lf 3691421747) (lf 5704933443) (lf 901182)) (node (lf 4093878299) (lf 855787295844155546) (lf 1008927826794610844) (lf 3350935)) (node (lf 1351717) (lf 4899512387) (lf 131407277777063) (lf 1187847))) (node (node (node (lf 1417373) (lf 131952670539816) (lf 1417373) (lf 1417373)) (lf 4094009381) (lf 14832771277) (lf 1076488969238724782)) (node (node (lf 117110136348821) (lf 136354877866086) (lf 117110136348821) (lf 117110136348821)) (lf 33538930286629) (lf 14765695172) (lf 3178761)) (node (lf 1302559) (lf 106115557138589) (lf 1843297) (lf 3162451)) (node (lf 1368103) (lf 56629748359235) (lf 136905372803241) (lf 14227767303)))) (node (node (node (node (lf 1204359) (lf 12215001142) (lf 1204359) (lf 1204359)) (lf 127005875364007) (lf 360328107062231048) (lf 1071986469458493610)) (node (node (lf 927837191354318982) (lf 128655075131446) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449468967) (lf 14966972619) (lf 132506789224625)) (node (lf 18143619768341) (lf 279253966913847318) (lf 423388398255423514) (lf 3277079)) (node (lf 1318945) (lf 860289795624386718) (lf 1153045214564843680) (lf 10201636888))) (node (node (node (lf 73735) (lf 15704662122) (lf 73735) (lf 73735)) (lf 1044931881915957412) (lf 1663051) (lf 132507057873101)) (node (node (lf 3422740499) (lf 15436611686) (lf 3422740499) (lf 3422740499)) (lf 11216124826914795126800) (lf 132505178595533) (lf 17181909224)) (node (lf 50031738740763) (lf 66524279119897) (lf 6241820749) (lf 3244331)) (node (lf 1335331) (lf 5033730115) (lf 7248560164) (lf 14630821978))) (node (node (node (lf 7379454313395251101828) (lf 131951596797976) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 129204361715875) (lf 7315497035) (lf 7449927727)) (node (node (lf 46732801187861) (lf 136353669906516) (lf 46732801187861) (lf 46732801187861)) (lf 3959873587) (lf 12470404363979179180050) (lf 141303956119745)) (node (lf 6241394717) (lf 4094124085) (lf 6510338079) (lf 3342661)) (node (lf 29140078370853) (lf 5704851525) (lf 130857454854310) (lf 11274616839))) (node (node (node (lf 253969) (lf 12886376500) (lf 253969) (lf 253969)) (lf 11611234469) (lf 15906611405) (lf 62129789829168)) (node (lf 30238247673875) (lf 270246767524986900) (lf 120960574849172) (lf 3195149)) (node (lf 4228112411) (lf 4228341815) (lf 53332622934048) (lf 3277149)) (node (lf 56628003282983) (lf 113812943986883) (lf 1117024664621465768) (lf 15033171975)))) (node (node (node (node (lf 1597587) (lf 1573009) (lf 1597587) (lf 1597587)) (lf 8486322024707295297670) (lf 128106595147973) (lf 893035)) (node (node (lf 401425) (lf 109963645616186) (lf 401425) (lf 401425)) (lf 12819243183) (lf 16040845519) (lf 9445818464107209818288)) (node (lf 252219172996677640) (lf 12752183446) (lf 999920078253801626) (lf 3277083)) (node (lf 10625756950164884652048) (lf 106115691323553) (lf 811075) (lf 12080685108))) (node (node (node (lf 1122439) (lf 16644186232) (lf 1122439) (lf 1122439)) (lf 1044931881915941000) (lf 120410416455883) (lf 130307833036972)) (node (node (lf 10134659219) (lf 116561655005256) (lf 10134659219) (lf 10134659219)) (lf 132503030849705) (lf 132505178579145) (lf 15705260218)) (node (lf 10404369013426501156891) (lf 34638710399019) (lf 123709890977997) (lf 3309873)) (node (lf 2886000675) (lf 5570650179) (lf 1892455) (lf 15436128358))) (node (node (node (lf 237573) (lf 102265856147496) (lf 237573) (lf 237573)) (lf 1053937981860438178) (lf 6241755205) (lf 132507192090799)) (node (node (lf 83418980840616371656237060) (lf 131956025983066) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 3959840787) (lf 46734814781461) (lf 141303889002688)) (node (lf 10805813403) (lf 4094074909) (lf 15101321435) (lf 3162443)) (node (lf 88253503491431971867082756) (lf 117111478853827) (lf 130857387475110) (lf 12214255623))) (node (node (node (lf 647175) (lf 123157382692916) (lf 647175) (lf 647175)) (lf 15906250925) (lf 6376005711) (lf 141303419363565)) (node (lf 87421443301523) (lf 103366241058964) (lf 1622166) (lf 3326221)) (node (lf 6375858207) (lf 4228309023) (lf 123710025212113) (lf 3285391)) (node (lf 88858040197222780681601030) (lf 127007486189767) (lf 1925227) (lf 15704580202))))) (node (node (node (node (node (lf 286727) (lf 10200743953) (lf 286727) (lf 286727)) (lf 127004935774371) (lf 8486430125394151096454) (lf 61030076801067)) (node (node (lf 1433745) (lf 102266795671606) (lf 1433745) (lf 1433745)) (lf 1433647) (lf 7449731143) (lf 132507191877809)) (node (lf 12282175639) (lf 103366241058964) (lf 52233044189211) (lf 3293455)) (node (lf 10671579287) (lf 106115691372719) (lf 141302345474257) (lf 3219847))) (node (node (node (lf 172037) (lf 14630469649) (lf 172037) (lf 172037)) (lf 252227970163589128) (lf 128107132035209) (lf 925805)) (node (node (lf 1712273) (lf 128655343566906) (lf 1712273) (lf 1712273)) (lf 12819226791) (lf 62127843418185) (lf 679987)) (node (lf 720660063086346376) (lf 31339772813337) (lf 6241869901) (lf 3195173)) (node (lf 106113677893785) (lf 1153027620231151792) (lf 7181459523) (lf 1572869))) (node (node (node (lf 40134926082057) (lf 12886147096) (lf 40134926082057) (lf 40134926082057)) (lf 10994736881380318609451) (lf 981897982156300482) (lf 7584211023)) (node (node (lf 29138736029715) (lf 131954818023496) (lf 29138736029715) (lf 29138736029715)) (lf 132504104607913) (lf 8855446076609906966672) (lf 7248511036)) (node (lf 837756402579759250) (lf 279256166205571098) (lf 123709890928797) (lf 3162431)) (node (lf 11476967587) (lf 111063963566275) (lf 56631426072614) (lf 16643981317))) (node (node (node (lf 1417361) (lf 123156577386536) (lf 1417361) (lf 1417361)) (lf 3288703013) (lf 14832738507) (lf 1080995317913796814)) (node (node (lf 99516339658901) (lf 136354475212896) (lf 99516339658901) (lf 99516339658901)) (lf 33538661834789) (lf 414377900465750036) (lf 3219847)) (node (lf 12684861589) (lf 103916399665325) (lf 14967070927) (lf 3211601)) (node (lf 774711505958748292) (lf 954875284410613892) (lf 136904835915945) (lf 1572999)))) (node (node (node (node (lf 1204357) (lf 12080021521) (lf 1204357) (lf 1204357)) (lf 100617059360931) (lf 44535120437257) (lf 486447590205374506)) (node (node (lf 1433759) (lf 119858981978166) (lf 1433759) (lf 1433759)) (lf 4228243499) (lf 14966989007) (lf 141303419347153)) (node (lf 12282224791) (lf 279253966913945638) (lf 423388948615282714) (lf 3277077)) (node (lf 14966579351) (lf 864796144299327662) (lf 1013431976714698912) (lf 1187845))) (node (node (node (lf 1220741) (lf 15435874321) (lf 1220741) (lf 1220741)) (lf 128104984289445) (lf 1044945627757707400) (lf 7584194605)) (node (node (lf 3422724115) (lf 14228652116) (lf 3422724115) (lf 3422724115)) (lf 1450033) (lf 101553901283135817486237712) (lf 17181909224)) (node (lf 87971199107208) (lf 66524279136281) (lf 53332555767837) (lf 3309863)) (node (lf 7084274890716363292816) (lf 1153027620096835744) (lf 6644342821) (lf 14227767301))) (node (node (node (lf 110512261243017) (lf 123155503644696) (lf 110512261243017) (lf 110512261243017)) (lf 102815948431523) (lf 1679437) (lf 7449960527)) (node (node (lf 29139004497941) (lf 126458065109076) (lf 29139004497941) (lf 29139004497941)) (lf 3959857203) (lf 5704933395) (lf 770110)) (node (lf 6241361947) (lf 1548349) (lf 1826911) (lf 3178821)) (node (lf 29139809902627) (lf 5704818755) (lf 128108608413863) (lf 1187975))) (node (node (node (lf 1679517) (lf 136350717116456) (lf 1679517) (lf 1679517)) (lf 7315234853) (lf 15906513101) (lf 1974385)) (node (node (lf 6641530511650192507012) (lf 131957099724906) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 33538930286613) (lf 120960574849172) (lf 3211529)) (node (lf 4228128799) (lf 864795044787617948) (lf 53332690051153) (lf 3227987)) (node (lf 30239321546787) (lf 56630151028807) (lf 132506789159081) (lf 14228185172)))) (node (node (node (node (lf 1335431) (lf 12482723857) (lf 1335431) (lf 1335431)) (lf 6715398561535624495238) (lf 40136872591368) (lf 1941613)) (node (node (lf 1187857) (lf 131953610063926) (lf 1187857) (lf 1187857)) (lf 7449600047) (lf 16040714443) (lf 9445818464107210014928)) (node (lf 252219172996694036) (lf 279253416822489110) (lf 14967087323) (lf 3162395)) (node (lf 53328528793625) (lf 106115691421873) (lf 1153045214430625952) (lf 11274616837))) (node (node (node (lf 188423) (lf 16107044881) (lf 188423) (lf 188423)) (lf 8560081976655523119240) (lf 12175256455500821782594) (lf 132507057873069)) (node (node (lf 5570224147) (lf 15705047146) (lf 5570224147) (lf 5570224147)) (lf 11216124826914660876304) (lf 132505178595529) (lf 1925339)) (node (lf 50031738707987) (lf 66524279021593) (lf 6241820701) (lf 3309867)) (node (lf 2617548835) (lf 5570601027) (lf 6577225764) (lf 15033171973))) (node (node (node (lf 237585) (lf 136349643374616) (lf 237585) (lf 237585)) (lf 129205167055019) (lf 5436448837) (lf 110620845065368920025317422)) (node (node (lf 83417800140907063963435012) (lf 123159932829786) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3691405347) (lf 1744981) (lf 141303419248833)) (node (lf 4093878293) (lf 4094124077) (lf 6376087631) (lf 3162439)) (node (lf 3020234789) (lf 5704884293) (lf 1071984270166769830) (lf 11275395112))) (node (node (node (lf 385041) (lf 109963242962996) (lf 385041) (lf 385041)) (lf 12684992683) (lf 8707854109071898132676) (lf 508967238280806448)) (node (lf 30238650343447) (lf 252230719546621972) (lf 14966907031) (lf 3244301)) (node (lf 6375596059) (lf 4228341807) (lf 436900847076114464) (lf 3318163)) (node (lf 56628540153895) (lf 13490512067) (lf 1080992019110232232) (lf 15435874311)))) (node (node (node (node (lf 1597603) (lf 13422362641) (lf 1597603) (lf 1597603)) (lf 1384489) (lf 114912455614601) (lf 7315742797)) (node (node (lf 663569) (lf 116560715481146) (lf 663569) (lf 663569)) (lf 16040468655) (lf 8781650092566125297862) (lf 9445818464106941382832)) (node (lf 88520954929301) (lf 12282282134) (lf 1810525) (lf 3178785)) (node (lf 106113677910173) (lf 141300197744817) (lf 811043) (lf 12214255621))) (node (node (node (lf 1237127) (lf 92369177608216) (lf 1237127) (lf 1237127)) (lf 1400875) (lf 129206509478091) (lf 131957301805228)) (node (node (lf 10403094675) (lf 119860189937736) (lf 10403094675) (lf 10403094675)) (lf 132504104607919) (lf 132506252353741) (lf 7315628093)) (node (lf 87421711769747) (lf 34638710399003) (lf 123709890977949) (lf 3277113)) (node (lf 3422871587) (lf 6644392003) (lf 61029808365607) (lf 15704342533))) (node (node (node (lf 630813) (lf 12886278184) (lf 630813) (lf 630813)) (lf 1417261) (lf 7315497029) (lf 132507192058063)) (node (node (lf 99516071190675) (lf 136354072559706) (lf 99516071190675) (lf 99516071190675)) (lf 1482805) (lf 51132995510293) (lf 141303352131776)) (node (lf 10537361557) (lf 11658617006051033448476) (lf 123710025195727) (lf 3195211)) (node (lf 95119098552483) (lf 117111747289283) (lf 136905372803303) (lf 12214919222))) (node (node (node (lf 385055) (lf 126455917625396) (lf 385055) (lf 385055)) (lf 12684992677) (lf 7449747535) (lf 132507192107217)) (node (lf 100615582834835) (lf 12617949348) (lf 14899789974) (lf 3162383)) (node (lf 10805829787) (lf 11732412989545260630046) (lf 141302345490653) (lf 3309935)) (node (lf 88859811084653856798556166) (lf 15503794375) (lf 61030211084363) (lf 16107044871))))) (node (node (node (node (node (lf 286739) (lf 10201735192) (lf 286739) (lf 286739)) (lf 100617059377319) (lf 1646665) (lf 495455339820105802)) (node (node (lf 1695889) (lf 12886392886) (lf 1695889) (lf 1695889)) (lf 3288719399) (lf 7449862223) (lf 141303419347177)) (node (lf 100615985488019) (lf 1499191) (lf 51133398278171) (lf 3326223)) (node (lf 12819095707) (lf 106115691372703) (lf 123709890896033) (lf 57349))) (node (node (node (lf 303109) (lf 14630920282) (lf 303109) (lf 303109)) (lf 252227970163572744) (lf 1044949476249747652) (lf 7584194637)) (node (node (lf 1204243) (lf 131953878499386) (lf 1204243) (lf 1204243)) (lf 16040452263) (lf 62128917192781) (lf 6577340466)) (node (lf 720660063086346376) (lf 66524279136309) (lf 6241869853) (lf 3227941)) (node (lf 123705863938201) (lf 1153027620231151776) (lf 7181459491) (lf 1572997))) (node (node (node (lf 79790579942186610048679940) (lf 109961363914776) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 96218878664867) (lf 1053955576194228418) (lf 7584210991)) (node (node (lf 46730922074131) (lf 136352864600136) (lf 46730922074131) (lf 46730922074131)) (lf 8855234388183685070992) (lf 8855446076609772716176) (lf 7449862207)) (node (lf 981871590655615122) (lf 270248416591036442) (lf 1008927827197264028) (lf 3211583)) (node (lf 11476983971) (lf 1613893) (lf 60480052314150) (lf 16644087928))) (node (node (node (lf 1679505) (lf 126455112319016) (lf 1679505) (lf 1679505)) (lf 4094042157) (lf 15906480331) (lf 1080995317913796782)) (node (node (lf 117108525703317) (lf 128658296356966) (lf 117108525703317) (lf 117108525703317)) (lf 33538661834773) (lf 50583239688212) (lf 3227907)) (node (lf 14832345237) (lf 103916399665309) (lf 14967070879) (lf 3244369)) (node (lf 810742502000967812) (lf 954875284611965060) (lf 128108608430249) (lf 13422362631)))) (node (node (node (node (lf 1335429) (lf 12080783412) (lf 1335429) (lf 1335429)) (lf 127005338427555) (lf 43985364631620) (lf 15906726059)) (node (node (lf 1695903) (lf 123157516910646) (lf 1695903) (lf 1695903)) (lf 7449468971) (lf 16040730831) (lf 141303419314385)) (node (lf 6715326495144419672198) (lf 279253966913945622) (lf 423388948615217178) (lf 3211543)) (node (lf 14966841503) (lf 864796144299327646) (lf 1153045214564941984) (lf 1089553))) (node (node (node (lf 1351813) (lf 15436226662) (lf 1351813) (lf 1351813)) (lf 128104984289417) (lf 1044949476249747592) (lf 893005)) (node (node (lf 5570207763) (lf 14631305306) (lf 5570207763) (lf 5570207763)) (lf 62125695672361) (lf 101553901350691461298487312) (lf 2097401)) (node (lf 87971199090824) (lf 31339638497305) (lf 6510321741) (lf 3162411)) (node (lf 8264866511433774596240) (lf 1597507) (lf 7315431461) (lf 14228168788))) (node (node (node (lf 6198790635083801870468) (lf 126454038577176) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 129204227498147) (lf 5167996997) (lf 7449960495)) (node (node (lf 46731190542357) (lf 128657088397396) (lf 46731190542357) (lf 46731190542357)) (lf 3557187619) (lf 6107586627) (lf 141303956250849)) (node (lf 2214830101) (lf 33539064504365) (lf 6510338139) (lf 3195205)) (node (lf 2751766563) (lf 46734412161093) (lf 131407143297191) (lf 10200743943))) (node (node (node (lf 1679533) (lf 100067638165556) (lf 1679533) (lf 1679533)) (lf 7315365933) (lf 14832738501) (lf 62129856946225)) (node (node (lf 7822122132367603810436) (lf 136355146301546) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 33538661720085) (lf 14765695124) (lf 3227913)) (node (lf 6375612447) (lf 851282596235411612) (lf 53332690051105) (lf 3277139)) (node (lf 56627600613411) (lf 12027628456416746422278) (lf 136904835670185) (lf 14630469639)))) (node (node (node (node (lf 1597575) (lf 12483436602) (lf 1597575) (lf 1597575)) (lf 8486285992611741450374) (lf 43985364631560) (lf 7584194667)) (node (node (lf 139273) (lf 136351656640566) (lf 139273) (lf 139273)) (lf 11879702699) (lf 14966972615) (lf 9445818464107210014896)) (node (lf 252215324504653832) (lf 105015642742935) (lf 14967070923) (lf 3195163)) (node (lf 53328528777241) (lf 106115691421857) (lf 843875) (lf 11275378728))) (node (node (node (lf 319495) (lf 16107315312) (lf 319495) (lf 319495)) (lf 1044928033423917192) (lf 12175328513094859710530) (lf 131957302051020)) (node (node (lf 5570256915) (lf 16107700336) (lf 5570256915) (lf 5570256915)) (lf 106114751783085) (lf 132506252353743) (lf 1925307)) (node (lf 10404224882845128286226) (lf 11511308765289750265880) (lf 105180088500219139439820828) (lf 3178801)) (node (lf 2885984291) (lf 6644342851) (lf 59380205125668) (lf 15033475168))) (node (node (node (lf 368657) (lf 98967321215016) (lf 368657) (lf 368657)) (lf 129205167022243) (lf 6241787981) (lf 132507192090855)) (node (node (lf 83418980732527781374738436) (lf 126458467762266) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3691405331) (lf 51132995625029) (lf 141303889133792)) (node (lf 6241361941) (lf 4094124061) (lf 6376087583) (lf 3227975)) (node (lf 3557105701) (lf 97926090784102505085681668) (lf 127558852591782) (lf 12080021511))) (node (node (node (lf 647185) (lf 116560312827956) (lf 647185) (lf 647185)) (lf 11879686309) (lf 1695823) (lf 62129789599792)) (node (lf 10256524826167014998022) (lf 270245118056103956) (lf 1818822) (lf 3260685)) (node (lf 4228112407) (lf 4228341791) (lf 53332622835744) (lf 3342687)) (node (lf 56628540137507) (lf 127007083520195) (lf 1117020816129196200) (lf 15436144742)))) (node (node (node (node (lf 873787397950718084) (lf 13422960712) (lf 873787397950718084) (lf 873787397950718084)) (lf 26940786647049) (lf 128106595147913) (lf 7315742765)) (node (node (lf 1187977) (lf 119859250413626) (lf 1187977) (lf 1187977)) (lf 11745452199) (lf 1712209) (lf 9445818463007429755056)) (node (lf 84122774184073) (lf 104465886920854) (lf 53332555817045) (lf 3211553)) (node (lf 106113677910169) (lf 141300197744801) (lf 7181492323) (lf 12214902838))) (node (node (node (lf 1368199) (lf 98966247473176) (lf 1368199) (lf 1368199)) (lf 58827831894059) (lf 120410282221763) (lf 1957999)) (node (node (lf 10403111059) (lf 123158724870216) (lf 10403111059) (lf 10403111059)) (lf 106114751766697) (lf 132506252353737) (lf 884828)) (node (lf 102815008792731) (lf 33539064487979) (lf 121510733455565) (lf 3178813)) (node (lf 6644129827) (lf 13356277955) (lf 61029808136231) (lf 15704563818))) (node (node (node (lf 630829) (lf 109962437656616) (lf 630829) (lf 630829)) (lf 3020251173) (lf 7315628109) (lf 132507192058031)) (node (node (lf 117108257235091) (lf 126458870415456) (lf 117108257235091) (lf 117108257235091)) (lf 33538930286643) (lf 50583239802948) (lf 3162371)) (node (lf 10805813397) (lf 106115557187765) (lf 123710025195679) (lf 3293515)) (node (lf 99517145063587) (lf 117111747322053) (lf 132506789404873) (lf 12482723847))) (node (node (node (lf 647199) (lf 128654940913716) (lf 647199) (lf 647199)) (lf 15906218149) (lf 6375989323) (lf 141303419363561)) (node (lf 10268893331) (lf 12617949332) (lf 14899789974) (lf 3211535)) (node (lf 10805829783) (lf 106115691405495) (lf 141302345490641) (lf 3342703)) (node (lf 88859811120685952352403462) (lf 13893165251) (lf 61030211084331) (lf 16107233392))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23ce443832710e5 0xc0247ac0e909e1 0x41427d48f783be 0x23ee37f808091f3) (w 0x1e1437f48fd8dca 0x23fe00580810dc6 0x22fa0fcc1f703f2 0xff427b490187a6)) (q (w 0x24161b986ca9207 0x18436f87830de1 0x2a484c00b120f 0x1b9437946df8dbe) (w 0x1bfc486c0611217 0x2c0ec8906921f 0x240648088ca920f 0x1382488c1f50619))) (q (q (w 0xaa404949138186 0x166430d8606922b 0x246632e8092922f 0x246e2cc86170c11) (w 0x1d3224cc4991229 0x2a48ac75b0f06 0x1b9637286e30b36 0x18248ec36900e1)) (q (w 0x16ca48fc62b0c5a 0xf4c2da49218b2e 0xb2c19182f49247 0xb341a982f0924b) (w 0x105423c8418924f 0x177436786aa9253 0xa401189289257 0x24b626484e29253)))) (q (q (q (w 0x24be0f580f10639 0x175a3abc7810ead 0xff427d493187fa 0x9c01282f49267) (w 0x1caa49bc2cd126b 0x165c2da472b8f02 0x24ee01480271273 0x1b0a49ec3ed0b81)) (q (w 0x190c365493f8a42 0x250e16283ac9283 0x13e44a2c54d0d99 0x25262b384fe928f) (w 0x13e24a5c20b0639 0x153c366494d8a9a 0x254629584e6929f 0x24b601480251259))) (q (q (w 0x13fa4a9c6d30d55 0x71412d49558802 0x2566111879492af 0xeaa4adc3dd09d5) (w 0x10e41e2495d858a 0x257e31289208873 0x1bfc38bc7850e2d 0x1b2a4b0c0810272)) (q (w 0x1c524b1c6cd090e 0xf7c27547158f06 0x259e1fe84fc92cb 0x13e24b4c5e90d55) (w 0x1534364496b8ab6 0x11f623e86c892db 0x1aaa4b7c5510aee 0x191c04049718bba))))) (q (q (q (q (w 0xa9404949738c8a 0x94011811a92eb 0x25e61fe85d092ef 0xc6a4bdc20b0ba5) (w 0x190c2e1497d86fe 0x165c2e2497f8b2e 0x260e2cb85c09303 0x24ec3dc49858c86)) (q (w 0x262632886c8930f 0xbd24c5c6430d91 0x189435f498d8596 0xff44c587b8931f) (w 0x264627c84fb0a9a 0x26443d484a90821 0xa401184fb07d2 0x1b443e086d30f6a))) (q (q (w 0x1012208c0f10f4a 0x10443574991877e 0xa401289508823 0x264e35284e292a3) (w 0xd0a4cac4a90aed 0x1ba4383499786a6 0x1c1e3bb86e98102 0x25643bbc2c50745)) (q (w 0xc2c1b987a106be 0x1b5c4a686cd06e2 0x64c07880270ad6 0x10443e2832d0236) (w 0x25ca4acc023004a 0x1b224b9c78b0f0e 0x1b8437e8973129a 0x66c36a871d0f82)))) (q (q (q (w 0x16c3c589590f6a 0x46c3d280f501e2 0x9420887c5065a 0xbf202dc7990046) (w 0xd7c1d3495986be 0x251c1b883730f42 0x3c43d2811b0326 0x9420887c5065a)) (q (w 0x16e3cc805b0046 0x251a23ec47b08f9 0x3c44a3c31b06e2 0x263202dc05b0f3a) (w 0xccc4b9c027004a 0x1e824ccc4110f8a 0x1e94199893712fa 0x1f1402d89990f3a))) (q (q (w 0x1b0202dc0f10822 0x1e143a044118c4a 0x1c0c3bd87488e83 0xbfa3a4c08106fa) (w 0x186c3de49378742 0x266e108831c9333 0x1b324cec1eb0bb5 0x19742e8499f86e2)) (q (w 0x268e1fc84fc9343 0x18fc36549a58ac2 0xa40118414934f 0x1ea627d87a907d2) (w 0xbf24d4c2030639 0x80411b49ab8386 0x13ec1fe8986935b 0xc9c4b949af81e2)))))) (q (q (q (q (q (w 0x26c616283a492e7 0x1ea64d780f10f51 0x4a24d7c54309d5 0x18fc36449b381d2) (w 0x246632f8918936b 0x248a4dbc5610b15 0xfec2e849b98d42 0x5fc0c583a89377)) (q (w 0x26fe022811a937b 0x11bc1f249c1865e 0x175c32f82149387 0x271600e84010ba2) (w 0x197c32e810d0125 0x10044e285d109fe 0x268620189a0938b 0x271e32f820f0ba5))) (q (q (w 0xc024e4c20b0471 0x118c1f249cb8386 0x1e0c3ad49cd8782 0x177c48c85d08eb7) (w 0x1c143ba877c939f 0x154c3bec0810caa 0x274636586cd090e 0x1afa4e9c3d30b61)) (q (w 0x34417949d58c32 0x27661d6881a93af 0xea24edc61b0d7d 0x1b7a4eec371069a) (w 0x23f437946df8dc2 0x23f619a880a8dc3 0x1824efc0d109c1 0x179c2e846f18de2)))) (q (q (q (w 0x278e32485c293c3 0x2024f2c0cd05e5 0x1904338490f921e 0x1e1437149e78952) (w 0x27a610582308dc7 0x27ae2cc86170b61 0x16c24f6c63f0ba1 0x27c62cc89ef8c36)) (q (w 0x27ce360834d05f9 0x25406380cf1211 0x1b024fac7cb0f1a 0xf542d849f78c36) (w 0x242230ec5990c3a 0x27ca4fcc4cb099a 0x14ac35f49fb8c36 0x27fe30d86c493fb))) (q (q (w 0x13ca500c3d10b61 0x27c4f44a038a3a 0x12a433c49e98146 0x281e2548670940b) (w 0x1702504c3710d95 0x16642d94a0b8c92 0x283e32086c8941b 0x176a508c2110bad)) (q (w 0x6542bb4a138422 0x285e1e984de942b 0x1b0a50cc1d705e9 0x7dc2e14a1b869a) (w 0x4140964a1d8b2e 0x2886050809f143f 0x170a511c4a90ae1 0x34417a4a2583ea))))) (q (q (q (q (w 0xff42f1842e944f 0x16c2514c0a5013e 0xf4c34d8a2b8c2a 0x28be0eb8920945b) (w 0x28c606183c709e1 0x17ca519c3a91035 0x14542b44a3587fa 0x28e61bf8816946f)) (q (w 0x1b0a51bc57d146d 0x14744c74a3b86a6 0x185451b869a947b 0x20c36486bf0c7e) (w 0x147405280a3010e 0x28de51e88370a9a 0x201c51fc0e9025d 0x27c193832d101e))) (q (q (w 0xd341d14a418142 0x291630a869a9487 0x291e050809f147d 0x43a524c0f1061d) (w 0x20c3e680e901c6 0x292e1b986cc8f9b 0x1a6a526c6490d91 0x1c840cc4a4f8c7e)) (q (w 0x294604087030ef6 0x2832380c7010101 0x132450b4a538c2e 0x295e1b8831894ab) (w 0x20dc52cc6d51035 0x297610285d294b7 0x20ca52fc6b7102d 0x185430d86990cae)))) (q (q (q (w 0x20da530c0a50146 0x164c531ca59147a 0x299651b80a50142 0x299e03180670a8e) (w 0x13e2534c5970d4d 0xf4c2074a6b9492 0x29be1e984e694db 0x274a538c1eb0631)) (q (w 0x29d62cb8a738c4a 0x19c24eec9dd0d95 0x1ad44194a778c4a 0x205a53cc6cb0c92) (w 0x29e45334a7b8d72 0x29642a54a7d905e 0x18c0338a4114b3 0x15ca520ca3d106e))) (q (q (w 0xdcc53d4a7f82a2 0x29f64098a6714fa 0x2742524c3711491 0x241418682930c36) (w 0x1f2c04a837305a6 0x147435f8a7b0b76 0x28f453385391056 0x19c5208a7d14b2)) (q (w 0x204c51e883700c6 0x195c30d883293a3 0x29405186150d36 0x1b2c1b88a329483) (w 0x18541a6869b0c7e 0x28c05086bf0d86 0x20dc28e89d1014a 0x1ad433549d1947a))))))) (q (q (q (q (q (q (w 0x1afc30a8a410d36 0x28c04280870a3a 0x28f441b8a67014a 0x290635c8a669467) (w 0x1a6402285e11015 0x18fc078881f022e 0x1b2c27c8903100e 0xbfc1b880c301d2)) (q (w 0x205c51d880f0746 0x29405180a11482 0x185451e8837146e 0x1474361834d0d7e) (w 0xe8c1b88a789483 0x20bc52cc0a30142 0x298c2a586db1482 0x1aa4533806300ce))) (q (q (w 0x1474361834d1466 0x178447e88069467 0x296417f882f01d2 0x18fc51d8699101e) (w 0xdc41bf86cb102e 0x28c050881b0746 0xd3435f8615014a 0x298c4ec48fd8d86)) (q (w 0x1b0c1a688fd0a96 0x28403180670a3a 0x28f441b8a670146 0x20da2a5ca3313a2) (w 0x206c35786d1131e 0x152e2a5883b0a3a 0x25c247ec6d10d5d 0xb3417849d18da2)))) (q (q (q (w 0x28ce2ef8a6093b3 0x2906016803109e5 0x1bf252cc3c1088d 0x166447346fd8f06) (w 0x62c27f4a638b2e 0x200e401809294cf 0x29e616682cb1109 0x29ee016803109e1)) (q (w 0x25d253ec4c909bd 0x17ac3564975807e 0x2a0e2cb89d29503 0x2a161c381010635) (w 0xc0417e816501dd 0x2a260c78390950f 0x96a545c3990631 0x2a361a586b70546))) (q (q (w 0x29fe2988a7f0d85 0xe361c7808d0719 0xe3e0c5818f09f1 0xd0a547c2110641) (w 0xc62548c2d306e6 0x166c1eb4a938416 0x1d5254ac5b30b72 0x1bc31c47558f06)) (q (w 0x165c2e146378c6e 0x233418c81eb0c73 0x1a6254bc3190416 0x1b0403886150976) (w 0xe8c1a6836306c2 0x1a7254cc8230f5e 0x233a54dc6d5097e 0x23343248a9d8d6e))))) (q (q (q (q (w 0xc6454b820b153f 0x2a8631288d0952f 0x13da551c4430789 0x17bc3594aa587fe) (w 0x2aa62f786b0954f 0x6ba555c34d0d81 0x13da556c17d02b6 0x2ac63648aaf8a9a)) (q (w 0xab4559c34d0749 0x2ad631286730d82 0x1b2255bc1cb05e1 0xfa45584ab98a9e) (w 0x23444c2c643130a 0x2a7255dc5ed1563 0x72c2d98abd8c2e 0x2af43394abf8466))) (q (q (w 0x25fc0f58abf055a 0x293255ec5970c86 0x1adc46488cf0a9e 0x2afe36a88cb0d72) (w 0x2aee55d8abd11a2 0x1a7a55ec6431569 0x1c425d86c10c2a 0xe941a6836306c2)) (q (w 0x2af446882c50bda 0x2aee41187af1576 0x13dc081848d0125 0x8e4217820909f6) (w 0x2af62f383fd009a 0x13da560c5e70d61 0x1b041a683a30b06 0x2b0e33686d70c4a)))) (q (q (q (w 0x233a562c17f139d 0xe8c32b834d13ee 0x2b0c4688ac51532 0x23342f383fd1582) (w 0x2b0641187ed1576 0x13f41a685830745 0x19b436b86250d82 0x273c0c184fe9587)) (q (w 0x233a4e7c3fd0746 0xe844fb8a990cae 0x2b0c46889cf069a 0x1fb44118ac10d62) (w 0x2aec46685e707fa 0x1764115842e939f 0x19cc33c863f093e 0xab42f383fd0c4a))) (q (q (w 0xb1455d88cd11a2 0x27b44b6422b939e 0x82404945d989fe 0x79c27b82330ac2) (w 0x5fc08781af0032 0x2af41af836306c2 0xff42f383a50756 0x23444f68ab4939f)) (q (w 0xff43d789cf058a 0x2aec46685e7152e 0x176411588230fda 0x2aec46683fd0bce) (w 0x176629086be8457 0x1d3a4e7c6251555 0xd3455b474f8f0a 0xbca4f6c3a50476)))))) (q (q (q (q (q (w 0x2ade1a68a998186 0x2aee14482870619 0x1bd43a8c7810ea1 0x232255ec06107ae) (w 0x242c39c4ac18d72 0x2a485c2b100c2 0x190454e46e38dc6 0x1afc2908ac09587)) (q (w 0x233c2a78a0e9583 0x232c35c86b71192 0x2b1636886d311a2 0x1aba563c4a914ed) (w 0x11b434e4ac5958a 0x14844644ac98d2e 0x2b3630c86c09597 0x8f430585030d91))) (q (q (w 0x43c05f89d50696 0x160c0d581a309f2 0x1ae446487ed0746 0x2aac35b88cf0c32) (w 0x8f635b88cf0c32 0x186411e82ad0ce5 0x2a5c56186b7119e 0x8f63368ac50dae)) (q (w 0x1be2567c6a10b61 0x25fa37cc0610eea 0xbca4bfc6cb0612 0xd6c3618ad182ae) (w 0x2b561bc890e95a7 0x2b5e066835b05e5 0x232a370c6e1123d 0x186c54e491f9582)))) (q (q (q (w 0x154c366491f923e 0xc32560c37b153b 0x18256cc2950526 0x1afc1ad83590a5e) (w 0xd6c3614adb8d82 0x18256fc53115bb 0x1bcc56d862f0c62 0x25bc04086ff0f0a)) (q (w 0x2b0441087ad0fd6 0x2b7c165832715b2 0x234436a891e95c3 0x2b0c33b423d847a) (w 0x8f41af83a5055a 0x2b0456f86e0923f 0xeac0c985770aa2 0x19c433b82ad1576))) (q (q (w 0x21dc16583271586 0x1eb43f584a9123e 0x8ac45d823d1042 0x2a5c4458ac511a6) (w 0x1bf637e80808dc3 0x2b7c365896f15a9 0x1b04226826d1582 0xb2c1938ae105e2)) (q (w 0xd840c9887700e2 0xeac1a6835f06c6 0x1b8446882c5074a 0x1eb43f588230f5e) (w 0x8f454b888b1042 0x2ad2370cac511a6 0x170a48fcac3047a 0x233431f81eb0b56))))) (q (q (q (q (w 0x72c2f0869b0462 0x1b0417889ed0c2a 0x1441658327097a 0xd840d5887700e2) (w 0xeac1a6835f06c6 0x247c46882c5074a 0x208c3d786e11196 0x2b14469822b0fda)) (q (w 0x8ae11e8a971116 0x8f6319863500e1 0x182370c0c50229 0x1bcc56d86230c42) (w 0x193404086ff0f0a 0x13409746f395be 0x23443218a088dff 0x10ba48fc8cd0456))) (q (q (w 0x2afc48f49ed809a 0x115c338491f919a 0xdc456186ca952f 0x24a55ac8d10456) (w 0x1fb41c183811342 0x2ad448f85e11046 0x123c34f491f8456 0x123434e4abf8d2e)) (q (w 0x2a7c3654ac38936 0x176a54fc22b06e2 0x122c2e84ac58806 0xb1448c85e10d3a) (w 0x24c48f8a9f156a 0x1fb441183810706 0x134096422b8456 0x247e01889cc9233)))) (q (q (q (w 0x2ab24e6c46314b1 0xbc0f24a598142 0x79e01781e683cb 0xf821f3c03107cd) (w 0xc41f243e18062 0x85e01f821687cb 0x86210dc03f0435 0x2840d84219807e)) (q (w 0x7a601781e88363 0x43a10ac03f0429 0x10424c410f807a 0x6be05081ae8933) (w 0x13a028c03b00a1 0x2840d6404f8076 0xb2605182c8835b 0x3ba163c0a3058d))) (q (q (w 0xb407640ef805a 0x130e05284c281db 0x1302262c0a50989 0x29426344c1814a) (w 0xee01d8052898f 0x1012029c03107c5 0xc44e143e38082 0x26460208990880b)) (q (w 0x12a06ac02501a9 0x274256404b8046 0x12be04e84ae895b 0x11a06dc02501b5) (w 0x8c02440478046 0x12ae04e84aa8093 0xfc21ebc02907ad 0xe41f743f18072)))))))) (q (q (q (q (q (q (q (w 0x7fe01b81fe87df 0x7f20fdc03703f5 0xd407c41fd806e 0x76e01381da81f3) (w 0x362158c09b0561 0x9406b40d9804a 0x66e04c819a81af 0xad20ccc0990331)) (q (w 0x26c15942b58136 0x3de01a80f68567 0x27120fcc03703f1 0x1b9c00549c3802e) (w 0x1b9e37b80608017 0x18237ac6f500c1 0x1c0c04040618df6 0x20638280808def))) (q (q (w 0x134a37dc76d09a5 0x1dbc26947038ed6 0x1c163c1872e89a7 0x1c0a397c7830e89) (w 0x1e1438447038f06 0x1c963c287248e13 0x1d72398c7850e61 0x1e143b847458f0a)) (q (w 0x1bbe3c086ee8ebb 0x1c42385c7810e15 0x1e0439347118f02 0x2e3c0800a8e4f) (w 0x1d6237dc7810df5 0x1dec37347598ef6 0x1bde3bd86f68dcf 0x2023afc7750ebd)))) (q (q (q (w 0x1d2c03040818eea 0xf601e801e80c3 0x7a01fc03f003d 0x22400f40418082) (w 0x22e045801e8113 0x7a3a5c7f1003d 0x1f5400f476b8fc2 0x1dbe3fb801e8edb)) (q (w 0x7a3b8c7d1003d 0x1fa400f47758fb2 0x1e063fd801e8ef7 0x7a3c1c7dd003d) (w 0x1fb400f47858fca 0x7e3ff801e8fa3 0x24a009c0130125 0x5c0494015802a))) (q (q (w 0x12e019804a802f 0x122023c033008d 0x25c02540498066 0x11e04b80468097) (w 0x142024c0970091 0xac02740518056 0xee015803a809f 0x1daa049c7b30e95)) (q (w 0x1e5c3b6474b8f46 0x1db63dd876e8ed7 0x1dd23b7c7930ee1 0x1eac3bd47718f36) (w 0x1dee3df87808eeb 0x1e123c0c79f0f05 0x1ebc3e847838f4e 0x7e3e1801e8f0b))))) (q (q (q (q (w 0x1ac23d9c1d51241 0xf8427547d18bc6 0xbfc13e81e48fab 0x1f7607187d98602) (w 0x176a3f0c1d7124d 0x1f723f2c041007e 0x42c18d47dd8032 0x13c40b384ea8fd3)) (q (w 0x22a43f088828fdb 0x27c01d47f190da 0x1fde1ed84288077 0xc023fdc3df0851) (w 0x23b23ffc02f005a 0x16c24e2c6250c36 0x2ab63bd8a9f8b32 0x224a4f7ca6313dd))) (q (q (w 0x2ad65258895141e 0x236256ac373110d 0x278a56dc8e10a42 0xf427d49e38b3e) (w 0x124c1e24ae18082 0x83c2ed4ae3892e 0xa8c15381c895cb 0x2ba60c181ae95cf)) (q (w 0x2bae19a8045044d 0x20f2576c61b1125 0x2102577c32d0656 0x2bbe5778859066a) (w 0x2bc6075836b05fd 0x128625384a1121d 0x129e2468497085d 0x2bce472852111b9)))) (q (q (q (w 0x216257ac2d30619 0x21ba57bc857064e 0x2bde57b832b0662 0x2be642e833110e5) (w 0x137a57dc5971199 0x1b9c3904afd87aa 0x1c443804aff8332 0x2c0616686a68e23)) (q (w 0x5c00980150125 0x3c418d4827904e 0x27404c85769607 0x1aae2f186aa960b) (w 0x105a583c0b10a25 0x1c2c37a4b098952 0x4d609a89089617 0x243a586c5990d4d))) (q (q (w 0x1302587c37706ea 0x18fc34a4b118916 0xdcc1874b13893e 0x10dc3ad86f0962b) (w 0x2c660fa89e2962f 0x89c11281b503fd 0xd3c0e982f09637 0x2c7e082831a963b)) (q (w 0x25e424d818d0ad1 0x15c2590c9031266 0x7bc47f44a38946 0x6642bc4b2383e6) (w 0x2c9626786a68333 0x41427c4b278b4a 0x16d451882f49653 0x20b43fa890e9463)))))) (q (q (q (q (q (w 0x2cb6357886c9657 0x16d447d845d1219 0x2cc6268800a965f 0x2cce264851f142d) (w 0x1b7a59ac5290945 0x277a59bc4cb099a 0x215259cc51f0992 0x136c2da4b3b963e)) (q (w 0x2cf617a84db8d42 0x243258ec2cd1639 0x238a59fc52d0a52 0x24125a0c8df0c86) (w 0x195c2e84b438c82 0x2d1e31f896c968b 0x16e24b0c28f12c1 0x75c4ec4b4983ae))) (q (q (w 0x28bc3298b2e9697 0x1062597c1d70b2e 0x2ac09c4b4d808a 0x1c5c3988243068e) (w 0x2d460228224969f 0x2d4e00b8013007d 0x16ca5aac1830751 0x2d662cc8b5783ae)) (q (w 0x2d6e45a8641116d 0x16e25aec6431165 0x10242bb4b5f87a6 0x2d8623e85708813) (w 0xc3c56c871101ed 0x133406584e08e23 0x2cfc1ea84e696c7 0x2d9637e88fb0de2)))) (q (q (q (w 0x243a1dbc3b70d4d 0xa4c1104b67851e 0x26e426f4b698516 0x166447749b987a6) (w 0x25c04d822696d7 0x8442018b5296db 0x2dc61f4898296df 0x84427f856516a5)) (q (w 0x4144994b7396de 0x2536078894c96eb 0x3e25bbc1c704b1 0x13343714b798162) (w 0x19044704b7b8996 0x19244704b7d91c6 0x1b962ce86e496ff 0x25e25c0c74511f5))) (q (q (w 0xf4c20a4b838bbe 0x1bc406486e2970b 0x138426f83d5079a 0x1bf447d8b3f16f6) (w 0x21fc32088808193 0x2204321887c967f 0x2e1e2cc887e96f7 0x28ea5b0c55116c1)) (q (w 0xdc458f4b898a56 0xcbc44b88551717 0x2e3e1218346971b 0x2e46318862f1211) (w 0x90a5c9c0d305ed 0xcc45a546058c0a 0x21941a988e51697 0x2e5e31886f0972b))))) (q (q (q (q (w 0xd025cac6af1729 0x1b2c1668353051e 0x1c00484d29733 0x2ac38d81389737) (w 0xb3458e82f30dce 0x4e45bc86e0973b 0x1c4c4868263068e 0x1bdc47d89770e36)) (q (w 0xddc16685510ade 0x224a370c37506e6 0x16c08b46f78d6a 0x90a4bbc0250046) (w 0x2bfc2bb46038c06 0x15445b0847d0a5e 0x2e7e2a68b2896f3 0x2e320e9c1d305ed))) (q (q (w 0x2e363f0833106e6 0x23ea5d0c2c30d3d 0x2e325bcc90d16f2 0x9b45bc4ba38d5e) (w 0x2b7c36089d90a5e 0x1e5440483531476 0x7441214ba58fa6 0x1c143798139068e)) (q (w 0x1b9c37886c90e36 0x14bc13680c50dc2 0x2b7c36089d905e6 0xb341a98ba51476) (w 0x1e54404837506ee 0x2c7c41e46e18fa6 0xdcc1b88859174b 0x2e9e28086e10666)))) (q (q (q (w 0x2cb2251c52f0945 0x35a5d1cba3174e 0x2e6447d4b0b9616 0x28ec2978b1d121a) (w 0x1e725ccc5510aa6 0x3c408c497392e6 0xd418787da974f 0x2e6656f82cd1732)) (q (w 0xb341a98a9909dd 0x215254cca3b0a3a 0x1abc5d4c897173e 0x15941c288029757) (w 0x20ec5948b1f0ace 0xcbc5d586cc9007 0x2eae3f083230662 0xd04365826d16cd))) (q (q (w 0x1b0429782cd13b2 0x20245b3c3531476 0x154c56f87d30f2a 0x20f25d6c6cd0aa2) (w 0x2ebe57b8333173e 0x2eac5d686cd165a 0x1b9c3b94b2d9746 0x2cb45ca47738a6e)) (q (w 0x2e560b98b9c965b 0x2e8e0bb816d0231 0x5c60b880b10271 0x4ba5d5c5211475) (w 0x148c51d4bad82c6 0xd0c28286cc9763 0x2ed65d588629767 0x2cb43f08bb790ca))))))) (q (q (q (q (q (q (w 0x2bce5798a3a9773 0x2bca565c52b1595 0x1abc5dc8331165a 0x2432579cb2d176e) (w 0xdd4596c8fb0c5e 0x1c7422c8198976f 0x6665b086fd16f2 0x1b2432686b510fd)) (q (w 0x5c00a87708e3b 0x13025dcc80f0026 0x3c427c4bbb88c2 0xb4c1b98a6a977b) (w 0x2ca44378af7177f 0x18c43604bc18a9a 0x24345e2c3551787 0x1b345c5886e978f))) (q (q (w 0x20fc4418bc11496 0x1f5c3cc8bb69717 0x2ede2a88553101a 0x894481804510e9) (w 0xa2c329829310fa 0x2edc3658b2d1783 0x1b0c35f835506ae 0xcd440687d70f32)) (q (w 0x15442a9854d10ae 0x2ede5e388fa965b 0x20343eb879906ea 0x2f0619a8bc0978f) (w 0xd041a282db0271 0x24341aa86c104c6 0x1b2c5e088fb0e2e 0x2cb42978531178e)))) (q (q (q (w 0x1e642a685530aa2 0x215c280880d0fae 0xd5422c890e868b 0x1b0c35f857116c2) (w 0x2cb6366837506ee 0x2cb4297871d176d 0x1b3453f837706ea 0x1e6443d8b8b068a)) (q (w 0x2bcc441880d0fae 0x1c761c28bb8868b 0x1eca58ac2d31629 0x121420b4b8b8c62) (w 0x1abc1a24bb788fa 0xddc1ba88fa868b 0x1b0413183409783 0xd5c5964bc986aa))) (q (q (w 0x20343eb87990d86 0x21ec43c854f0a42 0x1f3a1a2caf3068a 0x2642bc4af3963e) (w 0x1ad44344bcb813a 0x2f3e4358a0f179b 0x2796166835113c9 0xfa45e8c4171039)) (q (w 0x2bce57987da97a7 0x2e92568c35115a1 0x2f5642c86cd06e2 0xd04065817512c1) (w 0x258616682f30686 0x21125ebcb291129 0x2b425ecc8871652 0x2c243f34ad1859a))))) (q (q (q (q (w 0x3b2584c0390066 0xc625edc15d017a 0x2ca43ed4bdd841a 0x75c1114bdf8f9e) (w 0x176a5f0c033006e 0x1145db4be38426 0x154c56f8b66976f 0x140437086cd12c6)) (q (w 0x2ed43e987951012 0xc9c5ea46e18fc2 0x2d9e1988baf0666 0x2e2443046e18dc2) (w 0x1b845a58864975f 0x1f8443646e186a6 0xcbc4018854976b 0x21b45da8323112e))) (q (q (w 0x200e37083450db6 0x23944018bab11b9 0x124422346e18dc2 0x146c03686b51007) (w 0x13ac5ed80ed077e 0x106c1f04bb589de 0xd3c0e94bd5877e 0x122c26241d3859a)) (q (w 0x2f9619787e0869f 0x2b7c360852f172d 0x214a5cbc3531476 0xdc45258895163e) (w 0x2c7c3c84be78d9a 0xd4c2084be98f3a 0x30c0e9890c97d7 0x147429784ef17d2)))) (q (q (q (w 0xd1c0e6824283a7 0x1b445f58be697d3 0x128604e84a097cf 0x1be45f6c6b51061) (w 0x2fbe32382430e6a 0x1b841a28be517cd 0x2fc628e8a3a97cf 0x13e427780bb1769)) (q (w 0x2f5e5eb8852976b 0x2fce4028b291021 0x2fcc2a881d31781 0xdcc1b885310a9a) (w 0x9401382f683a7 0x2f7c0e98a3a97e7 0x2e620e9c54d06e6 0x214c5eb8b290646))) (q (q (w 0x2fac2a687c1106a 0x2f9c3688be503a6 0x2e5a0e9c6e1068a 0x177445989890dfa) (w 0x1e9440c87e30d62 0x2e66366837706ea 0x2ed627b8bf11769 0x2f625ebc32f1531)) (q (w 0x15345eb8a990646 0xd140e986dd1732 0x2e545f441d38dc2 0x14ac5504a99924e) (w 0x1b441a98a3b0d82 0x2e5619789d69543 0x74c5508b891159 0x218a0e9c6e1068a)))))) (q (q (q (q (q (w 0x2a8651d8521179e 0x15342a78bb510c5 0x217436881111542 0x2e660e986e1068a) (w 0x2e6441e8b9f1541 0xdcc42c885d0da2 0x2a8637081d3068a 0x218c36586411799)) (q (w 0x1b4442e4b999756 0xd145508b9910d6 0x74c5d781d30dc2 0x74c5f588e283a7) (w 0xd4c1668a989543 0x180a54cc6f90e6a 0x1b4445841bf837e 0xd1437081d31542))) (q (q (w 0x180e06184f283a7 0x2d2a370c6ef0de9 0x75454a4aa186a6 0xf825ccc74f121a) (w 0x13ac1e0c3c108c6 0x168c0f785c2975f 0xdcc58f886e976b 0xe1c38e4bcd86e2)) (q (w 0x100c27f471d963e 0x25e238ec1050e3a 0x2f3e43e85df0c7e 0x2f3c3288bc5161d) (w 0x1e6453f8b2d0a5e 0x21d443d880d0fae 0x2f5e5e28b78979f 0x2f1a5e7cbcf0d91)))) (q (q (q (w 0x128c3648377176e 0x29fc2518bd714fe 0x1e6443d8857179e 0xdd41bb880d0fae) (w 0x13fc0858770978f 0x177c1fe89c31422 0x2dc427b480f901e 0x1b024e1c80f10fa)) (q (w 0xacc1348b7186aa 0x45c05786a6979f 0x13fc59180f105b6 0x1142e083e907d6) (w 0x2f3c58d82250b2e 0xcd44e18875008a 0x1cdc3958bcd107e 0x154436386fd0e02))) (q (q (w 0xdd44378bc70a9a 0x21ec42b837706e6 0x220c40687d70f32 0x2c8e36689c38cda) (w 0xaf41c282530555 0x4343b88bb9041a 0x13e41fa83f90216 0x21f4324887f09ee)) (q (w 0x21f2106c63f101e 0x2bdc57a81f51206 0x215c365820d10de 0x2f3c58d420d9106) (w 0x1bf438087370e56 0xa2c1498224901f 0xcd4022880f0527 0x203c38e883e901f))))) (q (q (q (q (w 0xc1c40687d710fa 0x15b42d786be8e3b 0x8942df8415082e 0x16fe19a804515d6) (w 0x2f3c2df8b29107d 0x1c7432986fd0e6e 0x154c2a6880d0fae 0xb4c53545bf8aa2)) (q (w 0x1b2c2df886f15ee 0x2c8c2a6820d10ea 0x1b6c36b866d1386 0x21ec42b83451106) (w 0x18b4360420d83a6 0x1bc238ec3550b7f 0x2c3a407ca7f0946 0x1c744c7852f0a62))) (q (q (w 0x1f5c40686450f32 0x1b240e9887b1102 0xd5c36149c38d9a 0x1afa591c53114d7) (w 0x2c8c378852f0c56 0x2f3637e8bc78e3a 0x20343eb879906ea 0x1b2a5e7c5510aa6)) (q (w 0x2f3c5e68bd78c8e 0x22044e185530aa2 0x20343eb879910f6 0x177435849c383a6) (w 0x270c3688872979f 0x8361a281d3041a 0x287a1a2c9031165 0x1c840cd49c38356)))) (q (q (q (w 0xb341a88b9297b3 0x2e4e030876886a3 0xaca5f2c59f0d4d 0x89c5f3c223050e) (w 0x2fd632086ca97d3 0x2fde05080a50b25 0x2840528a370b29 0x57c2ca4a3797ee)) (q (w 0x2fe60eb8b6c97ef 0x2f5a5fdc3d313d5 0x26c33b4bfd86ea 0x15845a94bff813a) (w 0x1b4c3574c018ac6 0x283c32188e69807 0x75c5294c058d92 0x15663838558980f))) (q (q (w 0xf82383c53909dd 0x1145c24c09877e 0x30360d5858e9817 0x892607caa111e1) (w 0x2d3a608c0970136 0xd4c1798a3b15a2 0x30440ff8729059a 0x249e49381cd163a)) (q (w 0x2c3a5a7cbb11041 0x2c6a5d8c5250a4e 0x1bd4587872b0066 0x1b04568862b0cde) (w 0xdd41b983531476 0x190c58e82cd126a 0x2fc4277466f8c8a 0x19bc4938b4f1637))))))))) (q (q (q (q (q (q (q (q (w 0xddc3648a0f0c86 0xbcc061837506e6 0x225a337c2cd06a6 0x19bc198832f1676) (w 0x303c366837106e6 0xd042ff86ca8cdf 0x1c142828b8e8bff 0x1b1c5ff86f11532)) (q (w 0x2b44166835317e6 0x2e745f788248a0b 0xd0c3658bb302ea 0x18640e685050682) (w 0xbc45fe8ad10c56 0x28ec360871d17e6 0x14161a982cd0662 0x303c28283390fe1))) (q (q (w 0x215459488968fe3 0x15343f8832f0646 0x14163378c0f0a0a 0x19e2337cc03116d) (w 0x2fac33747f18c4a 0x27404d87f08cdf 0x8343378504924f 0x19be5f5886a8a0b)) (q (w 0x2a660db825f0485 0x882337c5050cdd 0xb0c34d4b1d8566 0x2d3e05d80ec9677) (w 0x4ba5c7c4c90a19 0x12f42ca4b9d8356 0x2fc62aa86c897df 0x27404b84191039)))) (q (q (q (w 0x303e36786ae97e7 0x2642608c3c709d5 0x26da609c4fb092e 0x195c2e949b7896e) (w 0x305e35a88dc982b 0xf260cc5551311 0x247260dc015002e 0xb44179491d95e2)) (q (w 0x82c11b4c1d818a 0xc3c1488310983f 0x308e0bd88fa9843 0x6140874c258906) (w 0x30a64868c24984f 0x30a2615c3b107dd 0xb3c3534c298072 0xd645e14c2d8b3a))) (q (q (w 0x1b2c0f58a569787 0x241e0e8890694af 0x18042aa8453162d 0x1a9c2868511077a) (w 0x180622783d6877b 0xbc258bc1830359 0x2e643b24c2f8d46 0x30442d84b998956)) (q (w 0x30ce07482fe9863 0xbf2506c1d91419 0x14ac3614c3584fe 0xf541e68908986f) (w 0x10b41a784309873 0x1a6018802b00d2 0x4bc095817f0361 0xd3e4c2876c8363))))) (q (q (q (q (w 0x138a61dc5e30f75 0xd3c00f4c3d8d42 0x166c2ce86de987f 0x2cdc39181da9883) (w 0x310e162823a8e47 0x310a622c18b0249 0xeaa621c02b005e 0x16a426f4c478356)) (q (w 0x195c5c14c498d4e 0x137626e82f49897 0x1afa626cb4903ae 0x29043c24c4f9892) (w 0x3428e852b18a3 0x260a629c011001e 0x1b243b683791852 0x3431f86570d96))) (q (q (w 0x1e3c008800f0042 0xde456c86ca9307 0x243462bc8fb18ab 0x81c1c2831e98b3) (w 0x31761a986c098b7 0x1b2262fc37b11f5 0x275a630c6450aa2 0xddc54e4c638666)) (q (w 0x31963ff879a953b 0x319e373874306b9 0x2902634c52b131d 0x2e2451d87850a3a) (w 0x2906008800f001a 0x1dc25c4c3b30869 0x343db87ff1482 0x29063d18011001e)))) (q (q (q (w 0xac1928b9d0f25 0xac5ce4c6b805a 0x25843b94c6d805a 0x258c5d98ad108be) (w 0x28ec5e486cb1496 0x1e3c3c480210d82 0x31ac1a9837305a6 0x14cc35f49618ad6)) (q (w 0x29044b08c6498d7 0x1e124b0c7a30f3e 0xa341224a4194f6 0x1b7c0fb81c1061a) (w 0x2bc17785b50796 0x1c1416587890042 0x308462f4c6f8b2e 0xfac36f80b5061e))) (q (q (w 0x1e3c3c4802107da 0xbd40e885af081e 0x1db42cb86a718de 0x1a6c34b849f0bc2) (w 0x1bc4486877b1306 0xd6c30a862f0c36 0x3436186bf1786 0x1e3c008800f0042)) (q (w 0x7a207c3270596 0x44007800d131e 0xd643178c589307 0x1afc56f8ac116c2) (w 0x1e3c3c480210d86 0x86a62cc3270596 0x2a6c21582a70b9e 0x1dd42f684bf046a)))))) (q (q (q (q (q (w 0x31643db86d5081e 0x340178983058a 0xc40158011001e 0x103e4b083390f3e) (w 0xc401584bf0861 0x1dd62f68c428857 0xd3a4c1cc530f6d 0x3c006842d07fa)) (q (w 0x314e018802b0022 0x7c62985e7069d 0x3c006834f8eea 0x3d418747758022) (w 0xd642df4c5386f6 0x74459b84e28b7f 0x34417a83d30de2 0x1e3c3c480210a66))) (q (q (w 0x1dbc56b8bc318a2 0x44007800d18da 0x1eac28e83270596 0x1dd6207879f0eea) (w 0x1b7c07980c50171 0x843538c2d0b36 0x260a628c2cb0f12 0x1dea207c40f0eea)) (q (w 0x1af45ab85990d6e 0xbc4008800f001a 0x1dd619381d70596 0xef4049853909d9) (w 0x343c280d7015e 0xb4008800f0042 0x3122018c78f0062 0xc601883bd89b6)))) (q (q (q (w 0x35c0548c210331 0x1e2401887b7077a 0x18bc37a870b05ea 0xbc41ad878f0d7e) (w 0xc9c5e180210596 0x66605581368063 0xce438a87750062 0xb2c178835b05ea)) (q (w 0x1afa018c32703ae 0x18bc5a483bd88b6 0xc3c0bc86cc8eeb 0x2aec159478586f6) (w 0x18941da83d715d6 0x31443508b570b6a 0xc406880c5026e 0x1ce438a87510f0a))) (q (q (w 0x1dd448686f10dea 0x2f0c17a82f106b6 0xb2c19c878f0042 0x144a018c1d7064e) (w 0x193437e49838902 0x103c018876a9577 0x1e7c008800f001a 0x186c556403192c2)) (q (w 0x44007800d0f7e 0x2ab6320891a881f 0x1e6c181c35f0605 0x2584016802f0062) (w 0x3440eb89248063 0x31262f58c42924b 0x26143e189250f2e 0x14ac4a987b68f87))))) (q (q (q (q (w 0x310c00f86250d7e 0x44007800d0bca 0x3144492876a98a3 0x25643b887c30f76) (w 0xbc4b080310f8e 0x1e7c007800d0022 0x1f0e36889688f77 0x7c03489851875)) (q (w 0x3c0068c6d0f86 0x32c5c840698022 0x2d242ce859b01a6 0xc8c0eb89231432) (w 0xb2c3c787890042 0x31b43db478987a6 0x16c43508a170a56 0x1e5c624801f0c4a))) (q (q (w 0x1a43d583d30f12 0x1dc43cf87bb0f26 0x258401887c712b2 0x3c0068011005e) (w 0x3c00680111482 0x1b344b185588063 0x1e7e2f286b08f13 0x17023ddc59b0015)) (q (w 0xc43d349258906 0x132429184e08063 0x2e4629186c292c3 0x30ee1e98c3d13a5) (w 0x12b21e4c3c91211 0x12ba61ec57908f6 0x133435344af88f2 0x68c2c642d785ae)))) (q (q (q (w 0x314628e86be9893 0x85a62cc0f112f9 0x4144b54c5f854a 0x31c6082897c98df) (w 0x31ce0b6816f0d99 0x1dbc19983010f35 0x34017878318da 0x1dbe0168011001e)) (q (w 0xbec63ac34d186d 0xb401783330f36 0x31de58f80308f37 0x1efc10586490ed9) (w 0x24c08286b5063a 0xdc436686cb0a9e 0xc4008800f001a 0x1dc4198879718ee))) (q (q (w 0x44017802d05f6 0x1e4c63a800f001a 0x1dbe3b787b70f36 0xac01785e5183d) (w 0x29d43d5402b8062 0x1db42f585ef003e 0x44006800f0056 0x1e5e62187a68057)) (q (w 0x1e5c3cdc985003d 0x34549802b0eda 0x1dbc3e38011001e 0x26e43d5402b8062) (w 0x31b43db80690a56 0xcbc0eb87830f26 0x1ffc3b8802b0ed6 0x34008876f0f8e))))))) (q (q (q (q (q (q (w 0x1ad4049402b801e 0x28ec4fb85230ef6 0xc41bf87a306a6 0x3400887ff0ee2) (w 0x29043d3802b001e 0xae0068011001e 0x1a52034c3eb0829 0x166c2da476f896e)) (q (w 0x1924365477b8796 0x286435189228f07 0x1a4436b479383ae 0x137a3cbc3a70746) (w 0x24c3d1c4c90a46 0x3c006840f0d6a 0x1eac3d783d30022 0x43418d409394f6))) (q (q (w 0xac3f08c64881f 0xa2c14486ca8f57 0x88437c873b0566 0x75c3ba8bc315be) (w 0xc0a3d7c78f0042 0x1eda181c02d005e 0xc0c3b887af0856 0x1d2c1bf831903d6)) (q (w 0x44007800d0f56 0x24c3d3802b0062 0x12fc34d43038cda 0xa9c14c87b70daa) (w 0xc640f582170f5e 0x2d5c3a5861506fe 0x165c3ff87710fc2 0x19b418185df0eda)))) (q (q (q (w 0x24c3d3802b0062 0x44007800d0ed6 0x1d4c62683d68063 0x2d2403086a30b36) (w 0x1dc45e1877516ae 0x1b041a6815905f6 0xb4010802f131e 0x24c203802b0f1e)) (q (w 0x1dac018801f0c4a 0xd3c008800f001a 0x1e9c008800f001a 0x155c366400d8126) (w 0x4629386c2801f 0x19da00fc04500d1 0x17844bd40218c86 0xb633e85908057))) (q (q (w 0x1145a684af0829 0xc60688792805f 0x1a60e882cf05e9 0x2422049c37f1525) (w 0x170a17dc1d5039e 0x241a181c1f316d2 0x7f21a7c3d5079a 0x308a0ddc3490376)) (q (w 0xb2c178442b88f6 0x9cc12c467d864e 0x14bc2958abc84b3 0x1a9c35f8adf076a) (w 0x1c600680708e97 0x8f23b5c00d150d 0x343f2423d801a 0x10600680408ee3))))) (q (q (q (q (w 0xfa3c7c00d15c1 0x3401e403f801a 0x2260068088807b 0x2dca045c00d0115) (w 0x345a947a7801a 0x1ebe0068b6e8f57 0x30023dbc00d1835 0x3448e47bf801a)) (q (w 0xc3431f899c801b 0x30ba3e3c373120a 0x9c2dc47e58b56 0x1b542ca47ff8052) (w 0x5c3c04907897e 0x1e0640980150026 0xd641be872f0de1 0x18bc500472f86a6))) (q (q (w 0x247610485d29213 0x12fc2c5499d8bc2 0x280616c86a69373 0x290632e85610939) (w 0x1ae40be815b0289 0x133c598415b8a36 0x11cc0b4807094f7 0x2af62d586a6950f)) (q (w 0x1b0c31583570de1 0xa245eb4ae18d7e 0xd941b380709663 0xc7462f831a96a7) (w 0x221458c88a496df 0x181e30b860696e7 0xbf25ebc2c50d2d 0xe8c35b829712ae)))) (q (q (q (w 0xbfc0ae815f0696 0x20da4abc37f00d6 0x1a8c17a4c01930a 0x3a42774c1b8b6a) (w 0xb3451c8812983f 0x30c08d4a398596 0x310e29186be9847 0x12b2626c6250b61)) (q (w 0x2e4c2564c658eca 0xb3c12281c09727 0x1bd4378800b0e0a 0x31b63e580950f1a) (w 0x1f2c63681ef0015 0x31b63c680950dea 0x16ca63bc62f0d7d 0x6542b94c798c36))) (q (q (w 0x275c068899298f7 0x2ec3b549938666 0x156c2c649d78602 0x31fe05280a118fb) (w 0x11ee23d84870ce1 0x1674299826b13e9 0x1b0435f85b90b36 0x27d61e989d31876)) (q (w 0x209c640c6251885 0x21c4838c7f106e 0x152c05080850106 0x16445a3869a9907) (w 0x185431288370daa 0x284641881f13ea 0x206c2a580a50146 0x99c33949f5900e)))))) (q (q (q (q (q (w 0x1b2a641c62d0d82 0x269a642c64706f2 0xf3c26f4c8786e2 0x14d436143cf8a66) (w 0x1384061812e9913 0x152c63f88270a46 0x27c0428083010e 0x209a4fac9f50142)) (q (w 0x21c264854b18fa 0x29405080850106 0x640a249f593ea 0x1c745d88ae098fb) (w 0x1f2c04a87489917 0x2543c686fd1916 0x206c36a88370f96 0x1145d14c8b946e))) (q (q (w 0x322c549880b066a 0x27c40989c3100e 0x2140438c7f104e 0xdc432386450106) (w 0x1b24321882f0d9a 0x2994052858d0a9a 0x20dc369883b0142 0x322e51b881b0daa)) (q (w 0x323629385251219 0x20cc6458a4b14bd 0x2842c6854d141e 0x1b5441b8a65014a) (w 0x209a52fca371036 0x1adc5bb4c8b8d72 0x20cc31f86130bb6 0x1fdc50786c9088a)))) (q (q (q (w 0x261431e882f07fa 0x21403280670cda 0x21c63f854d013e 0x299405080a50b1a) (w 0x27d44118a5f103e 0x8c24faca3714b6 0x1ac40f385e50436 0x741df84fb0f9a)) (q (w 0x19c27584ef07c2 0x28c04f808500ca 0xf0c1f147cd8a96 0x8e40e181e6946f) (w 0x1ad44134a5b8476 0x29960e181e494bf 0xbf263fc52113b5 0x32461a68c8f8396))) (q (q (w 0x186c2cc89f70b66 0x20dc2ee8a609927 0x274c40f4c958c4a 0x1a6c34e86150bd2) (w 0x18fc32188370da2 0x165c40d80a50146 0x28450483aa814b 0x261441b86d10146)) (q (w 0x137a052c0a51036 0x32544fe4a09959e 0x27d441580a5105e 0x20bc3e18c00814b) (w 0x3002514c81b1452 0x3b2567c81b0da2 0x6c3ea4c018036 0x20bc56786ae8fab))))) (q (q (q (q (w 0x13ac1e38b4c959f 0x1ac440385e51016 0x152c0528823148e 0x27d441584a9159e) (w 0x207c40d86d1106e 0x2d244054a479452 0x3b41e38a1f0f9a 0x27c03184ef09d6)) (q (w 0x19c2a587d50142 0x21c04280831772 0x2b3c3578a47192a 0x18e51480a51046) (w 0x297a033c5970b61 0x20cc59680a58a9e 0x1e3404389db1646 0x1f2c04a80850106))) (q (q (w 0x14ac40b89f51056 0x322a2a5c9f51056 0x21c1b886cd0a9e 0x27d441580850106) (w 0x2842a5835f0746 0x1b322a5c81b0146 0x21c1d18371014a 0x28c05080850106)) (q (w 0x20cc40d89f51056 0x29636189db069a 0x208c052851d1861 0x20cc30d85990a96) (w 0x29429088270d6a 0x21404389f51056 0x292409240a58106 0xbd41a680c30746)))) (q (q (q (w 0x28c050809f0cfa 0x2c7c409454b8596 0x4923e6ca390596 0xdc407883a3156e) (w 0x8c40f5830d0622 0x152c0e581d71016 0x1f3405180a1013e 0x2945dc83271036)) (q (w 0x20ec04380850106 0x152e510881300c6 0x28c050837f0745 0x314c64288fa8f9b) (w 0x1f341d488131472 0x1b04297834d121a 0x19b4312898f0dae 0x28c05080950f1a))) (q (q (w 0x2f0c56f881b0f96 0x2ee44fa882b0666 0x21c0428083014a 0x315a3eac0631076) (w 0x204c411c2cb18a6 0xd3429787cd121a 0x2543c686c10d7e 0x20ac56f83330f96)) (q (w 0x254411482793ea 0x18e2411c3330f96 0x20ce32986cb0522 0x16d42e281d103f5) (w 0x12b45d1840d0816 0x6542a985770d9a 0x20bc3f2883311f6 0xdfc3e68a93069a)))))))) (q (q (q (q (q (q (q (w 0x1da439688231026 0x18bc03086f9121a 0x2543c687d5104e 0x2b7c10e881b0f96) (w 0x152c40383331786 0x2945dc89f51056 0x20ec04380850106 0x290c36047cd80c6)) (q (w 0x20dc2f08a610fab 0x1b241b8882f0c8a 0x1f342a889631312 0x206c05180a1102e) (w 0x20da050c9f51056 0x204c32289c90bc2 0x262452586c9105e 0x20ac051809f0aa2))) (q (q (w 0x31447f47cd93ea 0xbd43bd81b317fa 0x72c0f3881f106e 0x27244f485e70bc2) (w 0x27c04a80650f1a 0x201c19987cb0146 0x2945dc82cd0a96 0x2a7404380850106)) (q (w 0x18c41d80a10f9a 0x6ea032c9f51056 0x1c0438b872b02e2 0x2bd42a78ad911f6) (w 0xdcc5258905061e 0x25441780651026 0x2a74166821d0f96 0x2945dc833313ca)))) (q (q (q (w 0x201c04380850106 0x20ec05087cd0a96 0x1964fa882b00c6 0x1945cb88330df9) (w 0x1e340508a9d0f9a 0x27d441587cb012a 0x21404180a51772 0x186c6364065810e)) (q (w 0xbd413780cd018a 0x74c35283b505e2 0xccc2cb830313ea 0x24e422e854b100e) (w 0x28bc0eb80631076 0x2945dc80651016 0x27e04380850106 0x12b40ca85530aed))) (q (q (w 0x1dec2e08651165e 0xb4436f87690762 0x30b435386f100c2 0x1e3456f8bc3130a) (w 0x27d441587cb012a 0x11742cb854b100e 0x202c51781d71272 0x20c0528bb900ca)) (q (w 0x27e04f8087010a 0xbd435380c50f75 0x1bd461681d70f96 0x2b7c032880b0eea) (w 0x152c40383331786 0x2945dc89f51056 0x20ec04380850106 0x2863c6809500c6))))) (q (q (q (q (w 0x1dec41b8a33103d 0xb445ab800b0c4a 0x30b437a80a10d46 0x1e3456f8bc30eea) (w 0x27d441587cb012a 0x2ee4032880b03ae 0x21c0428083014a 0x2baa04fc09f105e)) (q (w 0xf5c312804517ce 0x18437c87530e76 0x9bc22e83b5019a 0x16d417882f5144e) (w 0x27c35086a516ae 0xccc032880b03ae 0x2543c6854b100e 0x2945dc80631076))) (q (q (w 0x18e04380850106 0xbfa032cc1113d5 0x6d42d94083869a 0xb2c18840858b3a) (w 0x25600e83e4810f 0x27e00c81c30ed5 0xc12050c2030631 0x29627380a38186)) (q (w 0x30c20ddc1c503c9 0x99c110454b8b2e 0x3a4180478d84d6 0x1f2e2a889888f77) (w 0x10aa3e6c35305e5 0x645b74807921a 0x3b2405c76b13ae 0x41418e40ed8032)))) (q (q (q (w 0x153c29085709027 0x206e1b98af4902f 0x25d23d5c0150f55 0x543b8481f80c6) (w 0x208e0318013002e 0x5c3b648279376 0x1db603180150026 0x962415c0bf184d)) (q (w 0x124451b4259838a 0x20de14f8b76905f 0x18020dfc263037d 0xe461242638766) (w 0x10ae04e842a8c03 0x282a41dc65f1339 0x166430349758b3e 0x26763dc8b2a8c0f))) (q (q (w 0x19ba4ddc09914a1 0x9c1a7466f85ba 0xbee01382fa869f 0x2e62397c35b0e5d) (w 0x24433349e5813a 0x187c50646658cca 0x27a62fd89ee8ccf 0x14120e9c2dd03a5)) (q (w 0xb4c3e34505843a 0x1eae03187aa8f8f 0x1eaa4f7c10d09f1 0x13411c49f5854e) (w 0x2836026823a9417 0xf92510c18b0931 0x28a6216842f08d2 0x13e2519c2070631)))))) (q (q (q (q (q (w 0x148c46a4a378206 0x1eda51ccacb1196 0x512521c0630026 0x18944534a47817e) (w 0x29460eb885a9493 0x297e43882d310dd 0x1df2530c2130631 0x1b2428582950902)) (q (w 0x14ac4ed4ab78d9a 0x2b3e10985d29597 0x8da56cc3e912e9 0x8f434d4b2b840a) (w 0x2cbe03185810352 0x21c25bbc9851101 0x3ec0444b97841a 0x2ee63508a169733))) (q (q (w 0xb4c18a4be7989a 0x12245dd431586e6 0x304608480889777 0x662612c5ed0d3d) (w 0x666288850b02ea 0x164a613c7050de1 0x7dc0ed4c318356 0xb4c5864c5783ea)) (q (w 0x31b636a8bd6961b 0x282a645c32d10dd 0x192443f4a0b8bda 0x325e1fc84f6992b) (w 0x290264cc15f0359 0x1632520c403096e 0x291a346c58f0d1a 0x42c1904a47830a)))) (q (q (q (w 0x24c62f389309937 0x327624883c30889 0x1c3a64fc6d11501 0x151403847098e12) (w 0x43a650c0630a86 0x329627c8ca38176 0xc742eb8a210ba5 0x19ec0164a2180c6)) (q (w 0x19ee07282fe805b 0xa04653c27f0609 0x9f40b4836c9953 0x30cc180800d1957) (w 0x18c5a9400d80c6 0x25a6367896896a7 0x163c2c9846b0985 0x32be13e81e6995b))) (q (q (w 0x3263cc59918f1 0x584619400d81d2 0x150429f80709963 0xfec2ea4cb380c6) (w 0x7e265ac5df0cba 0x319a0fcc4cb099a 0x18c0384cb784de 0x1266031849880e3)) (q (w 0x13a028c06300a1 0x18c11e404f80c6 0x5e0318016847b 0x52009c0630025) (w 0x18c3d3401580c6 0x1ebe03187ae8f4f 0x1efa3dbc0630f6d 0x18c54347bf80c6))))) (q (q (q (q (w 0x1b2c4b1877c80c7 0x2a1e1bf83188efb 0xd861b1836100e1 0x5265cc68f0b1d) (w 0x149c487425384a6 0x23ec6468ae09977 0x1b344b185570dfa 0x2b82646cbfd0e3a)) (q (w 0xddc38e8bb10dfa 0x2fc63228bf09763 0x2ec65fe8c8d1762 0x8f2646c1df05f9) (w 0x80c01f4cbd8a8a 0x165458b858a997f 0x21141968886962f 0xdac1b480709983))) (q (q (w 0x1a44343828286d7 0x2a144d2881e9987 0x33164098105163e 0xb1a55dc64f1575) (w 0xaec34c4cc78532 0x233404988609993 0x332e456889d1116 0xb1a666cca109dd)) (q (w 0x1141114ccf84ee 0x11408b4cd1866a 0x1ac0f24cd3866a 0x16323b5c76b01de) (w 0x3356036815f0986 0x12be20a84af0831 0x335e10987af09fd 0x100420180130081)))) (q (q (q (w 0x336e39386f499b3 0x337632e865f1485 0x337e33186611485 0xc72670c01519b1) (w 0xe1c40f83851486 0x339614d869a99c7 0x339e481848d0fed 0x1784674ca211525)) (q (w 0x10042ed4ceb8416 0xe1c1c28ce099db 0xe1c1904ce18806 0x197c00a4321821a) (w 0x102677c5db0cba 0x82c4984cf18802 0x33d615c823099e7 0x326a67bc57d09d5))) (q (q (w 0x85264dc0130426 0x4c409a4cf9854a 0x33ee0f18304826b 0x164a67ec2db0d4d) (w 0x11bc1b54cff897e 0x2cae0ef8b2a9a03 0x19ee038836b0cf5 0x290a681c4610789)) (q (w 0x8e2682c6590cb6 0xeaa683c2c50bc2 0x342e15c8d09870a 0x170a5f7c6d517dd) (w 0x30c2325c1f30c96 0x1bc1b74c318daa 0x148c46b4d0d80da 0x344664c858c9a1f))))))) (q (q (q (q (q (q (w 0x22c2689c4570ee5 0x345635f88ad0a56 0x23b268bc5990b69 0x22d268cc8e913c6) (w 0x186c5ab4d1b93d2 0x21fc0eb88689a3b 0x146a68fc5b513d2 0x348e0a28d218aca)) (q (w 0xbf2692c41b09ed 0x278c4664d2786d6 0x34ae2cf85c29a53 0x16d24cbc2cd132d) (w 0x118c6914d2d8396 0x7400c83e100da 0x512691c08f0d72 0x784038415d82ba))) (q (q (w 0x229a697cd2701d6 0x34ce4518d31930a 0x159427b4d35841a 0x348e691841b1a6f) (w 0x34e60c781870a35 0x1a6a69dc54d133d 0x34ec28d4d3d8daa 0x1b400c81451a7f)) (q (w 0x741f2891f1a72 0x35062828882828b 0x13ba0a2c6b90289 0x273469d851b02ba) (w 0x51404680191a46 0x1ad44e641458d6a 0x350e0c781870a36 0x348c6a181450029)))) (q (q (q (w 0x348e0f08282828b 0x14a0a2c6b90289 0xdb26a2c41b077e 0xf9a1b6c06d00de) (w 0x23c21f3c42108d2 0x83444c4d47930a 0x352e36e86ae9a93 0x4ba6a6c9c50d81)) (q (w 0x353e05f882b02ba 0x34fa05ec0bd02b9 0x146427b415d923e 0x22e20aecd4502ba) (w 0x11a4260451991e6 0x27ac4534d3f8842 0x186c5ac4d51914a 0x354e42d887116b3))) (q (q (w 0x13ba6aac20d114a 0x27346abc51b017a 0x35660ae8091011a 0x346a6a1c08f1a85) (w 0x34fc34d86db0bba 0x3564048855b078e 0x350c1c882a90536 0x176c27a831c9a7f)) (q (w 0x13ec085808a9ab7 0x17c2045c41b07b6 0x1b746ad808b0d5e 0xa946ac8d3f0ab6) (w 0x5141c8838d0552 0x102045c15d1a86 0x13dc521810b07fe 0x350c1c2815d89f2))))) (q (q (q (q (w 0x5c009878e8dbb 0x1b742b28ce29a7f 0x325664a887c8dbb 0x35626adca5110e1) (w 0x22c36e83931a76 0x22e35c8d43028a 0x51645a87831165 0x21b236ec9770f21)) (q (w 0x216a69dc8a91a82 0x23aa5b9c8a316e6 0x1ad40454d419a8e 0x350e53185b08117) (w 0x186c45a4d47938a 0x35764e286be9ab3 0x13da6afc0910725 0x22c2378d6197aa))) (q (q (w 0x35961b582fe9ac7 0x358a672c2a919c9 0x21ca045c08b0a2a 0x3040444d6386a6) (w 0x357a0c3c18b030e 0x1e0c4664d5f811e 0x14f40384d67919e 0x22a451d88829ad3)) (q (w 0x35b60c58a429ad7 0xa86150829b0505 0x12726b7c5e907c1 0x19244764d718aba) (w 0x19044734d7391d2 0x22d26b9cd730c86 0x14e42024d7593b6 0x35e652384f89aef)))) (q (q (q (w 0x35f62378d7b8a36 0x34941e083e100da 0x16340be8d569aff 0x38c01e417d8a36) (w 0x360618d8d579a5e 0x360e4498aed153d 0x1f1c6c2c9f11149 0x35e26c3caef1b06)) (q (w 0xf041f0851b00da 0x3626210858a9af3 0x84454784f519dd 0x15942b38c9b0f1e) (w 0x360c1b98d849937 0x17dc64d8cef8d9a 0x1eda64dc3c70a9a 0xf8c27d810b1466))) (q (q (w 0x178467785650ace 0x326e2a683c71936 0x298c2da81cb1015 0x346a6c2c3c71aaa) (w 0xf7c2778d551b02 0x23e428a83c71b0a 0x106c2ef85ed19de 0x153404583c71936)) (q (w 0x2f743c74c9b9afe 0x13ec3f48d559486 0x34f26c0c5650ace 0x326a6c2c65f057a) (w 0x222a64dcd7f0ab6 0x355418d4d7f86e6 0x297e53c8a5e9aab 0x1e3a53cc3731221)))))) (q (q (q (q (q (w 0x363627d8d8b8176 0x228a6c7c353068d 0x36461068d5b1272 0xdac0388d230111) (w 0x241a6c9c0eb01c6 0x1ad464d4d958346 0x176c4e587709937 0x17e420d87d90032)) (q (w 0x348400a49cb8be6 0x291c0964d21817a 0x247c211851b02b6 0x6340c1812c82b7) (w 0x3bc5728d2102b6 0x247c20284230ee2 0x56e20d83e500da 0x272c0ad80191b19))) (q (q (w 0x56e2fc841b0be6 0x60e1e3820d1aa1 0x6ac18d8d871a75 0x146c2c686d9148e) (w 0x106c2f983c71b12 0x108e48f85f90842 0x208c3b8c21319dd 0x108c2a6855f0aba)) (q (w 0xf1c2ed815b0306 0x10142fc841b0be6 0x17e20adc3e500da 0x56c31f896d1a4a) (w 0x36344da8ae482b7 0x153428a8a4309de 0x349427d85670aca 0x56c2fc841b0be6)))) (q (q (q (w 0x35720adcc9b0116 0x153467741838a3a 0xfc05d830087cb 0xc6c18c82290406) (w 0x13dc6c083e48453 0x14566b986c88847 0x108e6a283c70845 0x33ba411cc5d10f5)) (q (w 0x17c46bc854d1526 0x261445b49cb878e 0x2ec65f4a479166 0x225265fc31b0632) (w 0x91c0e44d21930a 0x328c073807103ba 0x2ec3db82011b02 0x13ec2b385651b1a))) (q (q (w 0x106c1ef84ef09ee 0x13da123c4231396 0x78c17e441b8ab6 0x56c0c182468847) (w 0x2220adcc9b0116 0x28ec44041418282 0x7740e44183914e 0x1ede19382f2848f)) (q (w 0x4c3b680150f35 0x228c52588908edb 0x225452588a68f37 0x21024e5c79b0c86) (w 0x237a64dc3270666 0x1ad40ad4d518a56 0x35e6169889682b7 0x361e271815709bd))))) (q (q (q (q (w 0x1e6266dccdb03b5 0xa341214935926a 0x19c26c4c3470686 0xdba6cbc67704d2) (w 0x2d7445b4d9984f2 0xf401f831e96bb 0xb4c1958a78807f 0x29e650788a6863f)) (q (w 0x146a4e5c9cb0d91 0x22726cdc18d030a 0x367e4508d9d8a56 0x220205fc0bf0079) (w 0x163a6d0c8a70cde 0x29e44524c999932 0x317443e4a79956a 0x19244594da39146))) (q (q (w 0x2d743644da5916a 0x369e6b1889896bb 0x2b6427b4da98d86 0x36ae29588e295b3) (w 0x159465183e309f5 0x36be6bd8dad8ace 0x145c04784891a21 0x19bc4394517939a)) (q (w 0x28944374d119132 0x156c0be4db190ae 0x2f6c6d6851a9b67 0x36d62a68a789b5b) (w 0x17a41e386b51a8d 0x14e0ad80530bc6 0x35cc28b896d02f9 0x35dc60f84210d6a)))) (q (q (q (w 0x56c60180530e0e 0x300c0ad85ef1a22 0x11a46d9417d82b6 0x5f4210c3c107c2) (w 0x56c60780531aee 0x5f42f1842082fb 0x5f60ad80531aee 0x10860be8d4b02b5)) (q (w 0x9dc1d18d93035d 0x3ac03882fd04e6 0x5f404584ef183e 0x108402983df06d6) (w 0xc140f08c3e8a2f 0x1f7428b84e91966 0xf7c0ad85ef06d6 0x17bc69a842100a6))) (q (q (w 0x36ba210c17d02b6 0x17d42778c1f0452 0xf041f0806d08de 0x13ec08e83a28453) (w 0x15943b683e30572 0x32fc6d68d7b0ace 0x34346a585f509de 0xf84036846f0452)) (q (w 0x14c04584210782 0x43a114c17d02b6 0x15941f184fb1b02 0x13bc0718d7b0ace) (w 0x1b41e0836d1866 0x17a46b788fd08de 0x108447e8d488843 0x14c04582290bd6)))))))))) (q (q (q (w 0x362a0bec17d02b6 0x8a618d83190422 0x1ad41148db51af5 0xf84036846f09de) (w 0x5f42f185dd0782 0x14e0ad808b00a6 0x243a0adc0c309c5 0x14ac467417d9066)) (q (w 0x10861af8c328453 0x2342029c6b900a5 0x9340e444e99b56 0x125c24d85da8a2f) (w 0x224c0eb867c8e0f 0x1db6477887f10d2 0x1f76246849b0d35 0x221c61fc32b10b9))) (q (q (w 0x34460eb886c997f 0x22da6a3c2070555 0x21826a4c8b5141e 0x279a6b7c87703ae) (w 0x369436449e78c2e 0xea415e80169aef 0x1e5e3cb86d50aba 0x159c00b8a3319dd)) (q (w 0x1ad42a685f70aca 0x364e195888a9b03 0x5c32f87710bb5 0xefc6c085650ace) (w 0x22c1e386b50a9a 0x3b8c0530d72 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,14647012050793696116740),(6,8154420259462921494681),(7,6107414559),(8,6107398173),(9,113261375897747),(10,113261375938718),(11,113262785314974),(15,3800358079344857653273),(16,62129319837744),(21,1085498367583641769),(22,72846599242925462586622112),(23,831929559864841930209755471897),(24,3136275286093304504345),(29,13423149193),(30,106663500767378),(31,873802793596764306),(32,109414427410578),(35,145138219417609),(36,145140366901257),(37,145140367032329),(39,11275534473),(40,13423018121),(41,1062977619862528194),(45,1677910021),(48,15089778950057228369924),(49,130306960498860),(50,120960574169195),(51,7248601156),(52,30789882634260),(56,13691617436),(64,14942214005766452543494),(65,12147916861),(66,7248076835),(67,252231819259592726),(68,106663500832914),(69,1062977619862528191),(73,1040437629345521833),(74,116561924366499),(79,954862638013374616),(80,104465886945443),(81,103366241058837),(82,6936791013413473656900),(94,102265185853589),(95,106663500800151),(100,16118613646840965749856204609550336004),(106,10182836931263069331474),(107,10182981046451145187346),(108,10182981059645553156114),(109,10182981059645553180693),(118,810737553594581141),(119,954848893111279762),(123,1252017190694215698),(124,1252030385236402194),(135,819742003801809042),(154,15121510078609214046209153087049875460),(160,986394981894971547),(162,128658297061438),(173,81919321194564),(174,999899734268461214),(184,1270064574820999191),(190,2089281330793464594269274963492868),(193,1080966177230815324),(195,873803341943267476),(204,698225990808482368784529850389),(205,1297089471455674396),(214,864779649745649816),(215,1008894837821505688),(216,8265006121922510094472),(221,94569476980901),(223,1342132618984276011),(233,123156577083445),(237,10773132750418941878306),(242,94569275629730),(243,98967590576290),(244,98967590600869),(252,2089298664070889265111775794298884),(253,10846928735012546469922),(254,10847144907794660253730),(255,10847144912193109418018),(262,123157383282747),(266,819750800968704162),(267,1035923583082487970),(268,1035927981128999074),(269,1035927981531652258),(276,1053958868151574621),(277,954869236425367636),(286,132507057873052),(291,779216205366214819),(297,1058459173606678686),(300,102266259726501),(305,1459212463790161989),(329,499930348118155272),(336,8707723493685574607012),(344,1369121227842879528),(345,1369155862660497452),(346,1369155862660481064),(355,1080961229026328744),(356,1080969475564863656),(363,53881774465043),(381,188186834760201105790816354310),(385,3800470662737129971748),(394,32439284318230),(399,544992183720534057),(400,106115154362527),(418,122059281137766),(423,210470662604424519479910858758),(424,382838407476576285),(432,112163139592379),(437,112163139592373),(438,112712828297402),(454,105565935583414),(455,1564831),(475,45084607799346),(478,7248388165),(480,13624737989),(484,115708633899865784369771796588578694283268),(487,46734747738185),(491,11953868503918762827842),(496,112163609419970),(497,1035941177416278210),(498,1053964920834932804),(499,128107333427397),(503,1468216364308684866),(504,1468229558850871362),(514,121510263562434),(516,3579091728801565548576),(519,12752183455),(520,925756),(525,15101288646),(528,959372836052836505),(529,103366241132713),(533,14462675240287337824262),(540,932357836096700611),(573,62129655504975),(574,663631),(588,131404995747998),(592,2292152470062705267505270049783812),(593,53332622811209),(595,1044957722989633672),(597,12396644407632502292552),(598,12396716465226540220488),(599,101553901350688712183808008),(608,1008921229322191048),(609,1080978823360118984),(610,1080987069898670284),(611,1080987069898653896),(617,14757800629119163580434),(621,46734814511125),(622,28110661563311823107014692),(628,1080987070099226717),(642,1080962870575276073),(650,131957100691550),(651,842268249215500451),(652,1116998272919437369),(677,120960574128231),(684,237713202851774099552966148102),(735,7583735853),(748,7248552027),(767,4021872127317698371634),(768,14462675234789779685392),(769,120960574849045),(770,90069069184355891866329122),(771,62129789821002),(782,7181344845),(795,16108069098),(796,7382818854),(805,481941791554527273),(818,131957436268774),(819,7181082669),(823,131952670105653),(829,918840439003775129),(830,544968543952085028),(838,8892398120349648781472),(853,140754200355017),(878,10201006085),(879,14351864145614343290884),(880,9777116656828877504516),(881,14499438098204019703812),(882,1769969080590188548),(883,14794631044877875544068),(884,15089787958356128956422),(887,3252489),(888,14315015698961427202052),(889,2251612414492149176145620611678212),(890,14610163604140780027908),(891,120408737923126),(892,14942204997467551956996),(893,14647120164676906270738),(894,14351918195407746891782),(895,905316444572688532),(896,14610172612439680614406),(897,14351972259497553444882),(898,3186987),(899,127008559980710),(900,2285845),(901,3252501),(904,151098332143503642042877495923767377002502),(906,3186971),(907,3219739),(910,7583785005),(913,1724210330074572507794143667339268),(914,3219749),(915,3252517),(917,3252519),(919,1541619128760588146333754964705284),(920,3219755),(928,3219773),(930,3219787),(932,193137688850243785514731831302),(933,17946565859419652979909179242897866756),(935,3219781),(936,3252549),(938,3187015),(939,3252551),(940,3285319),(941,3187019),(942,3219805),(943,3318091),(949,64079746917623837158973586),(950,74962034712087604405026876),(951,77380144857966264442429647),(952,614091105974093061872072327365),(953,1947341606001797778061369811271684),(954,5167816745),(955,8892199942722308874400),(957,4899495972),(958,277330609097560008754959876102),(960,927841590474686518),(961,7181492286),(962,30790016974879),(964,29017540363932835590045702),(966,274750366615412774),(967,13020446866),(969,3136275286093304504340),(971,337600155705297601450583049531207915405470),(973,1035930181091246174),(975,16711999657),(977,6107603012),(979,69823546580903520151781526),(980,188421),(981,113261375971486),(983,8523292078996651827358),(985,59380540481577),(987,4464382312055480664084),(989,117110136406169),(991,1013432523383169186),(993,136905372541121),(995,1040440369533616183),(997,6913007695),(998,265743167897616404),(1000,16711999689),(1002,869299193499615340),(1004,99517077930132),(1006,9445818463006825767088),(1008,32439351549993),(1010,490946789235949621),(1012,12752183443),(1014,14295793821),(1016,7583957040),(1019,7859249834636969795720),(1021,7859249836836194402440),(1023,884741),(1025,1053954476615459010),(1027,15786225513309700026372409321471393796),(1029,69521056871586679282237592),(1031,117269383594347829699674116),(1033,12282282137),(1035,6510305360),(1037,32439351566374),(1039,113262516822174),(1041,1008905279826034747),(1043,8781695141206379839646),(1045,100065961246871),(1047,126457461932231),(1049,843823),(1051,102266125508775),(1053,132506654728361),(1145,864791196093849657),(1146,117111143178393),(1147,99517145047188),(1148,13289054361),(1149,14462598659850004201478),(1150,16712081601),(1151,1582191371073917402547305542893572),(1152,1008922878186094661),(1153,15503966409),(1154,7382458423),(1155,8892344074403931758752),(1156,6577299529),(1157,188181697009966716149051817988),(1158,14499483139698522718212),(1159,1582216129875072045039775274549252),(1160,3800308533151081578537),(1161,81919790981202),(1162,2711877),(1163,7382851658),(1164,905316444572688534),(1165,62129789820970),(1166,1071984270166581417),(1167,14228742341),(1168,7248601124),(1169,53881774612516),(1170,495452590437032015),(1171,925713),(1172,5302198277),(1173,136905372786913),(1174,6107602949),(1175,12281241623),(1176,127007083274406),(1177,15503794326),(1178,98959805005829),(1179,1157531219254321300),(1180,6912770084),(1181,843781),(1182,495452590436900937),(1183,6510305340),(1184,7584145470),(1185,9445818439364976648352),(1186,1826878),(1187,1499286),(1188,120409812099222),(1189,127005875314838),(1190,778263),(1191,6510305342),(1192,6510256133),(1193,136904768757953),(1194,127008492773526),(1195,7121289991998452179101),(1196,106115422920868),(1197,120960574922947),(1198,9445818439365110866080),(1199,7584145444),(1200,6107602964),(1201,647230),(1202,120960574922953),(1203,127008492822678),(1204,136905372737737),(1205,15101288598),(1206,1826926),(1207,6510207008),(1208,140754200436967),(1209,100063678734341),(1210,7181492294),(1211,3758301189),(1212,130857454854345),(1213,1071984270166646953),(1214,106115422937238),(1215,508967237945073719),(1216,6912786470),(1217,4095600572761775923226),(1218,925799),(1219,1884165),(1220,6912983119),(1221,7584145502),(1222,252231819259576340),(1223,925788),(1224,1035941177416278213),(1225,4464494909193460293657),(1226,508960090515644448),(1227,34088820318234),(1228,15704367109),(1229,127005875265686),(1230,569483248557709473859642834972),(1231,1564766),(1232,132506722296015),(1233,122059683864726),(1234,123708951306390),(1235,1957950),(1236,100616656674966),(1237,103366241083555),(1238,8560077473055761522824),(1239,123709353992388),(1240,9445818439365111021737),(1241,959366237170901142),(1242,1957982),(1243,1153054010859290831),(1244,9445818456959444811977),(1245,23575750731575332442406918),(1246,9445602263833278406807),(1247,2693476858882863341588),(1248,2693463348083981230100),(1249,1013416031312617608),(1250,16108044397),(1251,1085495069048692899),(1252,8560329682332281020552),(1253,1080990366889853022),(1254,128656686538949),(1255,1548401),(1256,136905372786881),(1257,59380205264969),(1258,7584178268),(1259,954862637811957911),(1260,270248416993779748),(1261,876636),(1262,9445602257235134496829),(1263,414377900465627161),(1264,1071983718397690025),(1265,7181492262),(1266,17946525262416725070387565329289281540),(1267,62129588412489),(1268,15435915332),(1269,7584178244),(1270,8560226109437932544153),(1271,14899667103),(1272,876612),(1273,12148047980),(1274,131405465313438),(1275,876604),(1276,1724210337328127398455371941068804),(1277,12148047979),(1278,7248552021),(1279,7181402172),(1280,53881573171235),(1281,117111142907997),(1282,508966138030923824),(1283,508967238280945737),(1284,59379802611780),(1285,8892235963821471350937),(1286,8560194570494699405465),(1287,7584178270),(1288,1044962120432017571),(1289,1071983718196240547),(1290,436900846270406681),(1291,50583239802953),(1292,252230719546662932),(1293,1548380),(1294,60480052191267),(1295,100616052613256),(1296,1044962119962255526),(1297,508960090515800137),(1298,495452590436704297),(1299,3136198723250170396697),(1300,8560244123836442230920),(1301,15905603652),(1302,633898146676333506727967891529),(1303,59380540547113),(1304,7858754358953634054180),(1305,104465886994601),(1306,9150666052577101668520),(1307,14899470489),(1308,123159933780061),(1309,6174498869),(1310,1810545),(1311,959366237170901128),(1312,1085494518890488010),(1313,113261375897751),(1314,9445818464105330507885),(1315,16108011712),(1316,131953878474810),(1317,6308716599),(1318,7181492318),(1319,9445818463005818880111),(1320,837761893560393765),(1321,7584178212),(1322,50583642480713),(1323,12281823271),(1324,123156108107928),(1325,8560099994902725992584),(1326,1071984270166532259),(1327,102266796671027),(1328,127006345191599),(1329,15705358435),(1330,94569275646117),(1331,122059079803039),(1332,6912884786),(1333,6174498845),(1334,46734613487686),(1335,50583239729172),(1336,12752183335),(1337,62128984334409),(1338,62129319878729),(1339,7584202832),(1340,1080992565913108574),(1341,14647124667723489001476),(1342,50583642480708),(1343,6510329885),(1344,140754200436905),(1345,59380540809289),(1346,106115154305177),(1347,106115422937254),(1348,1004408282839204014),(1349,1157531219791372454),(1350,72240328331501648645210266),(1351,1040435979809480854),(1352,32989308706842),(1353,127006345191593),(1354,97926976263849039387459588),(1355,508967238280912973),(1356,1342130966160039973),(1357,72846562326919315621159088),(1358,6510043167),(1359,7248633924),(1360,66524413337641),(1361,1058459725174702275),(1362,14899863747),(1363,140754200109225),(1364,16711753897),(1365,1548396),(1366,7584178218),(1367,1622111),(1368,131955623256148),(1369,1153027620231053373),(1370,1080992565643952187),(1371,18611342128974990463307539328226426886),(1372,7382769755),(1373,14352066847730554765318),(1374,59928887050277),(1375,9445818463007429746864),(1376,6510010399),(1377,9445818460807802511536),(1378,130857387548838),(1379,62129789739081),(1380,9445818464106941358256),(1381,7181443157),(1382,7584178236),(1383,1071984270166646959),(1384,418867204697006109),(1385,30789882757149),(1386,105565330595899),(1387,252230719546564633),(1388,14899044455),(1389,1053965472737607773),(1390,6174449693),(1391,6509994013),(1392,117269973881143292569190404),(1393,122609439637699),(1394,1071983718196175011),(1395,131403384914083),(1396,1008928922883293336),(1397,4464440855001540362265),(1398,128655075156022),(1399,819747501359702073),(1400,117110941851805),(1401,104457228713991),(1402,279255616248537126),(1403,819754099503210553),(1404,864790095776915513),(1405,126458065084500),(1406,50583239802957),(1407,188180185373013794954013704196),(1408,53881573171253),(1409,12752183319),(1410,6510329873),(1411,3468397758508429402131),(1412,109958746873863),(1413,1703910586891928834940339568640004),(1414,58829375496247),(1415,1582216135013560243774555336785924),(1416,1008921229187940551),(1417,9445818463007428960337),(1418,32439351566358),(1419,77379554481075716596400280),(1420,58830784749609),(1421,117107920953397),(1422,752701395874702942785895710756),(1423,12752183449),(1424,1044962122177134793),(1425,6510043165),(1426,53882177216562),(1427,58829979541554),(1428,14899667097),(1429,8560329681232299581576),(1430,240188780772591354450844631044),(1431,5192893617573520432040601749684385),(1432,7583703087),(1433,53332421550153),(1434,436900846606327881),(1435,14351949740946371952644),(1436,436899197338689561),(1437,77380144857966262831554733),(1438,3136320322089578283044),(1439,1080992565509873716),(1440,1080990369439408224),(1441,62129588101175),(1442,1085496718383702214),(1443,1958111),(1444,59378191736873),(1445,544968544220520489),(1446,360328106927792153),(1447,810733705035440277),(1448,2693476862731758125081),(1449,112162871140533),(1450,77379480572492335946268831),(1451,59380205002793),(1452,7181082665),(1453,131957100380271),(1454,131956831944798),(1455,59379332751396),(1456,6510313551),(1457,50583239565331),(1458,132043682994921191422674445203847115751428),(1459,810740300024062005),(1460,499930348118155300),(1461,136355146301539),(1462,30789077336081),(1463,1035928530884771990),(1464,7248240685),(1465,8634112156677161943098),(1466,127007083389081),(1467,131953475772468),(1468,16118431025925765391112385215990906884),(1469,1080990366486618164),(1470,1080992568462663776),(1471,1053965465556934752),(1472,12212095882857438904326),(1473,132507124949193),(1474,46734143701000),(1475,128654940856372),(1476,12175256455500821782597),(1477,6912581673),(1478,1116927346164015145),(1479,423388948615307290),(1480,6107603004),(1481,2271830445472209030954462866440196),(1482,3136216737648679919641),(1483,1008908583193346100),(1484,873787398823288983),(1485,1801489334609272867),(1486,1013416029299310728),(1487,12282175583),(1488,77380144848956864553558189),(1489,283757564930498568),(1490,855784545788952600),(1491,680074332206211080),(1492,1116958684661334040),(1493,53332421337141),(1494,995381839580528776),(1495,120960574906568),(1496,4169374020661116190724),(1497,3431504259364954791986),(1498,60480052076579),(1499,499942994246705177),(1500,54432000286793),(1501,123159329726664),(1502,1818647),(1503,122049750564919),(1504,14462598669197799194630),(1505,434221),(1506,483373),(1507,14315182361286778421252),(1508,34088820293677),(1509,6510313489),(1510,2292152469156490527147413066530820),(1511,16712081639),(1512,900763910636969992),(1513,900829332249911304),(1514,128106796474565),(1515,77380144857966264442167465),(1516,1801492629721169948),(1517,98966449619093),(1518,104465886994595),(1519,122049414758407),(1520,30789882683399),(1521,1071983718196240559),(1522,58830784970802),(1523,508957341132595268),(1524,91882494613610099357548552),(1525,7583785013),(1526,14697709585),(1527,8892344074404200194208),(1528,7584047183),(1529,13422329873),(1530,7584178238),(1531,9445746396615687774357),(1532,30789882683409),(1533,62129588314185),(1534,7583785007),(1535,7584202769),(1536,878300893853974677),(1537,16711950529),(1538,128658296414302),(1539,62129588052009),(1540,112163609436357),(1541,382846105198862361),(1542,9445746397716005003417),(1543,16712081633),(1544,106663500832919),(1545,1035950523265097878),(1546,1085496718383702182),(1547,136355213410394),(1548,6912958543),(1549,306275564543836180),(1550,270246767524782099),(1551,120960574726297),(1552,252231819058339862),(1553,671067132951470088),(1554,77380144848943669944123561),(1555,11031495253841127014404),(1556,1927017100693637863179502787624964),(1557,1468216364308684869),(1558,5503361059),(1559,445889352217042980),(1560,8892344075503913148569),(1561,117110606307481),(1562,130304745840813),(1563,6510256188),(1564,1724175665335251888982071854546948),(1565,59379332751380),(1566,831929559901820997195992203296),(1567,864783495552507959),(1568,1751954682080706564),(1569,7248502869),(1570,7047376899518871273608),(1571,9445746381771072995481),(1572,8302034753246813757599),(1573,132506923622601),(1574,7584104516),(1575,50583239802930),(1576,1810540),(1577,252231819058208793),(1578,30790016974895),(1579,88255385108873683681992741),(1580,106115422937111),(1581,869295345141883030),(1582,7248240693),(1583,1035932928931324066),(1584,7584096335),(1585,4464494904794943995929),(1586,14462751801482010001480),(1587,188185324230183448801647394820),(1588,7584096341),(1589,7248453709),(1590,72846562344937564031951017),(1591,123709756465305),(1592,106115422937241),(1593,270367),(1594,12684370005),(1595,753741),(1596,876580),(1597,436900847075713049),(1598,837759151493054619),(1599,7181443163),(1600,7584047189),(1601,7584202797),(1602,7583752239),(1603,1958079),(1604,5704744989),(1605,6715425557287482589209),(1606,103366241099939),(1607,12617949221),(1608,12147204133),(1609,1482859),(1610,1053968768722395188),(1611,14899863753),(1612,633893310382813289848211964053),(1613,819738703185780789),(1614,119860459299015),(1615,136905372475561),(1616,123709890928812),(1617,819742003801809045),(1618,999899183438823573),(1619,1067456477927940244),(1620,130304276013204),(1621,995401083450245285),(1622,77380107905923623541080224),(1623,103915929772194),(1624,959366237238042777),(1625,121510733455532),(1626,1085494517682479270),(1627,269893900405549592242462785540),(1628,72846377827951733141807264),(1629,15454121343415196740905966772840087556),(1630,8892398125847408255189),(1631,864791195288543289),(1632,864791194214801465),(1633,77682376290325531360313508),(1634,1013420430030463129),(1635,1080961228892078247),(1636,72846562344937562890952873),(1637,7821878900598222798888),(1638,123709353722004),(1639,1080961229026295973),(1640,4464440851153048338457),(1641,4464440851152175808532),(1642,594279229125681128750839996565),(1643,8523395661787611512982),(1644,1040440927007817886),(1645,1541591888941272553707278082113540),(1646,1085498917339250839),(1647,1076489519061254295),(1648,1040440928283123895),(1649,113262651236535),(1650,9445818463005819003055),(1651,69823325328075872181706888),(1652,1044962119425269926),(1653,132506654793897),(1654,130857387450534),(1655,1053944579600662596),(1656,127006948999314),(1657,127007083389097),(1658,7121231435306550722696),(1659,1157548814259364036),(1660,860287595661549730),(1661,846776247359185044),(1662,53881573171219),(1663,9445818456959444656288),(1664,995403832497774773),(1665,941365035351441603),(1666,1085498917607686295),(1667,8892371081156141301896),(1668,9445602261084499468448),(1669,9445602261084432310432),(1670,112712626946228),(1671,1035947767908507733),(1672,1116985074618114085),(1673,1947341606001797800579367948124164),(1674,123159530963052),(1675,7181205540),(1676,1080992568865325094),(1677,128658297061444),(1678,58830449188905),(1679,8634112153377686962244),(1680,131953609990198),(1681,71333560148283137287602339),(1682,128108004450501),(1683,112163139526820),(1684,1035944469709094950),(1685,60480321019942),(1686,11073765444),(1687,7859231815839272689813),(1688,131953878425658),(1689,131956831895610),(1690,8855473106452666024104),(1691,14698537158),(1692,990912328102305951),(1693,9150666026737168875640),(1694,72846562344933714600403120),(1695,113261375930526),(1696,136355549855864),(1697,128658296373316),(1698,128107333345477),(1699,71938096854073946102120617),(1700,131957100380254),(1701,136905305620672),(1702,16108044348),(1703,56221765947585899101610120),(1704,1035951066443391061),(1705,837768498012577850),(1706,7600932361161931997330),(1707,64382827039865519780061333),(1708,15705047149),(1709,837768498012176421),(1710,16108044380),(1711,113812272791734),(1712,128108004475077),(1713,105565196361787),(1714,112163139526804),(1715,1053968770869657662),(1716,1013431426891743404),(1717,1116994974249844828),(1718,113262516879511),(1719,954862088324022309),(1720,71939388288306286689861830),(1721,131957100691567),(1722,15705047132),(1723,128658297061470),(1724,1116992771199557683),(1725,8191345281055143182492),(1726,67103463585865191487127708),(1727,954863182198333499),(1729,128655074820150),(1730,72846488535439421625344175),(1731,46734747664413),(1732,737844302162181460226912567322),(1733,106663500767381),(1734,108864671596693),(1735,265741518428782618),(1736,8486511182489587089476),(1737,7822239208911122407465),(1738,8892344074403931758751),(1739,62129789599789),(1740,851282596235452572),(1741,990912328102043799),(1742,954865382094250042),(1743,1008922877246545978),(1744,1080966177231274096),(1745,1035930180957077606),(1747,105565599989821),(1748,105565599989852),(1749,1080987063388184661),(1752,55012766376997380338499636)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2473701,get4 s2473701 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2473701 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23e43ec815f15d1 0xdac2b3879707ca 0xf641df801d0116 0x1ad42ef85ed1b22) (w 0x1dc42ef8d1b078e 0x1ae402983c70ab6 0x298467747718d6a 0xf9451985f28f2f)) (q (w 0x15343cb43e58d6a 0x15942b3801707ca 0x22c1e386b50ee2 0x22921f2c6b900a6) (w 0x32e42c647718c36 0x32e61df84f68f2f 0x35da1f2c05307ca 0x1ad447e85dd0a9a))) (q (q (w 0xaf41d44cef87ca 0x2a7c5a488689a37 0x360454f887e9b03 0x8a611488e09b03) (w 0x3646447852b1115 0x19a26d2c5e30075 0x159c00b4dad8936 0x298453c4daf8aca)) (q (w 0x179428a4db38bea 0x178c28a4db39b66 0xf940458daf1b66 0x33bc2a680530d6a) (w 0x14e0298cb90d72 0x22e151829f0bb5 0x23a444a81f51a31 0xf427e43e590d6)))) (q (q (q (w 0x6ac3cb4cb98082 0xb3c0f781c099df 0xaca0e6c1cd0383 0x1b0a39bc6fd0e6e) (w 0x14e42754daf86b2 0x346e1c08d1a9b67 0xf126b4c53b1ad1 0x12cc34d4db587ea)) (q (w 0x36e615e82aa9b6f 0x36ee45d852b117d 0x22126decd730d95 0x4626dfc85b0656) (w 0xcd441f416f82de 0xb341a04dc18662 0x5e40b74dc386a6 0x21dc193888a82df))) (q (q (w 0x21d419388889b8b 0x372607e803c9b8f 0x372e29a85330de1 0x22526e6cad51131) (w 0x13ca6e7c8a7120a 0x19244524dd181c6 0xcd44284dd39146 0x375e671831a9bab)) (q (w 0x12dc1b58ce30749 0x376636a84bd0d26 0x354a020c3f50081 0x21ca6a9c8b50d72) (w 0x354c6b1885d1696 0xcfc26b8be49697 0x27dc3048d6f1ab6 0x186c68f8c7913b6))))) (q (q (q (q (w 0xcfe53186490d72 0x2f964338d1d10f9 0x156219fca63067e 0x1b2c241817b0192) (w 0x347636485c1176a 0x156c59d8d690b15 0x7026a9c6d5097e 0x1bd439a800b048a)) (q (w 0x14ac56f8b630df2 0x354c31f8d1c8383 0x7044708b638a02 0x347c3f08303079a) (w 0x75c30a86310c5e 0x21a4467833116ae 0x1fe43de88e710fe 0x706531833f1062))) (q (q (w 0x2e22181c3e9155d 0x1d4c3ad806100ee 0x9ac0ac82630e9a 0x276c4fb891708b6) (w 0x192468f8c791276 0x135453184070a02 0x170219fca6317ca 0x2292181c6c90606)) (q (w 0x21a419887e10d72 0x17dc0e0833f10fe 0x6ac67f41c19696 0x30a23a6c6d5067f) (w 0x1e0c135845b02b2 0x276c4fb89751066 0x7024bacc7913d2 0x11fc5c44aaf9926)))) (q (q (q (w 0x1934587835c9697 0x1b9c3a186c90d9a 0x20c43638d1c8e87 0x2f9646787bd0ff2) (w 0xf561ea862f0b61 0x3225f2cb8b17c9 0x31442c540c98aa6 0x12fc5c58b630c2a)) (q (w 0x1cec58e4b638daa 0x32404081cf03de 0x258c5b188e10aa6 0x19b428088b517ca) (w 0x15343de87f91062 0x32646788331716 0xcd44498b2910a1 0x15340648b1d8656))) (q (q (w 0xc0e36383028193 0x2f961f480f109f9 0x33fe0fa85c50626 0xf429f8d2f1169) (w 0xfd427584f10216 0x224c27b8d2509f2 0x1534181886919fe 0x153443480c9163a)) (q (w 0x239c0e08a630bee 0x156c5b140c9955e 0x2cb465b86c28607 0x2c764fe852b14fe) (w 0x1b2432983031169 0x238441887f90f7a 0x20c416e83d5163a 0xc0e46787bd0ff2)))))) (q (q (q (q (q (w 0xc0a0ddc2730375 0xc0e43488e714c6 0x28ae1e38a2b00a5 0x12b458ecc730aed) (w 0x184486876911f6 0x31de2978c7696c7 0x36cc4708a7f16c6 0x20c42038b8b1456)) (q (w 0x194c4c487bd0ff2 0x32418188e70d92 0x298c0e08aaf10d2 0x3222064c5f70cda) (w 0x120c2ac41c186b6 0x5ec31c85c1006e 0xc0e2cb88330d8e 0x2abe01c80370b89))) (q (q (w 0xef631783bd00cd 0x16c25b1c53b08e9 0x194c31c4c8988be 0x1ad40644cff83e6) (w 0x338c3f48d548193 0x15e268ec3f907ea 0x12b42bc4d1f82a2 0xa2414882209a4b)) (q (w 0x452144cb690d96 0x2cbc1d440b38166 0x2da632d82bd0702 0x12b26a9c53514d5) (w 0x2c8c5874d558ec6 0x377656f890e9bb7 0x348a6efcc7110e1 0x12b450a4d23849e)))) (q (q (q (w 0x184486876911f6 0x378664988ee942b 0x23ac6f08a2f1105 0x1ad4477861b10da) (w 0x59c18240c98192 0x37860d583ac945f 0xa0e0ee824f0505 0x32da6f1c6d51285)) (q (w 0x20541e984e702aa 0x18bc44d889d0f42 0x367c4518a830d86 0x1bc26f2c89b113a) (w 0xbbc2734de79786 0x233c43f892307a6 0x37a64ed86c31186 0x1bb43b28047095d))) (q (q (w 0xf4c29a8993121a 0x20c43de88c3119e 0x1bb630d862f0d7a 0x230c46783d30149) (w 0xd02052c9db1436 0x1c9c54c81db05b2 0xc0c41989230e0a 0x230c45286f10dea)) (q (w 0x1af441887bd11ce 0xb6629a83d50c36 0x207446089751185 0xb6616c87ff13a6) (w 0x233c41087ad12e9 0x29416c8303919a 0x29616e8a63043a 0x274c40e89751181))))) (q (q (q (q (w 0x25d2393c61b0ffe 0x237c47087b51052 0x274c5e186ec9327 0x1c9c29588c310fe) (w 0x9b405246ed9bd2 0x230c49189d30396 0x2962b5830314c6 0x27dc4ed826b05b1)) (q (w 0x8742b580a518f2 0x29616e830314c6 0x1fe4473863102f9 0x2b2c4fe89511062) (w 0x264c2a885531646 0xf5416e80a51bca 0xc0c3768a630606 0x1ae4531821d0cda))) (q (q (w 0x1ad406485ed0a02 0x15442a98ddc814b 0x1b542c542d99326 0x243a181c54d116a) (w 0x264c2a885531646 0x22941de88331b66 0x20c43fc87bd11ce 0x21441b88c468ddb)) (q (w 0x2b440a683330686 0xc0c3b9868f116a 0x1ef441884d50ad6 0x14741668353077a) (w 0xef441982d91476 0x1ef447388a510fe 0x22d216cc8310ff2 0x2f143764303858a)))) (q (q (q (w 0xb62347cc93114a 0xb664528bc50606 0x1e0c304833b1029 0x1ffc4fb864912ea) (w 0xb6430d8da30c36 0x28ac28086b90d1e 0x21fc1a988a485b3 0xb6653182d88607)) (q (w 0x322347c3650845 0x29605286b505b2 0x139c26f80d313f1 0x1ae462e88a885b3) (w 0x23bc30d8c931106 0xe92052c0a50d6a 0x1bb616286d506d6 0x138a393cbc51bb5))) (q (q (w 0x1a841e7495185d2 0x7446c449939212 0x1cc40ab814d05ee 0x2f143668bc1161e) (w 0xb341a983bd1476 0x16cc13586c093f3 0x37645224a2b8c62 0x23841ab86d50d82)) (q (w 0x1c9c587889310fe 0x374c1b9883113f2 0x1b34162863f0c92 0x28ac5578d770d92) (w 0x298c4c483bd1276 0x32405286b50d72 0x31741ab874293f3 0x186c4848a2b13ee))))))) (q (q (q (q (q (q (w 0x1ee446088e71146 0x298c4fc882d0fea 0x17b405286b50d72 0x1fa401f40a58192) (w 0x78c118403f8142 0x1d0e06884e68193 0x1a9a077c01901dd 0xe041d449f9967a)) (q (w 0x196c5974a4586c2 0x63c5aa4b2f857a 0x9340f08cc2967b 0x2cdc67e86de96ab) (w 0x1c40f18d269783 0x33f61b484229987 0x35a6bbc3851465 0x12e42c54da3815e))) (q (q (w 0x58417f4dd38a76 0x35444c7415f82be 0x7226a8c8e9119a 0x1ad4476425784ae) (w 0x26143e0883512ea 0x1ad428a4975814a 0x33d24bac0a512ea 0x1ad46b94ddb8402)) (q (w 0x2cc422b88069bbb 0x19cc33886cb04ce 0x1afc3608ddd02b2 0x18943dc87f5105a) (w 0x1ad4602480791d2 0x2944ba880711d2 0x307c6808c32814b 0x2614471480791ea)))) (q (q (q (w 0x301628e8c1e92eb 0x32a46594d018d7e 0x1b04172874a9953 0x3940d386fe8e97) (w 0x9f413c82309967 0x379635284e09bbb 0x37a614f81c70435 0x37ae43883331085)) (q (w 0x165c490834f0b61 0x37be07f803c9bdb 0x16426b1cd630d81 0xd945aa4df18352) (w 0x60e4c7818286cb 0xe8a5aaca490d7d 0x189445b4df3857e 0x62c0964df58d7e))) (q (q (w 0x18440e44df78302 0x37e62cb887c8c23 0x220a644c45b1911 0x19244674dfb8646) (w 0x37fe32488c29bfb 0x43a6bfcd7f1139 0x1abc0524e018036 0x22d41e989e89c07)) (q (w 0x2942f488ad1156 0x381e1e98a9e9c0b 0x3814275851d1ae9 0x1a1c02980a50da2) (w 0x23b26bac6b51c06 0x35d435a89851926 0x2ac454188c49c07 0x11842614e05930a))))) (q (q (q (q (w 0x11cc31e4e098912 0x3836152821a9c17 0x3682702c9c51c09 0x380e6ba8e03130a) (w 0x17bc6ba86b51c09 0x18da701c0a51c06 0x13aa702c0530d6a 0x18dc4e2805318a2)) (q (w 0x380e7018d750d6a 0x383e191832f1081 0x380c35a8c9311cd 0x23a41a98acc9c23) (w 0x384443e86b511ce 0x35d670188a31aea 0x380e352891305fd 0x29ca708cd750d61))) (q (q (w 0x25d446f4a739772 0xc6197803092eb 0x23320d6c17f0359 0x72c1824ab19562) (w 0x384e482888e9773 0x22b4458852b1b51 0x385630b8a069b53 0x18a70bc0ab1b11)) (q (w 0x113c5c440638502 0x386616e85189713 0x1eba227c44f1695 0xb346c747af8426) (w 0x7362d181cc9697 0x1e9a064c2bf0191 0xb343e647a78426 0x192e2cf864a8f9b)))) (q (q (q (w 0x2cba673c3f919cd 0xb7428245838b06 0x59e0b38cd48a0b 0x13da597c1851a9d) (w 0x9c3914cd58802 0x1cde04d87368e47 0x279254ac7ff1529 0x2c1450a49e58ffe)) (q (w 0x2cb65828b2c942b 0x2b821b3c36712ad 0x193c37949578e3a 0x1d2e013874a8de7) (w 0x163a4f6c4bf13d9 0x2a9c3374ae18342 0x1a9c50d8e02954f 0x363e35a8d4c9a9f))) (q (q (w 0xe9a701c23d1a79 0x1ac270dc3ad0536 0x207c18e4e1d8bd2 0x26a608289a89c3f) (w 0x13fa710c3891465 0x207c18d4ba7974e 0x2fec4704e23863a 0x1312712c8e3117e)) (q (w 0x1316217842d08d2 0x8a2713c2bb0471 0x38a636186c10c36 0x21fa715c10d1485) (w 0x1ae47084e2d8c36 0xaec10382389c23 0x41470f8b1e9c5f 0x289e1928a269c3f)))))) (q (q (q (q (q (w 0x1ef43fc8831121d 0x37f66fe88cc9c63 0x22425bbcb7710f9 0x26144294d219a42) (w 0x9fc0f34e33909e 0x341411e86129c6b 0x1b3e3678a809a0b 0x17426ffcdff1181)) (q (w 0x233a71bc5d713ea 0x2d7c4614e398c82 0x5c00a8cb89c77 0x19a61548668802f) (w 0x38dc40f84990ba5 0x12542488a129c7b 0x231432088c2892b 0x38ee63c8e3a9c7f))) (q (q (w 0x217e1e981d710bd 0x2342720c40309ed 0xa8c2e94e399c72 0xa642e942a3853e) (w 0x126c2e8429d853a 0x271c00a449b892e 0x229c57a88949c87 0x1dae3b587d89c8b)) (q (w 0x2472674c20b19d1 0x14c358491d8cc6 0x307c0748ca911ea 0x391e1da85b09953) (w 0x23ba724c2090ba9 0x208c4504e4b8c36 0x393648b88b49047 0x36661d38d990755)))) (q (q (q (w 0xb0411d827f0d31 0xb040f1823a9c9f 0xfa42058ba69ca3 0x21fc56688809ca7) (w 0x116c22a85709cab 0x98c48a8b8888ab 0x22041a988a6922b 0x326c645883e9caf)) (q (w 0x329e0318ca69917 0x202215dc2bb1a8d 0x38ba6a3c80d17f2 0x177c0524e59809a) (w 0x397616186969cb7 0x238443d8c0710c9 0x39262f38e489cbf 0xdac140816106dd))) (q (q (w 0x5861d283ab06c2 0x76a730c5e51239 0xf4c4634e638e4a 0x399e1e984e29ccb) (w 0x2202734c27304b5 0x86a735c895064e 0x852736ca0d0386 0x372c4ab4e6f838e)) (q (w 0x6dc1a349578e3a 0x4c00b4dcb8272 0x229c6cf898e8027 0x39c64c788d0802f) (w 0x31aa739c2110631 0xcd44224c6b8c56 0x4e46c44e7590ba 0x399673288d29cef))))) (q (q (q (q (w 0x220a303c6410c0d 0x21ba73cc8a90f9a 0x4a73dc88518ba 0x4ba009c4f90206) (w 0x1dca658c0eb1962 0xd6c35386f514f6 0x276c4fb8c8905ca 0x31e40e886670b32)) (q (w 0xb4406282f49cfb 0x13443534e7f8666 0x77c10182369d03 0xdac67d8070846f) (w 0x10b40d2846919f7 0x3a0e02686ff085e 0xae411c881f0745 0x86a742c091011a))) (q (q (w 0x3a1411c83a3062e 0x82415c82389d0b 0xdac6f980709d0f 0x10bc21684691d13) (w 0x22437f83f701ca 0x2cac07d818b033e 0x25e2044c5e7009a 0x290c1fd842f091e)) (q (w 0x1342f38e870112 0x1c415f8e848113 0x3ee6c583d906d6 0x26b400a83f91451) (w 0x10b2247c01d03be 0x123c6c580fb07ea 0x13407480e5023a 0x13d465c40fb8112)))) (q (q (q (w 0x28340ef80ff07ea 0x290a216ce830572 0x3ec741842d07f2 0x10142c640fb8206) (w 0x10b62b084b90852 0x1ec446d8bc1178d 0x132426587ef104a 0xd7c27180170d42)) (q (w 0x10b436b8975074e 0x77c6ed8a431562 0x3a241ec8d8b0366 0x13437f80c301ca) (w 0x22408180a50bda 0x3ec6a283c70bde 0x23dc01e442d900e 0x23de0648070891f))) (q (q (w 0x123c00e83d90436 0x77c6ed448f8122 0x290c67d83d9007a 0x10b408e81a5091e) (w 0x41407f8089009a 0x12c4693442d8206 0x376c52183f90852 0x3a22247c03d03be)) (q (w 0x33ea258c0e5023a 0x340c25886ff034a 0x10b424783f50852 0x10b608180ff009a) (w 0xf1423084890891 0x69437f444987ce 0xa8410d448981ca 0xdac03881e30192)))))))) (q (q (q (q (q (q (q (w 0xfd4224842907b2 0x17bc052804d003a 0x414403808901f6 0x28e46ae44498912) (w 0x290c332849d0ac2 0xf9c6a2891f1bb6 0x112401e848f03be 0x2942f6804d0c6e)) (q (w 0x224403810301fe 0x22621680fb0bde 0x36d207dc6b70725 0x1c401e83d90882) (w 0xa9411880c903be 0x41402680fb0572 0x22408180ff0912 0x376c00a4089885a))) (q (q (w 0x22427d40fb83be 0x4ac06e80fb0082 0x22448c819f009a 0xf9e4c288da8083) (w 0x2ac427184c911ae 0x17bc0528429078e 0x125c24685ed0bce 0x3a40618041094e)) (q (w 0x106044804d0256 0x10b602080891345 0x3ec27e83f51971 0x3740cf8041085a) (w 0x224026812b1232 0x13473682388083 0x3ee1628a0a8113 0x341c506820503cd)))) (q (q (q (w 0x79e0268041058a 0x79c13e8df71be5 0x341c50687ab033e 0x79e0268e87058a) (w 0x33a2216c3870931 0x169c35344498bca 0xfac1f688fe8913 0x12666178922891f)) (q (w 0x13aa258cc1309f1 0x1adc45a45a78a3a 0x148435c88ae8bdf 0x114c0a58cb68ccb) (w 0x13e237fc6bf0d86 0x2b5457a47ab8ac6 0x247e29188ac91ff 0x1b024bcc61b11b1))) (q (q (w 0x1adc47049ad8c2a 0x232c48084de9417 0x2b5635a8e289487 0x12ba5e3c6b710a1) (w 0x3ac17f47698ed2 0x1f6405d876a9827 0x84451083188177 0x288635b889c8ed7)) (q (w 0x23d460f846f0a8d 0x313a2a3ccb11952 0x310435340ad815a 0x1c3405680d505ce) (w 0x55422e86f10dce 0x2e4435f84df04de 0x40c66e40ad8992 0x2b62173c9331706))))) (q (q (q (q (w 0x2f9a56cc6c90a9a 0x2f9e46483d31472 0x2ea617c6b7113d 0x32c618c831b0422) (w 0x63471b4cb9933e 0x390c01e4d0389ea 0x13e407fc10301fe 0x2edc37e4d458802)) (q (w 0x128c53f880f16f2 0x203e25f84288947 0x49a6dac4b90ff5 0x34fa0d3c0e7034e) (w 0x17b454d4015802a 0x17b42174d3f858a 0x26ec2b94ddb897e 0x18fc3094df796c2))) (q (q (w 0x39b613882349c53 0x262432884830b8d 0x115622a84de8907 0x17622e3c6210d7d) (w 0x129c26246218c4a 0xff42f18903098b 0x3a163cf81ba9d07 0x13aa744c3d3108d)) (q (w 0x17943374e8b88e2 0xa543664e8d8bba 0x21c3ed42958d92 0x2c2a747c035006e) (w 0x1c03482f102aa 0x192456c4b0b83a2 0x373435b88b50c93 0x2efc44c4ad99166)))) (q (q (q (w 0x51436686b70a9a 0x1a9a0a2c88715b2 0xc542de81f714f6 0x11bc00645bd85a6) (w 0x16f2006cc1f11ea 0x155c38084f901e2 0x1b2c36686530a9a 0x20643f187a51832)) (q (w 0x22dc17388991166 0x1adc44c8dcd1762 0x1f8c3d28c93116a 0x221c66088af1032) (w 0x285c45545bd91e6 0x16f4264891f15b3 0x22d22dec8ad115e 0x16f45dfc6b51926))) (q (q (w 0x2efc47945bd91e6 0x2efc49f88ae977f 0x33344588c33069a 0x221c61f87bb03c6) (w 0x23cc66085bd01d2 0x23ce5fb8b168b7b 0x2c5258bc04d1bb5 0x221c4a6ca4b129a)) (q (w 0x126c6814bbf8b7a 0x22cc1a289330bbe 0x6cc53d46498c92 0x4242aa8cf10e02) (w 0x174c31f8cdd0d92 0x1e14610831103d6 0x340c27b80f10d4a 0x20643f187a51342)))))) (q (q (q (q (q (w 0x1ae44578145110e 0x4262de8bbf1132 0x16cc484852705f5 0x178442e861b0d7e) (w 0xd725fbc8190fc6 0x276c0e8826b02b2 0x1cfc53d8c7913ee 0x193c3c28abb0e02)) (q (w 0x1f8c3d286c90c9a 0x153435288871032 0x5145fb810909f2 0x133c26886491156) (w 0x1adc45a86b9115e 0x16f43508bbf1132 0x26846a284f68213 0x13ac1e389f08c93))) (q (q (w 0x193e4ed851d123e 0x21740f887850ef9 0x23fc0f585d30bc2 0xb4c0a285bb0cae) (w 0x22d435b88991b9a 0x221c40c87e30c9e 0x24120a2c66d0b7a 0x2c3444c45bd8c7e)) (q (w 0x22bc35a86b9116a 0x4264438109028a 0x275428e8065123d 0x1adc35c88b5115e) (w 0x42445b8bbf1132 0xf7c075807080cb 0xb1a084c4eb09de 0x7d44c0414584e2)))) (q (q (q (w 0x23fe3df84fe8c9f 0x2c3632f865d0029 0x2efe10585e11829 0xea25fbc8371829) (w 0x1a52610c3610706 0x184a61fc633097a 0x1a6423086b717ee 0x118632b806f0c66)) (q (w 0xf125fbcaf11985 0x338c5494cc399e2 0x119c661878e99bb 0x8ca233cbf708e2) (w 0x18da661c5e1058a 0x77c0e48cc30c1e 0x11cc6e88467040a 0x236a233cbf708e2))) (q (q (w 0x23c2307c8d914a6 0x63c5334a538c82 0x2254196885294cf 0x8b611683ac9a8b) (w 0x526e8c3830029 0x22f26edc6610cc6 0x232a748c8db17ce 0x126c71b4e938a9e)) (q (w 0x3a5613f81e49c6f 0x3a5e075854509dd 0x158c27c817f0b19 0x13ec68184f69d33) (w 0x9345a9834a9d37 0x158474d424d80de 0x3a7e2008e9d89ee 0x2b9e1078ae70ba5))))) (q (q (q (q (w 0xaaa624c5631891 0x5410782530cc6 0x7747368246841f 0x91e2d08b2483bb) (w 0x168635a8c9d0c25 0x2282592c6d51be1 0x1b2a64ec88f1496 0x32ea6f8c65306ea)) (q (w 0x1b0436188330c62 0x31c1e44cbb877a 0x258426f83cf019e 0x57c0d743c98992) (w 0x6be35b851482bf 0x289a1e7c5531799 0x30b400545158596 0x2f361b88a92944f))) (q (q (w 0x2302736ca551189 0x236a750c8e91446 0x26144604be797ce 0x153c7484ea3918a) (w 0x2f9c5118e6c9d23 0x188445e4be79d22 0x2aa435c8be7118a 0x23c04883909d23)) (q (w 0x26ee0a889ba9d4b 0x3a9e073816909dd 0x2b12754c46f09e1 0x16740fe4ac58cc2) (w 0x196c00a4eab8b2e 0x2a406c465b8cb2 0xb1a06cc1190236 0xb1e1d383ad0536)))) (q (q (q (w 0x13da070c0e10f1d 0x3945d644c5898a 0x3a267448848975b 0x168c35381bd0b89) (w 0x3ab60d585948b47 0x1652684c2bd1a11 0x34245428015096e 0x25f41b74eaf8356)) (q (w 0x2a1441e436f84f2 0x6ac1b783aa9d63 0x34f21b7c169107a 0xdbc1b88395134e) (w 0x5425b8eaf00c6 0x20f40d58d091d62 0xdfc51d885a86df 0x147442b836f074e))) (q (q (w 0x41441e81ab1d5e 0x19bc42d436f907a 0x331c18c4eaf86fe 0xe9c7578279198f) (w 0x215c1b78eaf0756 0x51a1b7c83d0356 0x1ae4542897d01fa 0x331c03582710696)) (q (w 0x3abc5d240fd8746 0x2bdc199836f0daa 0x219a138c85715f2 0x186c434436f930a) (w 0x215c1998ba4998f 0x2e9657b8af906fe 0x9c45d2820d10b5 0x9fc11e863a84e3))))))) (q (q (q (q (q (q (w 0x2a143d34ba588e6 0xeb23d3c813020a 0x113a757c1ab0daa 0x1cd43af80810aae) (w 0x1a5a227c47f0482 0xf23afc2a70532 0x3043c7403d820e 0x216c16688568183)) (q (w 0x22b426488ae820f 0x3ace53d86f49d63 0x13c275ac3d31181 0x13244304eb79946) (w 0x3a4c4644eb990c6 0x21cc197885c9d27 0x158c6564ebb908a 0x1742656c08f0346))) (q (q (w 0x384c4504ebd8802 0x1e7c7084e1396fa 0x2dfe5bf88de9d7f 0x17d20d8c0e90361) (w 0x147c7364ec19d7e 0x33c427a8a8e9cdb 0x38dc18b8cd6951f 0x175e67083870bae)) (q (w 0x100c594818f1c3d 0x1fa45474cf191f2 0x1fa659488f919e2 0x2342547c4011d35) (w 0x1bc435384ef166e 0x1f9428e81570186 0x1b0c17981d108be 0x1ff43e082f10d82)))) (q (q (q (w 0x23b23f2cbc3106a 0x21ac5ac8cf18d6e 0xb2c3f28e570f3e 0x1f963f488951102) (w 0x1f9270fca1b074d 0x22043cf886b0646 0x4ba3f2c7e9112a 0x1abc27380c3126e)) (q (w 0x36ac3cf83d30076 0x231446887e51806 0x162451f4937916e 0x24dc2a3cc1f0a8e) (w 0x1f94357879f0076 0x1fc32a45898fa2 0x300c69a407f80fa 0x243a3f2c10512fa))) (q (q (w 0x1f9445b41338266 0x1f962c48aa905ba 0x2c7c5b783991355 0x1abc55481051026) (w 0x22dc2c487e51102 0x24de35b8d308fcb 0x238c2a783e51496 0x22542c488e91806)) (q (w 0x22dc44080410fca 0x1dd45858eb287cb 0xd641ad86a713f2 0x21ac19181d705e2) (w 0x1ff43e085971552 0x1f9444a82cb106a 0xf94088858911d2 0xbc470888da85e3))))) (q (q (q (q (w 0x176446d42f18b12 0x24da191cec1138a 0x22042c488e91756 0x236a1f2cc0311c6) (w 0xc8c1f287e58d6a 0xbc42c48c0311c6 0x33ec7548c1e8647 0x16242fa832301d2)) (q (w 0x153c4cf432385e2 0x8bc46d88e30746 0x4bc2a08ca102d2 0x1ac07381a509de) (w 0x162435885f50646 0x1aba117c8b705e2 0xf9601d83238a8e 0x23146018be711c5))) (q (q (w 0x236c468852305e2 0x22dc2c4822f1c22 0xbc614d8cce845f 0xe940b1827b00e1) (w 0x16c20b1c473074e 0x135e35086bf09ae 0x151e00a8661104d 0x1b2a413c1ab0b19)) (q (w 0x19c45fe86c90856 0x15445fe83ce926f 0x24742a3498b9316 0xeb417883a68a8f) (w 0x26ae2a788d685e3 0x22ba5f3c22f10a5 0x148c4304ccf923e 0x2e444254d3190c6)))) (q (q (q (w 0x640874d359092 0x6600c8146821f 0x1e3a00dc01b028d 0x3743c740a7814e) (w 0x37e06f878e81bb 0x1e3a085c10b0f1d 0x38c3c7413d827a 0x51e76080a481c7)) (q (w 0x13da3c7c56b1d21 0x122e261848b0ac2 0x304209ec13d0181 0xff474e4a8f951e) (w 0x395e0d185909b57 0x3a4635086a513f1 0x3aa616880cb05e9 0x31ea056c0ad12c1))) (q (q (w 0x31cc2b94c7b8aa6 0x18844534eb38aa6 0x5f61de817c9d83 0x1382761c0c30181) (w 0x259a762c535019e 0x328a763c5630206 0x29246214ec982fe 0x81c3df4ecb913a)) (q (w 0x1bf23dfc8131652 0x281c33c847b0516 0x3a446164ecd8952 0x123464c4e9183a2) (w 0x2262261c4c3011e 0x285c44d4c999806 0x3b4647e88989d9f 0x1ad444f4ed39a66)))))) (q (q (q (q (q (w 0x3b5e1fe841a9dab 0x229276cc6d30d55 0x32644504ed59daa 0x1ac26cec4d51b3a) (w 0x19b428e84eb1c0a 0x22744508521113e 0x3b444534d9d9b3a 0x72264ccc991b3a)) (q (w 0x328435d81e1049e 0x32645aa41c99b66 0x2d563e883e4849f 0x19b41274c998f3e) (w 0x93c4e888a6849f 0x13a127c8991da6 0xff436984c50f3e 0x16b426e44c58d56))) (q (q (w 0x21c4020884289bb 0x22a4193832d1b7e 0x1aae44c8307049e 0x36760d586d512b9) (w 0x2b4e165832715a5 0x1e1249ec6511279 0x1eda702c3270596 0x93c454888514be)) (q (w 0x31cc0cd47b790e2 0x106406880469da3 0x1bc422f845909ce 0x7640e88b370dd6) (w 0x1a842da89d303ae 0x306465d4ed387a6 0x262432889249db7 0x262623783e0924b)))) (q (q (q (w 0x3b7605f81850035 0x61676e81850031 0xa7c0e38e6912b1 0x25f418c81850696) (w 0x39a61af836706fe 0x3b762ef84b50d29 0x6a476fc2c300e1 0x1b541b583a7074a)) (q (w 0x3b8e30d88509dc3 0x392c772c8fd1389 0x3b8c66383351dcf 0x338c58f4ee99ab2) (w 0xcc447e8e4a9dd7 0x3bbe30d88c29ddb 0x38b2778c61b119d 0x35644e28cc71dda))) (q (q (w 0x3b967728d589ddb 0x18c4418817d11cd 0x186c4704ef38c36 0x1f744d185f69deb) (w 0xe5417e49a3957e 0x70c77581051346 0x268e4098b1f18be 0x70c4d1839905f9)) (q (w 0x185458f881318be 0x2bb46ac8ee9138a 0x331c7728e4b0656 0xf1c57149a39dda) (w 0x49406180dd09c6 0x13244998cd70076 0x4143d3821112f2 0x268c6718a851026))))) (q (q (q (q (w 0xe646198ef1073e 0x392c1958aed1ab2 0x3ba47768cc71dca 0xdac1ca8db6824b) (w 0x137c4a789009b6f 0x270c4bc8a390992 0x36dc6198ef10f4e 0x338c0928edd0076)) (q (w 0x2a14586861506e2 0xcac5768d591dda 0x3ba46638ee51c96 0x2bb458f89c51346) (w 0x331c7728e4b0656 0x35a459241259dd2 0x2d8c59d890180e2 0x10ec48049a38daa))) (q (q (w 0x12dc6b8855d1676 0x18c471849018daa 0x4144a54b258c36 0x35c6586869896c7) (w 0x3fe200840301fd 0x13ec27b81031c6d 0x3b960ef8cc29b6f 0x1a5a244c2d50911)) (q (w 0x3ba65868015057a 0x3bb65868ebd0215 0x1b54586876f1dd1 0x39462283a68edf) (w 0xb0c6504c4586d6 0x2b629180ac9dd3 0x239a77bc9d11389 0x2afc3354ef98c36)))) (q (q (q (w 0x159400a466b8d2e 0xf7421c4efb8ace 0x434085801507fe 0x2fdc6bb831b0142) (w 0x3bf62918a548873 0x20c43de87271149 0x3bfe30d862f0ff2 0x38bc724841d0d31)) (q (w 0x62c00a8b0d0536 0x32d42ef8a931296 0xe7434c441d8416 0x23fc76e84b50db6) (w 0x84c18b881f0d62 0x28445338b0d0baa 0x271418d85df07fa 0x43477645d58c2a))) (q (q (w 0x177c1fe8a110baa 0xe2c18d45d5938a 0x17562ea8eee8717 0x173c4a48ab912f1) (w 0x2c34086863f0642 0xc72533cd59138a 0x2714586810d0b9e 0x299c77a856309fe)) (q (w 0x299e4e28b0d021a 0x15bc65ac2951649 0x3bd4361819508be 0xeac1d186d5069a) (w 0x4641568193029e 0x11423b8225022e 0x4940f58317002a 0xac2ed8be3198e))))))))) (q (q (q (q (q (q (q (q (w 0x3c408681051dc6 0x299c2ea89c509f6 0x158c00a41959ab2 0xc5c2ed45d58ac2) (w 0x6546708d58862f 0xc62207c40f14cf 0x6542078edd8f5e 0x75c144419594ce)) (q (w 0x299e77b8d58881f 0x33436181531381 0x3b8471640cd86b6 0x2912569cad31383) (w 0x193477188a50356 0xaf452586c9176e 0x1dc2522c9c50daa 0x3bde4bc8eed8d72))) (q (q (w 0x258c52283730aaa 0x3bbc663819515da 0x361425e85e10bbe 0x2c92522c9c50c2a) (w 0x361425e8a4515a6 0x654576862f0c2a 0x128a522c9c5050a 0x154449486c90c62)) (q (w 0x1df2251c07700f6 0x153c77b49298ff2 0x128c5928a7f1646 0x331c3178a451dea) (w 0x178414285df1dde 0x6a46bd44a3938a 0x111c1d486b90b0e 0x12f466a897906d6)))) (q (q (q (w 0x1b546c2854d0aae 0x381477a86cd1c5a 0x18542518ac106f6 0xaf4048819515da) (w 0x186c49444a3938a 0x19b42a98b2500aa 0x258c366862f138a 0xd5c2ff8928948b)) (q (w 0xb4c3c28b2500aa 0xdc41c089630ee2 0x18bc33682850946 0x4940ca8aed0b76) (w 0xe4a251c9c50bc2 0x7c43be45ff82d6 0x1fe441885ff15ea 0x16ec33687710c36))) (q (q (w 0x494251819515da 0xdc44e285e1198e 0xc140ad8ef08bff 0x1141af8ee30842) (w 0x8940e585af1c5a 0xa2414586a50596 0x56e7778c5503e2 0x25e477a84031201)) (q (w 0x271430a85571582 0x24a2569c19515da 0x16ec336883102b6 0x2b4c365819515da) (w 0x2c3400a83710d9a 0x177c25185ff0706 0x27142f08cc7024a 0x240424889a28bff))))) (q (q (q (q (w 0x186c2ff4491896e 0x112c232858a8bff 0x12dc2a68cd51482 0x10cc520444b938a) (w 0x149c361814b0a1e 0xa54366837b164a 0x2bb431786d50896 0x271423b8979032a)) (q (w 0x18bc5608cb48867 0x6545768a7f0897 0x153c2198ef508ee 0x10ce4bc84331dea) (w 0xb4c365815b0ee1 0x387a0adcc5506f2 0x68c0ad8b250a4e 0x153c2aa8ef50daa))) (q (q (w 0x177c0ca8aed0c5e 0x27142f08cc7024a 0x540b589790bfe 0x2e022ffc4a30866) (w 0x12042fe84370ff2 0x52c287850d0776 0xeee02a85270d86 0x2c2c35e8a7b156d)) (q (w 0x1084716876d0596 0x18c453686f51de2 0x2edc3268ee30f7a 0x1dc03d847d090a) (w 0x292c3b883bb164a 0x18bc33682950d92 0x1aa40ca8aed0b76 0x331c09285df1dde)))) (q (q (q (w 0x5ac4bc89c50bc2 0x17fc2518433002a 0x2bb45258eec8867 0x3bb22fec433032a) (w 0x19b40b5892906e6 0x494219815b0b76 0x27142ef85e1198e 0x186c418819515da)) (q (w 0x3bd435c8efe8bff 0x11dc56984911252 0x20c42ff8b0d002a 0x56c2fe854d0c36) (w 0x494251843300a6 0x18542f085df198e 0x2bb42dd89c50cda 0x31545224433832a))) (q (q (w 0x3bd42dd81250923 0x2bb43b882d306e6 0x16ec24844a3832a 0x1dc416983731dea) (w 0x52248c19515da 0x174420185fd9076 0x1ae425189c5161a 0x18544e284330ede)) (q (w 0x17fe2a78a4a8947 0xaf434c849f102d 0x1dbc77a84a312f2 0x271458686150866) (w 0x271421989a08947 0x112a251c4a3002a 0x153c2908a7f16c2 0x1db60ca8aed0897)))))) (q (q (q (q (q (w 0x3af40c88a5d0281 0x11ac6cd8d390ace 0x67c0f38bbb0982 0xcb41628ee30d32) (w 0x2bb44e28615024a 0x128c0478433032a 0x11ac35c849088d7 0x11ae3b689790ad6)) (q (w 0xd2c12d81c70ba5 0xdcc3b88361027e 0x20c40ad877d06e2 0xb0c30d80710ff2) (w 0x331c09284bf097a 0x1b545eb86950d2e 0x19b430a846b1dea 0x65457685bb138a))) (q (q (w 0x128c0b5808d0866 0x1a1425e8c20827f 0x2c920adc1a30daa 0x25e44b0855502aa) (w 0x1b0c6508d691de2 0x164434f851d0586 0x1dc42a6837902b6 0x185448286c90d96)) (q (w 0x1b5431f816b0c5e 0x65457681a3138a 0x56e09f84a30866 0x112c4bc89051dd9) (w 0x4fc31f819515da 0x4fe6ac815b1dea 0x4fe09f8a671c95 0x25e20adcca11819)))) (q (q (q (w 0x163a0caceef1dfa 0x311a219c1951ad2 0xb0c33586970552 0xcfc0ca80a50866) (w 0x1b54354813f0c2a 0x1a5a0cac1ab138a 0x157400a82bd136a 0x4fc30a80a50abe)) (q (w 0x15344e286d50d52 0x12041dd8b248867 0xa545c7850b02e6 0x148c31786c90d9a) (w 0x10cc4bc83bb8992 0x25720cac1950a9a 0x1b540d5854d133e 0x6340d34433938a))) (q (q (w 0xb0c15e8071002a 0x12dc2fb803b0d2e 0x69e36a84bd097e 0x1654225cb3b1941) (w 0x10cc364863f034e 0x15340ca8ef10d52 0x271409f86d50356 0x286c6f041a78c2a)) (q (w 0x56c60682c30a3a 0x1b540ca8ef1034e 0xd344a1415b938a 0x239c4bc85571db6) (w 0x186c05287f91062 0x1b34365863f17ae 0x1aa409f89990c2a 0xeac1b889c50daa))))) (q (q (q (q (w 0x6564e282c50daa 0x162c28e8ab30d85 0x69e4e282c50daa 0x2b72219c13f1df1) (w 0x38843b8446b8a4e 0x32ec1bd837715da 0x8e2248c4331332 0x8e616286150ebe)) (q (w 0x25e465d8491001d 0x26644e28239014a 0x10cc4928aaf0d52 0x20c4559813f14c6) (w 0x12dc02880150c36 0x56c36a81a7097e 0x6540d189c5058a 0x3241818eda834f))) (q (q (w 0x5440f85570702 0x12f425b897900e2 0x20c45eb8d3d014a 0x1b2c36687830c7e) (w 0x18542038051155e 0x10cc09f8a631332 0xb140ad86d50d52 0x3092064c371138a)) (q (w 0x3247774239897e 0x68c0d481a70472 0x1b5430a82c5032a 0x3344e040c9938a) (w 0x1b24365817b164a 0x12f431f82850552 0x185434f86970cd6 0x24944e286d50c5e)))) (q (q (q (w 0x3b8c09f8a630866 0x16bc5a640cd82b6 0xb6c7404195893e 0x15424785590e92) (w 0x1b2c2e0817b164a 0x65434a863f0d92 0x8940da81f503e6 0x17dc06682ad15d6)) (q (w 0x18bc30a8407008a 0x1b542b586a91332 0x331c0ad8ee3138a 0x298c2198925155e) (w 0x26e2066c13f024a 0x374c4bc41959942 0x52403880cf12c2 0x69e4e281951de2))) (q (q (w 0x10cc55789991de5 0x1a5216dc13f14c6 0xc0e4bc863f014a 0x18540bd85570d96) (w 0xeec181448f8d52 0x69c16d848f0d92 0x1aa430a81951de2 0x24940ad8ee30daa)) (q (w 0x12fc09f8a630866 0x271406480cd1dde 0x149c5358748832b 0x123c0f982db00aa) (w 0x1b2c2e18a2512f2 0x1a7c31f80a50d92 0x12fc0ca82c31676 0x2abc49280cd1dde))))))) (q (q (q (q (q (q (w 0x298c30a80c9198e 0x1b543548433027e 0xb1411c40c9938a 0x16041d541958daa) (w 0x271436a86151a7a 0x1b341b886c90c7e 0x33416280c90a9a 0x1fea066c9c51dde)) (q (w 0x6a400a8071092e 0x3bc465085951b2a 0xaf405289790776 0x18fc69e86951676) (w 0x3242a686a90d92 0x12fc0ca815b009e 0x271409f86d5019a 0x2e4c2bb40c98c2a))) (q (q (w 0x1d8c69240cd94fe 0x154c0be86fd0a62 0x33641987cb019a 0x5f429881510d85) (w 0x18c441880cd18e6 0x18bc4e2866d0c36 0x10cc3e584071332 0x298c55780c91dea)) (q (w 0x520adc433027e 0x287c0cf8b29094e 0x24f20d3c04d1cb2 0x8e6219813f14c6) (w 0x102c3a4832d0235 0xb6e55785c10d96 0xb146638125137d 0x127c16d863f0d32)))) (q (q (q (w 0x2c8c361857902aa 0x3bcc0528531032e 0x18542a7855312f2 0x2abc3548999138a) (w 0x8e4418813f14c6 0x3bd477788330c36 0xb6e219815b0192 0x3bfc63d86b915b5)) (q (w 0xb6c53f86cd1de6 0x2abc4cc861b0472 0x56c0648ef51dde 0x8e609f8a630866) (w 0x2b041b88b1f15d9 0x3b8c0648ef50d9a 0x2abc4cc8ef30472 0x3bd453f813f14c6))) (q (q (w 0x298c49e84330192 0x10cc0ad8eef027e 0x10844918ef085b7 0x1d24716872518ae) (w 0x20c456f8b230c02 0x186c3188b251dfe 0xfb441985530d96 0x2abc31785c30b82)) (q (w 0x56c0648ef51dde 0x3b8c09f8a630866 0x3bc2181c2db0472 0x1dc40aa842114de) (w 0x2b7c59186c31c5a 0x20cc2a98b250a62 0x32477a8eef0c5e 0x8e4771843302b6))))) (q (q (q (q (w 0x32616d8303090e 0x300c77a415b9dce 0x4fc70889790a9e 0x356211cc0c91c96) (w 0x14c6d9415b82b6 0xc0e2b189ee85b7 0x4aa1ddc561192d 0x10c41df80dd1b92)) (q (w 0x13411b84bf13da 0xfb629886c28257 0x16c435f83c70b4d 0x24dc35a8b3e8867) (w 0x14cc621890d10f2 0x20343eb879910ee 0x1b041ab898f178a 0x104a247c8810c4a))) (q (q (w 0xfa42dc8679043e 0x1dcc20d845b094a 0x1f5c3cc8bb110f2 0x13542b58625101a) (w 0x21e210fc85710ea 0x123c10f8ed71762 0x20343eb8799041a 0xd5c4c78bc516ee)) (q (w 0x87e44086250d82 0x222a1e4c5230791 0xca4437441b97f6 0x35b2247ce0f107e) (w 0x11a427544918552 0x128e0388ca10b16 0x22d22afc6251ac5 0x1adc42e8873180e)))) (q (q (q (w 0x19bc10f45c3845e 0x170e2e18601849e 0x170c335c5e5148d 0x2d6a2e1c6b11806) (w 0x1afc4828ccf0d6a 0x300c11788870c4a 0x1efa337c7e9049e 0x300c523469f9352)) (q (w 0x2362337c66f0edb 0x333c4c747718d6e 0x300c11786b90f7b 0x150c6b0466f8cde) (w 0x19bc60f88f50afa 0x170e2e186af0d62 0x300c27c81ad0b19 0x83c35d41ad9d2e))) (q (q (w 0x267c155420f871a 0x1734164820f04a2 0x5471185e50b92 0x15842b184f507c6) (w 0xb6c07181ad0a9a 0x150c234847109de 0x170c5ea83bf00de 0x9340e441ad9806)) (q (w 0x328420085cd01c6 0x32941c78a47041f 0x3a5c27c81851806 0x80c0ae424d9b66) (w 0xb262118ddd040e 0x83c07183890391 0x390420085cd002a 0x93418182c90bea)))))) (q (q (q (q (q (w 0x13ac27c8ca1030a 0x6b467b84f11b66 0x1ac474b85c300a2 0x1c41ee810a835b) (w 0xa6c11881e303be 0x176a0e4c2071466 0x17d41098a610922 0x13bc65186b10392)) (q (w 0x158c2be8cf7002a 0x6b427b84fb0ac2 0x1abc74b85c300a2 0x7263e6821e835b) (w 0x83e35b89c51b01 0x93660080ed1b19 0x19a41a581c9049d 0x17d45f1808b0cc6))) (q (q (w 0x19ac5ed80c31d76 0x22c74d8a468117 0x158c0b280151946 0x13dc27d824d0ac2) (w 0x6b427786af0da6 0xf1c107408b8b86 0x7260d6860109d6 0x33640e48e611a91)) (q (w 0x13e425887ab0a9a 0xf8403680ed1b16 0x13ac277808b077e 0x6b435786d30b86) (w 0x2d3c60484f08117 0x150c2a284f909ee 0x6b4357808b0afa 0x92c309408b8b86)))) (q (q (q (w 0x7260f58ac4835b 0x3342107c5211b5d 0x385a125ccd3125e 0x3baa164c0d7000e) (w 0xb6e47c8b29092e 0x205a1c6ca610029 0x39c276438f8952 0x34cc4828d208847)) (q (w 0x12c62f18d72892f 0x300c4e285d916f9 0x15f65ad864111b6 0x23642ec8c0311c1) (w 0x15f64e28b5b0afa 0x1afc28e84eb0451 0x18dc02989c50ad6 0x300c45a40538afa))) (q (q (w 0x2342029c05311c2 0x231454f83d30866 0x16644e284b10c82 0x190446c405380a6) (w 0x18b450244b191b6 0x1ae446d457d855e 0x14c35845c9914e 0x17364c484f080a7)) (q (w 0xea300c6d30419 0x5942ca8b9d084a 0x343413c807102d2 0x254c0d583ab074e) (w 0x9e60d18c2082d3 0x2d4a212c2990745 0x3a461984f107be 0x4f6608813c8c5b))))) (q (q (q (q (w 0x19a646d854f11c5 0x235a335c3711961 0x25d4334854f130a 0x13242cb8d4e8cdf) (w 0x28e44c788db11d2 0x1ac42f18e111562 0x189468786be8f7f 0x300c3df47cd930a)) (q (w 0x1c23dfc7d1148e 0x227a0b2c27d02ca 0x141643188790a0a 0x24060a881550235) (w 0x43a494c59d1401 0x43e4818933031a 0x10a421883fd0149 0x2962f080a4831b))) (q (q (w 0x10a64098c5f163d 0x114c22e819909c9 0x1ac2a44199921a 0x18c672445380de) (w 0x1b540d58eaf0756 0xed41db492f857a 0x1e2c2cd8a26876f 0x24de16686a70f92)) (q (w 0x1ccc09c81bf1695 0x1cc02a89370e32 0xb343538c5d00ea 0x32c2d582f68e33) (w 0x148c62e86a70e32 0x204238cc2cd06a6 0x13641798c6f064e 0xb3463188050e32)))) (q (q (q (w 0x2094295882906a6 0x254c40c47198a46 0xbdc0eb88090bca 0x24de7088353059a) (w 0x1b3c4a9855f0b11 0x36944a9455f8bca 0xb742af8819173a 0x24dc06180d1100a)) (q (w 0x209438c88391c22 0x28ec29585231052 0x162635a815a8abf 0x2c6c41046cf98ba) (w 0x1ccc6c4455f8abe 0x1ad4412850714f6 0x27dc0ad85ab0d4e 0x1f243c58c5d0d86))) (q (q (w 0x30c02b82f703a2 0x157e1a982cd0abe 0x212238cc5fb02b5 0x34c40b489d9065e) (w 0xd0c64f83711ade 0xb7419c8a390a0e 0x1b442648353059a 0x5a626488d11476)) (q (w 0x24de0eb84db05ed 0x236c49b8c9f1d71 0x1a9c75881691192 0xd4c16689850b2e) (w 0x36241a88c26926f 0x30b42cd85ab026a 0x157c1a982cd1602 0xd4630d862f0c62)))))))) (q (q (q (q (q (q (q (w 0x24dc4668b9111ad 0x28e451d493786a6 0x17745f588da92f3 0xd44362498992a6) (w 0x5a43e087fd0a46 0x2fac4b8835311a2 0x25e449b89890da6 0x5a46678a3a82d3)) (q (w 0x2fac49588b682d3 0x384416e83391b52 0x2e54435435182d2 0x1ab42ee85e517ce) (w 0x2fac36982cd06a6 0x17961a881691c22 0x2fac46885dd12a5 0x17941a881691c22))) (q (q (w 0x5a41a98ad486a3 0x1f409c416986a2 0x238c49f87e486a3 0x17961a98beb1a9a) (w 0xb241978a8110c5 0xd4c16689d905ee 0x327c43146ad89aa 0x1cd438686ad03ae)) (q (w 0x22bc37c86e70da2 0x157c5e186cf0f62 0x2b7c49f85e502d2 0x17ec1a986c308be) (w 0x22c20b4cc5d02b6 0x5a62f2816911fa 0x2fac45b45e5981e 0x5a60b48c030bca)))) (q (q (q (w 0x141c53d81b71695 0x8fc09881328bcb 0x20042af8dc3132e 0x582098c1690f8a) (w 0x3172099c3a51a1a 0x2a646e141618e32 0xb342f28abc847f 0x17961a986c318ba)) (q (w 0x370c4cb8351037d 0x32c353813902e6 0x1b0c62e82cd09b2 0x362429181c106a6) (w 0x1c6c38687350592 0x2f0c61686e70df2 0x117c012855f059a 0xd4c361815718ba))) (q (q (w 0x56c2fd835305ee 0x379a0dfc2cd18ba 0xccc06288011882 0x5a42af86a7037e) (w 0x317422f802513b2 0xd4c17b86c302ae 0x2f0c37341bf859a 0x317422f855f0e1a)) (q (w 0x305a164c3530d86 0x13bc46943518a0e 0x2bc16480d70666 0x27640b481bf09b2) (w 0x55c28e80c3004a 0xb341a982f70d86 0x221c6ce8c9a81af 0xcc41388327111e))))) (q (q (q (q (w 0x18c016415785ba 0x12dc55f869d1586 0x540288e2e805b 0xeac09981a3032a) (w 0x3aba099c2c519c6 0x56a0dfc1ab005a 0x317430a86950cb2 0x2eca164c4b70daa)) (q (w 0x2b5c3f588c9161e 0xb3469a833318c6 0x1b0c22f80270abe 0x35c62e826d06a6) (w 0x1f4c2f0899c85ef 0x2c3c1ba85ab155e 0x1dcc5d98377171a 0x157c166833315ae))) (q (q (w 0x1b0c22f802702d2 0x35c62e826d06a6 0x149c2f286f48d5b 0x1ab43e7884b0e33) (w 0x9b42c482f709aa 0xd4c62e86c308be 0x11dc06b80270abe 0x1a6c162886c85ef)) (q (w 0x4c4477865b03ae 0x162446e8527161e 0x1b0c30a845f04da 0x9c2af835318ba) (w 0x200423b808f01ae 0xb242b582f702d2 0x3442098c6d5096e 0x75c06b42c9814a)))) (q (q (q (w 0x362429389fe85ef 0x29ec09a87330dea 0x91c2cb86a71212 0x231c47581d903a2) (w 0xbdc43685ed0bc2 0xb3440082c911ba 0x9c0b4855f06a6 0x1ec2f2413581ae)) (q (w 0x2b5c35687730dea 0x157c166833318c6 0xd4c361845f004e 0x1ee06b8c5d04da) (w 0x117c013855f0e31 0x317413683530d86 0x294425424781ae 0x1ec3e7883d048e))) (q (q (w 0x15ac09a8aa102d2 0x140b08d8880f7 0x13643b982470a0e 0x1be439a856b05e6) (w 0x117c2d586a704da 0x9c1a986c318ba 0x4d6166855f01ae 0xb7464d813304e1)) (q (w 0x2b4409a41618daa 0xce43618aa102c2 0x58603d813106a6 0x2c35384cf0271) (w 0x1b9c37a85ab0e36 0x27d40b5862f004e 0x2f5c0ca8051046a 0x200436a81cb0c2a)))))) (q (q (q (q (q (w 0x13ba164c86d058a 0xb24362851d0186 0xdcc6e181b704be 0x34446988971522) (w 0x215456b8c1d05e6 0x35c098807b02c2 0xd4c166855f02d2 0x4ce36a813284bf)) (q (w 0x4cc44b832504bd 0x4c416e833910da 0x5a40b0885500f6 0x362203dc0d703ae) (w 0x392c0e889f706a2 0x1be439a85ab0d4e 0x157c16688e515be 0x117c06b826d004e))) (q (q (w 0x1ec62e83530d86 0x2a7409c413182d2 0x1c6c39a81d11b12 0x2b5c37386f90ee6) (w 0x9c2af82cd0666 0x1b0c22f80d704da 0x30744fb8c5d06a6 0x135442583330267)) (q (w 0x5861a986c31472 0x58449f87f3048d 0xd4c03d81310d9e 0xccc631813280f7) (w 0x23c43fe8853048e 0x5a41a982cd00f6 0xd4c6c7407b97d6 0x2fac3fe824711b6)))) (q (q (q (w 0x4e403c8b368263 0x6dc05b85070ee6 0x25741b88dc3132e 0x16ac09a86a704e2) (w 0x15ac36a81ab1542 0x4c403d82cd05ba 0x157c373871b0de2 0xd4c361845f04da)) (q (w 0x4ce06b802718ba 0x1fcc49f89f71ced 0xe0018079000a 0x4e403e8173047d) (w 0xb344fb8d89016e 0x1be439a86e70e36 0x1b0c22f855f004e 0x35c62e826d06a6))) (q (q (w 0xd1c1bb8138800b 0x1400381b70682 0x16ac3538003048e 0x1be438d87350266) (w 0x9c2af82cd0dce 0x1b0c22f80d704da 0x55a001cc5d06a6 0x2b441a18371163e)) (q (w 0x4c40018531029a 0x1ec1a982cd0d86 0x6ac1b88d988007 0x53447283430daa) (w 0xb7419c81490a62 0x2fac4788353059a 0x13646d1407d82d2 0x16ac19b82f30d4e))))) (q (q (q (q (w 0x444166837303ae 0x1f4373873d0e1a 0x9b42af807b0006 0x31741a986c308be) (w 0x1a9a05bc0d7004e 0xb342d585e5000a 0x157c37a81691002 0x117c06b826d004e)) (q (w 0x6dc62e83530d86 0x1b0c03e80b71b86 0xc03d80d706a6 0x1ee25b8c308007) (w 0x1203ec7af0ba5 0xc45c40b78a0e 0x6dc05b413182d2 0x1b0c06b8dc3132e))) (q (q (w 0x1c6e540b786a6 0xddc3f18247000a 0x16ac38d86a7016e 0x9c2af82cd0dce) (w 0x1b0c22f80d704da 0x160018c5d06a6 0x38641b88b1f1089 0x53456883430666)) (q (w 0xc36182cd000a 0xe098835302d2 0x160388ca112c9 0x68c2c3865b1a79) (w 0x35e61e8572816f 0x7bc4c0848507dd 0x24a466d4131976a 0x248426b835706aa)))) (q (q (q (w 0x2cc415841338d82 0x9640378d26826b 0x110c30986b7106e 0x84410980dd002a) (w 0x337c18e41398b96 0x1ad4412414d8bb6 0x177c5e985da82c3 0x6de04b809d0cae)) (q (w 0x20d211fc10d19bd 0x7ac0db8247924e 0x6de04d8097044a 0x20d212cc63f17fd) (w 0x26c04e85dd0fe2 0x2084291816084bf 0x1b0435f834d1866 0x2e7409c87068593))) (q (q (w 0x342401d8c31002a 0x20d42ef86d51bb2 0x6ac16486150c4a 0xf4c20c4139950a) (w 0x204409c880c8593 0xcac1988819100a 0x87412f8839066a 0x14840b04139836e)) (q (w 0x4e40b0c8291796 0x20e41988bf88273 0x20741e98bf2836f 0xbde0d58a3e84bf) (w 0x2d142e882591069 0xcde33b883484b3 0x26c04e863f0cae 0x105c1fe881c868f))))))) (q (q (w 0x25c04e825907d2 0x27ec71841398272 0x1d403b80550272 0x96602b805900e6) (w 0x25c04c83350235 0x20d4029867486a3 0x274409c809b013a 0x1cc718861b1032)) (w 0x1dc02c807500aa 0x20340db813900ae 0x1b784b2 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,483381),(2,1013427027637010588),(5,14647012050793696116740),(6,117110472089753),(7,6107414559),(8,6107398173),(9,122059616534681),(10,13825851550),(11,1080987070099832890),(12,981874339568910491),(13,981891931754954907),(15,3800358079344857653273),(16,62129319837744),(21,1085498367583641769),(22,633898146455049156085656453280),(23,831929559864841930209755471897),(24,382846104058011673),(29,13423149193),(30,873798943896756375),(31,106665380077737),(32,905329640121639065),(35,145138219417609),(36,145140366901257),(37,145140367032329),(39,11275534473),(40,13423018121),(41,136905305702511),(45,1677910021),(48,15089778950057228369924),(49,15906611389),(50,12886392953),(51,7248601156),(52,30789882634260),(56,13691617436),(61,8892344075503846039705),(62,8781695141206245695646),(63,13503521126143666995231),(64,14942214005766452543494),(65,12147916861),(66,7248076835),(67,252231819259592726),(68,574473698879455158262861996185),(69,1121528263711826120),(73,1040437629345521833),(74,116561924366499),(79,954862638013374616),(80,104465886945443),(81,103366241058837),(82,1117025214377189545),(83,13020446739),(86,3357690240578678210564),(89,2066265037430329606163),(91,596758434229893701691321483425),(93,7822234731155253559447),(94,102265185853589),(95,106663500800151),(96,873787398487720084),(100,128655813451885),(102,18611281269361338211172739286596370436),(106,10182836931263069331474),(107,101553901355201108105560096),(108,683368291194011359987143745544),(109,10182981059645553180693),(110,873797844385079445),(111,959373384130699413),(112,873797844385112213),(113,959373385405841557),(118,810737553594581141),(119,954852741670437013),(123,1252017190694215698),(124,1252030385236402194),(125,8892235973167320187033),(126,4868256207162478308273798868369561),(127,8892375605648502759575),(131,837768498012119080),(132,990909029500231852),(133,106664910143639),(135,1040442027056324760),(146,128654135631929),(149,596757224935031098305372561561),(152,12027741046407094935587),(153,2190755278534951031773974174498820),(154,1369156412416294952),(156,129208118747153),(158,873787398823321748),(159,15705366637),(160,986394981894971547),(162,1080961229026320552),(163,1080992019110387912),(166,8671010155021345276062),(171,72844791214251076483489845),(173,1917037),(174,999899734268461214),(175,1008905833139126424),(176,15772418065),(177,9445800440359965671612),(178,112162870960277),(179,72543851211623300177567893),(180,16710590517),(183,427872753006354440),(184,1270064574820999191),(190,255039223769719423767624597508),(193,131953879056476),(194,119857237680279),(195,873803341943267476),(198,9150571463241031516296),(202,8892393616748611903657),(204,4382480288133751915482349898259242373397741572),(205,1297089471455674396),(211,72846340826361249263853721),(214,8781713157803979694253),(215,131956831903838),(216,67707705076185278780219528),(219,127004599197713),(221,11476992165),(223,633898146455049156085924888729),(224,5704687645),(228,129208120107047),(230,463899901496205347),(233,123156577083445),(237,10773132750418941878306),(238,8560068465856640999560),(242,94569275629730),(243,596757225156414555084433989785),(244,98967590600869),(252,2089298664070889265111775794298884),(253,10846928735012546469922),(254,10847144907794660253730),(255,10847144912193109418018),(262,123157383282747),(263,53332421287981),(266,819750800968704162),(267,1035923583082487970),(268,1035927981128999074),(269,1035927981531652258),(271,1080962877890191412),(276,1053965472334954589),(277,954869236425367636),(278,77379849507372709350514848),(279,136905305038960),(283,8560113508450185797768),(284,128655813353567),(286,132507057873052),(287,1076489519061459095),(291,1966097),(293,55312820688220437656838164),(294,891811692736086165),(295,16711630906),(297,1058459173606678686),(299,1058448727910678691),(303,13422469137),(305,1459212463790161989),(312,810740300024061992),(316,77379554409009875885883551),(321,71335294173751263377039523),(324,30789480030244),(329,499930348118155272),(330,770095),(334,127558852419759),(336,8707723493685574607012),(337,127558852403371),(344,1369121227842879528),(345,1369155862660497452),(346,1369155862660481064),(349,72846562137745039782396073),(355,77380107761789741485588640),(356,46734613487624),(363,53881774465043),(364,15287846144530282596244116079808397316),(365,12953510041),(371,132506654941337),(376,77380107761789741217128608),(379,8301994206004948181128),(381,188186834760201105790816354310),(385,15100993695),(394,32439284318230),(395,8781690619464139595927),(399,544992183720534057),(400,106115154362527),(401,1121513417351569544),(411,1080924389077549073),(415,77380144799411770624581785),(418,122059281137766),(419,131407411994641),(423,210470662604424519479910858758),(424,544958096578084881),(432,112163139592379),(434,77682376290324982141395107),(435,869297544702107805),(437,112163139592373),(438,112712828297402),(439,126455112409128),(453,102816619421846),(454,1040444776372428958),(455,62128917274697),(475,4631060530),(477,15101190345),(478,843853),(480,13624737989),(484,1845909745803500197807533896810500),(487,2292152474295126295339979270832132),(490,6577365069),(491,11953868503918762827842),(496,112163609419970),(497,1035941177416278210),(498,9187437925391297478809),(499,131956025909338),(502,6510051357),(503,1468216364308684866),(504,1468229558850871362),(514,121510263562434),(516,3579091728801565548576),(519,30789882732585),(520,925756),(525,7822239204514619531318),(526,8892393620047146705065),(528,959372836052836505),(529,990909029164490905),(530,7121298999746925748384),(532,1035928530884771993),(533,14462675240287337824262),(534,1076469725302087863),(537,14295072866),(540,7859182274594238537897),(548,136904701305001),(549,5192893617573557325527650999599297),(551,15786103801519406409080031750452805638),(553,121510666338477),(554,3579091739247865643085),(560,8892389116999288594608),(563,8744797139563191902377),(565,6107340829),(573,62129655504975),(574,663631),(577,6912860198),(580,58829375463459),(581,1080987619654467784),(583,819754098428944425),(584,131405465510039),(586,1040445327000658083),(587,1080990366889853038),(588,3136275288292529184804),(589,127558852796623),(592,2292152470062705267505270049783812),(593,9445746397715535069340),(595,1044957722989633672),(597,12396644407632502292552),(598,12396716465226540220488),(599,101553901350688712183808008),(600,1080992568060010586),(608,1008921229322191048),(609,42540164200561700643981368677119492245),(610,75264487753128167343661208),(611,1080987069898653896),(617,14757800629119163580434),(619,7248453715),(621,46734814511125),(622,29924345512703687286759474),(628,1080987070099226717),(642,8855419042366013898842),(650,382836208453320729),(651,842268249215500451),(652,1116998272919437369),(675,8671014676764122488990),(677,120960574128231),(684,237713202851774099552966148102),(687,3959857169),(702,508960089106128937),(705,72846451614928575923609761),(708,1794157),(720,8781713157804114108586),(721,56630352330787),(723,14295793757),(734,16039501879),(735,7583735853),(737,136905305628825),(739,7181402189),(740,131948912263226),(742,995412629060599956),(746,15101321390),(747,1044962120096538807),(748,7248552027),(759,12886433898),(766,1085494517615108254),(767,53332421337143),(768,9482747956308877836347),(769,120960574849045),(770,90069069184355891866329122),(771,7584178250),(775,1080992568059838500),(776,8818602124757169373347),(782,7181344845),(784,7584096347),(790,959377234099347609),(795,16108069098),(796,7382818854),(804,1085495069049077913),(805,58830784684073),(807,56629546901545),(813,132507192090782),(818,105565666418781),(819,7181082669),(820,1080987070501879903),(821,69823288326490336575815743),(823,1080990369440284767),(829,918840439003775129),(830,544968543952085028),(838,8892398120349648781472),(839,102816485318825),(847,123707340431513),(853,905325783575633975),(878,10201006085),(879,14351864145614343290884),(880,9777116656828877504516),(881,14499438098204019703812),(882,1769969080590188548),(883,14794631044877875544068),(884,15089787958356128956422),(886,72846082585455016682102953),(887,3252489),(888,14315015698961427202052),(889,274855031065936169931680825348),(890,14610163604140780027908),(891,120408737923126),(892,14942204997467551956996),(893,14647120164676906270738),(894,14351918195407746891782),(895,27808061123984894952865796),(896,14610172612439680614406),(897,14351972259497553444882),(898,3186987),(899,127008559980710),(900,2285845),(901,3252501),(904,151098332143503642042877495923767377002502),(906,3186971),(907,3219739),(910,7583785005),(913,210474893807931214330339803142),(914,3219749),(915,240183944479035117016379867140),(917,3252519),(919,1541619128760588146333754964705284),(920,3219755),(923,33852800861986789043453958),(928,3219773),(929,414377899526103065),(930,3219787),(932,193137688850243785514731831302),(933,2190742902761188107899069329088528),(934,8892344075503443386521),(935,3219781),(936,3252549),(938,3187015),(939,3252551),(940,3285319),(941,3187019),(942,3219805),(943,9445818463007429484711),(948,123314566103752037328519176),(949,127558852468899),(950,136905305669857),(951,72846488539946320928448670),(952,119859317653594),(953,1947341606001797778061369811271684),(954,5167816745),(955,8892199942722308874400),(957,4899495972),(958,277330609097560008754959876102),(960,927841590474686518),(961,7181492286),(962,30790016974879),(964,29017540363932835590045702),(966,274750366615412774),(967,616566682935558007948657262677),(969,3136275286093304504340),(971,8892380105951139299488),(973,1035930181091246174),(975,16711999657),(977,6107603012),(979,1040451923399336089),(980,188421),(981,15100797078),(983,1040440927611838622),(985,59380540481577),(987,6863008549512208138260),(989,117110136406169),(990,119860996079729),(991,1121528262839312565),(993,136905372541121),(995,1040440369533616183),(997,6913007695),(998,126458467852373),(1000,16711999689),(1002,869299193499615340),(1004,99517077930132),(1006,9445818463006825767088),(1008,32439351549993),(1012,15503646873),(1014,14295793821),(1019,7859249834636969795720),(1021,7859249836836194402440),(1023,884741),(1025,1053954476615459010),(1027,117110941851801),(1029,69521056871586679282237592),(1031,8892344063958369992840),(1033,12282282137),(1035,6510305360),(1037,32439351566374),(1039,113262516822174),(1041,1008908583192854624),(1043,8302034753246813757593),(1045,100065961246871),(1047,126457461932231),(1049,843823),(1051,102266125508775),(1053,132506654728361),(1071,7379454280955094016037),(1145,77379554481075716596367509),(1146,117111143178393),(1147,61662338058802992224895112),(1148,13289054361),(1149,14462598659850004201478),(1150,16712081601),(1151,8301926641564237709462),(1152,274750365541539848),(1153,15503966409),(1154,7382458423),(1155,8892344074403931758752),(1156,6577299529),(1157,188181697009966716149051817988),(1158,14499483139698522718212),(1159,1582216129875072045039775274549252),(1160,3800308533151081578537),(1161,81919790981202),(1162,3320792278522405650501),(1163,7382851658),(1164,905316444572688534),(1165,62129789820970),(1166,1058473471284469929),(1167,116561118208091),(1168,7248601124),(1169,53881774612516),(1170,6913015887),(1171,925713),(1172,5503410211),(1173,136905372786913),(1174,6107602949),(1175,72846082662024456885887129),(1176,127007083274406),(1177,15503794326),(1178,98959805005829),(1180,6912770084),(1181,843781),(1182,56631426146377),(1184,7584145470),(1185,9445818439364976648352),(1186,1826878),(1187,1499286),(1188,120409812099222),(1189,127005875314838),(1190,3959881783),(1191,6510305342),(1192,3136315825087020687397),(1193,136904768757953),(1194,127008492773526),(1195,14315182354689708654596),(1196,106115422920868),(1197,120960574922947),(1198,9445818439365110866080),(1199,7584145444),(1200,6107602964),(1201,647230),(1202,120960574922953),(1203,127008492822678),(1204,136905372737737),(1205,15101288598),(1206,1826926),(1207,6510207008),(1208,140754200436967),(1209,100063678734341),(1210,131956832206944),(1211,3758301189),(1213,1071984270166646953),(1214,106115422937238),(1215,508967237945073719),(1216,6912786470),(1217,4095600572761775923226),(1218,925799),(1219,1884165),(1221,34155954870274058874830852),(1222,252231819259576340),(1223,925788),(1224,1035941177416278213),(1225,5704884297),(1226,508960090515644448),(1229,127005875265686),(1230,569483248557709473859642834972),(1231,1564766),(1232,132506722296015),(1234,123708951306390),(1235,1957950),(1237,1035947767908540511),(1238,1941564),(1239,123709353992388),(1240,9445818439365111021737),(1241,959366237170901142),(1242,1957982),(1243,1153054010859290831),(1244,9445818456959444811977),(1245,23576304192445988286431238),(1246,9445602263833278406807),(1247,2693476858882863341588),(1249,1013416031312617608),(1250,16108044397),(1251,1085495069048692899),(1252,8560329682332281020552),(1253,1080990366889853022),(1254,128656686538949),(1255,1548401),(1256,136905372786881),(1257,59380205264969),(1258,7584178268),(1259,954862637811957911),(1261,876636),(1262,9445602257235134496829),(1263,414377900465627161),(1264,1071983718397690025),(1265,7181492262),(1266,2190737947072354134568794595860508),(1267,62129588412489),(1268,15435915332),(1269,7584178244),(1272,876612),(1273,12148047980),(1274,131405465313438),(1275,876604),(1276,3615944675205281366052),(1278,7248552021),(1280,53881573171235),(1281,117111142907997),(1282,508966138030923824),(1283,508967238280945737),(1284,59379802611780),(1285,123157852536928),(1286,8560194570494699405465),(1287,7584178270),(1288,1044962120432017571),(1289,1071983718196240547),(1290,1248973776296091386660318682958286283830509572),(1291,50583239802953),(1292,252230719546662932),(1293,1548380),(1294,60480052191267),(1296,129206844031034),(1297,508960090515800137),(1300,8560244123836442230920),(1301,802861),(1302,633898146676333506727967891529),(1303,995398883889938589),(1304,7858754358953634054180),(1306,9150666052577101668520),(1307,14899470489),(1308,123159933780061),(1310,1810545),(1311,959366237170901128),(1312,1085494518890488010),(1313,8265096218100487651410),(1315,16108011712),(1316,131953878474810),(1317,6308716599),(1318,7181492318),(1319,9445818463005818880111),(1320,837761893560393765),(1321,1117024657037189227),(1322,50583642480713),(1323,12281823271),(1324,123156108107928),(1325,8560099994902725992584),(1326,1071984270166532259),(1327,102266796671027),(1328,127006345191599),(1329,15705358435),(1330,94569275646117),(1332,6912884786),(1335,50583239729172),(1336,12752183335),(1337,62128581681225),(1338,62129319878729),(1339,7584202832),(1340,1080992565913108574),(1341,14647124667723489001476),(1342,50583642480708),(1343,6510329885),(1345,59380540809289),(1346,106115154305177),(1347,106115422937254),(1348,1004408282839204014),(1349,1157531219791372454),(1350,72240328331501648645210266),(1351,8560329694975725133975),(1352,32989308706842),(1353,127006345191593),(1354,11953976594708134690852),(1355,508967238280912973),(1357,72846562326919315621159088),(1358,6510043167),(1359,7248633924),(1360,66524413337641),(1361,1058459725174702275),(1362,14899863747),(1363,9445854494001390379061),(1364,16711753897),(1365,1548396),(1366,7584178218),(1368,131956832108628),(1370,1080992565643952187),(1371,18611342128974990463307539328226426886),(1372,7382769755),(1373,14352066847730554765318),(1376,6510010399),(1378,129208120107174),(1379,62129789739081),(1380,9445818464106941358256),(1381,7181443157),(1382,7584178236),(1383,1071984270166646959),(1387,252230719546564633),(1388,900825484765077586),(1391,6509994013),(1392,9445746397716004724889),(1393,122609439637699),(1394,1071983718196175011),(1395,1044962118888358051),(1396,1008928922883293336),(1397,4464440855001540362265),(1398,128655075156022),(1399,819747501359702073),(1400,117110941851805),(1401,104457228713991),(1403,819754099503210553),(1404,864790095776915513),(1405,126458065084500),(1406,50583239802957),(1407,188180185373013794954013704196),(1408,53881573171253),(1409,12752183319),(1410,6510329873),(1411,3468397758508429402131),(1412,109958746873863),(1413,13958435557536798704387263746931818500),(1414,132507192058014),(1415,1582216135013560243774555336785924),(1416,1008921229187940551),(1417,9445818463007428960337),(1418,32439351566358),(1419,8892344063958369771673),(1420,58830784749609),(1422,53332622835743),(1423,12752183449),(1424,1044962122177134793),(1425,6510043165),(1427,58829979541554),(1428,14899667097),(1429,8560329681232299581576),(1430,29319919527904218072530948),(1431,6863008538523467964552),(1432,7583703087),(1433,53332421550153),(1434,436900846606327881),(1435,14351949740946371952644),(1436,436899197338689561),(1437,77380144857966262831554733),(1438,9445737374571684036767),(1439,1080992565509873716),(1440,1080990369439408224),(1441,62129588101175),(1442,1085496718383702214),(1443,1958111),(1444,59378191736873),(1446,360328106927792153),(1447,810733705035440277),(1448,2693476862731758125081),(1449,112162871140533),(1450,9187518997331415728281),(1451,59380205002793),(1452,7181082665),(1454,131956831944798),(1455,59379332751396),(1456,6510313551),(1457,127005875314841),(1458,132043682994921191422674445203847115751428),(1459,810740300024062005),(1460,5192893616666457123424463413010607),(1461,136355146301539),(1462,30789077336081),(1463,1035928530884771990),(1464,7248240685),(1465,8634112156677161943098),(1466,127007083389081),(1467,131956831846452),(1468,16118431025925765391112385215990906884),(1469,1080990366486618164),(1471,1053968771675185248),(1473,132507124949193),(1474,46734143701000),(1475,128654940856372),(1476,1486237360290619461),(1477,6912581673),(1480,6107603004),(1483,1008908583193346100),(1484,873787398823288983),(1485,1801489334609272867),(1487,12282175583),(1488,77380144848956864553558189),(1489,283757564930498568),(1490,1085497817156591772),(1491,8191246112241733541896),(1492,1116958684661334040),(1493,53332421337141),(1494,995395033988538504),(1495,120960574906568),(1496,4169374020661116190724),(1499,499942994246705177),(1500,103366240927781),(1501,123159329726664),(1502,1818647),(1503,1085496718316200105),(1504,963146972382850174830203944964),(1505,434221),(1506,483373),(1507,102814538612760),(1508,34088820293677),(1509,6510313489),(1510,127005875314751),(1511,16712081639),(1512,900763910636969992),(1514,128106796474565),(1515,77380144857966264442167465),(1516,1801492629721169948),(1518,104465886994595),(1519,122049414758407),(1520,30789882683399),(1521,1071983718196240559),(1522,14898749463),(1523,136905304703000),(1524,91882494613610099357548552),(1525,7583785013),(1526,14697709585),(1527,8892344074404200194208),(1528,7584047183),(1529,13422329873),(1530,7584178238),(1531,959378883769442473),(1534,7583785007),(1535,7584202769),(1536,878300893853974677),(1537,16711950529),(1538,117110136315997),(1539,62129588052009),(1541,382846105198862361),(1542,9445746397716005003417),(1543,16712081633),(1544,106663500832919),(1545,117110606307485),(1546,1085496718383702182),(1548,6912958543),(1549,306275564543836180),(1550,270246767524782099),(1551,120960574726297),(1552,77378779596215884910428319),(1553,671067132951470088),(1556,1927017100693637863179502787624964),(1557,1468216364308684869),(1558,5503361059),(1559,129207246733370),(1560,8892344075503913148569),(1561,117110606307481),(1562,130304745840813),(1563,6510256188),(1564,1724175665335251888982071854546948),(1565,59379332751380),(1567,77380144857965714686615757),(1568,1751954682080706564),(1569,7248502869),(1570,5192801996408205302106557800194184),(1572,1013430876397641887),(1573,132506923622601),(1574,7584104516),(1575,50583239802930),(1576,1810540),(1577,252231819058208793),(1578,30790016974895),(1580,106115422937111),(1581,869295345141883030),(1582,7248240693),(1584,7584096335),(1585,4464494904794943995929),(1586,14462751801482010001480),(1587,188185324230183448801647394820),(1588,7584096341),(1589,7583998029),(1590,72846562344937564031951017),(1592,106115422937241),(1593,270367),(1594,12684370005),(1595,794701),(1596,876580),(1598,837759151493054619),(1599,7181443163),(1600,7584047189),(1601,7584202797),(1602,7583752239),(1603,1958079),(1604,6577430605),(1605,819754098429468729),(1606,103366241099939),(1607,12617949221),(1608,12147204133),(1609,1482859),(1610,1053968768722395188),(1611,14899863753),(1612,1121523315103932569),(1614,1008908583326974046),(1615,136905372475561),(1616,123709890928812),(1617,819742003801809045),(1619,1067474619869798548),(1620,1121516718034165913),(1621,995401083450245285),(1622,9445813953358340825247),(1623,103915929772194),(1625,8301940156211544694937),(1627,269893900405549592242462785540),(1628,69823288326490336575815774),(1630,8892398125847408255189),(1631,864791195288543289),(1632,864791194214801465),(1633,8892371081156141301924),(1634,1013420430030463129),(1636,72846562344937562890952873),(1637,7821878900598222798888),(1638,123709353722004),(1640,4464440851153048338457),(1641,4464440851152175808532),(1642,15503966403),(1643,8523395661787611512982),(1644,1040440927007817886),(1645,1541591888941272553707278082113540),(1646,1040444776573755561),(1648,1040440928283123895),(1649,113262651236535),(1651,8523355142587386716296),(1652,127558852468905),(1653,132506654793897),(1654,130857387450534),(1655,72846377827951733141676185),(1656,131953945608298),(1657,127007083389097),(1658,7121231435306550722696),(1660,860287595661549730),(1661,7527140876318724554900),(1662,106115020202153),(1663,6912598057),(1664,117110136316012),(1665,1044962122109927575),(1666,72846451511316645086986391),(1667,8892371081156141301896),(1668,9445818439364641153184),(1669,9445602261084432310432),(1670,112712626946228),(1673,1947341606001797800579367948124164),(1674,123159530963052),(1675,7181205540),(1676,1080992568865325094),(1677,77380144655277889911382176),(1678,905332939461943454),(1679,436899746759024669),(1680,131956831862838),(1681,71335294173754012357468323),(1683,112163139526820),(1684,1035944469709094950),(1685,60480321019942),(1686,11073765444),(1687,7859231815839272689813),(1689,131956831895610),(1691,14698537158),(1693,9150666026737168875640),(1694,72846562344933714600403120),(1695,8892402623947866644649),(1696,136355549855864),(1697,128658296373316),(1698,8855256894083771007033),(1699,98967321247761),(1700,131957100380254),(1701,136905305620672),(1702,16108044348),(1704,1080990369440235622),(1705,5704736797),(1706,14315177848892333588552),(1707,64382827039865519780061333),(1709,837768498012176421),(1710,16108044380),(1711,113812272791734),(1714,112163139526804),(1715,1053968770869657662),(1717,1116994974249844828),(1719,954862088324022309),(1720,72846488539946319787458718),(1721,131957100691567),(1722,128108541468858),(1723,106115154436265),(1724,1116992771199557683),(1726,67103463585865191487127708),(1727,954865387798429759),(1728,1053941280126369860),(1729,128655074820150),(1730,72846488535439421625344175),(1731,46734747664413),(1736,1008922876978110518),(1737,7822239208911122407465),(1738,8892344074403931758751),(1739,62129789599789),(1742,8892344059559786389657),(1743,1008922877246545978),(1744,1080966177231274096),(1745,10182981076687983411221),(1747,105565599989821),(1749,127558852813001),(1750,1080995317913739438),(1752,55012766376997380338499636),(1754,8301994212603360493704),(1755,127558852591769),(1756,72846562151259686955204774),(1757,1008922878186070088),(1758,131957100691518),(1759,6863008542919232012345),(1760,810731503931039785),(1762,7822239241349198676025),(1763,7379517383580169338937),(1766,105565600006207),(1767,1080966177365033070),(1768,927847638929727662),(1770,8633760840166997958697),(1771,113262651170966),(1773,131407411994782),(1775,7121267470150010355764),(1776,9445746381770938777753),(1777,8892344059559652171936),(1778,50583239548948),(1780,126456052408487),(1781,6862999526923884249145),(1782,267426181461682414784704806918),(1783,106663500783767),(1784,6912696367),(1785,7121298999746791547040),(1786,16107700316),(1787,240188780772532808756005896198),(1788,126455917600820),(1789,9150395774467387613225),(1790,1053968770869878868),(1791,1053968770064572488),(1792,878301993499820183),(1793,596759038692803501859083255964),(1794,66524144902175),(1795,59380809244745),(1796,131955422748872),(1797,131957301944492),(1798,1035932929870848162),(1800,16711991515),(1801,8855491120851175522400),(1802,508967238213836873),(1805,1153027620096827552),(1806,16712081609),(1808,102816619552937),(1810,8855491120852114341973),(1811,8892375574860164022408),(1812,1062978718233084015),(1813,113261980008599),(1816,579387977797812130688010534940),(1817,131956831617048),(1818,130304208838818),(1819,1044962122109862046),(1820,1080992567657357396),(1821,1053952271215927332),(1822,1044962120968954014),(1823,1080992566852051016),(1824,15503966415),(1825,8892375605648972603550),(1826,72542412185389879429365798),(1827,59380205248579),(1828,8781690621113876734121),(1829,136355146301549),(1830,128655746252874),(1831,72846562326909967893078152),(1832,8892375578158967365768),(1833,67098371689953669362745369),(1834,1080992565509455924),(1835,77379554490089513994952863),(1836,72846340826355751168843929),(1837,1117025214377189577),(1838,77380144857966264442167469),(1839,8634085131779922862176),(1841,14499375053308271304738),(1842,1117009269243183173),(1843,46734747705364),(1844,8634058117330259861685),(1845,8855256909476933795897),(1846,8855337936885220335701),(1847,819750801170038951),(1848,131955623166036),(1849,127006345191587),(1850,864783497633407033),(1852,9150422829054728536084),(1853,837769598329520182),(1854,32342307827884989488349188),(1855,544964694386090003),(1857,9187559539626552664200),(1858,136904701206693),(1859,8560329687829772050568),(1860,954873082366435352),(1861,130306893586637),(1862,1121524415822520373),(1863,100059316658183),(1864,46733002711075),(1865,1008926177526276180),(1866,130303403532450),(1867,123709353795741),(1868,123709823778975),(1869,127558852657350),(1870,127558852812998),(1871,127558852812995),(1872,72544035579927663953559644),(1873,131956832010312),(1874,113812339941562),(1875,117110673219737),(1876,382836758209134611),(1877,1324112719359836199),(1878,9445746396615688069273),(1879,8892344059559652229273),(1881,6510313503),(1882,1035937872303792197),(1883,7859195780993396179095),(1886,130857454854339),(1887,16711901353),(1888,1080966171660607546),(1889,873787398487719957),(1890,46734747344921),(1891,1040455222470893721),(1892,819743653069250709),(1893,1080980471284457530),(1894,7890137142913954516684994110423046),(1895,7379535349597751361594),(1896,158336117121052),(1897,210474894582734991224308023300),(1898,102261695660090),(1899,127008694296777),(1900,1121523315909402817),(1902,1040440928081731742),(1903,1085479673335783580),(1904,8892344065607301841077),(1906,72846303896837706816471203),(1908,8892344074954492879025),(1909,113262651170969),(1917,14967070894),(1918,6107603017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2473701 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x72c09c8c791c61 0x1d403b8055036e 0x4e602b805900e6 0x20a20dbc3db09d5) (w 0x23f440c42599796 0x4e44c2899c86a7 0x15c03b805500b2 0xd4c41a807300ea)) (q (w 0x12163218bfe86a7 0x204a283c21d1a8d 0x8940fa881103d6 0x4e44ce809b012e) (w 0x15c03b805500b2 0x141a2c3c07300ea 0x72c1a880c30602 0x20141a9883916da))) (q (q (w 0x1ec41a43518b0e 0x20c42a6864302c2 0xdc44f186cd0d96 0x204c58f8eeb03d6) (w 0x15402c8139133a 0x1cc03a805700ee 0x201440c832b1022 0xd4c41c8351066a)) (q (w 0x1eec0f18ccc80f7 0x97c410413981d2 0x2024095824684bf 0x17b4123412b80f6) (w 0x97c03d88090256 0x4ae03d88090272 0x2c041a185090d99 0x2944ce88250b2e)))) (q (q (q (w 0x20540df82cd0bc2 0xdc41bf8ce3069a 0xb1436a8d9d1d5e 0x1cc02c805500ae) (w 0x1ec404807700ea 0x4ac40688190d52 0xfa42f38bd0814b 0x20b410585db12f6)) (q (w 0x202404b809d0c86 0x2ffc095c63f00f6 0x296052825f906a 0xf4c41089af17ed) (w 0x34fc40e8bf3078e 0x202409588350c7e 0x26b434d412b80f6 0x3b841d284bd069a))) (q (q (w 0xb1409586cb06e2 0xb3636a807b1012 0xd3432d82390d81 0xdc44ae83a50346) (w 0x1b5416286cb0d92 0x1ec40482cd0473 0x206409583370256 0x2944028333101a)) (q (w 0x1b2a052c09b013a 0x1642095c473149e 0xdac25e812b128a 0x3674757812b86e2) (w 0x6ac12382c50daa 0xcb440688051032 0x20240528811064e 0x23d441040a580f6))))) (q (q (q (q (w 0x9660528258859b 0x14844128c9317d9 0x966052882904b2 0x204419bcb9f1609) (w 0x20341998805064e 0x296052882904b2 0x96604b809d0591 0x241d881db0b69)) (q (w 0x1b943ac898107de 0x1c3c38981eb0e4a 0x1f243c580f9063a 0x252c4ce82dd060e) (w 0x16403d880901e2 0x1d402b807700aa 0x46c08c80a900e6 0x29404b8099080e))) (q (q (w 0x1c2407c41db900a 0x46c08c80d90152 0x1540ed881d04b2 0x29404b80730132) (w 0x2a640282dd060e 0x10641e382590599 0x2a440c8041103a 0x1ec4048097013a)) (q (w 0x205462c81188153 0x26419b88050abe 0x2a440680a5012e 0x2014581811881f3) (w 0x202404b80991b3a 0x76e052825f00f6 0x20341bf80031029 0x3e441481db0152)))) (q (q (q (w 0x6540b040a99032 0x72c49086150192 0x202416285ed0466 0x8441a40f980f6) (w 0x206404d809d01f2 0x84498882c8043 0x13da010c07b1012 0x25c04e841707d2)) (q (w 0x153404dc021103a 0x367440240f9960a 0x1b3408c881906e2 0x26c2a684fb01e2) (w 0x20a403d88090132 0x29420b83e901f2 0x8440e809d012e 0x1644ce8485106a))) (q (q (w 0x1d402b807700aa 0x150c5f7402180e6 0x27625b80148137 0x20d463c81cb1985) (w 0x18fc1a38bff1c62 0x1cc02c805500ae 0x2064010807700ea 0x842e9807b1012)) (q (w 0x3e42f0824681f3 0x8603d88090042 0x205207cc9dd0d81 0x204435b81619036) (w 0x29401081eb0152 0x2044052816083b7 0x8601081eb0152 0xea434e81a30139)))))) (q (q (q (q (q (w 0x308c40240a98daa 0x37841e3882109e6 0x310c1a6851d0daa 0x27dc4ed88290b62) (w 0x1ae44128c7f02b6 0x16640108819058a 0x249c41a81db1c62 0x1ec40480970132)) (q (w 0x1d403b8055014a 0x8602b805900e6 0x20e44938c9f1069 0x206403d88090042) (w 0x8c019890e8043 0x1b8402540558042 0x2bf2011c0210046 0x29cc444404b8a66))) (q (q (w 0x22745c8889e80af 0x1ce19e86cc80b3 0x8438b84c90331 0xecc4ed843680eb) (w 0x5540a584e50a22 0x23ec3a2807500ba 0x2e4413785230992 0x842aa85571886)) (q (w 0xdc01c898080eb 0x1ff436887e280ef 0x30c08b87ce80f7 0xcd41958bde812f) (w 0xcd41958af28133 0x58624f8416814b 0x2c220ccc56315c1 0x25643f141db880e)))) (q (q (q (w 0x96636987e2848f 0x1f4412c8b090fe5 0x1abc03d80770fea 0x179c1fe8db680f7) (w 0x179c58487fc84b3 0x97e03b87f50bc2 0xb2601980391709 0x1f5c0e582470fbd)) (q (w 0x88c01a8315010e 0xc12043c033006e 0x148c5c8834d1226 0x2f62123c7eb0992) (w 0x113429582cd8dce 0xc141a6836b0d86 0x45c08c80cf0186 0x91c3f787a70f9e))) (q (q (w 0x1e401a87870fc6 0x9943f580770fea 0xdc11181cb044a 0x8404387db0066) (w 0x21c5f087d6810f 0x23fc4a787f2810f 0x244201821106e2 0x3bac4098b1f0fde)) (q (w 0x1f3c3f181050f4e 0x21c19583350fb6 0x1ec40080770fea 0x96416487e6810f) (w 0x1f4c3f580770fea 0xd7c17f4247810e 0x45c3ef87d70186 0x1f6c19683151d1e))))) (q (q (q (q (w 0xd416487e719e6 0x1dc3fa80370066 0x91c3e780870fa6 0x1f8c3f5807b1002) (w 0xcc1988222810f 0x91e03d8801006e 0xb143e980a50449 0x1a5434c82ad073a)) (q (w 0x1ec40080370066 0x15b44ed40a58fc6 0x18fc32b86c90ff2 0x21a164c0770fea) (w 0x23d43eb433789d6 0x16bc66882470f9e 0x1f4c19b851d0d7e 0xdc16480a504be))) (q (q (w 0x105c24f8415078e 0x200404380330072 0x16bc20940a580f6 0x13ac28e86bf0446) (w 0xe427b809917aa 0x1ec40080370066 0xf1c2094099810e 0x12f404c857b09d6)) (q (w 0xcc01c8d85093e 0x1dbc2f087d3010e 0x1f9c05287f30fc6 0x390204cc0770fea) (w 0x1dc3fa825f8ac2 0xb2404c80148593 0x2663f380a50fe6 0x30441b580ed09e1)))) (q (q (q (w 0x100416183a907c2 0x32842a281030316 0x163c04d84f909ee 0x1fd404c81a30ac6) (w 0x1fcc36a808700ee 0x2663f187e7014a 0x1ff2052c1d7048d 0x24c74740998132)) (q (w 0x1052076c0030fbe 0xcc01c84eb078e 0x28f404c4247810e 0xb3204cc7e7048e) (w 0x46413284a5029e 0x334c6688225082e 0xd43c38039066a 0x76c01b803300f2))) (q (q (w 0xe6010807b1002 0xec01c82f70f9d 0x1dc3fa84670fa6 0x1fcc04c87e3010e) (w 0x3a3a03cc7e703b6 0xcc455087df18e2 0x76e03d88010fc6 0x1f8c03b80ed0fe9)) (q (w 0x24c5f587de81db 0x1fd407683270fb6 0x1ec40087e300ee 0xe40ed87ce848f) (w 0x1e43eb82470fa6 0x3b43e940398fce 0x33ac3ed4079814a 0x1fd403d8801064e))))))) (q (q (q (q (q (q (w 0x1ff405287d300ee 0xc0203cc0790072 0xcc01a87bb012e 0x72c04380790fae) (w 0x1f4c01b80330446 0x21c03c87d708ce 0x1dc3fa80990fc6 0x8f463c87f8806b)) (q (w 0x1f3c3dd8af10396 0xe43fe8035066a 0x1e43eb84670fa6 0x1fd404c87e3010e) (w 0xd603d880100ee 0x1fd201ccb3d0b25 0x179c01a80771b56 0x1e601a80770fea))) (q (q (w 0x13c1fe8db51a4d 0x1f8c03b87f50222 0x21c5f087d7006a 0xcc01b82230396) (w 0x1f3a04bc0790fa6 0x1f5c04380971a02 0x25e03c87d317c2 0x1ff42ef86571535)) (q (w 0x1dc3fa80c90c4a 0xd43f1807b1002 0xcc11282ad012e 0x1e603c87d3006e) (w 0x2f841118c8f0fad 0xd3431f8e490fa6 0x1fbc77d86c10d92 0x1fcc01b80330bb2)))) (q (q (q (w 0x240c2a683fd00f2 0xce03b87f5006a 0x3243128c4b0ff9 0x1ec40080770fea) (w 0xce01980350fc6 0xc9c3e98cf30fb5 0x1dc3fa87d70662 0xcc01a807b1002)) (q (w 0x21c40387e2806f 0x33cc3e94079806e 0x1fd403c87cf066a 0xd403d880100ee) (w 0x1043e740778066 0x1f6c195832d0fa6 0xd4019803700ee 0xce03d88010fc6))) (q (q (w 0x219401ac1ab120d 0x218a01bc51d0a56 0xcc4308795015a 0x162435f40778042) (w 0x1dc4c2886b006e 0x104430811110ce 0x14ac76b8864806f 0x1de088807710c2)) (q (w 0x1afc4358c4b02b5 0xdc0208077131e 0x24bc2ea4037900e 0x386a03bc4bf1862) (w 0x158425c801506d6 0x6ac2c781991d5a 0xeb413d82c680f3 0x21e63c889280f7))))) (q (q (q (q (w 0x225204bc51d0d85 0xcfc28e8099931e 0xdc19581ab0b1e 0x15742298594814b) (w 0xa840c78781091a 0x1ec17882c7074e 0x14ec5d8888c80f7 0xd7c25c8dbf0b2a)) (q (w 0x1e74020807b06d6 0x19b4052832b0356 0x1ee0198021006e 0x3a461983691999) (w 0x66628e8a1a81db 0x6640edc99f074d 0x3b403d8895120e 0xcac0d580a50a9a))) (q (q (w 0x3204446407b806e 0x2254076888b0ab6 0xdc195807b0daa 0x66676b8d20814b) (w 0x1ec36a89031a41 0x1ee01b832b014a 0x1ec1a68d910d85 0x29640380370656)) (q (w 0x30cc44a8d91131d 0x33463989ba848f 0x2bb4625889119fe 0x9bc336879d080e) (w 0x1174066c0210066 0x2d8417f80c309ce 0x4446c889fd0d86 0x91c195888f1116)))) (q (q (q (w 0xcac03d80a51866 0x18bc0664037806e 0x4444fe86c316c2 0x3644123888f1116) (w 0xd3402088591866 0x307c6c8407b8d86 0x66203dc07b0a3a 0x1ec0d5851d120e)) (q (w 0x148c076888a814b 0x29603d80a5111a 0x1ec0d589070131 0x161416340cd814a) (w 0x30c404c40ed897e 0x104066845301da 0x1b0c1a68c330356 0x1bfa04cc07b014a))) (q (q (w 0x1534285850d00e6 0x222c264879d05ba 0x294361834d1866 0x1ce44680990042) (w 0x1cc03d874d0331 0x1ce03d80730ab6 0xd041a4814b02e1 0x266229867a80f7)) (q (w 0xcc14a8a7f1bed 0x33614b8144814b 0x153435c8a4b002d 0x125a076c80700e6) (w 0x1ad427b83fd1ae6 0xbfa0a2c0ed0d72 0x13ea0a5c4fd023a 0xdac17f8171823a)))))) (q (q (q (q (q (w 0x10bc09084fa8333 0x66672d81990976 0xbfc1d089b51591 0x6342318d7c848f) (w 0x91c2a684f90242 0x396c35c81a50976 0xfe400a82bd0d52 0xbf2090cd65033e)) (q (w 0x91e1b5807103c2 0x1ad434c85bd16e5 0x91c25d818d08e2 0xaf4090812301ba) (w 0xff41fa83f9002a 0x51472d86b90332 0x1cc02081a5033e 0x98430241218d52))) (q (q (w 0x1cd43538a910692 0x1c4404080b50162 0x2c5462a8785090e 0xb4c4828a4b06e6) (w 0x216a058c0210066 0x1c42091c8a30c9e 0x2c43c28487000e 0xb4c4828a4b06e6)) (q (w 0x48e01080330246 0xfa4217811f09f5 0x1aa472d81110246 0x34b418041458976) (w 0x6361e386b514c6 0x109c0ccc3e90245 0x4440a2818d048f 0x396c03980370082)))) (q (q (q (w 0x1ae417384bb0d52 0x3746f78128828b 0xfa41fe8122831b 0x3b4163835f09ee) (w 0x44403781450dae 0x1aa403980370082 0x1ae409141458242 0x10408883e907fa)) (q (w 0x2dca130c073006e 0x40c4a442658162 0x3c416a830e852f 0xdc435a84fb04ca) (w 0x3b417382bd0746 0xdc020811109ee 0x34dc00a86b900e6 0x5141b58261052e))) (q (q (w 0x1b5c0ed40ed8242 0x1a441d141218d52 0x486090899f074e 0x1b5a0a2c4f70a9a) (w 0xe8c1d682a10d0e 0x5403882b703c2 0x4b4097810301ca 0xfd41fc841f031a)) (q (w 0xaaa0a2c6a9028a 0x541b282490432 0x177c1f483f90246 0x61427d41db8cfe) (w 0x5c418242198696 0x292c10c8b7282e3 0x124c0b882730c26 0x76c0a5854d0ad2))))) (q (q (q (q (w 0x444343839f0cfe 0x67c0d280730082 0xb0c2ef803701da 0x5c413f87dc83b7) (w 0x66210cc3f90296 0x15a400a814b0702 0xb0c0ed83a50432 0xdc02081110bbe)) (q (w 0x6660cf80ed00e6 0xe920a5ca350295 0xfe41b8817104ee 0x52c2a685690d9a) (w 0x10435481990dae 0x694038819f01da 0x2540f24145828a 0x39476f86d6812b))) (q (q (w 0x63c09483a70746 0x3962b484f5033e 0xe9c1d182bd0dad 0x13e408180150702) (w 0x52e35481110246 0x4746f781e10609 0x52c0d2807109f2 0xff41fa83f901ca)) (q (w 0xdc02086a907d2 0x13dc072c0ed00e6 0x129c08f82fe8297 0x3b40a281030ad2) (w 0x39607284fb0296 0x48c00a83810695 0x6141f483fd07f2 0x44427c8a3709ee)))) (q (q (q (w 0x3b403980370082 0x5160e280e500da 0x4a60cf81030251 0x13ec38381030ad1) (w 0x484514414b87fa 0x153427d811d023e 0xe0c0c4834a823b 0xfa41fc81230ad2)) (q (w 0x51417f814b023a 0x44400e81c50386 0x3b403980370082 0x1bc02081e5100e) (w 0x1b0a072c2fd01ca 0x3b4072834d1472 0x17cc12340e5900e 0x1aa4020811108de))) (q (q (w 0xdc03980e50972 0x16342a689ca81db 0x3940d584b901da 0x153404c882681db) (w 0x201c07280ed1396 0x15ec2bf80788133 0x48c5f28b1480f3 0x44404c80791a66)) (q (w 0x39403980370082 0x6ac03b890680f3 0x23a467f807480ef 0xcc3e0886b11b6) (w 0x10455881af0f9a 0x1dc03c8339100e 0x98427b407581ca 0x1d607280750ab6)))))))) (q (q (q (q (q (q (q (w 0x176c5728cf90849 0x3940d586c90c7e 0x5403a83fd0082 0x3b1c481854d0ac2) (w 0x16203cc0e500ea 0xd7c76b83fd0f8e 0x1cc01b8079069a 0xde0728075100e)) (q (w 0x22a202cc5e70a8d 0x328408440739af2 0x1e62ef8daa80eb 0x26630984650b41) (w 0x21aa072c13f0d7d 0x1bca076c867130a 0x1bc2084c0210066 0x84486411d8042))) (q (q (w 0x48601086f4823f 0x1be2030c02100c1 0x8437341238042 0xcc0108080827f) (w 0xcc01086e88103 0x8401986fc828b 0xcc01087008297 0xcc01088fa82e3)) (q (w 0x66601986de830b 0x1b8a005c0330015 0x8438841c58066 0xcc59641db8066) (w 0x91e01984a08433 0x926019802116f1 0x2c3a130c0210ee5 0x2d92132c0210066)))) (q (q (q (w 0x1b92139c0210066 0xcc59b42978066 0xaae0108c288543 0xd3a15bc0330855) (w 0xbea163c0330042 0x1cba164c0330042 0xcc53d42cd8042 0xcc0108ab685ef)) (q (w 0x7e601081f885f7 0x2ec2187c021196d 0x2aea19bc0210066 0x310219ec0330042) (w 0xcc3be433f8066 0xcc16c43438042 0xcc2ac42d98042 0xcc50a43478042))) (q (q (w 0xd3e01987228693 0x1d2a1a8c0330e6d 0x8463343538042 0x840198dec86cb) (w 0x840198726873b 0xe860198bc0873f 0x255a1d8c0211215 0x8466d44138042)) (q (w 0x840198e7c882b 0xcc0108c38883f 0xcc01083c8884b 0xcc01083ce8793) (w 0x10ae0108b0a879f 0x113e0198021089d 0x5f6010803302f9 0x114e01980210e91))))) (q (q (q (q (w 0x118e01980211315 0x121601980211d99 0x121e01980210f11 0x2b601980210159) (w 0x3b4a249c0211a25 0x2bfa019c0330042 0x8409944978042 0x4ce0a5811c8043)) (q (w 0x248c2d8826d0829 0x66408e44a187a6 0x13d66f784f8894f 0x2bdc4368dfb112d) (w 0x142652988ee8a0f 0x224a288c15b0d7d 0x151e477887f064e 0x9ac2acc15904c1))) (q (q (w 0x15fe0ef89588abf 0x52284c0530a11 0x16164d08b0d159e 0x13ba2c3c7450309) (w 0x1d6c08e458981c6 0x161e2c384368b43 0x86a2d7c10b16dd 0x23c04683e3003a)) (q (w 0x86e3a78184803b 0x24cc2ef865d1a05 0x24422decb831206 0x2e6409345cb8652) (w 0x1cac0fd41278342 0x14c70a45e582e2 0x17ce46c88d511b6 0x181646d8a7511ad)))) (q (q (q (w 0x235a327c6d1115d 0x1abc32783e70f3e 0x22f42f188d687cf 0x1adc0ad464f8d62) (w 0x2614539864e8ceb 0x15ac51c88fd11b6 0x17ca327c8af09aa 0x6122f9c66d0ad6)) (q (w 0xf1c20c467b8c8a 0x11435f851d09d6 0xf9c43183231096 0x193c46484a90c4a) (w 0x1f4445e83e70076 0x17ca191c98511ae 0x235c3e888bd0d6e 0x19b41918505130a))) (q (q (w 0x23f4457432387ce 0x4ca191c32311b6 0x300c45743e78a62 0x52191c32311aa) (w 0x34f425b84bd04f2 0x141651c898e84f3 0x270a2f9c077115d 0x22bc2f9867f8076)) (q (w 0x133416489228be7 0x138c29a86a10996 0x264c09780c309ce 0xdc45e803b07a6) (w 0xc8c46e88c90be6 0x17ce45781ab10c6 0x1a1e09082f70d4d 0xfee1fd84b5085d)))))) (q (q (q (q (q (w 0x10be15981230e75 0x6c60268bad0361 0x38da348c3311431 0x1aa648183fd0ace) (w 0x26aa356c3ff1545 0x19a65a086690c86 0x129a362c62511c5 0x85a065c0cb01a6)) (q (w 0xa7c73740d38386 0x1b3e2fa86b0853f 0x3a0a36fc3d70b69 0x338476e46e19db2) (w 0x1c413b83a28dc7 0x2b8c1ee8d2706d6 0x298473980150216 0x43437184f715e2))) (q (q (w 0x338c3308dac8dcb 0x1b94373c385062e 0x4340af86e309ee 0x13c370808b128e) (w 0x1b8e3e8808a8dc3 0x16d2372c14b1aa9 0x11f437246e9867e 0x180474686b28dcb)) (q (w 0x130a359c24f05ba 0x3522261c8f308d2 0xd5c13246f18a9e 0x132450b88be8de7) (w 0x1843b446f58a46 0x1ae40b4824e8df3 0x1bf61d0876282d3 0xc8c51c84c91485)))) (q (q (q (w 0x389426a8bcf1c22 0x1bd637a83230d6a 0x1bfe37a87c31161 0x1bfc4ba87d10de9) (w 0x14ac4ef8e328deb 0x320411746ff8992 0xc8c3df8b770dfe 0x1442117c4d51c22)) (q (w 0x387411746ff8d6e 0x37d2117c6f50fa2 0x22aa380ce11179e 0x1c02383c52b14aa) (w 0x8bc383864f0a56 0x241402b47018dea 0x2f3c35a80531b9e 0x14ac70886b9049e))) (q (q (w 0x39b202bc22f0dea 0x71c30947078c42 0x1a543af8bbb042a 0x185464f8657182a) (w 0x1b442ee86bf0a22 0x85652a8888838f 0x8bc29581c70e0d 0x1bd402b83230e02)) (q (w 0x1adc52a8dfe838f 0x292c12786c90a56 0x71c10a86f50a9e 0x1bd429580570646) (w 0x1adc0c14057845e 0x71e37a852b0a22 0x15c26a866b0d95 0x153c32786b500a6))))) (q (q (q (q (w 0x1fa40e384490dea 0x11243f48cb900ae 0x15e02b81c709aa 0x2a0a10ac7bf0d9d) (w 0x2f9c0cb811d0c62 0x15cc59a814b0f82 0x1b341ba83771446 0x93c7518ea10f96)) (q (w 0x153c10a878f1552 0x71c02b8e110646 0x15e37a84d50a56 0x114a0cbce870029) (w 0xa543e5850d02e6 0x15a0e3c54f0d9a 0x13fa02bc70111fa 0x942724215862e))) (q (q (w 0x1db402b422f8052 0x112602b89690fa2 0x22dc0b484d50f79 0x300c02b8c0f10e6) (w 0x1584618416980ae 0x4b2272c015096e 0x15a080c1a10202 0x112456c41a1981e)) (q (w 0x3ba286c5230992 0x221c08582ff02ce 0x14c6a68905069a 0x13dc72086b50802) (w 0x1ae44b5855b049e 0x170c28683231c22 0x5a422484d500ae 0x15e02b8c030342)))) (q (q (q (w 0x3be43f80d110a1 0x171a0b3cc0f148d 0x7b405841698a5e 0xb146f041a19036) (w 0x14360c985788893 0x12f425b8ce31dc1 0x206040873a8ae7 0x4822bcc6b711cd)) (q (w 0x121a2e1c1ff0e56 0xcb41b982d318a6 0x21e22e3c84b113e 0x13ea327cbeb066e) (w 0x177c5088e9f0216 0x1b5407e466b87fa 0x6ac1af837f074e 0x1bd619a8b508d9f))) (q (q (w 0x6040d4881f11ed 0x1b54376836b1286 0xc3a380c4b7097a 0x1afc361821908b2) (w 0x222a10cca7f0ae2 0xf1c626445980ae 0x2254448859709e2 0x3a435885eb0f3e)) (q (w 0x17a4690457188b2 0x11642b88b5507ca 0x1b4469043e58d62 0x224a2b8c8870d5e) (w 0x1abc3688895180e 0xf94437888710b2 0x1c1c35b86b28e0f 0xf9443788870ae2))))))) (q (q (q (q (q (q (w 0xf943cf8d2087cb 0xf9635788870da2 0x17ae35885eb1a41 0x17aa359c3cb0b61) (w 0x324c37b45eb8f3e 0x223c31285d90646 0x3adc27d46f79806 0x2d3420b83c707d2)) (q (w 0x225442080450952 0x22242f5885907ca 0x22c4474707979e 0x11643e88bcf0e0e) (w 0x3b642ee8cac88b3 0x22322eec9530da6 0x1f8412786b9102e 0x21bc24788950952))) (q (q (w 0x22242f5885907ca 0x1bdc22c85dd111e 0x932247c971112a 0xf1c1f484f10fda) (w 0x222c37b8419082e 0x1b4444a80570952 0x21044448045091e 0x223c2f5885907ca)) (q (w 0x1312126c4590bba 0xf9412685e30f86 0x2c32126c571110e 0xe944a18bd70302) (w 0x11845fb4181858a 0x3acc05243e5858a 0x3acc5b08452814b 0x116632b86988833)))) (q (q (q (w 0x96e1a582a304b5 0x30c177830510f1 0x72c3608c3b069a 0x5541b242ef8c4a) (w 0x13166628036891f 0x21604282d50619 0x2ca22b8c2c51d5d 0xc44f45dd8baa)) (q (w 0x22344578c710bc7 0x2374199884b064e 0xbac36045eb8646 0x17ac43c46d38b66) (w 0x72c4af88d68bd7 0x22344ac837f1526 0xc8c46e832d115e 0x18b442546f78bd6))) (q (q (w 0x307a316c5eb0dee 0x2a520d8c0410362 0xd343a882fd0396 0x14c438e86c10242) (w 0x18b444f8625131e 0x235420384d50f62 0x17ac4578bf7089a 0x1b0c28e84748c5b)) (q (w 0x27dc46c86330882 0x8cc1a6820301c6 0x17b41ef830105fa 0x18b446d84bb058a) (w 0x22bc196888d17ee 0x23742f581b11096 0x24940be44418646 0x2efc46b87078b2e))))) (q (q (q (q (w 0x2c8c5e288d9153a 0x17ac46a87b11926 0x1076233841c8e13 0x2a34388ca590eed) (w 0x227c34c835f06fe 0x165c2d987090c2a 0x72c0ef841d11ae 0x17b416284bb0882)) (q (w 0x2fdc037862d11b6 0x212c19688af111a 0x17ac19188dd0362 0x23643848c2e8363) (w 0x30ca20ec5eb1926 0xac2220c5eb139e 0x189453b8a050516 0x1134091873b0952))) (q (q (w 0x227c5fb8b230e3a 0x110442586f7115e 0x23543d8841d11b6 0x6c445e85eb043a) (w 0x301404186c28363 0x2234196884b01d2 0xc8c2f588dd0362 0x30c5dc84da8107)) (q (w 0x5f20d8c4df09ce 0x249475986e51a3e 0x22345df88d71066 0x22f4020884b065a) (w 0xd340d885a907a6 0x28e42f587b10d86 0x232446e8acb11b2 0x18c446a83230106)))) (q (q (q (w 0x1afc31288db0c5e 0x20e0418a39115e 0xcb445780411095 0x204a145c32311ba) (w 0x3a43dd87d90386 0x312c214441d9096 0x2c8c08e83a10366 0x236c42587b1113e)) (q (w 0x18bc0ad86310a0a 0x22f435f85a9079a 0x235463a81b107a6 0x223420e88c91472) (w 0x237443183350656 0x31c42f580830646 0xcac42588af111a 0x23740418863066a))) (q (q (w 0x1b3c44640838646 0xcd4195884b115e 0x6c619188dd10c6 0x24c45e8de30c09) (w 0x6c402081ab06be 0x10a645785eb0106 0xbbe31282ef16bd 0x6ac1af8de311b6)) (q (w 0x223414588af117a 0x17ac04181b10852 0x14d413583648517 0x18944c7895f0d82) (w 0x26c2214c59707aa 0x235c21488db0daa 0x22341af837f0126 0xa2c425832d115e)))))) (q (q (q (q (q (w 0xb7419188dd0f62 0x17ac04181b10672 0x212c34f80828363 0x2d7c66288bc8517) (w 0x236c31286c11922 0x17ac425828b0be6 0xa2e45784d50106 0x183c5af80591179)) (q (w 0x24a45498415070e 0x1c7401084d711ae 0x18944c785330a6a 0x218c16e87b10cda) (w 0x8e631f823880b3 0x18544c9802111ad 0x1a7434d88bd0bc2 0xb743d882391a7e))) (q (q (w 0x1b540d8889f0bd6 0x8643182c50106 0xcd402c88db0ae6 0x17ac19188dd0516) (w 0x22bc0d8889f0106 0x2ff40a5841280b3 0xdc17788bc8363 0xcb442585eb115e)) (q (w 0xc8c46e8059111a 0xdac25e80208517 0x6ac14588db1bc6 0xcac457884b10c6) (w 0x237402c888d065a 0x8604185eb0646 0x6ac04d836b1865 0x338c74587dc80b3)))) (q (q (q (w 0xa2e5fb82c5074a 0x1622177c2f909dd 0xe5c050841392b6 0x1b545f7858b0516) (w 0xa2e5fb85430ae6 0x324c34d863311b1 0x15cc1628bf70472 0xcb419a888d10c6)) (q (w 0x237436a80591096 0x8446488af0646 0x236a1cbc5eb0106 0x27ca1cbc3970c4a) (w 0x2fdc2a1841303be 0x20c01088c9115e 0x3ab21cbc5eb072e 0xdac6508a8b0972))) (q (q (w 0xbfc13e8a650076 0x6ac07487bb147e 0xcd4195884b111a 0x2324457839710c6) (w 0x23742f580830042 0xf7c01d40218646 0x6ac0748a3f09da 0x20e1b48ca106d6)) (q (w 0x1c74361815304c1 0x46c0c9809b11b6 0x135401087b1008a 0xf7c45e844d0ad6) (w 0x212c66680c309d6 0xd7c650889f0106 0x218c1a6836906d6 0x92c4b288bc8107))))) (q (q (q (q (w 0x72c425832311ba 0x92c46e43978a86 0x10b477044298646 0x236c2b98d3d101e) (w 0xf6c275851d131e 0x3a5413b8429117a 0xe5c697807101c6 0x212c02780c30396)) (q (w 0x20c61982ff05fa 0x375a041caf110c6 0x338c1d1815f02fe 0x57c1f98aa282bf) (w 0x79463c827711b2 0xf6c0e580830222 0x325a0afc2f901c6 0xdc467186cd0a9a))) (q (q (w 0x57e0af81c30632 0xdac36183df1405 0x57e0af82ff069a 0xd341ef85a70d85) (w 0x57e0af82fd1a4e 0x1b343648bb7073d 0x1134361811b0ade 0x349c1a6889f0186)) (q (w 0x1ec417e89590602 0xfb208dc0450042 0x1894217417f9202 0x99c2e141c384d2) (w 0x6cc0e186c11242 0xa1c0e587b103ca 0x2bac183844d00de 0x46c0e5822302fe)))) (q (q (q (w 0x218c0af88bd008a 0x2374010808311aa 0x30c214417f8646 0x72c0bf836b05fe) (w 0x218c0af88bd0236 0x20e20e808311aa 0x46e77583f911f1 0xec04189c31471)) (q (w 0x20c4648a170236 0x235a08dc11b117a 0x13fc66b83e90b8a 0x2a141b886cd0a9a) (w 0x204c0828b1f03d6 0x1bd208dc11b0d42 0xd440058aeb036a 0x6c41498bc902e2))) (q (q (w 0xdfc4b186cb113e 0x1a9401087b106e2 0xc8c46e84cd0996 0x286c182415f808a) (w 0x334c0e580c309b2 0xc6c0f580f119a2 0x5bc366417f8632 0xdc4022802102be)) (q (w 0x57e19188dd02fe 0x8620bfc6b71cd1 0x6ce3d888d51472 0x23742e382d318a9) (w 0x29820dac89f0646 0x240c27d85d50dce 0x120a0e1c66b07fa 0x1b2418c834703d6))))))))) (q (q (q (q (q (q (q (q (w 0x2504321837106ee 0x10f414c80148447 0x196c3198d051a7a 0x278c46c426980da) (w 0x434037883704d2 0xc6c0bf8ee103d6 0x15cc0e188d70632 0x338c2ea8c9684d3)) (q (w 0xdd41114277870a 0x9a444f88db1282 0x70c46b827702fe 0x158c65141c38ad6) (w 0x88e481893309de 0x283c1bd847b068d 0x1adc46c861917ea 0x6c423b8e2a84d3))) (q (q (w 0x298418d80831192 0x1ec41b883771526 0x2ff42b5848684ef 0xa1e4c288d704ee) (w 0x2b14509831711fd 0xa4e1c28ce319c2 0x218c425804502dd 0x22f41498a93163e)) (q (w 0x18fc25882870386 0x19b413b86cb0d9a 0x9de010898511ae 0x9de13b817f113d) (w 0x2234642856b04d1 0x2322134c89f04ee 0x3c40d589b30362 0x2c540da89630f0a)))) (q (q (q (w 0x1ec419c837305a6 0x9dc44680210ad6 0x724189426984d2 0x6a411e40f581ea) (w 0x218c1628de304f2 0x1b5407a88d703ea 0xd7c18986cb0c7e 0x5e40108b15113e)) (q (w 0x12dc618884b0122 0x236c1bd86cd0a9a 0x274c2af40f584d2 0x31e464489f70393) (w 0x2e0c45e815b0a22 0x1ec446c878311ae 0x9de365863f0ad6 0x541c082551b71))) (q (q (w 0x227c0f5827701ea 0x1e1458a83130d46 0x1b2c31f816b0042 0x236c1bd86cd02f2) (w 0xfe424e40f584d2 0x1c400a88d9087a 0x235c0d481a31632 0x12fc2ea8b830b26)) (q (w 0x218c15e82c30daa 0x9de13488db058a 0x1afc143c62f023d 0x66c0ea851d0e3e) (w 0x334c0c9814f0b22 0x7c4243830b0232 0x212c57580450dea 0x1b542b587b11862))))) (q (q (q (q (w 0xc8c46e802101ea 0x22f41628863055a 0x236c15e85d504ee 0x174c46b414f84d2) (w 0x212c37a81eb03ea 0x5403881a3188a 0x1b5425b8693097a 0xb0c156832311ba)) (q (w 0xec45e8863057a 0x9a446d82c504ee 0x185469e414f829e 0xd341b586c1097a) (w 0x7c61338aea8337 0x17841b288bd10c6 0x16e446b845b0bbe 0xc8c46e87b11242))) (q (q (w 0x28c05c427782b2 0x1c540cc813b01e6 0x1a84351859d0b36 0xd941ae8c890e7e) (w 0x1ec413b81cb04d6 0x2362051c15905ba 0x1b0209dc8d71632 0x34f430a86bf0146)) (q (w 0xce442586d50d3a 0x15ac0cd8eaf036a 0x28e010826911b6 0xd940f8c26b03e1) (w 0x1afc360845b02b2 0x64c2c08ba684ef 0x9dc30a82791a36 0x1145a6841707d2)))) (q (q (q (w 0x22f4028870110c6 0xce4051849f097e 0x66c757884b036a 0xb742b587b1029e) (w 0x1b54010832311ba 0x28e07a826911b6 0x3d632d8b0d0275 0x218c07a81a3074d)) (q (w 0x1b2c1b886d50472 0x227c1af826911b6 0x28e051863f120a 0x47c4e9826d0b69) (w 0x31c3b18765067e 0x264c2718d87005e 0x218c3d883d302be 0x20c464811b1096))) (q (q (w 0x3d40e188bc81eb 0x28c44682690ad6 0x1e0c11e88d881eb 0x378c46b83710352) (w 0x1a740cd85e11362 0x3d416282391a7a 0x1b54051888d0ae6 0x31e2051c26911b6)) (q (w 0x56c28889f70392 0x166448487b111b2 0x46e1c08dd081eb 0x30ba09dc785090d) (w 0x53e05187b10c9e 0x114423f85a10869 0x57e304860b0b4a 0x2a5c08f82b70ce1)))))) (q (q (q (q (q (w 0x283c1ad815f051a 0x16fc56689d517ea 0x1ec446c86190962 0x53c33680a310f2) (w 0x2d643b8889e829f 0x21e469f88630006 0x57e0a788db0146 0x66e43c8003185d)) (q (w 0x3d446c41b58146 0x57c45e81b501eb 0x5ec229415f8ad6 0x249458c8783149a) (w 0x31520dac64b0b3e 0x24941a341c38596 0x1b2c0bd85971066 0x235c32b80f48393))) (q (q (w 0x18fc2b586c90392 0xf4c3a140f582be 0x18fc4b6858a8393 0x22f425f86d502be) (w 0x1bfc44f40f581ea 0x147405188790006 0x185435f40a381ea 0x57e5de811481eb)) (q (w 0x28e051814f11b5 0x22ba0a7c1b70b11 0xf3c1a140a38146 0x292c2a9855118aa) (w 0x8405188d50f62 0x6de61782d306e6 0x1f2c11ccbc502f9 0x5f2134cb23153a)))) (q (q (q (w 0x227c5e28a9d1646 0x8e6591823884ef 0x1ec436685530aa2 0x532149c0a311aa) (w 0x2364334814d8806 0x19b45fa86cb0d9a 0xc6467183710642 0xa4c46b42998146)) (q (w 0x227c6718321029a 0x223418c8371150e 0x235c2018316829b 0x18fc0a688d90f06) (w 0x338c1b8831d0d96 0x278a0a6c88d0632 0xa4e46b814d03d6 0x20c51c80c90d7d))) (q (q (w 0x82c19188dd0146 0x5342fd888d0526 0x336401e8dd68193 0x100c20082110426) (w 0xd9419e8904807b 0x31e4298826b023a 0x17ec3d8851113ee 0x28c46a8ac102d2)) (q (w 0x2dc2064c0c905ba 0x5fc13b42138c46 0x28c46a87cb0f62 0x28c282427791ae) (w 0x53401e84f68527 0x2efc04181b30a9a 0x32446c82dd0146 0x236a01ec277060e))))) (q (q (q (q (w 0xa620a6c03d0526 0x236c0a680830416 0x223201ec277007a 0x23642dd803d036e) (w 0xf4c06b40838192 0x1ec411c40d789ce 0x20c46b80a311aa 0x1adc44f8ac10f96)) (q (w 0x32446c80a311aa 0x20c46b803d111a 0x5540a880d6807b 0x1cfc3b1835d00ba) (w 0xa44229408384de 0x102c53889808193 0x12b4638884b0232 0x22341b881770aee))) (q (q (w 0x2b0463987650d9a 0x2f0c0be811f0aa6 0x261456f87cb18ee 0xf443c88d50f62) (w 0x21e42f180a30042 0x2b1466e40d7807a 0x125c2bb41198416 0x424364414d848e)) (q (w 0x154c03f86c88213 0x66e01e819a8367 0x6de08485510309 0x22340498b5910c5) (w 0x227c0db8ac10473 0x5a4333811f0006 0x66c56f87b111b2 0x35c46b803d10f2)))) (q (q (q (w 0x8e2051c0a311aa 0xc44f80a30386 0x21e401080d711ae 0x22bc0cd88d9007a) (w 0xf6168800a8043 0x4fc135826f0b6d 0x1a8426680d50e1a 0x52051c4df09ce)) (q (w 0x16b427140d587f2 0x1c0ed40d78d42 0x5a64b182d30162 0x8443ec895501b9) (w 0x76e08f8c648337 0x27e18e809f16dd 0x22a211ccdcd129d 0x8ac4564247849e))) (q (q (w 0x23444e88d2884ef 0x2a1c74981eb141e 0x233c35c88ad1806 0x2ac2148c6b700ae) (w 0x24ac371429380ae 0x300c0b3c1670533 0x352a185c2910603 0x5fe1858bcf02fe)) (q (w 0x22c4189c5210a21 0xc2c01086b70643 0xdd62ec88b08647 0xc4e1898e5f11c5) (w 0xc8c04989d10d6e 0x5fe185802102fe 0xc2e531815b0865 0x1ae40bf82910d6e))))))) (q (q (q (q (q (q (w 0xa462398e8a82ff 0x234435b89e7119d 0x1f4460188bb1196 0xc8e02b88ad179e) (w 0x1bc21c0c92b0115 0x821cbcbcf0d6e 0x22c41cb83db8d72 0x20ac742834a872f)) (q (w 0x1b2c2a6837109f2 0xd7c4e880530d92 0x2d5435b839712b2 0x5fe0bf879f0646) (w 0x15341a283230702 0x35240bf8c030b76 0x1adc0bf8c031256 0xa6614c832282ff))) (q (q (w 0xa640bf879f0625 0x5fe5e783db0d6e 0x17644568c031195 0x56c02b86b91192) (w 0x298c21942998d6e 0xa6435b815b02fe 0x8b611682f082ff 0x22b214cc6b50041)) (q (w 0x22c40b3c05702ce 0x1ad4010894f05e3 0x1f2c1cf430b8616 0x165c49d88b11212) (w 0x93c0b3830b1156 0x15c45688b302fe 0x2f3c0b38d4a8617 0xbc42a78b5c82cf)))) (q (q (q (w 0xbc635885e902ce 0x82189c1671c21 0x59c185831305e2 0x8435a88c282cf) (w 0xc2e2ec8c9305e3 0x3a8a189cc0302cd 0x1ac40bf824f1d1a 0x59c43a86af0da2)) (q (w 0xd162a883ce8647 0x231445f86250615 0x59c19188fd0626 0x5fc553824e8617) (w 0x5fc300824e8647 0x1f445bb832302ce 0xc8e55481670f86 0x38cc55485cb10d5))) (q (q (w 0x1f0c3e88323100e 0x9341b982d302ce 0xdba1c0c17f049e 0x38cc55483810b96) (w 0x1f0c3e88323100e 0x9341b982d302ce 0x298a1b7c17f049e 0x10cc1c0c6210532)) (q (w 0x25d41b788e90c4a 0x59c3e187d11806 0x23a41c0897486df 0x23a460186250866) (w 0xe060b387c30fa2 0x123406987fb1a4d 0x34e35a85690122 0x13ec3fd87f71aad))))) (q (q (q (q (w 0x325c1fc848d05fe 0x13c3578ce30732 0xe5e5548167100e 0x347427b80d31a31) (w 0xc6c4c281eb021a 0xdbc1c083970632 0xc8c6018807009e 0xc2c3e187d11552)) (q (w 0x1f0c14940d382ce 0xa4e06981670fa2 0x34c14980571175 0xa4e001887681a7) (w 0xc0402b817f049e 0x59c47e89748603 0x5fc0c143018602 0x23f401083010a42))) (q (q (w 0x8320c1ce1102ce 0x22c0bf824f0f3e 0x101c0b3818313a2 0x15c149408b81a6) (w 0x22e0bf824f0116 0x22c35a8c93119d 0x60c1c780208307 0xc4c06988d11196)) (q (w 0x28e474982188307 0x232c0c18bcf1c22 0xc4c04582dd0f5a 0x23f40b3405780ae) (w 0x1ac46ba866e8307 0x60c0b38c0302fe 0xc06525824c8527 0x148451187c10431)))) (q (q (q (w 0x34c4ba8ebf0042 0x60c601829305ba 0x17d40b3808b0b76 0x60c06984070d62) (w 0xca458a42938b76 0x1b841268865109a 0x237c64c81830f3e 0x22c0b38c030526)) (q (w 0x13e4078817f049e 0x2412185c0570a9a 0x1b8435a824d00a6 0x846548d750f3e) (w 0x93c18586b10a9e 0x15c0b3808b02fe 0x2ebc30940538306 0x1e7c3708300849b))) (q (q (w 0x60c0bf824f1932 0x59c045805700a6 0x842908a2280af 0x300c46f805301a6) (w 0x60c02b88e902ce 0x1ac402b81470526 0x14e0c180d3080e 0x15e02986d90985)) (q (w 0x30cc3dd8b531955 0x1092045c8f508de 0x34e26f84e1019e 0x51e12a83890575) (w 0x21fa0a2c1450efd 0x298c304886916ae 0x14c66088b882cf 0x22e0458c1e82ff)))))) (q (q (q (q (q (w 0x162209bc1370a1d 0x21ea0c1c0e30b9a 0x1adc123424f8a42 0xa4e086899a84ab) (w 0x17e215dc0530bed 0x14c2f8430180a6 0xc4e02988ea8617 0x220a191c05310a9)) (q (w 0x14c469436f80a6 0xe2602988c68703 0x1b5a1c7c0530db5 0x14c478439780a6) (w 0xf3e02988968733 0x22e21f6c05311dd 0x14c3e243f380a6 0x105e02988e48817))) (q (q (w 0x2ea220ec05310d9 0x14c69d442980a6 0x10be0298d6a885b 0x392a219c0531a81) (w 0x14c732443d80a6 0x11460298e788883 0x1ca239c05316d5 0x14c283407380a6)) (q (w 0x120e029851888ff 0x2dda029c0530a8d 0x1adc43844978bda 0x12b628d8020893b) (w 0xccc4228b9f0905 0x199405244b190e6 0x22c419980031132 0x2262258c4b110e6)))) (q (q (q (w 0x2c3401544c38d6e 0x9c6138841c8057 0x91a032c06507e5 0x37141c044d99b7e) (w 0x14166e3838889c3 0x102a283cdeb048d 0x17b472c451992e6 0x58e03181628a37)) (q (w 0x10521fdc5df07f5 0xa42124415804e 0x79e2f381e6884b 0x32a0d3c5ed034d) (w 0xcd44df40cb804a 0x157e1408c348a8f 0x6fa245c48b098d 0x1aa459041bf8daa))) (q (q (w 0x15be1aa86f2898f 0xe7a2c0c5ed07c9 0xc9c0e1439f98ee 0x6000842a8387) (w 0x82098c0090261 0x1594010442b8876 0x14e629c80208877 0x8229dc53b0041)) (q (w 0x156c010453d8a7a 0x15762ae80208ab7 0x822b2c5670041 0x50c010443f887e) (w 0x15062a080208287 0x8229fc53f0041 0x140422240218282 0x6e280801a8283))))) (q (q (q (q (w 0x152200cc5010031 0x14042b444458a02 0x140628086ba8a93 0x137207ec37f01f9) (w 0x17840c044dd8d46 0x616780008303 0x226209ac1350569 0x211215ac00307b6)) (q (w 0x120c57c83330d3e 0x2c7a2b3c8730962 0x52152c813054a 0x141a2b4c5d5192e) (w 0x11fa2c4c2dd0006 0x10922d0cc8b1b3a 0x1cc35345a5818e 0x16a619783228b4f))) (q (q (w 0x66a1a7ca1d069d 0xa9440981051512 0x10ec00a419b963e 0x33b408545658aca) (w 0x3a9408684911c86 0x2a4c4a585e10416 0x170e19e86ca8b6f 0x8622e2cb19079d)) (q (w 0x7dc18a45c78a9e 0xf0e1e18802862b 0x30c2192c3250645 0x16422e6c36b097a) (w 0x8922e9c4b70aba 0x2fa112c0450652 0xa9c34d40bf8036 0x14f403845e3857a)))) (q (q (q (w 0xf6c12345e98a76 0x1bc03584448bd7 0xe8650083a080d7 0x17c600a8b0d17c5) (w 0x17ce5308e2b0635 0x2d9a2fac00b0ecd 0xa3410d45f785ba 0x181c48d847b04c6)) (q (w 0x5ec2cc86170b62 0x101c32086cb141e 0x35c4044421b89aa 0x17b41628091096a) (w 0xa36001888484c7 0x2244490815b0d6e 0x72c72784b503ce 0x13416285ed0476))) (q (q (w 0x22432e81e688f7 0x3ec2f682c5054e 0x21bc23d8a5a854f 0xa9c2f6804d058a) (w 0x120c23f83cf1916 0x322c23f82591a42 0x1044735447b879e 0x2340488e3c896b)) (q (w 0x221429083da811b 0xd3443780030d86 0xb408d828c8123 0x223c0ab81ab0daa) (w 0xf3c4378c8b0122 0x12d423f8483058a 0x1e5a016c34d079e 0x25c0d5899f0a9a)))))))) (q (q (q (q (q (q (w 0x2254048888f02ae 0x120c1a6802d139e 0xb61e7886f1916 0x2212048c6b71109) (w 0x55e437800307b6 0xa362a785210149 0xb14757888f02ae 0xccc645802d08fe)) (q (w 0x55e24183cf10de 0x365c59880810269 0x154c2a886c70cee 0x189c323814c8bf3) (w 0xab433c86770c52 0x64c0a9816d0746 0x12a42fc8a23132a 0x121408e414d86e2))) (q (q (w 0x31dc5e18adf0aa6 0x223c0a686cd0c4a 0x1e7423f821d0906 0x11ec282886f0666) (w 0xf3c0ab8e6b005a 0x14c62e8090829b 0x39ac312886f17ea 0xcfa0a9c3cf02ae)) (q (w 0x5cc0bb86a10172 0xd6c16685b3023a 0xa5417682eb05be 0x1e7433c84a50822) (w 0x97c00940b98c4a 0x1b1c339416d8baa 0xab43128bc30172 0x6ac0a983710746)))) (q (q (q (w 0xb40ab8e6b029a 0xf3c4378c8b0906 0x91a016c47b0a0a 0xdc41b983a306c2) (w 0x321413383b08173 0x5363608c6b0ce6 0x54e15f82811bc1 0x1b020abc1031231)) (q (w 0x14c429783b104ce 0x281c33c8647131e 0x398c2dc42ad8952 0x24241e887390b3a) (w 0xafe13383b1026a 0xd94525854d0b19 0x147443d81ab0f32 0xb3622b849f02b2))) (q (q (w 0x18dc166871d0939 0x120c10e8799055a 0xc9c73586c10d7e 0x19e430a847f005a) (w 0x1afc3608159057e 0x191c3cc8615043a 0x39ac23f802d064e 0xdc46f942df8a0a)) (q (w 0xbae0318e0b0d96 0x11b431e83611be5 0x15341b888710b1a 0xbac36486cb120a) (w 0xab443d81ab05be 0x87430a87990a0a 0x11fc735802d064e 0x9645bb42df8906))))) (q (q (q (q (w 0xb423f832705be 0xbae12c843285bf 0xbb627583c7153d 0x952158c6470561) (w 0xdbc31b82558006 0x132414c42df85be 0x322c192836e8823 0x18543694325805a)) (q (w 0x8ea236c47306de 0x1342f68a5b04fe 0x153c14c846c84ff 0x2e4366446d882e) (w 0x1b4a05cc06d034a 0x11b405c823d08e6 0xb41b782c50c2a 0x11fc19282df0173))) (q (q (w 0x108c03841a58906 0x3abc0a9809b00c6 0x11040d286d50356 0x120c162827f078e) (w 0x54e23f832505be 0xe4c04680670625 0x16541b0818f0d12 0x6ac30a8bef0d1a)) (q (w 0x3abc03186d51b3a 0x11fc16f8153058a 0xa62046c3250906 0x2e20a9c2471756) (w 0x11fc19282df011a 0x9ac20a408d8906 0x2e62d885b90b3a 0x48400386fb0911)))) (q (q (q (w 0x14c63c826b082a 0xf1c1e58423047a 0x147429884e10172 0x1afc3608c7713fa) (w 0x1854088821d051a 0x1e64162827f0a0a 0xc9c241832505be 0x1e046847f005a)) (q (w 0x1c43d8aab1d5d 0xb7c162808d064e 0xb423f84830c2a 0xa3c0994007864a) (w 0x2f24365896302ea 0x21c43668a910682 0x14d42e9811b14be 0x2e44361851d08be))) (q (q (w 0x1b540d583710d82 0x1e6419284830b42 0x236270802d064e 0xc9c0468c3710f5) (w 0x3952046c4e1005a 0xb4193808d0532 0x23627086c30a46 0x14c41bc86310491)) (q (w 0x1b0c3658ac108be 0x1e6419281110d82 0x5d6016832710f6 0x168424f8a771cd5) (w 0x25c2a683710b1a 0x120c0d586c90d96 0xab204bc32502ea 0x5d643d87990c4a)))))) (q (q (q (q (w 0x13da009c5d50025 0xf0441784eb0af6 0x3a9c03882750c26 0x6ac69e8eaf0136) (w 0x120c162863f000e 0x12d42f08c950bda 0x25c23f802d064e 0x5f2046c08d064a)) (q (w 0x1b0c56086310a62 0x23443d41a58d82 0x178443e8651034a 0xc9c3cc847f096a) (w 0x12d2046c097005a 0x25c31f808d18da 0x92623f8483000e 0x205c4fb829900a5))) (q (q (w 0x18fc1628699093e 0x120c0038097011a 0xc9c124887b08fe 0x5d4735408d805a) (w 0x87412c8505011a 0x11fc0168327064a 0x18c41f3408d8492 0xef436086c31582)) (q (w 0x23443e86530ca2 0x1e6404b824910f6 0x1b2a046c02d064e 0xa3414c40978612) (w 0xb14757887b0222 0x2341a683250906 0x5d623f802d064e 0x14c64a80971a55)))) (q (q (w 0xb4193887d02ea 0x39ac5bd897e812f 0xb4193887d012e 0x32141a28a4a812f) (w 0x39ac01683270f32 0x94c650824c82eb 0x40c6f782b90506 0x13dc27c80130802)) (q (w 0x2cfc2a6825904be 0x21ec3658a4b0c7e 0x1c192848302ea 0xdcc04b808d069a) (w 0x5d6016847f064e 0x1784366854d0c91 0x5d4192847f012e 0xbac02d06e6)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,25390246369237135664635928),(1,483381),(2,1013427027637010588),(3,130304343179321),(5,1787965338231652356),(6,117110472089753),(7,6107414559),(8,6107398173),(9,123708883976345),(10,13825851550),(11,1080987070099832890),(12,734173611150237787),(13,878288799226093659),(14,8486403103245489987743),(15,3800358079344857653273),(16,873787398823305306),(17,2804229382568962916361),(21,1085494516071604382),(22,100067638190134),(23,831929559864841930209755471897),(24,382846104058011673),(25,3136320331435426938884),(26,8892344074403931758745),(27,7416460412427028340857),(28,633893309866182856396590284959),(29,13423149193),(30,14647012061241271402500),(31,106665380077737),(32,905329640121639065),(35,145138219417609),(36,145140366901257),(37,5704925261),(39,11275534473),(40,13423018121),(41,1053942380443287609),(42,23576857594774246886965257),(43,594279229051804075515115143317),(44,8892344070555104092313),(45,1677910021),(48,1842014031989407748),(49,15906611389),(50,1573046),(51,7248601156),(52,30789882634260),(53,121510263365723),(56,13691617436),(57,102266796179507),(58,1013427027637084332),(59,1085491218744877209),(60,132506655137993),(61,85232590976020240381853719),(62,8781695141206245695646),(63,13503521126143666995231),(64,167680758104094),(65,7869852257732455716899954622939188),(66,486422848375021603),(67,128655074705444),(68,574473698879455158262861996185),(69,117110874742937),(70,819754096348594233),(72,129204830552118),(73,1040437629345521833),(74,7822338329890272903333),(75,1035927981933928505),(76,8781713157805254959274),(77,8892344070555909496992),(78,1085491219281592478),(79,69521056871586679282139286),(80,104465886945443),(81,1866192156314731798270025239035908),(82,53332622934040),(83,13020446739),(84,4888650044064751854962995279298734),(86,50033483513860),(88,265743168031703064),(89,2066265037430329606163),(91,596758434229893701691321483425),(92,32643801340972504824741916),(93,7822234731155253559447),(94,102265185853589),(95,5977456734395329339483),(96,873787398487720084),(100,2877975834164675797022),(101,25692477869176789232009237),(102,131953275003048),(105,227806659927640986616747671556),(106,110514274680990),(107,54431530131476),(108,683368291194011359987143745544),(109,10182981059645553180693),(110,873797844385079445),(111,959373384130699413),(112,873797844385112213),(113,959373385405841557),(114,15705366620),(118,131956831748136),(119,8633886957998994792469),(122,1941596),(123,1252017190694215698),(124,9445602257235134496876),(125,8892235973167320187033),(126,594269556464596983270958432409),(127,8892375605648502759575),(128,1013410532143865992),(131,837768498012119080),(132,3948040132618302504964),(133,106664910143639),(135,1040442027056324760),(140,1058472918978584745),(141,113262651236539),(142,1747438439814627332),(143,1769956437951479812),(144,1783467236833591300),(145,1823999633479925764),(146,128654135631929),(147,68009235419694051460546696),(148,106113543643284),(149,5192893613642961838649785495978144),(152,1468230108203786275),(153,23576857594774246886965252),(154,167129056116776),(155,5719872268765808202900952330764306),(156,1013427026294808729),(157,29017540363938334826184750),(158,873787398823321748),(159,1805985234970443780),(160,927853687049044059),(161,102815008776282),(162,201765618565150),(163,72846562340409222574235817),(165,213860246470686),(166,279807698323414900558350483460),(167,990909029500231842),(169,1058448175067308085),(171,905316444572737689),(173,1917037),(174,999899734268461214),(175,999829905749516308),(176,114903864623112),(177,1153051811567378622),(178,112162870960277),(179,70730646760470012400336938),(180,33549979156314267614167064),(182,127008693928089),(183,427872753006354440),(184,217708537167902),(186,7859132729496617574457),(190,3800380584146371837956),(191,105565331324985),(192,77380144848956313791070377),(193,959376684813295778),(194,215509513912350),(195,873803341943267476),(198,873797844385136793),(202,8892393616748611903657),(203,70126220861258183398899848),(204,1751936541212688388),(205,69822550470239287460036761),(208,265743168031760408),(210,3800466171233003036676),(211,8892235973168259735705),(214,8781713157803979694253),(215,131956831903838),(216,4169347009511598309380),(217,13503521123394619449375),(218,58830784774185),(219,118478678362343736965578756),(221,11476992165),(223,72846340934455337573286041),(224,5704687645),(225,66524144902191),(226,1769950939722170372),(227,31133418937808199902249014),(228,414377899861647385),(230,463899901496205347),(233,123156577083445),(237,277323052425806766473933455364),(238,8560068465856640999560),(242,94569275629730),(243,72846303955395498699202713),(244,98967590600869),(248,4464440862148634419225),(252,255041340828965974745089818628),(253,10846928735012546469922),(254,10847144907794660253730),(255,10847144912193109418018),(262,123157383282747),(263,53332421287981),(265,7181131821),(266,8781690632658748956855),(267,1035923583082487970),(268,436900847075885060),(269,117111478165611),(271,1080962877890191412),(273,69823768108487033637748888),(274,2693472359132130754585),(276,1053965472334954589),(277,954869236425367636),(278,77380107941936476433195168),(279,50583239802885),(283,8560113508450185797768),(284,864793395251126363),(286,132507057873052),(287,1076489519061459095),(291,12483231802),(293,55312820688220437656838164),(294,71939794188740099810328746),(295,1008905278819360820),(297,1058459173606678686),(298,15771566133),(299,1058448727910678691),(300,127007083274393),(301,4746658321255195987923600290365594),(303,15503990991),(304,237712598388891330329757057028),(305,4888645084747922897130525960683673),(306,23576857671343687828996100),(308,56631358873604),(312,98967321255976),(313,1967604204936641326884544569311236),(315,116560783286356),(316,5192893617573557325512256091717806),(319,72846525293794839064027289),(323,1769974579893338116),(324,30789480030244),(325,72846082625987412858675369),(326,6510305304),(328,15906545869),(329,127005875265695),(330,770095),(331,216060678782980),(332,1925210),(334,127558852419759),(335,100067035119783),(336,1751946989861617668),(337,127558852403371),(338,12282355865),(339,72846599080778281130467481),(341,235231579674516340720154148868),(342,4169450602749327900676),(344,11216129364599484284968),(345,1369155862660497452),(346,12885639221),(347,1765463286167887918),(349,128108541313192),(351,2190680994878153502514872311840772),(355,3136257270044453732370),(356,2804202359321729925138),(358,32071276610878422406936993872409428012),(363,53881774465043),(364,227806659706388154569925607428),(365,12953510041),(371,132506654941337),(373,1080974422830162040),(374,120960574128235),(375,990909028694925477),(376,109958277054536),(379,1787979085415464964),(381,277330609097704149235897352222),(384,131957033337000),(385,15100993695),(389,131957033582792),(391,32946032764349315459284996),(393,15436021862),(394,463903200903454742),(395,8781690619464139595927),(399,544992183720534057),(400,128657894408283),(401,10201530392),(402,100067638968377),(411,62128514359300),(414,213862461562910),(415,213861655527428),(417,4132548110150694977566),(418,4169401062052975722500),(419,3542202753600092225566),(420,152462619176768968098183432978306431131652),(423,2231320097742512609024502369943589),(424,4132421980222996709406),(425,267424670747215345202523111461),(432,112163139592379),(434,22971841336692315527544836),(435,869297544702107805),(437,112163139592373),(438,112712828297402),(439,12080578612),(442,123158188097627),(448,14228062292),(452,13422755912),(453,102816619421846),(454,1040444776372428958),(455,17248813248),(459,17248944352),(460,16107110512),(462,3984960637415683489810),(463,436892049036763140),(464,117571651902212187045191684),(472,22971398560786952654913540),(475,4631060530),(477,15101190345),(478,843853),(480,13624737989),(481,128656552321223),(484,27506198671512308684103684),(487,12214796342),(490,6577365069),(491,11953868503918762827842),(493,1531994),(496,112163609419970),(497,1035941177416278210),(498,596758131887785350791488250025),(502,15704457322),(503,1468216364308684866),(504,1468229558850871362),(505,1572984),(509,1085494517682479240),(514,121510263562434),(516,3579091728801565548576),(517,983045),(519,30789882732585),(520,15771279443),(521,990909029768667298),(522,22971509232241996432949276),(523,15033368672),(524,3579082716103880130606),(525,7822239204514619531318),(526,11275272232),(527,481937942324355076),(528,959372836052836505),(530,3136257265096450080786),(532,65977073451032),(533,113813212455002),(534,1080966177231274104),(535,102266661961820),(537,16108011640),(540,7859182274594238537897),(541,14966972506),(542,15704457325),(543,112713566543962),(544,116561655300165),(546,995412079572910171),(548,77380144799395826833367193),(549,5192893617573557325527650999599297),(551,235231277369251942769885536290),(552,837768494790934548),(553,2877975834164675854366),(554,3579091739247865643085),(556,72846488553457669969150128),(560,8892389116999288594608),(561,508963389251739652),(563,8744797139563191902377),(565,6107340829),(569,15704457315),(574,663631),(575,100067639099449),(577,105565331554361),(579,432395046411943966),(581,131955422757064),(583,22971841336692315527487492),(584,131405465510039),(585,237712598388891333078536126468),(586,1040445327000658083),(587,8597218676775945838644),(588,3136275288292529184804),(589,127558852796623),(590,129204696334388),(592,1987886613936826247715452528852996),(593,9445746397715535069340),(595,22972025741072761161400324),(597,12396644407632502292552),(598,999920077112557658),(599,101553901350688712183808008),(600,1008911881727844409),(608,1008921229322191048),(609,15772155962),(610,8301940162809419735161),(611,127558852804809),(617,14757800629119163580434),(619,7248453715),(620,837769597523804217),(621,46734814511125),(622,3652874208093711826997),(624,954863188640956473),(626,8892344059558712557721),(628,1080987070099226717),(634,122058811130009),(640,15704997979),(642,900819993112412217),(643,837768496938434617),(644,131957099790447),(646,88517196349520),(648,1917020),(650,382836208453320729),(651,842268249215500451),(652,12214247429),(653,8892235967670164725913),(668,123709890928730),(669,123709890863194),(670,123709890469978),(671,121510330736730),(672,121510330343514),(675,4464440851152645595156),(676,1008928925903208539),(677,120960574128231),(684,237712598388891330330898038788),(685,15101321306),(686,123710025097306),(687,15906283693),(690,14966702170),(691,105565196853305),(692,123708548432030),(695,2878034383709080608772),(696,8892344059559652171929),(697,8892344068356080853173),(700,126456387420262),(702,508960089106128937),(703,869297544567791779),(704,596758131850810791253706711209),(705,72846451614928575923609761),(706,1085495069048758430),(707,32039412254177979615526942),(708,102264782397493),(721,56630352330787),(722,25692219515670119061856277),(723,837769594302906450),(724,684613117883621417),(727,1035934579205406882),(731,8892371080607526477993),(734,16175128777),(735,7583735853),(737,213862192758814),(738,819721110060589097),(739,436899747497148420),(740,131948912263226),(741,3800308532600990146585),(742,72846082666519809907663001),(745,77380144799410671515336794),(746,15101321390),(747,1044962120096538807),(748,7248552027),(750,123707340472473),(753,77380144848943669407244455),(754,23576045938032805247467550),(756,123709890592858),(757,8053801018),(759,12886433898),(760,8892371088304913178782),(761,127007418990775),(762,1517749360589422596),(763,92367097372725),(766,1085494517615108254),(767,53332421337143),(769,120960574849045),(771,7584178250),(776,8818602124757169373347),(782,7181344845),(784,7584096347),(795,16108069098),(796,7382818854),(804,1085495069049077913),(813,132507192090782),(819,7181082669),(821,1085494518890438839),(826,1532013),(829,1765473183785664542),(830,544968543952085028),(831,8301935659209926705305),(835,242663753566461070070711025668),(838,8892398120349648781472),(839,102816485318825),(840,544964695325745172),(847,123707340431513),(853,905325783575633975),(854,129206509404355),(857,59380205166659),(866,131956428611680),(871,68009198638809090744451225),(873,59380205035573),(878,10201006085),(879,97926607328967565196673060),(884,1751937640858533892),(886,72846082585455016682102953),(887,3252489),(892,2271867583068813984076554485956612),(894,101855616247213211211022340),(895,1531996),(896,72846082607973014214877320),(897,14351972259497553444882),(898,3186987),(899,463894952888467460),(901,3252501),(904,596754805902750711481684418712),(906,3186971),(907,3219739),(917,3252519),(920,3219755),(928,3219773),(930,3219787),(935,3219781),(936,3252549),(938,3187015),(939,3252551),(941,3187019),(942,3219805),(949,127558852468899),(954,5167816745),(955,8892199942722308874400),(957,4899495972),(961,7181492286),(962,30790016974879),(966,274750366615412774),(969,3136275286093304504340),(973,1035930181091246174),(977,6107603012),(980,188421),(981,15100797078),(983,1040440927611838622),(985,59380540481577),(987,6863008549512208138260),(989,117110136406169),(995,1040440369533616183),(997,6913007695),(1002,869299193499615340),(1004,99517077930132),(1023,884741),(1027,117110941851801),(1029,69521056871586679282237592),(1031,8892344063958369992840),(1033,12282282137),(1037,32439351566374),(1039,113262516822174),(1041,1008908583192854624),(1045,100065961246871),(1049,843823),(1053,132506654728361),(1071,7379454280955094016037),(1146,117111143178393),(1148,13289054361),(1151,8301926641564237709462),(1153,15503966409),(1154,7382458423),(1156,6577299529),(1162,3320792278522405650501),(1163,7382851658),(1166,1058473471284469929),(1167,116561118208091),(1168,7248601124),(1169,53881774612516),(1170,6913015887),(1172,5503410211),(1174,6107602949),(1175,72846082662024456885887129),(1177,15503794326),(1178,98959805005829),(1180,6912770084),(1181,843781),(1182,56631426146377),(1189,127005875314838),(1190,3959881783),(1191,6510305342),(1192,3136315825087020687397),(1194,127008492773526),(1198,9445818439365110866080),(1200,6107602964),(1201,647230),(1202,120960574922953),(1203,127008492822678),(1207,6510207008),(1210,131956832206944),(1211,3758301189),(1214,106115422937238),(1216,6912786470),(1217,4095600572761775923226),(1218,925799),(1219,1884165),(1222,252231819259576340),(1223,925788),(1224,1035941177416278213),(1225,5704884297),(1230,569483248557709473859642834972),(1232,132506722296015),(1234,123708951306390),(1235,1957950),(1240,9445818439365111021737),(1243,1153054010859290831),(1244,9445818456959444811977),(1246,9445602263833278406807),(1249,1013416031312617608),(1250,16108044397),(1251,1085495069048692899),(1252,8560329682332281020552),(1254,128656686538949),(1257,59380205264969),(1259,954862637811957911),(1261,876636),(1263,414377900465627161),(1264,1071983718397690025),(1265,7181492262),(1266,2190737947072354134568794595860508),(1268,15435915332),(1269,7584178244),(1272,876612),(1274,131405465313438),(1276,3615944675205281366052),(1278,7248552021),(1283,508967238280945737),(1284,59379802611780),(1285,123157852536928),(1286,8560194570494699405465),(1287,7584178270),(1289,1071983718196240547),(1291,50583239802953),(1296,129206844031034),(1301,802861),(1302,633898146676333506727967891529),(1303,995398883889938589),(1304,7858754358953634054180),(1310,1810545),(1312,1085494518890488010),(1315,16108011712),(1316,131953878474810),(1317,6308716599),(1318,7181492318),(1320,837761893560393765),(1323,12281823271),(1325,8560099994902725992584),(1326,1071984270166532259),(1327,102266796671027),(1329,15705358435),(1332,6912884786),(1335,50583239729172),(1339,7584202832),(1340,1080992565913108574),(1342,50583642480708),(1343,6510329885),(1345,59380540809289),(1347,106115422937254),(1348,1004408282839204014),(1351,8560329694975725133975),(1353,127006345191593),(1354,11953976594708134690852),(1357,72846562326919315621159088),(1358,6510043167),(1359,7248633924),(1362,14899863747),(1366,7584178218),(1368,131956832108628),(1370,1080992565643952187),(1372,7382769755),(1376,6510010399),(1379,62129789739081),(1381,7181443157),(1387,252230719546564633),(1391,6509994013),(1395,1044962118888358051),(1396,1008928922883293336),(1397,4464440855001540362265),(1399,819747501359702073),(1400,117110941851805),(1405,126458065084500),(1411,3468397758508429402131),(1414,132507192058014),(1416,1008921229187940551),(1417,9445818463007428960337),(1418,32439351566358),(1419,8892344063958369771673),(1422,53332622835743),(1423,12752183449),(1425,6510043165),(1427,58829979541554),(1428,14899667097),(1429,8560329681232299581576),(1431,6863008538523467964552),(1433,53332421550153),(1436,436899197338689561),(1437,77380144857966262831554733),(1441,62129588101175),(1442,1085496718383702214),(1443,1958111),(1444,59378191736873),(1446,360328106927792153),(1447,810733705035440277),(1451,59380205002793),(1452,7181082665),(1455,59379332751396),(1456,6510313551),(1457,127005875314841),(1460,5192893616666457123424463413010607),(1466,127007083389081),(1467,131956831846452),(1471,1053968771675185248),(1475,128654940856372),(1476,1486237360290619461),(1477,6912581673),(1480,6107603004),(1483,1008908583193346100),(1485,1801489334609272867),(1488,77380144848956864553558189),(1489,283757564930498568),(1490,1085497817156591772),(1503,1085496718316200105),(1505,434221),(1506,483373),(1507,102814538612760),(1510,127005875314751),(1514,128106796474565),(1518,104465886994595),(1521,1071983718196240559),(1524,91882494613610099357548552),(1525,7583785013),(1527,8892344074404200194208),(1528,7584047183),(1530,7584178238),(1531,959378883769442473),(1534,7583785007),(1536,878300893853974677),(1541,382846105198862361),(1542,9445746397716005003417),(1544,106663500832919),(1545,117110606307485),(1546,1085496718383702182),(1548,6912958543),(1549,306275564543836180),(1550,270246767524782099),(1551,120960574726297),(1552,77378779596215884910428319),(1557,1468216364308684869),(1558,5503361059),(1560,8892344075503913148569),(1561,117110606307481),(1565,59379332751380),(1567,77380144857965714686615757),(1569,7248502869),(1572,1013430876397641887),(1573,132506923622601),(1575,50583239802930),(1576,1810540),(1577,252231819058208793),(1578,30790016974895),(1581,869295345141883030),(1582,7248240693),(1584,7584096335),(1585,4464494904794943995929),(1588,7584096341),(1589,7583998029),(1590,72846562344937564031951017),(1592,106115422937241),(1593,270367),(1595,794701),(1596,876580),(1598,837759151493054619),(1599,7181443163),(1600,7584047189),(1601,7584202797),(1602,7583752239),(1603,1958079),(1604,6577430605),(1606,103366241099939),(1609,1482859),(1610,1053968768722395188),(1614,1008908583326974046),(1616,123709890928812),(1617,819742003801809045),(1619,1067474619869798548),(1623,103915929772194),(1625,8301940156211544694937),(1630,8892398125847408255189),(1631,864791195288543289),(1633,8892371081156141301924),(1634,1013420430030463129),(1636,72846562344937562890952873),(1637,7821878900598222798888),(1638,123709353722004),(1640,4464440851153048338457),(1642,15503966403),(1644,1040440927007817886),(1648,1040440928283123895),(1649,113262651236535),(1651,8523355142587386716296),(1652,127558852468905),(1653,132506654793897),(1654,130857387450534),(1655,72846377827951733141676185),(1656,131953945608298),(1657,127007083389097),(1658,7121231435306550722696),(1661,7527140876318724554900),(1662,106115020202153),(1667,8892371081156141301896),(1668,9445818439364641153184),(1669,9445602261084432310432),(1670,112712626946228),(1674,123159530963052),(1675,7181205540),(1677,77380144655277889911382176),(1678,905332939461943454),(1680,131956831862838),(1681,71335294173754012357468323),(1683,112163139526820),(1689,131956831895610),(1694,72846562344933714600403120),(1695,8892402623947866644649),(1697,128658296373316),(1698,8855256894083771007033),(1702,16108044348),(1704,1080990369440235622),(1705,5704736797),(1709,837768498012176421),(1710,16108044380),(1711,113812272791734),(1715,1053968770869657662),(1719,954862088324022309),(1723,106115154436265),(1727,954865387798429759),(1728,1053941280126369860),(1729,128655074820150),(1730,72846488535439421625344175),(1731,46734747664413),(1736,1008922876978110518),(1737,7822239208911122407465),(1738,8892344074403931758751),(1742,8892344059559786389657),(1743,1008922877246545978),(1744,1080966177231274096),(1745,10182981076687983411221),(1747,105565599989821),(1749,127558852813001),(1752,55012766376997380338499636),(1754,8301994212603360493704),(1755,127558852591769),(1757,1008922878186070088),(1758,131957100691518),(1760,810731503931039785),(1766,105565600006207),(1770,8633760840166997958697),(1771,113262651170966),(1773,131407411994782),(1775,7121267470150010355764),(1777,8892344059559652171936),(1778,50583239548948),(1780,126456052408487),(1784,6912696367),(1785,7121298999746791547040),(1786,16107700316),(1788,126455917600820),(1790,1053968770869878868),(1791,1053968770064572488),(1792,878301993499820183),(1793,596759038692803501859083255964),(1794,66524144902175),(1795,59380809244745),(1796,131955422748872),(1798,1035932929870848162),(1801,8855491120851175522400),(1808,102816619552937),(1811,8892375574860164022408),(1812,1062978718233084015),(1813,113261980008599),(1816,579387977797812130688010534940),(1817,131956831617048),(1818,130304208838818),(1820,1080992567657357396),(1821,1053952271215927332),(1822,1044962120968954014),(1823,1080992566852051016),(1826,72542412185389879429365798),(1827,59380205248579),(1830,128655746252874),(1832,8892375578158967365768),(1833,67098371689953669362745369),(1835,77379554490089513994952863),(1838,77380144857966264442167469),(1839,8634085131779922862176),(1843,46734747705364),(1845,8855256909476933795897),(1848,131955623166036),(1850,864783497633407033),(1853,837769598329520182),(1855,544964694386090003),(1860,954873082366435352),(1864,46733002711075),(1867,123709353795741),(1868,123709823778975),(1869,127558852657350),(1870,127558852812998),(1871,127558852812995),(1873,131956832010312),(1874,113812339941562),(1876,382836758209134611),(1877,1324112719359836199),(1879,8892344059559652229273),(1881,6510313503),(1882,1035937872303792197),(1886,130857454854339),(1888,1080966171660607546),(1889,873787398487719957),(1890,46734747344921),(1892,819743653069250709),(1893,1080980471284457530),(1895,7379535349597751361594),(1896,158336117121052),(1898,102261695660090),(1904,8892344065607301841077),(1906,72846303896837706816471203),(1908,8892344074954492879025),(1918,6107603017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2473701 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x79e0f3808f04c5 0x285c35083d50145 0x14ac0f3850507a6 0x120c1628eaf10f6) (w 0x1e6400383250222 0xd5c23f8097069a 0x1384046802d064e 0x263c73540a382ea)) (q (w 0xb3433c41e78146 0x1af40a686470762 0x120c0f385330a56 0x11fc3cc8325043a) (w 0xb4193835706aa 0x39ac0ba84e1011a 0x97c08d40a38146 0xe8c15c816c829b))) (q (q (w 0xc9424181ab029a 0x25c046834d08fe 0xb419380a310e2 0x25e14683da811b) (w 0x28c43883250222 0xb4193808d10f6 0x28e58685d0811b 0x3214560867b0d91)) (q (w 0x5b6323867a829b 0x13d20a1c1430321 0x1b2a0bac5d51d3e 0x47c64286c9056e) (w 0x12942df86c106b6 0x19c431283890816 0xe64016836f0c4a 0x9542844191811a)))) (q (q (q (w 0x646046836f0322 0x11fa0f3c5230531 0x2340c8832505d6 0x55e0cf81568493) (w 0x17aa0a9c6b702a5 0x95621e85d90006 0xc9403b841702a6 0x120c124808d06de)) (q (w 0xdbc2cf86d282a7 0x234189843d00a6 0x2c3424887aa80a7 0xb146ce8c6d037e) (w 0xc1b741bf8bc2 0x9d60468263848e 0xf6a141c5e10c91 0x1a64141848d0a92))) (q (q (w 0x1784162819f161a 0x100c2e84283837e 0xa3c08d87d4851f 0x2342f0843d058a) (w 0x92402982750506 0x120c23f8325000e 0xe0c2b28142856f 0x2c3432f85d90206)) (q (w 0x105c13a8283056e 0x120c21e8053037e 0x234003832508fe 0x2c4422c40538492) (w 0x6fc0a1cb4508c2 0x4ca13ac2c50bc2 0x1f2c1078ac1052a 0x102c235854f18ee))))) (q (q (q (q (w 0xde432986ca8267 0x105c0998298841f 0x9d4189836f005a 0x1c124815300a6) (w 0x234241847f064a 0x743408232805b 0x13f46188d0d02ca 0x12442b183830252)) (q (w 0x15c4162865b0cb2 0xd84131401d9b3a 0x15c400e8d3d097a 0xc940298275005a) (w 0x924162808d000e 0x1e0a9847f0906 0x14200ecc8d01c5 0xb611882330bda))) (q (q (w 0x1834304864d0869 0x18d405b83ac80a7 0x14ec2f4836b0586 0x6a41cd8e02811b) (w 0x56c4fe84168267 0xd2c00c83da82a7 0x2a0c1c4401986be 0x26a119c38102cb)) (q (w 0xa6c1c842498356 0x28418e82310316 0x10fc07140a18406 0x2860ef80a08317) (w 0x122a101c41300e1 0x7542d9423188d2 0x8e611c88b08507 0x15da0dcc1b90829)))) (q (q (q (w 0x13c67341db83b6 0x284c4f085490216 0x240c1fe8b75021a 0x7442da429b9266) (w 0xf6167803c856f 0x31606280f30229 0x222444a841b1125 0x5160a286548573)) (q (w 0xb2c16a8c890941 0x254449142cd8d46 0x175448142d58d4e 0x6f60de81fa85bf) (w 0xb4c3c281f90d4d 0x229c3e088951c8a 0xff45f182de83f3 0xb7c11f896685bf))) (q (q (w 0x8fc33185d4847f 0x156c27b423f85be 0x3260bd80c885bf 0x2ca20bdc4470959) (w 0x166446742eb8ab6 0xc9662a83428613 0x17721a0c6670239 0x16d21bcc84f0a36)) (q (w 0xe46168842512a2 0xf9e4f58b890c0d 0x1e6220ac5190f31 0xa401280271836) (w 0x9e30e8340804b 0xa0e2cc861f0505 0x109427182e91a2d 0x3a4415086a705a2)))))) (q (q (q (q (q (w 0x9e01386670b32 0x248a174c52908a9 0x161a098c131039e 0x142c14a8c190766) (w 0x3acc17d82e909be 0xba628f854f0992 0x35e06580d705e9 0xe321a0ca9f11d9)) (q (w 0xe3612f8ce30606 0x2fd21d9c373090d 0x21d220dc8cf1afe 0x108e41f88571816) (w 0x131a21acdc104e1 0x274c44d44478bce 0x3bc61d4455913a 0x281c48a40ef9186))) (q (q (w 0x27ac30b8c610a9e 0x21a450786410c0e 0x744518445f90ca 0x5a60b4890488db) (w 0x214223dc33b17e9 0x316c06a447f8666 0x35608288f902ae 0x129a0abc9a7062d)) (q (w 0x338c2f9448383da 0x12265a183ce890b 0x122e5b180511391 0x45a1d4c11b0751) (w 0x764163802301e6 0x14a429684e30a2a 0xeaa011c0d113be 0x21fa08bc1a3070e)))) (q (q (q (w 0x2a7c1f642c788fe 0x1b2223fc441087a 0x1092246c5510c9a 0x1a9c76282cf05a2) (w 0xb142f089c8894b 0x9e01380ee894f 0x1b5416281170055 0x138c26e84a48057)) (q (w 0x129606880690542 0x12d606889610531 0x274a1d4c3630751 0x42a26ec15b170e) (w 0x1d5447f83f1075e 0x1d8c2ed8be31426 0x2d3401783e908f2 0x2efc32b88570846))) (q (q (w 0x21d41e9899309ba 0x15ac3368877107e 0x472270c66b0b76 0x144436e84a5894a) (w 0xd641ad80ef0c3a 0x3be0ad83330d82 0x3bc4288e07108d 0x13d633580ef82b6)) (q (w 0x216c42180311135 0x13d45df86b70006 0x288446744f58cd6 0x1eb427ec41f0006) (w 0x13862b584e109ea 0x21d427ac55b1205 0x14160ad84dd1886 0x132c0ea8d87023d))))) (q (q (q (q (w 0x1d540f583f119a2 0x11e43b187650bb6 0x108c5a6802f07d2 0x20fc3cc85bb10ae) (w 0x21c20eac87507a6 0x30540f586b71036 0x21d44c981d50bc2 0x21bc28286571896)) (q (w 0x1c2b5866d10ee 0x240c01341d589c2 0x1b041ad8c430ab6 0x1384003815b082a) (w 0x2b414c402783aa 0x75425a879107e3 0x9dc44e4027804e 0xc245ab886118ba))) (q (q (w 0x1dec241427782b6 0x35bc3ba8e7f19a2 0x2274456822b10c2 0x22ec0018bc315ae) (w 0x222c16582771896 0x75401387ad1092 0x1142013c4e1000e 0x3440eac96107b6)) (q (w 0xac20e430986de 0xdbc184832f07e6 0xc2601383230702 0xdbc068800703a9) (w 0x9c19183810612 0x147401a8872804f 0x9c26e851110ea 0x1c01585f683ab)))) (q (q (q (w 0x22d45ac885c8613 0x1146288851d006a 0x56c71d885f1b01 0xc26184856688f3) (w 0x11e2241c55b09f1 0x1054056445188a2 0x36dc07f8483082b 0x44422885e116c6)) (q (w 0xfc20eac02703aa 0x75401383f18222 0x105414c44518f32 0x103c42c44158222) (w 0x29740ba440f8386 0x5d632b85e1123a 0x226c6ad8da70931 0x5d401d86b71386))) (q (q (w 0x754001841505ce 0x7562288309004e 0x3aa408e84250dd1 0x3a445e181c10eea) (w 0xc510430983ae 0x75413bc87704ee 0x10563188b4883ab 0xfca228c04b0195)) (q (w 0x11e65b1803b1386 0xdbc0eb847313f1 0x16742cd845088e7 0x105620a87930d4e) (w 0xe241b784730822 0x1e8c241445185ce 0x10742f08db701fe 0x1c1e782cb08a2))))))) (q (q (q (q (q (q (w 0x9c173844108f2 0x9e0ea838106de 0x32542d88c2b0b81 0x37e443e892502b6) (w 0x79e0f384de83ab 0x79c2d280b30849 0x1d54639813103aa 0x3b145c5811d02fa)) (q (w 0x101c3cc843510ae 0x1a9c43e8925077a 0xaaa059c83f1bf2 0x1b242e0853504d6) (w 0x144449086c10d96 0x37e43cc815b192a 0x4c643e8833077a 0x16d4033826d0371))) (q (q (w 0x5bc5d186cc8373 0xfa44c085a30bca 0xf1c21884270086 0x20cc1de8ec50372) (w 0x196a021c6a7124a 0x1b541628d3f022e 0x87424b80430ace 0x12fc43e8df90166)) (q (w 0x104441f8131060e 0x1dc43940438262 0xc7c24e40438086 0x9c437887d10ae) (w 0x196c0ce80f88167 0x34fc30a823d0c7e 0x3e636a8195058a 0x9c09880b310e6)))) (q (q (q (w 0x394a021c0270086 0x1d8c2ad814b18e6 0x73c5a6802f0792 0x1e642b588570846) (w 0x2ce41f887507a6 0x196c103809d1a79 0x1b541628117005a 0x19b40598873013b)) (q (w 0x18bc30a826d0396 0x21d441983d300ce 0x159c04e84348167 0x19c30a81cb0166) (w 0x2d32059c87507a6 0x36c415d86d51626 0x21f46fc887310ae 0xb320cec83f10ea))) (q (q (w 0x6e650b86a71d8a 0x5f429a80cf14dd 0x8740dc86a518a6 0x2cc003886f033a) (w 0x9b40988799107e 0xf4c03386151246 0x21f443a8df9127a 0x1e64021813107e2)) (q (w 0xe443534043804e 0x7041ea811d0542 0x129442740b39786 0x1a8c2cb804b189e) (w 0x70474880b30d42 0x160c2ea40cf9786 0x4c625f89b90b2a 0x1b4a067c987019d))))) (q (q (q (q (w 0x6541bc86150b2e 0x33c2b384350666 0x67400380ce833b 0x652067c043004e) (w 0x17dc2b8803500c6 0x75674880b2833b 0x22ca0cec19d0acd 0x10c41fa8405006a)) (q (w 0x219c2f6804d162e 0x31c442c41e7897e 0xfa458b810710ba 0x38140fd86a71302) (w 0x4740be872d0542 0xef441989250246 0x70418481e70b2e 0x9c74889871786))) (q (q (w 0x18fc69e4107833a 0x10c08380ce833b 0x5646318046819f 0x1bac3b182d9095e) (w 0x1a9401982a100ba 0x75c0e881d905aa 0x2f0c06540479246 0x16742cd8e671326)) (q (w 0x23041e980470d42 0x1a7c42340478f72 0x1c2fb83330066 0x2cc0e08e91185a) (w 0x33c0238597130e 0x19b42b580270086 0x6641eb82b68087 0x11e030811d0ea6)))) (q (q (q (w 0x21dc3d6856b09f9 0x316c2ee40438086 0x7041c8405d820a 0x33e74886a71786) (w 0x34427181c10849 0xb3c35280770646 0x2f0c1b783f305a2 0x3a44005407786de)) (q (w 0x133426583d50242 0x7042cb840b14d2 0x2e1b78bc306de 0x41e266842509cd) (w 0xe0418980770015 0x9fa005c043004e 0x18c41ce4077858a 0xe042da81c1084a))) (q (q (w 0xb8416882cf0b2e 0xe141f941d98626 0xfe4085801517ba 0xc0c16f848307ea) (w 0x1c0ec8a690992 0xc4c1c0836f0016 0xb52005c0270086 0x7662cb83810d4a)) (q (w 0x18c43178e910195 0x79e14c847e8197 0x11040ec86a70992 0xe041b7800b0712) (w 0x10c01383130b2e 0x6ac68485dc8017 0x2c8c04140278daa 0x21f4419817d0296)))))) (q (q (q (q (q (w 0x3acc3cc866d1896 0x2d84361863102b6 0x10e43d89fd0a56 0x33e35286a3019d) (w 0x16742cd804b01ad 0x33c49a81d50d42 0x2c021804b9786 0x5f42a98348819f)) (q (w 0xedc16581ff0f96 0xcfc2da80470012 0xacc02482211cfe 0x21846b7828917d2) (w 0x474001889d0456 0x1ce4090872b0dde 0x31dc3d68bc3023e 0x19b4456887715be))) (q (q (w 0x33c00588cb080e 0x1260d3884c808f 0x33e29582e31bc9 0x2f0c41987cb04e5) (w 0x2cc35381d109b6 0x1e442cb8eb30382 0x14ac06780d5109e 0x17dc67983330092)) (q (w 0x2c25880070086 0xc44e4043808e 0x21dc2fb80498456 0x2c02384b10086) (w 0x31545df886e8087 0xb2443e818510ae 0x2d840aa817d023e 0x1334265892309ce)))) (q (q (q (w 0x18bc36186a10d4a 0x285c759815b0c62 0x21d429589fd07a6 0x122a023c79910f6) (w 0x11a059c2c50bc2 0x11e00580430096 0x5f41068bbf10f9 0x18c45b0815506ca)) (q (w 0x28241ea84e70d86 0x27c475986a110fe 0x21d429583d3142e 0x228206bc79910f6) (w 0x211a0eac84d18e2 0x313c019889b18e2 0x261c0ea852b019e 0xce19981c10006))) (q (q (w 0x10c06b85f70166 0x2c02384b1000e 0x312c288404384ee 0x33e20b852b008f) (w 0xb440e0842509bd 0x75c4fc86a5059e 0x35e2cb852b1716 0xc8c59c829902a5)) (q (w 0xc4c06b841d034e 0x69e1b780cf082e 0xd640e08069020d 0x1a620b852b0d86) (w 0x8e20b80d10046 0x32bc24f850d1be5 0x1a6452d82011c1a 0x13407d8089141a))))) (q (q (q (q (w 0x8c19182a700ee 0x17b416281a7079e 0x14ac1b780d7083a 0x33c1898407082e) (w 0x31c40e982468047 0xe04005802280ef 0x31c419140238086 0x10740e98031048e)) (q (w 0xc61c4836f0166 0x107420a841102a5 0xe0416583890882 0x14ac0e483228113) (w 0x2ce1c48381082e 0x2cc28880f504e9 0xdbc01883cf0112 0x105c1c080230a56))) (q (q (w 0x1a2018c00b0086 0x2a0c50b84cb0196 0x14ac1b780310626 0x105c1c080230712) (w 0xfca011c00b0086 0x8e01180318086 0x2ce414c852b0a21 0x1da034c36f0646)) (q (w 0xe041b7806901aa 0x2c0118007082e 0x14ac0e440698086 0xc8c638842e80ef) (w 0xdbc034838900ee 0xe0400584170a56 0xc401180070086 0x263c29184f48017)))) (q (q (q (w 0x87a011c00b1102 0x9ac05c8365043a 0x14cc29a8b5f0d82 0x8c43a83d3131e) (w 0x2ddc3cc88810c4a 0xc602580238016 0xc40038cf30bed 0x2d8c07740438046)) (q (w 0xc40c885f70232 0xc602180230016 0x17dc19980d51c65 0x2c0188023000e) (w 0x38ca021c0230096 0x6442fb833300ba 0xc4011800b0096 0xf6c43840318086))) (q (q (w 0x8c2b3804a8087 0x155c28940238062 0x1a4421b80318156 0x2fc40c2875b00d3) (w 0x1a84351859b067e 0xa24130811f023a 0x21846b7877516ae 0x1b0444e835b0456)) (q (w 0x263c001841f1786 0x22b431287ad0ad6 0xc665407790ee 0x16ec03b8331064e) (w 0x8c43b800b11a2 0x2d5c024886080ef 0x1894456807715f6 0x2c011887711a2)))))))) (q (q (q (q (q (q (q (w 0x21ec63488808047 0x8c025c04b0093 0xc00b40778016 0x12c400385f70126) (w 0x2c011804900ee 0x354019407784ee 0x1c19985f71c66 0x8c024804b0962)) (q (w 0x1dc558800b00ee 0x2fac2f540238016 0x5b423e8a768067 0x1e146428049830a) (w 0x310c019404b8596 0xe641c0836f0c4a 0x1a52005c0230016 0x362011c4bf0bbe))) (q (q (w 0x48438f870b1da2 0x5846c24033823e 0x20fc00a83e9008a 0x97c4e183030be2) (w 0x195c011803b10ea 0x1b5442b861502b6 0xaf400a40779102 0x2c341fd8a9b0113)) (q (w 0x177c01a8d95009e 0x1140f88032806b 0x1e6429289c3107e 0x2ce43a81590ad6) (w 0x16cc644826b04c1 0x124c5a640cb82b2 0x33e0ac826b0b5a 0x34242e981010029)))) (q (q (q (w 0x982068c6d50356 0x16e457583d104ce 0x32c068883f019e 0xd443a803b0166) (w 0x1afc360851d02b2 0x2c26a856b00ee 0x1de42b88810f32 0x19d4059c5d907b5)) (q (w 0x33ac03b887b172e 0x279203bc8731102 0x16e433c8227081a 0x14941b2826b055e) (w 0x5645f883370c42 0x33e4c786250d82 0x2e1c26a87990532 0x1894360856b0196))) (q (q (w 0x1e6442b80cf131e 0x2e5a068c00b09aa 0x33c06880d587b6 0x13543cc807710ae) (w 0x24c43940d18016 0x35e3cc833710e2 0x19e467982bf10e9 0x56431287990926)) (q (w 0x21c45fe8355043a 0xe7c36640d98126 0x2ff406c834518c2 0x1b043cc809310e2) (w 0xf6c6d340d98c4a 0x1b0406880d701b2 0x135403b8625131e 0x11401940778016))))) (q (q (q (q (w 0x68435b87b68067 0x21d4385803301b6 0x148429380350242 0x135428e86bd049e) (w 0x220442b886f0f32 0x35e01981a081a3 0xd5c24e40d9861e 0x1b54011887501b2)) (q (w 0x18543cc84d50ad6 0x29fa06cc8810cae 0x21ec18780db8a9e 0x34436180d9041a) (w 0x2c0ad86310c5e 0x215c03b886f0f32 0x35e06b836481a3 0x33b441f80df09d9))) (q (q (w 0x2bac12b83c70cae 0x16e4438887f03d6 0xa0c3c6826703d2 0x35c12e826b178a) (w 0x1494293803510ea 0x1b042ec851d049e 0x2c26a80d10d7e 0x215c03b886f0f32)) (q (w 0xc92068c8731102 0x56a06bc3730f0a 0xa645c340d98532 0x2c26a856b0196) (w 0x37e36086bf0f32 0x34606880d901aa 0xd741b9807b1629 0x1d7429b805f0486)))) (q (q (q (w 0x12438b87310e82 0x1a8c2cc859d0f0a 0x17e0ac86250196 0x1d44135857d1529) (w 0x2b04106817106ca 0x17c2b5852f18c2 0x5643cc80cf190a 0x263c42b86250d82)) (q (w 0x21bc00584d501a2 0x544187407b80ee 0x153c3618a4b0aea 0x127c636887b049e) (w 0x56c31784590cae 0x1dc43787990c2a 0x34603d82c50bc2 0x206c62a808503f9))) (q (q (w 0xd9439482d306e6 0x6a41d44085823e 0x118434e8071096e 0x31e4438887f0cae) (w 0x21412e826b178a 0x149429386d50d82 0x1e642dd86bf049e 0x1dc43782c501a2)) (q (w 0x21cc03d85e1043a 0x2f1402140d19102 0x37c43d852f010a 0x36435f86c102b2) (w 0x87443787990b76 0x10e03d807701a2 0xc3418886c7160d 0xa5c39584371d56)))))) (q (q (q (q (q (w 0x1e1402481710e8a 0x19cc35086a30b36 0x9ac1338c790b66 0x263c2928c850c4a) (w 0x5645f88525010a 0x3464c786250d82 0x124135874f1529 0xab42978ac1010a)) (q (w 0x1b040ac8c8500be 0x17e068898f0c4a 0x21bc03d821d0086 0x2c26a879900ee) (w 0x2e8465040438b76 0x1b542ef8035097e 0x253c14a841880ef 0x34635b885a80f7))) (q (q (w 0x42ce8aeb0dbd 0xacc11081ff0012 0x344000c1d70512 0x484396873b0ea2) (w 0x18c431780030246 0x1354012846b02b6 0xc1c02185bb0016 0xbdc2aa82fa8013)) (q (w 0x38140f686bd030a 0x75c00082210cfa 0x1d44396811f0c36 0x48c39d82b30242) (w 0x344318846b0c5e 0x940ad8003081e 0x16ec00584d50012 0x260c36440098086)))) (q (q (q (w 0x26340c280ab0aaa 0xa24350833f1c0a 0x47c0eb8b570002 0x48c39d872d023a) (w 0x14945e181210ea2 0x2ae35f85270ffe 0x34636a8b690ba9 0x2ac42d86b710d1)) (q (w 0x148400187ff083e 0x242dd84d50d7e 0x31b2004c0430016 0x178430a815b0cae) (w 0x38d41048cc28157 0xdc46368a5d0152 0x178436486cd0c7e 0xa1400a40a9858a))) (q (q (w 0x155c27c8185137a 0x97c054854d0aaa 0x1b04292834d023e 0xb1436a80ab0d7e) (w 0x2ae67888a68153 0x1354012841f0152 0x2f0c23580030016 0x50c0ad40a98ad6)) (q (w 0x107c50540d58c2a 0x16f406a85d91046 0x2a400584d5004a 0x61206fc2c50bc2) (w 0xa5408f8e0516c2 0x14842a78c77112a 0x1f0445388e30126 0xc00480a901be))))) (q (q (q (q (w 0x2a60218bc308d6 0x33642ea8c1109f1 0x195c5a2891d14ba 0x22d206fc5e11d3e) (w 0x135406f87a5083e 0x8e2077c56b0016 0x3bc1908bbf0d6e 0x2402180a9116e)) (q (w 0x2a62b5841e8013 0x3602077c41f05e1 0x1b042ac83d10532 0x2f0c012856b01de) (w 0x135401a80d90d7e 0x3682012c00b0a72 0x13b2077c00907b6 0x12f40d483e1169e))) (q (q (w 0x162c606858f0802 0x10c01280ee81eb 0xf6c52840258012 0x1a8c30182f481df) (w 0x3bc2dc85b3078e 0x2c06c86bf0a3a 0x9410680090086 0x3be1ed8e7a804b)) (q (w 0x162c41584bd02f5 0x37c74f84830c92 0x33ac36a855b04be 0x3ee00585390bc2) (w 0x3ec083c0030b91 0x54e1ed882281f7 0xcfc3538e470e05 0x18fc75e8a5d014e)))) (q (q (q (w 0x4740a585510d92 0xb2c56081c3126a 0x2f0c63b8adf01de 0x2c67585e109aa) (w 0xb142de80d502a6 0x10c08380fb0bc2 0x2262012c0250012 0x241ed80430006)) (q (w 0x75c1584009804a 0x12ac54a8a770cf2 0x48439d87650ea2 0x1ffc2928123023e) (w 0x11ac5f88625131e 0x135420380258b7e 0x15ac00480430016 0xc0c6ed807c814f))) (q (q (w 0x3be2ea84f680fb 0x10dc71880310d21 0xa2435086a3067e 0x36040eb8b570796) (w 0x1ffc08e875b10d2 0x1a40a5403188d6 0x1dec35086a3067e 0x1ffc0eb8b570512)) (q (w 0x381442c40698eb6 0x97c74d816d00fa 0xc403481350ce6 0x107c08f811d0e72) (w 0x263c01287ff0a4a 0x2fc42b584d50c4a 0x1afa018c5bf08d6 0xc203ec62b0a4a))))))) (q (q (q (q (q (q (w 0x29c021800b0602 0x224a018c0090cda 0x242053c8a50126 0x2262048c0a70232) (w 0x381404880fb8bde 0x1ce409a867302da 0x18943ff841f023e 0xc2b5800b09aa)) (q (w 0x1f402185bf08d6 0xc6018821d0012 0x2192012c6210049 0x9420f811d00d2) (w 0x16fc31287ff0c42 0x965f8807d08d6 0x47c049804b111d 0x1ed445885bf1046))) (q (q (w 0x263c03e85210a4e 0x135401880250c4a 0x9600480430016 0x1ffc2ac845b1b01) (w 0x13544e28d4d0a22 0xa642df866d0016 0x9400480430ad6 0x12a42a98b1c8063)) (q (w 0x75c1448a951c62 0x2b7c2df845f07ce 0x1843a8876118c2 0x1ffc56f852f0242) (w 0x13544e28e5f0a22 0x16fc012866d0016 0xc601880430012 0xc601880250531)))) (q (q (q (w 0x191409a87850101 0x29dc33c80a70c8e 0x107c3518457116a 0x16fc6a680cb0ab2) (w 0x8744c780030ffe 0x2c26a866d138a 0xc401280090086 0x12e01282990ad6)) (q (w 0x191409a8e050101 0x29dc33c888f0c8e 0x208c45884930126 0x1a62df8625043a) (w 0x222433c856d0299 0x22ac39d8093026a 0xab4091811f1136 0xd6c223806918ee))) (q (q (w 0xc3ff85bf0d82 0x87426a8625131e 0x2401280310096 0xe2004c00b0086) (w 0x9ec34e8b0d0346 0xd403b8ca10502 0x4c2012c5df097e 0x32f4018c4bf0896)) (q (w 0x308432d40358262 0x18d41618031016e 0xe60988ca10a86 0x245c365833b089d) (w 0x7bc03387b30d82 0x18e4364816703e6 0x21f443f8857192a 0x21a2021c15b0012))))) (q (q (q (q (w 0x298c5ab8795083e 0x2c26a804302b6 0xd2021c0090ad6 0x397403840358daa) (w 0x20fc0198149047a 0xec43a8c3f1386 0x135436a80350576 0x215c3cc856b0012)) (q (w 0x21cc00583030cb6 0x2ddc021831f10de 0x21f442b8b8b077a 0x12e021849d0012) (w 0x1a600186b71145 0x1a5434b84b70111 0x14e203bc6d50cb6 0x158c0be858f08d6))) (q (q (w 0x1f65e1816b0346 0x9840e882e50d0d 0x1afc49086c10292 0xaec03b8615047a) (w 0xef403e865b006a 0x1b540348597124a 0x2f0c4c3856b09aa 0xd400184c2806b)) (q (w 0x34ca01ac0090016 0x12c01a80030d6e 0x1da01ac0090086 0x160c68540438576) (w 0x239a025c4f70baa 0x13543dc887d0152 0x152a034c0090016 0x2c03486bf0a3a)))) (q (q (q (w 0x9241b0406982b6 0x35dc077407d8892 0x1f636a807c8103 0x22443bd81cb0139) (w 0x2263dc82cb007a 0x224353846d05ed 0x1a32044c07d0f72 0x15140d4836301a2)) (q (w 0x2240904091847a 0xc45187b91212 0x47473f833e8113 0x2242053c62f0b56) (w 0x39fc06281cb013a 0x474390833f1da2 0x29c35f8525027e 0x3e446080910112))) (q (q (w 0x11ac5e187b90ad6 0xc451807d109e 0x21f403480350016 0x22603482990012) (w 0xef40be8265001d 0x2765e28597124a 0x274008c3570021 0xdec0a3886e814f)) (q (w 0x155c32d86cd04f2 0x2a616286d502d6 0x5540a880d102bd 0x31629386c3069a) (w 0x24406280a902f9 0x2494438807d107e 0x13c203ec0a70b2e 0x12c061803f077e)))))) (q (q (q (q (q (w 0x1b544218885022a 0xdc40bb86b71b3a 0x31cc2ab8e050d9a 0x29c03e846b02fa) (w 0xa642cb8a2b124a 0xd4004800b130e 0x22ca01ac08900d2 0x17ba025c0350012)) (q (w 0x29c4398899083e 0x21ca034c56b09aa 0x12c4c38069056a 0xd6004800b006a) (w 0x107c00185791a65 0x12e26a856b130e 0xc699898519e1 0x13542b58987083e))) (q (q (w 0x2c01a8b770096 0x6cc17d40358012 0xf6c2a78c7f0a42 0x2f0c451811f0ef2) (w 0x19b40018c7715be 0xd443e88df0f72 0x1af45b0404b8012 0x19f414481b300aa)) (q (w 0x2d640008be916ae 0x4da000c6a103ae 0xa5432a848100fe 0x2ae463f84d10a42) (w 0x1af417940558a9e 0x2d844b785b10226 0x2d407b84d3076e 0xd0c4ce837d0622)))) (q (q (q (w 0x1c3c35286a1036e 0x1d4400081fd0e8e 0x2e6c39487390242 0x1de408e871500aa) (w 0x2b7c09f8003023e 0x1a65e187b918ee 0x31e402986b306a5 0x1a40d9861b13d2)) (q (w 0x1d6c38286a10482 0x47438a80551736 0x4fc001811f0ef2 0x2f0c3dc8c7715be) (w 0xd340c9877680a7 0x134c0578c1d022a 0x213c4be83af01e2 0x22441bf8c71007e))) (q (q (w 0x219c02a80530386 0xc451866d0002 0x1de439c8729027e 0x1d4408e8715023e) (w 0x31dc5e18adf0242 0xd443e88df0f72 0x12c00584d50012 0x21c435b8c948003)) (q (w 0x1c1c2a98a9d0d92 0x12e43d85971456 0x2c8c29886ff10e1 0x400489870096) (w 0x662025c03510f6 0x73449c8e7f076a 0x282c450405383ae 0x15600184d5083e))))) (q (q (q (q (w 0x2c7c3bd83491085 0x48401e8a5f14a2 0x1f629081c680d3 0x261c33683db00d1) (w 0x76a034c6cd06e2 0x8740de898107d6 0x1a9c01e807d00d2 0x2b04090872b0cda)) (q (w 0x2b7c383855318e6 0xef4492883300aa 0x261c2cb8a2b0006 0xf600580350012) (w 0x10dc14c85210a1d 0x368a034c03f075e 0x14e352869100a6 0x2294442806910b5))) (q (q (w 0x148421b850e80d3 0x10241f7407d899e 0x56c4c080670772 0x1f45cd86b703f6) (w 0x5cc01e805300d2 0x1b34526824506e2 0x1cac3ab87350ec2 0x154c6398ac10e16)) (q (w 0x48c030813f023a 0x15456f87070242 0x13541de89251066 0x244c380350016) (w 0x12c00185971456 0x293407d40018002 0x28ac38380030aa6 0x22c201ec8b10b2e)))) (q (q (q (w 0x261c439803d15be 0x22cc00080350012 0x6ba000c0090002 0x2b7c69987070aa6) (w 0x261c4ba80031786 0xd4000800916ee 0x12e1ed8d32807b 0xf447480030c42)) (q (w 0x24000897516ee 0x30042764001806a 0x6a425b899107c6 0x163c2c58c0d1372) (w 0x14e436a82df0ab6 0xd631882868013 0xdbc12a86b704c5 0x4131403d882e))) (q (q (w 0x317412340538d6e 0x10f4059800106de 0x156000841700a6 0x1864be8d771c55) (w 0x292c1068ceb079d 0x1f620f83ec80d3 0x13d416f80f50905 0x1b5400585390ab6)) (q (w 0x1354029807c80ff 0x15ac1b7840b0016 0x22029c00100aa 0xfa004c00b00fe) (w 0x2041bf806107fe 0x293406489e280ab 0x148403d40618f06 0x42410c407b8a9e))))))))) (q (q (q (q (q (q (q (q (w 0x3acc5b08977028a 0x153c14686c9052a 0x3fc241407d8a42 0x824713407f9d3a) (w 0x12fc2b185928103 0x3082044c1a30daa 0x1b5404d858f1dd2 0xe2a054c5630346)) (q (w 0x148446540af821a 0x12c416d8006816b 0x36436940c580a6 0x14c199884f0b2e) (w 0x2a7438340c9818a 0xa6443f40d19646 0x28ac3e580d100c2 0x1e646fc887b10fa))) (q (q (w 0x14c00383070192 0x7ac4f18bc68193 0xccc4278589150e 0x14c06284b1000e) (w 0x21ec12785c6818b 0x31606480c50f32 0xfd41fc8ce3007d 0xf6062803c807f)) (q (w 0x10d4062c0550b11 0xf42b38007004e 0x29c28340c980a6 0x9c21a800900aa) (w 0x21f43cc8053000e 0xf402985670192 0x1c01380c48013 0xc8c197841d00a6)))) (q (q (q (w 0x14c003802706de 0x2601e800907e6 0xcd4106809710e1 0x33ac2fb887b04e2) (w 0xf60298009000e 0x91c35b8c7907d9 0xc1c21481d700d2 0x33ac138836f065e)) (q (w 0xf40298009000e 0x16540318eae807b 0x1c425b82c31676 0x4040738b0d002a) (w 0x94124803b025e 0x1b540d5800b1a12 0x1c004803d0056 0x16a41b7405580a6))) (q (q (w 0x9c402a80639b82 0x2402980070056 0x14c2b38009807a 0x12a004c00907e6) (w 0xc1c4ba800300f6 0x1ec450402b8012 0x31c42318870807b 0x21f400488810f32)) (q (w 0x2282015c02b10f6 0x1c000404b9d82 0xccc719402b8056 0x2ddc004802b0002) (w 0xc055402b8012 0x15ac00584d5083e 0x2444087c10056 0x165c31286d28017))))) (q (q (q (q (w 0xb7a005c0010016 0x2c5bb403f807e 0x174427400b8012 0x1c43e85f70666) (w 0x2e005802b0002 0x14bc630856f17e9 0x1ffc6a688231102 0xb1c4e280030d7e)) (q (w 0x24c5b181190a0e 0x240058001000e 0x17dc6ef84348007 0xc1068001000e) (w 0x1afc29188ca8007 0x6c4229402b8bb2 0x1b2436686451746 0xe340014055852a))) (q (q (w 0xe00080070016 0x10ca005c377001d 0x1072007c0090006 0xc6798b7500c6) (w 0x10b2034c053000e 0x1c0018b6318e2 0x25e007800900a6 0x107408c85090ce1)) (q (w 0xe24254809700c6 0x105c029800700d2 0x241cc8625001e 0x1c007838d0006) (w 0x159c000400380a6 0x600183f30006 0x9a4458400385ba 0x1e45987a51132)))) (q (q (q (w 0x149c46f87b50139 0x3b52004c6c30a42 0x342007c0011926 0x324c47388e11456) (w 0xa64029ca630002 0x1a60078063930e 0xf743568ce30871 0x74029800117ee)) (q (w 0x241a682ff000e 0x261c1838069007a 0x6d476a40078002 0x2603188a310b6) (w 0xcdc053807d11bd 0x14e29085c6803b 0xc1c004801d0079 0x18e2003c007130e))) (q (q (w 0x36c14c400994ae 0x2b040be85310a22 0x22842cb8a2b124a 0x7645187a1110a) (w 0x307c2a0853f19f5 0x267204bc00101d2 0x14fc4b240ab98aa 0x237c2a7879a818b)) (q (w 0x18c4c380c9814e 0xf0a003c007003a 0x12b414c89cd0856 0x156c18182df017a) (w 0xa640ad8d42803b 0x2f629c84eb078e 0x38a431c40db800e 0xb41e081eb1bd2)))))) (q (q (q (q (q (w 0x18540ad81cb032a 0x165c1e380670b6a 0x2dc6f140e7858a 0x1afc28883690c2a) (w 0x39c275851d1942 0x226402c82c50516 0x2de0008d331146 0x4459828b11d1)) (q (w 0x36c4c38337014e 0x2242073c007016e 0x2dc06d80a7129a 0x2de4c380e7000e) (w 0x36e3d280a71165 0x26dc69e89f50059 0x150c14882ef0346 0x1bb44d8895d097a))) (q (q (w 0x39e00082c500b2 0x78c0ef8ca10405 0x7427540ef8002 0xaea00ec53909de) (w 0x8f432d80770062 0x1b540da88a50063 0x3a5c69988a310b6 0x261c05340f18002)) (q (w 0x1b5401888e681eb 0xcdc07a88e91926 0x2dc4c38e9701e2 0x4003801d0606) (w 0x36e06d88988063 0xc6003801d0062 0x210c1a882251135 0x7d45c5816b0112)))) (q (q (q (w 0x19b402c88331832 0x228c42d80f1110a 0x3c600080bd1a66 0x3cc0c28b270389) (w 0x155462a814503da 0xb4c482881b162a 0x219c448879b0342 0x3c419b800b014e)) (q (w 0x2dc4c38007017a 0x36c05e40318062 0x1752003c0070062 0x1bc14884a30bc6) (w 0x15cc74b83191dc2 0x78469340318002 0x26dc0ae84a30a86 0xc467183850ac2))) (q (q (w 0x1b540008e970606 0x20c759814a8063 0x20cc4fe87cb0d86 0x22744508d9f0cda) (w 0x2de0018d331146 0x344053829916fd 0x362004cbc50012 0x19b44fe8acb05d2)) (q (w 0x246a888df119a 0x264c38007016e 0x3e432d8a2d1135 0x15cc16288a5022e) (w 0x34cc44e80610daa 0x42cb8925060e 0x47426b83a080c3 0x19c1ab8559079a))))) (q (q (q (q (w 0x165c51586bf0d82 0x2f605380d900cf 0x242b5800700c2 0x203a030c3bd130e) (w 0x24e444d83c71a3a 0x13c08681cb1246 0x2274013809f1016 0x27e00085971a66)) (q (w 0x36e1818d1d05bd 0xef403080bd013d 0x261c004856b000e 0x56c32d869a80c3) (w 0x1b5408b809f8c2a 0x2e2078c0010ae6 0x14cc29a803f1d6a 0x87435f8c430d82))) (q (q (w 0xb14078403f8006 0xfe01f862511d2 0x258449480c701a5 0x1be2063c4c90a46) (w 0x1141e989930a6a 0x36c06c88c10d7e 0x19b4013884f018e 0x152069c7b90ad6)) (q (w 0x2304024804502de 0xbac06d811f109e 0xcdc5fe8c6b0a6a 0x219c06988e9131e) (w 0x1ee41838bc5007e 0x2403088a3119a 0x2f444c803f800e 0x242b583bd130e)))) (q (q (q (w 0xd1a004c03f1166 0x3274169803f8f0a 0x2dc06480d1111e 0x24ec4198a2b124a) (w 0x11600480070b2e 0x31dc5b082d30155 0x2f142958b231582 0x228c46f8891119a)) (q (w 0x1160048007008a 0x56c36a808d0261 0x2342c740498002 0x42ad86d50356) (w 0x7c2fa802e80ab 0x6741a74061839e 0x216c0dc82c50e02 0x154421805100c2))) (q (q (w 0x12444d83d31246 0x56c30a85970ad6 0x2582030c0010006 0x2ae0018b91091e) (w 0x1afc360853506c9 0x221416b80ab00c2 0x240038d33113a 0x165c5158987008a)) (q (w 0xb4c09d40618006 0x206a05bc88b1afe 0x2c642080b103ee 0x1c040468e57013d) (w 0x436a815b058a 0x7c37e802e811b 0xf4c4918859039e 0x5ac1d985971112))))))) (q (q (q (q (q (q (w 0x2c404682bb00ee 0x2614024805500a2 0x56c30a855b1066 0x261c1de80a700ce) (w 0xdcc690401f8ad6 0x29c05b801f03f2 0x261c419892500c2 0x1c2cb8985077a)) (q (w 0x7e022856b0012 0xbe62a8963007d 0x22441b982d30f36 0x31c056403f9146) (w 0x233401f8bc50093 0x1c00f87b91146 0x1e022856b0012 0xdcc169802f1495))) (q (q (w 0x29c0688887003f 0x1c44c8987178a 0x1e00388b30012 0x26e40ca855f0bd1) (w 0x2004c0010ab6 0xc029402f829e 0x1161b98168807f 0x1143ce80ad1115)) (q (w 0x19fa029c00b0222 0x225202accc500ba 0x13ca02ec79d066e 0x338a030c4750316) (w 0x6a429e8ee10ba6 0x19e00086d500da 0x241413282131125 0x1e7401f406d8d96)))) (q (q (q (w 0x31f42564077911e 0x4b204fc08f0aba 0x28ac1b240b18356 0x205ec003016f) (w 0x148445840c7801a 0x464988a48193 0x30cc13e8ccc81a3 0x34e00080e90f76)) (q (w 0x37d2079c0ad1091 0x2b446840f58192 0x149c05e40f78f82 0x3e62de8006817b) (w 0x401284670329 0x2c346648014804b 0x3ec06e812681f7 0x2c5c59583fb07ee))) (q (q (w 0x425f85df009a 0x10c4238863a81f7 0x425f804d1ca2 0x4065ba8006809b) (w 0xda083c33711a1 0xa6a080c0010202 0x24cc11f810d1bb6 0x43600382990213)) (q (w 0x8fc015803f0d89 0x1b7414c80f9000e 0x1a089c101021a 0x184452e4115888e) (w 0x104c0778475040a 0x2bc42a183df0972 0x45400085e717ee 0x253402e4115800e))))) (q (q (q (q (w 0x6b2090c0f90096 0x1470081410cc6 0x36d42ea85631d2e 0xff448189330776) (w 0x1ea458a41238002 0x482093c05d066e 0x1c08a804f0246 0x45614c81130202)) (q (w 0xfc450833711c5 0x3b2c3e3805c8263 0x3e400383fd000e 0x44e0898299022a) (w 0x2ba41b5822d1a4d 0x240c06284c7072e 0x3e40008af1003a 0x53a062c0070202))) (q (q (w 0x314000810f18a2 0x44c003815b0202 0x2ab2062c1130a02 0x5c274822908f6) (w 0x13d400bc5111a9a 0x1c07c8113018a 0x41e083889c821f 0x43c08385230a21)) (q (w 0x40408980c50dba 0xa6431b40c581f2 0x41a080c0c501f2 0x1afc29187ff021a) (w 0x31431b81010c2a 0x1474111410d81f2 0x185400381210d7e 0x43401b8101018a)))) (q (q (q (w 0x148c083410f8002 0xdc08786bf0dba 0x31430a80f9021a 0xd02062c0010202) (w 0xa64275821b078e 0x147414c815b116a 0x40607c80c51bea 0x40428080070212)) (q (w 0x345431284e88203 0x31400384f51bea 0x37d2086c10101f2 0x40407c80c5123e) (w 0x3160628065021a 0x61a06bc2d301ad 0x204c108881f01ba 0x2c207cc001163e))) (q (q (w 0x2252080c1ab165e 0xf4c05c410d81ae 0x226c44e8c6b021f 0x1afc3608159114e) (w 0x50a089ca490006 0x37e2f082c501be 0x22fc019cbc50065 0x149c2928865109a)) (q (w 0x45600186dd0a42 0x21944268547117d 0x1c7c061807d1da2 0xd341ab803505fe) (w 0x1b7408a86c30d7e 0x16ec1838031007a 0x31426a80070cda 0x228201ac001018e)))))) (q (q (q (q (q (w 0x1c2dd888f01ae 0x11a46248252822b 0x176c6768bd501c6 0xf04309829f182a) (w 0x195c12f84ef09d6 0x454090c00101be 0xa642fd851d0a42 0x4d606280070cda)) (q (w 0x1c2dd807d0229 0x15ec66a8182822b 0x32841618b3b1a46 0x432b86d50242) (w 0x1b0c1a68115026f 0xd409a866d0bf6 0xa6400380c501be 0x4dc2a1836a806b))) (q (q (w 0x304a08ac0010242 0xd4319823d06d6 0x148c05a40358002 0x48603e88ca816b) (w 0x484264822f0091 0xf405a86c304de 0xf600385bb0056 0x22ec44e803310c1)) (q (w 0x31429185270a4a 0x125400a40338006 0x6ec0f286130526 0x275c1ca831a816b) (w 0x1a6c6c280b505fa 0x1b542b980271676 0x19b414c8307007a 0x1c06f80350cae)))) (q (q (q (w 0x222a05ac001018a 0x1c2dd889d01ae 0x35c50b888881bf 0x148c264866d0b76) (w 0x37c26485231d9e 0xd406280b50bf6 0x2d614c866d000e 0xeb41c3868b0b09)) (q (w 0xf436a81a91dc2 0x1c3368299060e 0x18cc1b5823d006a 0x4f201ec001016a) (w 0x297475e801501c2 0x195c2f0883b1342 0x37a070c001047a 0x185401e86bf0a46))) (q (q (w 0xa642fd8035016a 0x17841f240358cda 0x16c19b403d8002 0x2c0868b15008a) (w 0x1c2dd804b00ba 0x229a005c2990bf6 0x11600385bb021a 0x312400a820919e9)) (q (w 0x307c27580510462 0x474b80ef04be 0x2c0228a3d0097 0xd400381190bf6) (w 0x49c022400b818a 0x44c02dc2990bf6 0xd410e81190016 0x3af2005c007018a))))) (q (q (q (q (w 0x17cc07180b58cc2 0x43b585d70fb2 0x1e84067885a81bf 0x37c0228003024e) (w 0xc0414c85fb09aa 0x1c0058035018a 0x17cc05a810a808b 0x2d63b585d70636)) (q (w 0xa64022805b1d95 0x3140058301016a 0x1ffa005c007006a 0x1f445840358c4a) (w 0x19b414c80070b76 0x26412640458016 0x17c4200818304a6 0x97c74b8303047a))) (q (q (w 0x1c02280010cae 0x1160058065018a 0x16e44d8efd1139 0x2f143d280491159) (w 0x2c062804500b6 0x15c27540458532 0x15e0008c1f09de 0x15c032c7ad020d)) (q (w 0x3d46fa851d0a46 0x31400580450532 0x11663c88a48017 0x2c022881b010d) (w 0x341c11d81eb0396 0x1c2f082c5094e 0x21a2022c0c500a2 0x31e446188510496)))) (q (q (q (w 0xbf417f81cb0186 0x35c44940578002 0x47419e806c80fb 0x32c6448a9d091a) (w 0x1f41aa81590b32 0x56c3ff80070b76 0x30cc022406d8016 0x2c0ad86c1069a)) (q (w 0x30cc02b40458002 0x1b435f40578002 0x15c03ec00b02b6 0x135436080d1069a) (w 0x114062800b02b6 0x126c2a440458cda 0x6fc07486490252 0x21e00085e108ce))) (q (q (w 0x11404cc00b0a01 0x2a7c1e88084808b 0x1afc1148d911b76 0xc0ad86c10ffe) (w 0x68c6af8196810b 0x15c46f189b100a2 0xd5c1aa80850daa 0x16ec06886c1069a)) (q (w 0x114005815b018a 0x33a400385e1043a 0x170a042c0070bc2 0x123454e811d0ade) (w 0x274c0658c8901af 0x1ffc6dd82290b32 0x56c360835506ae 0x1fc2ad8cee8197)))))))) (q (q (q (q (q (w 0x14a03fc51d0196 0x56c03f802b1386 0x852029c0e50076 0x10ac520407f99c2) (w 0x2c3403f85f31dc2 0x1b542b985910346 0x360a06fc0010ab6 0x7c036888907a6)) (q (w 0x2c0ad86c1018a 0x19b4065856b01be 0x11406880e50a3a 0x32e00380c50016) (w 0x32c290803301e5 0x1c02280e500a6 0x214068815b0ffe 0x1b2019c00b018a))) (q (q (w 0x56c36086bf0cda 0x31dc06b40458016 0x1ffc44c83551162 0x1afc3608159116a) (w 0x342029c00b02b6 0x2c029801d008a 0x2c28084d50066 0x22ac70388ac803b)) (q (w 0x74022c15b116a 0x7600580c50066 0x23b446182ad11c1 0x77c209403382b6) (w 0xd3400082fd17ee 0x56c35f851d1a9a 0xd12029c01d0016 0x1f455a8e1317fa)))) (q (q (q (w 0x35341a6805300ae 0x31426a80d10ffe 0x14e005815b003a 0x3a7c275844d07c1) (w 0x15ac02585590602 0x1afc28e800700a6 0x3441aa815b0ffe 0x7400580c51a9a)) (q (w 0x2fdc000405389aa 0x14e04c805280af 0x2a4c1b889a700fd 0x13fc1c387ae80db) (w 0x1f605d831d0636 0x1b403fc3010ed6 0x156c00f82b900aa 0x1e000856b000e))) (q (q (w 0x38e471f8993021d 0xae200fc00302b6 0x7c48286cb179a 0x1c068406d843a) (w 0x2c02980c5002e 0x148c0324007803a 0x7435f8053000e 0x124a003c00b02b6)) (q (w 0x320c50386710a06 0x190450784d51c9a 0x22d402288b71156 0x1afc0ac87ff000e) (w 0x56c062801d1a9a 0x24b409840078016 0x3824256400b80ca 0x6ac2ad81010b1a))))) (q (q (q (w 0x14e48f86be803b 0x170a012c6d50049 0x42a042c11d04ca 0x2d8c67680510142) (w 0x266000820b1296 0x28605a81190601 0xc1c450807b001d 0x11540a58082801f)) (q (w 0x25c560889d1b3e 0x1f2c107828d034a 0xcb435588430b2e 0x228400784d9110a) (w 0x19b400388a30f42 0x1eb4042400f8006 0x8a42978355153a 0x2c8c28886c10a56))) (q (q (w 0x38ac6eb407b82b6 0x307c23788f48107 0x237a05ac00117ee 0x1a4008803f013a) (w 0x2132007c00f130e 0x1ea034c865066a 0x10ec552407b8532 0x2945258d908177)) (q (w 0x1ee2a8807a814b 0x316447832d1099 0x32e432832b111d 0x1e5206bc43f0789) (w 0x37e146803f066a 0x396421832d1109 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,180),(1,53),(2,1013427027637010588),(3,12483239992),(4,77380144799400225215422554),(5,1080987070099832923),(6,117110472089753),(7,8892366594600554938489),(8,6107389981),(9,123708883976345),(10,13825851550),(11,1080992568463491258),(12,477902286040486009566215258268),(13,878288799226093659),(14,39881403960462368510788634402704392282),(15,594281948839750255963613233180),(16,873787398823305306),(17,77380144857966264375320777),(18,8892371098751280423105),(19,1085491218207924377),(21,123159530274907),(22,8892123369982295048344),(23,120960574890146),(24,1085491219550183607),(25,72544183262020521360162820),(26,925701),(27,7416460412427028340857),(28,633898146565729623827254091963),(29,13423149193),(30,8892389116448324722857),(31,6510305284),(32,905329640121639065),(33,4888645093211473689714290628821150),(34,128657089167552),(35,132506654941276),(36,409874299294679044),(37,594281042625091018985150357673),(38,596758736424486644598147719321),(39,11275534473),(40,13423018121),(41,116561118330971),(42,123708011634841),(43,117111680147625),(44,8892344070555104092313),(45,954873084648316986),(46,1080963972234436662),(47,279805279586201351373554253828),(48,4787193424462054450731861543239770),(49,126458870317115),(50,1080980471284457556),(51,8892344059559316529242),(52,8264898033330282037305),(53,121510263365723),(54,4868357730638074862760919088717852),(56,13691617436),(57,102266796179507),(58,1013427027637084332),(59,123157516869686),(60,132506655137993),(61,8265096161475571695675),(62,4685786327901168283819917291307160),(63,39881525659875377613697485854293164184),(64,8892375605646892277896),(65,113262651170990),(66,264942745264724699870455365636),(67,72846303986916296433541211),(68,1085491218744877215),(69,117110874742937),(70,596755109204130271765438767194),(72,72846525446941967889473723),(73,1040437629345521833),(74,7822338329890272903333),(75,959372834844647514),(76,71939609563657980781977769),(77,8892344070555909496992),(78,463920793357877252),(79,557139516236361804215219355738),(80,8855495628300033204407),(81,1085495069048881310),(82,67707668137614951437525016),(83,56630956220420),(84,8892344070555104141471),(85,3357690269168799416324),(86,50033483513860),(87,12550856863),(88,1013416029299327112),(89,12550242401),(90,117110941753497),(91,29621486760409085228843012),(92,32643801340972504824741916),(93,13893132378),(94,29622114084825476383588356),(95,5977456734395329339483),(96,873787398487720084),(98,8264961083725065224249),(99,14295711897),(100,123158187974747),(101,8264961092521158246457),(102,131953275003048),(103,34155512089867847838539780),(104,15704997946),(105,15101239449),(106,72846340961486281656107117),(107,923346788417036378),(108,893018),(109,1013420430030463066),(110,873797844385079445),(111,756671264362029113),(112,1085497818096656553),(113,959373385405841557),(114,6863008534123138990137),(115,77380144799406822285361321),(118,131956831748136),(119,1013427025489469596),(120,8892344059559316684909),(121,954846689993359364),(123,1080980466318401560),(124,1040444776640864409),(125,72846488535439421155385497),(126,594269556464596983270958432409),(127,8892375605648502759575),(132,8671010163268890583131),(137,8855392028465232822312),(138,4888645093211510583209585343471798),(139,9445746381770603233439),(141,113262651236539),(143,1769956437951479812),(145,39216992813908184479629244767925239899),(146,128654135631929),(149,5192893613642961838649785495978144),(153,596759038692803501859083378849),(156,1013427026294808729),(171,8523287579795674816574),(173,1917037),(177,1153051811567378622),(178,900785903420366933),(186,8892389116449129832601),(191,105565331324985),(192,77380144848956313791070377),(193,959376684813295778),(198,873797844385136793),(202,8892393616748611903657),(205,69822550470239287460036761),(221,11476992165),(238,8560068465856640999560),(243,116561655300186),(267,1035923583082487970),(273,69823768108487033637748888),(277,954869236425367636),(280,131955422724293),(281,954873080219271271),(283,8560113508450185797768),(286,132507057873052),(291,12483231802),(300,127007083274393),(301,4746658321255195987923600290365594),(303,15503990991),(304,237712598388891330329757057028),(321,7181017129),(326,6510305304),(327,130857454854351),(332,1925210),(334,127558852419759),(337,127558852403371),(338,12282355865),(348,8855491114255045279798),(349,128108541313192),(365,12953510041),(367,15101116506),(374,120960574128235),(384,131957033337000),(389,131957033582792),(393,15436021862),(394,463903200903454742),(395,8781690619464139595927),(401,10201530392),(411,62128514359300),(434,22971841336692315527544836),(435,869297544702107805),(437,112163139592373),(438,112712828297402),(442,123158188097627),(448,14228062292),(452,13422755912),(454,127008694083767),(455,17248813248),(459,17248944352),(460,16107110512),(472,22971398560786952654913540),(478,843853),(487,12214796342),(493,1531994),(502,15704457322),(505,1572984),(517,983045),(521,990909029768667298),(523,15033368672),(525,8634031091883868823636),(526,11275272232),(528,959372836052836505),(533,113813212455002),(537,16108011640),(541,14966972506),(542,15704457325),(544,116561655300165),(546,995412079572910171),(547,127008627040425),(548,77380144799395826833367193),(563,8744797139563191902377),(577,15100723290),(578,127007419015351),(579,432395046411943966),(580,819721110463275067),(581,8560329691678599676073),(584,131405465510039),(592,1987886613936826247715452528852996),(597,12396644407632502292552),(608,1008921229322191048),(610,8301940162809419735161),(620,837769597523804217),(626,8892344059558712557721),(634,127008694149210),(640,15704997979),(644,131957099790447),(648,1917020),(651,842268249215500451),(668,123709890928730),(671,121510330736730),(675,4464440851152645595156),(685,15101321306),(690,14966702170),(692,123708548432030),(695,2878034383709080608772),(696,8892344059559652171929),(697,8892344068356080853173),(702,508960089106128937),(703,869297544567791779),(704,596758131850810791253706711209),(723,837769594302906450),(727,1035934579205406882),(731,8892371080607526477993),(734,16175128777),(738,819721110060589097),(741,3800308532600990146585),(742,72846082666519809907663001),(746,15101321390),(748,7248552027),(756,123709890592858),(766,1085494517615108254),(767,53332421337143),(784,7584096347),(839,102816485318825),(854,129206509404355),(871,68009198638809090744451225),(895,1531996),(896,72846082607973014214877320),(904,596754805902750711481684418712),(977,6107603012),(1004,99517077930132),(1023,884741),(1027,117110941851801),(1031,8892344063958369992840),(1039,113262516822174),(1153,15503966409),(1154,7382458423),(1167,116561118208091),(1169,53881774612516),(1174,6107602949),(1175,72846082662024456885887129),(1177,15503794326),(1189,127005875314838),(1190,3959881783),(1194,127008492773526),(1200,6107602964),(1201,647230),(1210,131956832206944),(1214,106115422937238),(1219,1884165),(1223,925788),(1224,1035941177416278213),(1232,132506722296015),(1234,123708951306390),(1235,1957950),(1240,9445818439365111021737),(1243,1153054010859290831),(1244,9445818456959444811977),(1250,16108044397),(1251,1085495069048692899),(1257,59380205264969),(1259,954862637811957911),(1261,876636),(1289,1071983718196240547),(1291,50583239802953),(1303,995398883889938589),(1315,16108011712),(1317,6308716599),(1326,1071984270166532259),(1329,15705358435),(1340,1080992565913108574),(1342,50583642480708),(1348,1004408282839204014),(1351,8560329694975725133975),(1353,127006345191593),(1358,6510043167),(1368,131956832108628),(1376,6510010399),(1379,62129789739081),(1395,1044962118888358051),(1399,819747501359702073),(1400,117110941851805),(1423,12752183449),(1425,6510043165),(1433,53332421550153),(1443,1958111),(1457,127005875314841),(1490,1085497817156591772),(1506,483373),(1518,104465886994595),(1527,8892344074404200194208),(1531,959378883769442473),(1534,7583785007),(1544,106663500832919),(1569,7248502869),(1573,132506923622601),(1589,7583998029),(1595,794701),(1600,7584047189),(1601,7584202797),(1603,1958079),(1604,6577430605),(1609,1482859),(1616,123709890928812),(1617,819742003801809045),(1619,1067474619869798548),(1625,8301940156211544694937),(1631,864791195288543289),(1644,1040440927007817886),(1648,1040440928283123895),(1649,113262651236535),(1653,132506654793897),(1657,127007083389097),(1662,106115020202153),(1667,8892371081156141301896),(1677,77380144655277889911382176),(1678,905332939461943454),(1680,131956831862838),(1683,112163139526820),(1689,131956831895610),(1695,8892402623947866644649),(1698,8855256894083771007033),(1702,16108044348),(1705,5704736797),(1710,16108044380),(1711,113812272791734),(1715,1053968770869657662),(1723,106115154436265),(1737,7822239208911122407465),(1742,8892344059559786389657),(1749,127558852813001),(1758,131957100691518),(1766,105565600006207),(1770,8633760840166997958697),(1777,8892344059559652171936),(1784,6912696367),(1790,1053968770869878868),(1791,1053968770064572488),(1792,878301993499820183),(1795,59380809244745),(1808,102816619552937),(1817,131956831617048),(1821,1053952271215927332),(1822,1044962120968954014),(1848,131955623166036),(1850,864783497633407033),(1860,954873082366435352),(1867,123709353795741),(1868,123709823778975),(1871,127558852812995),(1873,131956832010312),(1874,113812339941562),(1886,130857454854339),(1889,873787398487719957),(1892,819743653069250709),(1893,1080980471284457530),(1904,8892344065607301841077),(1906,72846303896837706816471203),(1918,6107603017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2473701 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1b2c6b389d31bfd 0xa644d88a6306e2 0x1b5406d86c1069a 0x3a601882c501e2) (w 0x149c44e809d1199 0x3d64c386bf1886 0xc416280f101d2 0x17342b840e9801e)) (q (w 0x264427541018002 0x14e416f89b9136e 0x22083c55b0daa 0x248c6ff40098daa) (w 0x4cc0e58a631bfa 0x1b2c40f82a9005a 0x68c1b88d5f0726 0x14741a685911362))) (q (q (w 0xb1436a86bf0d82 0x400780510e02 0x41c0048051011a 0x3a4007855b0202) (w 0x12f44978bee8013 0x4040c7839306d6 0x40d58d9d0ae2 0x68c04d8bf6811b)) (q (w 0x39c0168d5f103e 0xb1436a8e9701de 0x2122016c001011a 0x26e204dc88b065a) (w 0x1b2c2a6837102c6 0x34fc0ca863f0d92 0x27444840e78daa 0xa4079832d0022)))) (q (q (q (w 0x148c073805b09be 0x234016809b0992 0x3c00380e90012 0x1a7464383a48013) (w 0x10ac04f82168023 0xe6c04180710632 0x164400882bd0586 0x1afc360851d069a)) (q (w 0x156c03385730daa 0x406c80db0576 0x3b841ec85ae8023 0x26dc2ea8ce317ba) (w 0x13c40786d51372 0x40448d1d00aa 0x111404a8a2e80b7 0x16c035846f06d6))) (q (q (w 0xc40448d1d101e 0x16e0008055009e 0x1a5415e86590105 0x3d430a812501e2) (w 0xc4008805b0576 0x3c36a80070ae6 0xeaa008c0010012 0x139415e83ad0256)) (q (w 0xec033c12d0206 0x4457780370356 0x3c36a80070012 0x22c00040098002) (w 0x324c14c88b4801f 0x29c44c40118002 0x244598011130e 0x1c007817e8013))))) (q (q (q (q (w 0x4609c8000801f 0x324c14c8dd510d1 0x1a6034800101be 0x122a035cceb05b6) (w 0x2262f08cf3058a 0x1ae003806b0011 0x22e056803f1195 0x100c2b08a1300f9)) (q (w 0xc404484850cba 0x1ac013c001004e 0x255407c406b8012 0xa947528a89020a) (w 0x1c2db8e75163e 0x25a035c06b0012 0x17844d0407d810e 0x3040158020810f))) (q (q (w 0x13fa010c00101ba 0x842008ebd168e 0x178406a80870bfa 0x8600082c50082) (w 0x21e00082051dc9 0x3fc05140218042 0x1f42f080210206 0x86004806b011a)) (q (w 0x1a6203ec5bd0011 0x60a044c65d0966 0x1592046c0011d7a 0x2342e784ff0a02) (w 0x35a04ac03d0bc2 0x173c60883dd0a02 0x2fdc044808d002a 0xf423382c50bc2)))) (q (q (q (w 0x3b0a01ec0950002 0x100466c89610312 0x2a3c27c84fb0aca 0xf404d89a1002a) (w 0x1f40288d070102 0x8400480870bc2 0x2bba010c00700d6 0x360008007001a)) (q (w 0x3405280df00f5 0x32c577811109b2 0x36003806b0042 0x3436a81ab00cd) (w 0x8457780370076 0x36000806b000e 0xf7c2ec853f00c1 0x56c5fb80010976))) (q (q (w 0x404384670b02 0x18619688888043 0x1c65f825902fd 0x1ee14784c080cf) (w 0x1a5416080e10c75 0x1ee2f0807b0d3a 0x37403d836d05fd 0x42f08ebd14ba)) (q (w 0x1c65f817f134e 0x3734004838f00ce 0x132033c06b001a 0x178465980fb047a) (w 0x44022404d8002 0x32fc0bf804d02ea 0x1ac0048067000e 0xfc0314009801a)))))) (q (q (q (q (q (w 0x246998975130e 0x34841968e32801b 0x18fc6708316809b 0x2a4c4a583710d96) (w 0x5a033c00d00c7 0x32005c00b0532 0x2d4005400d888e 0x21401940178012)) (q (w 0x2c8c5e28a9d0aa2 0x27140688a790ffe 0x1da019c00918ee 0xcc14c828d065a) (w 0x1c0068017018a 0x104a006c067043a 0x141858051046e 0x2bc45fb806f0a86))) (q (q (w 0x4004800d00aa 0x3534299856e802f 0x3bf414c8d5d1b7a 0x2ac423b89871d46) (w 0x35dc041808f0ad2 0x340048d33002e 0x1c008804c802f 0xce00b800d0012)) (q (w 0xef40bc83150941 0x354c6f884870b2e 0xc77e8a4b06e6 0x189405c86c080cf) (w 0xc4748c6b07a6 0x19e4c38d5300ce 0x13455880411d46 0x240038d331a42)))) (q (q (q (w 0x5c006856b043a 0x1a00bc0010066 0x18c00b403381ca 0x12c67e8ca0809b) (w 0x11345fb404b8002 0xd543ff833704c2 0x18944c786c106ae 0x135400880331a8a)) (q (w 0x342b58009000e 0x3532008c001009a 0x2b46a9829900da 0x44400b87c111a2) (w 0x104004821d0226 0x241200bc0010022 0xae46a68d53003e 0xd419b82990836))) (q (q (w 0x13410e8113002e 0x400480410022 0xf4c0308e88802f 0x1b0429a85330172) (w 0x351404d8625131e 0x1914255401f8006 0x47c33986790eca 0xd543ff8bfd0762)) (q (w 0x101c36085350a66 0x351400f8625131e 0x4400b809b0066 0x874006856b009a) (w 0x2006c009000e 0xcd40764011900e 0xe3403440179c66 0x31c5778009002e))))) (q (q (q (q (w 0x2c00fc00d000e 0xcac033400b8012 0x1542628d211d46 0x240038d331562) (w 0x4005856b003e 0x13602a800a8067 0x100c0f08ae70025 0x400e82df0bd2)) (q (w 0x2b9c17c83a28027 0x400a8e3d053a 0x18fc482805c803b 0x4c00e84030ba2) (w 0x2c4097818d0206 0xcc00581ab1d3e 0xc0401d800709b2 0x24006804d006e))) (q (q (w 0x13d403f40138002 0x7600084850ac2 0x1945e2892d0091 0x5c00e80091d96) (w 0x1c005801315de 0x2e00f800d0012 0x2122006cd9310c1 0x291a009c861066a)) (q (w 0x2d8c00bc0090016 0xa62007c00b001e 0x1894007804500a6 0x2445b801704b2) (w 0x124404c400f8016 0x2a4c4a58cf31d4a 0x3c0bf8009148e 0x291a007c0070016)))) (q (q (q (w 0x32fc73a80090336 0x4003800b001e 0x137c01480ac800f 0x2e1ed80068013) (w 0x2c045892d0f59 0xe9c1c184e4801f 0x3c0d586d51a36 0x1c210835f0222)) (q (w 0x1adc003400f8002 0xd941358e3a802f 0x35343ff85350a66 0xce400b815b0a22) (w 0x10400384210456 0x760008003001e 0x37200fcc8101ed 0x641ed82ff0036))) (q (q (w 0xe940cf80cd0696 0xd7c1bf836701fa 0xd94360401b8002 0x15f43128c770a62) (w 0x22ec4658e7111a2 0x1c19c87ad10c2 0x7c00540338006 0xe5c00d80370066)) (q (w 0x7400384210222 0x1f0200dc001001e 0x34067401f806a 0x320400187ad10c2) (w 0x6c367800b01ee 0x7400384210222 0x22006c001001e 0x2da004c8ad0992))))))) (q (q (q (q (q (q (w 0x1c19c87ff1912 0xc2cc86bf02b2 0x1bfc00680c8801f 0x22d200dc00b000e) (w 0x34c48f400f801e 0x34c0888009001a 0x2600d800b001a 0x2006c1df0001)) (q (w 0xbfc000401b86be 0xce1828000803b 0x201ac2fd0001 0x1f64000403781d6) (w 0x10657880008077 0x2022c3670001 0x349c000404993ae 0x14e6498000809b))) (q (q (w 0x202ac00306c9 0x1a3c000405d994e 0x18e233800080c3 0x2032ce970001) (w 0x1d4000406781c6 0x1ae2bf800080d3 0x202cc0590001 0x60c000406d8826)) (q (w 0x600c800080df 0x33a00cc00300bd 0x17e43080038006 0x9bc014845d0155) (w 0x1c19c86c309be 0x148c35f84c90a46 0x22b429183da8053 0xe203ac0070a22)))) (q (q (q (w 0xe605480430daa 0xe2021c03f10c9 0x149405e40398122 0xce436089870a22) (w 0x5c531815b000e 0x1c4412d40778016 0x2240c0811b0daa 0x15c03082c500c6)) (q (w 0x6c00485e100d6 0xa0c02a4061800e 0x149402188e100c7 0x14440ac83db0bb2) (w 0x1c19c86c10ffe 0x1dc00b806102b6 0x21a42a388c28087 0x13bc17680c310a2))) (q (q (w 0x1afc68d851d0326 0x24054825f002a 0x1840ad80070036 0x10c03b80250daa) (w 0xa41ed4043802e 0x1ee00380618456 0x1494467806310c1 0x56403d800b0052)) (q (w 0x56c28886c10ffe 0x1c19c8043002e 0x5c0ad83750053 0xdc00240438016) (w 0x8141a680330a2e 0x147401786c1001a 0x162a002c0070d7e 0x175465086830d0a))))) (q (q (q (q (w 0x29744e381dd046a 0x19403780ef040a 0x1402885e11d3e 0x56c03b80090086) (w 0x18c45a4005802e 0x2c292800d90ba 0x1afc3ff86c102b2 0xa40038339000a)) (q (w 0x5c03a801702b6 0x6445b40058052 0x66004817f110e 0xdc400a840302ad) (w 0x252c5498e21015e 0x1b2014c077000e 0xf7420083c508ca 0x1ac02b801d00ce))) (q (q (w 0x16ec00c401d8036 0x1400f84d500ee 0x1dc0038029003a 0x405f4019843a) (w 0x25f405781bb0696 0x6c022803506fe 0x149400f800c803b 0xce435f8d4d0a4e)) (q (w 0x5c0ad8005000e 0x238a006c0190016 0x2001c8650006 0x3a6403680150546) (w 0x46c180823100e2 0x97c11184eb00ca 0x7c02a825d0006 0x147429385210a4a)))) (q (q (q (w 0x7457786bf1a9a 0x240038339001a 0x56c26a800500ee 0xe00c800b002e) (w 0x3532003c00700c2 0x5c003815b001e 0x17c4684007800a 0x144400585230026)) (q (w 0xc00f8007002e 0x1b2001c009000a 0x1603580570a86 0xfb2003c0030815) (w 0x26001829900a6 0xc003803f082d 0xc4016400b8012 0x342e5841c801b))) (q (q (w 0xc41e7807306e6 0x16419182470626 0x592006c0030016 0x3c408b8d770ad2) (w 0xc16283810daa 0x13242cb85a6801f 0x285c1c440138006 0x4a00bc0030702)) (q (w 0xc4c0018381001e 0xc004800d0016 0x148c02d8016801f 0x169c00183810992) (w 0x132400583130b2e 0x3c004800d0702 0x2e94024400d8006 0x1b540ca89a51372)))))) (q (q (q (q (q (w 0xc119400f8ac2 0x46c002800f0027 0x11244d8843d0352 0x1b5418986b71bc6) (w 0xfb2002c0030036 0x107401c80310b8a 0x3400280030626 0x16c2e2400f8016)) (q (w 0xc4c20e86b707da 0x10f400940178006 0x3400280170d6e 0x2400783130016) (w 0x1600183f30006 0x2e001801107e5 0x144040803d1a0d 0x178420b80870042))) (q (q (w 0x2c1f98003000a 0x6ec026400d8006 0x1ab422183dd0c26 0x19c05d8501047a) (w 0x19742018a130076 0x340028041090a 0x258c5608084801b 0x2f14591800706e6)) (q (w 0x91c14c83ed18ee 0xf3c2ff8003079e 0xc20b8247001a 0x12006c00307e6) (w 0x163a007c00d004e 0x14e424184ef1d92 0x8f408a40138ab6 0x14040328005004a)))) (q (q (q (w 0x3436a800b0026 0x3600183f3001e 0x105c35b843d0165 0x13ea007c003001a) (w 0x2009c4011c02 0x194009806f04a2 0x97c054811b002a 0x94006800b004e)) (q (w 0xc1f9800f000a 0x14ac02380048003 0xc0008381082e 0x2e001800103ce) (w 0xa641f6843d1c0d 0x1e41c480010702 0x2e001800b000a 0x105c5998c4b0711))) (q (q (w 0x41c0800b000a 0x2a006c003087a 0x422083810f46 0x185400686d50046) (w 0xc002843d0cae 0x2c000802a801b 0x110453e400d801a 0x148c002800d00f2)) (q (w 0xc00083810016 0xe62000c00307e6 0x10ca002c0010006 0x12005c0030002) (w 0x36ac223400d8c4a 0x12007c00b0bce 0x12c20b40138c42 0xa641f9800f0026))))) (q (q (q (w 0x3e00580010006 0x340078c430701 0x2a006c0030532 0x174091400f8212) (w 0x13c11180691946 0x240c49980110ac6 0x4c20b800b001a 0xfcc0018299001e)) (q (w 0xca44a6400f8006 0x2841e780c70646 0x340078247083a 0xfcc00180010016) (w 0x310c14c400d8006 0xc00683810c4a 0xfb2006c6b7000a 0xe22007c00d0006))) (q (q (w 0x105c21d8903158e 0x14284838d090a 0x3400580030002 0x1404008c00307e6) (w 0x24c00e4013801a 0xfcc00980110016 0xc00784890006 0x320c02a400b800a)) (q (w 0x276c6a685270a4a 0x1400580090a12 0x3c0068001000e 0x6) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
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
  intro h32 h44 h50 h52 h58 h59 h61 h62 h63 h64 h92 h107 h108 h114 h125 h126 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u63 Z3211 63)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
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
  have good : Claims4 f s2473701 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3973,(R u1 Z6 1),(R u1 Z6 1)⟩,Z925,(R u107 Z1786 107),Z2706⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z4059,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1103 70),(R u7 Z1974 7),Z2891⟩,⟨Z506,(R (R (R Z1319 u89 89) u92 92) u122 122),Z2276,Z3385⟩,⟨(R u71 Z720 71),Z1562,Z2470,Z3854⟩⟩,⟨⟨⟨Z35,Z3993,Z35,Z35⟩,(R (R Z973 u52 52) u148 148),Z1837,(R u62 Z2761 62)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4082,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1150 71),Z2019,(R u57 Z2926 57)⟩,⟨Z558,(R (R Z1374 u89 89) u123 123),(R u62 Z2332 62),Z3472⟩,⟨Z772,Z1629,(R u57 Z2502 57),Z3911⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4017,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1025 u5 5),Z1884,(R u63 Z2808 63)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4107,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1202,Z2059,(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨Z619,(R (R Z1450 u61 61) u157 157),Z2362,Z3599⟩,⟨(R Z814 u145 145),(R u65 Z1673 65),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3931⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4037,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1065 6),(R u70 Z1935 70),Z2844⟩,⟨⟨Z453,Z4142,Z453,Z453⟩,Z1271,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3318⟩,⟨(R u70 Z673 70),Z1509,(R u107 Z2413 107),Z3670⟩,⟨Z876,(R Z1742 u114 114),Z2680,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3981,(R u1 Z17 1),(R u1 Z17 1)⟩,Z931,Z1800,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u71 Z308 71),Z4065,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1118 7),(R u71 Z1988 71),Z2897⟩,⟨(R u107 Z513 107),Z1327,Z2289,Z3413⟩,⟨(R u71 Z727 71),Z1571,Z2477,Z3897⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3999,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z981,(R Z1847 u108 108),(R u50 Z2766 50)⟩,⟨⟨(R u1 Z370 1),Z4087,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1156 71),Z2028,Z3052⟩,⟨(R (R Z576 u92 92) u108 108),Z1383,Z2340,Z3500⟩,⟨Z781,Z1637,(R u50 Z2547 50),Z3915⟩⟩,⟨⟨⟨Z163,Z4021,Z163,Z163⟩,Z1032,(R Z1902 u69 69),(R u63 Z2817 63)⟩,⟨⟨Z428,Z4114,Z428,Z428⟩,Z1215,(R u57 Z2070 57),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z633,(R (R Z1454 u61 61) u157 157),(R Z2380 u126 126),Z3610⟩,⟨(R (R Z840 u89 89) u113 113),Z1695,Z2626,Z3939⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4043,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1073 6),(R u70 Z1944 70),(R Z2856 u127 127)⟩,⟨⟨Z463,Z4154,Z463,Z463⟩,Z1277,Z2161,Z3328⟩,⟨(R u70 Z679 70),Z1518,(R Z2432 u127 127),Z3696⟩,⟨(R Z897 u114 114),Z1746,Z2690,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3985,(R u65 Z23 65),(R u65 Z23 65)⟩,Z939,(R (R Z1821 u44 44) u164 164),Z2742⟩,⟨⟨(R u71 Z313 71),Z4071,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1127 7),(R u71 Z1997 71),Z2903⟩,⟨Z527,(R (R Z1346 u59 59) u155 155),(R (R Z2301 u61 61) u173 173),Z3425⟩,⟨Z735,(R Z1584 u127 127),Z2485,Z3903⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4005,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z998 u92 92),(R Z1851 u108 108),(R u62 (R u50 Z2771 50) 62)⟩,⟨⟨(R u1 Z379 1),(R Z4094 u32 32),(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1184 u32 32),Z2038,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩,⟨Z590,Z1390,(R u62 Z2345 62),Z3519⟩,⟨Z789,(R u1 Z1644 1),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3921⟩⟩,⟨⟨⟨Z189,Z4027,Z189,Z189⟩,Z1041,(R u6 Z1914 6),(R u63 Z2823 63)⟩,⟨⟨Z437,Z4119,Z437,Z437⟩,(R u57 Z1226 57),(R u57 Z2083 57),Z3308⟩,⟨(R u6 Z647 6),Z1487,(R u63 Z2390 63),Z3635⟩,⟨(R u50 Z854 50),(R u50 Z1705 50),(R (R Z2641 u113 113) u123 123),Z3944⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4049,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1086 70),(R u70 Z1950 70),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z474,Z4162,Z474,Z474⟩,(R (R Z1291 u58 58) u154 154),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3372⟩,⟨(R u7 Z697 7),Z1534,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3743⟩,⟨Z903,(R Z1772 u43 43),(R Z2694 u114 114),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3989 u32 32),(R u65 Z31 65),(R u65 Z31 65)⟩,Z948,(R (R (R Z1825 u44 44) u52 52) u164 164),(R u62 Z2755 62)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4077 u32 32),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1142 71),(R u71 Z2003 71),Z2908⟩,⟨(R (R Z552 u44 44) u140 140),(R (R (R Z1370 u89 89) u92 92) u123 123),(R u125 Z2318 125),Z3445⟩,⟨(R Z760 u32 32),Z1617,(R u57 (R u50 Z2493 50) 57),Z3907⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4009,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1002 u92 92),Z1879,(R (R Z2801 u114 114) u126 126)⟩,⟨⟨(R Z391 u137 137),(R Z4099 u32 32),(R Z391 u137 137),(R Z391 u137 137)⟩,Z1194,Z2048,(R u125 (R u121 Z3150 121) 125)⟩,⟨(R Z602 u5 5),Z1428,Z2356,Z3546⟩,⟨(R u1 Z800 1),(R u1 Z1655 1),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3927⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4033,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1051 u69 69),(R u6 Z1921 6),Z2835⟩,⟨⟨Z446,Z4135,Z446,Z446⟩,(R u57 Z1234 57),Z2124,(R (R Z3312 u126 126) u127 127)⟩,⟨(R u6 Z653 6),(R u62 Z1499 62),(R Z2404 u43 43),Z3647⟩,⟨(R u50 Z863 50),Z1720,(R Z2645 u123 123),Z3948⟩⟩,⟨⟨⟨(R u7 Z292 7),Z4054,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u70 Z1097 70),(R u7 Z1965 7),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R Z500 u43 43),Z1312,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z3378⟩,⟨(R u7 Z704 7),(R u63 Z1552 63),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3820⟩,⟨Z916,(R u107 Z1777 107),(R Z2699 u114 114),Z3969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3974,(R u1 Z9 1),(R u1 Z9 1)⟩,Z926,(R u107 Z1789 107),Z2707⟩,⟨⟨(R u71 Z301 71),Z4060,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1105,(R u7 Z1976 7),Z2894⟩,⟨(R u107 Z507 107),(R (R Z1320 u89 89) u122 122),Z2278,Z3386⟩,⟨(R u71 Z721 71),Z1563,Z2471,Z3866⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3994,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R (R Z975 u52 52) u148 148),Z1841,(R u62 Z2762 62)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4084,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1152 71),Z2022,(R u57 Z2927 57)⟩,⟨Z564,Z1377,(R u62 Z2335 62),Z3488⟩,⟨Z775,(R Z1634 u92 92),(R u57 Z2503 57),Z3912⟩⟩,⟨⟨⟨Z141,Z4018,Z141,Z141⟩,(R Z1027 u5 5),Z1890,(R u63 Z2811 63)⟩,⟨⟨Z421,Z4108,Z421,Z421⟩,Z1204,Z2060,(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨Z622,(R (R Z1451 u61 61) u157 157),Z2366,Z3602⟩,⟨(R u65 Z821 65),(R u65 Z1679 65),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3932⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4039,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1067 6),(R u70 Z1938 70),Z2845⟩,⟨⟨Z457,Z4143,Z457,Z457⟩,Z1272,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3319⟩,⟨(R u70 Z674 70),Z1510,(R u107 Z2415 107),Z3689⟩,⟨Z882,(R Z1743 u114 114),Z2681,(R Z3953 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3982,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z933,Z1806,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u71 Z309 71),Z4066,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1120 7),(R u71 Z1991 71),Z2898⟩,⟨(R u107 Z516 107),Z1339,(R (R Z2297 u61 61) u173 173),Z3415⟩,⟨(R u71 Z729 71),Z1572,(R Z2482 u108 108),Z3899⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4000,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z983,Z1848,(R u62 Z2767 62)⟩,⟨⟨(R u1 Z373 1),(R Z4090 u32 32),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1158,Z2033,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨(R (R Z577 u92 92) u108 108),Z1384,(R u62 Z2341 62),Z3501⟩,⟨Z784,(R Z1638 u92 92),(R u50 Z2548 50),Z3916⟩⟩,⟨⟨⟨Z164,Z4023,Z164,Z164⟩,Z1034,(R Z1903 u69 69),Z2819⟩,⟨⟨Z431,Z4115,Z431,Z431⟩,(R u57 Z1220 57),(R u57 Z2072 57),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R u6 Z641 6),(R Z1475 u89 89),(R Z2381 u126 126),Z3613⟩,⟨Z845,(R u50 Z1696 50),Z2627,Z3940⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4044,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1074 6),(R u70 Z1946 70),(R Z2858 u127 127)⟩,⟨⟨Z466,Z4155,Z466,Z466⟩,Z1280,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3351⟩,⟨Z686,Z1519,Z2435,Z3697⟩,⟨Z898,Z1749,Z2691,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3986,(R u65 Z25 65),(R u65 Z25 65)⟩,Z942,(R (R Z1822 u52 52) u164 164),(R Z2749 u113 113)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4072,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1129 7),(R u71 Z1999 71),Z2904⟩,⟨Z528,(R (R Z1347 u59 59) u155 155),(R (R Z2302 u61 61) u173 173),Z3427⟩,⟨Z739,(R Z1586 u127 127),(R Z2486 u108 108),Z3904⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4006,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z999 u92 92),Z1852,Z2782⟩,⟨⟨(R u1 Z382 1),(R Z4096 u32 32),(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1187 u32 32),Z2040,(R (R (R Z3103 u92 92) u108 108) u123 123)⟩,⟨Z596,Z1391,(R u62 Z2346 62),Z3521⟩,⟨Z792,(R u1 Z1647 1),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3922⟩⟩,⟨⟨⟨Z190,Z4028,Z190,Z190⟩,Z1043,(R u6 Z1915 6),(R u63 Z2824 63)⟩,⟨⟨Z440,Z4120,Z440,Z440⟩,(R u57 Z1229 57),(R Z2086 u43 43),Z3309⟩,⟨(R u6 Z648 6),(R u62 Z1488 62),(R u63 Z2392 63),Z3641⟩,⟨Z856,(R u50 Z1707 50),(R (R Z2642 u113 113) u123 123),Z3945⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4050 u32 32),(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1089 70),(R u70 Z1951 70),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z477,(R (R Z1292 u58 58) u154 154),(R (R Z2168 u105 105) u122 122),Z3373⟩,⟨(R u7 Z700 7),(R u63 Z1547 63),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3746⟩,⟨Z905,Z1773,(R Z2695 u114 114),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3990 u32 32),(R u65 Z32 65),(R u65 Z32 65)⟩,Z950,Z1828,(R u62 (R u50 Z2758 50) 62)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4078,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1144 71),(R u71 Z2004 71),Z2909⟩,⟨(R (R Z553 u44 44) u140 140),(R (R (R Z1371 u89 89) u92 92) u123 123),(R Z2324 u105 105),Z3446⟩,⟨(R Z763 u32 32),Z1621,(R u57 (R u50 Z2496 50) 57),Z3908⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4010,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1003 u92 92),Z1880,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R u65 Z396 65),Z4102,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1196,Z2049,(R (R (R u125 Z3155 125) u126 126) u127 127)⟩,⟨(R Z604 u5 5),Z1430,Z2357,Z3550⟩,⟨(R u1 Z804 1),(R u1 Z1658 1),Z2594,Z3928⟩⟩,⟨⟨⟨(R u6 Z258 6),Z4034,(R u6 Z258 6),(R u6 Z258 6)⟩,(R Z1053 u69 69),(R u6 Z1923 6),Z2836⟩,⟨⟨Z447,Z4136,Z447,Z447⟩,(R u57 Z1235 57),Z2126,(R (R Z3313 u126 126) u127 127)⟩,⟨(R u70 Z661 70),(R u62 Z1500 62),(R u107 Z2409 107),Z3661⟩,⟨Z866,Z1721,(R (R Z2646 u113 113) u123 123),Z3949⟩⟩,⟨⟨⟨(R u7 Z294 7),Z4055,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u70 Z1099 70),(R u7 Z1967 7),Z2887⟩,⟨Z501,(R (R Z1316 u89 89) u92 92),(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z3380⟩,⟨(R u7 Z706 7),(R u63 Z1553 63),Z2463,Z3823⟩,⟨Z919,Z1778,Z2700,Z3970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3979,(R u1 Z10 1),(R u1 Z10 1)⟩,Z928,Z1795,Z2713⟩,⟨⟨(R u71 Z302 71),Z4063,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1110,(R u7 Z1977 7),Z2895⟩,⟨(R u107 Z510 107),(R (R Z1321 u92 92) u122 122),Z2280,Z3388⟩,⟨(R u71 Z723 71),Z1565,Z2475,Z3868⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3997,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R Z976 u52 52) u148 148),Z1844,(R u62 (R u50 Z2764 50) 62)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4085,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1153 71),Z2023,(R u57 Z2928 57)⟩,⟨(R Z574 u92 92),Z1378,(R u62 Z2337 62),Z3489⟩,⟨Z777,(R Z1635 u92 92),(R u57 Z2505 57),(R Z3913 u32 32)⟩⟩,⟨⟨⟨Z161,(R Z4019 u32 32),Z161,Z161⟩,(R Z1028 u5 5),(R Z1900 u69 69),(R u63 Z2814 63)⟩,⟨⟨Z424,Z4109,Z424,Z424⟩,Z1207,Z2061,(R (R u62 (R (R Z3183 u58 58) u61 61) 62) u190 190)⟩,⟨(R Z627 u69 69),(R (R Z1452 u61 61) u157 157),Z2368,Z3606⟩,⟨(R u65 Z824 65),(R (R Z1687 u105 105) u113 113),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3933⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4040,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1069 6),(R u70 Z1940 70),(R Z2853 u127 127)⟩,⟨⟨Z459,Z4144,Z459,Z459⟩,Z1274,(R (R Z2142 u58 58) u170 170),Z3320⟩,⟨(R u70 Z676 70),Z1512,(R u107 Z2419 107),Z3690⟩,⟨(R Z894 u114 114),(R Z1744 u114 114),Z2682,(R Z3954 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3983,(R u65 Z21 65),(R u65 Z21 65)⟩,Z935,Z1812,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u71 Z311 71),Z4068,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1124 7),(R u71 Z1993 71),Z2899⟩,⟨(R u107 Z519 107),(R (R Z1344 u59 59) u155 155),(R (R Z2299 u61 61) u173 173),Z3417⟩,⟨(R u71 Z730 71),(R Z1582 u127 127),(R Z2483 u108 108),Z3900⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4003,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z990,(R Z1849 u108 108),(R u62 Z2768 62)⟩,⟨⟨(R u1 Z376 1),(R Z4091 u32 32),(R u1 Z376 1),(R u1 Z376 1)⟩,Z1163,Z2034,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨(R (R Z578 u92 92) u108 108),Z1385,Z2342,Z3505⟩,⟨Z786,(R Z1639 u92 92),(R u50 Z2551 50),Z3917⟩⟩,⟨⟨⟨Z187,Z4024,Z187,Z187⟩,Z1035,Z1905,(R u63 Z2820 63)⟩,⟨⟨Z433,Z4117,Z433,Z433⟩,(R u57 Z1223 57),(R u57 Z2074 57),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R u6 Z642 6),Z1481,Z2382,Z3632⟩,⟨Z847,(R u50 Z1701 50),Z2630,Z3942⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4045,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1076 6),(R u70 Z1947 70),Z2859⟩,⟨⟨Z468,Z4158,Z468,Z468⟩,Z1281,(R (R Z2165 u105 105) u108 108),Z3352⟩,⟨(R u7 Z694 7),(R Z1531 u126 126),Z2437,Z3701⟩,⟨Z900,Z1752,Z2692,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3987,(R u65 Z26 65),(R u65 Z26 65)⟩,Z945,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2753⟩,⟨⟨Z315,Z4073,Z315,Z315⟩,(R u7 Z1130 7),(R u71 Z2000 71),Z2906⟩,⟨(R (R Z550 u44 44) u140 140),(R (R Z1348 u59 59) u155 155),(R u125 Z2305 125),Z3441⟩,⟨Z746,Z1615,(R Z2487 u108 108),Z3905⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4007,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1000,(R Z1874 u5 5),Z2783⟩,⟨⟨(R u1 Z383 1),(R Z4097 u32 32),(R u1 Z383 1),(R u1 Z383 1)⟩,(R Z1189 u32 32),Z2043,(R u125 (R u121 Z3148 121) 125)⟩,⟨Z599,Z1395,(R u62 Z2348 62),Z3524⟩,⟨(R u1 Z795 1),(R u1 Z1649 1),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3923⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4029,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1045,(R u6 Z1918 6),Z2829⟩,⟨⟨Z442,Z4132,Z442,Z442⟩,(R u57 Z1231 57),Z2117,Z3310⟩,⟨(R u6 Z650 6),(R u62 Z1490 62),(R u63 Z2396 63),Z3642⟩,⟨(R u50 Z858 50),(R u50 Z1710 50),(R Z2643 u113 113),Z3946⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4051,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1091 70),Z1952,(R (R Z2883 u64 64) u184 184)⟩,⟨Z480,(R (R Z1293 u58 58) u154 154),(R u107 Z2214 107),Z3375⟩,⟨(R u7 Z701 7),(R u63 Z1549 63),(R (R Z2459 u64 64) u176 176),Z3756⟩,⟨Z907,(R u107 Z1774 107),(R Z2696 u114 114),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3991,(R u65 Z33 65),(R u65 Z33 65)⟩,Z951,Z1832,(R u50 Z2759 50)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4079,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1146 71),Z2005,Z2910⟩,⟨Z554,(R (R (R Z1372 u89 89) u92 92) u123 123),Z2329,Z3469⟩,⟨Z768,Z1622,(R u57 (R u50 Z2497 50) 57),Z3909⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4015,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1004,Z1881,(R (R Z2805 u114 114) u126 126)⟩,⟨⟨(R u65 Z399 65),Z4104,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1198,Z2051,(R u62 Z3178 62)⟩,⟨Z607,Z1431,Z2359,Z3585⟩,⟨(R u1 Z806 1),(R u1 Z1659 1),Z2607,Z3929⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z4035 u32 32),(R u6 Z262 6),(R u6 Z262 6)⟩,Z1057,(R u6 Z1924 6),Z2838⟩,⟨⟨Z450,Z4137,Z450,Z450⟩,Z1269,Z2135,(R (R Z3314 u126 126) u127 127)⟩,⟨(R u70 Z664 70),(R Z1502 u32 32),Z2410,Z3663⟩,⟨Z872,Z1724,Z2678,Z3950⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4057,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1100 70),(R u7 Z1968 7),Z2888⟩,⟨Z503,(R (R (R Z1317 u89 89) u92 92) u122 122),(R (R (R u107 Z2221 107) u108 108) u123 123),Z3382⟩,⟨(R u71 Z714 71),(R Z1555 u32 32),Z2464,Z3824⟩,⟨Z921,(R u107 Z1780 107),Z2703,Z3971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3980,(R u1 Z15 1),(R u1 Z15 1)⟩,Z929,Z1799,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u71 Z303 71),(R Z4064 u32 32),(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1116 7),(R u7 Z1978 7),Z2896⟩,⟨Z512,Z1322,Z2283,Z3390⟩,⟨(R u71 Z726 71),Z1566,Z2476,Z3895⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3998,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R (R Z977 u52 52) u148 148),(R Z1846 u108 108),(R u50 Z2765 50)⟩,⟨⟨Z368,Z4086,Z368,Z368⟩,(R u71 Z1155 71),Z2025,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R Z575 u108 108),Z1379,(R u62 Z2339 62),Z3491⟩,⟨Z778,(R Z1636 u92 92),(R u57 Z2506 57),(R Z3914 u32 32)⟩⟩,⟨⟨⟨Z162,Z4020,Z162,Z162⟩,Z1031,(R Z1901 u69 69),(R u63 Z2815 63)⟩,⟨⟨Z425,Z4110,Z425,Z425⟩,Z1212,Z2063,(R u63 Z3231 63)⟩,⟨(R Z628 u69 69),(R (R Z1453 u61 61) u157 157),(R Z2379 u126 126),Z3608⟩,⟨(R u65 Z830 65),Z1693,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3934⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4042,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1071 6),(R u70 Z1941 70),(R Z2854 u127 127)⟩,⟨⟨Z460,Z4153,Z460,Z460⟩,Z1275,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3321⟩,⟨(R u70 Z677 70),Z1513,(R u107 Z2421 107),Z3691⟩,⟨(R Z896 u114 114),(R Z1745 u114 114),Z2683,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3984,(R u65 Z22 65),(R u65 Z22 65)⟩,Z937,(R (R (R Z1820 u44 44) u52 52) u164 164),(R u125 Z2735 125)⟩,⟨⟨(R u71 Z312 71),Z4069,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1126 7),(R u71 Z1994 71),Z2902⟩,⟨Z521,(R (R Z1345 u59 59) u155 155),(R (R Z2300 u61 61) u173 173),Z3424⟩,⟨(R u71 Z732 71),(R Z1583 u127 127),(R Z2484 u108 108),Z3901⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4004,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z996,(R Z1850 u108 108),(R u62 (R u50 Z2770 50) 62)⟩,⟨⟨(R u1 Z377 1),(R Z4093 u32 32),(R u1 Z377 1),(R u1 Z377 1)⟩,Z1176,Z2035,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩,⟨(R (R Z579 u92 92) u108 108),Z1389,(R u62 Z2343 62),Z3517⟩,⟨Z787,Z1640,(R u50 Z2560 50),Z3918⟩⟩,⟨⟨⟨Z188,Z4026,Z188,Z188⟩,Z1037,(R u6 Z1912 6),(R u63 Z2821 63)⟩,⟨⟨Z434,Z4118,Z434,Z434⟩,(R u57 Z1225 57),(R u57 Z2081 57),Z3307⟩,⟨(R u6 Z644 6),Z1486,(R u63 Z2385 63),Z3633⟩,⟨(R u50 Z849 50),Z1704,Z2639,Z3943⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4048,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1077 6),(R u70 Z1949 70),Z2863⟩,⟨⟨Z469,Z4159,Z469,Z469⟩,Z1286,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3353⟩,⟨(R u7 Z695 7),(R Z1532 u126 126),Z2439,Z3703⟩,⟨Z902,(R Z1768 u43 43),Z2693,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3988,(R u65 Z27 65),(R u65 Z27 65)⟩,Z947,(R (R (R Z1824 u44 44) u52 52) u164 164),(R u50 Z2754 50)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4074,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1139 71),(R u71 Z2002 71),Z2907⟩,⟨(R (R Z551 u44 44) u140 140),Z1365,(R u125 Z2316 125),Z3443⟩,⟨Z752,Z1616,(R u57 (R u50 Z2490 50) 57),Z3906⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4008,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1001 u92 92),(R Z1875 u5 5),(R (R Z2800 u114 114) u126 126)⟩,⟨⟨(R u1 Z386 1),(R Z4098 u32 32),(R u1 Z386 1),(R u1 Z386 1)⟩,Z1191,Z2045,(R u125 (R u121 Z3149 121) 125)⟩,⟨(R Z601 u5 5),(R Z1400 u32 32),Z2351,Z3545⟩,⟨(R u1 Z798 1),(R u1 Z1650 1),(R (R (R u50 Z2566 50) u58 58) u178 178),Z3924⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4032,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1048,(R u6 Z1920 6),Z2833⟩,⟨⟨Z443,Z4134,Z443,Z443⟩,(R u57 Z1232 57),Z2122,(R (R Z3311 u126 126) u127 127)⟩,⟨(R u6 Z651 6),(R u62 Z1491 62),(R u63 Z2398 63),Z3645⟩,⟨(R u50 Z860 50),Z1715,(R (R Z2644 u113 113) u123 123),Z3947⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4052,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1095 70),Z1958,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R Z496 u43 43),(R (R Z1294 u58 58) u154 154),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z3376⟩,⟨(R u7 Z703 7),(R u63 Z1550 63),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3757⟩,⟨Z913,Z1775,(R Z2697 u114 114),Z3968⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3992,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z963,Z1835,(R u50 Z2760 50)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4081,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1148 71),Z2011,Z2911⟩,⟨Z555,(R (R Z1373 u92 92) u123 123),Z2330,Z3470⟩,⟨Z771,Z1623,(R u57 Z2499 57),Z3910⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4016,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1019,Z1883,Z2806⟩,⟨⟨(R u65 Z405 65),Z4105,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1200,Z2054,(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨Z609,Z1433,Z2360,Z3598⟩,⟨(R u1 Z811 1),(R u65 Z1670 65),Z2613,Z3930⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4036,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1063 6),(R u6 Z1925 6),Z2839⟩,⟨⟨Z451,Z4141,Z451,Z451⟩,Z1270,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3317⟩,⟨(R u70 Z670 70),Z1508,Z2412,Z3668⟩,⟨Z873,Z1730,Z2679,Z3951⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4058,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1102 70),(R u7 Z1973 7),Z2890⟩,⟨(R u107 Z504 107),(R (R (R Z1318 u89 89) u92 92) u122 122),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3384⟩,⟨(R u71 Z717 71),Z1561,Z2469,Z3825⟩,⟨Z924,(R u107 Z1783 107),Z2704,Z3972⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
