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
private def s2440369 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15705047146) (lf 155653) (lf 155653)) (lf 128104447402149) (lf 7449731147) (lf 1794235)) (node (lf 9961593105864873607174) (lf 3557187619) (lf 1646745) (lf 3309873)) (node (lf 10671546515) (lf 4094124077) (lf 15101321425) (lf 14630821978)) (node (lf 53328528777241) (lf 112713432342723) (lf 7584194667) (lf 15704342545))) (node (node (node (lf 873787397950718084) (lf 123159932829786) (lf 873787397950718084) (lf 873787397950718084)) (lf 3020251173) (lf 62128917192783) (lf 141303889002688)) (node (lf 1187977) (lf 270246767524986916) (lf 423388948615282714) (lf 3342663)) (node (lf 50031738724379) (lf 4228341807) (lf 7315677221) (lf 11274616839)) (node (lf 11208532131) (lf 15503843527) (lf 131957302051020) (lf 131951596797976))) (node (node (lf 1237127) (lf 3288719399) (lf 5704933443) (lf 3162383)) (node (lf 84672462880915) (lf 279253416822489110) (lf 6241820701) (lf 3211631)) (node (lf 4093911069) (lf 106115691421873) (lf 130857454854342) (lf 15033171975)) (node (lf 774711505958748292) (lf 12175256455500821782594) (lf 132507192090831) (lf 109963242962996))) (node (node (lf 1286289) (lf 8781505959783715651750) (lf 14832803989) (lf 3277083)) (node (lf 117110136283283) (lf 66524279021593) (lf 15101321435) (lf 10201636888)) (node (lf 6375596059) (lf 6644342851) (lf 1117024664621465768) (lf 12214255633)) (node (lf 127005338443943) (lf 7315628109) (lf 132506789224625) (lf 131953610063926)))) (node (node (node (node (lf 286739) (lf 119860189937736) (lf 286739) (lf 286739)) (lf 8560081976655523119240) (lf 14027448523) (lf 884796)) (node (lf 1302663) (lf 3691405331) (lf 15101239449) (lf 3277117)) (node (lf 1253401) (lf 11658617006051033448476) (lf 17248821409) (lf 15436128358)) (node (lf 106113677910169) (lf 954873085387358340) (lf 7315742765) (lf 16643981329))) (node (node (node (lf 303109) (lf 136354072559706) (lf 303109) (lf 303109)) (lf 4094042157) (lf 62128917192777) (lf 3219847)) (node (lf 1204243) (lf 103366241058964) (lf 1810525) (lf 3178833)) (node (lf 10404368998033204142098) (lf 11732412989545260630046) (lf 7248560164) (lf 12214255623)) (node (lf 1351717) (lf 44535120453641) (lf 7584211051) (lf 102265856147496))) (node (node (lf 79790579942186610048679940) (lf 7449468971) (lf 12470404363979179180050) (lf 3293455)) (node (lf 46731190509587) (lf 12282282134) (lf 123709890977949) (lf 3252619)) (node (lf 6241624093) (lf 141300197744801) (lf 130857387475110) (lf 15704342535)) (node (lf 56627600613411) (lf 120410282221763) (lf 131407411994831) (lf 126455917625396))) (node (node (lf 1679493) (lf 11216124826914795126800) (lf 1826967) (lf 3178789)) (node (lf 117110136348821) (lf 34638710399003) (lf 14967070927) (lf 12080685108)) (node (lf 10805829787) (lf 13624713411) (lf 1925227) (lf 1572881)) (node (lf 127005875298467) (lf 14027432133) (lf 9445818464107209818288) (lf 116560715481146)))) (node (node (node (node (lf 1335429) (lf 131954818023496) (lf 1335429) (lf 1335429)) (lf 58827831894059) (lf 14966972619) (lf 901214)) (node (lf 1695903) (lf 33538930286643) (lf 16711950489) (lf 3350935)) (node (lf 252215324504653832) (lf 103916399665325) (lf 811075) (lf 16107217008)) (node (lf 123708011454617) (lf 56629748359235) (lf 7584194637) (lf 102264782405656))) (node (node (node (lf 1351813) (lf 136354475212896) (lf 1351813) (lf 1351813)) (lf 7315365933) (lf 132505178595533) (lf 3211529)) (node (lf 5570207763) (lf 103366241058964) (lf 6241869901) (lf 3162451)) (node (lf 120407194820755) (lf 106115691372719) (lf 1892455) (lf 1572871)) (node (lf 29140078370853) (lf 40136872591368) (lf 7449960551) (lf 123156577386536))) (node (node (lf 7379454313395251101828) (lf 11879702699) (lf 46734814781461) (lf 3277077)) (node (lf 46732801155093) (lf 31339772813337) (lf 1008927826794610844) (lf 1105925)) (node (lf 10805813397) (lf 1153027620231151776) (lf 136904835915977) (lf 16643981319)) (node (lf 56628540137507) (lf 1679437) (lf 1974385) (lf 102266795671606))) (node (node (lf 918828892453732484) (lf 132504104607919) (lf 1843413) (lf 3227943)) (node (lf 30238650343447) (lf 279256166205571098) (lf 53332690051153) (lf 12483338298)) (node (lf 10671579287) (lf 4899512387) (lf 61030076801067) (lf 14227767313)) (node (lf 8486322024707295297670) (lf 15906480325) (lf 811059) (lf 128655343566906)))) (node (node (node (node (lf 1597575) (lf 126458065109076) (lf 1597575) (lf 1597575)) (lf 129205167055019) (lf 16040845519) (lf 141303956250817)) (node (lf 139273) (lf 29140480991253) (lf 52233044189259) (lf 3342661)) (node (lf 10805780629) (lf 864795044787617948) (lf 6913024035) (lf 1187847)) (node (lf 2885984291) (lf 127007486189767) (lf 893005) (lf 119856968712216))) (node (node (node (lf 188423) (lf 131957099724906) (lf 188423) (lf 188423)) (lf 12684992677) (lf 132506252353741) (lf 3244301)) (node (lf 3025491222364862709779) (lf 279253966913945638) (lf 53332555767837) (lf 3277149)) (node (lf 1286173) (lf 864796144299327662) (lf 60480052543526) (lf 14227767303)) (node (lf 88253503491431971867082756) (lf 14027399365) (lf 7449927759) (lf 136350717116456))) (node (node (lf 237573) (lf 16040452267) (lf 46734747664404) (lf 3277079)) (node (lf 83418980840616371454885892) (lf 66524279136281) (lf 6510338079) (lf 1187845)) (node (lf 4228128799) (lf 1597507) (lf 136905372803241) (lf 11274616849)) (node (lf 88859811120685952352403462) (lf 6241787981) (lf 62129655382064) (lf 119858981978166))) (node (node (lf 253959) (lf 132504104607913) (lf 1843401) (lf 3244331)) (node (lf 10268893331) (lf 1548349) (lf 53332622934048) (lf 13422862408)) (node (lf 14966841503) (lf 5167980613) (lf 486447590205374506) (lf 15033171985)) (node (lf 252227970163589128) (lf 5436465223) (lf 17249018089) (lf 14228652116))))) (node (node (node (node (node (lf 286725) (lf 16107700336) (lf 286725) (lf 286725)) (lf 128104984289445) (lf 6375989319) (lf 15705260218)) (node (lf 1302673) (lf 3557187603) (lf 2039961) (lf 3277113)) (node (lf 12282159251) (lf 4094124061) (lf 15101321377) (lf 15033171973)) (node (lf 10625473221738958618640) (lf 117111747289283) (lf 7584194667) (lf 15704662122))) (node (node (node (lf 1089541) (lf 126458467762266) (lf 1089541) (lf 1089541)) (lf 4094009387) (lf 53331750395977) (lf 3162371)) (node (lf 1319057) (lf 270246767524986900) (lf 423388948615217178) (lf 3162443)) (node (lf 50031738740763) (lf 4228341791) (lf 6644342821) (lf 11275395112)) (node (lf 11476967587) (lf 1646665) (lf 131957302050988) (lf 136349643374616))) (node (node (lf 1368199) (lf 4228259887) (lf 5704933395) (lf 3211535)) (node (lf 1220629) (lf 105015642742935) (lf 105180088500219139439820828) (lf 3285391)) (node (lf 6241394717) (lf 141300197744829) (lf 130857454854310) (lf 15033491552)) (node (lf 810742502000967812) (lf 12175328513094859710530) (lf 132507192090799) (lf 116560312827956))) (node (node (lf 1679505) (lf 1450033) (lf 14295802005) (lf 3178785)) (node (lf 99516339658901) (lf 11511308765289750265880) (lf 123710025195727) (lf 11274616837)) (node (lf 4228112407) (lf 5570617411) (lf 1080992019110232232) (lf 12215001142)) (node (lf 127005875314855) (lf 14027432139) (lf 9445818464107210014928) (lf 136351656640566)))) (node (node (node (node (lf 548899) (lf 123158724870216) (lf 548899) (lf 548899)) (lf 1044928033423917192) (lf 14027448519) (lf 753724)) (node (lf 1433735) (lf 3959840803) (lf 14295834777) (lf 3162431)) (node (lf 18143619768341) (lf 106115557187765) (lf 9445746397716005126304) (lf 15704342533)) (node (lf 123708011454623) (lf 954875284410613892) (lf 7315742797) (lf 92369177608216))) (node (node (node (lf 565253) (lf 126458870415456) (lf 565253) (lf 565253)) (lf 7315267629) (lf 101553310987325458780586000) (lf 3227907)) (node (lf 1543675923) (lf 12617949348) (lf 53332555817045) (lf 3211601)) (node (lf 10404369013426501156891) (lf 106115691405495) (lf 6577225764) (lf 12214919222)) (node (lf 29139809902627) (lf 44535120437257) (lf 7584211047) (lf 12886278184))) (node (node (lf 79791760533807327459983364) (lf 4228243495) (lf 1744981) (lf 3326223)) (node (lf 46732801122323) (lf 104465886920854) (lf 123709890928845) (lf 3187075)) (node (lf 10805813403) (lf 141300197728417) (lf 136905372803303) (lf 15704580202)) (node (lf 30239724216359) (lf 129206375243971) (lf 131407411994799) (lf 128654940913716))) (node (node (lf 1417373) (lf 11216124826914660876304) (lf 1630359) (lf 3195173)) (node (lf 7822122132367603810436) (lf 33539064487979) (lf 14967070879) (lf 12214255621)) (node (lf 10805829783) (lf 111063963566275) (lf 61030211084363) (lf 1573009)) (node (lf 127005875364007) (lf 14832771277) (lf 9445818464106941382832) (lf 119859250413626)))) (node (node (node (node (lf 1597573) (lf 136352864600136) (lf 1597573) (lf 1597573)) (lf 10994520702001000833058) (lf 16040714443) (lf 901182)) (node (lf 1695919) (lf 31339638579221) (lf 16711753881) (lf 3178821)) (node (lf 252219172996694024) (lf 103916399665309) (lf 811043) (lf 16643981317)) (node (lf 8264866511433774596240) (lf 56630151028807) (lf 7584194605) (lf 12886147096))) (node (node (node (lf 1613957) (lf 128658296356966) (lf 1613957) (lf 1613957)) (lf 11879686315) (lf 132505178595529) (lf 3227913)) (node (lf 1812127763) (lf 103366241058964) (lf 6241869853) (lf 3227987)) (node (lf 120409073901723) (lf 106115691372703) (lf 61029808365607) (lf 1572999)) (node (lf 3020234789) (lf 43985364631560) (lf 61030076833839) (lf 126455112319016))) (node (node (lf 237585) (lf 11879702695) (lf 51132995510293) (lf 3162391)) (node (lf 46732801187861) (lf 66524279136309) (lf 1826911) (lf 1089543)) (node (lf 12684894365) (lf 9445602264933595480224) (lf 136904835915945) (lf 16644104312)) (node (lf 56628540203047) (lf 5167996997) (lf 62129789829200) (lf 12886392886))) (node (node (lf 253969) (lf 106114751766697) (lf 1745097) (lf 3309863)) (node (lf 10256524826167014998022) (lf 270248416591036442) (lf 53332690051105) (lf 1572869)) (node (lf 12819095707) (lf 46734412128323) (lf 495455339820105802) (lf 14228267092)) (node (lf 1384489) (lf 15906611405) (lf 679987) (lf 131953878499386)))) (node (node (node (node (lf 1335443) (lf 128657088397396) (lf 1335443) (lf 1335443)) (lf 837765199746654370) (lf 8781650092566125297862) (lf 141303956119745)) (node (lf 270353) (lf 33538930286629) (lf 52233044189211) (lf 3162439)) (node (lf 10805780617) (lf 851282596235411612) (lf 7181459523) (lf 1105937)) (node (lf 3422871587) (lf 15503794375) (lf 892973) (lf 123155503644696))) (node (node (node (lf 319495) (lf 136355146301546) (lf 319495) (lf 319495)) (lf 15906218149) (lf 132506252353737) (lf 3260685)) (node (lf 10134659219) (lf 279253966913945622) (lf 6510321741) (lf 3162463)) (node (lf 4093878299) (lf 864796144299327646) (lf 56631426072614) (lf 14228185172)) (node (lf 99517145063587) (lf 128107132035269) (lf 7449927727) (lf 100067638165556))) (node (node (lf 630813) (lf 12819226791) (lf 414377900465750036) (lf 3162395)) (node (lf 83418980840616371656237060) (lf 31339638497305) (lf 6376087631) (lf 1089553)) (node (lf 6375612447) (lf 4765294659) (lf 132506789159081) (lf 11275477032)) (node (lf 100616656707747) (lf 7315529805) (lf 132507191877809) (lf 123157516910646))) (node (node (lf 647175) (lf 8855234388183685070992) (lf 2040033) (lf 3309867)) (node (lf 100615985504407) (lf 33539064504365) (lf 436900847076114464) (lf 14227767301)) (node (lf 8191210140627843104918) (lf 5704851525) (lf 15906726059) (lf 15033573472)) (node (lf 252227970163572744) (lf 6376005711) (lf 17181909224) (lf 14631305306))))) (node (node (node (node (node (lf 155655) (lf 16644571256) (lf 155655) (lf 155655)) (lf 792726454291169416) (lf 7449731143) (lf 7315628093)) (node (lf 1433745) (lf 3959873587) (lf 15101239497) (lf 3178813)) (node (lf 12282224791) (lf 4094074925) (lf 123709890896033) (lf 15033475168)) (node (lf 10625756950164884652048) (lf 117111747322053) (lf 893035) (lf 16107044881))) (node (node (node (lf 73733) (lf 128657491050586) (lf 73733) (lf 73733)) (lf 7315234859) (lf 62127843418185) (lf 3187075)) (node (lf 1450129) (lf 252230719546621972) (lf 423388398255423514) (lf 3195211)) (node (lf 50031738707987) (lf 4228309039) (lf 7315431461) (lf 12080021511)) (node (lf 11476983971) (lf 44535120453701) (lf 130307833036972) (lf 98967321215016))) (node (node (lf 1630343) (lf 7449485359) (lf 6107586627) (lf 3244303)) (node (lf 29138736029715) (lf 12752183462) (lf 123709890978005) (lf 3309935)) (node (lf 4093878293) (lf 106115691323553) (lf 1071984270166769830) (lf 15435874311)) (node (lf 1368103) (lf 113813212455107) (lf 132507192058063) (lf 119858847760436))) (node (node (lf 1286277) (lf 62125695672361) (lf 121510330671253) (lf 3211553)) (node (lf 117108525703317) (lf 1531963) (lf 15101321423) (lf 11275378728)) (node (lf 6375596055) (lf 5570650179) (lf 1117020816129196200) (lf 12482723857)) (node (lf 100617059360931) (lf 13758980293) (lf 9445818464107210014896) (lf 12886425658)))) (node (node (node (node (lf 9518817198302440767492) (lf 126457259802696) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1044931881915957384) (lf 16040730831) (lf 7248511036)) (node (lf 1695879) (lf 3959840787) (lf 16711852185) (lf 3211583)) (node (lf 18143619751945) (lf 106115557187757) (lf 843875) (lf 15704563818)) (node (lf 106113677893785) (lf 954875284611965060) (lf 7315742765) (lf 98966247473176))) (node (node (node (lf 1122437) (lf 128657893703776) (lf 1122437) (lf 1122437)) (lf 4094009381) (lf 101553901283135817486237712) (lf 3350935)) (node (lf 1812111379) (lf 12617949332) (lf 6510321755) (lf 3244369)) (node (lf 87421711769747) (lf 106115691405487) (lf 59380205125668) (lf 12482723847)) (node (lf 2751766563) (lf 43985364631620) (lf 7584211023) (lf 116559507521576))) (node (node (lf 110512261243017) (lf 7449468967) (lf 51132995625029) (lf 3195157)) (node (lf 29139004497941) (lf 104465886920854) (lf 123709890928797) (lf 3219847)) (node (lf 10537361557) (lf 869299194305052832) (lf 132506789404873) (lf 16107044871)) (node (lf 56628003282983) (lf 129206509461699) (lf 1080995317913600174) (lf 131953475846196))) (node (node (lf 1679517) (lf 106114751783081) (lf 14966907031) (lf 3227941)) (node (lf 1237015) (lf 279256166205636650) (lf 1008928926708908190) (lf 12214902838)) (node (lf 12819112095) (lf 1613893) (lf 61030211084331) (lf 13422362641)) (node (lf 6715398561535624495238) (lf 15906513101) (lf 9445818463007429755056) (lf 123157785346106)))) (node (node (node (node (lf 1204359) (lf 119860995244116) (lf 1204359) (lf 1204359)) (lf 10994736874783114616866) (lf 14966972615) (lf 770110)) (node (lf 927837191354318982) (lf 33538661834789) (lf 1117015867118911640) (lf 3195205)) (node (lf 252219172996677640) (lf 106115557138605) (lf 7181492323) (lf 16644087928)) (node (lf 1335331) (lf 12027628456416746422278) (lf 7584194637) (lf 109961363914776))) (node (node (node (lf 1105927) (lf 131956831289446) (lf 1105927) (lf 1105927)) (lf 11611234469) (lf 132506252353743) (lf 3178765)) (node (lf 5570224147) (lf 1499191) (lf 53332555767885) (lf 3277139)) (node (lf 837756402579759250) (lf 105015911309487) (lf 61029808136231) (lf 13422362631)) (node (lf 3557105701) (lf 43985364615176) (lf 7449960527) (lf 128654135607336))) (node (node (lf 368657) (lf 12819243183) (lf 50583239802948) (lf 3211543)) (node (lf 83417800140907063963435012) (lf 31339772715033) (lf 6510338139) (lf 1106053)) (node (lf 12684861589) (lf 1153027620231053472) (lf 128108608430249) (lf 10200743953)) (node (lf 88858040197222780681601030) (lf 6241755211) (lf 62129789829168) (lf 109963377180726))) (node (node (lf 385041) (lf 132503030833321) (lf 2040021) (lf 3162411)) (node (lf 10256632915856606773254) (lf 279255615845777434) (lf 53332689952801) (lf 1572997)) (node (lf 12819095703) (lf 5704818755) (lf 495455339820105770) (lf 14630469649)) (node (lf 252227970163589156) (lf 8707854109071898132676) (lf 6577340466) (lf 136351925076026)))) (node (node (node (node (lf 1597587) (lf 131955623329876) (lf 1597587) (lf 1597587)) (lf 1053937981860438178) (lf 1712209) (lf 141303419248833)) (node (lf 401425) (lf 33538930286613) (lf 51133398278171) (lf 3227975)) (node (lf 720660063086346376) (lf 1564735) (lf 7181459491) (lf 10200743943)) (node (lf 6644129827) (lf 13893165251) (lf 132507057873101) (lf 126454038577176))) (node (node (node (lf 581639) (lf 136355548954736) (lf 581639) (lf 581639)) (lf 15906349229) (lf 8265082710607389065360) (lf 3293453)) (node (lf 10403094675) (lf 252231819058266134) (lf 6510321693) (lf 3318163)) (node (lf 6241361947) (lf 864796144299262110) (lf 60480052314150) (lf 14630469639)) (node (lf 99517413499043) (lf 15638012101) (lf 110620845065368920025317422) (lf 102266661453876))) (node (node (lf 630829) (lf 16040452263) (lf 50583239688212) (lf 3195163)) (node (lf 99516071190675) (lf 66524279119913) (lf 6376087583) (lf 1187973)) (node (lf 2080595991) (lf 5033730115) (lf 136904835670185) (lf 12080021521)) (node (lf 127004935774371) (lf 6241755205) (lf 132507057856689) (lf 126456051843126))) (node (node (lf 385055) (lf 3691421747) (lf 1843353) (lf 3178801)) (node (lf 10671562903) (lf 33539064504349) (lf 53332622835744) (lf 14228168788)) (node (lf 1318945) (lf 5704884293) (lf 1071986469458493610) (lf 15435874321)) (node (lf 97318121824421) (lf 7449747535) (lf 1925339) (lf 15033958496))))) (node (node (node (node (node (lf 286727) (lf 116561655005256) (lf 286727) (lf 286727)) (lf 1044931881915957412) (lf 7449862223) (lf 884828)) (node (lf 1695889) (lf 3691405347) (lf 16711950549) (lf 3195197)) (node (lf 6715326495144419672198) (lf 4094074909) (lf 15101206689) (lf 15435874309)) (node (lf 106113677910173) (lf 918844288368394372) (lf 7315742797) (lf 16107315312))) (node (node (node (lf 172037) (lf 131956025983066) (lf 172037) (lf 172037)) (lf 3288703013) (lf 62128917192781) (lf 3195139)) (node (lf 1712273) (lf 270245118056103956) (lf 999920078253801626) (lf 3342667)) (node (lf 10404224882845128286226) (lf 4228309023) (lf 7248560196) (lf 12080701492)) (node (lf 93469629776035) (lf 40136939708425) (lf 1957999) (lf 100066832859176))) (node (node (lf 40134926082057) (lf 4228243499) (lf 6107586579) (lf 3260687)) (node (lf 46730922074131) (lf 12752183446) (lf 123709890977997) (lf 3342703)) (node (lf 6241361941) (lf 141300197744817) (lf 127558852591782) (lf 15436144742)) (node (lf 30239321546787) (lf 120410416455883) (lf 132507192058031) (lf 123157382692916))) (node (node (lf 1417349) (lf 11215841098488869093392) (lf 120960574849172) (lf 3277089)) (node (lf 117110136316053) (lf 34638710399019) (lf 15101321375) (lf 12080021509)) (node (lf 6375858207) (lf 13356277955) (lf 1117024664621220008) (lf 12483436602)) (node (lf 127005338427555) (lf 15906480331) (lf 8892402629997261095088) (lf 109963645616186)))) (node (node (node (node (lf 1204357) (lf 128656283091016) (lf 1204357) (lf 1204357)) (lf 1044931881915941000) (lf 13893198023) (lf 7449862207)) (node (lf 1433759) (lf 1482805) (lf 15101141145) (lf 3277119)) (node (lf 252219172996694036) (lf 106115557187741) (lf 876643) (lf 16107044869)) (node (lf 123708011454621) (lf 1630279) (lf 925805) (lf 100065759117336))) (node (node (node (lf 1220741) (lf 131956428636256) (lf 1220741) (lf 1220741)) (lf 7315234853) (lf 101553901350691461298487312) (lf 3178761)) (node (lf 3422724115) (lf 12148048020) (lf 6241869909) (lf 3342673)) (node (lf 102815008792731) (lf 106115691405471) (lf 7248314404) (lf 12483354682)) (node (lf 3557072931) (lf 360328107062231048) (lf 7584210991) (lf 119858042454056))) (node (node (lf 7379382255801213173892) (lf 7449600047) (lf 51132995624981) (lf 3227925)) (node (lf 46731190542357) (lf 31339772813353) (lf 1008927827197264028) (lf 57349)) (node (lf 12684861595) (lf 1153027620231151792) (lf 132506789404841) (lf 16107233392)) (node (lf 56628540153895) (lf 1053955576194228418) (lf 1076488969238724782) (lf 136351522422836))) (node (node (lf 1679533) (lf 132503030849705) (lf 14899789974) (lf 3211559)) (node (lf 30238247673875) (lf 279256166205636634) (lf 1843297) (lf 12482723845)) (node (lf 14966595743) (lf 46734143692867) (lf 59930565173291) (lf 13422960712)) (node (lf 8486285992611741450374) (lf 14832738501) (lf 811091) (lf 126456320278586)))) (node (node (node (node (lf 1335431) (lf 123159530176596) (lf 1335431) (lf 1335431)) (lf 10994736881380318609451) (lf 16040714439) (lf 141303956250849)) (node (lf 1187857) (lf 33538661834773) (lf 1794139) (lf 3227973)) (node (lf 10805780631) (lf 106115557138589) (lf 6913024067) (lf 139271)) (node (lf 2617548835) (lf 12027736546106338197510) (lf 7584194605) (lf 116558433779736))) (node (node (node (lf 73735) (lf 136354877866086) (lf 73735) (lf 73735)) (lf 12685025453) (lf 132505178579145) (lf 3195149)) (node (lf 5570256915) (lf 34638307581975) (lf 6510321749) (lf 3195229)) (node (lf 981871590655615122) (lf 105015911309471) (lf 60480052543558) (lf 13422878792)) (node (lf 3557138469) (lf 114912455614601) (lf 7449960495) (lf 131952670539816))) (node (node (lf 630801) (lf 11745452199) (lf 50583239802900) (lf 3227927)) (node (lf 83418980732527781374738436) (lf 66524279136297) (lf 6510338127) (lf 139269)) (node (lf 1302559) (lf 1153027620096835744) (lf 136905372803273) (lf 10201735192)) (node (lf 88859811084653856798556166) (lf 5436448837) (lf 62129789599792) (lf 116560447045686))) (node (node (lf 647185) (lf 132504104607917) (lf 1745049) (lf 3195179)) (node (lf 100615582834835) (lf 855787295844155546) (lf 53332622934096) (lf 13422362629)) (node (lf 14966579351) (lf 46734412161093) (lf 495455339819909162) (lf 14630920282)) (node (lf 252224121671548936) (lf 1695823) (lf 2039929) (lf 13423345736)))) (node (node (node (node (lf 1597603) (lf 136353669906516) (lf 1597603) (lf 1597603)) (lf 1417261) (lf 53331750412361) (lf 141303889133792)) (node (lf 663569) (lf 33538661720085) (lf 423388948615282762) (lf 3260743)) (node (lf 1269787) (lf 4228341815) (lf 7315677253) (lf 10201653272)) (node (lf 3615787041520735256611) (lf 15503777987) (lf 132507057873069) (lf 128653061865496))) (node (node (lf 1122439) (lf 1433647) (lf 6107603027) (lf 3326221)) (node (lf 10403111059) (lf 279253966913847318) (lf 6241820749) (lf 3342687)) (node (lf 2214830101) (lf 860289795624386718) (lf 131407143297191) (lf 14630838362)) (node (lf 99517413531813) (lf 8560226109437932765320) (lf 132507192090855) (lf 12886376500))) (node (node (lf 9887797121271134814212) (lf 16040583343) (lf 14832804037) (lf 3244315)) (node (lf 99516339626131) (lf 66524279119897) (lf 12913153249393756454942) (lf 10200743941)) (node (lf 4228112411) (lf 5570601027) (lf 1117024664621465800) (lf 12080783412)) (node (lf 100617059377319) (lf 7315497029) (lf 141303419314353) (lf 128655075131446))) (node (node (lf 647199) (lf 3959857203) (lf 2040009) (lf 3211569)) (node (lf 12282175639) (lf 4094124085) (lf 53332488618016) (lf 14630469637)) (node (lf 53328528793625) (lf 97926090784102505085681668) (lf 1941613) (lf 15436226662)) (node (lf 92919941079177) (lf 6375989323) (lf 1925307) (lf 15436611686))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20fe3e982d30f7d 0x18a4420c6430101 0x189c36686429087 0x74c422c00d0102) (w 0xdec40541d383a2 0x212618f8612908f 0x17c31186cb0c69 0x188c006484b801a)) (q (w 0x213631486368c47 0x2146321884f80be 0xae2423c847102d 0x30c22b4853839e) (w 0x215e12f809490ab 0x216628785850ae5 0x15d242dc5c50129 0x215a42ec50f0b02))) (q (q (w 0x1b2c3494417882e 0x144400648578d46 0x17a314c6290c4e 0x14a242fc5950b2e) (w 0xdec29548618a1a 0x9f416782a490c7 0x9fc17f82a090cb 0xec41fc83b490cf)) (q (w 0x1162434c02b004a 0x3b4164486b887e 0x1b2434e486d838a 0x21be1cd85468d3b) (w 0x14aa438c6190bf5 0xa92439c4590bde 0x9fc43ac029004e 0x19c6364867090ef)))) (q (q (q (w 0xa443cc50d0a55 0xe4c29b487b8056 0x21fe256860a90fb 0xd5a440c2790419) (w 0x134c30a488384f2 0x221e275846e910b 0x1852444c1e30591 0x12dc22e488b89aa)) (q (w 0xac013886a911b 0x223e1cf846e90d7 0x17ea448c1a30439 0x7dc37148938aa6) (w 0x225e13c8354912b 0x218244cc3c506d5 0x1b3432e489b8b1e 0x20409486430cbb))) (q (q (w 0x18542038612913b 0x196e365865a913f 0x1842450c4d30c21 0x135c27e83fd87fa) (w 0x16b42d780809147 0x229e12d8094914b 0x22a601380250229 0x1bda455c39b0a81)) (q (w 0x78c2a143af875e 0x22b619582c68def 0x22be28685ab0a71 0x14da458c50d0a75) (w 0x21ec38348b38a1a 0x22de2dc8610916b 0xa9245cc5ab0c21 0x163c30348bb84fa))))) (q (q (q (q (w 0xac013888c917b 0x1c0c23a86fb111b 0x17cc22c48bf88f6 0x230e21484fc9183) (w 0x192a462c2ff05dd 0x1afc316c0810c5a 0x11cc1c783ae8c97 0x13cc22e86fb08de)) (q (w 0x9c01284d309ea 0x9e41a644f58056 0x1bbc1858895118f 0x185418e82b7063e) (w 0xa4277861f09ea 0xb6408a817d01da 0x9401388bf0e26 0x1b5c36788a4912b))) (q (q (w 0xfec23c83ae914b 0x184419280810806 0x189432088a50c26 0x61430e86630e1e) (w 0xac36788950e06 0x1bcc07880590dae 0x22fc38982d9022a 0xebe3738025004e)) (q (w 0xd4244ac30b0555 0xc7418f86ef0616 0x21ac23886fa914b 0x198c31286bb09be) (w 0x101c27a8703030a 0x1b5c45286130c2a 0x1bcc08a817d00b2 0x1c4c16c80ed01e2)))) (q (q (q (w 0xebc0128027117e 0xfec1fe43af8dce 0x194c365866287fb 0x59427a80f5030a) (w 0x43678615022a 0x16436b8027004a 0x1bac07682c7063a 0x78c45a4001875e)) (q (w 0xb2400082e10dc6 0x1c4c1d786eb01da 0x9c45d4001917e 0x1c4c16f80598052) (w 0x22b437743af917e 0x1bac37982df10ee 0x22fc3898001075e 0x163c304400181da))) (q (q (w 0x13d63668686875f 0xca432386c30d1d 0x161438546538102 0x1a3e0f482c88d0f) (w 0x150235dc31d0c29 0x169c30948778b8a 0x16245fc549114b 0x9e41a7405985a6)) (q (w 0xa401388729193 0x1b7c23b86fb0056 0x171c42d48738002 0x232e2f7886290b7) (w 0x452466c3990a81 0x234616d88cf808e 0x7b2469c3ef0715 0xe7c2a085470b8e)))))) (q (q (q (q (q (w 0x41404a48d5803e 0x150423785c70b8a 0x21da46ac39f11aa 0x79c2a148778742) (w 0x78c10648d78b8e 0x236e0d082ae91b3 0xe2e1b483e50715 0x1502351c6cb0d45)) (q (w 0x1b1246ec54d10b6 0x2042de86490d7a 0x23861bd852691bf 0xa8a471c5830c0d) (w 0x161430348e581a2 0xc7417c835291cf 0x188e312862291d3 0x115a312c8430c6d))) (q (q (w 0x18d402f484381a2 0x23ae2d885388c6b 0x71429c85b10f05 0x143c05280a1040a) (w 0x83a476c1a90f06 0x1dfc05280a10a9e 0x83a477c1a911da 0x23c60d480a50142)) (q (w 0x2384479c4710ee5 0x143c47885550ede 0x202478c5250efe 0x16a42e9485190a2) (w 0xefa47ac5250852 0x29c05085550736 0x189e366862691ef 0x1dec47b88f50edd)))) (q (q (q (w 0x1e1c1b6877f11e2 0x1dfe476878311de 0x23b628785810a4d 0x149a477c5a70a81) (w 0x23d628788f18b0a 0xaaa3bfc77f0f06 0x212a47bc60905f2 0x1b6404b80c7019e)) (q (w 0x161430440978e32 0x161c1be85268db3 0x110c42545878a1e 0x161447b47198882) (w 0x1d7c0d4878311ef 0x1d6e3bf875b036a 0x18323bfc4b70c0d 0xde429348f98b0a))) (q (q (w 0x23f621485d891f7 0x184a47fc4290ba5 0x16c429b4901863a 0x241628785289207) (w 0x151a483c5a90c21 0x7a42a4490983d2 0x24360bf84fc9217 0xa92487c37b08a9)) (q (w 0x6d443c4911836a 0x2456185833e9227 0x14e248bc2f90c15 0x13da48cc50d03a2) (w 0x73c29c491b8852 0x17a42bf8526923b 0x6d4430491f86f6 0x248e17f860a9243))))) (q (q (q (q (w 0xd32492c4a91179 0x15fc2f4492785f2 0x24ae18f86149253 0x17a2496c5b10c21) (w 0x199c0c1492f8b4e 0x24c604086470d86 0x133a499c54b0bf5 0x20249ac06100c6)) (q (w 0x160448246458c8a 0x24e621f890e926f 0x11c423c87730ede 0x24d63bb84a9126a) (w 0x1daa49dc31d0589 0x7742a1493d8c3a 0x24f44928786927f 0x25061bd83ac927b))) (q (q (w 0xb124a1c37b08b9 0x163c4704945838a 0x184a4a4c50d128f 0x163c2e948e991d2) (w 0x25360a084f89297 0x17a42df85850f05 0x253e05380a50afe 0x253c2f485fd0b9d)) (q (w 0x21c25486070afe 0x24d405380a5010a 0x24d2492c9250f0e 0x118415649358c02) (w 0x24d43b389230ebe 0x1344254860b05f2 0x24940308063127a 0x18e0e2853a80c3)))) (q (q (q (w 0x119a230c27f0541 0xf3a268c02f0066 0x1b2c32043cf86d2 0x143428788328c83) (w 0x24960ba846e8ecf 0x24d613f827d0fa1 0x229a49ec43f08a9 0x15642fd48a78086)) (q (w 0x254628688e0929f 0x3ee19980fb058d 0xabc155815501d5 0x254e0bc833c82ab) (w 0xbdc2ff82590439 0x12f44a6860a92ab 0xcec0478338929b 0xa1418f82ee8673))) (q (q (w 0x255e0f182c48677 0x14a4297851106fd 0x1a6e365869a92b3 0x16862d0806f0b45) (w 0x7142d1c50d0a71 0xb140f18819058a 0x15fc21b85e692b7 0xc3c186860900e2)) (q (w 0x1dcc37e834d05f2 0x187421d85ea92bb 0x25862ff881a92bf 0x78c4b1c8190b62) (w 0x20724adc2c512b6 0xf341b549658b1e 0x259e17c8608879b 0x64a4b4c94f1039))))))) (q (q (q (q (q (q (w 0x187a4b5c1690296 0xbe41a7496d88f2 0x1754304826312df 0x6a415049718b1e) (w 0x25d62ad896c92e7 0x25824bbc4d50c21 0x6a429489798b02 0x25e42ea497b840e)) (q (w 0x22bc0e2897b04c6 0x24b24bcc50d0b56 0x17fc40a881b09aa 0x25ee30e88170c02) (w 0x11fc4ba8979103a 0x25e62d5897092eb 0x10dc304857f0bd9 0xbe4187830d00e2))) (q (q (w 0x207413c855b069e 0x1dcc37e897512f2 0x25e62e8896c92eb 0x206a4bec16b11b9) (w 0xd342df82f90db2 0x25e440e897d12ba 0x20642aa839b08fe 0x25f63b9873b12ea)) (q (w 0xd3446e816f08dd 0x16fc40d48dd8736 0xbe41a586d912ba 0x11fc4bc881d11ba) (w 0x155439d877312fa 0x25b21a5c9751032 0xd2e1a5827908fe 0x237623788ef1141)))) (q (q (q (w 0xc3c0b584790325 0x25761a783550902 0x9e440e88ef12e1 0x20642aa839b12ba) (w 0x23741a5877312ea 0x25d440c839b0aaa 0x237625686068697 0x1a52477c58f12cd)) (q (w 0xbe44b946958d9a 0xae24aec34f041e 0x1a5a4b6c2430482 0xdfc31c86978d92) (w 0x180440a497380be 0x17c426867e92eb 0x189c006484d84ce 0x25e62d489608c4f))) (q (q (w 0x20624bec619103a 0x1c2449c5ab1126 0x17ac187830d07da 0x156413c85e5069e) (w 0x169c4be8893103a 0x25d21f6c7730dfa 0x241a449c607095a 0x17fc40a881b09aa)) (q (w 0x186c40e88170c02 0x10a44a549758c32 0x25fe23d881692fb 0xd2c40383ed12fa) (w 0x20521f6c97512d2 0x160c3044969895a 0x259c284834c92eb 0x14262ff881b0b06))))) (q (q (q (q (w 0x160c28482630ba9 0x187c4bc85ff1036 0x149a284c5d107da 0x1af431e49818bde) (w 0x51c151463d80be 0x2616183860b1307 0xa8a4c3c32510a1 0x217a4c4c0cd060e)) (q (w 0x224c40b46258c4a 0x217c2c2896090bf 0x224e26c861490bf 0x93415c4961864e) (w 0x12ec02f498b849e 0x18243038307060a 0x263e183860a931b 0x166c02f4991897a))) (q (q (w 0x1b3431b898d0b32 0x1ce445180810c86 0x262c4b087710df6 0x264e4c8827d05a6) (w 0x142440e861d10bd 0x98c4bc85d68a13 0x217e284830b069e 0x135c4b089910c49)) (q (w 0x25b41aa817d09fa 0x25e42e985d704c6 0x217c3e1827d05a6 0x1dc437d87390852) (w 0x207c1a588070a12 0x18964ad87d707da 0x261a320c6410101 0x25844c886131146)))) (q (q (q (w 0xa8430483d1045e 0x1c413e82d31326 0xc3c186817d0f86 0xd3c1aa82f90616) (w 0x1bf4312881d04f2 0x1dc437d87390ee6 0x207c284895b0fae 0x14244b8462587da)) (q (w 0x148429c485f92f2 0x81440c85a7038a 0x15fc0d4854f0bd2 0x10e430482a112ba) (w 0x1c4027827d05a6 0xc3c18681910f86 0xd3c1aa82f90616 0x205c42f881d04f2))) (q (q (w 0x1cec3b986fd0c4a 0x1f5c1f6881f0696 0x1c21a5c50912b6 0x43a1f6c59d0b3e) (w 0x162c02f4509818a 0x1b3431b898d0b1a 0x26442da80810c86 0x20742d589008c4b)) (q (w 0x20644bd88190696 0x190e1ec85d28c6f 0xd2c18e89790c25 0x21dc04a485f903a) (w 0x1dcc39d832f065a 0xd2c42f86370a9e 0x179420685ec8c6f 0xc744b18612881b)))))) (q (q (q (q (q (w 0xe842a449018696 0x17ac205854092b7 0x217c13c885b0a9e 0xcbc04a86371202) (w 0xd2c39d8773065a 0xe2e019838a8697 0x25aa1e7c3e5079d 0xc40e046378146)) (q (w 0x70e01881c28383 0xe1a1c6c0330719 0x10c0f743878066 0x7c602181f083df) (w 0x41a0f6c04303d9 0x11420b41078082 0x64e0518192882f 0x9ea027c03f009d))) (q (q (w 0xbc075427b814a 0x10f6053843c81d7 0xe22028c03f00a1 0xcc46943898066) (w 0x35601380d48ee7 0x10ba216c09f0859 0x9c06d442f813e 0x126012804881b7)) (q (w 0x10aa025c0250095 0xac1bf442b813e 0xe5e01e839686ff 0x7621cac03d0729) (w 0xec0ea41d98076 0x75e01d81d683ab 0x6e207ac03901e9 0x27413341b98052)))) (q (q (q (w 0x36601380d884cf 0x61206bc02701ad 0x26c0c141858136 0x9ae04e826a8307) (w 0x3ca134c09d04d1 0xec0e940f38072 0x216e00c88d483a7 0x17a006c62b0019)) (q (w 0x18e402f462b8c76 0x17e31f805e8c73 0x20231dc6470101 0x1acc22440818c92) (w 0x191e35884488c7f 0x19d2224c6b50891 0x1b2c34546498d96 0x191e36586468ceb))) (q (q (w 0x19aa326c6cd0c99 0x1b3433b466b8d9a 0x1a2e36686a48cef 0x18ca352c6cd0d6d) (w 0x1b2432746338d92 0x195e36486568c9f 0x32336c6c90cd9 0x1b2431f400d8d92)) (q (w 0x1a7e361869e8c7f 0x18ea315c6c30c55 0x1af4040463b8d86 0x17e348805e8103) (w 0x82020c0410041 0x1b44010408d811a 0xd601a80208d23 0x8201fc03f0041))))) (q (q (q (q (w 0x11401040438086 0x2260448020808b 0x82045c08b0041 0x1cfc01046b18e36) (w 0x1ad639780208d67 0x8235bc7230041 0x1c7c01046bd8e8e 0x1b2639380208d87)) (q (w 0x82365c7370041 0x1d4c01046cd8e96 0x1c6e3a180208da3 0x8238fc72b0041) (w 0x1cec01047238e66 0x863a780208e4f 0x25200ac0150129 0x6404a4017802e))) (q (q (w 0x25636a80948033 0x12a024c0370091 0x264024404b806e 0x12e04c804a8093) (w 0x142027c02d009d 0x8c3484051805a 0xd636980348d23 0x1ac201fc02d007d)) (q (w 0x1b7404a46b18db6 0x1ace38086b2812b 0x1ada35ac6f10d69 0x1c2435e46b78dca) (w 0x1b0e37086c28d7b 0x1b2a364c6e90d91 0x1c3436646cb8df2 0x1b4638a86d08d9b)))) (q (q (q (w 0x1c7a36ac7050e35 0x1bd439146dd8dda 0x1c6e37e87268e03 0x2182010c7110041) (w 0x8e40e0471f8366 0x219a11cc2af055a 0x10c2a44723836a 0x1b409a4727808a)) (q (w 0x1cbe08182c68e57 0x142399c7230f75 0xbc15740518142 0x161441c40a18062) (w 0x143c29347378b1e 0x23c239fc6cd0e77 0x241c3ef47438ece 0x1f4a3a3c92b0fc2))) (q (q (w 0xc7c3e9474b9256 0x1d2e3a587e48e9f 0x1d4e41684ad1049 0xdaa42fc51511d5) (w 0x1502208c4150822 0x79c2a448678a9a 0x5be0b7819283cf 0x234e170804703f5)) (q (w 0x1e2a46ac5850fbd 0x1e3a475c2d905ae 0x23ae47587a705c2 0x23c607483170559) (w 0xee61dc83bd0bcd 0x1086213842110a1 0x109e41884ad1051 0x1e9a480c2850571)))))))) (q (q (q (q (q (q (q (w 0x1eea4aec7a505a6 0x25764ae82d705ba 0x258e3d582dd0f7d 0x11524b5c50d1031) (w 0x18ac333497186fa 0x195c32249798306 0x5400b86b28caf 0xb1a3bbc7770032)) (q (w 0x26c27e497b81da 0x2cc2524987813e 0x264e21483b2931b 0x212a4cac64f0c71) (w 0xc844284125824a 0x102c21e49978646 0x10742d385e28817 0x266e18f82ba9333))) (q (q (w 0x7624cec1cf10bd 0x267e0fd81f9032e 0x6c617d81b10541 0x13da17dc0ff058d) (w 0x72442244238846 0x60c27f49a1839a 0x268e22285f48307 0x21424d2c6470c69)) (q (w 0x1ee24d3c77d0e8a 0x111c00649a988ea 0x10fc255890e9357 0x11042218622935b) (w 0x12ac21f8842935f 0x17bc228852a9087 0x6c24d8c2a508a3 0x26ce16e81b184fe)))) (q (q (q (w 0x12e625c84b5109d 0x26d641585ab105d 0xb6c4dbc4830f35 0x26ee2df85409373) (w 0x22724dec5a71141 0x6d4297489d8492 0x27060da8460937f 0x7e24e1c0470769)) (q (w 0x11c0fc410d821a 0x6400a8042938b 0xbf406982a2938f 0x6d429449c984fe) (w 0x14ba4e6c50f1397 0x120c3cf49cf86f6 0x274e1d284fc93a3 0x3ca4eac3fd09ed))) (q (q (w 0x195e15d898b0cae 0xdce220837308a9 0x275e22180cb08ad 0x18d425c837d08b9) (w 0x17d24ecc6411082 0x924428436186c2 0x91412681f493b7 0xdec465845493bb)) (q (w 0x277e287883a9197 0x278604c809d03f5 0x278e0f483a1138d 0x7a423784e9138d) (w 0x69410d49e593c6 0x279e05980f48437 0x27a622084430c4d 0x27ae41785a91059))))) (q (q (q (q (w 0x18a24f6c5b11059 0xe6c23746298a26 0x27c6345884093df 0x31c31a83730c4d) (w 0x27a422b4373819e 0x190442084b906e6 0x27ce2a688aa86e7 0x189a4fac37b0761)) (q (w 0xdf41ba86350192 0x12e44f4845708aa 0x1f2a064c6411082 0x135c4ea49e98a1e) (w 0x27de25b892293ab 0x1f8c3d1831d05f5 0x85417949f985b6 0x196c324851b0252))) (q (q (w 0x18d431c800d0bea 0xf840d580cb089e 0x26cc23089c90546 0x9fc17f89230c12) (w 0x1c0c3bc883105ba 0xc8c24b89f70e82 0x27dc3d849b38642 0x166442549b39366)) (q (w 0x23943cd49c98b36 0x26e413f82ff0906 0x26ce4d989f70f62 0x27022b8c5710429) (w 0xbfc41889c185ba 0x6c431a49fb8f62 0x190449184bf0982 0x1c0c3a089b9113e)))) (q (q (q (w 0x26e64fd87b10ef2 0x9fc17f824905d9 0x26e64dc89fb8c26 0x9fc17f816105dd) (w 0x26cc4fb89b90c2a 0x2400584489367 0x27f624187969373 0xbcc09489e70a11)) (q (w 0x198432c884f044a 0x13cc31d88411152 0xc7c191827f09ae 0x408845098642) (w 0x85231dc027004a 0x25e427e456f8ade 0x135c4ea83fd0976 0xb7418f89f89153))) (q (q (w 0x22a442049e78e46 0xb6c4fe48a9909e 0x279c23a872313f3 0x8bc45449fd9366) (w 0x264430484610976 0x1b8c3ac82ff1246 0x6bc10a49ff8e42 0x1924312812905e6)) (q (w 0x18ac31a86110cc2 0x12ec11780c50a12 0x264430484610546 0x9fc17f89ff1246) (w 0x1b8c3ac83210646 0xbec3c545098e42 0xc7c18e87a713ff 0x280624b850905be)))))) (q (q (q (q (q (w 0x26a2211c4bb0845 0x26cc4fe87ad1402 0xbfc4e0881e93fb 0x26564ca80d69403) (w 0x6c442789fb1081 0x135c26c89230976 0x1dc437d86151322 0x6c650089f90e72)) (q (w 0x44a02cc0590dd5 0x27ee3aa89f981da 0x280623a84770f45 0x2802501c0170da1) (w 0x6c439182dd05b6 0x184c11789da8363 0x12ec13f846105da 0x276e17f89230c12))) (q (q (w 0x264439086e30eb2 0x281630a84d709b2 0x281e16f84770f15 0x5c35b49a99352) (w 0x1eb44d48a049413 0x6c64d989fd0362 0x1ae6261862b0d71 0xb6c418848d0f35)) (q (w 0x1ec440b872305ba 0x44a0d8c9b30362 0x4a24d4c16302b2 0x248a0aec15d0166) (w 0x27dc40a89b3895a 0xbbc24d861493fb 0x26ce4d987ae8937 0x6c43918a058f62)))) (q (q (q (w 0x283621389229417 0x28324b4c4b712d1 0x282c16e8a0d8362 0x27f60d889fd08ea) (w 0xb744fe89b71061 0x6c45028a0b05b6 0x21042cc884e8363 0x60a4fec321136f)) (q (w 0x1904454866307b6 0x2684086418393aa 0x9a42de84ff08ba 0x16542c583db07be) (w 0x19f436280090016 0x19040408373109e 0x1f2a086c4b71082 0x18442da86638bfa))) (q (q (w 0x210426b84f8940b 0xd440be8599109e 0x181c17c83010606 0x1d7439286e70c16) (w 0xc84191831d096e 0x16dc3314a0b8f7e 0x166442788410c26 0xc043ae87250dce)) (q (w 0x12dc303860b0606 0x282c3e384d709b2 0x5c36446638f8e 0x283e3af80150032) (w 0x1f1c50586630c29 0xc0418181828cc7 0x10f2505c60b0c0e 0xc043054a1187c6))))) (q (q (q (q (w 0x182c17484a09427 0x1f1c26a84b70c2a 0xba633187c5087e 0xc04331c59b0c11) (w 0x1f0a50bc84f142b 0x1e341748a1988ee 0x1c9437389fc9437 0x27f626b84d90eba)) (q (w 0x7e423980470f81 0x26dc50ec245049a 0xc0418189fd0c26 0x1c94373860b0c0e) (w 0x13643d282e10eba 0x285c42049b789ae 0x1c94373832113fb 0xb8450e4a178eba))) (q (q (w 0xbc41468128943b 0xc04304822505da 0x2874420865d109e 0x12ec25e8a170c26) (w 0x1b9c26c84d7136e 0x1e9424b875d0e4a 0xc041ed885085e3 0x182c30384f713aa)) (q (w 0x26de30a83210646 0x26dc25d8a0513f9 0x18544a683230642 0x1b9c3e38a1b05e2) (w 0xba43e1875d0e4a 0x283a178c1b10f9e 0xa144cd49fd8662 0x1c7e2cd871e9337)))) (q (q (q (w 0x28161fe84050765 0xba43e1847505e1 0xc8442042e98362 0x89417642f18646) (w 0x26da50dc3010c12 0x1c94373860b0606 0x1f1426a84ad0eba 0xba60d882e90f8e)) (q (w 0x13fa50ec2fb0e39 0x1db250fc09f0136 0x288e1c78a218766 0x88c12484b91081) (w 0x1ca225cc2f505de 0xbf44c14a1d943a 0x32c0b0889c85fb 0x9fc15182ef05da))) (q (q (w 0xbf613f82fc913b 0x1cd24c1c1cf1201 0x264e01e80371326 0xdc01d81b503ed) (w 0x289e0f58548944b 0x276a502c0471409 0x185444f84d91322 0x1b8c3ac84970a12)) (q (w 0x142639189b30e42 0x26ce28482dd140d 0x26cc4edc9f70f59 0x1ec2284c50905ba) (w 0x283417f85091382 0x26ce26a87fa8a13 0xeba503c2db0e45 0x27c2104a0d85fe))))))) (q (q (q (q (q (q (w 0x28a62fe87808843 0x1752515c4770f41 0x28aa516c2650b2e 0xba430c8a07141a) (w 0x12343c94a2b8a12 0x12362848a2b140e 0x248c30484b712c9 0x1fe24b2c61905fe)) (q (w 0xba4246896513ee 0x11d4284448d8a12 0x20ba246c48d13b6 0x15ba4b2c48d141a) (w 0x18643fe419d833a 0xba4284848d12ca 0x14260618466891b 0x25622b7c2ff1381))) (q (q (w 0x259634a884f0366 0x27061b483e5070d 0x276e28c81c90a71 0xc7418f82fb0f75) (w 0xbec19989fc940f 0x27f41d0846e93fb 0x12e422b49fd81fe 0x195c22180ab0166)) (q (w 0x22aa25cc2850576 0x1f24455c54d0b4e 0x16e450a89969457 0x25344db84bb1456) (w 0x1f1c3ae87250dce 0x28544544a2b8f82 0x28ae5158610945f 0x18441918a05142d)))) (q (q (q (w 0x108c517894d0846 0x1f1c3d28a2b129a 0xc8c3ae87250dce 0x40c3644a178642) (w 0xe6c42d890908de 0xdca3afc75f0a9a 0x11cc3e184b71426 0x1b9c3af87c913b6)) (q (w 0x216e3d2875d0e4a 0x8ac509c3010c11 0x2c42fa4a2b84d2 0x2684076828d0222) (w 0x14dc1c7839108de 0x267c0fc850d008e 0x216c3e080471456 0x19c4503878d05c2))) (q (q (w 0x183c32086450cfa 0x1eec50b84d309ae 0x1e94191831f0642 0x1d7439286e70f8e) (w 0x185442dc5d10f9e 0x60c170810c9343 0x182c30383010606 0x16ec23987c3096e)) (q (w 0x1b9c3d2875f0f92 0x1f0a086c75d0e4a 0x71c3c6837308e6 0x24044c584811436) (w 0x4343dd895d050a 0x1b9c3e387a50c26 0x4363e7875d0e4a 0x19f43388a2b133d))))) (q (q (q (q (w 0x7e21b9c6410c8a 0xdcc126c245049a 0x1e321b9c2e1008e 0x1c943e4837313fa) (w 0x181a1b9c2b50eba 0xec41d984f10a4a 0x11c46981f90a6a 0x12dc505453585c2)) (q (w 0x14d43c684770f86 0x16ec320867d1456 0x1d7439286e706e6 0xdce26b84d909a6) (w 0x3bc1d883710c4d 0x12e450c4535808e 0x11bc1c785350f1a 0x262c07681c71082))) (q (q (w 0x257414282bb1202 0x1f0430983730f76 0x134c26c84d7021a 0x187c2e8885b1342) (w 0x1e9417487cf0c42 0x1d7439286e70f8e 0x165c304410d891a 0x18d225cc30106e7)) (q (w 0x265a29ac94d0846 0x12e445e84bb097a 0x1c943ae85ad0dce 0x184424687c70f9a) (w 0xc0c30546278c2a 0x181a42dc4bd0ebf 0x216c31a84bb0b2a 0x2686320899f8972)))) (q (q (q (w 0x1d7439286e70642 0x184a4fec4d709b2 0x27f44d08a078b5e 0x1f3431384d909ae) (w 0x1d7439286e70f8e 0x18643df4627891a 0xba4246810d0c4e 0x1236333818485d3)) (q (w 0x189e1be8591137d 0x17d2333c05f0d5d 0x90413449fd8a2a 0x184a505c1fb03ee) (w 0x6d44f04a178b52 0x28ae1bd88ec9433 0x175a517c321140d 0x271a518c09f013a))) (q (q (w 0x20ca519c4e709ca 0x28d630889070b56 0x137a51bc1b5126d 0x11c4fa464b8c96) (w 0x12c425989969473 0xb6c23e87a29477 0x28f6174856f0e46 0x15b6176856d0c25)) (q (w 0x27451fc58f0bb1 0x11ec51e4a41813e 0x28343db4a3d85d2 0x66411082149487) (w 0x290e51e8a42948b 0x17a2523c26903e9 0x136c3084a4984ee 0x2641da876c9497)))))) (q (q (q (q (q (w 0x16fc2a14a4d813e 0x29462fe8828949f 0x102529c4db116d 0xa8a52ac0170032) (w 0x82a52bc0c50506 0x92c15e4a5983c6 0x59c4204a5b8576 0x22ba52fc40314bb)) (q (w 0xe942934a618496 0x16ac286858f0ba6 0x298e4278a5e874b 0x149c201835b0729) (w 0x163c518862d0d42 0x184c53081670a1a 0x184420183a5007a 0xf453143a58b56))) (q (q (w 0x16ac1d285368d43 0xa042fa43a58a1a 0xc143314a618a26 0x184c0e2893a8cc7) (w 0x5c00a86d49277 0xf4c1bf4a638ef6 0x10ac4b286aa94cb 0x1b403585a492cb)) (q (w 0x29a607382ac94cf 0x182a482c1b71209 0x163c0104a6b896e 0xdf41ba884a94db) (w 0x29c61d286bc94df 0x29ce28885131095 0x8253ac5ef08b1 0x244c35b4a7194e2)))) (q (q (q (w 0x3c2a585590d7a 0x188a489c0130022 0x218a53bc5110a26 0x1b4c011862714e6) (w 0x7b2313c1b50db6 0x29ce2a085470b8e 0x19a64d786690371 0x47253cc279041d)) (q (w 0xc453c4a7b82ea 0x147c22a4a79805a 0x16fc4f94a7d8bea 0x114e22982a494ff) (w 0x181a540c9bf036a 0x134438d4a8394fa 0x4400784a9096e 0x1a844594a858026))) (q (q (w 0x184c30886bd064a 0x8c00785a70b7e 0x22ce36d80130022 0x2a1e192898b0c25) (w 0x1822544c84f1082 0xc9c4204a8b85fe 0x16b426b8610951b 0x2a4616f88e4951f)) (q (w 0x1ba2449c3231125 0x1a241844a938142 0x12dc45e4a958c56 0x2a6625484d0952f) (w 0x3c4fb89230e36 0x1c1454dc0130022 0x2a7e1ae83c0953b 0x1c140508a9b0d91))))) (q (q (q (q (w 0x1bc40098011001e 0x1b8424887149537 0x1ae2550c2d105a6 0x126c17e83e1113a) (w 0x286c309892b113e 0x1b4c01186091246 0xbfc18f82850db6 0x181a44ec4ef1542)) (q (w 0x22745494aa1897e 0x227637886ed1536 0x85a54dc4750e35 0x7440cf82b9048e) (w 0xa7c29583710c46 0x9f436980230162 0x2a32551c50d0c92 0x188c05a82bb14b6))) (q (q (w 0x1b4c01183930722 0x6bc29283ad0db6 0x14342fa8aa3054a 0x179420e854f0d7a) (w 0x213c36688b30bd2 0x15fc2cc85850c6a 0x182c3038663060e 0x4c0088023001e)) (q (w 0x22ce169827d0db6 0x4400788bd0041 0x16645444a8d8026 0x26444b089d5060a) (w 0x1b4c011860b0c0e 0x2a26169827d0db6 0xefc12e853f03e1 0x156c21d820912be)))) (q (q (q (w 0x1c1430e88b30d96 0xc454682791512 0xb40098011001e 0x227417286ed0066) (w 0x7c654287048067 0x3c415d48b388f2 0xc141b94a85864e 0x6bc4d7845886e7)) (q (w 0x344152837b0c6a 0x1b6c3698023097e 0x2a2423e86e09513 0x198c23886fd0982) (w 0xb4c45986f904fa 0x2e2459c0330dda 0x144431180ef018a 0x1b4c01185f514c2))) (q (q (w 0x22cc0f84a8984fa 0x17fc36640338066 0x3c30289cb0a1e 0x9f415080130022) (w 0x1c6a0f8c2d3036a 0x4c008800f0912 0x114453e48b38dc2 0x60a459c8b314fb)) (q (w 0x29f406b80ab14b6 0xa9436988b30e0a 0x181c2cc86390c9e 0x9f415083070db6) (w 0x7c416986630046 0xf743034183836a 0x22ce2cc89bf03e3 0xc9c15d81650c29))))))))) (q (q (q (q (q (q (q (q (w 0x234c4b6826894b7 0x14ac2c7835f06fe 0x49c54485ef1396 0x296c0c180d1018a) (w 0x18e433f865b0d2e 0xc1c459884f0c6a 0x8c33182a50542 0xb4c13e82e50db6)) (q (w 0x10042524183836a 0x29f62da864092db 0x3c01981830d6d 0x227437680130022) (w 0x1c342c2873e8067 0x60e0098011001e 0xac239fc5a910b9 0xcc374885d8616))) (q (q (w 0xce44e802f0062 0x219606881b510c9 0x1b94544c55914f1 0x1c461d2871110ca) (w 0x181c25b847b0e09 0x154c53c80210b1e 0x2a360098011001e 0x1c2454688650d6d)) (q (w 0x1c5444a86c90e22 0x4c018889d0066 0x1c463768011001e 0x144406980cb1391) (w 0x218c48889bf0a26 0x1b4c01182cf036a 0x27261bd827d0db6 0x243c25b84910e09)))) (q (q (q (w 0x842c785270bde 0xdec4e486e51512 0x1c4437084930df2 0x1c5444a86c90dda) (w 0x4c018889d0066 0x133a376c011001e 0x121c03280690c02 0x1c54376871b09a2)) (q (w 0x3c009889d0066 0x227c32540338022 0x100c29b40698c2a 0xce01986f4899f) (w 0x134621f84af08ad 0x2382376c4af0c15 0x212a388c37b14ea 0xfec216436f86de))) (q (q (w 0xfe4217489d89fe 0xa2422185f4885f 0x272607688ac8513 0x29d608b847b0325) (w 0x22b2546c25b03dd 0x56c30a4aa381fe 0xabc3744aa582b2 0x11f436182df154f)) (q (w 0x4c008800f0062 0xbe45354aa9805e 0xb7c37482a91557 0xca374c02f0062) (w 0x16c435e4aad85f6 0x17f4164870d03c6 0x184c26a86b301fe 0x44007831d0c2a))))) (q (q (q (q (w 0x1b9455680330026 0xbc15486c905ba 0x4400780130062 0x1c1437486e11556) (w 0x154c52c46e99552 0x2966019802d0062 0x157401089490df1 0x4452c86bd0ab2)) (q (w 0x1bd2554c013001e 0xe940104aad94f2 0x255c55486bd155a 0x1c540098011001e) (w 0x1be2554c0330dd2 0x1c1424984b71196 0xb6c0da86e10922 0x2843648aa90d6e))) (q (q (w 0x3c00986e90e2a 0x17f435944938022 0x1b6425786cd0dd3 0xcac37882ff1246) (w 0x4c05086c90066 0x1bd42498011001e 0x232e23b86e08927 0x1b4405086c905be)) (q (w 0x3c249871b08ea 0xec2249c0130022 0x10d42f146d18722 0x9ec08b834c9553) (w 0xb1406281eb0dc2 0x18d419588ad0c46 0x8c17f86630d6a 0xcc36d86d300ce)))) (q (q (q (w 0x3c00980a10d92 0xa940a282f90022 0x1c242f885130542 0x2184294837106f2) (w 0x6d40f986f50a5e 0x3c24980a10d92 0x14aa08bc0130022 0x45a369c3710a22)) (q (w 0x4400780210b1e 0x98c2f341178026 0x7141d681f5083a 0x16fc4dd8543071e) (w 0x15fc28787090d9a 0x3c4df852b10f2 0xeb60da80130022 0x7140fb80471195))) (q (q (w 0x1b8637c85bf0a86 0x4342e0861d1551 0xcc419986f1012a 0x2562fb80330656) (w 0x71445883a703ed 0x1b8435e8095058a 0xdec38d81f30066 0x3c00980110df2)) (q (w 0x4362d88612812b 0x15fc04a85850e19 0x1b3204ac1b5051e 0x14a4384850f0dc2) (w 0xdec38d809510c2 0x4400781b5075a 0x45c24986f50026 0xbc0188aa70df2)))))) (q (q (q (q (q (w 0x1af44578020812b 0x82c0f18a79038a 0xc404a86e5022f 0xb40098011001e) (w 0x29c204ac6f50066 0x440078a591512 0x5ac53a420b8026 0x1c121d3c06506aa)) (q (w 0xb1c1d3861b12fa 0x15021d3c5a70066 0x7ac13d83a708d6 0x19c1d28709058a) (w 0x1c8c35a88ad0656 0x82c35b84930042 0x1bd401980a10d92 0x21c400780110026))) (q (q (w 0x1be437a80950e2a 0x24442f8886280cf 0x25240104095836a 0x4c52c8a890d7a) (w 0x189a105c011001e 0x8406980cb0b26 0x3c4898095137e 0x1adc1bd80130022)) (q (w 0x4c05086c90416 0x3c54d8011001e 0x1bd424980130022 0x1aca105c0670df2) (w 0x177c30f43a78c02 0x182a1d6c351069a 0x64c1d682f91532 0xcc03282c7020a)))) (q (q (q (w 0x1bc2032c47108ee 0x11c4032832b153a 0x1bd401980a10d92 0x4c008800f0416) (w 0x12bc22a406580ce 0x60c2fe86b3087e 0xdec0098011001e 0x19603286f90dfa)) (q (w 0x45a033c105058d 0x4c008800f0062 0x2a4a016c033005a 0x184a050c4930e46) (w 0x1a0413482450486 0x198c4c881f50c7a 0x1b6c01181b51166 0xbc018885c822f))) (q (q (w 0x45c23c87048307 0xb140e281830d92 0x3c05086b50656 0x124c01980130022) (w 0x1adc2e880650dea 0xce0098011001e 0x144434c8a8106fd 0x272c4df805f0be2)) (q (w 0xaa436486631166 0x22f430482f90292 0x1b6c01780230062 0x163c03283a30926) (w 0x3c35b80330042 0x29c2011c0130022 0x8c016855b0aaa 0x1bd40098011001e))))) (q (q (q (q (w 0x137430a400f80ca 0x4e259860a8023 0x175a011c0470da1 0x153c37b402d8b56) (w 0x270c21783b0805f 0x34404a4031808e 0x6bc14082a48067 0x286195895680cb)) (q (w 0x45e0d981ad1095 0x14e20c1c5a70a91 0x1af2105c1cd13ba 0xaa62d385ab0e4e) (w 0xa82249c3fb14b9 0xaa22efc2d304fa 0x53c09a42a9801e 0x12ec25b89728c4f))) (q (q (w 0x17d4303899106be 0x1c600780708da3 0xfb20aac00f02a9 0x3c39343ed801e) (w 0x11600780448db7 0x232021c00f0085 0x3c020408d801e 0x22600780888083)) (q (w 0x2792045c00f0115 0x3c4e346e1801e 0x1bc600789e28dcb 0x28ca37ac00f14a9) (w 0x54361400f801e 0x1be63ab80170032 0x1bf601580290a5d 0x5c00a80190db9)))) (q (q (q (w 0x50442847058ec6 0x108c27b84f9083e 0xca433a8634883f 0xd3a33ac2ff060a) (w 0x1c2384c61904ee 0x18643848351030e 0x1c362cc88fa8e13 0x153c38ac1e10a85)) (q (w 0x1d8e14585f48e4f 0x212e2e284e50835 0x18040b4814b0269 0x11144d5414b894e) (w 0x217629085f482d3 0x182c2ca83030c69 0x90c50348af8c0e 0x23ee00e80ea9197))) (q (q (w 0x244e1648a8d058d 0x17922b9c5810ae5 0x2244155497384f2 0xbdc1a685ff04a2) (w 0x1ac156814d02a2 0x17c415242518656 0x30c08a48918a56 0x26ae257860692fb)) (q (w 0x10b24e3c58f0a4d 0x199c21649e38d56 0x27962cc86068ccf 0x13e2503c5850a51) (w 0x3444604a3382fe 0x552460c2df11ca 0x174a472c2af0176 0x25a1fdc3fb080e))))))) (q (q (q (q (q (q (w 0x144428984bf045a 0x1c4430486070a5e 0x17a204bc37b11c2 0x1e1c30e850b137a) (w 0x1dbc04b857f0b1e 0x29c05280a308f2 0x1863ab876b00c2 0x165c30482290ba9)) (q (w 0x16bc1928612812f 0x1d5e18e88a4814f 0xdde25f837708a9 0x1823b7c4c10c15) (w 0x4d2030c8f308fa 0x12c442747878036 0x6840e148f38966 0x1dda0e1c20f041a))) (q (q (w 0x6840e04a558bfa 0x297625688e694b3 0x14a417c81a90555 0x29c62c2850f0db2) (w 0x149a4c0c98108a9 0x135452a4a758a1a 0x21c1a6831d0c2a 0x29405180850106)) (q (w 0x1e0c3b580610ef6 0x28e30588e705f2 0x1614287875b0a51 0x12b43bb85fd0f06) (w 0x21c030877b0146 0x168a030c083010a 0x20e2dd86130496 0x14a2042c9270c11)))) (q (q (q (w 0xaf2043c513032e 0x76c16240a384fa 0x1d6e06182b2814b 0x68c0e0476b88ba) (w 0x1dee07382ae8347 0xa8a3c1c4d7116d 0xa8a493c0d105a2 0x213c2494a5585fe)) (q (w 0x239400d891294f3 0x3fc1644a8182aa 0x135425684f69513 0x2a6618f89009527) (w 0x229a372c0170dc9 0x5c36d48a780c2 0x2a6e03080150032 0x6438048cd919a))) (q (q (w 0x1c060308017002a 0x5c00a80190d79 0x95c10d46bd80c2 0x676112819c8437) (w 0x297a112c35d14c9 0x27c2494a5f807a 0x1c9e2e387268927 0x15ca481c5151205)) (q (w 0x1c1c4d345738a1e 0x24c604d8930934f 0x45a521c28f1485 0xc1c33a41178052) (w 0x259604f89648ceb 0x1d0a482c5891209 0x7cc51e47438ad2 0x1b9603086e4947b))))) (q (q (q (q (w 0x5d420b4a6584ba 0x2a760ef82c4882f 0x25a440b84af1041 0x18400a86f492d3) (w 0x2a9e05f81348deb 0x1e9a556c58f0fe5 0x6d43d447338e66 0x1ef414287ba955f)) (q (w 0x2ace0f582c49563 0x127c127840111bd 0x239a55ac6150c22 0x7ac2a14ab7896e) (w 0x2aee1d287cc9573 0x243a55ec2e90f79 0x271e4e38abf8bde 0xb0618f82850581))) (q (q (w 0x222204c4091421 0x156c2f641018202 0x73c0e881b89423 0x2b0e30e89729583) (w 0x1f2a562c2d90f75 0x10d44254ac78b62 0x5c4553484b8742 0x21be2aa886e954f)) (q (w 0x1c2326c64d0ca9 0x132e03084cb099a 0x13362338485070d 0xb242a384170a85) (w 0x64504441780c2 0x16144a84a0980c2 0x18400c8a029593 0x281e2878a069407)))) (q (q (q (w 0x15342e283990a89 0x110422181d29597 0x2b361188a9483a7 0x13a038c06100e1) (w 0x1841f6404f80c2 0x66030801887db 0x5a00ac0610029 0x184370401780c2)) (q (w 0x1bc603086f08dc3 0x1c22007c061001d 0x227c46f406180c2 0xcac16247098c26) (w 0xc3c186807091bf 0x2b3e2598850861b 0x190442088f3115d 0x12e430a889f09ba))) (q (q (w 0x190445748f3945e 0x28ee19184b91476 0x28ec525c5ad1495 0xaaa479ca2f11e6) (w 0xb643e94a3b8376 0xc540384ad18f26 0x16dc53e4ad3862e 0x9ee129827a94fb)) (q (w 0x1f5c40c80a10f59 0x233256ac7f90fd2 0x7da56bc54303d6 0x44256cc2e1008e) (w 0x70256dc2e1008e 0x3ae0aa80eb00d6 0x10be1d8842f0769 0x2b760f586f108dd)))))) (q (q (q (q (q (w 0xe7c1d080150089 0x2b86336863895bf 0x2b8e2e285c70de9 0x2b962e585c90de9) (w 0x2b8e1618ae30a91 0xb22573c01715bd 0xccc45383310dea 0x2bae20b895695d3)) (q (w 0x1522576c1e30a9e 0xcc45734aef873e 0xb32573c3a10666 0x112166c1050666) (w 0x78c4374af1873e 0x496090812495e7 0xdaa57ac28d0be9 0xefe1c083bf07c6))) (q (q (w 0x2bde13c854f0419 0x14e257cc33106a9 0xc6a2d9c1cd0b66 0x214257dc06d00de) (w 0x1ae257ec5990462 0x23b43e54aff87b2 0x12dc3fe4b018f9a 0x143c2954b038ff2)) (q (w 0x2c1e3b3852a960b 0x272a584c7431001 0x6d43da4b0b8b0a 0x2c3629587430f96) (w 0x2c3e09a84e9094d 0x2312588cad30555 0xf9458748c584fe 0x7c00d838700da)))) (q (q (q (w 0x4d21f2c0910c02 0xe943f9414d829a 0xef41f24b0f8fde 0x5e40b984a687cb) (w 0x2c5626986ba9627 0x129a58bc61d0bd1 0x2c6e09a8b19962a 0x2c6a58eca3d0f9d)) (q (w 0x7c00d838700da 0xef41f283cf011e 0x17f41e74b1b8bfa 0x2c7e0bc8173094e) (w 0xf9458f8b1b002d 0x1bc18c43e58c02 0x74395431980da 0x20f2395c389071a))) (q (q (w 0x2fc1644b1b874a 0x2c8e39b86089643 0x2c6205ec0bd0299 0xef4395414d8716) (w 0x20120a6c14d02e6 0x54010438b907e 0x536300814c907f 0xeee1dd83e90879)) (q (w 0x2c663f888ed0fe5 0x2c0458c87371515 0x17a42fc86209603 0x97c04984710776) (w 0x27322fcc14d04aa 0x1ea43de89cd8b0a 0x13a58cc2e90fe2 0x2c1c0d4820508ee))))) (q (q (q (q (w 0xd0c1568b190a9e 0xef41b683bb0bd2 0x53c4418564964b 0x741b381350a92) (w 0x18741f48507070e 0x17e45928487162e 0x95412d825f0126 0x53404780bd077a)) (q (w 0xd9c5908044829f 0xce423a855f0a92 0xbe459145f9877a 0x2bec1ab4b21855a) (w 0xe1c23b86371642 0x157c30f854906ce 0x129c05e8475077a 0x53c2fc8471079e))) (q (q (w 0x96c12a83cf094e 0xf94049808f04be 0x24458f414f829a 0x18842a58b08879f) (w 0x13841b683bb0bd2 0x97c12a814f0126 0xb221ddc3cf067a 0x157a236c54908da)) (q (w 0x11b423985f988ea 0x97c12d814f0776 0x5341e7833d0672 0x2b7c571846e8673) (w 0x1f2408f88c48777 0x11429d80c10fde 0x11bc157838f073a 0x8140e286e50586)))) (q (q (q (w 0x1d9c18e8b070352 0x118c2b2804f04f2 0xdb423b83bb077a 0xeee23a83cf0662) (w 0xf941dd84e915d1 0x2c921ddc339029a 0x97c12d825508c6 0xf3c1dd833f0126)) (q (w 0x53c2708339029a 0xeee1e783bb067e 0x22fa236cac70f91 0x2b7c23a856703c6) (w 0xcc41e7831d08e6 0x22fc1de85f8917f 0x22fe55787bc8bf3 0x17e419f8b15029d))) (q (q (w 0xf3c1f283390776 0x1b7a0a6c601029a 0x2c743dc414f8c76 0x2c6c41b43398fea) (w 0x5362fe814c8777 0xf3e39b87670a4d 0xe321f2c5851001 0x5342fcc3ef077a)) (q (w 0x2b7e39b8606958f 0x2b1a571c093067d 0xab20a6c14d08be 0x2012563cb1915a6) (w 0xbfc3df4b0792c6 0x5cc0608088962b 0x244571417382ea 0x206c086881895c7)))))))) (q (q (q (q (q (q (q (w 0x2c7626480709637 0x1f3a58fc2d710a5 0x1bd2592c7f51246 0x156c1c34b2782ea) (w 0x106e271841a9653 0x2cae41a85b11071 0x2cac2d585a91065 0x2cb647388009657)) (q (w 0xb1a262c4c50ee5 0xab458c4aa7954e 0x2cbc2a78b08965f 0xe1c1c4831908c6) (w 0x1fc2597c36d077a 0x1d0c3028b318676 0x1d9c29388d5165a 0x1b45534b338a9e))) (q (q (w 0xef44e08387094e 0x1ccc58a833a954f 0x1fc445f8b048e67 0x2ccc1568b070e66) (w 0x129c18c811f08c6 0xdb44e083870712 0x131455383bd098a 0xe22399c14d165e)) (q (w 0x235439d4b07877a 0x23d43f84b2f8fbe 0x262c01c88509667 0x296c50d889f0606) (w 0xc7c19d88491336 0x53c5978b33050a 0x2cd6526847711d6 0xdb459a88f51075)))) (q (q (q (w 0x2cd64e084a7023e 0xbe45978a711661 0x2bec1a64b31918e 0x47c31b82791662) (w 0x129c1e88b3508ee 0x2c1c1b689c1070e 0xe2208fc3bd154e 0x53408f83bd08e2)) (q (w 0x2ca4563411f8e66 0xfbc3b98465098a 0x2cca08fc733023e 0xe1e30a8b2f063e) (w 0xdb41c38469058d 0x47e08f814d09a6 0xfbe2e38271162d 0x1bd2232c31f0fad))) (q (q (w 0xb1c162804103ca 0x11a649a8ab083cb 0x214a05ec0bd0561 0xbfc17942b1863e) (w 0x22fc43c87ee898b 0x17f408f473385d2 0x1dce0f58386823f 0x1842429c4d3070d)) (q (w 0x2c8458049359656 0x2a9e54587c69383 0xdb458384631381 0x1ffc1d288029383) (w 0x2b1e1d287e09563 0x2702580c1bf0555 0x4c4044411f823e 0x270616982a28263))))) (q (q (q (q (w 0x2c1e3f7892b0fb9 0x2c8616982df0f1d 0x47a594c4b71055 0x79c36d411f8bfa) (w 0x51c22a41e79536 0x2b840dc46db88b2 0x2cc6068845895c3 0x85243ac8750dcd)) (q (w 0x2cce17982ef048e 0x2cd62eb822b0ba5 0xb2a11bc2370635 0xac2021c0410086) (w 0x1fca158c28505ae 0x5c42534b37920e 0x12dc3f4417782ee 0x10259dc7ed1673))) (q (q (w 0x290c3e640bf817e 0x2cdc3f84a438fe6 0x2a2c3e44b378e8e 0x16c43ff4b3d8fde) (w 0x2c543f24b3f9002 0x2d0625b882e962b 0x1eea5a1cb291031 0xf3a5a2c7a5123a)) (q (w 0x15442ab836d0bfa 0x47c23a811f0712 0xe260618458823f 0x206a1e7c08310a1) (w 0xc2c5344b47896e 0x47e300811e9693 0x177a5a0cb411039 0x1f2c3da87df036a)))) (q (q (q (w 0xb5c3d54b4b9076 0x6d43dc4b4d8fa6 0x1f0c0da87ac969f 0x2cfe59f861096a3) (w 0x138c1a982710031 0xe1a1d6c3ad0c3a 0x13a42758019153a 0x2d4e2fe84d30aca)) (q (w 0x642e387730a91 0xd9c5a984e909d6 0x5341b685fd09a6 0x5ba3b9c11f0c02) (w 0xeb4240823902a2 0x7c0a68ad309d6 0x15342ad87330702 0x1dcc2a68b0906da))) (q (q (w 0x180408f836d09c2 0x2acc1c343818bfa 0x214c54e8560870f 0x134c1c343ad8bfa) (w 0x13a42758019075a 0x5341b685fd0702 0x1caa1c0c601023e 0xe1e253860108e2)) (q (w 0x221a1d6c5850fe1 0xd9c1c3856182ee 0xef41c0811f06d2 0x2f631380bc870f) (w 0xdb431388c71611 0x129c0a585650ac2 0x70405e8b188297 0x153c2b0813500d6)))))) (q (q (q (q (q (w 0x129c00e83670296 0xda400f85fd0c02 0xe040a68387077a 0x255c08340bd823e) (w 0x11bc0bb872b08ee 0x741b3855f0ace 0xef41b484a70c02 0x47c0a68381017a)) (q (w 0xd44241816e817b 0x552083c06d15f6 0x1bc0e081070906 0x155c30c8475071a) (w 0x134c59f41078ab2 0x138430081070a96 0x47c00e801f0bfa 0xd4a00fc0bd029a))) (q (q (w 0x26fc3da410784e2 0x1cec3e541358e76 0x2d1c4164135826a 0x1f6c25b87d68297) (w 0x13a4275801882ab 0x158c5598b3682df 0xe042a989348703 0xe042a889348703)) (q (w 0x17f405e814d02de 0x180400f84d3023e 0xef42b0872a803f 0x7c253860108ea) (w 0x47c1b48367017a 0x201a05ec45f003f 0x7a08fc8170852 0x67a00fc0bd0bf2)))) (q (q (q (w 0x6ac05ec2810392 0x190433e8268829b 0x67e182860a82df 0xb2a083c32d020d) (w 0x131c58e41ab8656 0xd9e00a8a028597 0x9821b4c4310bd1 0x12dc405426184e2)) (q (w 0x2cac3094381900e 0x1ea416b87d0870f 0x56e0ad8112871b 0xef616e82e10f19) (w 0x117e17f827f05d9 0x1f5a0adc16502b5 0x1f522a8c7c305a6 0x18d22afc7c105a6))) (q (q (w 0x1f922b0c4c1097e 0x38423345638e9e 0x1fbc2d887f08bf3 0x19f6170879e8c4f) (w 0xd3a395cae9058d 0x178421a8ad315d2 0x27f2399c61d0872 0x2d4445f82eb089a)) (q (w 0x281c47386d90aea 0x16c43008585161a 0x2c2c3e442eb8ece 0x1d9c175874f8f66) (w 0x59c064864a85d7 0x14dc4ed86130806 0x85c05e47738c22 0x18f431c867b001a))))) (q (q (q (q (w 0x2f625b899113ae 0x2f4429c4791059 0x2c34391820b06ea 0x272c0da859b0b32) (w 0x1f2c3da881b05ba 0x1e043a4870b1066 0x2a7a05ec76705d6 0x1a64351805f00ee)) (q (w 0x8b40a482250d26 0x239c36c885907ba 0x16c45868a0710f6 0x112c3b383a3092e) (w 0x1fc2105c7670e9e 0x1ed416e87230c02 0x159405e820b0f96 0xf740a486a0817b))) (q (q (w 0x240c041810d045a 0x281c3a188e70db2 0xbae53880bc8417 0x18542da89970611) (w 0x1a2631586890c22 0x1d243c0860f0ee5 0x149a349c81b0e16 0x1a4a1bec37d0b32)) (q (w 0x136406446938e3e 0x7243408a468193 0x13640648081035a 0x1a4c44f8479105a) (w 0x1d243c085d1092e 0x206c041871f0e16 0xb84240879e8193 0x15943da84730192)))) (q (q (q (w 0x32617588330ece 0x25344db8acd0c15 0xdf4429877f096e 0x1c2c3a48781051e) (w 0x8d40d141c99036 0x7263b381c88347 0x10b4349caa509f9 0x17c42786af1082)) (q (w 0x1dce25d89e48e9f 0x1214416894d0e9e 0x1d243c083a30e3e 0x18442dd88b70e16) (w 0x1ed406481c91066 0x15942e880bd05d6 0x326183876e817b 0x14dc01d84030c95))) (q (q (w 0x20c30781670b46 0xec29d41c98a1a 0x7c453a42eb807a 0x131c1fa41f18b32) (w 0x1dbe1f085268e9f 0x214e0e685bb0b45 0x13fa05ec5fd0179 0x10b427f48bf8282)) (q (w 0x90c12581f49207 0x1d7a121c9dd0c26 0x1aa4216475f8982 0x277642d899693af) (w 0x21424f2c0151411 0x2a8c3de49fd9322 0x2104216890c9407 0x243602f884f0d5e))))))) (q (q (q (q (q (q (w 0x1f3a504ca711075 0x1ee441b8a091242 0x2f42fe883b0b0a 0x1c6c25b86d4817b) (w 0x24860c883568dab 0x2b32504c61d1105 0x1d941bd845d028a 0x16643f387e90dde)) (q (w 0x2cec3f789510c16 0x18d2523c7e70fd2 0xa7c22e4b098cc6 0x206c3e5886306f6) (w 0x2c2e473860b101e 0x18c43558049085d 0xdec26088c1109e 0x1e04385880f1036))) (q (q (w 0x18c62c285990c0a 0x203c40d837b0ed5 0xbb23b5c8e7122e 0x19b452281b90516) (w 0x72404188630c92 0x203c3f886350c72 0x18143c0870b1066 0x726260837d0b0a)) (q (w 0x1db4406820b101d 0x7260e486fd11c2 0x206c3b886fb0415 0x1dac0e4828b9032) (w 0x19b6147876703e6 0x23843b6820b1019 0x82a3b5c5850dfa 0x20ac41687030ef2)))) (q (q (q (w 0x238433186309183 0x1dac25b880f0f96 0x8bc33646319616 0x203c43188e10352) (w 0x19b6277828b0ece 0x1b64473822d0391 0x7cc277866d140e 0x726147828b0ece)) (q (w 0x1d24419859b079d 0x2adc3bf888d0f02 0x230426b84d910b6 0xdf414781c9148e) (w 0xa2c31887670516 0x18043b381f30ba2 0x17f405e855b092e 0x135c26c89fc8393))) (q (q (w 0x216c428428b9182 0x11c446084d709b2 0x20cc3f881f10106 0x18c63c087490e16) (w 0x7c404184710515 0x1d2438588330f96 0x2854318428b8f02 0xa2a318ca710fe2)) (q (w 0x1d92145c7f1142a 0x82c086857505ce 0x161437e86d90b62 0x18c41458585167a) (w 0xbfc3f8428b8c02 0x1d9c14546318f96 0xc461888b008517 0x7260e485fd0515))))) (q (q (q (q (w 0x117422a80d30e31 0x180454587f48517 0x20ec2c28a710f9e 0xd3a0e4c1c90bfa) (w 0x19b613c861d15a6 0x116238cca1513b9 0x17bc1bb476b8532 0x6bc599488d8e1a)) (q (w 0x19dc0a3813d054e 0x285430a82f1132e 0x9fc17f81f11246 0x14a4116860885e3) (w 0x1ccc49448c18b36 0x20b4181861d0c12 0x1c644cb87df0f96 0x189c18f878105e2))) (q (q (w 0x185413c85a70b62 0x23041758b3f0c22 0x1d9c45b81f110f6 0x2f40e485fd0c02) (w 0x2a2c181868885e3 0x161438688c10db2 0x1c1c40688330fde 0x1d9c178877d0e8a)) (q (w 0x156c0e485fd0c02 0x1cbc02140bd817a 0x6fc10241c9814a 0x189e068845c85e3) (w 0xd4a344c9b10be9 0x298a399c30d065a 0x2bd431149298032 0x6fc58849b1935e)))) (q (q (q (w 0xcc454e41bf80e2 0x27f605880d693bb 0xab2523c3a51039 0x22f20a8c15102a6) (w 0x298e41a88191652 0x1e1410585fd1071 0x82e05e83a50e1e 0x2f410585fd1269)) (q (w 0x2bd62fe8b2a8417 0x8a446583d914f1 0x5242ea85d30c26 0x1df4303860915ea) (w 0x20d42c787070e8a 0x20d42fe8a3494f3 0x2f605e820b14f2 0x1b42105c3a5105d))) (q (q (w 0x115a368c609052a 0xb7c3c84a358be6 0x63c2854a798f7a 0x1fe455b87fc95eb) (w 0x181a580cb2d0296 0x9cc1a64b0b955a 0x5400b8a6c961b 0x181c2c7880294db)) (q (w 0x2c7628687c89633 0x1f3a3b7c3dd0edd 0x16c440d42cf859e 0x16c62d8880e9653) (w 0x2f2232c4650fd1 0x29c41744b2b88f6 0x1d0a59ec7e91036 0xb544c14b3f86f6)))))) (q (q (q (q (q (w 0x6a44314983863e 0x27444c187df1502 0x1fc43da82e90906 0x2cac59e8767167e) (w 0x202a4e8c0bd0ab2 0x2cf44e8880f156e 0x2f42ac8b2b0aae 0x2cae1bd873a93a3)) (q (w 0x20cc40c880d0b0a 0x155e05e855713a2 0x155e2ab84750179 0x155a0f2cae903c9) (w 0x29c441c45578bfa 0x27462ab85fd074a 0xe9452389511021 0x20fe00b883e967b))) (q (q (w 0x290a59ec7371679 0x27462ab89d1074a 0x155c521c5fd1679 0x11d405e89d10aba) (w 0x29c4419455d817a 0x25d24e8c55d0bfa 0x17f4419883505fe 0x1fbc2ab89d10f92)) (q (w 0x15762fd85578aba 0x20022abc55710e1 0x17f43fc87f71592 0x1ffc2ab89d188fe) (w 0x11fc52145578aae 0x2afc4a34a438aae 0x20d423f880d128f 0x290c2ab88191686)))) (q (q (q (w 0x82e105882a8aaf 0x1c8e3e187230f59 0xca2fdc6170bf5 0x291c40c403385b6) (w 0x27464e887fe8c2f 0x155c4e8861b0ab9 0x15760d482b28aaf 0x2cca30dc8490fb5)) (q (w 0xf4c54f49d1815a 0x290e147838a87a7 0x1312378c1eb0de1 0x14640a644c584fe) (w 0x9ce13982f0829b 0x2952178c1eb0dc1 0x14542d9451984fe 0x1b8600c8a6c8b67))) (q (q (w 0x19a251ec28f1479 0x2740b746698052 0x256637e895882df 0x107a4b2c6fd12c9) (w 0x261c486441f930e 0x26de4c389b6921b 0x22ba128c31304a1 0x16dc31243138972)) (q (w 0x189601486d08b6f 0x5400c80170d95 0x1b462fe8b228d97 0xb22457c3ed162d) (w 0xcd454e4a478dca 0x27e64fc846e866b 0x20bc4058a2b1059 0x29b6137820c94ab))))) (q (q (q (q (w 0x1f2a54ec1050de9 0x18042ab4a9f8b0a 0x9bc0ef820c8aaf 0x253e30c894e84df) (w 0x1b7436188650d91 0x11ba35bc71b0d6e 0x2142361c0450082 0x1b2638587490f02)) (q (w 0x1f2255fcb291031 0x2b1c3ee4abb9576 0x1e741d287a0958f 0x249e13e89269593) (w 0x15022d8c5b11019 0x206a594c54714ca 0x5c3614b3d8b52 0x103c4854b3f8032))) (q (q (w 0x16a440744138826 0x2cf440e4b439022 0x95c12c8542967b 0x105420c854084b3) (w 0x106646b8016882b 0x235e3f989010fc1 0x2baa075c0eb0471 0x172c38a4aeb83c6)) (q (w 0x1c561af85268b97 0x20ea5a3c1e10a89 0x10f42f34b538b0a 0x2a9e55387ec96ab) (w 0xd5242cc8591001 0x27e211bc351046e 0x1f324fcc38f0752 0x13da5abc7cb12ea)))) (q (q (q (w 0xf4a1ebc3dd07ae 0x1e32112c22510ae 0x1d6242bcb21158a 0x2072562c75d1432) (w 0x28dc3d8411f823e 0x2d1a51bc82d0f8e 0x54c18d4b478aaa 0xd541868ad3047a)) (q (w 0x19ac0dc4153869e 0xc6e1bd8812847b 0x8725acc37b08b1 0xb4c3e64235846a) (w 0x15841894b5b8fc2 0x66417943138972 0x5459f45618252 0x1fcc59d88bc967f))) (q (q (w 0x1c8e39187e896bb 0x1e4a550c5951541 0x1b325afc7ab05c2 0x1b3600c8015002e) (w 0x291a5b0c1291665 0x6441f4a478dea 0xc6e18d881e907f 0x1f3a2b9c5a90ae5)) (q (w 0x1eea28cc7f50a32 0x1ae25b1c7d11516 0xc1c2fa863902d2 0x239c36c876f052a) (w 0x281c0d789050a1e 0xa0c06282a4852b 0x111c2fa4b6585be 0x7f60fe854696cf)))))))))) (q (q (q (w 0x9b60f0826d0419 0x2c365698b0d00e1 0x2baa5b4c27300e1 0x14742fa4b6b8aa6) (w 0xe441c988448a3b 0x2db62ff8800908b 0x12b45b7c6010ff5 0x2dce25787f896e3)) (q (w 0x18225bac5851049 0x152c2fd4b778afe 0x2de62ff882c8bf7 0x2dee40b884708a9) (w 0x10ba5bec5ff0f3d 0x3a415646af8d5e 0x21c423a8b0281d3 0x3aa5bfc5fb0a96))) (q (q (w 0xb1205dc2390176 0x3aa20bc1e9082e 0x255c162872f11b6 0x185418e8b6f0e96) (w 0x115422e843f0186 0xdec3fb472f8906 0x2dfc23a847f0e5e 0x1fa2397c54b10e2)) (q (w 0x1cbc3fc474b8bfe 0x1cbe23a854b10e2 0x152c4388b7f1659 0x1cbc3fe89b30bfa) (w 0x17ee2fd854b10e2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1677910021),(6,14647012050793696116740),(7,1013432523383169186),(8,6107414559),(9,6107398173),(10,113261375897747),(11,113261375938718),(12,113262785314974),(15,129758010237125),(16,1080970574069645424),(17,3800358079344857653273),(22,62129319837744),(23,1085498367583641769),(24,831929559864841930209755471897),(25,382846104058011673),(26,106663500726279),(31,106663500726409),(32,106663500767378),(33,873802793596764306),(34,109414427410578),(36,145138219417609),(37,145140366901257),(39,13423018121),(40,13423149193),(44,100063678734341),(47,15089778950057228369924),(48,75264524520494633737224351),(49,91816133935174),(50,30789882634260),(51,12752183455),(52,29017540363932835590045702),(56,13691617436),(64,14942214005766452543494),(65,843823),(66,869299193499615340),(67,7248076835),(68,106663500832914),(69,106664373272722),(70,113812473921682),(74,3136275286093304504340),(75,7584202797),(80,1040437629345521833),(81,252231819259592726),(82,104465886945443),(83,7583752239),(93,7822234731155253559447),(94,136355080093915),(95,106663500800151),(100,5704687645),(106,10182836931263069331474),(107,10182981046451145187346),(108,10182981059645553156114),(109,10182981059645553180693),(116,117110606307485),(117,7822234731155253559442),(121,1252017190694215698),(122,1252030385236402194),(125,106115154305177),(128,106663500832919),(131,77380144655277889911382176),(134,7181492286),(139,188186834760201105790816354310),(143,8855446078258770772049),(146,15121510078609214046209153087049875460),(152,986394981894971547),(154,1053941280126369860),(165,1053965472334954589),(166,463899901496205347),(167,10201006085),(168,12148023453),(169,9445800431014116835504),(170,1008922876978110518),(173,427872753006354440),(174,1270064574820999191),(180,14647124667723489001476),(183,33852800861986789043453958),(185,873803341943267476),(187,990912328102043799),(193,127006881923183),(194,1297089471455674396),(201,1008894837821505688),(206,1342132618984276011),(207,6174449709),(209,11476992165),(213,869297544701984918),(216,123156577083445),(220,10773132750418941878306),(223,918840439003750556),(224,94569275629730),(225,8560099994902725992584),(228,106665380077737),(233,2089298664070889265111775794298884),(234,10846928735012546469922),(235,10847144907794660253730),(236,10847144912193109418018),(242,7600932362811199438994),(243,71939609590682877617750162),(246,819750800968704162),(247,1035923583082487970),(248,843853),(254,8560329690578685337765),(261,131956832206944),(269,102266125508775),(274,3320792278522405650501),(282,1053937981793280162),(283,77378373754334914930802844),(284,99517077930132),(286,14499375053308271304738),(289,30789480030244),(294,499930348118155272),(296,869297544702107805),(300,127558852403371),(304,72846562151259686955204774),(307,1369121227842879528),(308,1369155862660497452),(309,1369155862660481064),(310,8560329687829772050568),(311,8892375579258613211272),(313,7121258459103539544200),(317,1080961228892078247),(324,53881774465043),(325,15287846144530282596244116079808397316),(330,32342307827884989488349188),(340,873787397950546031),(344,544992183720534057),(352,32439284318230),(357,123709890977964),(358,106115154362527),(359,9150395774467387613225),(372,123157383282747),(373,6913015815),(376,8523382150988729401494),(381,12752183449),(382,418867204697006109),(390,112163139592379),(392,102816485318825),(393,14315182354689708654596),(396,112712828297402),(397,1117009269243183173),(410,102816619552937),(412,1116994974250238072),(413,32989308706842),(421,954869236425367636),(432,45084607799346),(435,1117005968963780728),(436,77380144857966262764544176),(439,115708633899865784369771796588578694283268),(441,7583735853),(443,46734747738185),(446,6577365069),(447,11953868503918762827842),(448,1008922878186070088),(451,131957100691518),(452,81919321194564),(453,1116998272919437369),(454,6863008542919232012345),(458,1468216364308684866),(459,1468229558850871362),(466,925799),(467,873801142919905370),(470,128655343591482),(471,925756),(476,8892402629995180630192),(477,136355549855864),(478,810731503931039785),(479,8560212598639050645640),(486,1058459725174702275),(487,2089281330793464594269274963492868),(489,1486237360290619461),(491,53332622811205),(498,15705047149),(502,132507057873052),(503,72846488535439421625344175),(509,62129655504975),(510,663631),(516,123159329726664),(517,1008921229187940551),(518,9445818463007429746864),(520,122609439637699),(521,1040445327000658083),(522,127558852796623),(523,127558852468899),(524,8892375605648972603550),(525,71939388288306286689861830),(527,16118796223197880591406415978090774532),(528,2292152470062705267505270049783812),(529,53332622811209),(531,1117015867520909405),(533,12396644407632502292552),(534,12396716465226540220488),(535,101553901350688712183808008),(542,1008921229322191048),(548,14757800629119163580434),(552,46734814511125),(553,28110661563311823107014692),(559,34088820318250),(560,270248416993779748),(562,954865387798429759),(564,102266796671027),(566,1053968768722395188),(582,1801492629721169948),(585,14462675240287337824262),(589,3431504259364954791986),(604,7583785005),(610,32439150133274),(613,123709890928812),(614,8302025742198999892116),(615,495452590437032015),(616,6107602964),(634,3219773),(644,120960574849045),(652,9150422829054728536084),(654,58829375422499),(666,117269383594347829699674116),(680,7822239241349198676025),(683,136904634491092),(686,103366240927781),(687,7379517383580169338937),(688,46857112416853251385123362696354562066),(689,105565600006207),(694,4021872127317698371634),(695,66524413337641),(696,90069069184355891866329122),(697,7584178250),(707,7181344845),(720,16108069098),(721,7382818854),(728,1053968770064572488),(729,58830784684073),(731,274855031065936169931680825348),(741,1058473471284469929),(751,544968543952085028),(764,990909029164687507),(765,136905372786869),(779,131956832108628),(781,1008906379471880251),(785,14351864145614343290884),(786,2190742902761188107899069329088528),(787,414377899526103065),(788,1769969080590188548),(789,14794631044877875544068),(790,15089787958356128956422),(792,1053944579466543165),(793,3252489),(794,14315015698961427202052),(795,123156108107928),(796,14610163604140780027908),(797,3758301189),(798,14942204997467551956996),(799,14647120164676906270738),(800,14351918195407746891782),(801,508967238280912973),(802,14610172612439680614406),(803,14351972259497553444882),(804,3186987),(805,237713202851774099552966148102),(806,2285845),(807,3252501),(809,193137688850243785514731831302),(811,151098332143503642042877495923767377002502),(813,3186971),(814,3219739),(817,434221),(819,2271830445472209030954462866440196),(820,210474893807931214330339803142),(821,3219749),(822,72846082585455016682102953),(824,3252519),(826,1541619128760588146333754964705284),(827,3219755),(830,8633760840166997958697),(835,15704367109),(836,3615944675205281366052),(837,3219787),(839,127005875265686),(840,106663500726277),(841,53332622835743),(842,3219781),(843,3252549),(845,3187015),(846,3252551),(847,3285319),(848,1927017100693637863179502787624964),(849,3187019),(850,3219805),(855,123314566103752037328519176),(856,106663500726289),(857,981891382267494490),(858,873800593164091450),(859,524945216274678129205255012498),(860,1947341606001797778061369811271684),(861,1564766),(862,1035941175671111782),(865,122058811130002),(868,579387977797812130688010534940),(869,927851486079336520),(870,1053955574180593770),(872,16107921468),(873,4899495972),(874,8265096214806382395485),(876,876604),(877,46734747664413),(878,873798394140835894),(880,1080977171944816749),(882,113261375971486),(884,1058452575932792922),(886,6107603004),(888,1040440927611838622),(890,113261375897751),(891,1071984270166646953),(892,927837191354384408),(894,884741),(896,113262583988382),(898,927841590474686518),(900,277330609097560008754959876102),(902,6577299529),(904,59379332751380),(906,59380205248579),(908,240183944479035117016379867140),(909,954869784503271508),(911,6912581673),(913,7822257255750862274616),(915,132506654728361),(917,113262651170966),(921,77378779596215884910551200),(923,16108044397),(925,7248633924),(927,7584178218),(929,15435915332),(931,1080992565643952187),(933,129206844031034),(935,71334925378498971968291012),(937,1053965472737607773),(939,1958079),(941,103366241058837),(943,5704736797),(945,53881573171235),(947,15705358435),(949,3136315825087020687397),(951,6577430605),(953,794701),(955,981897980142665818),(957,117110136406169),(959,7248552021),(961,6913007695),(963,837759151493054619),(1055,1080977171944816752),(1056,14462598659850004201478),(1057,436899197338689561),(1058,17115291237433247915540746219387142148),(1059,1008922878186094661),(1060,7382458423),(1061,1085494518890488010),(1062,188181697009966716149051817988),(1063,14499483139698522718212),(1064,1582216129875072045039775274549252),(1065,6912598057),(1066,81919790981202),(1067,819754098429468729),(1068,128655746252874),(1069,6510043165),(1070,59928887050277),(1071,7181492262),(1072,7248601124),(1073,53881774612516),(1074,382836208453361689),(1075,1085498367583789254),(1076,5302198277),(1077,6107602949),(1078,12281241623),(1079,127007083274406),(1080,136905372795073),(1081,188421),(1082,98959805005829),(1083,132506722296015),(1084,6912770084),(1085,843781),(1086,495452590436900937),(1087,6510305340),(1088,8892375584755768672392),(1089,9445818439364976648352),(1090,1826878),(1091,120409812099222),(1092,127005875314838),(1093,6510305342),(1094,5704884297),(1095,127008492773526),(1096,306275564543836180),(1097,6510043167),(1098,106115422920868),(1099,9445818439365110866080),(1100,932357836096700611),(1101,7584145444),(1102,831929559901820997195992203296),(1103,647230),(1104,1826926),(1105,6510207008),(1106,1957950),(1107,113262516822174),(1108,16118431025925765391112385215990906884),(1109,132506654941295),(1110,106115422937238),(1111,596759038692803501859083255964),(1112,6912786470),(1113,5167816745),(1114,1884165),(1115,6912983119),(1116,7584145502),(1117,252231819259576340),(1118,925788),(1119,436899746759024669),(1120,802861),(1121,508960090515644448),(1122,34088820318234),(1123,8892199942722308874400),(1124,9445818439365111021737),(1125,7583703087),(1126,8781695141206379839646),(1127,2693476858882863341588),(1128,2693463348083981230100),(1129,4464440855001540362265),(1130,128655075156022),(1131,72542412185389879429365798),(1132,8560329682332281020552),(1134,7248552027),(1135,106115422937254),(1136,59380205264969),(1137,7584178268),(1138,954862637811957911),(1139,876636),(1140,9445602257235134496829),(1141,819747501359702073),(1142,7584178244),(1143,1548401),(1144,117110941851805),(1145,4169374020661116190724),(1146,876612),(1147,12148047979),(1148,7181402172),(1149,954870333856481429),(1150,508966138030923824),(1151,508967238280945737),(1152,279255616248537126),(1153,831929559901807478700528697376),(1154,7181082669),(1155,7584178270),(1156,1044962120432017571),(1157,1071983718196240547),(1158,1248973776296091386660318682958286283830509572),(1159,50583239802953),(1160,252230719546662932),(1161,1035928530884771990),(1162,58337718303922412007571614),(1163,1548380),(1164,60480052191267),(1165,508960090515800137),(1166,495452590436704297),(1167,633898146676333506727967891529),(1168,9445746381770938777753),(1169,6174498869),(1170,122059079803039),(1171,382838957366747161),(1172,1008919577906888800),(1173,6308716599),(1174,7181492318),(1175,9445818463005818880111),(1176,23575750731575332442406918),(1177,140754200436967),(1178,131957100691550),(1179,7584178212),(1180,50583642480713),(1181,12281823271),(1182,50583642480708),(1183,1071984270166532259),(1184,46734613487686),(1185,50583239729172),(1186,12752183335),(1187,62128581681225),(1188,62129319878729),(1189,7584202832),(1190,6510329885),(1191,136905372475561),(1192,59380540809289),(1193,1004408282839204014),(1194,72240328331501648645210266),(1195,127006345191593),(1196,11953976594708134690852),(1197,130857387548838),(1198,819754099503210553),(1199,72846562326919315621159088),(1200,6510010399),(1201,864790095776915513),(1202,2190737947072354134568794595860508),(1203,1548396),(1204,123159933780061),(1205,126458065084500),(1206,4095600572761775923226),(1207,1153027620231053373),(1208,50583239802957),(1209,77380144857966264442167465),(1210,7584178236),(1211,7382769755),(1212,188180185373013794954013704196),(1213,12752183319),(1214,671067132951470088),(1215,136903425523796),(1216,59379802611780),(1217,463903200903503897),(1218,30789882757149),(1219,6510329873),(1220,252230719546564633),(1221,499930348655099951),(1222,3468397758508429402131),(1223,6174449693),(1224,6509994013),(1225,109958746873863),(1226,1703910586891928834940339568640004),(1227,1582216135013560243774555336785924),(1228,9445818463007428960337),(1229,32439351566358),(1230,58830784749609),(1231,14315182361286778421252),(1232,2292152469156490527147413066530820),(1233,53882177216562),(1234,14955518880508028857597636092471934980),(1235,569483248557709473859642834972),(1236,283757564930498568),(1237,7248502869),(1238,53332421550153),(1239,14351949740946371952644),(1240,963146972382850174830203944964),(1242,1080990369439408224),(1243,29319919527904218072530948),(1244,1801489334609272867),(1245,1085496718383702214),(1246,1958111),(1247,59378191736873),(1248,4464382312055480664084),(1249,360328106927792153),(1250,2693476862731758125081),(1251,508957341132595268),(1252,106115422937111),(1253,59380205002793),(1254,7181082665),(1255,59379332751396),(1256,6044420523312590522178867751460883),(1257,3579091728801565548576),(1258,6510313551),(1259,14315177848892333588552),(1260,132043682994921191422674445203847115751428),(1261,60480052076579),(1262,106115154436265),(1263,136355146301539),(1264,30789077336081),(1265,14462751801482010001480),(1266,927837192025522216),(1267,1116927346164015145),(1268,128654940856372),(1269,1080992568462663776),(1270,1053965465556934752),(1271,127008492822678),(1272,12212095882857438904326),(1273,132507124949193),(1274,46734143701000),(1275,53332018683957),(1276,67098371689953669362745369),(1277,5608490272739909836808),(1278,10182981076687983411221),(1279,855784545788952600),(1280,14295171096),(1281,7121267470150010355764),(1282,499942994246705177),(1283,876580),(1284,8892344059559652171936),(1285,91882494613610099357548552),(1286,7583785013),(1287,927840490963058740),(1288,77380144848943669944123561),(1289,7248240685),(1290,483373),(1291,7584178238),(1292,30789882683409),(1293,34088820293677),(1294,104457228713991),(1295,6510313489),(1296,900763910636969992),(1297,900829332249911304),(1298,30789882683399),(1299,1071983718196240559),(1300,14697709585),(1301,62129588314185),(1302,62129789313065),(1303,7583785007),(1304,7584202769),(1305,436900847075713049),(1306,50583239548948),(1307,8634085131779922862176),(1308,382846105198862361),(1309,103366241099939),(1310,3959857193),(1311,7583957040),(1312,925713),(1313,1116998272918429749),(1314,1342130966160039973),(1315,113261980008606),(1316,77380144857966262831554733),(1317,7584047183),(1318,13422329873),(1319,1085496718383702182),(1320,136355213410394),(1321,6912958543),(1322,8855491120852114341973),(1323,270246767524782099),(1324,94569275646117),(1325,30790016974879),(1326,7181443163),(1327,14462675234789779685392),(1328,5503361059),(1329,1080990369440235622),(1330,131405465313438),(1331,15906717853),(1332,117110606307481),(1333,6510256188),(1334,8892375574860164022408),(1335,1724175665335251888982071854546948),(1336,1482859),(1337,72846340961471986796920994),(1338,7248601156),(1339,1751954682080706564),(1340,6862999526923884249145),(1341,7047376899518871273608),(1342,14352066847730554765318),(1343,132506923622601),(1344,69521056871586679282237592),(1345,50583239802930),(1346,252231819058208793),(1347,30790016974895),(1348,12282282137),(1349,7248240693),(1350,1035932928931324066),(1351,7584096335),(1352,4464494904794943995929),(1353,6510305360),(1354,188185324230183448801647394820),(1355,7584096341),(1356,32439351566374),(1357,1071983718733037726),(1358,113261980008599),(1359,128654940938292),(1360,7583998029),(1361,106115422937241),(1362,270367),(1363,1008908583192854624),(1364,77380144857966264442429647),(1365,12684370005),(1366,131953878474810),(1367,837761893560393765),(1368,16108011712),(1369,127006345191599),(1370,18611342128974990463307539328226426886),(1371,7181443157),(1372,1071984270166646959),(1373,131956831846452),(1374,1008908583193346100),(1375,1053968770869878868),(1376,88255385108873683681992741),(1377,72846562344937564031951017),(1378,98967321247761),(1379,131956831862838),(1380,131956831617048),(1381,1085494517682479270),(1382,269893900405549592242462785540),(1383,15454121343415196740905966772840087556),(1384,864791194214801465),(1385,112163139592373),(1386,7821878900598222798888),(1387,8781695141206379913374),(1388,4464440851153048338457),(1389,4464440851152175808532),(1390,8523395661787611512982),(1391,16108044380),(1392,1541591888941272553707278082113540),(1393,113812272791734),(1394,1076489519061254295),(1395,1040440928283123895),(1396,113262651236535),(1397,127558852468905),(1398,132506654793897),(1399,130857387450534),(1400,127006948999314),(1401,127007083389097),(1402,77379554490089513994952861),(1403,8892371081156141301896),(1404,9445602261084499468448),(1405,112712626946228),(1406,2210975783881976580234393904267268),(1407,1947341606001797800579367948124164),(1408,128657894572224),(1409,123159530963037),(1410,7181205540),(1411,1035930181091246174),(1412,14315015703909229527044),(1413,131953878335546),(1414,61662338099341986142355612),(1415,131956831895610),(1416,112163139526820),(1417,990912328102305951),(1418,105565599989821),(1419,72846562344933714600403120),(1420,16107700316),(1421,1053968770869657662),(1422,126455917600820),(1423,4464575970687882510377),(1424,819738703185780789),(1425,16108044348),(1426,1116994974249844828),(1427,113262516879511),(1428,1044962120969011358),(1429,59380809244745),(1431,128655074820150),(1432,382851052867067929),(1433,737844302162181460226912567322),(1434,62129789599789),(1435,1080992565913108574),(1436,954865382094250042),(1437,1008922877246545978),(1438,1080992567657357396),(1439,122059616534686),(1440,1080987070099226717),(1441,1080992566852051016),(1442,55012766376997380338499636),(1443,8781690621113876734121),(1444,959372836052836505),(1445,74962034712087604405026876),(1446,864791195288543289),(1447,1116985074618114085),(1448,954862088324022309),(1449,136355146301549),(1450,4888650045273936068615042003173552),(1451,1080992565509455924),(1452,46734747705364),(1453,8855256909476933795897),(1454,1080987070099832890),(1455,864783497633407033),(1456,3323194890705046176260710890452920916756365330),(1457,837769598329520182),(1458,544964694386090003),(1459,53882177077267),(1460,61662338058802992224895112),(1461,136904701305001),(1462,12886433898),(1464,105565666418781),(1465,116561118208091),(1466,128657491075162),(1467,1941564),(1468,123157852536928),(1469,8265096218100487651410),(1470,102814538612760),(1471,136905372786781)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2440369,get4 s2440369 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2440369 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17d2057c0af1505 0x2bc06a829714ee 0xf7c31a862b0ca2 0x181c22a8231028a) (w 0x271a057c43f0dda 0xa5e40a837b12d2 0x102397c5ff0fd5 0x10607e80f90832)) (q (w 0x1dfc30589d515f9 0x18544b08325129a 0x1a4401a871b0daa 0x5400b80190d62) (w 0x281432040f989de 0x108c4a685351152 0x134c0c186108847 0x6402286e50d86))) (q (q (w 0x283a0c1c015002e 0x11440d4829f0566 0x115422e82f90186 0x1c6c36a837b0c16) (w 0x13bc00a80170032 0x107c26a86e88a6b 0x8c40c186bd0106 0x239c303860b0d9a)) (q (w 0x6400a8691006a 0x1af220fc961002e 0x1b562dc81838306 0x16f20c1c0830305) (w 0x8a443088fd140e 0x1b142cd8609045a 0x12f44208081109e 0xd44b0841f0976)))) (q (q (q (w 0x60c36a86b10d22 0x60e00b8019002a 0x5430a84d30d85 0x1be220fc019002e) (w 0x1c6c4f280330906 0x5c00c801508ea 0x2202362c47f0d96 0x11d407545598ab2)) (q (w 0x15643628a0f0906 0x6400b8015007e 0x1b942a345598dca 0x5c00c8015008a) (w 0x15662ac87008d8b 0x1b142ab89ad0eed 0x6400a84750e36 0x24a423f86cb002e))) (q (q (w 0x1b844a846c588f6 0x1b2c23a871b0d7a 0x5400c855908fe 0x3ac35b4559802e) (w 0x291c36285590aa6 0x5400c84750906 0x10c36e40eb802e 0x1566440883e8aa7)) (q (w 0x1ade13c855b12bd 0x1b1600b80150d85 0x5415488a1167d 0x225a154c019002e) (w 0x283c5238a09122a 0x1c6c1bd843f1662 0x11f423885030df2 0x1b2c00c8017002a))))) (q (q (q (q (w 0xaa441f861d08f2 0x6436284e10eee 0x275449884f88553 0x125c2768b3e8a07) (w 0x14cc2fa44ed8552 0x195c54d80b50d7a 0xd4309889f0b4e 0x6400b80150d62)) (q (w 0x20fa15dc2b90576 0x16e42d686bd15ee 0x5c00a803f0dca 0xc7c35a45338032) (w 0x1acc3008a5b0576 0x5400b801909da 0x283c523870504fa 0x1b342db88488577))) (q (q (w 0xd430085fd0d6a 0x5c00a86b10d22 0x9f415d8a850032 0x13b43598a470e0a) (w 0x24a400c8017002a 0x1b7215dca0f0552 0x283c15d82d3148e 0xd9c00c8017002a)) (q (w 0x2d2429a42bb81d6 0x120436582a91252 0x60c42444ed8576 0x120436584ed0d6a) (w 0x6400b8a470e0a 0x60e1548929002a 0x2a6c4cf80bd0ab1 0x14cc44586410d66)))) (q (q (q (w 0x212418f85a71316 0x1a4401a86e5050a 0xb644b086b1007e 0x291c38281830df2) (w 0x24a400a8019002e 0xfe07583670552 0x64c1a888c70c3d 0x185407c831d11e2)) (q (w 0x24a40758a470e0a 0x1ad418581830552 0x5c00a82bb007e 0x13541d340f98032) (w 0x24a401f86b501f2 0x6400b80150552 0x17fc366403f8e02 0x26a438f842281f3))) (q (q (w 0xb8430886150b76 0x1be42698929008e 0x11dc36184710d96 0x1ac4348803508e6) (w 0x279400b8019002a 0x60e0758367007e 0x17bc48e860f163d 0x79436e42a98be6)) (q (w 0x16e4201853c83cb 0x43407c42bb916e 0xc9c15d8644874f 0x10c38281cf064a) (w 0x543588035063a 0xfc4f28019002e 0x6ac36e4403883e 0xfc42989e48357)))))) (q (q (q (q (q (w 0x1bd437281aa89db 0x6ae00c8017002a 0x134422b84b709bd 0xaf400686bf0156) (w 0xaec2f885170c5a 0xb5c0e782a9123a 0x59c4ed84ed0356 0x1ac434880350c1e)) (q (w 0x3ac1b3803f13ca 0x6400a81830e36 0x3e201ac403002e 0xd61d38035125a) (w 0xd435a82b103c9 0xd9c00c8017002a 0x1c0401f89e501d6 0x3ae1eb8454806b))) (q (q (w 0xd435e804503cd 0x3e600a8019002e 0x107c18e831f0aa5 0x6400b80150d6a) (w 0x5240d98a948307 0x239c503850f0e1a 0x29cc2a686cb0db2 0x1ac434886cd0b9a)) (q (w 0x1af401f89e5008a 0x6402182e5006a 0x2a52021c015002e 0x18242e9814907b2) (w 0x1ac434886e1117a 0x16fc0108a2d05ca 0x540c1831d0086 0xd435e80170032)))) (q (q (q (w 0x3e42d3803f13ca 0x17fc0c14015883e 0x662c58606802f 0x5400b89cd0d99) (w 0x237200ac03f13ca 0xdec3ca40178b1e 0x184412786148043 0xec0518728806b)) (q (w 0x5144ca403f8072 0x6bc00480650542 0x1165a380148087 0x11ba07cc39910cd) (w 0x171400a400f801e 0x153c52741838b8e 0x86c52741ab83c6 0xc34197835283cb))) (q (q (w 0x17fc0f2857c83cf 0x1bc2ce85e707c6 0x22c00a41e58b7e 0x23c40df408b811a) (w 0x6fe578836a811b 0x255a044c0890115 0x6fc044408b95d2 0x6fe04683f107ce)) (q (w 0x86e2a78279040d 0x69c10d857b0b41 0x17e40df81dd0376 0x69e04683f107e6) (w 0x6fe4128937104d 0x2492127c5a91079 0xe6c24a417982f2 0xb643d042a188de))))) (q (q (q (q (w 0xcbc00a42a98fc2 0x150410085488563 0x7f610181fc8403 0x2ca2101c4d5102d) (w 0x145c4d142bb882a 0xe6630e8af486cf 0xe9e3ed892b0fd9 0xf5e2dd83210c25)) (q (w 0x182c041859b159d 0xdba1f1c1f10c12 0x11541bb80cf018e 0x64a1b7c43f09a2) (w 0x47c549415182a2 0x24d208fc817102a 0x13644d041938bfe 0xf9e18e895686ef))) (q (q (w 0x209a1f8c9391021 0xe944064403852e 0x24c19e44159022 0x17244ad441f8122) (w 0x143428981d689bf 0x17042e1801489db 0x45405580d88a2f 0x37c04440d98226)) (q (w 0x86010879681bf 0x1e2a299c27115f1 0x9ec162453588fa 0x22b407b813684f7) (w 0x8cc17b860101f6 0x1ae1a6827b00d6 0x3de3d282df0a69 0x27fa119c5850f69)))) (q (q (q (w 0x258c19587a505be 0xba43d4427b92ba 0x169207bc0f704f6 0x9ee1f9823b07da) (w 0x2a2407f80fb05e1 0x64430e835685e3 0x97412985e48a6b 0x306060808884a7)) (q (w 0x1f143cc88651029 0x260c411425d8f5e 0x1ebc3cc87eb0fb2 0x154e1bd880c8a7b) (w 0x1502101c2031029 0x186c3f64559873e 0x27b4415457b93d6 0xfc625583f08b17))) (q (q (w 0x2b7218bc3170699 0xccc2a382bb0586 0x17fc41c42bb95ce 0x170e48b83508a8f) (w 0x1fe03e807f0b79 0x149a091c12310a1 0x11362f78607089a 0x17e600a85c91199)) (q (w 0x22e426b8a2f06ed 0x172e2e585f88c37 0x1e622fcc4d51045 0x4da348c7970dda) (w 0x7409b401b8036 0x2a60548088803b 0x22206ec0dd0111 0x4b404441038206))))))) (q (q (q (q (q (q (w 0x2260708088825b 0x142a070c12d0181 0x17cc344412d8316 0x2bc26841378bde) (w 0x1a2626c8a32815f 0x1ac626c8aa509f1 0xf3a359c0170fe5 0x33c22b43cf83e2)) (q (w 0x2ab44d546b58982 0x91432046bd8fd2 0x10a447f85d907f6 0x6bc09b8a608d7f) (w 0x1b0e48787e6826f 0x1fa4255843f08fe 0x155c3f5847b0fda 0x17f43f546c588ea))) (q (q (w 0x11ec3f646cb8fe2 0x1fa2366c44b1672 0x174458586cd08ea 0x1b562a588708d9b) (w 0x1f9436286cd0fe6 0x114e29184528d8b 0x1fd416c84810f21 0x187444b46cd8d8a)) (q (w 0xb4c4c246dd8322 0x16e443e46e184fa 0xb4c13e8a5a8dcb 0x1f4423489c08dd3) (w 0x1bd63de86c50fea 0x12237ccaa50309 0xf6c22e83b501a2 0x26bc317863507c2)))) (q (q (q (w 0x23840da81b7035e 0x1c061bd85ef0a56 0x133a382ca5307c5 0x72267c8b70b72) (w 0x6a2dcc0bf02e2 0x22520b8c5b902e2 0xbdc12b81a5046a 0xcac45682c502e2)) (q (w 0x178a0b8c30b04a2 0x1c211ac54d0866 0xd441a7818f04ee 0x1e7a12bc61d15a6) (w 0x8cc16a85b98b0a 0x244c24380ba85ab 0x2c441ab81bd02a2 0x17ec037831504ee))) (q (q (w 0x155c30141bd8c32 0xcac30c893308ea 0xc5403081bc890f 0x11d4540406180de) (w 0xb140308a59037b 0x1cdc30c8933090e 0xb6c54f82e116a6 0xb5446a85b90466)) (q (w 0x2ba417d406187ca 0xb742418b5285ab 0x121e2c2880e862b 0x2a7a38dc5851035) (w 0xc560308233062a 0x20ca38fc48300c1 0x16142cd8781079e 0x20fe2c2882c8eef))))) (q (q (q (q (w 0x214e20684810ac9 0xb5442983410555 0x2a2417d8a8d0342 0x214c1a182aa90a7) (w 0xbec5448a8d0342 0xf9403087370afe 0x1c7c5a982d711aa 0x1042429c3150466)) (q (w 0x30c06e845906da 0x120456e8051023a 0xbc40f48b75087e 0x2ba407d8a8901fe) (w 0x29a438d834910a6 0xb5c46a83e50686 0xc54119871f16a6 0xd041b4411d80c2))) (q (q (w 0x222c423434395a6 0x2dd44b4843f08aa 0x29a438d82f108fa 0x2ba408e82350686) (w 0x3ec0c1857f063a 0xb5c46a83e5062a 0x184119871f16a6 0x235417d873710a6)) (q (w 0x8cc38f8b5305ae 0xb2c1cc406180c2 0x1d3c524811d80e2 0xf1c08e43158c3a) (w 0x10d420d84e31492 0x166c364411d8c3a 0x3fc44443438b0a 0xe7c1d080408693)))) (q (q (q (w 0x86e0dd821a8083 0x17921b4c2870a39 0xe660c1801504e2 0x10460c185590205) (w 0x18740c18aa90731 0x38c53d83508733 0x12bc05740e395a6 0x106e36a8736815f)) (q (w 0x173a28ec5851065 0x2262206c5e5081a 0x40c00a839d0706 0x277416380a5020a) (w 0x12bc49c45cf811a 0x1d3e238871b0e3f 0x211e5ba8977107e 0x1e0438587190fe1))) (q (q (w 0x214e2c285990e92 0x9bc5a383b70bcd 0x5d400a818304aa 0x2b2c2a689571112) (w 0xd1c2f343b783c6 0x3c11a84330c42 0x7ac16188a708fe 0x24240bc81830a8a)) (q (w 0x1cdc163854d0736 0x41420841798afe 0x15341cd890902f2 0xcdc16341798e6e) (w 0x5e60bc848683d7 0x2dd207cc5c501f1 0xb3429f888712ee 0x1cdc0c181050b4e)))))) (q (q (q (q (q (w 0x14fc164423587ca 0x11bc39b8183020a 0x41411a883f09ce 0x5211ac7370306) (w 0x139c272850107de 0x13a44458b74866f 0x20fc163831d15d2 0x1cdc2bf846f066e)) (q (w 0x104601a8342866f 0x182c0bf83e109e6 0xd3430e82f9107e 0x98c0be813f06aa) (w 0xfdc0fc81110226 0x7141618015008e 0x1524513823300c2 0x41407f85b9005e))) (q (q (w 0x5e439b833701da 0x520bcc3e5046a 0x15220bfc4e509ce 0x2b9c1f242358586) (w 0x19e03382c382f2 0x5e403386f10589 0x6d412140678586 0xb0e20d83e482f3)) (q (w 0x334305814311a1 0x95c54f40cd860e 0x1cca20dc6e1066f 0x16d42dc87f10322) (w 0x9c44958611140a 0xeb2219c7370c3a 0x14065ba84e78c02 0x227c219831f09b6)))) (q (q (q (w 0x121c119806711aa 0xfbc21c854f0a9a 0xd0a219c7370afe 0xfbc21c84330836) (w 0x19c46a85990afe 0x108a20dc737047e 0x135c43486110b36 0x1c22211c07700f6)) (q (w 0x135428044338e92 0x108c1a1894d10b6 0x8cc2cc841b107e 0x153c11f854d090e) (w 0x141c1a9441b8e6e 0x18741f7843915a6 0x2584374883f153e 0x19c46a857f0836))) (q (q (w 0x10ca20dc73704e2 0x13641a180530b0a 0x18542cc87370ba2 0x15b42194423913e) (w 0x296c1a180530606 0xcb444f83ad050a 0x174411f841b063a 0x19c46a85310b32)) (q (w 0x106e39b854f00c2 0x1c22280c157067d 0x1e0428089010396 0x17441d685850e92) (w 0x106c03388d50a62 0x1cdc2a7823300c2 0xe2438d4501863a 0xc2c2dc8b490566))))) (q (q (q (q (w 0x6a42928a9f008e 0x9142f9827d03f2 0x121c54381cb0486 0x20fc1d0811c8713) (w 0x15fc26e896116ea 0x151603388d50e6e 0x17443c083890865 0x184c03388d50a62)) (q (w 0x5418e86150a8a 0x106c280832f0306 0x153c11980610a9a 0x103c18a45018e6e) (w 0x140208ec435023a 0x1d3c5ba43158b0a 0x103e39b854d090e 0x10462cc89610821))) (q (q (w 0xfdc03388d5129a 0x20fc26a840f107e 0xeb2207cb75081e 0xc9414286130712) (w 0x12cc2e14389950e 0x18740c583890686 0x166426a84db107e 0x1842a6806711aa)) (q (w 0xc5439b854f0466 0x103c00a815716ea 0x1d244f843158836 0xd94200856b0786) (w 0x182c09d84a30942 0x2ad21b2c0530966 0x9f4021860502d2 0x1c6c5a48a9f1696)))) (q (q (q (w 0x1c2c2cd89410c72 0x101450285b50b72 0xd0c03b807b07fa 0x184449583ad06ca) (w 0x14c42cc85d1006a 0x121c2fb806711aa 0x153c11980610a9a 0x540ab8b750e6e)) (q (w 0xc5618a841b081e 0x19c46a892b09cd 0xc7c2734365862a 0x14c42e881570866) (w 0x8cc03083150712 0x235439b854d0a9e 0x10162c2878100ce 0x10cc41f860110a5))) (q (q (w 0x541fb8545023a 0x16143c084050306 0x7c1c4836509a6 0x8cc030841b062a) (w 0x17442bf854f0a9a 0x19c46a85310e6e 0x4765438422803f 0xc7c41f853100c2)) (q (w 0x19c46a83ad050a 0x20fc298811c862b 0x23541d68285063e 0x1c9c00a411d80ce) (w 0x60c2a083a106cb 0xe6430083150e6e 0xc562bf8737003e 0x9c42f3841d1525)))))))) (q (q (q (q (q (q (q (w 0xe6441f831516ea 0x1cdc0c1857f003e 0x1cdc00f8876862b 0x104218ac315002a) (w 0x1354256894d13aa 0x101603388d50733 0x15640bd893f0261 0xfac0bb8b1309d6)) (q (w 0x6242408409087a 0xb6413c85b90bce 0x235439b857f00c2 0xc54048801f00ce) (w 0x5dc300811c82ef 0x4762028b7509de 0xbdc10e81a50a85 0xc7c1d6830d025e))) (q (q (w 0x1e041c48709063a 0x9dc2c280710e92 0x8cc030843b0872 0x18744b985e30bca) (w 0x17442bf811d107e 0x19c46a85310e6e 0xc540ab808f003e 0x176c21c81e6823b)) (q (w 0xd0a097c18b0c3a 0x2dd426884db028a 0x182c26582cb0e36 0x142c2f684a904ee) (w 0xeb42698325025e 0x15fc42486110c26 0x18742d381570b32 0x19c46a818b0e6e)))) (q (q (q (w 0x7e08e8315003e 0xe645ba884909cd 0x4742d3806711aa 0x7e1f2801f107e) (w 0x7e00f82c316a5 0x220a033c71f16e9 0x2dd426e870505f2 0x2f43a487811066)) (q (w 0x184c2d389730b0a 0x7c343857f0c2a 0xc7439b861d0bee 0x1cdc13c861d06aa) (w 0x156c4238486823b 0x2c5c2f685a7017a 0x18742fb801f0afe 0x1472097c73704f2))) (q (q (w 0x12cc4c74177803e 0x235419a83ac8587 0x1a1c1f183270646 0x94c10642cb82ee) (w 0x42106c2790afe 0x2f45ba83e30596 0x17dc3438737041a 0x1d9c0bb84cf05d6)) (q (w 0x16143c0896f003e 0x10ec21a804f002a 0x9e423e861d025e 0x4be08e818b0e6e) (w 0xcb413986310e09 0x1c400a88a709ba 0x2f421c843516ea 0x169c3c08973162e))))) (q (q (q (q (w 0xbac3098615021a 0x1a1c2bf83a3009e 0x17dc0bb801f0ece 0x1cdc13c847d0c3a) (w 0x10ec508420d863a 0x9cc106848684e7 0x4740c5818f025e 0x1cdc30e857f04f2)) (q (w 0xd0c0668336823b 0x97c308861302ce 0x103421c85a7047e 0x16642bf85ed0bca) (w 0x5dc26787370c3a 0x11f42dc801f0ece 0x107429289c2819b 0x194c1468b66825f))) (q (q (w 0xd0c02988450c96 0x1844309853702ce 0x73409785e30b4e 0x234c0fc8197039e) (w 0x11c2b280cd04c6 0x1a1c2cc857f0746 0x1cdc30e84ef0bee 0xbac119847d0b72)) (q (w 0x1843b38177099e 0x11e424340cd803e 0x9ca066c11d019a 0x13f208ec61d04f2) (w 0x240a097c94d0cce 0xf3c32084bd0d52 0x20c3c1812f09b2 0x12f40a0860a825f)))) (q (q (q (w 0x1e040978aa5079e 0x1cdc2e885850b36 0x1e0c1d186870b32 0xbac066883f02ee) (w 0x4be0bb801f0ece 0x5dc00f87670dc9 0x194c16c8114839b 0xbac29b86130752)) (q (w 0x8cc03088ce841b 0x8342d385e704f2 0x182c27f8145083a 0x2f425e818110b6) (w 0x135426c8b750eee 0x17dc34387370afe 0x1e0400f876705d6 0x121c0418585039a))) (q (q (w 0x5dc09780cd107e 0x1a2430087528303 0x253430a877710a6 0x1a1c2c281cd0302) (w 0x33441f848705d6 0x7c3b38177025e 0xc7417d88d48303 0x33441f861512c2)) (q (w 0x1a1c3bb81810b72 0x253400f876705d6 0x1b940bb80cd107e 0x4bc243801f0ece) (w 0x218c38d41cd82ee 0x2a7c3358ac11692 0x264442d8a5f0ca6 0x166c1a188530f02)))))) (q (q (q (q (q (w 0x20c26c86130b0a 0x166429c85370726 0x33441f848705d6 0x7c3b38177025e) (w 0x8360e681810b72 0x5145a489430e35 0x216c3058a9f075a 0x13641a184bd1322)) (q (w 0x20fc24385990106 0x16e40bb812f019a 0x73410684070302 0x33423a8b52819b) (w 0x135423d883e825f 0x7c097855716ea 0x19a097c0cd16a6 0x2d4c38d801f0aae))) (q (q (w 0x11fc5a94067819a 0x19c2434177819a 0x3345a9847502ee 0x12f4305406787ca) (w 0x1c440638a7682ef 0x1f043c688e10626 0x11c423c847d0f86 0x1d7439286e705d2)) (q (w 0xdba0c0c7cd0b1e 0x28ac3eb41cd895e 0x8ce12f8b26841b 0x137a11fc5ff1049) (w 0x12b40cf4273838a 0x2b6c4368ad8833f 0x35c00489d0851b 0x25a430087228597)))) (q (q (q (w 0x1eb43cb87c305b6 0x29c40a54315896e 0x120c5b583150bfa 0x11ec23a89690aae) (w 0x25a45bf8556862b 0x25a219bc47b08ea 0xd0e23d84750bfa 0x1804362884902a9)) (q (w 0xfdc325436f92d2 0xb1c5598105002a 0x285c483831d0646 0x1de42ab8497145e) (w 0x25a430086c50e82 0x52c2d4836f062a 0x11ec19b8b410686 0x163c303831588ea))) (q (q (w 0x47a19bc47b105e 0x5c408411f927a 0xdbe2148a928687 0xe2623f83370686) (w 0x47c1c4837b1039 0x11ec18a83370686 0x100a08fc47508fe 0x11fc404847b08ea)) (q (w 0x17f439b411f823e 0xcde18a811f0c0e 0x20921a1c2ff124d 0x23f21c4c8270b52) (w 0x209a1c9c2650b2e 0x79a1ccc7f30c02 0x40407041e78316 0x209c26a882e81c3))))) (q (q (q (q (w 0x5040a28114875b 0xf96289876287c7 0xbea05ec54f0179 0xd82201ca89151a) (w 0x11f43aa436186be 0x1de417f827f1522 0x2dac3b04405896e 0x155c16d83430eb2)) (q (w 0x12443aa43438896 0x9fc1518343081b 0x344206434385fe 0x1dd420287890686) (w 0x248c25b84af0ef2 0x10162fe80668687 0x11c43b8440d9516 0x21fc3bc8343081f))) (q (q (w 0xd0e17f840d0eea 0x248a208c56900cd 0x1f4094441b862a 0x5a40cc84c48847) (w 0x4840914433893a 0xd0c22f88c50422 0x48620d87130ea2 0x48e1a78afb02a5)) (q (w 0x117a0a9c4111515 0x10cc42e4211948a 0xbfc3058a8b04fe 0x2314211819c8823) (w 0x17d4094815f08be 0x2a2c13f844f0196 0x12bc06482ff0c16 0x194433d82cb1666)))) (q (q (q (w 0x2984315863d0cc2 0x9c1a1827f0cc6 0x182c0a38a8b07c2 0x15a417f82a705fe) (w 0x67613f8a8b00ce 0x3143a88a771611 0xd0c2fa819d05be 0xf8401384610836)) (q (w 0xa9c30581471516 0x18aa062c27f05fe 0xf841a186510cc6 0x67617f860b1516) (w 0x109a165c49d14a1 0x2c4d2849708e2 0x18f433d82cb1666 0x35c16f881f0cc6))) (q (q (w 0x31422780b1033a 0x106c1a180670ad2 0x2a2c1f0802708c2 0xbfc153860b028e) (w 0x1b7459040c584fe 0x3dc16987db0fa6 0x9ba06bc28f05ba 0x62c08e8015009e)) (q (w 0x9e457483550246 0x178c2e080668247 0x10d430e8a8b0afe 0x20544cb849a828f) (w 0xb7c54889890e72 0xa41a1827f0d22 0x8bc17f860b07c2 0x269a0cec0c51516))))))) (q (q (q (q (q (q (w 0x148417587210a9e 0xc8c4f389970642 0xb7c4c486b90936 0xa420d834304fe) (w 0x8bc17f860b07c2 0x18e2137c0c51516 0x1e64153c4b30822 0x674225826f0e3a)) (q (w 0x182c1f0822f080a 0xa41a182ff1516 0x1ee20cec3f7018a 0x145c0da85e904f2) (w 0x12cc4cb81211076 0xf8411784051052 0xbfc545860b0afe 0x24406280290686))) (q (q (w 0x67420d875107ee 0x187421a814709de 0x51e05e8b4e8243 0x18e459984b311f1) (w 0x1c340b481250cf2 0x6bc1b3850d0bea 0x153c4098837036e 0x20a451e87b90ab6)) (q (w 0xbfc13f8751028e 0x314014841b0686 0x18e403d8410824b 0x2a444c4826f0d72) (w 0xa41a1827f05be 0x8bc17f860b07c2 0xa9a03dc0c51516 0x182c1f080290686)))) (q (q (q (w 0x314545822f05fe 0x51c05e8798828f 0x106c03d871d0f16 0x1ee27781250ade) (w 0x127400381531665 0xa8c22786b9028e 0x8bc31e867b09de 0x2a2c1f085210bea)) (q (w 0x31401482ff0c16 0x3da05ec27f0686 0x18741478b210246 0x49417e80bc824b) (w 0xbfc172860b0ade 0x4a2092c07b0242 0x198400685f5088a 0xa431586390a42))) (q (q (w 0x82453281570b32 0x15fc4b9811d009e 0x9e43a8861d0352 0xd6426641538f72) (w 0x6763a88029001a 0x67432f8a850251 0x12a406183d10962 0x66411081530c1a)) (q (w 0x1f8c19d831f08be 0x295c15180d1103e 0x1ec09287a31312 0xd0c20d80c50242) (w 0x17d20cec2ff04fe 0x1ae4006849d0a22 0x54c306819d0c72 0xc7c22f81990442))))) (q (q (q (q (w 0xa41a187e30676 0x1ec09084ef018a 0x34452b89890ea2 0x1e8c17f827f0546) (w 0x48a0a9c1250836 0xb440a941238c3a 0xb943dc81230fc6 0x1e8c03d8121051e)) (q (w 0x3140da841b024a 0x1b641658b3280f7 0x14842fa8b53035e 0x20c44c8863d0cf6) (w 0x8bc014834304fe 0xbfc30583e1018a 0x48620d807b1516 0x6bc59988930251))) (q (q (w 0x18f435c86610cf6 0x9fc16f89890c56 0x31411780290686 0x2a2c17f860b07c2) (w 0xb7c091ca570db2 0x182c4b4844b0f32 0x1d040a3412585fe 0x484206812510fe)) (q (w 0x48a03dc2ff00f6 0x1e840a382df1522 0x9fc03d883d0e9a 0x1ee506841b05fe) (w 0x51c41382ff0da1 0x26ba090ca0d0e9a 0x127435c812900f2 0x117c4628199016e)))) (q (q (q (w 0x17d407b8897063a 0x6442b78521017a 0x9fc14784ef0c3a 0x198431a812100f6) (w 0xf8411783430c56 0xa454582ff0c16 0x1b645b040bd818a 0x1e4003874110fe)) (q (w 0x57c1084005800a 0x2ccc05b812900fa 0x18ac330827f0db2 0xd0c014863d0cf6) (w 0x8bc17f860b07c2 0x4a2003c0c51516 0x66417682f30646 0x140a380070012))) (q (q (w 0x19ec05e85210bea 0x9fc315863d0cc2 0x31411780290686 0x2a2c17f860b07c2) (w 0xc7417d80d6800b 0x12f409e82fd05de 0x9fc3058121000a 0x8da002c07b05fe)) (q (w 0xbbc30e8191063a 0x4e425e813d1062 0xbfc13f828f05ca 0x1f620d8a0d107a) (w 0xa8c2fa844f13f9 0xc7c0da852105c6 0x1a0c328810904fe 0x1ec002807d0c56)))))) (q (q (q (q (q (w 0x182c1f0822f0686 0x3140148a8b05fe 0x104400385f4816f 0x106c3a8827f0a42) (w 0x8bc01483430c72 0xbfc30583e1018a 0x2dc22f81991516 0x31417f860b00fa)) (q (w 0x1a002c00500f6 0x14402407b893a 0x66403d407d8836 0x182c062845f118a) (w 0x242b0407b85fe 0xc8c3988147000e 0x148433085f500f6 0xa41a1827f0c56))) (q (q (w 0x182c1f080c5045e 0x1e0028a8b05fe 0x290c18e82fb0f25 0x4f417e82ef05be) (w 0x14305827f000e 0x1603e82ff0836 0x62c2828517162d 0x1ee44e84f8800f)) (q (w 0xc0c18083e515c1 0x1f63048861089a 0xb2205bc8cb04cd 0x1dd205ec54915ca) (w 0x288c2a440c58bfa 0x26404f85bf0a9a 0x486520878481af 0x2640fc81c501ae)))) (q (q (q (w 0x169c51840d7813a 0x152c51f87848247 0xed2092c09d013e 0x1db43b8812986f6) (w 0xb843aa848f0912 0x26404f81250f12 0x12b406240d781ae 0x35c062c779143e)) (q (w 0x1e2416e8a1881af 0x1db41bd8a4c824b 0x1de418a8a1e8273 0x15040918784827b) (w 0x175c3c241239376 0xecc1cd876c828f 0x26404f8123071e 0x23dc36440d781ae))) (q (q (w 0x1d403b805301ae 0x48e02a805700e6 0x26404d82e10229 0x1dc4068811482a7) (w 0x120c3aa41998eaa 0x11d40cc419d85b6 0x26404d819d0906 0x1d7409281230eba)) (q (w 0x281c36441238246 0x14c09181a901ae 0x15c039807500ee 0x287c3bc40d780aa) (w 0x49623d813c8247 0x2a2209ec1f31589 0x7e40e78761038a 0x35c4d3809d0132))))) (q (q (q (q (w 0x15403b805300ae 0x4f20ccc07300ea 0x6a40a980c3055e 0x1d54092878913c2) (w 0x11f4062413d8332 0x2a240e2885f0f02 0x14c02b80d7134e 0x1cc03a805500ee)) (q (w 0xb843aa82d70ec2 0x35e0928789027a 0x122424781390ee1 0xe3c2aa8a20824b) (w 0x1df40f185490dee 0x1d6404c809f0b56 0x28c409cc5a701ae 0xdec207413d8f0a))) (q (q (w 0x169c35b876d149a 0x35c3ac81390f0a 0xbe45bb85e88273 0xc7412b834f0872) (w 0x1d6413c81390c26 0x18220a9c61d01ae 0x62c17c8517025e 0x184418e8897069e)) (q (w 0x4be30e82790c26 0x4e406b875902a6 0x1d743b48139028e 0x27c092875505be) (w 0x24bc3094125813a 0x2214285413987e6 0xc7456984390272 0x9e430e86dd0a6a)))) (q (q (q (w 0x1d543b481910242 0x1d8416982d90eba 0x48606b8759024a 0x48a092c4770ee1) (w 0x29c451441238242 0x1de409184ad0eea 0x25043b641238242 0x3fc2378481071e)) (q (w 0x27c26984770ee2 0xb4c3b08139930e 0x48c3ae82df0eaa 0x4a2090c1210ef2) (w 0x14aa091c099013e 0xe54005835b0372 0x19ac314869f1162 0xb2432a8659038a))) (q (q (w 0xad438b86d701ea 0x3b444489a7051e 0x14c02b80d70eb2 0x1cc03a805500ee) (w 0xe8c08a81130156 0x1d5409080990136 0x2ac32680f48253 0x48c08a811301b2)) (q (w 0x26c02981290eda 0xad4090809900e6 0x492055c755051e 0x2ac240876d0246) (w 0x1d944e481128157 0x26c09c87550686 0x2ac3ae81210132 0x1d544bd811281eb))))))))) (q (q (q (q (q (q (q (q (w 0x1d6404c809b0dba 0x496090813d01ae 0x1d7419580050ec9 0x3d43bc81250156) (w 0x47406240ab8ed2 0x6a4430857f019a 0x1d6413c855b040e 0xb43c240c581ae)) (q (w 0x1da404e809f018a 0xb4437877c805b 0x11ba016c0d70eb2 0x1dc41c7847713f6) (w 0x26c04f81230766 0xb43b681210132 0x103a04ec98709a6 0x1db404e87790246))) (q (q (w 0x10d400a402d805a 0x27e4748608813b 0x17fc062ca990ec9 0xb40e280ab0ec2) (w 0x48406240f58242 0xb40e280ab0ec2 0x119c4be8754805b 0x1874490836d0ee2)) (q (w 0x149c4d582f90952 0x19c36c88e70ef2 0x9e4300877514ba 0x1b24287802d0ed2) (w 0x26c520878501ea 0x48406b87590132 0x1cc03a807700a6 0x1e12016c05500ae)))) (q (q (q (w 0xb43c48a41129e 0xb63b480d70eb2 0xb4012803710a1 0x14e25f8970804b) (w 0x15601d803d1161 0x15e06181110e39 0x1ce17082d71439 0x6f203ac3a31325)) (q (w 0x225439840778906 0x11d44fa87388133 0x11fc39a8037007a 0x15544c9874c8137) (w 0x2ae02a87450a9e 0x31601b803d13e9 0x1c940d480990e59 0x7dc01c82c10146))) (q (q (w 0xaca04cc0370076 0x12bc37682f910aa 0x1232051c739087e 0xf4425b80d78c56) (w 0xacc17c8ad30c16 0x44408980cf0186 0x28c39e82f10e3a 0x1e401c86cf0e62)) (q (w 0x89c39c80550e8a 0xec0fb81a903f2 0xb404c8729006e 0x26451287248133) (w 0x3c44587408133 0x24c1d081e9063a 0xb5454482fb0e7a 0x1c7439880ff05e2))))) (q (q (q (q (w 0x26416b82e10e52 0x26c3a880550e8a 0x3ec0c18ad68133 0x120406287348147) (w 0xc2c15640f58e72 0x44439687250186 0x1ca416c82c1007e 0xe4062873515e6)) (q (w 0x1543a2803b006e 0x3d438e80990e42 0x1cc439c809b0ea2 0xdc16e81f68133) (w 0x31604d87510076 0x9e4390807303f1 0x178c2f38263068e 0x26c3a8803b006e))) (q (q (w 0x13c447340738e62 0x169c2df86110e92 0x1c7207ac0550e8a 0x119c23b80c315b6) (w 0x26404d87510072 0x2b6423b871c8223 0x44425486070a4a 0x3d403980ab0e42)) (q (w 0x10741d8836d0076 0x26401b803d0766 0x262039c09b0ea2 0x1cc055c74108e2) (w 0x6d406240738e6a 0x1ce039874c818b 0x1439680a1007d 0x1cc03a80aa81eb)))) (q (q (q (w 0x4fc06b40738e6a 0xecc0898227084a 0xb8456d8ad903f2 0x1e401c86cf007a) (w 0x1d4403a803b006e 0x1c7201ec02d0136 0x69c390803d0912 0x1cc404c80550e8a)) (q (w 0x1cd403a874100e6 0x1cb4551803e80eb 0x1d4439882dd0ade 0x3d43a2403f8136) (w 0x1cb203cc73100aa 0xb4c39480a1141a 0x1cc402a874500f2 0x1c72055c09b0ea2))) (q (q (w 0x2ac390803d007e 0xf639a80750e4a 0xfe06280790e41 0x1d441698aed0e51) (w 0x1c8402a87450136 0xfc01e874d018a 0x1dec02b82ae807f 0xfc39280370072)) (q (w 0xdc0fb81a90132 0x1c940d387210076 0x1cc3988099007e 0x1d2201bc0550e8a) (w 0x23c40d483ed140e 0xdc170871d0ef6 0x69c390803d0e9a 0x1cc404c803f0e4a)))))) (q (q (q (q (q (w 0x1d4402a874500e6 0xde04c84730136 0x57201cca070fbd 0xee17682f50276) (w 0xdc01a894d0a05 0xbd41118570807b 0x2cc33d85f50676 0x101c32b8081016a)) (q (w 0xc7c4cd8a8714b6 0xdc14288491256 0x15542e5403f805a 0x7e00f860680ab) (w 0x15e3d983a50f6d 0x1ce01680370b6d 0x213a03ac02d0c69 0xb431c4079805a))) (q (q (w 0x17e016805e8133 0x18aa04dc02d0c79 0xb404040ab805a 0xb43164081806e) (w 0xdc32040b3806e 0xb432240c5805a 0xb442040d7806e 0xdc31140f5806e)) (q (w 0x3601b800c8223 0x48601b802d0cad 0x1082091c037136d 0xb435c4125806e) (w 0xb401b89968253 0xb401b89d88273 0x4f601b86288277 0x1a820a3c037135d)))) (q (q (q (w 0xdc2494153805a 0xdc016811682bb 0x6660168674822f 0x2ad20b4c03702d1) (w 0x74a0cec037005a 0xb456641b9805a 0xb401b88f2837b 0xdc0168a7c83a7)) (q (w 0x82601b8a7683f3 0x84601680370e11 0x88601680370515 0x88e01680370c95) (w 0x19a2113c0371219 0xdc0b74237806e 0x9be016862482df 0x1c6213fc02d1529))) (q (q (w 0x26c2145c02d006e 0xb442642a7806e 0xb5601683128597 0xa52171c02d15c1) (w 0x29ba14ac02d006e 0x732175c037005a 0xdda0e6c037005a 0x10a177c037005a)) (q (w 0xdc1e74043805a 0xb432942f1805a 0xb430d42f3806e 0xb435f42f5806e) (w 0xb403442fd806e 0xb40574069806e 0xb457f40af806e 0xdc016870085ff))))) (q (q (q (q (w 0xc4e0168978806f 0x1d2016c02d00f9 0x8bc171407d818a 0xc561bd88630a4e) (w 0x1f8a190c11100e9 0xb3e4ae87b9059e 0x181a127c24f1075 0xb4c3ef434380ce)) (q (w 0x4a21a3c83b0f96 0xd9e116835b8292 0x93a1bbc1bb1129 0x2ae400a424f866e) (w 0x3d21d8c8770306 0x1a8c03a43b38d16 0xece1d983c2876b 0x208a1e7c94f0ff5))) (q (q (w 0xa5a1f9c8271292 0x209a14bc44b08f6 0x202214bc297079e 0xa5e14b83cf88fe) (w 0xa5c202c4751029 0x2a040d48878852f 0x208c1bd80330f8a 0x47c23f86d51012)) (q (w 0x1e6414b87af0ff6 0x19a08fc44b0906 0x14f44a884078bfe 0x120c12e85fb1046) (w 0x1f6414b847f1012 0xf3a08fc11f0896 0x25a408f8827128e 0x3d208fc44b09de)))) (q (q (q (w 0x47c202425d8b5a 0xa5c23d8820852f 0x10e40f38014852f 0x22f20f3cb17086a) (w 0x26c34043cf92d2 0xb74488440584d2 0xe761ce83cc881b 0x26d41d685ab0bf1)) (q (w 0xf362c7882e875b 0x32e06580d30641 0x14aa069c1a103dd 0x3144eb440f86fe) (w 0xc0c09c441187fa 0x10fc487880a8843 0x17c3574423895e 0x180420d86c4884f))) (q (q (w 0x1aa220dc423052e 0x10fc5bd4433854e 0x17ec2ab829712d2 0x295420d87c70896) (w 0x11fc21182970bfa 0x108e2ff83428837 0x180458a85fb1631 0x117e225860b0aae)) (q (w 0x118625b89390fed 0x118408f84b708bd 0x1f3208fc41b08fe 0x1f044a382e9129e) (w 0x117e23f841b096e 0x1b1422f89f70835 0xcda22fc11f0c02 0x112c2ab845f0bf6))))))) (q (q (q (q (q (q (w 0xfc600b83f088bf 0x10240f681a50af9 0x16fc52785e304a6 0x181c1a1857f129e) (w 0x1f520d2c6190a96 0x6941f841ed9272 0xa5c08f847f096e 0x16c20d2c41b08be)) (q (w 0x184425b85ff1272 0x106c26a892b0d8a 0x117c14b81a503da 0x69623f841b096e) (w 0xbca0f6c26d0029 0x127c250815f0802 0x57c1794253806a 0x185401a87830942))) (q (q (w 0x94c308426d89aa 0x253c03b42538c2a 0xcdc0d288710a96 0x34c35d82c480ef) (w 0x13e40be853300ee 0x13544a78619096e 0x21c42a58557052e 0x112c19b81a5023e)) (q (w 0xba412940778836 0xa5c21f84d500ee 0x21c44a7854b0aae 0x106c22584b7023e) (w 0x1de19b81a5056a 0x116a069c23508dd 0x1da08fc02b004e 0x3443cf407788f6)))) (q (q (q (w 0x12ec00c41a58f96 0x2a640e3803e8033 0x10d4574825684a7 0x20434043378872) (w 0x76433880988103 0xa14542806887e3 0x1e643f582d9063e 0x28340e987c48813)) (q (w 0xd4430e806a8837 0x1ae0c8830b0656 0x2da222dc2e11389 0x220c0b6818f114e) (w 0x10e430e866d15a6 0xf6c0de445f886a 0x13dc303860b0246 0xdc42934123929a))) (q (q (w 0x25cc0b6818287b7 0x5b613c834f1106 0x118613c81e50119 0xbca01ec6b10079) (w 0x179a241c6b113aa 0x96410e44878b7e 0xacc3e2421d85ee 0x1c4417c80c3053e)) (q (w 0x9662c781a90c12 0xae214fc14504fd 0x14d2043c087050e 0x143f5448d84f2) (w 0x1f643fd8aa30923 0x20a416f879905a6 0xa6c3044493852e 0x124c3e2449b8a52))))) (q (q (q (q (w 0x6a444d88228927 0x1f6444a832b12ae 0xa5c41482d90ff6 0x122c3cc449d8926) (w 0x6a44ac44a1893a 0x26417c86970556 0x22f425e84b90c12 0x1bfc25087eb0b1e)) (q (w 0xf4441083a30896 0x128624987fb011a 0xf2c30584a907e9 0x22436c88250b3a) (w 0xaac10382f903b6 0x9e42ad8385055e 0x2342508827086e 0x1e643fd82d90fb2))) (q (q (w 0xa5c41484930916 0x143426782f0870b 0x224c0d588230797 0x29c442d8a15104a) (w 0xfd624988210dfe 0x231a1dbc1a7076d 0xcac4aa84c58c6e 0x15fc3f585e70616)) (q (w 0x208c286852907ea 0xe140d481bb076e 0x209c2ad8279086e 0x1f64046806f0942) (w 0x122c3cc82d90ff6 0xe1624982971052 0x29c441283f50e5d 0x23bc53443b78926)))) (q (q (q (w 0x91413343f58926 0x10a42c7894b11fa 0x12e41e8809b0d02 0x1fec3f5808d10b6) (w 0x209c1fa8799093a 0x7cc41086ff076e 0x9161c288090926 0x1f6416c84770f31)) (q (w 0x91614b8829048a 0x1174061855d08a1 0x22fc178438588aa 0x20c26786b10822) (w 0xb643ec81ab1046 0xdec40484810f32 0x182c17c83850a3e 0x20944b484930dfe))) (q (q (w 0x91440a8829156e 0x16642cd8821052e 0x25a4303858f104e 0x12043cc4245848a) (w 0xede14b882905b2 0x1dec11c81a11511 0x100a073c79901ce 0x1d4153819514fe)) (q (w 0x1e6437f87eb10b6 0x19c2cd83cf104e 0x181c28f83750b32 0x2aac1c2837b1012) (w 0x39c40a89691042 0x1ebc17082d70fb2 0x124c12282971052 0x1e643fd87d91546)))))) (q (q (q (q (q (w 0x9143d782e105ae 0x1f620d0c2971052 0xb5c3cc87fb00d6 0xa5c41487af05c2) (w 0x202450483f280d7 0x12040c8830b0142 0x1fec24981a100d6 0x163c12c89ce848b)) (q (w 0xc2c504882704b3 0xedc3fd88090322 0x68403582450fb2 0x8b413f42458926) (w 0x22f444d86090982 0xe16286837d0b1e 0xe14413861d1191 0xc2c19580a11046))) (q (q (w 0x1e6416c87fb0fb2 0xa5c41486ff048a 0x68403582e5051e 0x11f40d0406b8926) (w 0x15440442458f32 0xb8c19981bf139e 0x113441183e512ae 0x12fc26084b9005a)) (q (w 0x1bfc2e8858f117a 0x4ba02ac7af051e 0xb4411412f8b4e 0x20242a7857f111a) (w 0x4bc35b85eb0bd2 0x1fac249828f0dfe 0x9e40d0861d00d6 0x209c19b802d8f5e)))) (q (q (q (w 0x20a412282e100aa 0x1fac0d08493052e 0xb5202ac7fb00d6 0x2022035ca2f018a) (w 0xb643cc848104b2 0xa5c41480550fb2 0x2b4c21c802c837f 0x6440df88271412)) (q (w 0xb5c3fd87990f5e 0x20a402a87d905b2 0xb60d08493052e 0x29c42f4859d1049) (w 0xcdc13c808d025e 0xb6417087d90f5e 0x20a430e84890f32 0xb440a87fb052e))) (q (q (w 0x209a02ac4930342 0x208a02ac0550b1e 0xc043f588610142 0x181c304835b045a) (w 0x1f6404683d100aa 0x1bfc244879905b2 0x1fec27782971052 0x124c0d0802d102a)) (q (w 0xb84244879880ab 0xb440a80550f5e 0xb614b88290342 0x15614b828d1051) (w 0x18543088a050515 0xf44305811509e6 0x2c4417c87eb0186 0x1bfc1558895055e))))) (q (q (q (q (w 0x5da08ac047005a 0x163c202417787c6 0x8a41f841a18456 0x6540d0860910c2) (w 0x9040d486ff0382 0x234c15a83d100de 0x4540d481f702ee 0x1ebc2398809008e)) (q (w 0x20a401684711042 0x30c02a4177852e 0x6a40bb8ad3055a 0x1ebc2398809022a) (w 0x15607384711042 0x243c02a847d12d1 0x12044048055102a 0xe3c29d882281cf))) (q (q (w 0x1854269846f15ba 0xbec0e280fb063a 0x39c2f78a8901fe 0x234c0cb845a81cf) (w 0x286c06b816f001a 0x184c3f5806b049a 0x1bfc18e832b113e 0x110c22085f3005a)) (q (w 0x45602382971052 0x30c22789170565 0x3b456c8adb0352 0x5be16282c7038a) (w 0xb408a815b0c29 0x20a40b7831d008e 0x17fc0b84115852e 0x10241428a8682df)))) (q (q (q (w 0x5c63f582971052 0x241c19383fb0445 0x17fc4128583142e 0x1ac1fb8a9c82ef) (w 0x2acc1638055102a 0x1bfc18e832312ae 0x28bc2778068832b 0x65e1d28823032a)) (q (w 0x137c4858235001d 0x6861988ae915ce 0x1ebc3cc804702b5 0x20240d0895705f6) (w 0x169c1c4819708f2 0x17440ca86130c2a 0x65601683a51046 0x6560ca816f0fd5))) (q (q (w 0x1f6405384ef02ed 0x20520bbc7eb032a 0x227c52d848900d6 0xb9418f828502e2) (w 0x1f6401684ef0dfe 0xafa0bbc177032a 0xfb20cac0f104e6 0x9e450481e7031e)) (q (w 0x65441181cf0f5e 0xafc30985a70c3a 0xb44cd87eb0616 0x11f43cc809302ca) (w 0x5dc41383270c2a 0x65647083668127 0xd0c503876f0db2 0x208c4f9880900ce)))))))) (q (q (q (q (q (q (w 0x13bc37f8825021a 0x9820cbc6130b4e 0x24c00a832d0432 0x17c43f581c5032e) (w 0xb452d899b057e 0x59430985a702ae 0x5dc41383270c2a 0x65e2cc80788127)) (q (w 0x6cc25486650c0e 0x5f409f850b030a 0x1a415b811315b6 0x234c023845b0396) (w 0x13bc37f847d0f32 0x20a401680930c3a 0x9e43d78263052e 0x9c40bf84791012))) (q (q (w 0x208a09fc177104e 0x116c0e281cf0a86 0x1c40c580e30f32 0x10d42f08439002a) (w 0x98c14b88290c3a 0x20243d7827104ee 0x209c13c847900a2 0x2c5a028c13f02ee)) (q (w 0x2b4c30484390afe 0x8a446940e385f2 0x9fc40487af027f 0x208c1ee854d0a9e) (w 0x20a437f88610a5e 0x2e20c2c149052e 0x44409580ef0eb6 0x17c428985110cb6)))) (q (q (q (w 0xc243b786850bde 0x6140d4822d04fe 0x3be0a4828f0dfe 0x4ae411899d1049) (w 0x15fc30380ef0c11 0x1e6430e85eb162e 0x38c29a817105ca 0xb40bb882709de)) (q (w 0x9fc116813e81df 0x181c30483dd0292 0x79c2838106827f 0x1ebc4e1813f0afe) (w 0x10ec404804f08be 0x5c417280ef083a 0x14407185350f32 0x20a414784ef0dfe))) (q (q (w 0x209c30e802d052e 0x4aa028c09302ee 0xd42049c5170306 0x4bc3d780930316) (w 0x209c309831d0c3a 0x21243f5830b02ee 0x14aa028c0510b4e 0x82403c88e1045e)) (q (w 0xc406386a90d56 0x45444684590db6 0x1e643d786ff06f6 0x24e02a881501ce) (w 0x24c077c4791011 0x1443ec817709de 0x4341f688248127 0x2824411831d031e))))) (q (q (q (q (w 0x17ac071854f1192 0x24c13c812f162e 0x187402887d9066e 0x281a028c177104e) (w 0x19c1a186d9032a 0x143c38686ff104a 0x38e19682b08127 0x1cba083ca5b00d1)) (q (w 0x45602886ff0836 0xf541ff83b50781 0x4ae2ba85770a36 0x190c03c815d0ba5) (w 0x241c183812b048e 0xdcc4ba88e3142e 0x1bfc41285830712 0x4542e880510f8a))) (q (q (w 0x273411f87ea822b 0x1f1435b87af000a 0x4ae08a882700a2 0x4be3e280050e5d) (w 0x24c412405180a2 0x4ac40480510127 0x59c179405189de 0x133c4ce810d125a)) (q (w 0x2a1a095c5b30a2a 0x133c111413f84fa 0x184c0b3850d0106 0x208c2df809282e3) (w 0x169c277861102e2 0xdec313405180a2 0x14602880ee8127 0x209a077c57f0c0d)))) (q (q (q (w 0x1463fd8051022a 0x135c54382ef0421 0x208437f892b09b2 0xa1418f802d00a2) (w 0x285417841158e5e 0x216c449878302e3 0x224c42d82f082ef 0x5c20c2c7eb142a)) (q (w 0x136426b817190b6 0x14441086ff0c2a 0x2f61d080bc832b 0x184c30a8825075a) (w 0xc7416685d1142e 0x68602882c515d2 0xb3405e81951045 0xc7446f87eb15d2))) (q (q (w 0x8d205ec7d9058a 0x209408688230742 0xb2430985a7017a 0x1f641628ae9063a) (w 0x2f40e2885e817b 0x33430341959046 0x20a4028805512d2 0x1f640ca81e3052e)) (q (w 0x212205ec0bd0ad2 0x8b403a827f03f2 0xd0c36c8a07097a 0x258400c85690dfe) (w 0x2f414780511042 0x3362c68a12817b 0x1e0c37f816f0309 0x5be41180511042)))))) (q (w 0x12520c2c051079d 0x6ac02a80e714fe 0x2f44128051052e 0x61441340e782de) (w 0x78c0d0418581ce 0x39c413818500aa 0x5582de 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1677910021),(2,483381),(3,596758434229893701691321483425),(6,1787965338231652356),(7,8301926641564237709462),(8,6107414559),(9,6107398173),(10,13825851550),(11,7584096347),(12,7181443149),(13,981874339568910491),(14,981891931754954907),(15,15705366620),(16,954873082366435352),(17,3800358079344857653273),(18,23576857594774246886965257),(22,14630469689),(23,1085498367583641769),(24,831929559864841930209755471897),(25,382846104058011673),(26,770095),(27,3136320331435426938884),(28,128655074705444),(29,85232590976020240381853719),(30,53332622934040),(31,265743168031703064),(32,8892375605648502759575),(33,1703910590519628748094148406607876),(34,71939609590684527153717406),(36,145138219417609),(37,145140366901257),(39,13423018121),(40,15101280346),(41,5704925261),(42,981890833921253466),(43,131956831748136),(44,100063678734341),(47,1842014031989407748),(48,128654135631929),(49,91816133935174),(50,30789882634260),(51,1917037),(52,432395046411943966),(53,4169347009511598309380),(56,13691617436),(57,4095659122853520064516),(58,1747438439814627332),(59,2039893),(60,1769956437951479812),(61,101553901355201108105560096),(62,23576857594774246886965252),(63,13503521126143666995231),(64,167680758104094),(65,843823),(66,869299193499615340),(67,486422848375021603),(68,959373385405841557),(69,1040444776573755561),(70,959378883769442473),(73,414377899861647385),(74,3136275286093304504340),(75,7584202797),(76,1783467236833591300),(77,1823999633479925764),(78,1085491219281592478),(79,9445602257235134496876),(80,1040437629345521833),(81,72846340961473636802683033),(82,104465886945443),(83,7583752239),(84,13020446739),(85,1805985234970443780),(87,50033483513860),(89,224855362748446),(91,1369156412416294952),(93,7822234731155253559447),(94,981890833786429530),(95,106663500800151),(96,873787398487720084),(98,213860246470686),(100,5704687645),(101,210472778704296257388619669508),(102,7181131821),(105,8781690632658748956855),(106,10182836931263069331474),(107,217708537167902),(108,683368291194011359987143745544),(109,10182981059645553180693),(110,873797844385079445),(111,873797844385112213),(112,873787398823321748),(113,113262651236539),(116,117110606307485),(117,3579091739247865643085),(119,1941596),(121,1252017190694215698),(122,215509513912350),(123,810740300024061992),(124,132506654990537),(125,106115154305177),(128,106663500832919),(129,106664910143639),(131,29017540363938334826184750),(134,7181492286),(136,1751936541212688388),(138,8670951557643218141239),(139,2804202359321729925138),(142,8892393616748611903657),(143,50583239802885),(144,2251540603391880423469506143387666),(145,436900847075885060),(146,279803768318201326599764410372),(148,237712598388891330329757057028),(149,58830784774185),(150,77379554490089513994952863),(151,129207247470682),(152,986394981894971547),(154,1053941280126369860),(155,46733002711075),(156,23576857671343687828996100),(157,1967604204936641326884544569311236),(158,216060678782980),(159,30790016999471),(163,1751946989861617668),(165,1053965472334954589),(166,463899901496205347),(167,10201006085),(168,1008905833139126424),(169,235231579674516340720154148868),(170,1008922876978110518),(173,427872753006354440),(174,1765463286167887918),(180,1787979085415464964),(182,633898146602654647067132526761),(184,3800466171232935723012),(185,873803341943267476),(187,56631358873604),(188,30789882732585),(191,15101321390),(192,1080962877890191412),(193,132507192058014),(201,131956831903838),(203,1769974579893338116),(204,188185928803782732706757197828),(206,277330609097704149235897352222),(207,53332421287981),(209,11476992165),(210,8633886957998994792469),(211,8744797139563191902377),(213,1085496718316200105),(216,123156577083445),(220,255041340828965974745089818628),(222,32946032764349315459284996),(224,94569275629730),(225,8560099994902725992584),(228,106665380077737),(230,27506198671512308684103684),(233,62128514359300),(234,10846928735012546469922),(235,10847144907794660253730),(236,10847144912193109418018),(242,8892389116999288594608),(245,102816619421846),(246,70126220861258183398899848),(247,1035923583082487970),(248,843853),(252,213862461562910),(254,1040440377453387941),(256,1071983718196125861),(257,1008926177526276180),(260,213861655527428),(261,131956832206944),(262,7822239204514619531318),(264,4132548110150694977566),(269,72846303896837706816471203),(270,4746658321255195987923600290365594),(272,227806659706388154569925607428),(273,3542202753600092225566),(274,3320792278522405650501),(275,152462619176768968098183432978306431131652),(281,131405465510039),(282,8781690619464139595927),(283,25692736060538478311809058),(284,99517077930132),(286,14499375053308271304738),(289,30789480030244),(295,131957099790447),(296,869297544702107805),(297,265743168031760408),(299,8892344065607301841077),(302,1765473183785664542),(307,1369121227842879528),(308,1369155862660497452),(309,1369155862660481064),(310,31133418937808199902249014),(311,267424670747215345202523111461),(317,1085497817156591772),(319,22971841336692315527544836),(324,53881774465043),(325,3579019672856258109444),(326,55312820688220437656838164),(330,481937942324355076),(335,22971841336692315527487492),(336,74961924220797439194628246),(339,117571651902203390482202628),(340,8855256894083771007033),(349,1044962120096538807),(352,32439284318230),(353,6107340829),(357,22971398560786952654913540),(359,1116992775226982457),(369,188182603630526434778720468996),(372,123157383282747),(373,25692219515670119061798916),(375,34155733500348423351943172),(376,3800380584146371837956),(377,2877975834164675854366),(378,508963389251739652),(381,12752183449),(382,117572205408125438044741662),(383,237712598388891333078536126468),(390,112163139592379),(392,102816485318825),(393,22971214034791723016847364),(394,1987886613936826247715452528852996),(395,7121298995898702102685),(396,112712828297402),(397,1117009269243183173),(400,22972025741072761161400324),(410,102816619552937),(411,8892344068356080853173),(412,1116994974250238072),(413,32989308706842),(417,1917020),(419,9150639002940380889145),(420,127005875314841),(421,954869236425367636),(429,237712598388891330330898038788),(432,4631060530),(434,1085494517615108254),(436,58829375463459),(439,62128917274697),(441,7583735853),(443,869297544567791779),(446,6577365069),(447,11953868503918762827842),(448,1008922878186070088),(451,131957100691518),(453,1116998272919437369),(454,6863008542919232012345),(457,508960089106128937),(458,1468216364308684866),(459,1468229558850871362),(460,131948912263226),(462,129206509404355),(466,925799),(467,1008908583326974046),(471,925756),(472,1085495069048758430),(473,32039412254177979615526942),(476,8892402629995180630192),(477,136355549855864),(478,810731503931039785),(479,8560212598639050645640),(485,463894952888467460),(486,131956428611680),(489,1486237360290619461),(491,6912696367),(493,59380205166659),(498,5503410211),(499,127005875314751),(502,132507057873052),(503,72846488535439421625344175),(510,663631),(515,1532013),(517,1008921229187940551),(518,544964695325745172),(519,97926607328967565196673060),(521,1040445327000658083),(522,131956832010312),(523,127558852468899),(524,8892375605648972603550),(527,113812339941562),(528,23576857671344788347387908),(529,1531996),(531,2271867583068813984076554485956612),(533,12396644407632502292552),(534,12396716465226540220488),(535,101553901350688712183808008),(537,101855616247213211211022340),(542,1008921229322191048),(548,14757800629119163580434),(550,7248453715),(552,46734814511125),(553,29924345512703687286759474),(559,72846082607973014214877320),(560,596758131887785350791488250025),(562,954865387798429759),(564,102266796671027),(566,1053968768722395188),(577,3579082716103880130606),(579,72846488553457669969150128),(582,8892344059559652171929),(584,119859250413621),(589,59380205035573),(610,596754805902750711481684418712),(615,6913015887),(616,6107602964),(623,129208120107174),(630,1324112719359836199),(634,3219773),(644,120960574849045),(651,132507192090782),(652,9150422829054728536084),(666,8892344059559652229273),(675,131953945608298),(680,7822239241349198676025),(681,1035937872303792197),(683,136904634491092),(684,130857454854339),(687,7379517383580169338937),(689,105565600006207),(697,7584178250),(701,8855491120851175522400),(707,7181344845),(709,1053968771675185248),(720,16108069098),(721,7382818854),(728,1053968770064572488),(743,7859182274594238537897),(751,544968543952085028),(765,136905372786869),(779,131956832108628),(793,3252489),(797,3758301189),(799,14647120164676906270738),(803,14351972259497553444882),(804,3186987),(807,3252501),(813,3186971),(814,3219739),(817,434221),(824,3252519),(827,3219755),(830,8633760840166997958697),(837,3219787),(839,127005875265686),(841,53332622835743),(842,3219781),(843,3252549),(845,3187015),(846,3252551),(849,3187019),(850,3219805),(856,6510313503),(857,1080966171660607546),(858,46734747344921),(859,8892402623947866644649),(862,1080980471284457530),(865,7379535349597751361594),(866,16711630906),(868,579387977797812130688010534940),(869,102261695660090),(870,905325783575633975),(873,4899495972),(877,46734747664413),(878,8892344059559786389657),(882,56631426146377),(884,66524144902175),(886,6107603004),(888,1040440927611838622),(890,6863008549512208138260),(892,158336117121052),(894,884741),(902,6577299529),(904,59379332751380),(906,59380205248579),(911,6107603017),(915,132506654728361),(917,113262651170966),(923,16108044397),(925,7248633924),(927,7584178218),(929,15435915332),(931,1080992565643952187),(933,129206844031034),(939,1958079),(943,5704736797),(945,53881573171235),(947,15705358435),(949,3136315825087020687397),(951,6577430605),(953,794701),(959,7248552021),(961,6913007695),(963,837759151493054619),(1057,436899197338689561),(1060,7382458423),(1061,1085494518890488010),(1067,819754098429468729),(1068,128655746252874),(1069,6510043165),(1071,7181492262),(1072,7248601124),(1073,53881774612516),(1077,6107602949),(1079,127007083274406),(1081,188421),(1082,98959805005829),(1083,132506722296015),(1084,6912770084),(1085,843781),(1092,127005875314838),(1093,6510305342),(1094,5704884297),(1095,127008492773526),(1096,306275564543836180),(1097,6510043167),(1098,106115422920868),(1100,932357836096700611),(1103,647230),(1105,6510207008),(1106,1957950),(1107,113262516822174),(1109,132506654941295),(1110,106115422937238),(1111,596759038692803501859083255964),(1112,6912786470),(1113,5167816745),(1114,1884165),(1117,252231819259576340),(1118,925788),(1120,802861),(1121,508960090515644448),(1123,8892199942722308874400),(1124,9445818439365111021737),(1125,7583703087),(1127,2693476858882863341588),(1129,4464440855001540362265),(1131,72542412185389879429365798),(1132,8560329682332281020552),(1134,7248552027),(1135,106115422937254),(1136,59380205264969),(1138,954862637811957911),(1141,819747501359702073),(1142,7584178244),(1146,876612),(1149,954870333856481429),(1151,508967238280945737),(1154,7181082669),(1155,7584178270),(1157,1071983718196240547),(1159,50583239802953),(1164,60480052191267),(1165,508960090515800137),(1167,633898146676333506727967891529),(1173,6308716599),(1174,7181492318),(1181,12281823271),(1183,1071984270166532259),(1185,50583239729172),(1186,12752183335),(1189,7584202832),(1190,6510329885),(1192,59380540809289),(1193,1004408282839204014),(1195,127006345191593),(1196,11953976594708134690852),(1200,6510010399),(1201,864790095776915513),(1202,2190737947072354134568794595860508),(1203,1548396),(1204,123159933780061),(1205,126458065084500),(1206,4095600572761775923226),(1211,7382769755),(1215,136903425523796),(1216,59379802611780),(1220,252230719546564633),(1222,3468397758508429402131),(1224,6509994013),(1228,9445818463007428960337),(1229,32439351566358),(1235,569483248557709473859642834972),(1236,283757564930498568),(1237,7248502869),(1244,1801489334609272867),(1245,1085496718383702214),(1246,1958111),(1247,59378191736873),(1249,360328106927792153),(1253,59380205002793),(1254,7181082665),(1255,59379332751396),(1257,3579091728801565548576),(1258,6510313551),(1262,106115154436265),(1263,136355146301539),(1265,14462751801482010001480),(1268,128654940856372),(1271,127008492822678),(1276,67098371689953669362745369),(1278,10182981076687983411221),(1280,14295171096),(1281,7121267470150010355764),(1283,876580),(1284,8892344059559652171936),(1285,91882494613610099357548552),(1286,7583785013),(1290,483373),(1291,7584178238),(1293,34088820293677),(1299,1071983718196240559),(1303,7583785007),(1306,50583239548948),(1307,8634085131779922862176),(1308,382846105198862361),(1309,103366241099939),(1316,77380144857966262831554733),(1317,7584047183),(1319,1085496718383702182),(1321,6912958543),(1323,270246767524782099),(1325,30790016974879),(1326,7181443163),(1328,5503361059),(1329,1080990369440235622),(1331,15906717853),(1332,117110606307481),(1333,6510256188),(1334,8892375574860164022408),(1336,1482859),(1338,7248601156),(1340,6862999526923884249145),(1343,132506923622601),(1344,69521056871586679282237592),(1345,50583239802930),(1346,252231819058208793),(1347,30790016974895),(1348,12282282137),(1349,7248240693),(1351,7584096335),(1352,4464494904794943995929),(1355,7584096341),(1356,32439351566374),(1358,113261980008599),(1360,7583998029),(1361,106115422937241),(1362,270367),(1363,1008908583192854624),(1366,131953878474810),(1367,837761893560393765),(1368,16108011712),(1369,127006345191599),(1371,7181443157),(1373,131956831846452),(1374,1008908583193346100),(1375,1053968770869878868),(1377,72846562344937564031951017),(1379,131956831862838),(1380,131956831617048),(1384,864791194214801465),(1385,112163139592373),(1386,7821878900598222798888),(1388,4464440851153048338457),(1390,8523395661787611512982),(1391,16108044380),(1393,113812272791734),(1395,1040440928283123895),(1396,113262651236535),(1397,127558852468905),(1398,132506654793897),(1399,130857387450534),(1401,127007083389097),(1403,8892371081156141301896),(1408,128657894572224),(1409,123159530963037),(1410,7181205540),(1411,1035930181091246174),(1414,61662338099341986142355612),(1415,131956831895610),(1418,105565599989821),(1419,72846562344933714600403120),(1420,16107700316),(1421,1053968770869657662),(1422,126455917600820),(1425,16108044348),(1426,1116994974249844828),(1429,59380809244745),(1431,128655074820150),(1434,62129789599789),(1435,1080992565913108574),(1437,1008922877246545978),(1438,1080992567657357396),(1440,1080987070099226717),(1441,1080992566852051016),(1442,55012766376997380338499636),(1444,959372836052836505),(1446,864791195288543289),(1448,954862088324022309),(1449,136355146301549),(1450,4888650045273936068615042003173552),(1451,1080992565509455924),(1452,46734747705364),(1453,8855256909476933795897),(1454,1080987070099832890),(1455,864783497633407033),(1457,837769598329520182),(1458,544964694386090003),(1462,12886433898),(1464,105565666418781),(1465,116561118208091),(1468,123157852536928),(1470,102814538612760)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2440369 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14c402a81150fb1 0x1ea073c0bd104a 0x5c203dc45d06f6 0x208c02888210dfe) (w 0x1fac4b0878301ce 0x209402888210bfe 0x208c02a87d9017a 0x50403d405581ce)) (q (w 0x1aa4184805b028a 0xbca03dc2310d0a 0x251445840bd8496 0x2a8c3cc81130752) (w 0xc740b184fd085a 0x2a9435586150fb2 0xbc403c84d912c2 0x26443c187730cc6))) (q (q (w 0x1f1441086ff074a 0x1244028802d00aa 0x22a073c0550f8a 0x13f2089c1e309be) (w 0x184208ac1250626 0x1fc308407380e6 0x154097412589b2 0x1cc26b80f4825f)) (q (w 0x2844e687ae82df 0x5bc4b081718fb2 0x241403c80050fd6 0x264437f88250032) (w 0x208c02a87c5025e 0x66028882101ce 0x1fac00c813f02e1 0xb40738823000a)))) (q (q (q (w 0x4bc41280550f8a 0xa0c00640198ff6 0x8b4118852c805b 0x110c06a86510156) (w 0x14622a845d0bde 0x1562f7852308b1 0xa1401f80090241 0x223c06e40d5913e)) (q (w 0x278a073c1e90472 0x158c445412180f2 0x5c636287f4825f 0xd0a0c2c34b0ff1) (w 0x1ff20cac7fd095a 0x180400c41a191ba 0x205446e897e837f 0x17fc03380770c02))) (q (q (w 0x4640a841cb88ea 0x5462fe80188233 0x73e00c85fd101d 0x201a0f3c4d705dd) (w 0x7de23a847f00ee 0x72c36280050f85 0x206a0e5c07708ea 0x8660e585fd14e2)) (q (w 0x205c10c836f0031 0x7de23d81f7103a 0x155c4b482030245 0x1bec40b81f70bf6) (w 0x1dc23d81cb051e 0x33c175407788ea 0x1b1a0e5c45508ae 0xee421e40b38166))))) (q (q (q (q (w 0x2b4440241f787d2 0x49c251420380ee 0x86625687c6824f 0x1a3a115c5ff02e1) (w 0x1dc2b2423f820a 0x91603b85668483 0x1e8a123c077106d 0x1dc3e7424b80ee)) (q (w 0x96603b881e849b 0x204a130c0770929 0x1dc310427380ee 0xac603b861e852f) (w 0x1f8a159c0771079 0x1dc41d42b780ee 0xb3603b8804857f 0x20c216ac0770e25))) (q (q (w 0x1dc3dc42ef80ee 0xc9e03b83388627 0xeea196c0771649 0x1dc5a9433180ee) (w 0xc6e03b831a8673 0x277a1a8c0770a31 0x1dc150436780ee 0xb3e03b82ce8543)) (q (w 0xd1a1b7c0770715 0x17fc3de407780ee 0xe162538018868f 0x115c16485ef00c5) (w 0xe3c581860b053a 0x11dc07f87f908de 0xb7c3c9836f09a6 0x2dc401e40638f7e)))) (q (q (q (w 0x1ff416f80050fca 0x1e4a031c0630f7e 0x18c3ff82df0692 0x18e1b789630f7e) (w 0xc4a017c183005d 0xe340b840f781ee 0xe2e2a882588713 0x5c21c6c55f04e5)) (q (w 0x16416a43a994f2 0xb8e01482e280b3 0x32a175c02b05d5 0xb8446740cb804e) (w 0x28e2a680a2875b 0xa2a1dac3010841 0xb4c09f428b8ee6 0xe0018042827f))) (q (q (w 0x62021c3c70031 0x131c00c43b789d2 0xeee26480188773 0x621e3c4e10031) (w 0x13ac00c43cf89c6 0xf261e4801887a3 0x62099c1330031 0x125c00e40198262)) (q (w 0x6e24b801a803b 0x114a098c4970c05 0x153c0b643d58be2 0xe140800282db) (w 0x1e4a05bc0b704d5 0x1efc03182df08fa 0x2a2412d82fa84d7 0xa3c00283a884b7)))))) (q (q (q (q (q (w 0x215c36e82ce87c7 0xfc616d824a87d3 0x39a11bc919046d 0x96c54480ff12a6) (w 0xedc00a40e785f6 0x2bbc08143d187a2 0x107c08282330832 0x255c444854f03c6)) (q (w 0xfd60fc861287e7 0xb021fdc4d50245 0xb4412542c183a2 0x10d41e7850a85a3) (w 0x7600e80be87ff 0x2fe1dc83bb00e1 0xa9a201c1bf02e1 0x2a7416342a78ec6))) (q (q (w 0x3435644059566 0xa3c16e80f6801b 0xadc24088568813 0x1f4425681be8823) (w 0xbe43dd80050c16 0x106423e87da8833 0x1f4220cc2b710ae 0x6fc3e8441b8bfe)) (q (w 0xf2210c7bb000a 0x1084216c4d5095a 0xb3c13c85350fb6 0x1eec16f88570832) (w 0x2da210c36f056e 0x175c59a88cb0102 0x10de26c84d70c1e 0x164c2c885af0229)))) (q (q (q (w 0xd3413185d90bae 0x230c0be814302b2 0xc7421484371236 0x136417e8074822b) (w 0x163c3b986631322 0xdbc3ed81150c2a 0xb7c37582cf03e6 0x1064208838d0f76)) (q (w 0x45615b842116b6 0x285c03b8a8b0835 0x10845ad858f0f76 0x2e41044143856e) (w 0x1d40af81630bde 0xa4418381990a52 0xebc01a829d0536 0x163c37585d9084a))) (q (q (w 0x2e430785d48173 0xd34131858f0cc6 0x4540c88143063a 0xdbc20c842116b6) (w 0xe3415b87bb10ae 0xc340b840b98822 0x45618e831f069a 0x1764131896706ad)) (q (w 0x50e21484ef0562 0x50e0a1847d0f8d 0x12ec16582290c11 0x17642d788bd097a) (w 0x14ba0acc42911fe 0xde433f8513047a 0x8a416580b70e1a 0x1f1c0c8814282c7))))) (q (q (q (q (w 0x7cc37381590287 0x2e41698b5b06de 0x12041c6857f059e 0x8f62d782668333) (w 0x1684115c0050455 0x5420ccc199049a 0xb441264263887e 0x126a133c0b910ae)) (q (w 0xa461b3824d0afe 0x156c0e1823b041d 0x544148404d809a 0x185211dc2ef09aa) (w 0x456036818d022a 0x4541f683670935 0x93413c857f0476 0x11f413341158172))) (q (q (w 0xb3c1338199022a 0x8b4171411586de 0x636293852f0a26 0xda2072c0e508cd) (w 0xb8c04c80090c7e 0xfb403b8a07045a 0x6341b6837101ca 0x1dfc25484bd0716)) (q (w 0x10b430386090ee6 0xe342bf810903e6 0x6643738279009a 0x2e4169836f04ce) (w 0x14d2004c115059e 0xb4c00487c712ce 0x15fc0cc8279022a 0x99c05c82cf06de)))) (q (q (q (w 0x584124807c8013 0xbb450d8613113e 0x11a43de86150676 0xf8426083ff01c6) (w 0x1824376860b0952 0xfa430e8191063a 0xb4c373826706de 0x1f1a026c38b0172)) (q (w 0x2e4169804d14d6 0x5445ab404d8716 0x12bc05c82d3009a 0x99a026c38b0c16) (w 0x13602680e588ee 0x25842cd84bd05e1 0x14208ac6090c16 0xdec48785ef06fa))) (q (q (w 0x1f1c25b8481071a 0x4241b782790a6a 0xb3c17c86e704ce 0x13405c82d30606) (w 0x2d6a028c0e50716 0xe320b0c051117a 0x12dc30284810286 0xb4c133836f02c2)) (q (w 0x3941c5804d0172 0x6fa028c05116b6 0x1ef45ad858f1356 0x39605c82d300a2) (w 0x123407284890715 0xbe4167826706de 0x10b40df404d809a 0x1ef4133810901cb))))))) (q (q (q (q (q (q (w 0xb4c02687c700a2 0x60c2a0404d8172 0x258412e861080a3 0x16bc12e4143814e) (w 0x4ce099817a82c3 0x29c308815d0c25 0xdcc304830700f2 0x163c13982d5084a)) (q (w 0x2e4126858f0ba6 0x93a0aec04d0566 0x134126815d0456 0x5ee240826682bb) (w 0x14201419182ba 0x126a0ccc33911ba 0xce403b824d0a2a 0x93203bc04d048e))) (q (q (w 0x134115c171000a 0x46c03781c28477 0x60c2f385410816 0x11f413c81890a9e) (w 0x46e1d0854080df 0x9e408d80e30109 0x1bc026854f0672 0x6440bd80770476)) (q (w 0xdbc16782670012 0xcbc1e88132810b 0x60c2e388dd01fa 0xbbc11d806f010a) (w 0xdbc19c807708fa 0x1340048267059e 0x121a037c17b0322 0x1de4dd81e50816)))) (q (q (q (w 0x21613c854f08fa 0x67c4b0803500f9 0xb0c26a87730f06 0x16ec309407d85aa) (w 0x1f40a84133864a 0x91c12680b905de 0x6440bd806f010a 0xdbc16782670012)) (q (w 0x26133847d009a 0x13a026ca3b0111 0x1be10282070ab6 0x15e42ba85b50781) (w 0x167c003835680fb 0xee405f8ad304ee 0x63c1a288ae800f 0x19c3bf82ee8173))) (q (q (w 0xbdc00d81be817f 0x95419e401b8616 0x294164820502ea 0x11ac44c40a583b6) (w 0x2920bdc08908c6 0x6cc29440a58376 0x4be09787fc8313 0x14aa090c12109f9)) (q (w 0xa040164191835e 0x1f8410687de805b 0x2cc2de419f8faa 0xa1c3b783148167) (w 0x218a0e1c5f104fa 0x7520edc5f50ed6 0x6e42fa419b8336 0x1f8446b828514b6))))) (q (q (q (q (w 0x2f20dcc7f30e1e 0x143c40d40bd82ce 0x816543821082cf 0x1e72103c90500e9) (w 0x1dac295420d88fa 0x15ca11dc28305d6 0x1b9a124c8ed07a6 0x2244373405980b2)) (q (w 0x9e01580270052 0x35407681090541 0x161c10340299336 0x143c2c48188840f) (w 0x116414c8b048313 0x51c2fa828305d6 0x81c482850f026e 0x3ae25a80ea840f))) (q (q (w 0xd4529835d0765 0x6740758455093e 0x12ac26a843f0d62 0x32c02a82a481d7) (w 0x95618f806880ab 0x97640d8465142d 0x1e343d28a390f81 0xa1e1de80f684cf)) (q (w 0x212418f84d30051 0x23843f340299256 0x69438842918fd2 0x23fc11241a5901e) (w 0x23b42c08a8f09aa 0x1ed448385a90ae6 0x35442442258f62 0xa661738a1681ab)))) (q (q (q (w 0x8d214dc2df0f3d 0x71c190429d914a 0xb3e57484048563 0xb461a4804f11b1) (w 0xd52171c0e306a5 0x1f2a173c18b0666 0x1cec15f429b8536 0x1842176c31b0672)) (q (w 0xbaa17ec4d70b6a 0x17d435a82810506 0x9e42a788d88503 0x81e10381a48507) (w 0x187413c82e7005d 0x11641ea8280805f 0xa060688065028e 0xc3606884d102a1))) (q (q (w 0x2382171c30f05c5 0x40a187c06713d2 0x1a6c007839706b2 0x1aa42a48a271216) (w 0x270c018838f07f2 0x6ac2df87a504ce 0x1f041bd888d061e 0x13bc2e887c30f1a)) (q (w 0x1d2007c4790a62 0xd0c0a782818502 0xc1418381a50b0e 0x69603382df0c12) (w 0x6943cf8b2b0f29 0xc8623c81a580ce 0x1ea43c880330fcd 0xc840d585ff000a)))))) (q (q (q (q (q (w 0x1d2c40d432188f2 0x1bec192c295000a 0x3e277800f0642 0xc3e18784790f81) (w 0x11040d986db00f1 0x1a6c0e2839715b2 0xfe435486ab0a92 0x99c4e18031071e)) (q (w 0x1e3437385310f4a 0x1ef20d9c7c106f6 0x293c0e285ff1532 0x1f0444681b30a9e) (w 0x1eec18785bf14fe 0x2427785d10f86 0x11e410341b3801e 0x19c02c8609060e))) (q (q (w 0x1660d9800f0012 0x1b7c103c0af02a1 0x16602c81b3061a 0x1eb454581850fd1) (w 0x59e03381671396 0x2d9456c86d30561 0xd2c3d68b511166 0x198c4c487e90ff2)) (q (w 0x59c53f8807000a 0x1bec3cb87d704fa 0x3c00481b300b2 0x13440df8350801f) (w 0x61612680d100b3 0xb6c166802f0625 0x92c12c824d030a 0x2402c4185801e)))) (q (q (q (w 0x9640c2824d01a2 0x3e23e800f0496 0x1e9a02cc109040d 0x1d2a068c13f02f2) (w 0x59e3e18167000a 0x32a0bcc59b137d 0x17d4289851100a6 0x54a04ac179012a)) (q (w 0x184429b84c1045a 0xd0c43086090c26 0x2c74373806708da 0x54e3e4808303e2) (w 0x169c28b8187013d 0x9e435b857f07da 0x27e204fc61d023a 0x1aa41e380c5154a))) (q (q (w 0x6b44e18031039a 0x1b9c27787a504ce 0x5e63c687c106f6 0x145c0ef809d162d) (w 0x187413c82e700de 0x17440bc87bf013b 0x16642bf822f0352 0x1f04041837b14ea)) (q (w 0x9ac04e828682f3 0x29d42bf81a902f2 0x270a04ec7c106f6 0x2d14120861d1332) (w 0x1f2458e87bf0f4a 0x70a0bcc78d0f82 0x61648785f50d6a 0xbc426080cf1285))))) (q (q (q (q (w 0x7cc0c285f3150a 0x27400487bb02f2 0x8bc0a986e70f1a 0xdec53a857f10c6) (w 0x1f243e08b1d0dca 0x1b9c23c815300b2 0x8ec2fa4059801e 0x3241be8075028e)) (q (w 0xa043ce409d8cc6 0x17c428680531506 0x32409b809d0bde 0x126a067c8b50cc6) (w 0x474106857f0a1a 0x33c135828705be 0x272067c059001e 0x169c58b411d826e))) (q (q (w 0x33e24780ce82a7 0x10bc0a48a910091 0x16c31786a90442 0x76c2f98037028e) (w 0x218c0da81af036e 0x223433180ca8093 0x17bc289851116b2 0x1c1c406837b0092)) (q (w 0xdc23e87948093 0x32409b8a6105be 0x12428688b5013a 0x13bc0078059019e) (w 0xdfc0c840498ba2 0x17c03a86990222 0x1bec277832480b3 0x8ea024c0490f86)))) (q (q (q (w 0x4dc2fa86630192 0x110c175845c80b7 0x9642f981da819f 0x4dc06541478a1a) (w 0xbb2065c59b0b32 0x51c2fa843f02a2 0x93423c82730636 0x3c123850d04b2)) (q (w 0x216c03d400f8092 0x1f2404182f1018a 0x1ac437385d114fe 0x2754305859b00ce) (w 0x1263e3877f096e 0x16e2f985f100b5 0x144c288805300a9 0x16c43a811d0bde))) (q (q (w 0x3c02480538cc6 0xbc426c822680ab 0xd8413e81d90f06 0x82429580590016) (w 0x9a402581f516ca 0x1eb45a882431416 0x1d400287e90696 0x19fc04c86710c66)) (q (w 0x1dcc37d866300f2 0x17443fc87c31322 0x15400788170746 0x156240879a8097) (w 0x16625b82931469 0x198c04187830275 0x2742fa81af08a2 0x1b7c28686b10192)))))))) (q (q (q (q (q (q (q (w 0x12dc02c84810f3a 0x102457982df00aa 0x12c00780090092 0xd2c00287e88093) (w 0x1243e1840900ab 0x126007804b00c6 0x1e9454381ab0f75 0x1e408b87c901ea)) (q (w 0x11744ea814505e2 0x17cc221844110c6 0x166c2cc860b0bde 0xdec48786b100ce) (w 0x1f1c3e084b70efe 0x153c168404b8dce 0x14c025405b84f2 0x1f22025c00f0092))) (q (q (w 0x9fc17882e90356 0x182c2cd89d5028a 0x1f2c4c0837d08ba 0x243c47a86b10bde) (w 0x1f1c3e084b706f6 0x2a8c3f6409d8dce 0x2a8c3ca41178f36 0x16454180370fce)) (q (w 0x1445a8117096e 0x16c01bc2df0192 0x24024809d0812 0x59c007804b00c6) (w 0x210c0a880be8093 0x93417784810496 0x32403280ce8097 0xbbc25b860b060a)))) (q (q (q (w 0x964007804a80b3 0x2a8c125404b8092 0xc4c0d8803302e2 0xce139824d00b6) (w 0xc4c04a8263017d 0x96413e82730636 0x12dc049824a80b7 0x196139825905de)) (q (w 0x1941a180ef0109 0x93401982b700b6 0xbbc12c804b096e 0x162019c00f0092) (w 0x254448784410196 0x12dc1268033048e 0xbbc12c804b04e6 0xb32019c00f0092))) (q (q (w 0xce01980598092 0xcb202dc4b70125 0x9cc02d824b1546 0xbbc25b824d0096) (w 0x240248259001e 0x602007c0590066 0x8b40c6827f03e6 0x12fc26089cf0c12)) (q (w 0x11e43e0837b117a 0x3c37387cd0b1e 0x1022024c0530067 0xcc024800915e6) (w 0x44c1a481a48097 0x3c024815d0812 0x2b22024c04b0066 0x3c02982df08fa))))) (q (q (q (q (w 0x1ef2024c0490066 0x9ac029404b837e 0x1292019c0490066 0x10341e180ad09ba) (w 0x292c07a86a30093 0x17bc2f885110412 0x90c094807900ea 0x1eb45a888b31396)) (q (w 0x18243f483070696 0x22f400282950cc6 0x1fe42c786fb09de 0x1456a40598f86) (w 0x14c402c82dd05a6 0xcc3e1800f103a 0x272c02a87ac80b3 0x163c3fc805912d6))) (q (q (w 0x3c01987c3103a 0x1f1c54b87cc8067 0xcc029c05300ab 0x145ae4059801e) (w 0x18c00484090142 0x3c019805500b2 0x120401b405982ce 0x18c00482df1592)) (q (w 0x164019805500a6 0x3c02c8617001e 0xde50684028067 0x3d40b083fd1295) (w 0x9f452d80a700a7 0x163c4d5803680ab 0x3c1598259049a 0x15342f1400f8066)))) (q (q (q (w 0x1be406c40338876 0x1e404c86650c9e 0x166238800e806f 0x4a202dc2710029) (w 0x524294876f045a 0x21646e81be80cb 0x1643e38abd080e 0x2592049c7cd15da)) (q (w 0x14bc2ec81fb0756 0x12c413f822d04ca 0x52452581d3002e 0x25645e858f0c12) (w 0x27a422586e702a2 0x163c30484ef00ca 0x1b9c3d28095117a 0x2af204ec00f0896))) (q (q (w 0x25404e80bf837e 0x112c37380930f4a 0x2843df409d801e 0x32637381d30f7a) (w 0x176457981630f81 0x5242c786e705fe 0x1ef4517830103e6 0xa2c30a40cb8142)) (q (w 0x28bc06581e7151e 0x182437380a10f7a 0x6fc58a40cb8b1e 0x182404e80c90196) (w 0x112c049858f117a 0x11c01b4093801e 0x94c2ff86f4806f 0x1f04327803701b6)))))) (q (q (q (q (q (w 0x12b425984850132 0x1b9c22586050432 0x94a04ec7a50f76 0xd1a064c1bd006e) (w 0xcc3e080c90606 0x1b9c22584ef0c3a 0xce3e685bf0afe 0x6f4064c4d51299)) (q (w 0x182c01982e90f8e 0x19c2cd8599013a 0x24c3dd86e7001e 0x11c410c40338f4a) (w 0x1efc00780330c0e 0xc7c52d82048067 0x32e0a88066813b 0x13bc032815113d1))) (q (q (w 0x181c373800f0896 0x32c05f80cf8c12 0xec4cd40338066 0x17410a8309063e) (w 0x19dc27a86a50986 0x144c52d80530cba 0x163c03285f10a1e 0xe4c4ac403b8292)) (q (w 0x35c13f8697045a 0x12ec547896105d2 0x254053803b09de 0x163c30481490dce) (w 0x112c01988bd0f4a 0xce04987bb001e 0x24ac27d81410379 0x1f1c10c84d50c16)))) (q (q (q (w 0x121c2df841d1586 0x1b9c2bf80670b32 0x9e42a780930f76 0x21c0eb405d8066) (w 0xa1418f8a99150e 0x21e03c827f0cde 0x1c421a818f05c5 0x1f2c2df81e50bd6)) (q (w 0x8b450a8a070f7a 0x18743048087043e 0x181c10c84b10966 0x9e402e86e70a62) (w 0x153c0f980930f76 0x1763e687bf0066 0x12ec0438a150095 0x18240a480cf0f8e))) (q (q (w 0x1b9c29880cb0c0e 0x24c02e81f30f76 0x183c4c6404b8066 0xf0c27682b9057a) (w 0x35c345813d0ce2 0x17c42888a5b00a6 0x281c29485d50bde 0x29c2c7822d0452)) (q (w 0x12c404388bd0962 0x163c30481491496 0x1a544ac405d917a 0x25840438053045a) (w 0x29c01d81590976 0x22f42c786090292 0x7cc025803b80ba 0x1b9c04987bb0066))))) (q (q (q (q (w 0xce298800f0896 0x12e44580350905 0x103a02ec5ff0f51 0x2c001851311a6) (w 0x90c13481f503b2 0x1a5c02e8003836a 0x26c04c86730d02 0x19c2cd8599000a)) (q (w 0x3c22580270586 0x2e15a80330a62 0x3d40b484db0339 0x177c37481c70c0a) (w 0x16140da800303ea 0x26434b867300f2 0x166404d868104d2 0x34402e859b0586))) (q (q (w 0x2c0138067000a 0xcc298800f0896 0x136c4b686108017 0x1ba445d80f5015a) (w 0xc12185ef0412 0x1d403c81b51396 0x1a5c04d86810ce6 0x1bf425886630132)) (q (w 0x1ed202ec6070966 0xa5402e87a90bfe 0x181c25680050dfa 0x3c00585310896) (w 0x151c3f9400b8066 0x15fc03b806680bb 0x2a9c14a8b788127 0x9c239809311ba)))) (q (q (q (w 0x153c02c800f0896 0x275407a40a784f2 0x1f8401a80790dd2 0x28425684d50ee6) (w 0x29c38787f3105e 0xb0c002800b00b2 0x4ba053c0330cc6 0x1640ca81ab0bfe)) (q (w 0x2e00580a71006 0x4d2053c295039d 0x18241ad837902a2 0x198c01384ef014e) (w 0x112c24280cb0c0e 0x9e0058033001e 0xa92053c1bf155d 0x14a41b685f10a12))) (q (q (w 0x181c25480a70a5e 0x2c019800f0196 0x2d8a013c02705d2 0x141cc40a7837e) (w 0x2fe0df8aa6815b 0x8242fa87150c8d 0x169c2ac893f0152 0x1d406284d70c22)) (q (w 0x9f44b0813f10ea 0x198c3b98991014e 0x3c576854f0896 0x9e42398093017e) (w 0x2b402c800f0a9e 0x9e013800b0066 0x6fc01980050fc9 0x8f2005c0270016))))))) (q (q (q (q (q (q (w 0x25644a585d9036a 0x1a0435586970856 0x12c404d80790132 0x292c2c788bd0dfa) (w 0x312013c3730586 0x17bc2f882090092 0x6d44e582430da6 0x181a024c6a30dfa)) (q (w 0x1f7a053c5950962 0x1f92054c7f10142 0x5c01340ad96da 0x1d402487b0804f) (w 0x1bf400b8027052a 0x29c16183730b1e 0x1543ed40279496 0xdcc55380790142))) (q (q (w 0x12b425987030ffa 0x9c2c788bd014e 0xcc007844b00b2 0xf7409a40278016) (w 0x2c8c1a186fd06b6 0x1744007844b0e6e 0xcc277815106e6 0x1a4a024c0270016)) (q (w 0x2564364842909b2 0x89412481b50486 0x1a9c547899106e6 0x12ec04c805f0d2e) (w 0x28dc1a186fd1322 0x1744007844b0e6e 0xcc0058373004e 0x9c0a840498092)))) (q (q (q (w 0x296c04040498092 0x2a42d785ad016e 0xf64400894b0bb2 0x1941ad82950be2) (w 0x1437e83731646 0x174439b81f3117a 0x2c019800f0896 0x5442778049004e)) (q (w 0x1ba40404055804e 0x1f6c2d785ad016e 0xbfc050894b0bb2 0x163c0f98aa70ffa) (w 0x13c40a1408186e6 0x28405b87d50bb2 0x1e43f387f70d02 0x2043b981590136))) (q (q (w 0xdcc304830708e6 0x163c45e80050dfa 0x12402a81f30896 0x3c019800b004e) (w 0x179421a805a8017 0x9e30e85170bc6 0x7c417881390021 0xce50a850d099e)) (q (w 0xcc009c3030025 0x12b4092819c8093 0x1b040df84d514ba 0x264433187ef00f2) (w 0x1c1c2e880050ee6 0x2c02c87c91056 0x9430289d480ab 0x272c2ef8243024a))))) (q (q (q (q (w 0x6d44e680031416 0x1fc09340038bde 0x12b401a85bd0802 0x13544bb8a5d088e) (w 0x42c30282a2804b 0xd844ea88a30a4e 0xaf405a80f30892 0x5bc10889a70652)) (q (w 0x1a3432a85f30bde 0x26434b800303ae 0x944dc866f0cfe 0x1e436080750cb6) (w 0x1dcc4c880ab000a 0x9ba02dc6630e0e 0x1d0c503807d07b6 0x84c02d81250b0a))) (q (q (w 0x26e435186490bde 0x1b0403a865b004a 0x2644055800500f2 0x16e33187070ee6) (w 0x43c17c817d118d 0x3b422480b114ae 0x7243ce88ad06b2 0x4fc3ee832b1546)) (q (w 0xc3d9802500b6 0x2ac00287ef0ba2 0x1e4360867f0cde 0x26434b80750cb6) (w 0x1c1c3b986631322 0x2c02c87c91056 0xe02a800f0896 0x18443de85ff08d9)))) (q (q (q (w 0x23041e584d91126 0x1ef2012c7c70a1a 0x9442d84bd0846 0x1f1c001800b116a) (w 0xd7c088402580b2 0x6d40a6887916ca 0xa545bc87ec80ab 0x1e4202dc0050896)) (q (w 0x2abc17d86d3044e 0x1f604c802d08d2 0x1f203fc4ad04d9 0xc7445a85d1037e) (w 0xe44090407d8c2a 0x1f40f9819b1162 0x17442fa802d00fe 0x2a944b080990ce2))) (q (q (w 0x16c4c883cb09b2 0x140f884cf0106 0x2c45a850d1182 0x128a016c00f00b2) (w 0xd641e18151095a 0x1544fe407d8392 0x1ea202ac5f3081a 0x1f63f887d100fa)) (q (w 0x111425683c30945 0xd8c4e9839480ff 0x75403388b114ea 0x1f403f89b90bfe) (w 0xc740af802d00aa 0x1a9c30a892d042e 0x193c338869d0cf6 0x1d426c8aa512c2)))))) (q (q (q (q (q (w 0x26404d805f0156 0x20c02d89910796 0x3c22581f1099e 0x230400588b500b2) (w 0xc01280050a1a 0x136449680ac8007 0x143446083cb000a 0x26443fe40258ffa)) (q (w 0x2c45a87bf004a 0xc3ff800300b2 0x13640c940038016 0x198c4c88b0f0796) (w 0x2aec45a820b000a 0x9602c80030016 0x5c016c1bf161d 0x2aec0128835000a))) (q (q (w 0x16400580030416 0x2e2cd81968007 0x9340cc85ff0455 0xc115401785de) (w 0x2a2c0b840258bfe 0xce40428003049a 0x15600182ef004a 0x112c0128295057d)) (q (w 0x13bc12682d5001e 0x217a012c00300aa 0x156086892d017a 0x12e26a84ad0095) (w 0x18ec05980730245 0x184401a86b113aa 0x16e25684d5085a 0x7aa02fc1e114d9)))) (q (q (q (w 0x12b440b4073820a 0x1434065849a80fb 0x11dc01282df0f3a 0x224c1e5407f801e) (w 0x5443e5408190b6 0x23043c1808100aa 0x1b9c58e87c70f92 0x9400482b500fe)) (q (w 0x71442f8b7c80ff 0xb7c3ce83e311be 0x3c23b80630012 0x8641fd4063804a) (w 0x1fc03186e70f8e 0x1ef200bc059002e 0x3dc17082e901ca 0x2457684090f8e))) (q (q (w 0x3a031c025002e 0x3dc12682db1402 0x9400b800915da 0x1224007406380c6) (w 0xfc4126407f80c6 0x3dc03f8085877a 0x5c0128009005e 0x94135801780c6)) (q (w 0xb200bc017059a 0xad410580050096 0x12c3f6402d802e 0x2a8c17a87bc805f) (w 0x1f2400b87cd0dce 0x1fb2016c02d0f8e 0x2400140638d66 0xb7c564402d805a))))) (q (q (q (q (w 0x2aec00b802d0006 0x1402e402d802e 0x13bc007844b052a 0x5c3e6870f005a) (w 0x14342c7849a801f 0x5c55d8003001e 0x1f2416f820c801f 0x3e007802d0006)) (q (w 0x12ec54783b5142d 0x1bf45918aa70f9a 0xa6c39b80050c0e 0x2841a481130752) (w 0x5c00780030012 0x10245018286800b 0x1417480030012 0x181c2578816800b))) (q (q (w 0x1ac179400f91ba 0x184430a85ad1352 0x164002402d806a 0x461918010800b) (w 0xd600b80050661 0x2bcc24080850625 0x1760128009000a 0x141a48aa3064d)) (q (w 0x1ae01a80250012 0xc4c089824f0ba5 0x9cc214806b010a 0xbbc012800900ba) (w 0x5c159858f006a 0xa002c059000a 0x14166800504d6 0x1ff2002c28f0007)))) (q (q (q (w 0x1ffc37987e502ee 0x20ac38180328013 0x5e30584ad0966 0x960018a710d95) (w 0x20cc41688c10101 0xd63b3800314e2 0x9402cc8b502a2 0xe7457485ce80bb)) (q (w 0xd4001808d0706 0xbe41568009009a 0xad402e802f002e 0x1b2a004c003116a) (w 0x1643f787a90256 0x12402d882a802f 0x12b41fd403583a6 0x5c01a802e809b))) (q (q (w 0x2600488b5056a 0x54200bc93b0b45 0xbc425e83430192 0x143446084cf12c2) (w 0x1fbc37787d10fda 0x1ae54389a6806b 0x12441584d5160d 0xd402c88b500ff)) (q (w 0x312004c4710012 0x1e0c305807b0d62 0x2cec2e880830efe 0x2c3c3f787e90fda) (w 0x5442c54035800a 0x285400b80810092 0x2adc07580ca802f 0x20ac40c85d10efe))))))))) (q (q (q (q (q (q (q (q (w 0x2401a801714c6 0x247c3f34017916a 0x1fc4173809f0a2e 0x15430e833704f2) (w 0x133c15a8b0f0fd2 0xa9a02ac0030a1a 0xd6c1ba8075089a 0x181c3048a750606)) (q (w 0x32c042c50d1182 0x2402a80998092 0x7c445a801709de 0x218c23c87e680ab) (w 0x1fa423e8a810352 0x15404c80030a1a 0x5c277800903e2 0x145c2f44055916a))) (q (q (w 0xb9c04dc57f00ce 0x27e00183370c3a 0x130423c85530319 0x7cc3038609097e) (w 0x9e404f40a1800a 0x286050858f106a 0x13441f280c70395 0x109a053c43f095e)) (q (w 0x11c1bd888d0982 0x11e4065880d0c0e 0x174423e879d014e 0xb2054c70709de) (w 0x2034029804702b6 0x11f423c80790f3a 0x22f45178aa10982 0x2843d980a9106a)))) (q (q (q (w 0x206438382b5142a 0x2400b80550fde 0x22d404c87e5005b 0x1ffc00b84ef03e2) (w 0x296c1114017805a 0x1f6c1d38285005b 0x133c01a807f0102 0x143443d80831182)) (q (w 0x1aa01ac0170012 0x25843b989d5050a 0x206450a84b710b6 0xd43f7882b0fba) (w 0xc201ac0170012 0x360d68023001a 0x9e422f8153046d 0x13c00687a9030a))) (q (q (w 0xdec431847d0f22 0x143427784790fce 0x3600180050afe 0x14376829f09a1) (w 0x1824260827e808f 0x1f44144800d0c0e 0x5c0048b0f0fd2 0x143446088b5006a)) (q (w 0xa14083400d800a 0x2a62029c7d708ca 0xfe3c7803f03a2 0x117c003812d0135) (w 0xc30e806704f2 0x8c2198030800f 0xdec43187a7035a 0x55c12a850d0faa))))) (q (q (q (q (w 0xfc0038241004e 0xe9423c847d009e 0x19c2bf83c70106 0x22d40f88049010a) (w 0xc7c563402389de 0x12402980230372 0x22d404184cf001a 0x2428683a503e2)) (q (w 0x3601a84ef002e 0x8e543889f0059 0x1f7418f8285160e 0x29c05740278fde) (w 0x20640138a15005b 0x2400687070fde 0x2601a84ef002e 0xc7c14280231255))) (q (q (w 0x12404087d3001b 0x243f288b5142a 0x2600487ff002e 0x35200bc0050099) (w 0x74c3f04023863e 0xffc57440278dd6 0x1b40c783bb04ae 0x1f7a018c0030c3a)) (q (w 0x184c4248139019a 0x1f6c3758016806b 0xf3c3c38384807f 0x230413f404d8122) (w 0x1ff202ac00500a7 0x29c43f8406b895a 0x2bc3cb406d8006 0x2060358b1880ff)))) (q (q (q (w 0x1e5a02ac4b300a9 0x1caa041c79b0efe 0x3c05d89ef076e 0x28c53f8af300ce) (w 0x216001854d082e 0x266c04180f10051 0xd0c0338b3b02aa 0x2142408a7f0012)) (q (w 0x2c02014c4730012 0x11cc014800914fe 0x74c40e402988f2 0x3c00b83cc8107) (w 0x53c0a8802908f2 0x266a048c48108e6 0x26601381d310e6 0x5c3f681d3105d))) (q (q (w 0x52c14c873e8137 0xd0c5918b5d1682 0x24423984790143 0x20c3f440298052) (w 0x246142809c8107 0x7a445380dd02e5 0x27600182fb1512 0x632051c0910fc1)) (q (w 0x1fa455080a786f6 0x18240a487f30fce 0x2a655680050c0e 0x153c13c847100ed) (w 0xde50a803680ef 0x12c43d8879b1016 0x140a784ad0966 0x1e6c1d6880a8157)))))) (q (q (q (q (q (w 0x30c02d86f90f62 0xc0c00582ad0cca 0x2ac305860705f2 0xad4238802f029e) (w 0x112c00485d10a62 0x2e00184770052 0x14c43ed80910fd9 0x24298805b0012)) (q (w 0x2c2e8856908e2 0x544004802900ee 0xfb456980e88017 0x2e001800b0b3a) (w 0x21dc56181e516a9 0x1de2df854f04f2 0x205a03ec4af00f9 0x47c01640ab80b6))) (q (q (w 0x182c11880ab087e 0x14c4007802f00fa 0xdc3d6402f8012 0x12cc25888070fd2) (w 0xde0028029095e 0x15f411f84130029 0xb1a03ec1a30382 0x1f415588e50682)) (q (w 0x11f452485e907de 0xad4017861d066e 0x2c2df85d102a2 0xc014800900ee) (w 0x1fa404887d680ef 0x1f5203ec0090a62 0x17442988091121e 0x12bc36184af087e)))) (q (q (q (w 0x1dc2b4807d087e 0x1744004800b0052 0x17741d8407782a2 0x63c12b83570666) (w 0x54415a802f0c3a 0xfb400580090ba2 0xc03b859d15a6 0x5406f80e0805f)) (q (w 0x1c9c43b893f0ab2 0xc1f685bf0a9e 0x181c257807c8157 0x2c03b857f005e) (w 0x2e2e881510ad2 0xbe001854f08c1 0x266c011800103a5 0x18c01380110146))) (q (q (w 0x5442b480090a62 0x14c405187f28003 0x11c400040118012 0x600580090226) (w 0x5442b480990021 0x44c00080a90047 0x24014800b03e6 0x9e2e485588003)) (q (w 0xaec11c84050112 0x1ea2031c003082e 0x1404c86ef012a 0x15a422580630022) (w 0x2c014824502a2 0x40a008c0090002 0xaec1638405004e 0x8c35e4027882e))))) (q (q (q (q (w 0x91401381510022 0x2400580290002 0x2e2c786fc8003 0x24298805b0ff9) (w 0x11c400085d102a2 0x1f9c38f87e88023 0x1bcc01687f88047 0xa40088023142a)) (q (w 0x20a008c1510002 0x12bc23880278df6 0x440a880811632 0x281c3f840018002) (w 0x4454c80388023 0x83c0e281a90002 0x153c13c828315ee 0x46014804f0012))) (q (q (w 0x203c3cf828d0f69 0xab40d480c3140e 0x1f7a016c0030556 0x7e401a40398122) (w 0x1dbc44982fd00ea 0xc040a4850f00ca 0x242988039006b 0xe600080670dfa)) (q (w 0x182417c8a690021 0x46001800100ce 0xb60018a690059 0x403380390c0d) (w 0x1b417c802d00b7 0x4033844b0c12 0x462e880110052 0x44031c0010261)))) (q (q (q (w 0x1cec1bc80868023 0x181c0a581550702 0x1403386090dfa 0x62c57181ec80ef) (w 0x123450488c9009e 0xc0c18080770c3a 0x14c4036860905f2 0x4400080670052)) (q (w 0x2bac004854f03e6 0xfd203bc0090a9e 0xbf44498075076a 0x2384032876f00fb) (w 0x1bf41c0814b0a1e 0x19c30483010606 0x3a040c47d00cb 0x7c033808108fa))) (q (q (w 0x20e57380d28103 0x101412b80431095 0x142c0c581830106 0xc1e3861d066e) (w 0x1f541bd8b2e810f 0x1824014800d0072 0x13bc043800100ce 0x7c25485d100ca)) (q (w 0xa4000801100da 0xdc03f40398012 0x7c0408039095a 0x19c37e80090022) (w 0x4014807700da 0x1ff43b9807c8023 0x200437e87e50602 0x19c30386090292))))))) (q (q (q (q (q (q (w 0x7e00884710002 0x20043fb8b2b0ff1 0x4400f803780ce 0x20b2008c0010052) (w 0x19c41c880f02b2 0x2340dd817a803f 0x222404582ab055a 0x7cc00f80350006)) (q (w 0x1bf459182f90012 0xa4303844b00da 0xd6008800100ce 0x1d1c2bd8a2f03cd) (w 0xbe401a802d00b6 0x112c03686fd1646 0x403380110052 0x234001402d88e2))) (q (q (w 0xb6031802c806b 0x255c18e88a50105 0x11bc19986f08073 0x16e05d82c9058e) (w 0xe4031c245082e 0xf1c006819f08fa 0x2600184ef0012 0x2cf45a1888d014d)) (q (w 0x67a006c00500ce 0x34424861307ce 0x24036403983e6 0x401680290142) (w 0x12bc01340098022 0x44303802d0012 0xbfa004c00100ce 0x25c47f85d30932)))) (q (q (q (w 0x16a4483844b10b2 0x200401b88030fee 0x181c0a486fd0012 0x19c01480111646) (w 0x21ac04d40018002 0x2dcc3034009804e 0x1d409c83f48023 0x13c0528102804f)) (q (w 0x78c444834915de 0x12c01240298006 0x1ea012c2b50fda 0x1fa459d8291018a) (w 0x4cc08a847712c2 0x1b343c8850d0f06 0x1fb401287d105b2 0x174400087ef0dde))) (q (q (w 0x1bec0134025800a 0x52c25d83011126 0x216c1a18609096e 0x2a74395402d80ce) (w 0x5c019882a8097 0x9445a805d0026 0x1ec4170879a804b 0xb60a8802c80bb)) (q (w 0xf601e892b02a9 0x1e6a016c4d70059 0x1f6a032c7db05b2 0xdaa03ac7b105ae) (w 0xb8437140778792 0x1f4203dc42d002e 0x16c203ec79105b2 0xc743098b1b11c2))))) (q (q (q (q (w 0xbe40a888c90ece 0x27c30e84790c12 0x2062040c47104f2 0x26ac25987e90066) (w 0x204041c8b50c0e 0x942388279013e 0x2afc43185b08103 0x1bc05c81a90ece)) (q (w 0xcfc30988a704be 0x23240c5831d15c6 0x182425482f90a16 0x117c13c861d0c0e) (w 0x1c0018025009e 0x11f42388479009e 0x1e0408025078e 0x1be3eb82d90f2d))) (q (q (w 0xb6400980330fb9 0x8c22a802b00fe 0x1bc21f84af08f2 0x204003847d08e2) (w 0xd3a003c0250002 0x7ba009c5eb0eae 0x1c41628043009a 0x9c413b83450096)) (q (w 0x12a417c850b0026 0xcdc30e86070c12 0x11e412083c70062 0x12a009c0030196) (w 0x27c2f182710b82 0x904041857f00c2 0xcdc238801308f2 0x1c012861d0002)))) (q (q (q (w 0x11f447540138006 0x9400080070026 0x29c40a88800800f 0x1243f240138006) (w 0x1c3ff8013116a 0x423b8202800f 0x54433e87b48027 0x174001807b14e2)) (q (w 0x9657684770047 0x153c579827905a1 0x18542698adc8063 0x3ec54480ff063a) (w 0x94042403385f6 0xcc1308001000e 0x960038001004a 0xce0578017102d))) (q (q (w 0xe84272890b00b5 0x11c401882cf0b8a 0x1c012800308fa 0x3fc447809c804b) (w 0xbec12d841f12a6 0x1c00083f316be 0x153c43b4025804a 0x30400780188063)) (q (w 0x11ba007c00301ba 0x3c1cf8559137a 0x153c049803106ca 0x86a007c2790902) (w 0x3c00cc00303ba 0x3f40208050801f 0x11f423b854f001e 0x60c022400f800e)))))) (q (q (q (q (q (w 0x134c45586108063 0x7fc15740418542 0x21bc58688fb077e 0x5d4080816b062e) (w 0x153c02080f90062 0xc1cd801904f2 0xc6007800708e6 0x1062e284310bcd)) (q (w 0x2241f581f708cd 0xc02085590bce 0x11bc09883d08087 0x153c04680430a7e) (w 0xc01781a704f2 0xe0c0988076808b 0x10c00a853f0202 0x9e42a7808d0082))) (q (q (w 0x114001802f034e 0x13c57b805f04c2 0x1c00c854f0062 0x9ec0964019801e) (w 0x5fc2df818314ce 0x17c10785eb0bda 0x187423c804f08be 0x153c13c800f0032)) (q (w 0x23aa007c003000e 0xb200cc00108ee 0xe2400c803d00f6 0x3c03a88eb0212) (w 0x23ac23e8001004a 0x3e0128001001e 0x80a00cc2d90fa9 0x10f2016c0010902)))) (q (q (q (w 0x2ac2d2402f8236 0xbc2f585e304ea 0xc64156402f8a9e 0x156449f80dd005e) (w 0x80c45280030a9e 0xa5c0168001169a 0x940078563000e 0x423e8202800f)) (q (w 0x1e0078025000e 0x82c45a801700b1 0x2b22007c007161e 0x8d2012cac705b2) (w 0xc7430985a715ce 0x3c016c9571112 0x240a880a0801f 0xbe00384730013))) (q (q (w 0xc600384770011 0x224c26b8027003d 0x2cdc37e885b142a 0x1c3b9873700da) (w 0x10b416c803e803f 0xc4032801f02a2 0x3c0f98001005e 0xed200fc471001f)) (q (w 0x2b7c1c38b23097e 0x22d420a871f02a2 0x12c23c861707ee 0x1c587801f13ba) (w 0x12240124027801e 0x9c00780070002 0x5941608314805f 0xf5c034850d03e2))))) (q (q (q (q (w 0x1c7c495831f0ebe 0x6343044031800a 0x20d4550837b0b1e 0x22d43af8031000a) (w 0x9430b8481082a 0x1c0008b0f158e 0x9c00784ef03e6 0x1f40004025805e)) (q (w 0xb60168024804f 0x1d7c0a880391645 0x94387881d015e 0x1c0f980a90212) (w 0x2122012c01f0902 0x67c591875f001a 0x2c0e9815104ba 0xb40f980a9004a))) (q (q (w 0x360038481003e 0x6341bd80190041 0x22f430484c1097e 0x14154806f0b1e) (w 0x1aac2d6842a8033 0xb2c03c85d50bb2 0x12fc18086fd145e 0x22f41d186090982)) (q (w 0x9c15480190b1e 0xb400f800d00de 0x40f9800f09de 0xb8402b400d800e) (w 0x11c4011400f9592 0x66006800108ee 0x11f4004c0070012 0x139423c8062803f)))) (q (q (q (w 0x23ac0078003059e 0x1c0008009003e 0x1e5a004c019001a 0x2ac2006c7ad05c2) (w 0x4c1a480070012 0x440a8400f8012 0x12042c7800f006e 0x3e00480071006)) (q (w 0x2bcc20f82330051 0x1c55889571112 0x4004800f0406 0x1c0738ab0801f) (w 0x240078b4d16be 0x2ba000c0030002 0x2003c4550056 0x21ac37d4009837e))) (q (q (w 0x42423e80090066 0x3e00180011692 0x1c3a008c5ff0001 0x10fc003400b8016) (w 0x1dbc02940078ff2 0x52400082e50dfa 0x4e002850f0c0e 0x4211800f00d5)) (q (w 0x4c40040198012 0x3c2448b728027 0x3c2448109000e 0xa003c0190012) (w 0xab4001400f8616 0x7e15580028033 0xa010c2510005 0x1413f402394e2)))))))) (q (q (q (q (q (w 0x9e1888002804b 0xa014c1a70005 0x2254001402d8112 0xc61bb8002805f) (w 0xa019c1190005 0x1401d40038036 0x1600280948037 0xf7c02340378f5a)) (q (w 0x182c22a82310056 0x10fc257800105ca 0x6fa015c4af0c0e 0x41a187f9095e) (w 0xee00b87b08073 0x22d41a184b100a9 0x19c00082e50c12 0xf600480110ece))) (q (q (w 0x38c30e84c50439 0x9e4014804102da 0x153c0188035004e 0x9e000800f000e) (w 0x20b4012c1890049 0x6fc46e84b10076 0x182437e83430292 0x9c033800105ca)) (q (w 0x9e238803d0022 0xa61a5802b037d 0x943d6403b8002 0x2401584b11036) (w 0x182437e81490076 0x9c00880670686 0x684013c00105ca 0x11c4004801100ce)))) (q (q (q (w 0x1eac01288008057 0x440158038804b 0x6c4014027804e 0x6e00382030fa6) (w 0xc7400a83a10539 0x22244ab833500e6 0xca00ac03d0002 0x17341a6808f08e2)) (q (w 0x7f410083c501c6 0xb41c1839f06d6 0xc401a802f0032 0x14c400d4019801e) (w 0x9c005844b007a 0xf400080150032 0x560f98011004e 0x68c17b80030039))) (q (q (w 0x7c19588ad00e6 0x92001c00f0042 0x2c8c25984b10016 0x9c00082e50c0e) (w 0x54004801100ce 0x1ec4002882e801f 0x181c256800b08e2 0x4007800311d6)) (q (w 0x19c2258027000e 0xe00a80090022 0x2c8a000c0010052 0x4400080670026) (w 0xdc40e4001804e 0xd0c00484af001a 0xc00580010022 0xb54000c007004e))))) (q (q (w 0x54401182be8007 0x5c17740058002 0xe00280010006 0x243c139400788e2) (w 0x12bc23c800104b2 0xc0008259087e 0x5000e 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have good : Claims4 f s2440369 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4097 u32 32),(R u1 Z5 1),(R u1 Z5 1)⟩,Z981,(R u7 Z1974 7),(R u125 (R u121 Z3150 121) 125)⟩,⟨(R u7 (R Z298 u5 5) 7),(R u57 Z1225 57),(R u108 (R u107 Z2258 107) 108),Z3550⟩,⟨(R u107 Z513 107),(R u62 Z1490 62),(R u108 Z2466 108),Z3922⟩,⟨Z752,Z1720,(R u50 Z2754 50),Z4005⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4132,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1063 6),Z2019,(R (R Z3313 u126 126) u127 127)⟩,⟨(R u71 (R u70 Z342 70) 71),(R (R Z1291 u58 58) u154 154),(R (R Z2299 u61 61) u173 173),Z3651⟩,⟨Z590,(R u63 Z1549 63),(R u50 Z2548 50),Z3945⟩,⟨(R u65 Z821 65),(R u107 Z1789 107),(R (R Z2800 u114 114) u126 126),Z4028⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u7 Z1116 7),(R u57 Z2072 57),Z3382⟩,⟨(R (R Z417 u89 89) u105 105),(R (R Z1348 u59 59) u155 155),(R u62 Z2348 62),Z3820⟩,⟨(R u6 Z647 6),Z1615,(R (R Z2641 u113 113) u123 123),Z3963⟩,⟨(R Z894 u114 114),(R Z1874 u5 5),Z2835,Z4051⟩⟩,⟨⟨(R u70 Z271 70),Z1158,(R u108 Z2156 108),Z3446⟩,⟨Z457,Z1395,(R u107 Z2409 107),Z3904⟩,⟨(R u7 Z701 7),(R u1 Z1650 1),(R Z2695 u114 114),Z3985⟩,⟨Z931,(R u6 Z1925 6),Z2904,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4104,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1000,(R u71 Z1988 71),(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨(R u71 Z308 71),(R u57 Z1232 57),(R u108 Z2262 108),Z3602⟩,⟨Z527,(R Z1502 u32 32),(R u108 Z2480 108),Z3928⟩,⟨Z771,(R Z1743 u114 114),(R u50 Z2760 50),Z4009⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4137,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1071 6),Z2028,Z3320⟩,⟨Z368,(R (R Z1316 u89 89) u92 92),Z2329,Z3689⟩,⟨(R Z602 u5 5),(R Z1555 u32 32),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3949⟩,⟨Z845,Z1806,(R u63 Z2808 63),Z4034⟩⟩,⟨⟨Z162,(R u7 Z1126 7),(R Z2086 u43 43),Z3388⟩,⟨Z428,(R (R (R Z1372 u89 89) u92 92) u123 123),Z2359,Z3854⟩,⟨(R u6 Z653 6),Z1623,(R (R Z2646 u113 113) u123 123),Z3969⟩,⟨Z902,Z1883,Z2844,Z4057⟩⟩,⟨⟨(R u70 Z276 70),(R Z1187 u32 32),(R u108 (R u107 Z2203 107) 108),Z3488⟩,⟨Z466,Z1431,(R u107 Z2419 107),Z3908⟩,⟨(R u71 Z714 71),(R u65 Z1673 65),Z2700,(R Z3989 u32 32)⟩,⟨Z939,(R u70 Z1944 70),Z2909,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4109,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1019,(R u71 Z1999 71),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R u71 Z312 71),Z1270,(R u108 Z2268 108),Z3613⟩,⟨(R (R Z551 u44 44) u140 140),Z1512,(R u57 (R u50 Z2496 50) 57),Z3932⟩,⟨Z784,Z1749,(R u50 Z2765 50),Z4018⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4144,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1077 6),Z2040,Z3352⟩,⟨(R u1 Z377 1),(R (R Z1320 u89 89) u122 122),(R u62 Z2337 62),Z3697⟩,⟨Z619,Z1565,Z2594,(R Z3953 u32 32)⟩,⟨Z856,(R (R (R Z1823 u44 44) u52 52) u164 164),(R u63 Z2817 63),Z4040⟩⟩,⟨⟨Z190,(R u71 Z1139 71),Z2126,Z3417⟩,⟨Z437,Z1378,(R Z2381 u126 126),Z3896⟩,⟨(R u70 Z670 70),(R Z1636 u92 92),Z2681,Z3973⟩,⟨Z913,Z1905,Z2859,Z4063⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1198,(R u108 (R u107 Z2250 107) 108),Z3501⟩,⟨Z480,(R (R Z1452 u61 61) u157 157),Z2437,Z3912⟩,⟨(R u71 Z723 71),(R u50 Z1696 50),Z2713,Z3993⟩,⟨Z950,(R u70 Z1950 70),(R u57 Z2927 57),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4117,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1045,(R u71 Z2004 71),Z3308⟩,⟨(R u7 (R u6 Z316 6) 7),Z1277,Z2278,Z3641⟩,⟨(R u108 Z566 108),(R Z1531 u126 126),(R u57 Z2503 57),Z3940⟩,⟨(R u1 Z798 1),Z1778,(R u62 (R u50 Z2770 50) 62),Z4023⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4158,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1100 70),Z2051,Z3375⟩,⟨(R Z391 u137 137),(R (R Z1344 u59 59) u155 155),Z2342,Z3746⟩,⟨Z633,(R Z1582 u127 127),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3957⟩,⟨Z866,(R u108 Z1836 108),(R u63 Z2823 63),Z4045⟩⟩,⟨⟨(R u6 Z258 6),(R u71 Z1152 71),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3427⟩,⟨Z446,Z1385,(R u63 Z2392 63),Z3900⟩,⟨(R u7 Z694 7),Z1640,Z2691,Z3981⟩,⟨Z924,(R u6 Z1920 6),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4068⟩⟩,⟨⟨(R u7 Z292 7),Z1207,(R u108 (R u107 Z2254 107) 108),Z3521⟩,⟨(R u107 Z504 107),Z1481,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3916⟩,⟨(R u71 Z732 71),(R u50 Z1705 50),(R (R Z2725 u61 61) u181 181),Z3999⟩,⟨(R (R Z976 u52 52) u148 148),(R u7 Z1965 7),(R u108 Z3095 108),(R Z4091 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4098 u32 32),(R u1 Z6 1),(R u1 Z6 1)⟩,Z990,(R u7 Z1976 7),(R (R (R u125 Z3155 125) u126 126) u127 127)⟩,⟨(R u71 Z301 71),(R u57 Z1226 57),(R u108 (R u107 Z2259 107) 108),Z3585⟩,⟨(R u107 Z516 107),(R u62 Z1491 62),(R u108 Z2468 108),Z3923⟩,⟨(R Z760 u32 32),Z1724,(R u62 Z2755 62),Z4006⟩⟩,⟨⟨⟨Z35,Z4134,Z35,Z35⟩,(R u6 Z1065 6),Z2022,Z3317⟩,⟨(R u71 (R u70 Z343 70) 71),(R (R Z1292 u58 58) u154 154),(R (R Z2300 u61 61) u173 173),Z3661⟩,⟨Z596,(R u63 Z1550 63),(R u50 Z2551 50),Z3946⟩,⟨(R u65 Z824 65),Z1799,(R (R Z2801 u114 114) u126 126),Z4029⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u7 Z1118 7),(R u57 Z2074 57),Z3384⟩,⟨Z421,Z1365,Z2351,Z3823⟩,⟨(R u6 Z648 6),Z1617,(R (R Z2642 u113 113) u123 123),Z3964⟩,⟨(R Z896 u114 114),(R Z1875 u5 5),Z2836,Z4052⟩⟩,⟨⟨(R u70 Z273 70),Z1163,(R u108 Z2158 108),Z3469⟩,⟨Z459,(R Z1400 u32 32),Z2410,Z3905⟩,⟨(R u7 Z703 7),(R u1 Z1655 1),(R Z2696 u114 114),Z3986⟩,⟨Z933,(R u70 Z1935 70),Z2906,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4105,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1001 u92 92),(R u71 Z1991 71),(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨(R u71 Z309 71),(R u57 Z1234 57),(R u108 Z2264 108),Z3606⟩,⟨Z528,Z1508,Z2485,Z3929⟩,⟨Z775,(R Z1744 u114 114),(R u62 Z2761 62),Z4015⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4141,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1073 6),Z2033,Z3321⟩,⟨(R u1 Z370 1),(R (R (R Z1317 u89 89) u92 92) u122 122),Z2330,Z3690⟩,⟨(R Z604 u5 5),Z1561,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3950⟩,⟨Z847,Z1812,(R u63 Z2811 63),(R Z4035 u32 32)⟩⟩,⟨⟨Z163,(R u7 Z1127 7),Z2117,Z3390⟩,⟨Z431,(R (R Z1373 u92 92) u123 123),Z2366,Z3866⟩,⟨(R u70 Z661 70),Z1629,Z2678,Z3970⟩,⟨Z903,Z1884,Z2845,Z4058⟩⟩,⟨⟨(R u70 Z277 70),(R Z1189 u32 32),(R u108 (R u107 Z2205 107) 108),Z3489⟩,⟨Z469,Z1433,(R u107 Z2421 107),Z3909⟩,⟨(R u71 Z717 71),(R (R Z1687 u105 105) u113 113),Z2703,(R Z3990 u32 32)⟩,⟨Z942,(R u70 Z1946 70),Z2910,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4110,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1025 u5 5),(R u71 Z2000 71),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R u71 Z313 71),Z1272,(R u108 Z2269 108),Z3632⟩,⟨(R (R Z552 u44 44) u140 140),Z1513,(R u57 (R u50 Z2497 50) 57),Z3933⟩,⟨Z787,Z1752,(R u50 Z2766 50),(R Z4019 u32 32)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4153,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1086 70),Z2043,Z3353⟩,⟨(R u1 Z379 1),(R (R Z1321 u92 92) u122 122),(R u62 Z2339 62),Z3701⟩,⟨Z622,Z1566,Z2607,(R Z3954 u32 32)⟩,⟨(R u50 Z858 50),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2819,Z4042⟩⟩,⟨⟨(R u6 Z255 6),(R u71 Z1142 71),Z2135,Z3422⟩,⟨Z440,Z1379,Z2382,Z3897⟩,⟨(R u70 Z673 70),Z1637,Z2682,Z3974⟩,⟨Z916,(R u6 Z1912 6),(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4064 u32 32)⟩⟩,⟨⟨(R u7 Z285 7),Z1200,(R u108 (R u107 Z2251 107) 108),Z3505⟩,⟨(R Z496 u43 43),(R (R Z1453 u61 61) u157 157),Z2439,(R Z3913 u32 32)⟩,⟨(R u71 Z726 71),Z1698,(R (R Z2721 u61 61) u181 181),Z3994⟩,⟨Z951,(R u70 Z1951 70),(R u57 Z2928 57),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4118,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1051 u69 69),Z2005,Z3309⟩,⟨(R u7 (R u6 Z317 6) 7),Z1280,Z2280,Z3642⟩,⟨(R u108 Z571 108),(R Z1532 u126 126),(R u57 Z2505 57),Z3941⟩,⟨(R u1 Z806 1),(R u107 Z1780 107),(R u62 (R u50 Z2771 50) 62),Z4024⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4159,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1102 70),Z2054,Z3376⟩,⟨(R u65 Z396 65),(R (R Z1345 u59 59) u155 155),(R u62 Z2343 62),Z3750⟩,⟨(R u6 Z641 6),(R Z1583 u127 127),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3958⟩,⟨Z873,Z1837,(R u63 Z2824 63),Z4048⟩⟩,⟨⟨(R u6 Z262 6),(R u71 Z1153 71),(R (R Z2142 u58 58) u170 170),Z3441⟩,⟨Z447,Z1389,(R u63 Z2396 63),Z3901⟩,⟨(R u7 Z695 7),(R u1 Z1644 1),Z2692,Z3982⟩,⟨Z926,(R u6 Z1921 6),Z2895,Z4069⟩⟩,⟨⟨(R u7 Z294 7),Z1212,(R u108 (R u107 Z2255 107) 108),Z3524⟩,⟨Z506,Z1486,(R (R Z2459 u64 64) u176 176),Z3917⟩,⟨Z735,(R u50 Z1707 50),(R u125 Z2735 125),Z4000⟩,⟨(R (R Z977 u52 52) u148 148),(R u7 Z1967 7),(R (R (R Z3100 u92 92) u122 122) u123 123),(R Z4093 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4099 u32 32),(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z998 u92 92),(R u7 Z1977 7),(R u62 Z3178 62)⟩,⟨(R u71 Z302 71),(R u57 Z1229 57),(R u108 Z2260 108),Z3598⟩,⟨(R u107 Z519 107),(R u62 Z1499 62),Z2476,Z3924⟩,⟨(R Z763 u32 32),Z1730,(R u62 (R u50 Z2758 50) 62),Z4007⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4135,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1067 6),Z2023,Z3318⟩,⟨(R u71 (R u70 Z344 70) 71),(R (R Z1293 u58 58) u154 154),(R (R Z2302 u61 61) u173 173),Z3663⟩,⟨Z599,(R u63 Z1552 63),(R u50 Z2560 50),Z3947⟩,⟨(R u65 Z830 65),Z1800,(R (R Z2804 u114 114) u126 126),Z4032⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u7 Z1120 7),(R u57 Z2081 57),Z3385⟩,⟨Z424,(R (R (R Z1370 u89 89) u92 92) u123 123),Z2356,Z3824⟩,⟨(R u6 Z650 6),Z1621,(R Z2643 u113 113),Z3967⟩,⟨Z898,Z1879,Z2838,Z4054⟩⟩,⟨⟨(R u70 Z274 70),Z1176,Z2161,Z3470⟩,⟨Z460,Z1428,(R u107 Z2413 107),Z3906⟩,⟨(R u7 Z704 7),(R u1 Z1658 1),(R Z2697 u114 114),Z3987⟩,⟨Z935,(R u70 Z1938 70),Z2907,(R Z4077 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4107,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1002 u92 92),(R u71 Z1994 71),(R (R u62 (R (R Z3183 u58 58) u61 61) 62) u190 190)⟩,⟨(R u71 Z310 71),(R u57 Z1235 57),(R u108 Z2265 108),Z3608⟩,⟨Z538,Z1509,(R u57 (R u50 Z2490 50) 57),Z3930⟩,⟨Z777,(R Z1745 u114 114),(R u62 Z2762 62),Z4016⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4142,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1074 6),Z2034,Z3328⟩,⟨(R u1 Z373 1),(R (R (R Z1318 u89 89) u92 92) u122 122),(R u62 Z2332 62),Z3691⟩,⟨Z607,Z1562,(R (R (R u50 Z2566 50) u58 58) u178 178),Z3951⟩,⟨(R u50 Z849 50),(R (R (R Z1820 u44 44) u52 52) u164 164),(R u63 Z2814 63),Z4037⟩⟩,⟨⟨Z187,(R u7 Z1129 7),Z2122,Z3413⟩,⟨Z433,(R (R Z1374 u89 89) u123 123),Z2368,Z3868⟩,⟨(R u70 Z664 70),(R Z1634 u92 92),Z2679,Z3971⟩,⟨Z905,Z1890,(R Z2856 u127 127),Z4059⟩⟩,⟨⟨(R u70 Z278 70),Z1194,(R u107 Z2214 107),Z3491⟩,⟨Z474,(R (R Z1450 u61 61) u157 157),(R Z2432 u127 127),Z3910⟩,⟨(R u71 Z720 71),Z1693,Z2704,Z3991⟩,⟨Z945,(R u70 Z1947 70),Z2911,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4114,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1027 u5 5),(R u71 Z2002 71),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R u71 (R Z314 u69 69) 71),Z1274,(R u108 Z2275 108),Z3633⟩,⟨(R (R Z553 u44 44) u140 140),Z1518,(R u57 Z2499 57),Z3934⟩,⟨Z792,(R Z1768 u43 43),(R u62 Z2767 62),Z4020⟩⟩,⟨⟨⟨Z88,Z4154,Z88,Z88⟩,(R u70 Z1089 70),Z2045,Z3372⟩,⟨(R u1 Z383 1),Z1322,Z2340,Z3703⟩,⟨(R Z627 u69 69),Z1571,Z2613,Z3955⟩,⟨(R u50 Z860 50),(R (R (R Z1825 u44 44) u52 52) u164 164),(R u63 Z2820 63),Z4043⟩⟩,⟨⟨(R u6 Z256 6),(R u71 Z1144 71),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3424⟩,⟨Z442,Z1383,(R u63 Z2385 63),Z3898⟩,⟨(R u70 Z676 70),(R Z1638 u92 92),Z2683,Z3979⟩,⟨Z919,(R u6 Z1914 6),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4065⟩⟩,⟨⟨(R u7 Z286 7),Z1202,(R u108 (R u107 Z2252 107) 108),Z3517⟩,⟨(R Z500 u43 43),(R (R Z1454 u61 61) u157 157),Z2444,(R Z3914 u32 32)⟩,⟨(R u71 Z729 71),(R u50 Z1701 50),(R (R Z2722 u61 61) u181 181),Z3997⟩,⟨(R (R Z973 u52 52) u148 148),Z1952,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4119,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1053 u69 69),Z2011,Z3310⟩,⟨(R u7 (R u6 Z318 6) 7),Z1281,Z2283,Z3645⟩,⟨(R Z574 u92 92),Z1534,(R u57 Z2506 57),Z3943⟩,⟨(R u1 Z811 1),(R u107 Z1783 107),Z2782,Z4026⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4162,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1103 70),Z2059,Z3378⟩,⟨(R u65 Z399 65),(R (R Z1346 u59 59) u155 155),(R u62 Z2345 62),Z3756⟩,⟨(R u6 Z642 6),(R Z1584 u127 127),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3961⟩,⟨Z876,(R u108 Z1839 108),Z2829,Z4049⟩⟩,⟨⟨(R u6 Z263 6),(R u71 Z1155 71),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3443⟩,⟨Z450,Z1390,(R u63 Z2398 63),Z3902⟩,⟨(R u7 Z697 7),(R u1 Z1647 1),Z2693,Z3983⟩,⟨Z928,(R u6 Z1923 6),Z2898,Z4071⟩⟩,⟨⟨(R u7 Z295 7),(R u57 Z1220 57),(R u108 (R u107 Z2256 107) 108),Z3545⟩,⟨(R u107 Z507 107),Z1487,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3918⟩,⟨Z739,(R u50 Z1710 50),(R Z2749 u113 113),Z4003⟩,⟨Z978,(R u7 Z1968 7),(R u125 (R u121 Z3148 121) 125),(R Z4094 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4102,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z999 u92 92),(R u7 Z1978 7),(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨(R u71 Z303 71),(R u57 Z1231 57),(R u108 Z2261 108),Z3599⟩,⟨Z521,(R u62 Z1500 62),(R u108 Z2479 108),Z3927⟩,⟨Z768,(R Z1742 u114 114),(R u50 Z2759 50),Z4008⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4136,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1069 6),Z2025,Z3319⟩,⟨(R u71 (R u70 Z345 70) 71),(R (R Z1294 u58 58) u154 154),(R Z2324 u105 105),Z3670⟩,⟨(R Z601 u5 5),(R u63 Z1553 63),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3948⟩,⟨(R (R Z840 u89 89) u113 113),Z1803,Z2806,Z4033⟩⟩,⟨⟨Z161,(R u7 Z1124 7),(R u57 Z2083 57),Z3386⟩,⟨Z425,(R (R (R Z1371 u89 89) u92 92) u123 123),Z2357,Z3825⟩,⟨(R u6 Z651 6),Z1622,(R (R Z2644 u113 113) u123 123),Z3968⟩,⟨Z900,Z1880,Z2839,Z4055⟩⟩,⟨⟨(R u70 Z275 70),(R Z1184 u32 32),(R (R Z2168 u105 105) u122 122),Z3472⟩,⟨Z463,Z1430,(R u107 Z2415 107),Z3907⟩,⟨(R u7 Z706 7),(R u65 Z1670 65),(R Z2699 u114 114),Z3988⟩,⟨Z937,(R u70 Z1941 70),Z2908,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4108,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1003 u92 92),(R u71 Z1997 71),(R u63 Z3231 63)⟩,⟨(R u71 Z311 71),Z1269,(R u108 Z2267 108),Z3610⟩,⟨(R (R Z550 u44 44) u140 140),Z1510,(R u57 (R u50 Z2493 50) 57),Z3931⟩,⟨Z781,Z1746,(R u62 (R u50 Z2764 50) 62),Z4017⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4143,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1076 6),Z2035,Z3351⟩,⟨(R u1 Z376 1),(R (R (R Z1319 u89 89) u92 92) u122 122),(R u62 Z2335 62),Z3696⟩,⟨Z609,Z1563,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3952⟩,⟨(R u50 Z854 50),(R (R Z1821 u44 44) u164 164),(R u63 Z2815 63),Z4039⟩⟩,⟨⟨Z189,(R u7 Z1130 7),Z2124,Z3415⟩,⟨Z434,Z1377,(R Z2379 u126 126),Z3895⟩,⟨(R u70 Z667 70),(R Z1635 u92 92),Z2680,Z3972⟩,⟨Z907,(R Z1901 u69 69),(R Z2858 u127 127),Z4060⟩⟩,⟨⟨(R u70 Z279 70),Z1196,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3500⟩,⟨Z477,(R (R Z1451 u61 61) u157 157),Z2435,Z3911⟩,⟨(R u71 Z721 71),Z1695,Z2707,Z3992⟩,⟨Z947,(R u70 Z1949 70),(R u57 Z2926 57),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4115,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1028 u5 5),(R u71 Z2003 71),Z3307⟩,⟨Z315,Z1275,Z2276,Z3635⟩,⟨(R u108 Z560 108),Z1519,(R u57 Z2502 57),Z3939⟩,⟨(R u1 Z795 1),(R Z1772 u43 43),(R u62 Z2768 62),Z4021⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4155,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1097 70),Z2049,Z3373⟩,⟨(R u1 Z386 1),Z1339,(R u62 Z2341 62),Z3743⟩,⟨(R Z628 u69 69),Z1572,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3956⟩,⟨(R u50 Z863 50),Z1832,(R u63 Z2821 63),Z4044⟩⟩,⟨⟨(R u6 Z257 6),(R u71 Z1148 71),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3425⟩,⟨Z443,Z1384,(R u63 Z2390 63),Z3899⟩,⟨Z686,(R Z1639 u92 92),Z2690,Z3980⟩,⟨Z921,(R u6 Z1918 6),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4066⟩⟩,⟨⟨(R u7 Z287 7),Z1204,(R u108 (R u107 Z2253 107) 108),Z3519⟩,⟨Z503,(R Z1475 u89 89),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3915⟩,⟨(R u71 Z730 71),Z1704,(R (R Z2724 u61 61) u181 181),Z3998⟩,⟨(R (R Z975 u52 52) u148 148),Z1958,Z3052,(R Z4090 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4120,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1057,Z2016,(R (R Z3311 u126 126) u127 127)⟩,⟨(R u7 (R u6 Z319 6) 7),Z1286,(R (R Z2297 u61 61) u173 173),Z3647⟩,⟨Z580,(R u63 Z1547 63),(R u50 Z2547 50),Z3944⟩,⟨(R Z814 u145 145),(R u107 Z1786 107),Z2783,Z4027⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1110,(R u57 Z2070 57),Z3380⟩,⟨(R u65 Z405 65),(R (R Z1347 u59 59) u155 155),(R u62 Z2346 62),Z3757⟩,⟨(R u6 Z644 6),(R Z1586 u127 127),Z2639,Z3962⟩,⟨Z882,Z1848,Z2833,(R Z4050 u32 32)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u71 Z1156 71),(R u108 Z2154 108),Z3445⟩,⟨Z453,Z1391,(R Z2404 u43 43),Z3903⟩,⟨(R u7 Z700 7),(R u1 Z1649 1),(R Z2694 u114 114),Z3984⟩,⟨Z929,(R u6 Z1924 6),Z2903,Z4072⟩⟩,⟨⟨(R u7 Z296 7),(R u57 Z1223 57),(R u108 (R u107 Z2257 107) 108),Z3546⟩,⟨(R u107 Z510 107),(R u62 Z1488 62),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3921⟩,⟨Z746,Z1715,Z2753,Z4004⟩,⟨Z980,(R u7 Z1973 7),(R u125 (R u121 Z3149 121) 125),(R Z4096 u32 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
