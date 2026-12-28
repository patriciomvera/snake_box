import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s2441792 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 9002857885867424645268) (lf 69825364451359) (lf 3391859)) (node (lf 828750302635278472) (lf 499765) (lf 136905372803273) (lf 128655343566906)) (node (lf 99517413499043) (lf 12027664488512367419458) (lf 202317723467824) (lf 99517413499043)) (node (lf 12684992677) (lf 16040730831) (lf 3293455) (lf 12684992677))) (node (node (lf 647199) (lf 66524279136309) (lf 140202699579599) (lf 3473789)) (node (lf 14832345243) (lf 4228309023) (lf 1071986469458690218) (lf 139652339056726)) (node (lf 100617059377319) (lf 5436416069) (lf 134155586912434) (lf 100617059377319)) (node (lf 12819226795) (lf 16174948553) (lf 3391797) (lf 12819226795))) (node (node (lf 7748434236364146507923) (lf 136901614297269) (lf 15772475619) (lf 98967321215016)) (node (lf 10671579287) (lf 860289795624386718) (lf 62129856897071) (lf 10671579287)) (node (lf 128105521160359) (lf 12175328513094859710530) (lf 210015244632126) (lf 128105521160359)) (node (lf 131953275027624) (lf 122609976631447) (lf 3211591) (lf 131953275027624))) (node (node (lf 118208171532435) (lf 105016045559979) (lf 128108608643239) (lf 128654940913716)) (node (lf 6644129827) (lf 14161600707) (lf 140203907735759) (lf 6644129827)) (node (lf 129204227498147) (lf 15906480331) (lf 3350935) (lf 129204227498147)) (node (lf 12282388627) (lf 122610245001371) (lf 3359079) (lf 12282388627)))) (node (node (node (lf 13020446866) (lf 11437233557518980268054) (lf 14967070927) (lf 3375481)) (node (lf 120409073885339) (lf 103916399665325) (lf 1117024664621465800) (lf 1638472)) (node (lf 98967590576290) (lf 118211393167559) (lf 16175145137) (lf 98967590576290)) (node (lf 3288719399) (lf 14966972615) (lf 3277089) (lf 3288719399))) (node (node (lf 1695919) (lf 66524279136297) (lf 1826977) (lf 3408255)) (node (lf 14832607389) (lf 69823216705591) (lf 132507057873101) (lf 139653412798566)) (node (lf 127005338427555) (lf 128106595147913) (lf 16712114409) (lf 127005338427555)) (node (lf 16040583343) (lf 14698602707) (lf 3408183) (lf 16040583343))) (node (node (lf 85772108734610) (lf 101716973658265) (lf 15772442787) (lf 117659019165736)) (node (lf 14966579351) (lf 1144019320927797406) (lf 61030076833839) (lf 14966579351)) (node (lf 6789194545579406164104) (lf 120410416439491) (lf 17114587327) (lf 6789194545579406164104)) (node (lf 3959857203) (lf 122060220809366) (lf 3178833) (lf 3959857203))) (node (node (lf 963857191877664914) (lf 105015911276699) (lf 131407143526567) (lf 102266795671606)) (node (lf 11476983971) (lf 1613893) (lf 140203773485263) (lf 11476983971)) (node (lf 129205167055019) (lf 15906480325) (lf 3547567) (lf 129205167055019)) (node (lf 33538661834789) (lf 999920078253801626) (lf 3359083) (lf 33538661834789)))) (node (node (node (lf 13423018121) (lf 855785096552530086) (lf 17114587351) (lf 3473785)) (node (lf 981871590655615122) (lf 103916332482716) (lf 1117024664621220008) (lf 1785946)) (node (lf 56628540153895) (lf 127008023044291) (lf 679987) (lf 56628540153895)) (node (lf 4228243495) (lf 1712209) (lf 3227943) (lf 4228243495))) (node (node (lf 10134659219) (lf 8120639541) (lf 122060556337312) (lf 92369177608216)) (node (lf 4228128799) (lf 69823216672799) (lf 1080994218401956012) (lf 136355548954736)) (node (lf 1035923583082487970) (lf 1044949476249747652) (lf 136905574121656) (lf 1035923583082487970)) (node (lf 3288703017) (lf 14698569875) (lf 3522875) (lf 3288703017))) (node (node (lf 30238650343447) (lf 833265998702641304) (lf 195719646969892) (lf 136350717116456)) (node (lf 2214846489) (lf 1441184869865881632) (lf 69826438291503) (lf 2214846489)) (node (lf 8560118009301034123400) (lf 1053955576194228418) (lf 2040049) (lf 8560118009301034123400)) (node (lf 3959840803) (lf 8120885321) (lf 3391835) (lf 3959840803))) (node (node (lf 1253401) (lf 855787295844221082) (lf 1071984270166769830) (lf 126456051843126)) (node (lf 8338730055520019054755) (lf 112163609419970) (lf 9372026984762366017742) (lf 8338730055520019054755)) (node (lf 1417261) (lf 5436465227) (lf 3244301) (lf 1417261)) (node (lf 103916265447589) (lf 6241869901) (lf 3162479) (lf 103916265447589)))) (node (node (node (lf 1679517) (lf 855784546461073558) (lf 140202699612375) (lf 3375485)) (node (lf 6241624093) (lf 4228341807) (lf 1630361895557480490) (lf 2031736)) (node (lf 10847144907794660253730) (lf 1035945575865442498) (lf 2007219) (lf 10847144907794660253730)) (node (lf 11879702695) (lf 132505178595529) (lf 3309867) (lf 11879702695))) (node (node (lf 12013723795) (lf 8120639513) (lf 811075) (lf 126454038577176)) (node (lf 6375858207) (lf 140200551866543) (lf 62129856929895) (lf 6375858207)) (node (lf 10920724719606218145800) (lf 1044949476249731208) (lf 25502122044) (lf 10920724719606218145800)) (node (lf 11216124826914795126824) (lf 6376054855) (lf 3440961) (lf 11216124826914795126824))) (node (node (lf 118207768879251) (lf 1531963) (lf 1612349146651181126) (lf 109963242962996)) (node (lf 88521290514584) (lf 13624713411) (lf 132507192090799) (lf 88521290514584)) (node (lf 10994520702001000833058) (lf 6241755205) (lf 3195139) (lf 10994520702001000833058)) (node (lf 12148170915) (lf 12765570287405265141786) (lf 3375461) (lf 12148170915))) (node (node (lf 101715631349897) (lf 1548349) (lf 132506789404841) (lf 139650191573046)) (node (lf 3557105701) (lf 1630279) (lf 9372026984762097385646) (lf 3557105701)) (node (lf 11611234469) (lf 5302214727) (lf 3162383) (lf 11611234469)) (node (lf 9002857885867424759972) (lf 14832853149) (lf 3441009) (lf 9002857885867424759972))))) (node (node (node (node (lf 1335443) (lf 1499191) (lf 69825364418591) (lf 3424627)) (node (lf 828750302635262088) (lf 499757) (lf 136905372803241) (lf 131953878499386)) (node (lf 99517413531813) (lf 113812943986883) (lf 16175194345) (lf 99517413531813)) (node (lf 15906218149) (lf 13893198023) (lf 3326223) (lf 15906218149))) (node (node (lf 148439304618014) (lf 3825655849) (lf 140202699579551) (lf 3539325)) (node (lf 10805813397) (lf 8523341879) (lf 1071986469458493610) (lf 128658296356966)) (node (lf 127005338443943) (lf 44535120437257) (lf 16712114357) (lf 127005338443943)) (node (lf 16040452267) (lf 1080978823360118984) (lf 3424565) (lf 16040452267))) (node (node (lf 29139004465171) (lf 101717107875993) (lf 15504007363) (lf 100066832859176)) (node (lf 12819095707) (lf 1144019321196298414) (lf 69826572574799) (lf 12819095707)) (node (lf 128104447402121) (lf 120410416455883) (lf 210015244501054) (lf 128104447402121)) (node (lf 131953275011240) (lf 118211661586583) (lf 3162443) (lf 131953275011240))) (node (node (lf 118209782145171) (lf 105016045559963) (lf 131407277777095) (lf 131953475846196)) (node (lf 11208532131) (lf 15235342531) (lf 140203773485287) (lf 11208532131)) (node (lf 129205167038635) (lf 14027432133) (lf 3416479) (lf 129205167038635)) (node (lf 12550824099) (lf 120410684874907) (lf 3408231) (lf 12550824099)))) (node (node (node (lf 40134926082057) (lf 11437260579666835849238) (lf 17114587355) (lf 3408249)) (node (lf 120409073901723) (lf 103916399665309) (lf 1117024664621465768) (lf 126457259802696)) (node (lf 98967590600869) (lf 127007486189767) (lf 8892402629997261095088) (lf 98967590600869)) (node (lf 4228259887) (lf 16040714439) (lf 3227941) (lf 4228259887))) (node (node (lf 13825851550) (lf 66524279136281) (lf 1810641) (lf 3441023)) (node (lf 1302559) (lf 69823216705583) (lf 132507057873069) (lf 131957099724906)) (node (lf 127005875298467) (lf 128107132035269) (lf 16712114361) (lf 127005875298467)) (node (lf 8781505959783715651750) (lf 14430134467) (lf 3424567) (lf 8781505959783715651750))) (node (node (lf 98966516703378) (lf 136901614280873) (lf 1053968771877191842) (lf 126455112319016)) (node (lf 14966841503) (lf 1441185969646010416) (lf 69826438324303) (lf 14966841503)) (node (lf 8560118009301034123428) (lf 129207314800843) (lf 140203706269886) (lf 8560118009301034123428)) (node (lf 3959873587) (lf 118211594469526) (lf 3211601) (lf 3959873587))) (node (node (lf 963870386017198226) (lf 105015911211163) (lf 1071984270166999238) (lf 1490998)) (node (lf 12013854883) (lf 5167980613) (lf 140203773485231) (lf 12013854883)) (node (lf 129205167022243) (lf 15906611405) (lf 3383707) (lf 129205167022243)) (node (lf 11363464596172608782372) (lf 990912328639266970) (lf 3391851) (lf 11363464596172608782372)))) (node (node (node (lf 13423149193) (lf 855785096552530070) (lf 14967038111) (lf 3539321)) (node (lf 1286173) (lf 103915929829532) (lf 1925227) (lf 1884262)) (node (lf 56628540137507) (lf 127008023109831) (lf 203416228479026) (lf 56628540137507)) (node (lf 7449468967) (lf 1513254010252525640) (lf 3309863) (lf 7449468967))) (node (node (lf 10403094675) (lf 66524279119913) (lf 1859683) (lf 98966247473176)) (node (lf 6375612447) (lf 105015911309487) (lf 130307833036972) (lf 139654083887216)) (node (lf 1384489) (lf 936859236700815496) (lf 3113052) (lf 1384489)) (node (lf 62125695672361) (lf 981902380672499858) (lf 3350935) (lf 62125695672361))) (node (node (lf 47832446984211) (lf 1116994424628740264) (lf 195719646969892) (lf 139649252048936)) (node (lf 1297054836638056472) (lf 4765294659) (lf 110621361574202983892762670) (lf 1297054836638056472)) (node (lf 8560118009301034107016) (lf 5167996997) (lf 17047683312) (lf 8560118009301034107016)) (node (lf 3959840787) (lf 8120885273) (lf 3277149) (lf 3959840787))) (node (node (lf 18143619768341) (lf 855787295844155546) (lf 1071983720075411622) (lf 128655075131446)) (node (lf 1351717) (lf 13423386818) (lf 9372026984762366017710) (lf 1351717)) (node (lf 4094042157) (lf 5436465223) (lf 3260685) (lf 4094042157)) (node (lf 103916265447573) (lf 6241869853) (lf 3285391) (lf 103916265447573)))) (node (node (node (lf 1679533) (lf 1515577) (lf 122610245099679) (lf 3391869)) (node (lf 10805813403) (lf 4228341791) (lf 131407546245323) (lf 2080894)) (node (lf 96218610196643) (lf 1646665) (lf 1859795) (lf 96218610196643)) (node (lf 12819243183) (lf 14027432137) (lf 3326251) (lf 12819243183))) (node (node (lf 14161207443) (lf 66524279021593) (lf 811043) (lf 131951596797976)) (node (lf 10805829787) (lf 140200551866527) (lf 69826572574827) (lf 10805829787)) (node (lf 10920724719606218129416) (lf 1663051) (lf 2089087) (lf 10920724719606218129416)) (node (lf 132503030849705) (lf 47834326425623) (lf 3522881) (lf 132503030849705))) (node (node (lf 100615985504407) (lf 33539064487979) (lf 1612349146651181094) (lf 1474612)) (node (lf 2617548835) (lf 14161584323) (lf 140203907735783) (lf 2617548835)) (node (lf 102816082665643) (lf 14027432139) (lf 3219847) (lf 102816082665643)) (node (lf 12148170899) (lf 121510733439131) (lf 3391845) (lf 12148170899))) (node (node (lf 720660063086346376) (lf 4094124085) (lf 136904835915977) (lf 1523770)) (node (lf 10773132750418941878306) (lf 56630687899719) (lf 1974385) (lf 10773132750418941878306)) (node (lf 12684992683) (lf 6375989323) (lf 3211535) (lf 12684992683)) (node (lf 9002857885867424759956) (lf 1826911) (lf 3457393) (lf 9002857885867424759956))))) (node (node (node (node (lf 1597587) (lf 11437260579666835947558) (lf 12913148743045081579550) (lf 3473779)) (node (lf 1269787) (lf 499741) (lf 132506789159081) (lf 136351925076026)) (node (lf 94569275629730) (lf 118210990497987) (lf 16175177961) (lf 94569275629730)) (node (lf 15906349229) (lf 14966972619) (lf 3162395) (lf 15906349229))) (node (node (lf 1433759) (lf 3825655833) (lf 1827037) (lf 3359103)) (node (lf 12684894365) (lf 8523341871) (lf 1062978719843958954) (lf 131956831289446)) (node (lf 127005875314855) (lf 128106595147973) (lf 16645005492) (lf 127005875314855)) (node (lf 12819226791) (lf 1728595) (lf 3473717) (lf 12819226791))) (node (node (lf 99516071190675) (lf 136901614297257) (lf 15504007331) (lf 102265856147496)) (node (lf 14966579355) (lf 1144019321196298398) (lf 69826572574767) (lf 14966579355)) (node (lf 128104984289445) (lf 120410282221763) (lf 1720444884026638398) (lf 128104984289445)) (node (lf 1466419) (lf 122609976533143) (lf 3195211) (lf 1466419))) (node (node (lf 118209782210711) (lf 103916399648923) (lf 131407277777063) (lf 136351522422836)) (node (lf 11476967587) (lf 14161633475) (lf 131407411994831) (lf 11476967587)) (node (lf 102816082649251) (lf 15906513101) (lf 3449251) (lf 102816082649251)) (node (lf 12550824083) (lf 999920078253867210) (lf 3424615) (lf 12550824083)))) (node (node (node (lf 110512261243017) (lf 105015777091751) (lf 14967070879) (lf 3424633)) (node (lf 120409073868947) (lf 103916332548268) (lf 1080992019110232232) (lf 128656283091016)) (node (lf 1368103) (lf 127008023060679) (lf 811091) (lf 1368103)) (node (lf 7449485359) (lf 16040845519) (lf 3309861) (lf 7449485359))) (node (node (lf 1812111379) (lf 3825639465) (lf 1810593) (lf 3473791)) (node (lf 2214846491) (lf 69823216705567) (lf 131957302051020) (lf 136355146301546)) (node (lf 127005875364007) (lf 128106595131529) (lf 136905641238713) (lf 127005875364007)) (node (lf 1450033) (lf 14430134419) (lf 3359035) (lf 1450033))) (node (node (lf 98966516727957) (lf 136901614280857) (lf 23891558468) (lf 128654135607336)) (node (lf 8191210140627843104918) (lf 1441185969646010400) (lf 69826438324271) (lf 8191210140627843104918)) (node (lf 8560081976655523119240) (lf 129207314768067) (lf 2089209) (lf 8560081976655523119240)) (node (lf 3691405347) (lf 122060220711062) (lf 3342673) (lf 3691405347))) (node (node (lf 963870386419859607) (lf 102816351084699) (lf 1071984270166999206) (lf 117659958689846)) (node (lf 15235080355) (lf 1459208065542299714) (lf 140203773452495) (lf 15235080355)) (node (lf 837765199746654370) (lf 8707854109071898132676) (lf 3178765) (lf 837765199746654370)) (node (lf 11363464596172608782356) (lf 999919527894007962) (lf 3441003) (lf 11363464596172608782356)))) (node (node (node (lf 147339658756124) (lf 828762948696850582) (lf 17114587343) (lf 3187075)) (node (lf 4093911069) (lf 1564735) (lf 1630363545429098570) (lf 1917034)) (node (lf 56628540203047) (lf 963883583378350274) (lf 2007267) (lf 56628540203047)) (node (lf 7449600047) (lf 14027448525) (lf 3424553) (lf 7449600047))) (node (node (lf 14161191059) (lf 3825541145) (lf 843875) (lf 100065759117336)) (node (lf 6375596059) (lf 105015911309471) (lf 131957301805228) (lf 139654620758136)) (node (lf 26940786663461) (lf 1044945627757707400) (lf 3113020) (lf 26940786663461)) (node (lf 7583703085) (lf 1761367) (lf 3375425) (lf 7583703085))) (node (node (lf 87421443301523) (lf 1116994424628641944) (lf 23891312676) (lf 100067638165556)) (node (lf 10805829785) (lf 5033730115) (lf 132507192090855) (lf 10805829785)) (node (lf 1400875) (lf 5436448837) (lf 3162371) (lf 1400875)) (node (lf 12282405043) (lf 8120770585) (lf 3318163) (lf 12282405043))) (node (node (lf 88520954929301) (lf 846779546229620890) (lf 136905372803303) (lf 131953610063926)) (node (lf 3557072931) (lf 13691822274) (lf 8855513644349823500462) (lf 3557072931)) (node (lf 4094009381) (lf 6376005711) (lf 3293453) (lf 4094009381)) (node (lf 134702859493557) (lf 1567303803656044572) (lf 3375473) (lf 134702859493557)))) (node (node (node (lf 13691617436) (lf 3825655861) (lf 140202699612367) (lf 3416479)) (node (lf 10537361557) (lf 8523341883) (lf 129207851638955) (lf 126458199326806)) (node (lf 100616656707747) (lf 44535120453701) (lf 1859763) (lf 100616656707747)) (node (lf 16040468655) (lf 132505178579145) (lf 3309873) (lf 16040468655))) (node (node (lf 12013756563) (lf 101717107974313) (lf 7181492323) (lf 136349643374616)) (node (lf 10805829783) (lf 140200551833775) (lf 69826572574823) (lf 10805829783)) (node (lf 92919941079177) (lf 58829979607107) (lf 69826438225983) (lf 92919941079177)) (node (lf 132503030833321) (lf 12617996332616565440534) (lf 3547567) (lf 132503030833321))) (node (node (lf 118208171548823) (lf 11584834534455804051498) (lf 1612345298024710182) (lf 117659824472116)) (node (lf 3422855203) (lf 15235326147) (lf 132507192058063) (lf 3422855203)) (node (lf 129204361732267) (lf 13758980293) (lf 3227907) (lf 129204361732267)) (node (lf 12550856883) (lf 122610245066955) (lf 3424613) (lf 12550856883))) (node (node (lf 828750302635278484) (lf 499771) (lf 136904835915945) (lf 117660227125306)) (node (lf 95119098552483) (lf 56630687883331) (lf 202317723713616) (lf 95119098552483)) (node (lf 15906218155) (lf 6375989319) (lf 3244303) (lf 15906218155)) (node (lf 9002839869819446395028) (lf 69825364451415) (lf 3482023) (lf 9002839869819446395028))))) (node (node (node (node (lf 1597603) (lf 11437260579666835947542) (lf 14967070935) (lf 3252619)) (node (lf 10404224882845128286226) (lf 4094074925) (lf 136904835670185) (lf 139650460008506)) (node (lf 98967322140834) (lf 127007083520195) (lf 16175145169) (lf 98967322140834)) (node (lf 8707709976289488486564) (lf 16040714443) (lf 3211553) (lf 8707709976289488486564))) (node (node (lf 1695903) (lf 8120639543) (lf 1827025) (lf 3383707)) (node (lf 12684861589) (lf 8523341855) (lf 1071985919098699946) (lf 136354877866086)) (node (lf 100617059360931) (lf 128107132035271) (lf 25233924152) (lf 100617059360931)) (node (lf 16040452263) (lf 6107619411) (lf 3359031) (lf 16040452263))) (node (node (lf 99516339658901) (lf 136901614297241) (lf 15772442819) (lf 1376296)) (node (lf 12819095703) (lf 1144019321196232862) (lf 69826438324327) (lf 12819095703)) (node (lf 101716168319113) (lf 129207314784459) (lf 17114718399) (lf 101716168319113)) (node (lf 3691421747) (lf 122060220809414) (lf 3342667) (lf 3691421747))) (node (node (lf 819742003801809042) (lf 103916399583387) (lf 128108608413863) (lf 139650057355316)) (node (lf 15235063971) (lf 8338874188302428700867) (lf 131407411994799) (lf 15235063971)) (node (lf 129204361715875) (lf 14832738501) (lf 3482023) (lf 129204361715875)) (node (lf 1482805) (lf 999920078253867162) (lf 3457383) (lf 1482805)))) (node (node (node (lf 11275534473) (lf 105015642742935) (lf 14967038159) (lf 3449251)) (node (lf 837756402579759250) (lf 103916332548252) (lf 1117020816129196200) (lf 1753174)) (node (lf 56628003282983) (lf 127007486173379) (lf 811059) (lf 56628003282983)) (node (lf 4228243499) (lf 8781650092566125297862) (lf 3211559) (lf 4228243499))) (node (node (lf 1812127763) (lf 3825639449) (lf 1712289) (lf 3539327)) (node (lf 2214846487) (lf 69823216672815) (lf 131957302050988) (lf 139653681234026)) (node (lf 819750800968704162) (lf 128107132035209) (lf 16712016057) (lf 819750800968704162)) (node (lf 7583703087) (lf 14698569923) (lf 3391803) (lf 7583703087))) (node (node (lf 1237015) (lf 136901614182553) (lf 23891558436) (lf 131952670539816)) (node (lf 1318945) (lf 1441185969377509408) (lf 69826438291535) (lf 1318945)) (node (lf 8560118005452542083208) (lf 981897982156300482) (lf 2089201) (lf 8560118005452542083208)) (node (lf 3691405331) (lf 999917328870719638) (lf 3424599) (lf 3691405331))) (node (node (lf 963870386419851410) (lf 855787295844221098) (lf 1044962122311188646) (lf 119858981978166)) (node (lf 15235113123) (lf 112713432342723) (lf 140203773452463) (lf 15235113123)) (node (lf 1053937981860438178) (lf 1695823) (lf 3195149) (lf 1053937981860438178)) (node (lf 11363464594523139899412) (lf 1810525) (lf 3457387) (lf 11363464594523139899412)))) (node (node (node (lf 1417373) (lf 855785096552431766) (lf 17114587295) (lf 3219847)) (node (lf 6241394717) (lf 4228341815) (lf 1630363545429098538) (lf 1966192)) (node (lf 10846928735012546469922) (lf 1035941177416278210) (lf 2007251) (lf 10846928735012546469922)) (node (lf 11879702699) (lf 14027448521) (lf 3457321) (lf 11879702699))) (node (node (lf 10403111059) (lf 8120639529) (lf 876643) (lf 1245208)) (node (lf 6375596055) (lf 140200551866551) (lf 1957999) (lf 6375596055)) (node (lf 31338833174565) (lf 1044949476249747592) (lf 25502122044) (lf 31338833174565)) (node (lf 7583703081) (lf 5839151175) (lf 3408193) (lf 7583703081))) (node (node (lf 100615582834835) (lf 1116994424494424216) (lf 1892455) (lf 102266661453876)) (node (lf 10805813401) (lf 13356277955) (lf 132507192090831) (lf 10805813401)) (node (lf 58827831894059) (lf 6241787981) (lf 3187075) (lf 58827831894059)) (node (lf 12550840499) (lf 1794139) (lf 3342687) (lf 12550840499))) (node (node (lf 101715094462601) (lf 855786745484361882) (lf 132506789404873) (lf 136351656640566)) (node (lf 3020234789) (lf 13691846853) (lf 9372026984762365821102) (lf 3020234789)) (node (lf 11879686315) (lf 7449747535) (lf 3326221) (lf 11879686315)) (node (lf 6936804533563976614036) (lf 14832853197) (lf 3408241) (lf 6936804533563976614036)))) (node (node (node (lf 385055) (lf 31339772813353) (lf 140202699612319) (lf 3441021)) (node (lf 12684861595) (lf 4228309039) (lf 1071986469458690250) (lf 128657222615126)) (node (lf 127004935774371) (lf 5436416071) (lf 1728691) (lf 127004935774371)) (node (lf 11745452199) (lf 16174948557) (lf 3375413) (lf 11745452199))) (node (node (lf 14161240211) (lf 101717107974297) (lf 6913024067) (lf 139648178307096)) (node (lf 12819112095) (lf 140200551833759) (lf 62129856897103) (lf 12819112095)) (node (lf 101716168335497) (lf 12175256455500821782594) (lf 210015244632158) (lf 101716168335497)) (node (lf 131953275027628) (lf 122609976631495) (lf 3195205) (lf 131953275027628))) (node (node (lf 118209782161559) (lf 11584834534455804051482) (lf 128108608643271) (lf 126455917625396)) (node (lf 3422871587) (lf 13624729795) (lf 132507192058031) (lf 3422871587)) (node (lf 102815948431523) (lf 14832738507) (lf 3293443) (lf 102815948431523)) (node (lf 12282388643) (lf 122610245066907) (lf 3457381) (lf 12282388643))) (node (node (lf 828746454143238280) (lf 4094124085) (lf 128108608430249) (lf 126456320278586)) (node (lf 99517145063587) (lf 56630687948871) (lf 202317723713584) (lf 99517145063587)) (node (lf 11879686309) (lf 7449862223) (lf 3260687) (lf 11879686309)) (node (lf 9002857884217955877012) (lf 69825364451407) (lf 3359091) (lf 9002857884217955877012))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ade11382310ca9 0x11ba35cc2370c85 0x17c1e546bb824a 0x1afe08f846e8d7b) (w 0x1b0616e82d9093d 0x149c2ff86270c11 0x159430f46c38a26 0x8a363c5330d8b)) (q (w 0x185c2bd46c98af6 0x1b2e00080230ab2 0xf1a366c34905cd 0xa0429a46cf861a) (w 0x1b4e15485408da3 0xf9235dc51d0d75 0x169a36ac34b083a 0x81430486d78c4e))) (q (q (w 0x111c1a684a48db3 0x15562aa80008db7 0x15ba36ec4b908b5 0x15ec2b7c0150ab6) (w 0x6141b0801c8af7 0x148236fc4a1094e 0x159c2ef46e18882 0x1b8e308844d0bbf)) (q (w 0x152a372c08d07cd 0x179a373c2bb0846 0x187430545e78bfa 0x9941f346e98bb6) (w 0xd841f546eb8a3e 0x1bbe0d4802a8ddb 0x17a630c86270bd1 0x1482378c4370929)))) (q (q (q (w 0x5ac25346f38a46 0x1bde1c586ee8deb 0x156c2ac84390001 0x1be621a844e8ab7) (w 0x7aa37dc6270bc1 0x85237ec1c904fe 0x18aa37fc1d50482 0x15ac2d647018c1e)) (q (w 0x164630385908b5b 0x17e2381c43508a1 0x1822382c60d0c1e 0x189c31247078df6) (w 0x1692385c6090e13 0x92c29845a58bbe 0xfec1e4470d8a46 0x1c4620983c88e1f))) (q (q (w 0x186a2cfc7090b3d 0x1c5630587138c3a 0x14da2b3c5670b2d 0x904109459784fa) (w 0x17d427f471783aa 0x150238cc6250ad6 0x1c3238dc54306fe 0x1834293471d890e)) (q (w 0x1824293471f8aca 0x1504390c6250ad6 0x161630a85848e47 0x1832392c7210a85) (w 0x189c2da45658aca 0xc341e645a78b4e 0x1c0638085408b6b 0xf22393c61d0bb5))))) (q (q (q (q (w 0x1c8429f4729880e 0x168630e85a08e43 0xaa395c3770a7d 0xc34235472d834a) (w 0x77415b82708e5f 0x10d425e845a8e63 0x12f421a84588e67 0x1cde36285a28e6b)) (q (w 0x165239cc7090bb1 0x133c29f45958c1e 0x1cf604682768e77 0x14fa394c3a90e51) (w 0x15842c1473f8e72 0x1caa2c1c5d70046 0x9f429a45d786ea 0xe561ca836c8e57))) (q (q (w 0x4ea3a0c6fb0bb1 0x148c2984743836e 0x173a3a3c24d0e8b 0xa8c2a145cf8c1e) (w 0x1d2e30f86d08e93 0x15023a6c7090c31 0x10a4040474f8546 0x1d4e09582148ea3)) (q (w 0x53a3aac11d0429 0xc2c23547578236 0x1d6e1b382f48eb3 0x11ac23784df025d) (w 0x11b23aec0070622 0x5423afc4df0252 0xe40334761824a 0xa3c00b828c8ec7)))) (q (q (q (w 0xa3e1ae82f4851b 0x18542e1476585b2 0x1d9e36385dc8b87 0xa0429b4769889a) (w 0x15562ab85548ed7 0x522abc6c70c19 0x15842e3456d8ada 0x8a2b0c59b067e)) (q (w 0x185c2ac457b8af6 0x166e21b844c8ab3 0x116a306c297040d 0x1b142ee46c7898e) (w 0x1db609a84fe8d8b 0x11623b7c6c50a69 0x15a42dd4771898e 0x16ee22585208ad3))) (q (q (w 0x113a3b9c35107d9 0x176c2274775886e 0x11ba2b1c60b0ac6 0x4ac23945db8256) (w 0x1de61d8808e8eef 0x13fa3bdc4bb0a7d 0xbe4199477d836e 0x15ac2ff85128eff)) (q (w 0x10d4089845a8bff 0x1e0e220849e8f03 0x18ac3c2c60f0bc9 0x16ae30785aa8f0f) (w 0xa8c3a482050c56 0x1e2e07c86f88f13 0x116237ac4490de9 0x187a3c6c4b9087a)))))) (q (q (q (q (q (w 0x1e3e29b871f8e3e 0x14fa3c8c5570a4d 0x14da3c9c5330e9a 0x75c13847958e9a) (w 0x15ac30c85328f2f 0x189e31385f48ad7 0x15ac2f046258c4a 0x1e6611885268ad7)) (q (w 0x11322f4c5e9092d 0x2343b9479b85d2 0x15f4011479d800a 0xc00383b28afb) (w 0x1e7e14e85408767 0xf1a2fdc5fd0bf5 0x47c23647a18622 0xf601e808e8f47))) (q (q (w 0x1dce00280370ee5 0xfb22b5c56b0e69 0x183c2ee449d893a 0x1cd60ee85208bbb) (w 0x17c23d2c1b70a01 0x1d0422645f18c2a 0xb641a8474188b2 0x16962d281ea8f4f)) (q (w 0x1a8a2bcc6150af1 0xd4230ac435086e 0x1ea61f383e905ca 0x1e2a3d5c0c7079d) (w 0x19a22d2c0f90b4a 0xf223c5c1c9038e 0x180428947ad818e 0x1ebe13e86808c03)))) (q (q (q (w 0x7f40fc80a70091 0x6dc14e82ca8f63 0x179638085e48f67 0xb0a2edc4450bb5) (w 0x862161c2c5004a 0xaa412f42c58256 0x49410847018396 0x115421c82ec8f6b)) (q (w 0x6c25747b7889e 0x27c36f44ad895a 0x17da257c27704de 0x1ee627f85350e26) (w 0x1a423ddc43508b5 0x189c2f047bd874e 0x189e13c85348bc3 0xf4e34783d30c6d))) (q (q (w 0x152a3dfc3d10d11 0xd9419947c18832 0x1f160b5826e8f87 0x186e30e861b0a69) (w 0xce23e3c74d0a69 0x3404047c9801a 0x3ac074826e8f97 0x1f36072810881d7)) (q (w 0xf322dfc6170b7d 0x23e7c04f05f2 0x186c30545598ab2 0x1f4e1e8868e8fa3) (w 0x15d600a85d50ae9 0x1f560ca81930409 0x722bcc5790045 0x1a3a3ebc4a90956))))) (q (q (q (q (w 0x18742f547d9874e 0x1f6e1fe86908bd7 0x7ac2d1c60f0b45 0x1f7e00680828fbb) (w 0xf1a2f7c5fd0bdd 0xd2c1c745fd8752 0x1f8e00683368fc3 0xd2c22084e5093d)) (q (w 0x1f4e3e986888fcb 0x150218ec31d09f9 0xc4c23946258c4a 0x1fa600d82928fcf) (w 0x113a3f5c177037d 0x1fb628781cd01f6 0x1f323d3c35d0f4d 0x11143af47cd82f2))) (q (q (w 0x1f2e12787ca8ebf 0x1e72162c1df0589 0xec43b9479d8762 0x1d0621a87408ee7) (w 0x22aec55d0001 0x15cc00a40018abe 0x15c62b880148abf 0x8a00ac5770029)) (q (w 0x160401145738afe 0x15de30285128047 0x16c2289c6030a25 0x18742d7457f8b7a) (w 0x16be30e85d08b03 0x144a2d8c61d0c01 0x185c2e245138c1e 0x162e303858a8b7b)))) (q (q (q (w 0x157a2aec6070ab9 0x17cc2b9455f8be6 0x62ea80008ae7 0x52011c5d50045) (w 0x65c3f540158b66 0x16ce221875c832f 0x1be22e2c1c70fd9 0x169c16545d181ee)) (q (w 0x127c0be84a68b4f 0xa5c11182ca82fb 0x17ce23d85308bab 0x7f40fd81810209) (w 0x180e07c86fc8c03 0x181631982470ca9 0x181e24f817d0969 0x23a1ddc3bb0411))) (q (q (w 0x1cdc29a460f8032 0x187613f86030c2f 0x195237ec0630425 0x88c31a46038c06) (w 0x8943184737846a 0x11aa39bc7370c86 0x324034475d8886 0x140c282849e8fd7)) (q (w 0x1fbe15485428fdb 0x11323f8c7490cd1 0x166c35747f38c2a 0x1fde062808e8feb) (w 0x19ca3fcc4b90929 0x1fbe3f786750ef6 0x1fc43fdc29d0a85 0x1b1e21e86c68fe3))))))) (q (q (q (q (q (q (w 0x1b23fec3890631 0x5f40b6406d8192 0x1ffe0148385094e 0x20060b587d70941) (w 0x3c2401c12908e5 0x18c2402c1a3034e 0x18d2115c22b0452 0x8ae11586430476)) (q (w 0xaa403c16b095d 0x128a211c4210846 0x884321415d82ba 0x8cc32a42218c82) (w 0x88629382210452 0x202611b82310c81 0xf62405c4350d25 0xe2c18a480d805e))) (q (q (w 0x20461548206901f 0x15b2317c5690c5d 0x44436348138b86 0x205e02f8212902b) (w 0xf2240cc1b70595 0x2024293481b80be 0xa7411b8724903b 0xe161c287a68e4b)) (q (w 0x4e240fc0f908a9 0x58425048218016 0x2141f341618892 0x2096189802a9047) (w 0x17c413c30d0795 0x20ae14b86789053 0x81c2a1804f0e1d 0x5b2387c5a90c52)))) (q (q (q (w 0x10ec2ad482d81d2 0x20be23b872e8ab7 0x20c633084bb0cc5 0xfd61fa855f0ba5) (w 0x174e08886d90a4d 0x1b2236cc1cb1021 0x11ca156c2ad0556 0x15cc2c44811825a)) (q (w 0x20ce06283ea8ae7 0x77c41ac4490a41 0x20ce41983e4906f 0x20e616b832505e1) (w 0x144a41dc7f707d5 0x9fc29a483d886a 0x210638985a8907f 0x34a421c7c70a85))) (q (q (w 0xa6c36545738ae6 0x3dc3db42998532 0xbc207bc5bf0ade 0x1be214dc2d906ba) (w 0x14c2178c7330eda 0x9ec40c476d88ea 0x9ec317854284f7 0x542e6427b853a)) (q (w 0x145c1e3462f8726 0xaac26285408f6f 0x15de2ef85768557 0x21162cd87390ef5) (w 0x211e209840f0055 0x9ea424c0f90ee9 0x160c202427b845a 0x15fe2bf8622880b))))) (q (q (q (q (w 0x156a13dc27b0d2d 0xd54156856f0086 0x207c0f784fd0bae 0x168c2fd8709089e) (w 0x188430c81b30bba 0x3e429a87b90c3e 0x9ec29e827f0392 0x9fc30d40438d2e)) (q (w 0x2d401686ca855b 0x97412f80e10872 0x168c2d6844f03de 0x14d430f86190bba) (w 0x18a4155871b01f2 0x10c13f81c9055a 0xb6323827b0d2e 0x11b2021c3ff0a7d))) (q (q (w 0xffc39d40b589aa 0x7be21e86dc81c3 0x9760928245029d 0x9ee1be80b90d91) (w 0x9fe22184450011 0x152a155c0c100cd 0x178427f42ad89da 0x12f40c8818b0e66)) (q (w 0x16b62b7827a8b07 0x5d417580990b06 0x113429985350a82 0x177438987090df2) (w 0x10d42fc85f70bea 0xc7c27e42eb897a 0x1132175c4bd05d6 0x18b42ee85fb063a)))) (q (q (q (w 0x10d4175853f0c56 0x1b4407d42eb897a 0xd6404c85750b1a 0x14cc29a817501b6) (w 0x1be4226873305e2 0x17743c287130bf6 0x10d431586290c5a 0xd541c942f1897a)) (q (w 0xd5c1c9431d86fa 0x11342ef86210a66 0x13f42bc85c9063a 0x15042c180b9086a) (w 0xbc429f837d05d6 0x904108431d897a 0x160e2df82ec86ab 0xee4180458d86b2))) (q (q (w 0x14cc169858d0b82 0x17dc2ee8713089a 0xbac1be831d0bf2 0x12f4178853f086a) (w 0x1734190839285d7 0x2640ba80150bae 0x17e437c853509fa 0x1e141ac87270e26)) (q (w 0x11643a0856b0bc6 0x10d425e82f105d6 0xa1e143853485d7 0x9ba178c5770899) (w 0x143c0f54301856e 0xc762ee85a3089e 0xa1414183570c5d 0xef2190c5350a66)))))) (q (q (q (q (q (w 0x16bc1ec8087005e 0x16142fc85f70b9e 0xfd42b6877d074e 0xdc41b9837706ea) (w 0x14cc19083570042 0x14d4141828504fa 0xe4c07b85ca805f 0x1df439385f6810f)) (q (w 0x10dc25d844d01ef 0x17ec017850086e3 0x6dc314862d0e26 0x8b407c831c805f) (w 0x2ec21843758502 0x13f438285268ad7 0x71c14085a48aef 0x9c40bd82768b0b))) (q (q (w 0x163616b831882f7 0xc522d2c4870a61 0x1706236847308f6 0xb2a2e4c3fd0e91) (w 0x3e40db831d0b72 0x16e60db85d4863b 0x1ee20f6c61703d9 0x10ec2aa45cd897a)) (q (w 0x186c38745558872 0x158e2b185268bab 0xa8c10245e181f2 0x17de0b484a08beb) (w 0x13fa30bc7130da1 0xb2a317c1af0faa 0xcfa04ac2cf012a 0xd6429942d585aa)))) (q (q (q (w 0x81c05b8542867f 0x132c2bc40b78562 0x132e09784728563 0x71c10e828103d9) (w 0x1b2e23e853083db 0x9da36ec2810595 0x16a2399c1690572 0xdf422c47d58c2e)) (q (w 0x21360b482769097 0x149a427c2b904dd 0x1c4c2db47d18fa2 0x214e165853510a3) (w 0x21560db82810f71 0x1a242bc1a50261 0x17c3944859804a 0x2176281854a90b7))) (q (q (w 0x150a42fc19b037d 0x152a430c0b10166 0x127a431c4e9083a 0x972432c3e5071a) (w 0xff42a1425d88fa 0x21a6263854090cf 0x14d2435c0c100d1 0x139c2fb486d8506)) (q (w 0x19410945f78882 0x21c604f808e90df 0x1ec210fc21f0b09 0x19822c2c1fd006a) (w 0x87410248738972 0xec3f54875838e 0x149c374859a8fd7 0xc1c095800890ef))))) (q (q (q (q (w 0x7da43cc46d08d6 0x11b20fbc2010a32 0x2a400e42018246 0x1c1427f487b86d6) (w 0x3a382c1b70a4e 0x1c32125c24b049a 0x794004470d88fa 0x61400e487d83c6)) (q (w 0xa24145801c90ff 0x7e4053887e9103 0x5ac25240a783fa 0x220e002804890ff) (w 0x215e10a88570425 0x19a434388150d01 0xeee28883ba902b 0x75c0ea827d0cd1))) (q (q (w 0xcdc2c68338910b 0x204018806e8b1b 0xe429048878106 0x2341f540398076) (w 0x222e16e82f49113 0x22362ef86210da1 0x14ca447c78508b1 0x23413a489187e2)) (q (w 0x8640a082129127 0xb8e17183168283 0x1ec60fe80310f61 0x1e7a44ac34d07c9) (w 0xa0c16548978976 0x2c11a87429133 0x1b961d886e48017 0xabe26282af0a81)))) (q (q (q (w 0xdd636883750c3d 0x14c23a1c0e904ed 0x75c290489b848e 0x227e04b82cc913b) (w 0x1c8e15182270e45 0x1df218bc2df062d 0x116a312c4bb0c4a 0xa8c21a81110bca)) (q (w 0x228e11b85269143 0x7e2452c0e30209 0x14d4227827901e6 0x7541aa48a7886e) (w 0x22a6123806886ab 0x6e2455c2a70a85 0x1e542a048ad82e6 0x15040c887ba8f2b))) (q (q (w 0x36c227419189a2 0x62c0dc48af8876 0x8420c5c2cd05a2 0x14c10441b9823a) (w 0x22c6072810480a7 0x9f439588510b71 0x22d615188749167 0x16e245bc24903f9)) (q (w 0x8fc10a45b984fa 0x84245cc1d500be 0x21aa45dc1dd056e 0x1d64015486b806e) (w 0xaae01b82aa8eb3 0x20b218bc383062d 0x774180482d833e 0x21fe224887e8603)))))))) (q (q (q (q (q (q (q (w 0x1dc2401c4451005 0xe343ff4771887a 0x8ce11985e08fff 0x13ca18ec22d0639) (w 0x72278c4f10052 0x78437e44f3813a 0x124e24987f28bc3 0xaa37ec0650791)) (q (w 0x31c37b47f3834e 0xcdc1b182f4917b 0x5a425748bf866a 0x842257c5190a2a) (w 0x21cc32f48c18242 0x10d43b448738cc6 0x231621a844c9187 0x23a463c037011d))) (q (q (w 0x23261f683e50142 0xd42301c6030c85 0x72c32a48cb86be 0x148c32d48cd8cae) (w 0x228626388a0919f 0x1d02468c7130e55 0x1bc217dc2fb098e 0x47c0a747418676)) (q (w 0x1d363a6872a91a7 0x146406480cb0425 0x199c175866291ab 0x15400448d78cbe) (w 0x2366063804080ab 0xcca030c0610011 0x234430548db801a 0xa1444f853891bb)))) (q (q (q (w 0x184c2b4860b0e26 0xa0c0da82ca8a73 0x227e38f872a836b 0xf1a46fc4c70cc1) (w 0x30446348e18612 0x238e277854a918f 0x862472c1e30011 0x11f423648e780c6)) (q (w 0xe0c16f834e91d3 0x11240d0816c91d7 0x5b2476c49f0946 0x23be252849f0346) (w 0x1bfc12080310c01 0x4ba478c1e10006 0x1474237875d034e 0x11bc45e846c91e7))) (q (q (w 0x214439548bd842a 0x6140c181f690a3 0x23de113889e91eb 0x1aca036c3c500d9) (w 0xc2c23848f98546 0x23f623b84dd11f7 0x135e26b84d90055 0xab226cc15f04dd)) (q (w 0xe2423942ad882a 0x23fe28d84ed0a96 0x10dc2f4c5e90a69 0x6141b084b49203) (w 0x240e28d86f50942 0x11ba0b3c1670055 0x332407c46d101e 0x241606a82bf00b6))))) (q (q (q (q (w 0x1504483c6170c51 0x8e411386349213 0x242e1d880088c6b 0x5f4416490d875e) (w 0x72487c51b094e 0xf9c1f28089068e 0x142428281869223 0x245609282149227)) (q (w 0x142a158c4cd0561 0xadc2a549178376 0xe3c3b283329233 0x13bc015491b872e) (w 0x1c542cb491d89da 0x248623f8470923f 0x248e236812d0eb1 0x10c2492c0170209))) (q (q (w 0xe8e05280a90746 0x249e0ea823d1181 0x5440a7817f037d 0x97c1f788229253) (w 0x8f448a48238b2e 0x6dc3dc492b83aa 0x75411e87b4925b 0x24c62c58570925f)) (q (w 0x137626e84df0055 0x137e27384e50055 0x24ce03183ad079d 0x24d61c680cb0ddd) (w 0x11ca49bc06304fd 0xad401549398622 0x24f6189893b8566 0x2249fc0651239)))) (q (q (q (w 0x13b447d49418622 0x1aea4a1c47f11f7 0x62a35dc47f060e 0x15fc12f49458b3a) (w 0x3de07b884884bf 0x24822bfc05704ad 0x8dc40c4849861a 0xc4c02e802a9243)) (q (w 0x7f24a3c3c70792 0x152a4a4c5150a3a 0x1c7c36844e389c6 0x3fc469471f8462) (w 0x22561d7889491a7 0x252e3dd87070a4d 0x2536060803700dd 0x253e06380c104ed))) (q (q (w 0xe3a4a8c22710ed 0xbd41798363064a 0x1c2a3876512a7 0x71c2e94955883a) (w 0x19941e886588ba7 0x211434b46598cba 0x154a422c69b0d2a 0x1ce4226495792aa)) (q (w 0x11524adc54312b3 0x8ca4aec62b0bba 0x193c3588663086e 0x13c41c7495f8d56) (w 0x11ec204896190fe 0x1d941798363064a 0x255c4aa800705ea 0x255e222852092ab)))))) (q (q (q (q (q (w 0x1aa4333821f0cf1 0x140c4a9421f8ca6 0x102400389550eca 0x1ba637487f492a7) (w 0x21a439cc7390925 0x1ab24aac6ad0d4e 0x3e432649638b36 0x259622884930cc2)) (q (w 0x10241f449678c2a 0x25ae20e83e892d3 0xbd400c808f12d1 0x9c3b28003000e) (w 0xc941e3495392a6 0x25b621e845a92d3 0x1fc04080a30095 0x20fc40f86448147))) (q (q (w 0x259e3938966907f 0x23a4b7c09b0861 0x147c0784971813a 0x1cb404781a107d6) (w 0xfa24b9c0030056 0x25cc4bac0cb0186 0x25de00382f292e7 0xc047840b07d1)) (q (w 0x150c29386b492f3 0x17642ef87090c22 0x194c45186b492f7 0x177c38486110a86) (w 0x18541fd84510bb2 0x25564aa86b492fb 0x176438485430d35 0x18544bfc3fb08a2)))) (q (q (q (w 0x1ee24c0c0f3052a 0x1acc0db84b904fa 0x194c35486870d5e 0x25e440189809307) (w 0x23c0d483e9093e 0x644b980030056 0xba417a876512ea 0x254c4bb8325000e)) (q (w 0x6a40d084a092e7 0x6441d83e492ef 0x25cc28d82f50eca 0x194a41dc0070006) (w 0x228c32449739146 0x1a543b8869292f3 0x25cc2a189790772 0x177c38486fb0c22))) (q (q (w 0x255430a84510bb2 0x177c24285528bbf 0x176437d81ee92f3 0x1acc33c87f50222) (w 0x260632986a90d5e 0xdc635283710d45 0x261617588690d55 0x26141b8c3710c95)) (q (w 0x185422885d90e12 0x25e424384811302 0xacc078880301e6 0xac39681a90572) (w 0x22c135851b0752 0x78c14a83e907ca 0x1ba44b9445190fe 0x149c10d81f88dd3))))) (q (q (q (q (w 0x150c31585650442 0x146c1f582630dd2 0x25f407980f10a2a 0x21fc4aa83fb03c6) (w 0x254433c4973852a 0x3cc4bf49518d5e 0x1594293821b0292 0x25cc4a885430c56)) (q (w 0x18541fd829512aa 0x18d4293495190fe 0x594396895092e7 0xac159819b0572) (w 0x256c4c049518196 0x12044bcc3fb0c2a 0xacc4018951090e 0x32c49a802b0572))) (q (q (w 0x21fc196832508a2 0xa54174876505e6 0x114641d8953000e 0xf9241dc16501e1) (w 0x22343fa49518816 0x254e4ad888d8cce 0xc9619282d705e5 0xa4600c801b0521)) (q (w 0xcae195836305ed 0xbcc17b80050c1d 0x149c4b3860a86c7 0x256e4aa860f9012) (w 0xdc03489710105 0x149c10d82150107 0x101c214862b0aca 0x256c37481d50a86)))) (q (q (q (w 0x15244aa83fb0586 0x11dc2428481052a 0xd8c19681a505d2 0x1d40414549804a) (w 0x1bfc47881fb00d2 0x233c13c88850482 0x1c4c41f853512a6 0x150c31586290bba)) (q (w 0x18544c184070406 0xb0c2a9847b090e 0xfec0d2829505d2 0x102c0128363065a) (w 0x1d9448683eb07ca 0x20fe01989708107 0xfac1f285490105 0x20e3b28451121a))) (q (q (w 0x152620e890d07c9 0x25d416387650056 0x20e22880830eca 0x258a442c5290a41) (w 0x150c31585650a4e 0x1cda4a9c97b0fea 0x256e10d8013110e 0x25544b1c2270cd5)) (q (w 0x10a44a9895b08f2 0x256e1fd8885080e 0x25f24b3c3fb108a 0x25c62408477090a) (w 0x25c44bdc3fb1089 0xbbc00e818701e6 0x259e16e82e912ce 0x25c6118821d0ced))))))) (q (q (q (q (q (q (w 0x22413489670011 0xfac1f2808d04c6 0x6840cd82b3121a 0x25d422882950572) (w 0x224b3c0830eca 0x25f637283e5075e 0x25f44bfc4090055 0x20c4b3876512ea)) (q (w 0x234004408388a2 0x25f648683eb12cf 0x11f426549838eca 0x2616140831c8997) (w 0x197a4c3c03700d1 0x7540fe48df91be 0x26264a083ca83fb 0xb024c5c2d90011))) (q (q (w 0x1e1c3b8498d8052 0x20c64188666931f 0x205633f88150c89 0x22224c8c0310795) (w 0x262c1f248898762 0x574476498b8dca 0x6c47649938352 0xf943ff838d1116)) (q (w 0x25d44c9802b121a 0x1ffe22880830eca 0x30c00483b107cd 0x146c13584a491db) (w 0x224c9c3e507d2 0xfaa4cac1a90d82 0x127c251851b04d6 0x26661c6802a932f)))) (q (q (q (w 0x22244c98995132e 0x20c228876512ea 0x89c29340838ffe 0x1ffe44081fe88a3) (w 0xfb405080c3011d 0x1d6c1d7800512eb 0x1da24c9c7650106 0x72c17849958c2a)) (q (w 0x20c2128992932f 0x30c3d383ec9327 0x230c353499b804e 0x7e411f80489187) (w 0xb432d499d83fe 0x224cfc67b0d36 0x724d0c1d903b6 0xd344ba49a387f2))) (q (q (w 0x21524bac3af000a 0x1d6c04149a58972 0x1ffe0eb87fe934f 0x149a4d4c4190bf9) (w 0x13a43f046e38dc6 0x174c33947e1883a 0x14822e9c6a30c9a 0x32c4cd49ab90fa)) (q (w 0x1074270838e9337 0x107615c82bb0056 0x14824d6c4250105 0x3cc2ef426984d2) (w 0x1b6c13487b71226 0xfe41358263003a 0xa5417489ad07da 0x107424282dd075e))))) (q (q (q (q (w 0x269c16c82d70656 0xd9c17b84771326 0x58c25242698106 0xe3c2768994883b) (w 0x1502489c2b90056 0x1ac24aec6e912ba 0x1ad435686510c4a 0x61c25b80f312ba)) (q (w 0xacc01581c11236 0x1d9c22a41c1852a 0x1ab421b87689237 0x61c079891a8ed3) (w 0x11fc0e082c90336 0xebc1f6826304d6 0xfe400e89951226 0xb641f782e9084a))) (q (q (w 0xcb4195826905ae 0x266c041836705ee 0x7064c989a7075e 0x9ac1f680cb1331) (w 0xebc25289770d82 0x704131c2dd05b2 0x61a0e0c993134e 0xe3a134c1a10336)) (q (w 0xfbc4ca426b8812 0xd9c17482f708f6 0x269c13181c10106 0x131c35540839326) (w 0x12ec35141c18d4a 0x25420e0c1c1097a 0x2172131c75b0eca 0x1a021c7c0830816)))) (q (q (q (w 0xa744aa46c1853a 0x9f4380485d8d0a 0x16862c085a10c06 0x1d6c380c76507c9) (w 0x246e2cd86729227 0x1fd24a8c59b0d01 0xaa44a847678ece 0x1c242a182a99236)) (q (w 0x254630586090e4e 0x255611389710ca9 0xaa24aec12d0431 0x254c293860b0e4e) (w 0x1ba637486b492e3 0x1b0430587270925 0x2022360c9530a4e 0x25de360821b03ee))) (q (q (w 0x20fc00181050522 0x6c00c83fb0fee 0x1ba43d382f507d6 0xba43ad840d0812) (w 0x124c263873e9327 0xfec4c986ad0d4e 0x117239fc2e90dd2 0xbc437d86d70776)) (q (w 0x72c2ec81110452 0x1fd435486530cf2 0x185434386b50d42 0x11dc242873e8453) (w 0xbc61c7891305e6 0x23a1ddc0c5107d 0xaa2b5c3e90ad6 0x84400486a1824e)))))) (q (q (q (q (q (w 0x217410d86c08d6b 0x1ba420684090d6a 0xaa42ef46c187f6 0x7e431580f30bba) (w 0x88410d82910fe2 0x8a6114895112e2 0x8a434289970ced 0x642b583fb0d82)) (q (w 0x8fc3f542298c2a 0xaa628f82190422 0x1d9423b84850451 0x1d6c17a82f30656) (w 0xe9428f83a90762 0xba41c782f10a2e 0x1e2c46642298106 0x41441f81fe85e3))) (q (q (w 0x1d9400d829107d6 0x20b410c438f85ea 0xf446384d70946 0x6c1f283eb018a) (w 0x177e17a87650032 0xa6c24784d50f05 0xf941dd83ea8537 0x8a404185de8777)) (q (w 0x1cdc2d0867a8bbf 0x94c3f8807f0c52 0x231c224838f0d36 0x127c1fd8085007a) (w 0x641f283eb0776 0x177c19682f50eca 0x135c114829b0a9e 0x1d9441942538452)))) (q (q (q (w 0x22129c2530537 0xe3e10c82110afe 0x135c28a8765093d 0x94e11482530536) (w 0x1d6c129848505e5 0x146c3b287ec84a7 0x19a2114c22904a6 0xe1c3d342538546)) (q (w 0x1a5c17586928537 0x7044ac853e8aff 0x177e17586748b43 0x102c2a5829b07c9) (w 0x1cde28c895c8d83 0x1d9439fc97b07c9 0x8a404186c105d2 0x86412189868d83))) (q (q (w 0x21123c1c1210422 0x1b023f8c3fb05d2 0x102c42246c18eb6 0x641d8856b07f6) (w 0x1d6c17a832b0eca 0x1b0611482e90d82 0x1294419816711dd 0x1d6c17a87650036)) (q (w 0x3c23fac4410fca 0x67c239482d81fa 0x1fd63fa86c0908b 0x233624f81a30949) (w 0x1fd42bfc57f0d35 0xfa2114c22904c6 0x98e0478167071a 0x98c3fac40d0ad5))))) (q (q (q (q (w 0x6c24f84a511de 0xbd419587650032 0x8a428d83b10eb6 0xc400442298d82) (w 0xac401800884c7 0x23be14b86748d83 0x243207dc93101f5 0x1a62489c51f100a)) (q (w 0xa6c1f4493187a6 0x27c01e49518a96 0x21961a5886492b3 0xfa24aec77b0d05) (w 0x1a1a4b8c0c90182 0xdc004482b9056 0x1a04016866092f7 0x1a0c0168662930f))) (q (q (w 0x1fbc4ae86809327 0xb4604b82d08fdf 0x25761d4840707c9 0x195a4cbc21b0101) (w 0x266e13e89998502 0x149c4d3c2370c8d 0xf248fc91f135b 0xf628f83eb1066)) (q (w 0x7fc0fc824d0091 0x14840738600935f 0x7f60ea824103fa 0xeea4d8c54d0451) (w 0xf44d781ff0762 0x10240d5802a807b 0x12943fa856b09e2 0x41407280e30006)))) (q (q (q (w 0xa440e18523007a 0x1d9417a801b0032 0x39c082456b8eb6 0xa442b58523007a) (w 0xcac3ad89b10106 0xbd400d80190eca 0xbcc23d84870902 0x1b4c40a403d8452)) (q (w 0x17743c287091236 0x267a073c61f0c32 0xbcc24384811362 0x84201ec03d0452) (w 0x15ae2978229825a 0x13e2369c97100d1 0x2227cc49f119a 0xf4434e481590fe))) (q (q (w 0x22c015469d8d16 0x102c15683e911c6 0x20ee41d802a855b 0x24b24b8c4bb0ce9) (w 0x1acc32986af0972 0x1e140f7499f8d52 0x1eec34949b18c3e 0x43422685d90df6)) (q (w 0x146c48981bf0292 0x176630a8249096e 0x20542ec80ff1219 0x10c4045854b01b2) (w 0x222420583e507d2 0x20ec08d802a8bb3 0x22c20683e88df7 0x1bec28d873e9367))))))))) (q (q (q (q (q (q (q (q (w 0x21fc07f84f104d6 0xba424585d90012 0xc94195888903ae 0xcb417a801b0032) (w 0x20c3b289b305e6 0x9ac35045d9807a 0xfa4133850301e2 0x1d0c15446a19366)) (q (w 0x25740eb86a107be 0x1cfe15186768d43 0x191c34a88a10cd5 0x6442bd47438d26) (w 0x267435080088af7 0x22240eb85170e86 0x1d0a350c54f0dd2 0x24015883b024e))) (q (q (w 0x1ba435083e50812 0x153c4d9888903ae 0xcac40a8019064a 0xbd42ec82f3090a) (w 0xf404187651112 0x8443a146a185d2 0x39413781f10dd2 0x22860eb8105114a)) (q (w 0x1ad410c823f0da5 0x3b437484090e86 0x1a8428d844b07ca 0x12142a788151142) (w 0xba44ae89b30bb2 0x20c3b2888903ae 0xbd400d803d05e6 0x17663b784928897)))) (q (q (q (w 0xab4350c4770aa5 0xab601e80830eca 0x11ca225c2f30896 0x186c2f146b581d2) (w 0xdc40d5810d08b6 0x9e44cf81c30382 0x9ac015816504de 0x2443f861509e2)) (q (w 0x22240eb854d1366 0x22c20f89508387 0x186e25c877c88b7 0x1204243847b0385) (w 0xcac192801b0896 0x1d9417482f505e6 0x70e3ad803d0106 0x1bea225c16b04ed))) (q (q (w 0x9aa369c51f0a36 0x146c075883b0a06 0x19c237dc9b30a3e 0x23e433a476f8546) (w 0xab615682f29143 0x147c3e6829304dd 0x52410d86e28f9b 0x229614981bf01d6)) (q (w 0x199435682810bb1 0x1b4c01488a511f3 0x116c48586150f9a 0xbd400d801905d2) (w 0x116e3b283b1102a 0x59408d81450355 0x26cc135802b0da6 0x116c004881509e2))))) (q (q (q (q (w 0x70c01e80830916 0xc943b2832b0762 0x46e15682f3065a 0xcac48582930df5) (w 0x42c00c83250eca 0x6c0e182f3090a 0x20c01e811b05ea 0x51623d82f28237)) (q (w 0x3ac1ef89611075 0xab628f851b04e2 0xab222dc54d0235 0xf404189b30526) (w 0x6419287650656 0x6c0e184870216 0xbcc240800905ea 0x116c1d8811b028a))) (q (q (w 0xab60af80f08237 0x20ec192c1290055 0x11ca195c1e3088a 0x1c6222dc389071a) (w 0xf92278c77b0976 0x9da147c11b051e 0x1bee01586d38116 0x723e6c2a30ce5)) (q (w 0xf941f3835d0112 0x20560e0853e86bb 0x2296137816512fd 0x112a485c5d90d5d) (w 0x78c3e2444b83c6 0x21fc1f0844a8f8b 0xa3c041803d1306 0x25f40f188a4851f)))) (q (q (q (w 0x136243fc3851066 0x21fc4c5835d03c6 0xa3c08d803d0106 0x70c3f482f486bb) (w 0xa3c1c283eb0112 0x1c0401e835d0236 0x2334015403d8236 0x46e1d7883310ca)) (q (w 0x116a0e1c7490ce5 0x664239428f825e 0x1c9c151891a86bb 0x116e4a985270c16) (w 0x116c26cc2270d71 0x56c4bf445b8dd2 0x1c0614088de8d73 0x176438087390a7d))) (q (q (w 0xba434d83fb0d2a 0x1ae635c801c8e03 0x1a3c34482fb0d25 0x1ae417784070d2a) (w 0x1a6c0eb826f05d2 0x1a52177c0830e02 0xba417782790bb2 0x166c34a42ef8112)) (q (w 0x1a64110860b0e4e 0xebc17485250e6a 0x21140b7422185ba 0x75c13786b90036) (w 0xb5c00380830442 0x11e4281808905ba 0x116c39f422185de 0xac0d5812d12b6)))))) (q (q (q (q (q (w 0x99413386e90812 0xbbc23b84790442 0x20c17485030a12 0xebc41983eb07f6) (w 0xf416c82dd0236 0xb7408d87f08357 0x6ae0d5803d05b2 0x150c0e1877b1141)) (q (w 0x886440826e8387 0x1dba0d5c40b0355 0x1c243908543098e 0x191a177c5270c12) (w 0x195217dc65b01f2 0x68c239445b8546 0x9f44854509833e 0x6417b45d98d0e))) (q (q (w 0xb641f580050fee 0x1a1e01e81ab075e 0x1764082897710b9 0xba43438477090a) (w 0x21c41dd83fb000e 0x143fb80171066 0xb7408d83af07d6 0x154c01e81ab05b2)) (q (w 0x141c21841ab8816 0xebc0d583e48a0f 0xfaa0d5c03d05b2 0x15440d5436386c6) (w 0x166c40f864c8d0f 0xd760ce835c8d73 0xdc44bc82eb1141 0x166c33043719302)))) (q (q (q (w 0x18ac35cc5dd0d72 0x1ba40e1888c8dd3 0xfec39a852103ae 0x20542b581c28e03) (w 0x146429186e9111a 0xfec16e82e90e02 0x20cc204802b0a9a 0x1a6a2b5c3af05b2)) (q (w 0x15ac23e86150b42 0x153434383fb05d2 0xb7408d80830356 0x187a2b5c03d05b2) (w 0x103401545a18d72 0x13da380c4090d73 0x941b14739871a 0x14a40fe86e886c7))) (q (q (w 0xeec1b885d9102a 0xd8c243847b07f6 0x1c0416c83af05d2 0xb6416e811b0356) (w 0x15342b58687007a 0xebc16c83e50356 0x57c13b403d807a 0x1b143ba411b83c6)) (q (w 0x7f6212803c8357 0x196a16cc48105ed 0xd8e323869501ee 0x8821b8c47b05ed) (w 0x8863ff81d702f2 0xeee32381110cd5 0x120628f83db02f5 0x20aa2b5c91f0cf5))))) (q (q (q (q (w 0xa0433245d9853a 0x183e30788f88d0f 0xfbc174841d1329 0xfe400e87651116) (w 0x217220ec03d06ce 0x154c3b384850ad6 0x1ba43f684f88dd3 0xba420e808f004e)) (q (w 0x1417b888b07de 0x7f41fc876507da 0xf41b382f5075e 0x149c4cb89308dd3) (w 0x19ec2cb861f0aca 0x231c04780bb1186 0xfe437489a9083a 0x7f41f782e907da))) (q (q (w 0xbdc19687651072 0xd9c17a83af000a 0x39c299432d807a 0x14bc3b382170382) (w 0x9c01284f90262 0xfb41fc88c7011e 0x7f41f7808305d2 0x1c002888b0eca)) (q (w 0x121c16c82f5075e 0xf41b382f7065a 0x23e196854d083a 0xf41b386a105ed) (w 0x22c1f640e7811e 0x1d6c16cc3af0056 0xbdc23f856a865b 0xfbc19682e90ed2)))) (q (q (q (w 0x13b4471803d06ce 0x39c271854b0536 0x20e041808f03fa 0x20c01e836706e1) (w 0x1dc4356403d811e 0x60414940838d4e 0x15043a588de811f 0x207430485650e12)) (q (w 0x7f61a4802a81cf 0x268a14dc3490011 0x147c13b432d87ee 0x1b940bd832c8693) (w 0xcec1f24367811a 0x2241a2801c86e3 0x10761d783e707ca 0x22400e83450011))) (q (q (w 0xcb437283e707ca 0x121e18282e6868b 0x224a27cc5d30cc1 0x1f3427c456b83ca) (w 0x1522177c80905de 0xb9c004429b8536 0x7042a044f987c2 0x165e35b85268a93)) (q (w 0xf941f683f9118d 0x17f41e483170ba7 0x1ba620386a18752 0x2221fc43f08b1) (w 0xcec24a405780ae 0x9c20687a88e03 0x8dc11c86308e7f 0x18dc1ea86888ecf))))))) (q (q (q (q (q (q (w 0x1e7c0db87188ed3 0xdf42b081588e33 0x5d406d86f1092e 0x14cc29a82d306b2) (w 0x1dd429e86c70ee2 0x1f343b789650322 0x39c30a82ef053a 0x182c2f587130e4e)) (q (w 0x182438486110bce 0xba430740db903a 0xfbc3a083e485df 0x1b4432f45618a66) (w 0x95c03b83328c1f 0x43417c82110432 0xe8417786c70ee2 0x179c0738295091e))) (q (q (w 0x183c1eb80db0c22 0x207430587130d2a 0x39c0ee867a81cf 0x131c3cf83d701b6) (w 0x182c38986950c1e 0x36e40e86090e12 0x39e2f587130ac1 0x160a177c4c7080e)) (q (w 0x11642a0827b05a6 0x1c2430885e70e42 0x362169c5270c12 0xb4a04dc0bb0136) (w 0x131c249853306b2 0x149c30587130e4e 0x2ee263894b021e 0x1bc41f7851706e1)))) (q (q (q (w 0x1c4c2f58533114e 0x8dc05d40d98e4e 0x16b205dc6150636 0x21a40ba83590132) (w 0x14cc29a87710322 0x179c38487750926 0x184430487270e26 0x147c07342d38c16)) (q (w 0x17f432440d981b2 0x178c3b882f90772 0xb4c293821b01b2 0xb5206cc3fb098e) (w 0x5d404c83791026 0x124c29a86f106b2 0x18ac2ee87930eea 0x14fc31485eb0e26))) (q (q (w 0x18ac2b289ac81cf 0x131c05d80d90a7e 0xb5205dc0db091e 0x2ec34940d986f6) (w 0x11743e7820a8177 0x1b5c30885e70222 0x2ec34a40db8c12 0x5e60bc88b08177)) (q (w 0xb420d8c1b11131 0xa143818537026a 0x15a438985ad05da 0x182c39385d10c26) (w 0x1c9c19f88c4826b 0x4dc09a42d58e26 0x16fc17e82ed0e06 0x11641be827b080a))))) (q (q (q (q (w 0x1c9c29e80b90f76 0x10d430885e70c16 0xac15987c48173 0xc1433d80630012) (w 0x9e413e87290612 0x218433582cd0bfa 0xed420280db0156 0x184c2b483fb07ae)) (q (w 0x36e30487090e36 0x100c36485390add 0x1c2438d80db0d1e 0xf5c05c82370c12) (w 0x1c9c2e884350636 0x1c2430885e70322 0x2e630582d50c12 0x12a41a383f706d9))) (q (q (w 0x4d60b1801c81b7 0x43e08784d10f75 0x228c24780b90175 0xf406d40b98c8e) (w 0x2e434941378952 0x23436d80088173 0x740b0817b02c6 0x7742b780930fae)) (q (w 0xa54153866b0d92 0x1cec2a18749096e 0x19ec16a85d10e42 0x182c39383a1026e) (w 0x1fec30885e7021e 0x24e29386090e12 0x9c413780890269 0x58644081d7026b)))) (q (q (q (w 0x2ec24780b90125 0x1162049c647046e 0x189c09a427b86e6 0x150c14a876f03ba) (w 0x182433f87130e12 0xbb645187250c16 0x192c176839d026d 0x2ec24780b90126)) (q (w 0x111c1a684868127 0x1744362886c8173 0x24e04986988177 0x201a09bc1e506cd) (w 0x20a176c44903c6 0x131c073853f0f0e 0x61a041c6a70d5a 0x2219fc1630206))) (q (q (w 0xf1c3e9437182d6 0x128c28d831707f6 0x12821b9c1630942 0x1b94488851b06e2) (w 0x140c1b9832d112a 0xdc61fd8093090a 0xcfe14481bd067d 0x1da206dc39f01b5)) (q (w 0xaa1b9c59710b6 0xd9e0f2836711b2 0xf221b8c50506e1 0x5f21bcc00900b2) (w 0x1f4a1bdc447069a 0xdf604984850dd2 0xb4c34a437186e2 0x1d445b42d38d26)))))) (q (q (q (q (q (w 0x78c07f87b7079a 0x216c1a2831712aa 0xcb41d4895d0a0e 0x121429387d30ed2) (w 0xd16228866a80eb 0xb4c3e9876910b6 0xb4e1b88093090a 0x1a6219fc4ab067d)) (q (w 0x36c0b042d385a6 0x1c243cd8543052a 0x10d430586090e4e 0x1f4c203807481b7) (w 0xcfc169848501b6 0x1d61be86930126 0x251206dc3730fa5 0xa9c1fa8023012e))) (q (q (w 0xa1c14082310ed6 0x64439d85430cb6 0xb542f387090ad2 0x184430486130e26) (w 0x13ec1eb80db0c16 0x1d434984850266 0x1d634c82d30126 0x1a5206dc1df0371)) (q (w 0x1a520b0c53f098e 0xea40b0862905de 0x58603a82d30d26 0x131c29f80e7131d) (w 0x1a7a0dcc68d01cf 0x25c0c540e781ce 0x6e41e880e6812f 0xb4c03a81610d3a)))) (q (q (q (w 0x20c1eb8093090a 0x1d61eb82d300ea 0x20e1f2877907d1 0x9d2049c1a104e1) (w 0x1d434d40e783c6 0x5860f182ac80eb 0x154a0c5c2eb0d2d 0x1124078407580ea)) (q (w 0x11c06b87de8373 0x1d3c33442878492 0x1e6432d42ad8f3e 0xbbe0b1856a85a7) (w 0x149a1b8c4270665 0x62427f43738472 0x179c2fd84c10f76 0xdf62a780748313))) (q (q (w 0x221cec41906f1 0x12742b5439f80b2 0x221dac51b011a 0x1eb21dcc2b905da) (w 0x2641fa44038832 0xaa202c35902ea 0x223c30f4487857a 0x124e1af83ec891f)) (q (w 0x127615d81370011 0xca4281c07b1261 0x20fc135842d0792 0xfb400b842b118e) (w 0x146c224816d0daa 0x9c244849f0946 0xd2c03a84e90052 0x20fc281416d86fa))))) (q (q (q (q (w 0xfb41fc842d118e 0x9c1a5851b0daa 0x641b580828857 0xca4184842a8947) (w 0x181c24483970fc2 0xdf4013816d0946 0x5b603a834b09d2 0x1dfa215c3a911c1)) (q (w 0x1a4c498878d001a 0x187c3c286970d2a 0x1a0a281c3ef0a66 0x1ebc24a84b90e56) (w 0x141638985eb0a6a 0xe0c283c8db1261 0x25ac4b780828a87 0x140c2a18397004e))) (q (q (w 0x5b4256803d0916 0xdf4244842b072e 0x30c2a5416d80ea 0x231c06b82aa8857) (w 0x522281c3e70862 0x86c4aa839d01fe 0xfbc2ab852712e6 0xc9c0cd82bd0a06)) (q (w 0x26a4396802b0652 0x25a405c84030792 0x122424580750752 0x101446240b986fa) (w 0x1c4c39386f90a6a 0x182c1eb87130a66 0x2fc0638080873b 0x10142438886880b)))) (q (q (q (w 0xc643b28506890f 0x10b421788950106 0x341438405090e 0x149c498821b05a6) (w 0x12242a580b9073a 0x1d40b6837d0916 0x19402e89728173 0xc661d483c90056)) (q (w 0xac02d81d50281 0xc6449882d3068a 0x2e42758547073a 0x1d40b6837d0916) (w 0x5061ce86928173 0x5244aa81030659 0xc9c0cd82bd0a06 0xf2418c872d0652))) (q (q (w 0x1d41d484031352 0x20a0cdc5270436 0x101421685ef0e02 0x3414384870c42) (w 0xb4c49884b90e56 0x66c34b867b0d2a 0x149c10d807506fa 0x3cc39386f88337)) (q (w 0xca422c81490bc6 0x249c443431985f2 0xb4c498832f085e 0x69c18c89a90a0e) (w 0x12dc27a819d004a 0x1854349819b0a96 0x12240a085270436 0xf403a837d0916)))))))) (q (q (q (q (q (q (q (w 0xdf434980b9095a 0xd2c303407582da 0x5061a5817c8173 0x26a20b6c43d0ff1) (w 0xd7c1f3417d8612 0x66e01b877307da 0xc66013802509e9 0x1132193c23f00d1)) (q (w 0xbfc3c6432986b2 0xcbe15e854a85ff 0x1ee21afc0271319 0x1a620d7c1af0982) (w 0xa5c12f407580ea 0x97e0e5827d0e56 0x20a14bc5d30e51 0x9c00c83f70686))) (q (q (w 0xdf62a880748107 0xdf434b82eb0d35 0x12d203ac0750a9a 0x784004436b86d6) (w 0x10b403e437d83be 0xe764c986b280fb 0x1a4a201c5a710e9 0x6dc278407580ea)) (q (w 0x10b61278530880b 0x122243c2410e89 0x72244c033013a 0x144c3a544f18302) (w 0x196c30e864689eb 0x150e2a6869a8a07 0x151e349818b8316 0x187c39545578aa2)))) (q (q (q (w 0x15440c545138a26 0xd7e1af854a8317 0x456264811512d9 0x21ea264c4bf0d91) (w 0xf043f54561830a 0x160e13289588783 0x3622cbc51b1225 0x9642ec40d986a6)) (q (w 0x169e224880086a7 0x1dda2d6c12d1049 0x105c48245bf888a 0x17664ba88948ba3) (w 0x23c21dcc4eb0771 0x1c47945fd8a46 0x19a60f1883a8c3b 0x88234ec0cb11d9))) (q (q (w 0x5ac48142218036 0x1b1629189ae8d3f 0x100a363c0250f05 0x26cc3fa4403843a) (w 0xd9e04683668dab 0x239a0e1c53b0385 0xeac3d046db83c2 0x1c0611b87048dd3)) (q (w 0x1a62381c4bb0e31 0xe843f147058aae 0x13d60e384f48e33 0x12be15c84eb095d) (w 0xee4223834d094d 0xb621dcc4eb02d2 0x107c24e8725869a 0x107e045844b004a))))) (q (q (q (q (w 0xee40f2808d0e65 0x107e15d841e8773 0x9da24ec569059d 0xbf421f47418112) (w 0x10fe0ee821085fb 0x1bb23a2c17b02dd 0x22021b5c4b506d6 0x107c01546ed868e)) (q (w 0x1bb41f6441f8772 0xed6046851b076a 0x191a2a2c1c10a89 0x1a5c34d86950c4a) (w 0x73e0e7855c8ddb 0x1d522aec72d0429 0x6141b5474f80be 0x6160c2829286d7))) (q (q (w 0x190a085c1810215 0x1954339867501ee 0x874111864081ef 0x77415988c08eab) (w 0xcd416e88be8edf 0xd8e1b1869685bb 0x1dc61f688cb07cd 0xf2a3b9c1e31069)) (q (w 0x24c13a477780b2 0xac02081f30127 0x2341da841b00da 0x75c29087730012) (w 0x120c21640418752 0x6ec090815080db 0x91c2ae88168377 0xd6c39f41f380be)))) (q (q (q (w 0x9c392435b8862 0x112c00443b5804a 0x106e1da808b026e 0x157633c85df0ce1) (w 0x26ca2efc69f04e9 0x24421adc08b06b6 0xbac31d4725865a 0x107400446398c72)) (q (w 0x18ee372816502b6 0x9bc0a68089011d 0xa40d187f304ee 0xd241f3473f804a) (w 0x5e436243498c76 0x1e5c1378089011a 0x24341f546c583ae 0x23a3bcc16504ce))) (q (q (w 0x79439e47418e82 0xcb41a887788e7b 0x1dee206841a8ef3 0x15ae049856b11c9) (w 0x9d23bfc43d092d 0xfdc48847838912 0x9143b747878036 0x11ba3c9c02b0edf)) (q (w 0x11aa3cbc46d0716 0x11aa3ccc3870706 0x21623cdc46f0fe6 0xb1410884f7048e) (w 0x1b4a3cfc12b0b7e 0x1b4e23986c101d2 0x11b409480e90df5 0x12ee25d86948df7)))))) (q (q (q (q (q (w 0x1872265c4f70995 0x139c015461d860e 0xdb427847a185da 0x165c04483e304de) (w 0x1b4c27b83490c76 0x21f400482f30a42 0x69c27b43498aae 0xaa278c46f08d6)) (q (w 0x100a2cbc41b0bee 0x1aac3e6864d036e 0x23c19544038cc2 0x1eb60eb86f28f53) (w 0x22366c30f0d99 0xf9c045879b05be 0x69423947af87ca 0x100e20186728f6f))) (q (q (w 0x13da07bc97101ed 0x1bdc23647bb8352 0x194a3e2c79b0e5a 0x124c3ce47cf9032) (w 0xe1c1c185be8927 0xd2c27286f48f3b 0x11c410685308fbf 0x1f8600c87e8841b)) (q (w 0x124e04684930dc9 0x4d23f1c2b50ef5 0x1f8c3e28597030a 0x21043b5413583ba) (w 0x4343ca867910ea 0xc743294185919e 0x1dae3ca831d8d66 0x61423783150f96)))) (q (q (q (w 0x9e436f88cf096e 0xbbc1f7804d0a42 0xa5406380bf03ca 0x1dec004869d06ce) (w 0x4d40b18025076a 0x1e1c3d68725002e 0x181a026c557121a 0x241a6802b09ce)) (q (w 0x4d63e28137017f 0x1dec06387290099 0x155c4868787026a 0x240f28884809b) (w 0x15842fb4135876a 0x2fc37282ef0056 0x1343c38725026a 0xcaa026c90d0aae))) (q (q (w 0x2fe20d85970306 0x12dc078811f0ed5 0xfbc13c86df0302 0x1f1404583e704ea) (w 0x5c46780bf052a 0x78c2ab872512ae 0x1e8205fc04d02d6 0x22c2ef41358836)) (q (w 0x5ac0f181350f8a 0xbbe3e38540830b 0xc721b3c2950d36 0xbbc333431d85de) (w 0x12dc1b342ef863a 0x9d413c8185063b 0x78c05f87c50116 0x155c026813502d6))))) (q (q (q (q (w 0x6160f18884817f 0x9d413c831d0d3d 0x4d40b581e30116 0x155c02680bf030a) (w 0xac27386c0826b 0x6141d48315026a 0xc00380bf08f6 0x70a026c557009a)) (q (w 0x1bb405fc69b0a7a 0x61630c8709026b 0x61c13c83630a6e 0x4b409184ad020e) (w 0xc760ad87ad0332 0x1cfc0a5824f0021 0x160c0478363033a 0x11b425b80250f5a))) (q (q (w 0x93c03e414b8aae 0x168c0f5845a80fb 0x1a6c29b87950c3e 0xd9c140865a86cf) (w 0x1f400881510436 0x7740798107129a 0x52c1378187038a 0xfe41f7890d0f5a)) (q (w 0x67425b832d02b6 0xc74256855708da 0xfb402580250f8a 0xfbc1fc832d05b2) (w 0x243d782df060e 0x13c43d684931282 0x12e0268557121a 0xbbc37887cd0d5d)))) (q (q (q (w 0x18642f78709026a 0xfbc19d85370c42 0x77413286eb07da 0x13423e8279110a) (w 0x9ca03ec5570f5a 0xcb4265815b04d2 0x12b41f683e705be 0x2423e87ad020e)) (q (w 0xb7c1ae414b8926 0x56e20e83e5030e 0x18842fd813509fd 0x4d629986190e12) (w 0x193c33a82230db9 0x15a409a88a10cc6 0x14cc0c38623035a 0xac0ad83ef065a))) (q (q (w 0x7740a5808b04da 0x41c256807d110a 0x24025847d0f5a 0x24342ab804d0926) (w 0xfe404587a88097 0x1f841a883e507da 0x1eb43e2826f000e 0x22c015816503c6)) (q (w 0x155c44280070ee2 0x1f602581e3009a 0x20143dd81470e7d 0x47c47484f7033a) (w 0x21d407b413583c6 0x1f3c35940f78806 0x188c2d5856901ee 0xbbc29a88310c3e))))))) (q (q (q (q (q (q (w 0x11b443c8295021a 0xcac01284f70df6 0x78c00181350216 0x86c00384f1062a) (w 0x1e9c19c40f784f2 0xfdc1cd832b0daa 0x220414581f10496 0xc54298800301ee)) (q (w 0x12c003804d09e2 0x1f428b85570752 0x4d63dd826e81ef 0x78c07180e508da) (w 0x9d4074846c828f 0xcac012808b09ee 0x1342ab80f7028e 0x1bb207bc04b03c6))) (q (q (w 0x18842fd84fd1142 0xd243cf83910a6a 0x11cc19684b70f76 0x78c00180e30302) (w 0x134256847d0a2e 0x155c07b847b062a 0x1f41d4804b000e 0xa54376414b84f2)) (q (w 0x9427b86d302b7 0x78c001814b0656 0x11ec18a804d08fa 0x12c003855701ee) (w 0x11ca0a5c07d0752 0x78c07180e5026a 0x13dc35a827481c7 0x38c19580250116)))) (q (q (q (w 0x3dc23d83150296 0x78c003804d0aae 0x12e03e83a90096 0x1360b184ab0941) (w 0xf92025c5510095 0x13940a0890d065a 0x8a03ec7df0696 0x63c0ac8599054e)) (q (w 0x114c07a869b0f2a 0x177434a84371202 0x233c14085370c3e 0x4fc29840e385d2) (w 0xfbc07182f7066e 0x38e23584b702e2 0xe0407185a10a65 0xc3c173846b05d2))) (q (q (w 0xfdc196808d0012 0x1e641f283ed07de 0x1f41b782590f2e 0x155c025890d0f5a) (w 0x11f40ad813681c7 0xf436680090aae 0x243403e80e3095a 0x14ca071c5570096)) (q (w 0xf941f78363030a 0x1e5c3cc811f0256 0x12c07187ad00fa 0x155c4ab85290aae) (w 0x1a5a07ac0e303c6 0x1e400740f78976 0xe5c29888bf0862 0x2fc1b140798616))))) (q (q (q (q (w 0x1bb429a86190e12 0xe5444040bf84f2 0x12b403c82f3017e 0xb2413b80eb07b6) (w 0x1e6408f812b01d2 0x1f401480270f2e 0x78c00385570096 0x1e607a851701c6)) (q (w 0xb240c0812b02c1 0xf6c0af848104ea 0x3aa09ac1e3065a 0xe5400e40bf817e) (w 0x9c40af808907c6 0x11ca0a0c1e304de 0x99c1f48383070e 0x2fc0a0810b01e2))) (q (q (w 0x51423e81e30592 0x1f403c84ad000e 0xa407180f5026a 0x2fe2ab804b004e) (w 0x56c095852f087d 0x1e423e807d017e 0x2fe2ab804b01c6 0x13ca078c3430729)) (q (w 0xfa40fc81fb0202 0x1b14164879d0482 0x4d405f80f11102 0x1e423e8145095a) (w 0x12c03e8029004e 0x38c0f180070aae 0x12e2a880f50a2e 0xe0c106847d0dd9)))) (q (q (q (w 0xfb414a82c9070e 0xa4004808d026e 0x110c28d8515004e 0x155c0258441088a) (w 0x1e4249827e80f3 0x155c02584410a36 0x1e6204804b8aa2 0x18a438986d10cb5)) (q (w 0x1eb41fd869b0386 0x68c236407d8096 0x70c34d40bf833e 0x11b2071c6190e12) (w 0x1f2078c19d0332 0x103403c802b0ede 0x109c1b6407d8096 0xfac0c38089003a))) (q (q (w 0x14cc29a83ef04f2 0x12b402583fb01c6 0x8a4454873681eb 0x41c07a81dd0e6a) (w 0xb5c16f80f100fa 0xac05f873d0012 0x1f143cd84070f5a 0x155c03c804b081a)) (q (w 0x1cf41a6800880fb 0x1f42738169094e 0x12c20687c50d72 0x9da03ec55700f2) (w 0x38c29a40f18e8a 0x9dc13c81dd01eb 0x1eec3db410184e6 0x1cf427c8100820f)))))) (q (q (q (q (q (w 0x12c1fd8509020e 0x155c256803d00f2 0x38c368403d80fa 0x1904151862481c7) (w 0x198c33386610caa 0xacc21f410181c6 0x119c08087350a5a 0x1e41fd802b007a)) (q (w 0x155c03e847d0f5a 0x15aa01ec04b081a 0x129c1f0834d06d6 0x1f62fb84e702d2) (w 0x1e4025803d0d72 0x1d040a3403d8aae 0xac195816500fa 0x1bea083c1e30f8a))) (q (q (w 0x22c065844b09ee 0x41e0f18107004a 0x42c137893b01c5 0xac195816500fa) (w 0x41c23e88cf07f6 0x1eb401e81e312ae 0x1f62ab804b00f2 0x32c46a844b0201)) (q (w 0x11f4296807d0116 0xf40f18957020e 0x12c1fd85570f5a 0x1f6486803d80f2) (w 0x6a423d83151005 0xac0b282770f8a 0x3a427b85c081c7 0x9406582770896)))) (q (q (q (w 0xea41ef807d01c6 0x155c01e851f075e 0x11aa01ec0790096 0xf203cc389071a) (w 0x1d7c015403d8aa2 0x240f280f080fb 0x92c3f040e3804a 0x24c1c283510672)) (q (w 0x24015808d1112 0x1114221851d0a62 0x109c21284090882 0x155c025803d0a2a) (w 0x68c39e80088203 0x67c39e41078e72 0x41c01584710012 0x1cb43dd8470820f))) (q (q (w 0x10240808315020e 0x1114221804b080e 0x4062ab803d0882 0x11041fd827901e9) (w 0x24c0258557007a 0x147413f808d0056 0x12c2048557007a 0x1cf40bd877881eb)) (q (w 0xac2fe82b30fc2 0x2340158093011a 0x12c20480f504fe 0x11f422084430a3a) (w 0x155c01e810108c2 0x1dc007408d8aa2 0xc3416e83cb0a62 0x38a07ac51b0a2a))))) (q (q (q (q (w 0x1104046808b0196 0x12c01e8443088a 0x238a01ec54d0aae 0x9342f9404b8572) (w 0x38e27384a6811b 0x49412288bd0f69 0x2e627280b88203 0x18c2083c4e70401)) (q (w 0x21ac10c410b845a 0x7f43ce8008826b 0x77c4ab41419192 0x51e276835e828b) (w 0xd443b88019118d 0x3e4332414b8ba6 0x5c60a583c882b7 0xc4c0a389330281))) (q (q (w 0x54a0a0c4190052 0x10aa081c1bd0206 0x8fc10941478632 0x19fc12f867082a7) (w 0x61621985208303 0x5ee15d808b02f5 0x1dc20c3c63b109d 0x14ca0c7c38305be)) (q (w 0x6663538435091e 0x8620cec00d0b19 0x49e15e812703be 0xfb20dec16f0601) (w 0x49447d41c3831e 0x7c6063854a83cb 0x7f6220847d020d 0x75410883270431)))) (w 0x8641d8819a8403 0x220cdc1d50402 0x52e014814b024e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,222655534088210),(5,10920981438528873594905),(10,224855228514332),(17,222656339492894),(22,1080956278068961333),(23,1724940785528930345),(28,134155586429075),(30,16711901371),(32,2721010816037619318191317734558429406595293336),(33,1720444884026613839),(37,1148544913472184495),(38,8892402629447102455981),(41,93694961005834405559975955),(42,873787398823288983),(43,873798943896707223),(48,968380583385489559),(54,1121530463808463001),(58,1049465171914481850),(60,1044962122311393487),(62,8892375605648972603550),(65,999919527692705978),(67,107597386669564494705139740),(70,9187577554023518478489),(71,103915929772188),(73,846779546229661850),(74,1441185969377509405),(75,6491123774565774360724352868352029),(77,10805797016),(81,6789212551180748734600),(83,73753219672018809186042020),(90,8892389116999288766630),(91,115463853326510728799469599),(92,72544220187048167406690508),(93,6912581673),(95,1044962122311000235),(108,1486240109874995269),(109,855785096552456355),(112,1720444883556851791),(113,8671010170415783207082),(115,846779545692692634),(117,855787295844130979),(120,70729171052474814881349786),(122,75264192600717190279798952),(123,131957099847791),(125,22971509232241996432949276),(128,75264192600716638376313001),(129,72846340749793457857699976),(131,8671014676765800259753),(133,756688304107593752),(135,1612358492499599401),(138,1612347497383387183),(141,855786745148760218),(147,1148518522038804630),(154,64684541936387269961408664),(155,999919526551707795),(160,631419243582268978700674875550),(162,1099005316765769891),(163,77077876491556762013655195),(165,42373888999203021819527108258348523666),(169,7010587006259187359894),(173,1116991671687782437),(174,8781713157803979694253),(176,8338770589565932830883),(179,1058459173606678686),(182,1630365194696581194),(184,579423041849188874239201525946),(188,11476992165),(189,9408825868726549455007),(190,1148538315932819657),(192,1035930181091246106),(194,134154512908387),(195,631416523536086336234990223535),(196,233653805047855),(197,2039911),(199,70730351788228314501013658),(200,1720571878760570927),(203,16107577515),(204,9150620954452313210950),(205,38884422113923222292530758784646430878),(206,574473699359187614264108327065),(213,25569353764),(215,62129319673903),(216,1441185969377484841),(218,1441214007326736429),(220,8670771448846790983843),(221,72846340749794557503545480),(222,631420149132809441467375648930),(224,1080992568865448047),(225,8634076146023964139674),(231,1787965339641208866),(242,77077581330128137985908905),(246,3691421716),(247,1612350796187099174),(248,1148548761762652311),(249,75263565298804501731590297),(251,846777897163456660),(254,1121525515335098537),(256,64684541936388919228874898),(271,9371981917426386534526),(272,9002866894715946901652),(276,8523251547150365376687),(277,819747501359702073),(281,66527030583337),(297,837769594772381754),(302,9187518980837935972488),(303,3959873562),(305,106663500767381),(309,8781636581767243186374),(317,13208364209366475874383),(319,15504007314),(323,905323042246467737),(326,12685099188),(327,571996610686834115616328450210),(328,13758865594),(331,8191340775257029558458),(332,2877989347712672481298),(333,9408830389920308936850),(340,67405510600343111440179366),(341,100065961246871),(342,1720477324451766382),(343,1720444884227645487),(344,1751970081485447198),(353,139650796044470),(354,1040435979809480854),(360,11806335074928565813277),(361,25234407545),(362,27985240141),(366,1044959921610211464),(369,1035952722691031239),(373,8523751527),(374,1071985916682657955),(376,102266796671027),(381,12080971813),(382,1612349146651091011),(383,13208377722364716834895),(384,1148521271623344298),(395,126457461932231),(400,208912645734472),(402,1040444774828761246),(404,195719647174733),(406,14832853164),(407,1148548761762848943),(415,8892389092256921264297),(418,25234423929),(425,139650191056955),(426,1121500773102297254),(429,70730351792736860856647839),(433,1080992565510340718),(440,1004413231111372936),(441,25233924121),(442,434217),(444,8191322758108666937497),(445,1071985918628880557),(446,13020618931),(455,5030517959871585743457243410776226),(462,9372026955621683495024),(463,968380583385440407),(465,72543740459100164370964637),(473,119861130453155),(476,1148547112294113455),(477,100066833260583),(480,122609707712663),(489,14362542201),(506,418884248469340188),(514,572019282264440873),(525,8670969634170040967327),(527,1148547112294269115),(529,140202699579566),(534,1121530463204483225),(549,1058450378587398298),(552,25233924151),(579,136904768413877),(580,10403119253),(590,1950092727270375456),(593,71637046152936537535758494),(598,16108069098),(599,1148552610925994159),(612,14462756321575989264414),(619,132507192090782),(620,100066833408057),(622,132507192058014),(623,131407411994782),(625,1148547113099706558),(634,53881573138485),(641,98967321272376),(642,126039372185925046346989642),(643,74961296959429793220690089),(644,1040455772025512107),(649,53881573171250),(668,207262103044125),(673,2039934),(674,115461271264321231934701630),(675,16712073446),(676,14094393464882962882622),(682,26106159122),(683,2040038),(684,216058464321554),(685,26374594578),(686,1144046262183968822),(687,220457182003228),(689,66527030607908),(690,3449209),(691,3481897),(692,3547457),(694,213310356422684),(695,216059135492124),(696,217708402933788),(697,2877899259225504448536),(698,222656205258780),(699,544997684701429816),(700,213860246470686),(701,7748766872050261587590893558546460),(702,217708537167902),(703,17047617766),(704,3416379),(706,73752260351253334273065112),(709,3252517),(710,70126184003807081819349128),(712,3252519),(714,3449129),(717,23891632196),(719,3137845),(721,3449141),(722,1121530461124231337),(723,8892402629444485013660),(725,3449143),(726,8523364145387386757278),(727,3416411),(728,229254751731762),(729,72846340961481333518287016),(730,1040453574143320214),(732,1441214007125401641),(733,73753109108662251763941538),(734,3219787),(735,1071983718196240547),(737,3187019),(738,13135396861812385611816),(740,1720444882751512631),(742,572019281995726896),(743,3449175),(744,1148518520964989081),(746,532377690183995537126525952050),(747,210015244394575),(748,8670969634170376544442),(749,1044962120432017571),(750,3449189),(752,968378385838825619),(754,197370860912702),(755,3481959),(756,495454789460000810),(757,3416427),(759,3481963),(760,3187055),(761,1121530463137636536),(762,11437553313642615029798),(763,1062978720179380399),(765,3481969),(767,227055728476210),(768,73751264213560905136619668),(769,93094003535909572592468022),(770,9187311813598091051032),(774,11437247068867953836054),(775,208922645790822),(778,15705358435),(779,3416117),(781,1657386792460804137),(782,70126220838741285646262440),(786,572019282264178729),(787,3113149),(791,111232612894809131904811055),(794,100065759666233),(796,1080990364607701016),(812,1117010368755302452),(820,68311909709049317496742046),(835,136351522422845),(848,8486502193434623279290),(859,100067638714425),(861,8523301092793580413097),(862,968389381894627481),(863,8560329705973257412771),(864,71939609590682877617750162),(865,544989436484976690),(867,64684541936387270565503131),(868,215509513912350),(869,1121530463137497257),(871,1040453574143393993),(872,3113013),(875,3383607),(876,11437553315291949621270),(877,968378385771577491),(879,8781708649255677542556),(880,1099007517198532786),(881,66527030706232),(883,1148548761293119647),(884,127008492937411),(886,1144046262452289598),(887,131405465510046),(888,199018987479114),(889,1121520566123536562),(890,1071985917487964323),(891,131404995747998),(892,23891599396),(894,999917328870596767),(895,1121496924677259414),(896,66528037683241),(897,572019282264154153),(898,1884280),(899,3088743),(900,3383679),(901,3137913),(902,136904701288617),(903,1030031100196445177233518551090),(904,118211594150038),(905,3416445),(906,3121529),(907,1121500773102297238),(908,8892375589155761365145),(909,210015244378174),(910,136902688022697),(911,991285),(912,572023680512278584),(913,69827109437495),(914,8670969634171383144620),(915,3416421),(916,14698602646),(917,3113019),(918,113262516822174),(919,8781695141208057897161),(920,1148521271623344282),(921,9408897926320587399322),(925,1720444883556876367),(929,1053968768857079935),(931,136904768397465),(932,210015244501047),(933,3440693),(934,3137595),(935,64986552030362042941857945),(936,1004403882242261128),(937,8523224525002509672598),(938,98967321255991),(939,70124486727690471777525896),(940,71939646596776409353797790),(941,14832672962),(942,1071984270166769859),(944,70126220762173494508462216),(945,819753549076562071),(946,1663173),(947,92369178271801),(948,13423018105),(950,1121530463808970936),(953,1099007515789058211),(954,23891632164),(955,968389381894381715),(958,202317723713577),(959,1630363545429139498),(960,1612349146650828835),(961,6936818042713054314645),(962,3449191),(964,4685896363877215911974),(965,102266795630643),(966,1612350796187099206),(967,66526627987512),(968,8120926264),(969,9187406393047214530718),(973,8560329705973794521246),(977,8781695141208057520291),(978,202317723467817),(981,8191322758108935610527),(982,1121520566123585717),(984,73751264213560904868102295),(985,96718751551104803404185641),(986,8523251547150365376681),(988,62129789435952),(989,9372026984762365821119),(990,14630445139),(991,13422764119),(992,1148548761561784510),(993,8744680039376146169992),(996,8560226109437798326425),(999,792358398130862429334059581496),(1000,8120664120),(1001,14362935417),(1002,2547765),(1003,132507057873052),(1004,14362042451),(1005,119855291031639),(1006,15532428756830967447588),(1008,13758865588),(1010,1062978720179642575),(1011,8781690634858913194150),(1015,115461271264297046370148446),(1022,1035950524204638402),(1023,9002929945110730014868),(1026,8818561578617231671459),(1029,1884259),(1030,104575551794423932041486355),(1031,70126220951341722899071142),(1032,8781690634857772146863),(1034,14094393464882962882654),(1035,7932955736791659724953),(1037,999917328870596761),(1038,206720266993785),(1040,89463204128345290686382105),(1041,7708093142835769588218806753779762),(1043,1040449725517078678),(1044,8523364151435908800665),(1045,1144016572148334655),(1046,68310876628332994337489059),(1047,8892402627248079429833),(1051,1099007515789025443),(1054,231454110531634),(1057,69825297104956),(1059,14967038126),(1060,8781690628810659405990),(1061,13208364209366475989071),(1062,8670825501388973662362),(1064,2629691),(1065,34088887451696),(1066,62129789378601),(1067,69520023853916902279889046),(1071,131954214576300),(1072,210015244001311),(1073,1148547112294277310),(1075,1720444882751512638),(1078,3113005),(1079,7932955736791659724959),(1081,8855491124149307170868),(1082,1396149973036736550),(1083,66527634686008),(1088,112162871140533),(1089,107212853936277),(1090,1121524415488213170),(1096,25502113869),(1099,1720444884228071483),(1101,1121530463204597913),(1102,1099002567986733237),(1103,8120655928),(1109,210015244501023),(1110,11216124833512066236456),(1111,23891075107),(1113,62126366842921),(1114,1396185707164639270),(1116,968374537346662553),(1117,1148520721666203814),(1119,1044945627757691016),(1122,23891599428),(1124,67103463608383188885553298),(1127,16712114228),(1128,3416123),(1129,70126220762172394527023240),(1131,1144046262183952436),(1134,3088443),(1137,1148544913472209071),(1140,9187550532427431878822),(1141,119860459299015),(1143,1080963973643755579),(1146,1067454278904684692),(1147,8120655927),(1150,1085494517682479270),(1151,9408879925118163730598),(1152,60480320667690),(1155,3137589),(1156,69826370846773),(1158,14698569890),(1159,8781708641010212880551),(1162,8523224525002509721750),(1163,72846562344937562890952873),(1164,1148548761762881719),(1166,140203773452446),(1168,11806461204855593074729),(1169,71939646596776409353871518),(1170,92370051023005),(1171,855784546662473897),(1172,72544109294885952004866184),(1173,1040432131384615062),(1174,62129789435945),(1175,1040435979809628329),(1176,16644751512),(1178,16040845503),(1179,1040456322922242199),(1180,8781690634858913095846),(1181,113262516986039),(1182,8523364145387923792055),(1183,9408915964910835785879),(1184,1040449724778561682),(1185,9408879922918737649830),(1187,8523395679382683369625),(1188,1022418282630906004),(1189,544996034964029478),(1191,842270998262964375),(1195,1099005316765728931),(1198,120960977658058),(1199,9150666053125447942256),(1201,12214804537),(1203,986394983572717723),(1209,206720401080441),(1213,106663500800151),(1218,62126568153129),(1219,72544183090872744565268586),(1220,8523364151433291284626),(1224,968389381894348947),(1228,102266661478458),(1229,12483723325),(1232,13020602547),(1234,508965588677599273),(1235,11275280441),(1236,140202431144134),(1237,1099002567986790587),(1238,25234309241),(1240,1715933587616620582)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2441792,get4 s2441792 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2441792 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8360e5827d1045 0x23240a582df078d 0xfb40c783c68297 0x92e0ac8498831f) (w 0x54a132c1251285 0x45a0a9c1d500b6 0x125c0ab825b1242 0x74c0e885590b1e)) (q (w 0x17fc0e981d10532 0x96e47b867282af 0x99e28a84450c01 0xaa134c2bf02a5) (w 0x9b615b88630836 0x138c139c2bf0055 0x24641c583c68533 0xea40a042d98752))) (q (q (w 0xb7c18a4141804e 0x1f9425180b885bf 0x138c14c82bf0696 0x140c33d40b98882) (w 0x19ec47b866a8533 0x19f447b866c85cf 0xbce173869885df 0x102c02584ef065e)) (q (w 0x179c17f832085ef 0x182c30885770e26 0x89c29383d10972 0x1a5433586930d2e) (w 0xc3e2a782f705ff 0x14d41f78279030d 0x19720c3c40b0a66 0x1c4c0c386d103ae)))) (q (q (q (w 0xc3c33684510c16 0xc3c17f82ee861f 0xbbe34c82f70a9e 0x1a5c32d89a50c8d) (w 0x80436386950d26 0x940ee813704ee 0x68c15e82f70a9e 0x102c177832f034e)) (q (w 0x94014819a8403 0x102c19781a7057a 0x1cac4cc85348337 0x1c14169860b0e26) (w 0xbdc17782010336 0x187c2b284508337 0x61a169c60f0403 0x19c416981d70402))) (q (q (w 0x1ada100c40b0096 0x18440c3852703ae 0x1e342f185e70e26 0x66c4d482f90402) (w 0x116438384508403 0x1a9433a843d05a7 0xbe43e084b70402 0x12c0cd82b91352)) (q (w 0xb4a100c54f0816 0x80433986a30c2a 0x1f0425b89a905f2 0x66c20582b90096) (w 0xb4e13e86568403 0x102c341820d0ce9 0x102c3748170841b 0x26a20b8c3a90052))))) (q (q (q (q (w 0x102c0c080850386 0xfbc4ae41818752 0x1c4c28285330676 0x1e3417c89a88387) (w 0x60421e81c30bc6 0x1c4c2c0820c8303 0x1ca20e1c68311de 0x70c2d4860d009e)) (q (w 0x1a0c33a81cb044e 0x96c34041c38752 0x8040b881c30302 0x1f420b8c19b0a9e) (w 0x9e40d388bb0436 0x102c19781a30602 0x69c36d814b02e2 0x102c0b882bd065e))) (q (q (w 0x52e0cd83a9004a 0x61c29a81d70d0d 0xea4205818e82e3 0x26a417c81988303) (w 0x125419d895d07de 0x188425b843d0bde 0x12c0b887c10d4e 0x52c356840b0572)) (q (w 0xcec46441718336 0x69c35386db02da 0x17bc15e832f11c6 0x1cac12f86210cee) (w 0x60404281710d0a 0xea40a586ad0d62 0x94205854f0336 0x75c35b8790810b)))) (q (q (q (w 0xd6c1f7832d02f6 0x22c1e985d101aa 0x52e042840b0056 0xfd20b8c3210f49) (w 0xd6432385690362 0x1e4428386130a72 0x9ac3b2852710ee 0x1a24113830b072e)) (q (w 0xa541eb83d10cd6 0x1a3c276840b0a96 0x102c27689190d2a 0x3ac14d417b8296) (w 0x14cc29a83ef04f2 0xc8209bc40b026e 0x61e2bb85270e2a 0x22ec08689b1026d))) (q (q (w 0x12e415b81870436 0xf44349869705fe 0x52c347836f0a9e 0x19ea09bc69502f6) (w 0x9a4335414b913e 0x89c015865b0c6e 0x5ee0a582310472 0x1efa0c3c1370295)) (q (w 0xedc0ab418f84ca 0x12e40f7878d05fa 0x15a40c786150d26 0x186431187850bde) (w 0x191c395861f0c42 0x8dc1b7867b0cd6 0x2140bd8187044e 0x1a3c2a78697026e)))))) (q (q (q (q (q (w 0x15941a241378d2a 0x25741f785330c3e 0xb620abc9a90706 0x22c01581570816) (w 0x55e09b80850302 0x50401580c10e51 0x5f435041418302 0x5040a3802b0816)) (q (w 0x55c0c0854f0816 0x21634c8137010a 0x4de042841f05cd 0x50620583b904d9) (w 0x18da0abc4eb065d 0x8c411c865b02a6 0x55c01582bf113e 0x4dc0a0867b0816))) (q (q (w 0xdec4b34137810a 0x1bd4486872507da 0x5061a584e90816 0x102c43180b90581) (w 0x2e60148141004e 0x21409b81410cf5 0x1f4c1cb87c882f7 0x20c4d683d305ea)) (q (w 0x102c03a88630bb2 0x2e40bd88dd0282 0x1d604281370a9e 0x1d420583a9052d) (w 0x21409b834b0282 0x20e112863c80eb 0x1d62a680750d31 0x21605880af040d)))) (q (q (q (w 0x2c607f811d029d 0x22fa037c00900de 0x1d5c015806f0612 0x1ab2003c00701fe) (w 0x1be35886a703de 0x40205cc421078d 0x146428a813788fa 0x28e02f80a28283)) (q (w 0x19ba0bdc0c9078d 0xd4c129417d8546 0x1ef434741819056 0x63e47e802a830f) (w 0x209c417805d09b9 0x24ac49b81008333 0x5ea080c47d03aa 0x7540ec87631282))) (q (q (w 0x1e6c06483ca82f7 0x3243cd419b80f2 0x1f400441b1878a 0x2203ec05d00b2) (w 0x92402e8059000e 0x69c4234007801a 0x1d740d3c46f0d9e 0xc3445f82dd05b6)) (q (w 0xe8424283368387 0x5de0bb814c8403 0x81e40782e108dd 0x7aa106c0290591) (w 0x7ae3c582ad0b3e 0xaf415f81e50055 0x1e182800683cb 0x802112c83d0c55))))) (q (q (q (q (w 0x8fc40b4201801a 0x2d622080b48463 0xf3a129c3570f49 0x126c235425b908e) (w 0x99606587aa84bf 0x76628f81d91311 0x1cb2134c7690d31 0x9964a0847304ca)) (q (w 0x11041b088eb04bd 0x24c4186826884bf 0x145c28f858484d7 0x5ee0bd81d884db) (w 0x23d413689910091 0x211a024c0170306 0x110426f84730246 0x9ac1e583c70192))) (q (q (w 0x1e43cd41239262 0x7660c1810480f3 0x12d214bc3690f85 0x95402481f70522) (w 0x12b2024c03100c6 0x9ac1e580490246 0xd9419840499262 0x48c23f84b106d2)) (q (w 0x9ac024818303b2 0x12b2024c00304d2 0xa5c44041238882 0x3c12a81d903ee) (w 0x124091807908fe 0xc13483c70192 0x9ac1e5803100c6 0x4f44a440499262)))) (q (q (q (w 0x22fc238800f027e 0x48e23b84dd00f2 0x1eec0d1827705e5 0x21241c6891d0056) (w 0x76c3d8813f0307 0xc4091803700c6 0x3c03c84410a2a 0xf1c1e580c9117e)) (q (w 0x14135893104d2 0x4fc09e8182827f 0x1e445f8441001e 0x48c01b806303b6) (w 0xf2c06480050062 0x9ac4988269078e 0x6c17a8370827b 0x76c00181ff020a))) (q (q (w 0x3c1e380050062 0x1fbc34d413f8796 0xaa0c1c6090e12 0x137c25041f7851e) (w 0x7dc28480930306 0x1c4c313813f0a2a 0xc1fd85270c16 0x48c024803703b6)) (q (w 0xf1c06480050062 0x9ac1e580630456 0x9a409e847f1262 0x14fc34d40318d32) (w 0x1a6429386090e12 0x139c3dd82290436 0x1e44088477096e 0xac13f806702f6))))))) (q (q (q (q (q (q (w 0x32420784110062 0x9ac1e583c707f6 0x3a018c2691262 0xde45f846f023e) (w 0x4ac23281f100cd 0x3944a782e68093 0x247449f82550f62 0x10442da804908e6)) (q (w 0x11fc34c851f0a2e 0xeac1d68009006e 0x9ac49880310a36 0xdc23b855304d2) (w 0x146c1d583ad0012 0xc4498826b04d2 0xf2c0d883c68063 0xc440cd83c6806f))) (q (q (w 0x201423640498886 0x20b2031c4450252 0x39a064c0fd02ee 0xecc4ab40e782d6) (w 0x93c36540fd83c6 0x9bc06182c88247 0xa4163413d84ea 0xacc426413f804e)) (q (w 0xeb41d5800882ef 0x5e43c181fa82f7 0x146c1c184a68307 0x108427483c9079a) (w 0x4f406182ab0056 0xf22061c26f04ea 0x66e01382c90842 0x66c01580cb0791)))) (q (q (q (w 0x24131803304e2 0x7fc0bd8521088e 0x904061817902d6 0x7e2019c52303ae) (w 0x148c0eb80330306 0x75c24480928067 0x6c1a7815c8307 0x4140ec84470082)) (q (w 0x75c3b985210796 0xd841a7401b8052 0xeac1d484a1094e 0x7ec00d80418a36) (w 0x6a4155818303fe 0x5a4049826f0566 0xcc29181d70052 0xce27287e68037))) (q (q (w 0x8320aec1d704e9 0x10ec08c4183804e 0x9ec27e4119886a 0x105c015419b897e) (w 0x8fc0fd41b1882a 0x12dc36f4047808e 0x191444b864c83b3 0x69a0edc6530c9e)) (q (w 0x38a0d3c47b061a 0x11040d0881105be 0xc4c03383cc83c7 0x13a4275802a83e3) (w 0x5ec0b3804083ef 0x8bc11a864082cf 0x7fc085863283ff 0x7fe31c863e8217))))) (q (q (q (q (w 0x4da106c5510afd 0x190209bc51f0a36 0x242433182d3125a 0xb1449e82950d36) (w 0x176c23683c3096e 0x4ac2a6851b0aa2 0x8a62ab813702f6 0xf0c03286ef0b7d)) (q (w 0x147c09f852f042a 0x842115c17b0256 0x5ec095851f0a5e 0x1984312866284ab) (w 0x98e34d864706ea 0xa54115893b0066 0x4dc114847504aa 0x5ec28d85570256))) (q (q (w 0x9c0f842298a9a 0x112c085829883e3 0x18944c3422b89ee 0x1040c08647073a) (w 0x8ac23980e904ee 0x19c1558025018e 0x5ec28f851b079a 0x1a6c23a83ad03e2)) (q (w 0x98a033c47d0a9a 0x153434d866b0546 0x1040b582988457 0x42c03384630456) (w 0x7c40bd847508fa 0x7aa033c3ad0452 0x23a0f5c65b0502 0x7aa047c7e10746)))) (q (q (q (w 0x3cc072808f0186 0x7c40fe81bf029a 0x32410d8551075a 0x153434d851f0022) (w 0x47c28d88e9096e 0x145c033853104a2 0x7aa061c17b0452 0x18c079808f04de)) (q (w 0x30c3dd84f7017e 0x47c474869b096e 0x1544298821b04a2 0x145c28d81f100ce) (w 0x15341d6817b0a3e 0x18e2a6820d0452 0x8aa033c4830a8d 0x1b0449a84e7058a))) (q (q (w 0xefc1d683ab02f6 0x103c209802b0782 0x23e2a8848d00c6 0x19e047847d00cd) (w 0x19c2a880790a8d 0x146c03183bf0826 0x19e0b5813c80c7 0x28a020c1830081)) (q (w 0x191a047c3ad048e 0x13142b940a386ea 0x150416780950802 0x1c242b487490e36) (w 0x2fe15186190c46 0x1a4a061c0a30cb5 0x18c28b80c30246 0xa8c11285408193)))))) (q (q (q (q (q (w 0x235c34d81c7097a 0xe9427d84570a9a 0x15342ae41238192 0x5ec28f824f0e9e) (w 0xa042e68678829b 0x190c0db854d0caa 0x48c0a68013011e 0x32422b806309f6)) (q (w 0x23c3a780128247 0x18c0bd851f048e 0x10d427a408f8cd6 0x23c061806d0cc6) (w 0x18c1d285170246 0x504365406d8192 0x5fc084408f848a 0x514008825d0ec2))) (q (q (w 0x11f412281410b4a 0x4260d3872e8193 0x14d2091c2a30ccd 0x4220a2c6af0356) (w 0xc3407a85db02f6 0x25041e282c481eb 0x77c0f08264829b 0x206c06581f30dee)) (q (w 0x5320c1c6bd0626 0x14740f9414d8bc2 0xc4c0a680cb0306 0x32e123881b0d7a) (w 0x32c28f875302f5 0x1f72065c24700be 0x1dda0a6c74b0502 0x17520c1c27f08be)))) (q (q (q (w 0x16413f41a78502 0x6ae3ea887480b3 0x6fe01584e50eb1 0x7861fe82a30cd9) (w 0x195201cc03900d5 0xc034406b8246 0xe001809080d3 0x22002c0050121)) (q (w 0xd4004403b8076 0xfe01f8008806b 0xdf2004c0450011 0x75411840458d76) (w 0x48e0ee81768123 0x11a024c3ab0091 0x77c3a7404783aa 0x51e062814682ef))) (q (q (w 0x66a0efc17b04b5 0xdf41c7419b886a 0x7c622f82e283d7 0x13140f9c2a50a81) (w 0x8a616a857a844b 0x8ae209805d0b69 0x11ec18681c30669 0x211a0e1c71d001e)) (q (w 0x5ec45c881b0242 0xdfc0c685788243 0x2e079800a831b 0x84437f80c700d1) (w 0x1a612081d50256 0x22aa063c1010191 0x1c2c43340c98802 0x1cec267884a8203))))) (q (q (q (q (w 0x25ec06080048463 0x9140608002848b 0xc44189807c848b 0x146c35f817a80fb) (w 0x17402c807884a3 0x16612883cb078e 0x1bf203cc399066d 0x15c03f42518826)) (q (w 0x1c6419c82d70012 0x2c600680b10742 0x35407f87570055 0x1c03f80810012) (w 0x1e1828309001a 0x190c12683750c09 0x1eca03fc071049e 0x1904065899b0216))) (q (q (w 0x964331853b11ae 0x1952085c6230ad2 0x198c320810b0b72 0x1992085c6230ad2) (w 0x187c2b2810b103a 0xfc2dd410b8e56 0xd4492888284ab 0x148c379860104da)) (q (w 0x96e26084c8806b 0x1f3a12ec7510791 0x168c2b486030e1e 0x1cac30f86230e26) (w 0x19ec17881811336 0x26aa131c21b0d2e 0x69a132c0490882 0x19820d3c1c70546)))) (q (q (q (w 0x1ac132826b8c4a 0xbac0d3865f0c82 0x3e4132814480d7 0x199c329821f0502) (w 0x3e4035807e81f3 0x1a5c21682630436 0x153403685311136 0x3e6086878880d7)) (q (w 0xfec20984df08e6 0x148418881c5078e 0x19020a2c21b1356 0xa8c10fc1a704d6) (w 0x12340c18697028a 0x51610d806d00d6 0x153433383750ca5 0x98c0a2807e84c7))) (q (q (w 0x1fe035848d0196 0x51632183750ca9 0x11cc0e283fb01f1 0x137c44283110dd2) (w 0x1d54151821f1356 0x1fc12e805d028a 0x60c009869704c6 0x1ac24680cb00da)) (q (w 0xb6016810a80ff 0xb433389850ca5 0x153403f867b0302 0x1ac24680cb0d2e) (w 0x1fe10e81a6805b 0x151434d40f98d36 0x68425388d10c52 0xac10b82950dee)))))))) (q (q (q (q (q (q (q (w 0xfec207814303e2 0x1af440d825d062e 0x3e42ae825100be 0x11f446b824f00da) (w 0x19ec2a6806b005a 0x206c207879281f3 0x185c46b410b84a2 0x1ac016847d0a9a)) (q (w 0x71c10e82a30e1e 0x1b407c810b0aba 0x1ac016847d11ae 0xb62a6869b0a9a) (w 0x59a035c8510595 0x10a406a83cd08c6 0x13c019825d0102 0x72c2fa86d9021a))) (q (q (w 0x60413e806a80db 0x1c2403681da80d7 0x1cac30f86190b56 0x153403581b70c86) (w 0x32c23e867b0d2e 0x19ac111864680d7 0x32c23e801300d6 0x1ae0168747049a)) (q (w 0x1b633c88b30ca5 0x1b4035851b0305 0x1a5c2a6847d0196 0x1ae33d802d0e8e) (w 0x15fa036c1770241 0xbb2035c54d00d6 0x1eb40bd816b0082 0x19c0bd40418882)))) (q (q (q (w 0x14d43d684e704f2 0x1bb405f84410082 0x1a440db82a30446 0x1a5c03886470cd6) (w 0x1534035803d03ae 0x32c016874708fa 0xb62a6869b0a8e 0x232020c4110a95)) (q (w 0xffc39040678a46 0xac4021406b8986 0x1d82021c0c90af2 0x12e4346408d88fe) (w 0x18438840bf8d16 0xc4c19240f9823e 0x146c0bd846b08da 0x4860f2892e8217))) (q (q (w 0x24220a1c0f70a85 0x24ec13741458546 0xa2c0ec87b882cf 0x174388418184f2) (w 0x754034803480bb 0x18744d040358482 0x2434379406983aa 0x6863ed868e8307)) (q (w 0x17920bec1e102f9 0x43e08784d1054a 0xf433d874d0559 0x1df432341a78d36) (w 0x71e31685fb038b 0x5f629f817d0a81 0x121c34d81a7038e 0x15fc03381c308f6))))) (q (q (q (q (w 0x19ac01785c8834f 0xc6c323868f0d22 0x19c0e1847b090e 0x332017c69b0afe) (w 0xf8c1ee8339085e 0x4a448781bf0eca 0x60c16186f30072 0x1104236802f007a)) (q (w 0x1a6c0d384b701ee 0x3c23d848700d2 0x15fc29180670386 0x7442ff402f8d2e) (w 0xfcc3c740398876 0x1a611e806c80cf 0x251a036c51b040d 0x145c02e40cd8846))) (q (q (w 0x5f401e82ac80bb 0x1740bec9070253 0x1a6c25b84e50056 0x1b44467405d919e) (w 0x16ac45a866a834f 0x1a6c0d381bf8c3e 0x174236810d119e 0x153422081fd08fa)) (q (w 0x3e405a405d8282 0x7f4015851708fa 0x47c2958928816b 0x4405a871100c2) (w 0xc4418981090056 0x145c22081fd08fa 0x6fc368401180ba 0x5f425b846d021a)))) (q (q (q (w 0x110423e80110d36 0x462a68141119e 0x4a43148713034d 0x12dc0a0854d0d36) (w 0x110423e801108d6 0x4423584e5006e 0x4628b844108fa 0x9401381670279)) (q (w 0xb1c0d481e2804f 0x7340e74037827e 0x186121817680bb 0x2d623f830d00b1) (w 0xe7a07cc4dd1245 0xc342d983cb088a 0x1dd435641098332 0x192c175864e823f))) (q (q (w 0x24e4408092827b 0x1cc209fc2bd04e5 0x46a09ac2b7026a 0xa4c0018161041e) (w 0x29605e828d014a 0x15606a805500f5 0x2203dc4c30d91 0x122404e8003000a)) (q (w 0x7e40bc815d004e 0x214a013c1d703f6 0x121405840bd836e 0x46e0c682ce8163) (w 0x5060a7817f02a1 0x167203cc30b00f1 0x15c10a41518aea 0x27c12241618486)))))) (q (q (q (q (q (w 0x9415d80f082ef 0x5fe26c852682fb 0x1a9c21e84b90bd1 0xbb20c6c6ad0d62) (w 0x15440164199856e 0x6a61268026834f 0x31e09b80cb018d 0x153438e8551005d)) (q (w 0x6fe1ba8648826f 0x50c09441c38cba 0x4634d808f0022 0x20606a805b0101) (w 0xdc0c1812b06a9 0x24133403783aa 0x15e206ac4450886 0x2082070c0c901c2))) (q (q (w 0xa0c2b641298476 0x60e1bb85350af2 0xfc41f9877d0f4a 0x64c09441c78d22) (w 0x1c4c0db80d30306 0x149c30885670c16 0xcf42694129846e 0x144402e811107b2)) (q (w 0x2cc05680850416 0x4a400f8861015e 0x15bc2b885f10b0e 0xddc34881710ada) (w 0xb3c3be87a506ae 0x1c4c0db81b5012a 0x18442fd860b0b5e 0x15a430486d70e12)))) (q (q (q (w 0x7e11b85270c26 0x17ec3058713038d 0x65411b85270c22 0xf44020868e80bb) (w 0xa9c34d8171096e 0x182c389805d0042 0x8dc29386110bf6 0xa141684021852a)) (q (w 0x17ec010877c8083 0x8611b85270c22 0x6c202ec4111231 0xc0415b8211033e) (w 0x19ec0ea823f1232 0x34434d86370cb6 0xddc1c9812910c2 0x1e942c385cb096e))) (q (q (w 0x9f42b7866b0efa 0xb3c00f82790502 0x10401082cb036a 0x17ec384856904a6) (w 0x6dc30886090c26 0x227200fc2370a4e 0x1a1c0c640218882 0x2160bb826e8083)) (q (w 0x25645781cd0409 0x8a2056c2a10d91 0x9da057c4350462 0x7740b380b382ee) (w 0x5ac019816681a3 0x1104010817b0256 0x3140be403383aa 0xe04f8002818b))))) (q (q (q (q (w 0xc0448c81690845 0x1cc412282128223 0x75c11f82b7008e 0x11ec06380f4808f) (w 0x1534047857e818f 0xecc41b40f58aa2 0x3f601e80fc8253 0x191c2a884050d2d)) (q (w 0x3d434d81a10d2a 0x2c0fc4167807a 0x196c13c85950482 0x1df442a87b90bf2) (w 0x3dc01681b70c6e 0x15fa005c6890d2e 0x59c2a8800b018e 0x3d432381dd0d36))) (q (q (w 0x18c370400b8a9a 0x18e2ab80cb018e 0xcc13681790301 0x9040db86e10882) (w 0xb434b80f50c8e 0x7740058063026e 0x15342a8857f0aa2 0xdd4053865a805b)) (q (w 0x13424f81050952 0x1484172857f09ae 0x215c02d8057088e 0x4a407a864703ba) (w 0x153401e800b005a 0xc7c3d24033848e 0x173c2fd804f077a 0x98430f86210e2e)))) (q (q (q (w 0x9c13c81810a6a 0x1db434b81b70186 0xcc22085f30d12 0x61c07a8647048e) (w 0x2c016868f0342 0xce2a6869b007a 0x3d422080350185 0x155c019800b005a)) (q (w 0x3d405188ce8017 0x2cc075400b8016 0x2a4149402d81d2 0x5c04f81bc8067) (w 0xe341c08430806b 0xf40d4801a809b 0x17dc12f80e28037 0x1b2027c44102d2))) (q (q (w 0x14bc07e804f025e 0x8401780270036 0x2f432d88cf04f2 0x1a5c15183750446) (w 0x191c0c586930aa2 0x1a6c01e800b0cd6 0x12dc484401b8a9a 0x196c0d5810d11d2)) (q (w 0x6c15184410e1a 0x2c335854d0d36 0x71200dc54d041a 0x18b432d85fb0e1a) (w 0x50c34b8541028a 0x2c33582a30036 0x155c2a6869b0aa2 0x154405e86968017))))))) (q (q (q (q (q (q (w 0x9f434d829d0037 0x191c2a6800b0cf6 0xdc0d088428043 0x9f434d829d0882) (w 0x155c2a6800b0cf6 0x1c0c00986950102 0x18dc2a88697005e 0x86c11182350cd6)) (q (w 0x19ec2a6869b0042 0x69a010c6470016 0x8d400d40278a46 0x8409b80270c6e) (w 0x9f42a6869b053a 0x6e323800b0cf6 0x72411682fb0299 0x19ec323801b0cb6))) (q (q (w 0x1cc0f6401b8016 0x19aa010c22f0db2 0x8bc1668021011e 0x16dc2d4827d053a) (w 0x19ec2a6869b0c2e 0x1fc008400b8016 0x23c365866b0a2e 0x15440058637049e)) (q (w 0x1a6c2ab86170c52 0x155a005c01b0a9a 0x6c005865b0e1a 0x4621a85128017) (w 0x1a4200dc51d01a9 0x6c42a5402180ea 0x9bc0018276804f 0x912017c94f0007)))) (q (q (q (w 0xde078816f002e 0x14dc34b801f0c8d 0x7e293860b0e26 0x5c11f88830441) (w 0x246425b84db06c6 0x1d400b8005018a 0xadc16281dd0426 0xa4c11f8030802f)) (q (w 0x5c0b7826f013e 0x84c16280f1007e 0x5e00581dd056e 0xc13b854f028d) (w 0x5c098800381d2 0x77415b821900ea 0xf60d88918802f 0x1484076813108d2))) (q (q (w 0x77415b8219002e 0x95401a8004802f 0x474078854f028e 0x1d410c8017024a) (w 0x21200bc2b703ba 0x19a201ac0f1006e 0x26c0508037809a 0xbc07780e50182)) (q (w 0x24640ee8075005a 0xadc06d82430782 0x2c48086ac807f 0x13e03283b2809b) (w 0x57c0528033006e 0xb401780ef01ca 0x246411e81dd00ea 0xadc06d82430782))))) (q (q (q (q (w 0x1cc401f82448067 0x1982019c0750066 0x17ac24b864d0466 0xde30a85270c16) (w 0x2c25b84e10082 0x23fc3ff803d007f 0x9143348019013a 0xcc0aa80e50182)) (q (w 0x86c01780ef0a42 0x5c01a802d1176 0x660ee8075056e 0x19a447f803f004d) (w 0x554072825700b6 0xbc07785210066 0xd401688bb0436 0x77403a82b7002e))) (q (q (w 0xcdc3b4403d8016 0x13841c583810916 0x3e005800f11fe 0x2464007804f0055) (w 0xcc01e823f0782 0x22ec01780ef0a42 0xadc00b8035005a 0x56a007c1dd00ea)) (q (w 0x1774211811f0552 0x14d425b861f1232 0xb40078651009a 0x3bc290803302aa) (w 0x5c03a8035005e 0xadc00c827104f2 0x102007c00b03ba 0x196405f81bf07a2)))) (q (q (q (w 0x90c4af833306c6 0xf04154881100ee 0x146c01d82db05c2 0x67c45d816502aa) (w 0x68c48c854f084e 0x1d401482b701a2 0x7a400f40178016 0x158c1d385b110e6)) (q (w 0x110c0e1860b006e 0x55434881eb0a4e 0x67c45d821b02ca 0xa415b80d10a9e) (w 0x5c290818500ea 0x5e00581dd001e 0x22ec00b82431261 0xa415b80d1033e))) (q (q (w 0x5e005800f00ea 0x22ec00b823f1261 0xa415b80d1033e 0x1a64005800f00ea) (w 0x68c48c84110016 0xa415b807501a2 0x27c0024017801e 0x4b4137827704aa)) (q (w 0x5c10c8127033e 0x77403a800f004a 0x7d4292400f856e 0x864007819f04de) (w 0x2c0ee82b70426 0x1594293806e802f 0x1a8a00cc00b0f0a 0xc044a58155092e)))))) (q (q (q (q (q (w 0x187c29a82790d0e 0x9c25b80190bda 0x434098854f047a 0xadc109821b0432) (w 0x2c00b861503ba 0xadc10c80750006 0x4b40d8400383ba 0xc0ee82b70432)) (q (w 0x660058698802f 0x7e34b87010c8d 0x49400b8919096e 0x77415b82190032) (w 0x172001c54f0006 0xadc01480d10346 0x3a00bc0750006 0x4d2012c00b0a4a))) (q (q (w 0x5c012823f03ea 0xa4068819f1176 0x3c15b81dd00ea 0xe2c05c40178006) (w 0x1cc409a80c10056 0x145c11f81f5004e 0xd401688bb001e 0x1d415b8003002e)) (q (w 0x2c007852503ba 0x18d404186768007 0x12140ce400f8016 0x960058490802f) (w 0x24c2014c00b0aa5 0x2c283402d8016 0xce0058268805f 0x1ed2005c00b0061)))) (q (q (q (w 0x114046814110be 0x24d41e74031824a 0x14741be83111272 0xd60928915042e) (w 0x11fc01881bb031d 0xee1f48690806f 0xc6006847f0061 0x17c030817b0069)) (q (w 0x4940068036806b 0xd201bc00d0102 0x110408340358486 0xfe23f8120807b) (w 0x2c2020c47700f1 0xdf40b04045847e 0x11e03a8046809b 0x422027c3450031))) (q (q (w 0x924003405b816a 0x1761d48690800f 0x1a42030c90d0d21 0xd343484063868e) (w 0x1b61a1869080cb 0x1a42037c34b0d21 0xfe4348407387ee 0x1de203869080eb)) (q (w 0x1a4203cc4090d21 0x22c348407f881a 0x21604486908107 0x1a42044c9670d21) (w 0xf94348408b87ce 0x23e1f58690811b 0x16a002c3d70009 0x1d4218405b9052))))) (q (q (q (q (w 0x694048409d81ae 0x245400d40919172 0x110c0ea823f00ae 0x11dc02d401b888a) (w 0x28619d808c80b7 0x28e19b838b0b19 0x1d603980750039 0x232052c0630119)) (q (w 0x22a037c06f00f2 0xf22046c01d010a 0x1ea02cc05900fa 0x1241bc407b898a) (w 0x1e8a024c84702f6 0x111c24f407d888a 0x169c044406580ca 0x1292032c08500ca))) (q (q (w 0xa7c056408980c6 0x60008592814f 0x53c0a48485032d 0xc612180308153) (w 0x196032808309ad 0x18da056c1230055 0x37c08b40b18472 0xb3c45682cc8167)) (q (w 0x20c03f808a816b 0x20e21b869480ff 0x249a05cc0450fa5 0x2f620a81b1027e) (w 0x42a00bc3a1002d 0x8ac23b805b09ba 0xf403e804880b7 0x22a01ec4d508f2)))) (q (q (q (w 0x1dc1d084310136 0x1f5c032404980ba 0x1c7c32d4065810a 0x1ec2eb84fc80fb) (w 0x1f400c407b8d92 0xca40ba83f480fb 0x21a042c099089e 0x1154280813b0646)) (q (w 0x182c39381750366 0x149c30885670bf6 0x89406485788117 0x1ac1f8808b0ada) (w 0x14d404c86090e12 0x1e44293860b0e26 0x82429e880c8117 0x16441a08119040a))) (q (q (w 0x1ec2be85bd0ab6 0x14342878439016e 0x5cc3ba856309fe 0x182c2d7872702ea) (w 0xabc36b86110bf6 0xfc429386090e12 0x32403d409b8f22 0x1ac1f8809b0ade)) (q (w 0x1c2415786110bf6 0x1c4c29a80990c12 0x1ae3c885270c16 0x32415881f30085) (w 0x26e1f887908087 0x3842b6828500cd 0x19e29386090e12 0x2de29a8175089d))))))))) (q (q (q (q (q (q (q (w 0xa142ce80970f1d 0x8c40c880af0046 0x54405a4023886a 0x8c43082a70a72) (w 0x1c4c05b86130ad2 0x182c16a84350e4e 0x1c2430885e70322 0x1cca011c5270c12)) (q (w 0x2b204bc2b70d8e 0x2b603f806500de 0x28205ac8910ad9 0x17ac299849507de) (w 0xad443740a18e26 0x29602e80a4817f 0x1e04104805104b5 0x1bc01540518226))) (q (q (w 0x1dc40d406f80fe 0x294046407f80ba 0x23602e807700ea 0x1dfc08a878102b1) (w 0x79c03e40a58972 0x137448b802a8183 0x30c00480548187 0x8044698041060e)) (q (w 0xe8423b8249001a 0xda4259400980fa 0x92400681030672 0xa2020c07d0742) (w 0x1dc02c40298042 0x15602e84790066 0x18fa02cc00b00f9 0x52a061c6530476)))) (q (q (q (w 0x31603e80690162 0x314016807d0172 0x31e03487d2818b 0x3160a580c5134d) (w 0x1f41008485000d 0x31606282e6800f 0xa1c00487d70081 0x4f2004c07d08f2)) (q (w 0xea020c6390476 0xee039807900da 0x1f4a036c0c50afd 0x31403680350062) (w 0x7fa018c14b12c6 0xc4062800b0472 0x52c4d3807d0296 0x13405481b88017))) (q (q (w 0xbe4181845d021a 0x55c0158397005e 0x20403480bd03aa 0x2015c07d001a) (w 0x7bc0b680b3067a 0x3cc174802b0d2a 0x1be446281af03a6 0x86c01c8011086a)) (q (w 0x1f6410181330296 0x1a4c2a786970042 0x19ec13e800b007e 0x1e142f7807d00d2) (w 0x187c31086190bba 0x1a43e9867b0e56 0x269c0a5896300fa 0x60a580b10296))))) (q (q (q (q (w 0x191c34d84d90115 0x220425480888017 0x1940b580e70892 0x1fc05c401180fa) (w 0xec00b402b80fa 0x74004808d00ca 0x9240068103050e 0x1b8a00bc07d090a)) (q (w 0xe8419c82e912c6 0x2430a8485001a 0x5e0158001002e 0x23c03780630125) (w 0x4403a802f80c2 0x1f40eb833f00ca 0x131c050860a8063 0x258c34986950a4e))) (q (q (w 0x18543e9807700ba 0x1f4a018c0010062 0x20c042403580aa 0x1a6c01a80308073) (w 0x127200bc02b002e 0x142c30980cf035a 0x28c29384310546 0x1c4b187fd0cd6)) (q (w 0x80416b8009008a 0x741d0833906d2 0x9240068103050e 0xb5c3ad807d090a) (w 0xe8400683390402 0x1f2003c69b090a 0x8c3494009818e 0xfcc02180b4801b)))) (q (q (q (w 0x3401e85330d2a 0x1824389870910da 0x1f4c4b185270c16 0x1a6c004813309f6) (w 0x54a003c017000e 0x92a004c0f9056a 0x1c8c06c8095099a 0x171c2cc82a30e92)) (q (w 0xca405b80150aea 0x26400082590b36 0x22006c4370a66 0x2b2004c4770036) (w 0x14d200ac01100c2 0xfbc00a80178072 0x1c9c38985330002 0x1f200ac5270c16))) (q (q (w 0x269c00a40098012 0x440174015800e 0xfbc3a1801180ca 0x1c4c299807d03ae) (w 0x136400085270c16 0x1f5c00686948037 0xb3416781ad0a16 0x12dc218809d019e)) (q (w 0x15a43a4854107f6 0x1c4c2f587090dae 0x182c30486130e4e 0xfbc15183a10a4e) (w 0x6c23b866b0f22 0x1c00a869b09b2 0x1f40eb8010801b 0x2ec08780668023)))))) (q (q (q (q (q (w 0xfc432389a70d26 0x7606480ae8037 0xae00d89a70f21 0x4004802f8d36) (w 0x1e42004c00d000e 0x40200dc4d90036 0x19ac34785270546 0x1a6c00d805b09b2)) (q (w 0x26003800d0012 0x24409585ad03bd 0x1f4c04088b900be 0x4c015807d047e) (w 0x2400380150d36 0x4438980168013 0x182c393800107de 0x1c4c29984d90a4e))) (q (q (w 0x3626c85270c16 0x16242a080d30235 0x157c2b682a30e92 0xfc4335886d0192) (w 0x343c8807107e6 0x1824384860b0e26 0x136429386130ad2 0x153c34d80070012)) (q (w 0x26124807c800f 0x1f2006c23f00f9 0xa2403e401181fe 0x560eb807c8027) (w 0x1f200bc1f900f9 0x54c03e401b9172 0xc606080fa8057 0x1f201ac15d00f9)))) (q (q (q (w 0x24403e4039808e 0xf626c87908077 0x15fa014c0070051 0x1cb442383cd0626) (w 0x17c01d80bf056e 0x54006801b102e 0x25200dc0070002 0x66c2b78031014e)) (q (w 0x17ec2f386d7016e 0x18242b187270e26 0x1a4c113860b0c22 0x1a5c335804f1016) (w 0xee00383f107e6 0x14cc30f8565009d 0xa4099803f8076 0xc8c19040458036))) (q (q (w 0x11341dd819b0272 0x17ec2b385e70f4a 0x1a4c0db87270e26 0x182c30886971016) (w 0x136401e85270076 0x6c0148007008a 0x5ec0088016808b 0x12c13c80cd0a2e)) (q (w 0x1a6c38984110a6a 0x89c228806b0c16 0x6c00080150cd6 0x11434b80090266) (w 0x42a008c029000e 0xc6c06686e7004a 0xddc190804b096e 0x17ec3d284110efa))))) (q (q (q (q (w 0x1a5c00586470e26 0x1364293860b0c22 0xa400d80450022 0x1a5a005c0070002) (w 0x842bf4011800e 0x1c2bf4017800e 0xac0fb80268037 0x6c00182b7012e)) (q (w 0x960058001002a 0x4cc012803f002d 0xe404f8004804b 0x9c02b84af0246) (w 0x84c01581f70332 0x540068003056e 0x361e88086800b 0x1c9c2fd8501097e))) (q (q (w 0x6dc00f868f0d26 0xfc41f9860b0c22 0x1401e817f0076 0x400b80110036) (w 0x1e012800b000e 0x2400580370fa5 0x2c3474007800e 0x269c04586468013)) (q (w 0x1a6c0148011000e 0x160148001000a 0x18bc2aa811900a5 0x1c9c11385c50d86) (w 0x182436b86110bf6 0x182c38985350506 0xddc006400788a2 0x1f64003877d0f4a)))) (q (q (q (w 0x18442fd87270016 0x15c42c8858b0ada 0x182c38985350506 0xfcc008809b08a2) (w 0x1433582270f22 0x8a002c0290012 0x18dc34d86930472 0x15fc09984fb000a)) (q (w 0x1f64088866a800f 0x2ac2ff805103ee 0x15bc018857901ba 0x2dc0cd82790ada) (w 0x179c0c486d70a6a 0xfcc39387130bf6 0x158c30586110c12 0xdcc11c809b0f22))) (q (q (w 0x18dc34b880b0d26 0x8409980050002 0x1a004c0070a9e 0x1664052400b8a9e) (w 0x1a5433582830aea 0x17ac2f386970d26 0x264305861107e2 0x2c3e889730f22)) (q (w 0x840048003001e 0x140008259000e 0x4c0b180348007 0x60008065011a) (w 0x4003c003005d 0x62bf8005005a 0x1241f787670f21 0xc0028033005a))))))) (q (q (q (w 0x7402186a28013 0x1e00380088017 0x2600280410185 0x1aa4359861b0d5d) (w 0x1ec355400d8ca6 0x36415382a50de2 0x70440a85490016 0x15bc2b685c3001a)) (q (w 0x1c2405b844d0652 0x1c4c2f585fb0bce 0x182c30886090e4e 0x1f443c885270132) (w 0x430a80070012 0x5c2000c54f0006 0x1a4c323819b07aa 0x17ec2f386970c6e))) (q (w 0x149c30586110e26 0x400180050ece 0xc800500b2 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h42 h44 h50 h52 h54 h58 h59 h61 h62 h64 h106 h112 h114 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have good : Claims4 f s2441792 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1321,Z2398,Z3835⟩,⟨(R Z578 u108 108),(R u62 (R u32 Z1494 32) 62),Z2690,Z4085⟩,⟨Z876,(R Z1768 u3 3),(R (R (R Z2885 u52 52) u54 54) u64 64),Z876⟩,⟨(R u70 Z1100 70),(R u71 Z1994 71),Z3388,(R u70 Z1100 70)⟩⟩,⟨⟨(R u7 Z296 7),Z1379,Z2425,Z3877⟩,⟨(R u70 Z668 70),(R u32 Z1540 32),(R Z2748 u125 125),Z4131⟩,⟨Z929,(R u44 Z1810 44),(R (R (R u121 Z2945 121) u123 123) u125 125),Z929⟩,⟨(R u71 Z1150 71),(R u112 Z2054 112),Z3564,(R u71 Z1150 71)⟩⟩,⟨⟨Z417,Z1405,(R u121 Z2525 121),Z4032⟩,⟨(R u71 Z723 71),(R Z1581 u96 96),Z2813,(R u71 Z723 71)⟩,⟨Z986,(R Z1875 u5 5),(R (R (R Z3233 u59 59) u61 61) u64 64),Z986⟩,⟨(R (R Z1214 u72 72) u96 96),Z2209,Z3644,(R (R Z1214 u72 72) u96 96)⟩⟩,⟨⟨Z513,Z1456,Z2624,Z4058⟩,⟨(R u1 Z811 1),(R u65 Z1681 65),Z2840,(R u1 Z811 1)⟩,⟨Z1037,(R u70 Z1941 70),Z3328,Z1037⟩,⟨(R u121 Z1258 121),Z2317,Z3784,(R u121 Z1258 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z1346 u59 59),(R u112 Z2410 112),Z3858⟩,⟨Z616,Z1512,(R Z2694 u114 114),(R (R Z4102 u42 42) u106 106)⟩,⟨(R (R Z896 u66 66) u114 114),Z1777,(R u128 Z2903 128),(R (R Z896 u66 66) u114 114)⟩,⟨(R u7 Z1116 7),(R u71 Z2002 71),Z3472,(R u7 Z1116 7)⟩⟩,⟨⟨(R u71 Z313 71),Z1384,(R u128 (R u112 Z2471 112) 128),Z3882⟩,⟨(R u70 Z679 70),Z1547,Z2782,Z4157⟩,⟨Z937,Z1835,(R u128 Z3089 128),Z937⟩,⟨(R u71 Z1156 71),(R u121 Z2102 121),Z3574,(R u71 Z1156 71)⟩⟩,⟨⟨(R (R Z469 u66 66) u106 106),Z1415,(R u121 Z2532 121),Z4038⟩,⟨(R u71 Z730 71),(R Z1585 u96 96),Z2819,(R u71 Z730 71)⟩,⟨Z998,Z1889,(R u128 Z3247 128),Z998⟩,⟨(R u57 Z1223 57),(R (R Z2219 u108 108) u123 123),Z3689,(R u57 Z1223 57)⟩⟩,⟨⟨(R Z522 u67 67),Z1466,Z2633,Z4063⟩,⟨(R u65 Z830 65),Z1693,Z2846,(R u65 Z830 65)⟩,⟨Z1045,(R u70 Z1950 70),Z3339,Z1045⟩,⟨Z1274,(R Z2326 u125 125),Z3801,Z1274⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R Z1370 u123 123),(R u112 Z2414 112),Z3862⟩,⟨(R Z628 u69 69),(R (R Z1531 u96 96) u126 126),(R Z2699 u114 114),(R (R Z4114 u42 42) u106 106)⟩,⟨Z907,Z1786,(R u57 Z2928 57),Z907⟩,⟨(R u7 Z1127 7),Z2011,Z3501,(R u7 Z1127 7)⟩⟩,⟨⟨(R u65 Z396 65),(R u32 Z1388 32),(R u112 (R Z2483 u108 108) 112),Z4015⟩,⟨(R u7 Z694 7),Z1553,(R Z2802 u114 114),Z4162⟩,⟨(R Z947 u67 67),(R Z1846 u108 108),(R (R Z3102 u108 108) u123 123),(R Z947 u67 67)⟩,⟨(R u32 Z1174 32),(R u121 Z2109 121),Z3596,(R u32 Z1174 32)⟩⟩,⟨⟨Z480,(R Z1422 u96 96),(R (R (R u50 Z2565 50) u52 52) u58 58),Z4045⟩,⟨(R u32 Z745 32),(R (R u32 Z1613 32) u64 64),Z2824,(R u32 Z745 32)⟩,⟨Z1002,(R Z1901 u69 69),(R u128 (R u112 Z3307 112) 128),Z1002⟩,⟨(R u57 Z1234 57),(R u44 Z2231 44),Z3735,(R u57 Z1234 57)⟩⟩,⟨⟨Z527,(R Z1477 u125 125),(R Z2645 u123 123),Z4071⟩,⟨Z840,(R (R Z1742 u66 66) u114 114),Z2853,Z840⟩,⟨Z1057,(R u7 Z1962 7),Z3375,Z1057⟩,⟨Z1306,(R u62 Z2337 62),Z3818,Z1306⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z1374 u123 123),Z2420,Z3873⟩,⟨(R u6 Z653 6),(R u32 Z1536 32),(R (R Z2725 u54 54) u61 61),(R (R Z4120 u42 42) u106 106)⟩,⟨(R Z921 u3 3),(R Z1798 u67 67),(R u121 Z2934 121),(R Z921 u3 3)⟩,⟨(R u71 Z1142 71),Z2043,Z3524,(R u71 Z1142 71)⟩⟩,⟨⟨(R u65 Z408 65),(R u32 Z1394 32),(R u57 (R u50 Z2496 50) 57),Z4026⟩,⟨(R u7 Z706 7),Z1575,Z2807,(R u7 Z706 7)⟩,⟨(R Z976 u52 52),(R Z1851 u108 108),(R (R u62 (R (R Z3184 u54 54) u58 58) 62) u64 64),(R Z976 u52 52)⟩,⟨(R Z1186 u8 8),(R u44 Z2175 44),Z3616,(R Z1186 u8 8)⟩⟩,⟨⟨Z504,Z1428,(R (R Z2615 u52 52) u59 59),Z4051⟩,⟨(R (R Z786 u72 72) u96 96),(R u65 Z1673 65),Z2836,(R (R Z786 u72 72) u96 96)⟩,⟨(R Z1025 u5 5),(R u6 Z1923 6),Z3319,(R Z1025 u5 5)⟩,⟨(R u121 Z1251 121),(R Z2302 u61 61),Z3775,(R u121 Z1251 121)⟩⟩,⟨⟨Z570,Z1481,Z2680,Z4076⟩,⟨(R u50 Z860 50),Z1746,Z2857,(R u50 Z860 50)⟩,⟨(R u70 Z1089 70),(R u7 Z1971 7),Z3382,(R u70 Z1089 70)⟩,⟨Z1317,(R u112 Z2359 112),Z3828,Z1317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1322,Z2401,Z3837⟩,⟨(R Z579 u108 108),(R u62 (R u32 Z1496 32) 62),Z2691,Z4086⟩,⟨Z882,Z1773,(R u128 Z2890 128),Z882⟩,⟨(R u70 Z1102 70),(R u71 Z1997 71),Z3390,(R u70 Z1102 70)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u32 Z1380 32),Z2427,Z3879⟩,⟨(R u70 Z670 70),(R u32 Z1541 32),(R Z2750 u125 125),Z4153⟩,⟨Z931,Z1812,(R u121 Z2976 121),Z931⟩,⟨(R u71 Z1152 71),(R Z2060 u72 72),Z3566,(R u71 Z1152 71)⟩⟩,⟨⟨Z427,Z1409,(R u121 Z2528 121),Z4033⟩,⟨(R u71 Z726 71),(R Z1582 u96 96),Z2814,(R u71 Z726 71)⟩,⟨Z987,Z1880,(R (R (R Z3234 u59 59) u61 61) u64 64),Z987⟩,⟨(R (R Z1215 u72 72) u96 96),Z2211,Z3661,(R (R Z1215 u72 72) u96 96)⟩⟩,⟨⟨Z516,Z1457,Z2626,Z4059⟩,⟨(R u65 Z821 65),(R u65 Z1682 65),Z2843,(R u65 Z821 65)⟩,⟨Z1039,(R u70 Z1944 70),Z3331,Z1039⟩,⟨(R u121 Z1260 121),Z2320,Z3786,(R u121 Z1260 121)⟩⟩⟩,⟨⟨⟨Z161,(R Z1347 u59 59),(R u112 Z2411 112),Z3859⟩,⟨Z622,Z1513,(R Z2695 u114 114),Z4107⟩,⟨(R (R Z897 u66 66) u114 114),Z1778,Z2908,(R (R Z897 u66 66) u114 114)⟩,⟨(R u7 Z1118 7),(R u71 Z2003 71),Z3491,(R u7 Z1118 7)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1385,(R u128 (R u112 Z2475 112) 128),Z3883⟩,⟨Z686,Z1549,Z2783,Z4158⟩,⟨Z939,Z1837,(R u128 Z3091 128),Z939⟩,⟨Z1158,(R u121 Z2104 121),Z3575,Z1158⟩⟩,⟨⟨(R (R Z472 u66 66) u106 106),Z1416,(R Z2537 u114 114),Z4042⟩,⟨(R u71 Z732 71),(R (R u32 Z1609 32) u64 64),Z2820,(R u71 Z732 71)⟩,⟨Z999,Z1892,(R (R Z3263 u123 123) u125 125),Z999⟩,⟨(R u57 Z1229 57),(R (R Z2220 u108 108) u123 123),Z3690,(R u57 Z1229 57)⟩⟩,⟨⟨(R Z524 u67 67),Z1468,(R Z2641 u123 123),(R (R Z4066 u42 42) u106 106)⟩,⟨(R u65 Z832 65),(R u50 Z1705 50),Z2847,(R u65 Z832 65)⟩,⟨Z1048,(R u70 Z1951 70),Z3341,Z1048⟩,⟨(R Z1291 u58 58),(R Z2327 u125 125),Z3803,(R Z1291 u58 58)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R Z1371 u123 123),(R u112 Z2415 112),Z3864⟩,⟨Z633,(R (R Z1533 u96 96) u126 126),Z2700,(R (R Z4117 u42 42) u106 106)⟩,⟨Z913,Z1789,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z913⟩,⟨(R u7 Z1129 7),(R (R Z2033 u8 8) u48 48),Z3505,(R u7 Z1129 7)⟩⟩,⟨⟨(R u65 Z399 65),Z1390,Z2488,Z4016⟩,⟨(R u7 Z695 7),Z1571,(R (R Z2804 u114 114) u126 126),Z4164⟩,⟨Z951,(R Z1847 u108 108),(R (R u62 (R (R (R Z3179 u54 54) u58 58) u61 61) 62) u64 64),Z951⟩,⟨Z1176,(R Z2112 u106 106),Z3613,Z1176⟩⟩,⟨⟨Z490,(R Z1423 u96 96),(R (R (R u50 Z2566 50) u54 54) u58 58),Z4047⟩,⟨(R (R Z761 u8 8) u48 48),(R u1 Z1644 1),Z2832,(R (R Z761 u8 8) u48 48)⟩,⟨Z1003,(R u6 Z1912 6),(R u128 (R (R Z3312 u96 96) u126 126) 128),Z1003⟩,⟨(R u57 Z1235 57),(R u44 Z2233 44),Z3746,(R u57 Z1235 57)⟩⟩,⟨⟨Z528,(R Z1478 u125 125),(R Z2646 u123 123),Z4072⟩,⟨Z845,(R (R (R Z1743 u66 66) u106 106) u114 114),Z2854,Z845⟩,⟨(R u6 Z1071 6),(R u7 Z1965 7),Z3376,(R u6 Z1071 6)⟩,⟨Z1307,(R u62 Z2339 62),Z3823,Z1307⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1375,Z2421,Z3874⟩,⟨(R u70 Z661 70),(R u32 Z1537 32),Z2729,(R (R Z4122 u42 42) u106 106)⟩,⟨Z925,Z1799,(R u121 Z2942 121),Z925⟩,⟨(R u71 Z1144 71),(R u112 Z2048 112),Z3525,(R u71 Z1144 71)⟩⟩,⟨⟨(R u65 Z409 65),Z1395,(R u57 (R u50 Z2497 50) 57),Z4028⟩,⟨(R u71 Z714 71),Z1576,Z2808,(R u71 Z714 71)⟩,⟨(R Z977 u52 52),Z1852,Z3211,(R Z977 u52 52)⟩,⟨Z1196,Z2185,Z3619,Z1196⟩⟩,⟨⟨Z506,Z1433,(R (R Z2616 u52 52) u59 59),(R (R Z4052 u42 42) u106 106)⟩,⟨(R u1 Z795 1),(R u65 Z1675 65),Z2837,(R u1 Z795 1)⟩,⟨Z1032,(R u70 Z1935 70),Z3320,Z1032⟩,⟨(R u121 Z1252 121),Z2309,Z3776,(R u121 Z1252 121)⟩⟩,⟨⟨(R Z575 u108 108),(R u32 Z1482 32),Z2681,(R (R Z4079 u42 42) u106 106)⟩,⟨(R Z866 u2 2),Z1754,Z2859,(R Z866 u2 2)⟩,⟨(R u70 Z1091 70),(R u7 Z1973 7),Z3384,(R u70 Z1091 70)⟩,⟨Z1318,Z2382,Z3829,Z1318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z1344 u59 59),(R Z2404 u48 48),Z3839⟩,⟨Z580,(R u62 (R u32 Z1497 32) 62),Z2692,Z4087⟩,⟨(R (R Z894 u66 66) u114 114),Z1774,(R u128 Z2896 128),(R (R Z894 u66 66) u114 114)⟩,⟨(R u70 Z1103 70),(R u71 Z1999 71),Z3441,(R u70 Z1103 70)⟩⟩,⟨⟨(R u71 Z311 71),(R u32 Z1381 32),(R u128 (R u112 Z2464 112) 128),Z3880⟩,⟨(R u70 Z673 70),(R u32 Z1543 32),(R Z2751 u125 125),Z4154⟩,⟨Z933,Z1828,(R (R (R Z2998 u106 106) u114 114) u126 126),Z933⟩,⟨(R u71 Z1153 71),Z2064,Z3568,(R u71 Z1153 71)⟩⟩,⟨⟨Z450,Z1410,(R u121 Z2529 121),Z4034⟩,⟨(R u71 Z727 71),(R Z1583 u96 96),Z2815,(R u71 Z727 71)⟩,⟨Z990,Z1883,(R (R Z3236 u59 59) u64 64),Z990⟩,⟨Z1216,Z2214,Z3663,Z1216⟩⟩,⟨⟨Z519,Z1460,Z2627,Z4060⟩,⟨(R u65 Z824 65),(R u65 Z1684 65),Z2844,(R u65 Z824 65)⟩,⟨Z1041,(R u70 Z1947 70),Z3333,Z1041⟩,⟨(R u121 Z1261 121),(R Z2323 u125 125),Z3787,(R u121 Z1261 121)⟩⟩⟩,⟨⟨⟨Z187,Z1353,(R u112 Z2412 112),Z3860⟩,⟨Z625,(R (R Z1529 u96 96) u126 126),(R Z2696 u114 114),Z4108⟩,⟨Z898,Z1780,(R u57 Z2926 57),Z898⟩,⟨(R u7 Z1120 7),(R u71 Z2004 71),Z3495,(R u7 Z1120 7)⟩⟩,⟨⟨(R u1 Z373 1),(R u32 Z1386 32),(R u128 (R u112 Z2477 112) 128),Z3884⟩,⟨(R u7 Z688 7),Z1550,(R (R Z2800 u114 114) u126 126),Z4159⟩,⟨Z942,Z1841,Z3093,Z942⟩,⟨Z1163,(R u121 Z2106 121),Z3589,Z1163⟩⟩,⟨⟨(R (R Z473 u66 66) u106 106),Z1417,(R (R (R (R u50 Z2562 50) u52 52) u54 54) u58 58),Z4043⟩,⟨Z735,(R (R u32 Z1610 32) u64 64),Z2821,Z735⟩,⟨Z1000,Z1895,(R u128 (R u112 Z3296 112) 128),Z1000⟩,⟨(R u57 Z1231 57),(R (R Z2221 u108 108) u123 123),Z3696,(R u57 Z1231 57)⟩⟩,⟨⟨(R Z525 u67 67),Z1471,(R Z2642 u123 123),Z4067⟩,⟨(R u65 Z834 65),(R (R Z1715 u2 2) u42 42),Z2849,(R u65 Z834 65)⟩,⟨(R Z1051 u69 69),Z1952,Z3372,(R Z1051 u69 69)⟩,⟨(R Z1292 u58 58),(R Z2328 u125 125),Z3805,(R Z1292 u58 58)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z1372 u123 123),(R u112 Z2416 112),Z3866⟩,⟨(R u6 Z647 6),Z1534,(R (R Z2721 u54 54) u61 61),(R (R Z4118 u42 42) u106 106)⟩,⟨Z916,(R Z1794 u67 67),(R u121 Z2932 121),Z916⟩,⟨(R u7 Z1130 7),(R u112 Z2039 112),Z3510,(R u7 Z1130 7)⟩⟩,⟨⟨(R u65 Z403 65),(R u32 Z1392 32),(R u57 (R u50 Z2490 50) 57),Z4017⟩,⟨(R u7 Z701 7),Z1572,(R (R Z2805 u114 114) u126 126),Z4166⟩,⟨Z952,(R Z1849 u108 108),(R (R u62 (R (R (R Z3180 u54 54) u58 58) u61 61) 62) u64 64),Z952⟩,⟨(R u32 Z1178 32),Z2170,Z3614,(R u32 Z1178 32)⟩⟩,⟨⟨Z501,(R Z1426 u96 96),(R (R (R (R u50 Z2567 50) u52 52) u54 54) u58 58),Z4048⟩,⟨(R u112 Z772 112),(R u1 Z1647 1),Z2833,(R u112 Z772 112)⟩,⟨Z1004,(R u6 Z1918 6),Z3317,Z1004⟩,⟨(R u121 Z1246 121),(R u44 Z2243 44),Z3756,(R u121 Z1246 121)⟩⟩,⟨⟨Z554,(R Z1479 u125 125),Z2678,Z4073⟩,⟨(R u50 Z854 50),(R (R (R Z1744 u66 66) u106 106) u114 114),Z2855,(R u50 Z854 50)⟩,⟨(R u6 Z1074 6),(R u7 Z1967 7),Z3378,(R u6 Z1074 6)⟩,⟨Z1308,(R (R Z2351 u42 42) u48 48),Z3826,Z1308⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u32 Z1376 32),Z2422,Z3875⟩,⟨(R u70 Z664 70),(R u32 Z1538 32),Z2745,Z4126⟩,⟨Z926,Z1800,(R u121 Z2943 121),Z926⟩,⟨(R u71 Z1146 71),Z2049,Z3550,(R u71 Z1146 71)⟩⟩,⟨⟨(R u65 Z411 65),Z1403,(R u57 Z2499 57),Z4029⟩,⟨(R u71 Z717 71),Z1578,Z2811,(R u71 Z717 71)⟩,⟨Z980,Z1869,Z3231,Z980⟩,⟨Z1202,(R Z2196 u59 59),Z3620,Z1202⟩⟩,⟨⟨Z507,(R Z1450 u61 61),(R (R Z2618 u52 52) u59 59),Z4053⟩,⟨(R u1 Z800 1),(R u65 Z1676 65),Z2838,(R u1 Z800 1)⟩,⟨Z1034,(R u70 Z1938 70),Z3321,Z1034⟩,⟨(R u121 Z1255 121),Z2313,Z3778,(R u121 Z1255 121)⟩⟩,⟨⟨(R Z576 u108 108),(R u62 (R u32 Z1485 32) 62),Z2682,Z4080⟩,⟨Z872,Z1760,(R (R (R Z2880 u52 52) u54 54) u64 64),Z872⟩,⟨(R u70 Z1093 70),(R u7 Z1976 7),Z3385,(R u70 Z1093 70)⟩,⟨Z1319,Z2394,Z3830,Z1319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z1345 u59 59),(R u112 Z2409 112),Z3854⟩,⟨(R Z601 u5 5),(R u62 Z1499 62),Z2693,Z4089⟩,⟨(R (R Z895 u66 66) u114 114),Z1775,(R u128 Z2902 128),(R (R Z895 u66 66) u114 114)⟩,⟨Z1105,(R u71 Z2000 71),Z3470,Z1105⟩⟩,⟨⟨(R u71 Z312 71),(R u32 Z1382 32),(R u128 (R u112 Z2469 112) 128),Z3881⟩,⟨(R u70 Z676 70),(R u32 Z1544 32),(R Z2752 u125 125),Z4155⟩,⟨Z935,Z1831,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z935⟩,⟨(R u71 Z1155 71),(R u57 Z2076 57),Z3572,(R u71 Z1155 71)⟩⟩,⟨⟨Z459,Z1411,(R u121 Z2531 121),(R (R Z4037 u42 42) u106 106)⟩,⟨(R u71 Z729 71),(R Z1584 u96 96),Z2817,(R u71 Z729 71)⟩,⟨Z991,Z1886,(R u128 Z3246 128),Z991⟩,⟨(R u57 Z1220 57),(R (R Z2217 u108 108) u123 123),Z3670,(R u57 Z1220 57)⟩⟩,⟨⟨(R Z521 u67 67),Z1462,Z2630,Z4062⟩,⟨(R u65 Z828 65),Z1687,Z2845,(R u65 Z828 65)⟩,⟨Z1043,(R u70 Z1949 70),Z3335,Z1043⟩,⟨Z1269,(R Z2325 u125 125),Z3789,Z1269⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1365,(R u112 Z2413 112),Z3861⟩,⟨(R Z627 u69 69),(R (R Z1530 u96 96) u126 126),(R Z2697 u114 114),(R (R Z4113 u42 42) u106 106)⟩,⟨Z905,Z1784,(R u57 Z2927 57),Z905⟩,⟨(R u7 Z1124 7),Z2005,Z3500,(R u7 Z1124 7)⟩⟩,⟨⟨(R u1 Z379 1),(R u32 Z1387 32),(R u128 (R u112 Z2481 112) 128),Z3886⟩,⟨(R u7 Z691 7),Z1552,(R (R Z2801 u114 114) u126 126),Z4161⟩,⟨(R Z945 u67 67),Z1844,(R u128 Z3096 128),(R Z945 u67 67)⟩,⟨(R u32 Z1172 32),(R u121 Z2107 121),Z3591,(R u32 Z1172 32)⟩⟩,⟨⟨Z474,Z1421,(R (R (R (R u50 Z2563 50) u52 52) u54 54) u58 58),Z4044⟩,⟨Z739,(R (R u32 Z1612 32) u64 64),Z2823,Z739⟩,⟨Z1001,(R Z1900 u69 69),(R u128 (R u112 Z3298 112) 128),Z1001⟩,⟨(R u57 Z1232 57),(R Z2222 u123 123),Z3719,(R u57 Z1232 57)⟩⟩,⟨⟨(R Z526 u67 67),(R Z1476 u125 125),(R Z2644 u123 123),Z4068⟩,⟨(R u65 Z837 65),Z1720,Z2850,(R u65 Z837 65)⟩,⟨(R Z1053 u69 69),Z1958,Z3373,(R Z1053 u69 69)⟩,⟨(R Z1294 u58 58),Z2329,Z3806,(R Z1294 u58 58)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z1373 u123 123),(R u112 Z2418 112),Z3868⟩,⟨(R u6 Z648 6),(R u32 Z1535 32),(R (R Z2722 u54 54) u61 61),(R (R Z4119 u42 42) u106 106)⟩,⟨(R Z919 u3 3),(R Z1795 u67 67),(R u121 Z2933 121),(R Z919 u3 3)⟩,⟨(R u71 Z1139 71),(R u112 Z2042 112),Z3512,(R u71 Z1139 71)⟩⟩,⟨⟨(R u65 Z405 65),(R u32 Z1393 32),(R u57 (R u50 Z2493 50) 57),(R (R Z4021 u42 42) u106 106)⟩,⟨(R u7 Z704 7),Z1573,Z2806,(R u7 Z704 7)⟩,⟨Z953,(R Z1850 u108 108),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),Z953⟩,⟨(R u32 Z1181 32),(R u44 Z2172 44),Z3615,(R u32 Z1181 32)⟩⟩,⟨⟨Z503,(R Z1427 u96 96),Z2594,Z4049⟩,⟨(R u112 Z778 112),(R u65 Z1670 65),Z2835,(R u112 Z778 112)⟩,⟨Z1019,(R u6 Z1920 6),Z3318,Z1019⟩,⟨(R u121 Z1249 121),Z2276,Z3757,(R u121 Z1249 121)⟩⟩,⟨⟨Z561,(R Z1480 u125 125),Z2679,Z4074⟩,⟨(R u50 Z858 50),(R (R (R Z1745 u66 66) u106 106) u114 114),Z2856,(R u50 Z858 50)⟩,⟨(R u70 Z1086 70),(R u7 Z1968 7),Z3380,(R u70 Z1086 70)⟩,⟨Z1316,(R u112 Z2357 112),Z3827,Z1316⟩⟩⟩,⟨⟨⟨(R u7 Z295 7),Z1377,Z2424,Z3876⟩,⟨(R u70 Z667 70),(R u32 Z1539 32),(R Z2747 u125 125),Z4127⟩,⟨Z928,(R u44 Z1804 44),(R u121 Z2944 121),Z928⟩,⟨(R u71 Z1148 71),(R u112 Z2051 112),Z3563,(R u71 Z1148 71)⟩⟩,⟨⟨(R u65 Z412 65),Z1404,(R u57 Z2502 57),Z4031⟩,⟨(R u71 Z720 71),Z1579,Z2812,(R u71 Z720 71)⟩,⟨Z985,(R Z1874 u5 5),(R (R (R Z3232 u59 59) u61 61) u64 64),Z985⟩,⟨(R (R Z1213 u72 72) u96 96),Z2207,Z3633,(R (R Z1213 u72 72) u96 96)⟩⟩,⟨⟨Z510,(R Z1451 u61 61),Z2623,Z4057⟩,⟨(R u1 Z806 1),(R u65 Z1679 65),Z2839,(R u1 Z806 1)⟩,⟨Z1035,(R u70 Z1940 70),Z3325,Z1035⟩,⟨(R u121 Z1257 121),Z2315,Z3780,(R u121 Z1257 121)⟩⟩,⟨⟨(R Z577 u108 108),(R u62 Z1488 62),Z2683,Z4084⟩,⟨Z873,Z1763,(R (R (R Z2881 u52 52) u54 54) u64 64),Z873⟩,⟨(R u70 Z1095 70),(R u7 Z1978 7),Z3386,(R u70 Z1095 70)⟩,⟨Z1320,Z2396,Z3833,Z1320⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
