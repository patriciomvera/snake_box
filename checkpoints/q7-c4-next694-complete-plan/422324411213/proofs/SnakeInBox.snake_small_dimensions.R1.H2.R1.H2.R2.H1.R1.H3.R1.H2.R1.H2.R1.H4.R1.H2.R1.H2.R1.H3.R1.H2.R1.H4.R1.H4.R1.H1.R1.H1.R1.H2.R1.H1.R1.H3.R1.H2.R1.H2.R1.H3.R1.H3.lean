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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 139650460008506) (lf 286725) (lf 286725)) (lf 102816082665643) (lf 7449731147) (lf 3260687)) (node (lf 927837191354318982) (lf 1482805) (lf 8120868889) (lf 3391835)) (node (lf 828750302635262088) (lf 105016045559963) (lf 811075) (lf 688133)) (node (lf 3422871587) (lf 14161600707) (lf 140203773452463) (lf 14630920282))) (node (node (node (lf 1089541) (lf 119861129461846) (lf 1089541) (lf 1089541)) (lf 846773498580123812) (lf 132505178579145) (lf 3227943)) (node (lf 10403094675) (lf 9002857884217955877012) (lf 120410684874907) (lf 3211631)) (node (lf 981871590655615122) (lf 4094124061) (lf 1612345298024710182) (lf 139271)) (node (lf 10773132748219717271556) (lf 56630687899719) (lf 2007219) (lf 117657945423896))) (node (node (node (lf 1368199) (lf 16644915320) (lf 1368199) (lf 1368199)) (lf 16040452263) (lf 14698569923) (lf 3359031)) (node (lf 810733704834072708) (lf 31339772813337) (lf 69825364451415) (lf 3539321)) (node (lf 14832607389) (lf 8523341855) (lf 136905372803273) (lf 1106004)) (node (lf 88858040197222780681601030) (lf 8486466157489704943750) (lf 210015244632158) (lf 16107503656))) (node (node (lf 1679533) (lf 3557187603) (lf 12617996332616565440534) (lf 3457347)) (node (lf 118209782145171) (lf 101717107974297) (lf 122610245099727) (lf 1089543)) (node (lf 10671579287) (lf 1144019321196232862) (lf 69826438291535) (lf 10201735192)) (node (lf 31338833174565) (lf 129206509478091) (lf 3350935) (lf 12214501430)))) (node (node (node (node (lf 548899) (lf 126457259802696) (lf 548899) (lf 548899)) (lf 129205167038635) (lf 14966989007) (lf 3277077)) (node (lf 1187977) (lf 29140480991253) (lf 1794139) (lf 3318163)) (node (lf 10404224882845128286226) (lf 105015911211163) (lf 15772475619) (lf 14630469637)) (node (lf 11476967587) (lf 1613893) (lf 9372026984762097385646) (lf 1966097))) (node (node (node (lf 565253) (lf 136353804124246) (lf 565253) (lf 565253)) (lf 7449485359) (lf 5839167571) (lf 3260715)) (node (lf 7748434236364146507923) (lf 11437260579666835947542) (lf 990912328639266970) (lf 3482023)) (node (lf 2214830101) (lf 4094074909) (lf 131407143297191) (lf 10201653272)) (node (lf 6641602578041397330052) (lf 113812943986883) (lf 134155586912434) (lf 16107372568))) (node (node (node (lf 6198790635083801870468) (lf 139654620758136) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288719401) (lf 5704933445) (lf 3522871)) (node (lf 47830836387863) (lf 8120639543) (lf 69825364418639) (lf 3391869)) (node (lf 4228128799) (lf 69823216672815) (lf 1117024664621465800) (lf 14630838362)) (node (lf 100617059377319) (lf 114912455614601) (lf 17114587327) (lf 102266661453876))) (node (node (lf 647185) (lf 3959840803) (lf 122060220809414) (lf 3162443)) (node (lf 7896026205551489900678) (lf 136901614297241) (lf 140202699612319) (lf 1187973)) (node (lf 14966579351) (lf 1441185969645944864) (lf 132507192090831) (lf 12080783412)) (node (lf 10920724719606218129416) (lf 129206509461699) (lf 3547567) (lf 15704965174)))) (node (node (node (node (lf 1597573) (lf 139651399532616) (lf 1597573) (lf 1597573)) (lf 129205167022243) (lf 14966972615) (lf 3162395)) (node (lf 1204243) (lf 11363464594523139899412) (lf 12765561280206010400794) (lf 3391845)) (node (lf 102814874558611) (lf 846779546229620890) (lf 15772442787) (lf 1916933)) (node (lf 15235080355) (lf 112713432342723) (lf 132506789224625) (lf 17046683665))) (node (node (node (lf 1613957) (lf 16107913306) (lf 1613957) (lf 1613957)) (lf 7449468967) (lf 6107619411) (lf 3244337)) (node (lf 46731190542357) (lf 105015642742935) (lf 51133398294557) (lf 3473779)) (node (lf 6241624093) (lf 103915929829532) (lf 1071984270166769830) (lf 12080701492)) (node (lf 810742502202318980) (lf 127007486189767) (lf 25233924152) (lf 100066832859176))) (node (node (lf 147336437301252) (lf 132503030833321) (lf 6241820741) (lf 3350935)) (node (lf 87421443301523) (lf 8120639541) (lf 14967070927) (lf 3539325)) (node (lf 6375596059) (lf 140200551866551) (lf 131407411765419) (lf 1917063)) (node (lf 127005338427555) (lf 936859236700815496) (lf 2089201) (lf 119858847760436))) (node (node (lf 1433745) (lf 12550840499) (lf 999917328870719638) (lf 3424597)) (node (lf 2214797333) (lf 136901614182553) (lf 1827025) (lf 11275378728)) (node (lf 2214830105) (lf 4765294659) (lf 132507192058031) (lf 12483436602)) (node (lf 128105521160357) (lf 1053955576194228418) (lf 3195149) (lf 109963645616186)))) (node (node (node (node (lf 1335443) (lf 1917012) (lf 1335443) (lf 1335443)) (lf 11611234469) (lf 14027448521) (lf 3522845)) (node (lf 5570207763) (lf 6936804533563976614036) (lf 121510733439131) (lf 3408231)) (node (lf 120407194820755) (lf 4094124061) (lf 1892455) (lf 16643981317)) (node (lf 29139809902627) (lf 112163609419908) (lf 679987) (lf 100065759117336))) (node (node (node (lf 319495) (lf 16108011622) (lf 319495) (lf 319495)) (lf 11745452199) (lf 6107586579) (lf 3375413)) (node (lf 83418980732527781374738436) (lf 855785096552431766) (lf 14832853197) (lf 3424633)) (node (lf 12684861595) (lf 8523341883) (lf 132506789404841) (lf 12483354682)) (node (lf 56628003282983) (lf 127008023109831) (lf 761917) (lf 117659019165736))) (node (node (lf 1286277) (lf 1466419) (lf 12544200348022960848916) (lf 3522881)) (node (lf 118208171548823) (lf 8120639529) (lf 17114587351) (lf 3441023)) (node (lf 86441664369572614550798358) (lf 140200551833759) (lf 130857655943338) (lf 16644104312)) (node (lf 8486285992611741450374) (lf 1663051) (lf 3187075) (lf 136351522422836))) (node (node (lf 1695879) (lf 12282388643) (lf 8120885321) (lf 3178841)) (node (lf 84122774184073) (lf 11584834534455804051498) (lf 1712289) (lf 12482723845)) (node (lf 725166411895472272) (lf 13624713411) (lf 131407411994799) (lf 1187924)) (node (lf 8560118009301034123400) (lf 14832738501) (lf 3326221) (lf 126456320278586))))) (node (node (node (node (node (lf 286727) (lf 13422461000) (lf 286727) (lf 286727)) (lf 129204361732267) (lf 6375989319) (lf 3293455)) (node (lf 139273) (lf 33538930286643) (lf 8120770585) (lf 3277149)) (node (lf 1269787) (lf 103916399648923) (lf 811043) (lf 1089620)) (node (lf 3422904355) (lf 15235342531) (lf 9372026984762366017742) (lf 15435874321))) (node (node (node (lf 73733) (lf 126458199326806) (lf 73733) (lf 73733)) (lf 1433647) (lf 16174948557) (lf 3424553)) (node (lf 10403111059) (lf 9002857885867424645268) (lf 999920078253867210) (lf 3285391)) (node (lf 1286173) (lf 4094074909) (lf 128108608643271) (lf 1105937)) (node (lf 95119098552483) (lf 56630687883331) (lf 1859795) (lf 119856968712216))) (node (node (node (lf 1630343) (lf 17047568510) (lf 1630343) (lf 1630343)) (lf 16040583343) (lf 14698569875) (lf 3408183)) (node (lf 810733705035423876) (lf 66524279136309) (lf 52232909938719) (lf 3187075)) (node (lf 1302559) (lf 69823216705591) (lf 136905372803241) (lf 14362001415)) (node (lf 96218610196643) (lf 1646665) (lf 210015244632126) (lf 136350717116456))) (node (node (lf 918828892453732484) (lf 3959873587) (lf 122609976631447) (lf 3195205)) (node (lf 118209782210711) (lf 136901614297269) (lf 140202699612375) (lf 1106053)) (node (lf 12819095707) (lf 1144019320927797406) (lf 69826438291503) (lf 11274616849)) (node (lf 26940786663433) (lf 120410282221763) (lf 3416479) (lf 117659958689846)))) (node (node (node (node (lf 9518817198302440767492) (lf 15705112648) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102816082649251) (lf 13893198023) (lf 3227927)) (node (lf 1319057) (lf 11363464596172608782372) (lf 51133398278171) (lf 3342687)) (node (lf 10404368998033204142098) (lf 102816351084699) (lf 15504007363) (lf 14630821978)) (node (lf 15235063971) (lf 5704818755) (lf 16175194345) (lf 1966225))) (node (node (node (lf 1122437) (lf 139652339056726) (lf 1122437) (lf 1122437)) (lf 4228243499) (lf 6107603027) (lf 3309867)) (node (lf 1220629) (lf 11437260579666835849238) (lf 999919527894007962) (lf 3359091)) (node (lf 6241394717) (lf 103916399665325) (lf 1071984270166999238) (lf 11274616839)) (node (lf 774711505958748292) (lf 118210990497987) (lf 16712114357) (lf 136349643374616))) (node (node (lf 7379382255801213173892) (lf 1369121227842846736) (lf 5704933397) (lf 3359035)) (node (lf 47832447000599) (lf 66524279136297) (lf 69825364418591) (lf 3416479)) (node (lf 6375612447) (lf 69823216672799) (lf 1117024664621465768) (lf 15435874311)) (node (lf 127005338443943) (lf 128106595147913) (lf 140203773386943) (lf 109963242962996))) (node (node (lf 385055) (lf 3959840787) (lf 122060220809366) (lf 3195211)) (node (lf 7896026205551422750854) (lf 101716973658265) (lf 140202699579599) (lf 10200743941)) (node (lf 14966841503) (lf 1441185969377509408) (lf 132507192090799) (lf 12214255633)) (node (lf 92919941079177) (lf 129207314800843) (lf 3383707) (lf 16107618358)))) (node (node (node (node (lf 1204359) (lf 14362001492) (lf 1204359) (lf 1204359)) (lf 837765199746654370) (lf 16040714439) (lf 3195163)) (node (lf 1543675923) (lf 11363464596172608667668) (lf 12765570287405265141786) (lf 3424613)) (node (lf 120407060603027) (lf 855786745484361882) (lf 811045) (lf 1917061)) (node (lf 15235113123) (lf 918844288368394372) (lf 1085498367650955440) (lf 17046839422))) (node (node (node (lf 1105927) (lf 136354072559706) (lf 1105927) (lf 1105927)) (lf 7449600047) (lf 5839151171) (lf 3309873)) (node (lf 46732801155093) (lf 855785096552530086) (lf 6241869853) (lf 3252619)) (node (lf 85837127663781805736280084) (lf 1564735) (lf 1071983720075411622) (lf 12214255623)) (node (lf 1368103) (lf 127008023060679) (lf 16712114409) (lf 102265856147496))) (node (node (lf 1286289) (lf 797232803100295312) (lf 6241820693) (lf 3375425)) (node (lf 100615582834835) (lf 66524279119913) (lf 17114587355) (lf 3359103)) (node (lf 4228112407) (lf 140200551866543) (lf 129207851638955) (lf 1966087)) (node (lf 127005875298467) (lf 1044945627757707400) (lf 2040049) (lf 126455917625396))) (node (node (lf 1695889) (lf 12148170915) (lf 5839167561) (lf 3359063)) (node (lf 3825410069) (lf 1116994424628740264) (lf 14966988961) (lf 12080021509)) (node (lf 10625473221738958618640) (lf 5033746499) (lf 140203907735727) (lf 13422362641)) (node (lf 128104447385737) (lf 13758980293) (lf 3244301) (lf 12482936890)))) (node (node (node (node (lf 1597587) (lf 1966164) (lf 1597587) (lf 1597587)) (lf 12684992683) (lf 132505178595529) (lf 3522847)) (node (lf 3422773267) (lf 9002857885867424759972) (lf 121510733373595) (lf 3424615)) (node (lf 120409073901723) (lf 499771) (lf 61029808365607) (lf 16644087928)) (node (lf 2751766563) (lf 1630279) (lf 203416228479026) (lf 102264782405656))) (node (node (node (lf 581639) (lf 136354877866086) (lf 581639) (lf 581639)) (lf 12819226795) (lf 14698602707) (lf 3391797)) (node (lf 99516071190675) (lf 855784546461073558) (lf 14832853149) (lf 3449251)) (node (lf 14832345243) (lf 4228309039) (lf 136904835915977) (lf 13422362631)) (node (lf 56628540153895) (lf 7896134315035445444742) (lf 25502122044) (lf 119858042454056))) (node (node (lf 1417349) (lf 3691421747) (lf 1761367) (lf 3547567)) (node (lf 118209782161559) (lf 8120639513) (lf 14967038111) (lf 3473791)) (node (lf 10805829787) (lf 860289795624386718) (lf 129207784521898) (lf 17046683655)) (node (lf 8486322024707362447494) (lf 181424653688898) (lf 3195139) (lf 139650057355316))) (node (node (lf 1433759) (lf 12282388627) (lf 8120885273) (lf 3227993)) (node (lf 720660063086346376) (lf 11584834534455804051482) (lf 122060556337312) (lf 12483338298)) (node (lf 2617548835) (lf 14161584323) (lf 140203773485263) (lf 14362001425)) (node (lf 8560118009301034107016) (lf 990906280989769924) (lf 3162383) (lf 15704997946))))) (node (node (node (node (node (lf 286739) (lf 117661166649416) (lf 286739) (lf 286739)) (lf 102815948431523) (lf 7449731143) (lf 3326223)) (node (lf 270353) (lf 31339638579237) (lf 1549285556453179416) (lf 3211615)) (node (lf 50031738724379) (lf 103916399583387) (lf 6913024067) (lf 14362001413)) (node (lf 6644129827) (lf 14161633475) (lf 9372026984762366017710) (lf 15436226662))) (node (node (node (lf 172037) (lf 15705227350) (lf 172037) (lf 172037)) (lf 3288719403) (lf 16174948553) (lf 3457321)) (node (lf 12013723795) (lf 1499191) (lf 999920078253867162) (lf 3309935)) (node (lf 2214830107) (lf 499765) (lf 131407277777095) (lf 1187975)) (node (lf 99517145063587) (lf 56630687948871) (lf 1859763) (lf 126454038577176))) (node (node (node (lf 79791760533807327459983364) (lf 16644964472) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8781505959783715651750) (lf 981902380672499858) (lf 3424567)) (node (lf 1237015) (lf 3825655849) (lf 69825364451407) (lf 3219847)) (node (lf 2214846491) (lf 69823216705583) (lf 132506789159081) (lf 14362402902)) (node (lf 100616656707747) (lf 128106595147973) (lf 210015244501054) (lf 139649252048936))) (node (node (lf 253969) (lf 3691405347) (lf 118211661586583) (lf 3211591)) (node (lf 6715326495144419672198) (lf 101717107875993) (lf 122610245099679) (lf 139269)) (node (lf 14966579355) (lf 1441185969646010416) (lf 1648378493358686254) (lf 11275477032)) (node (lf 10920724715757726105608) (lf 129206375243971) (lf 3449251) (lf 119858981978166)))) (node (node (node (node (lf 1204357) (lf 16107765832) (lf 1204357) (lf 1204357)) (lf 129204361715875) (lf 14966972619) (lf 3424537)) (node (lf 1450129) (lf 11363464596172608782356) (lf 12765570287955625001034) (lf 3514795)) (node (lf 102815008792731) (lf 855787295844221098) (lf 15504007331) (lf 15435874309)) (node (lf 11476983971) (lf 5704851525) (lf 16175145169) (lf 16643981329))) (node (node (node (lf 1220741) (lf 126458467762266) (lf 1220741) (lf 1220741)) (lf 7449468971) (lf 5704933443) (lf 3178801)) (node (lf 29138736029715) (lf 11437260579116744491030) (lf 1810525) (lf 3391859)) (node (lf 4093878293) (lf 103916399665309) (lf 1071984270166999206) (lf 11275395112)) (node (lf 810740302977712260) (lf 127007083520195) (lf 16645005492) (lf 139648178307096))) (node (node (lf 7379454313395251101828) (lf 132503030849709) (lf 51132995624981) (lf 3391803)) (node (lf 47832447049751) (lf 3825639465) (lf 12913148743045081579550) (lf 3441021)) (node (lf 2080595991) (lf 105015911309487) (lf 1080992019110232232) (lf 15436144742)) (node (lf 127005875314855) (lf 128107132035269) (lf 140203706269886) (lf 12080283700))) (node (node (lf 9961593105864873607174) (lf 92484965266054652776169490) (lf 118211594469526) (lf 3342667)) (node (lf 1253401) (lf 136901614280873) (lf 9371950412022486253726) (lf 10201636888)) (node (lf 1318945) (lf 1441184869865881632) (lf 140203907735783) (lf 12215001142)) (node (lf 101716168335497) (lf 129207314768067) (lf 3211529) (lf 136351656640566)))) (node (node (node (node (lf 1335431) (lf 14630469716) (lf 1335431) (lf 1335431)) (lf 1053937981860438178) (lf 16040845519) (lf 3244315)) (node (lf 1812111379) (lf 103916265447573) (lf 122610379350171) (lf 3457381)) (node (lf 120409073885339) (lf 1548349) (lf 565285) (lf 1966085)) (node (lf 8338730055520019054755) (lf 109964384813188) (lf 811091) (lf 92369177608216))) (node (node (node (lf 73735) (lf 139652607492186) (lf 73735) (lf 73735)) (lf 11879702695) (lf 5839151123) (lf 3162419)) (node (lf 46732801187861) (lf 855785096552530070) (lf 6241820701) (lf 3375481)) (node (lf 10805813403) (lf 4228341815) (lf 136905372803303) (lf 12214919222)) (node (lf 56627600613411) (lf 118211393151171) (lf 16712016057) (lf 109962437656616))) (node (node (lf 1417361) (lf 1080961229026328720) (lf 5704818709) (lf 3408193)) (node (lf 118207768879251) (lf 66524279119897) (lf 14967070879) (lf 3383707)) (node (lf 6375596055) (lf 140200551866527) (lf 130857656139978) (lf 1966215)) (node (lf 127005875364007) (lf 1044949476249747592) (lf 17047683312) (lf 15704948788))) (node (node (lf 1302663) (lf 12148170899) (lf 8120885333) (lf 3424599)) (node (lf 84626873552489231146975240) (lf 1116994424628641944) (lf 1826977) (lf 12080685108)) (node (lf 10805829785) (lf 97322144410151951708749891) (lf 140203773485287) (lf 13422960712)) (node (lf 6789194545579406164104) (lf 14832738507) (lf 3260685) (lf 117660227125306)))) (node (node (node (node (lf 1597603) (lf 16643981396) (lf 1597603) (lf 1597603)) (lf 11879686309) (lf 16174948559) (lf 3277089)) (node (lf 5570256915) (lf 9002857885867424759956) (lf 122610245066907) (lf 3457383)) (node (lf 120409073868947) (lf 33539064504349) (lf 1612349146651181126) (lf 17046683653)) (node (lf 3557072931) (lf 56629748359235) (lf 2007267) (lf 109961363914776))) (node (node (node (lf 1122439) (lf 139653412798566) (lf 1122439) (lf 1122439)) (lf 16040452267) (lf 14430134467) (lf 3424565)) (node (lf 99516339658901) (lf 1515577) (lf 121510666272924) (lf 3473785)) (node (lf 10805813397) (lf 8523341879) (lf 136904835915945) (lf 13422878792)) (node (lf 56628540137507) (lf 8486430125394151096454) (lf 2089087) (lf 126455112319016))) (node (node (lf 1417373) (lf 3959857203) (lf 6376054807) (lf 3391811)) (node (lf 100615985488019) (lf 66524279021593) (lf 17114587343) (lf 3539327)) (node (lf 10805829783) (lf 1144019321196298414) (lf 1071985919098699946) (lf 17046757502)) (node (lf 1384489) (lf 181425459019851) (lf 3219847) (lf 102266795671606))) (node (node (lf 1695903) (lf 12550824099) (lf 8120868937) (lf 3342681)) (node (lf 828746454143238280) (lf 11584834534455803985946) (lf 1859683) (lf 13422362629)) (node (lf 2885984291) (lf 15235326147) (lf 140203773485231) (lf 14362484822)) (node (lf 1400875) (lf 1695823) (lf 3211535) (lf 16107651130))))) (node (node (node (node (node (lf 548883) (lf 119860189937736) (lf 548883) (lf 548883)) (lf 129204227498147) (lf 7449862223) (lf 3227925)) (node (lf 401425) (lf 33538661834773) (lf 1549304248285069336) (lf 3277151)) (node (lf 50031738740763) (lf 105015911276699) (lf 6913024035) (lf 14362386518)) (node (lf 11208532131) (lf 8338874188302428700867) (lf 9372026984762365821102) (lf 1916945))) (node (node (node (lf 303109) (lf 16107880534) (lf 303109) (lf 303109)) (lf 4228259887) (lf 8855378520966094717072) (lf 3244331)) (node (lf 12013756563) (lf 11437260579666835947558) (lf 999920078253801626) (lf 3342703)) (node (lf 6241361947) (lf 499741) (lf 131407277777063) (lf 10200743943)) (node (lf 99517413531813) (lf 98530627489893313900199942) (lf 1728691) (lf 15704719384))) (node (node (node (lf 110512261243017) (lf 17047617662) (lf 110512261243017) (lf 110512261243017)) (lf 1450033) (lf 6241820755) (lf 3473719)) (node (lf 30238650343447) (lf 3825655833) (lf 69825364451359) (lf 3375485)) (node (lf 2214846487) (lf 69823216705567) (lf 136904835670185) (lf 14630469639)) (node (lf 127004935774371) (lf 128107132035271) (lf 17114718399) (lf 100067638165556))) (node (node (lf 385041) (lf 3691405331) (lf 122609976533143) (lf 3227975)) (node (lf 7895918115861830975622) (lf 136901614297257) (lf 140202699612367) (lf 1089553)) (node (lf 12819095703) (lf 1441185969646010400) (lf 132507192090855) (lf 12080021521)) (node (lf 10920724719606218145800) (lf 129207314784459) (lf 3482023) (lf 126456051843126)))) (node (node (node (node (lf 1335429) (lf 136352864600136) (lf 1335429) (lf 1335429)) (lf 129205167055019) (lf 16040714443) (lf 3490073)) (node (lf 1712273) (lf 11363446580124630417428) (lf 12765570287955625000986) (lf 3375461)) (node (lf 120407194837147) (lf 855787295844221082) (lf 15772442819) (lf 15436128358)) (node (lf 12013854883) (lf 11953868501719538221060) (lf 16175145137) (lf 16644186232))) (node (node (node (lf 1351813) (lf 15705260122) (lf 1351813) (lf 1351813)) (lf 4228243495) (lf 5704933395) (lf 3211569)) (node (lf 46732801122323) (lf 105015777091751) (lf 6241869909) (lf 3424627)) (node (lf 6241361941) (lf 103916332482716) (lf 1044962122311188646) (lf 12080021511)) (node (lf 810742502000967812) (lf 118211393167559) (lf 2039929) (lf 98967321215016))) (node (node (lf 237585) (lf 132503030849705) (lf 46734814781461) (lf 3440955)) (node (lf 84023517438318590189256710) (lf 3825639449) (lf 14967070935) (lf 3473789)) (node (lf 4228112411) (lf 105015911309471) (lf 1117020816129196200) (lf 1916935)) (node (lf 100617059360931) (lf 128106595131529) (lf 2089209) (lf 117659824472116))) (node (node (lf 1302673) (lf 12282405043) (lf 122060220711062) (lf 3391829)) (node (lf 2214797335) (lf 136901614280857) (lf 1827037) (lf 11274616837)) (node (lf 2214846489) (lf 1597507) (lf 132507192058063) (lf 12482723857)) (node (lf 128105521160359) (lf 981897982156300482) (lf 3178765) (lf 139650191573046)))) (node (node (node (node (lf 1597575) (lf 15435874388) (lf 1597575) (lf 1597575)) (lf 11879686315) (lf 8781650092566125297862) (lf 3277083)) (node (lf 3422724115) (lf 134702322458773) (lf 121510733439179) (lf 3359079)) (node (lf 102815008776339) (lf 4094124085) (lf 195719646969892) (lf 1966213)) (node (lf 1351717) (lf 112163408068740) (lf 811059) (lf 98966247473176))) (node (node (node (lf 188423) (lf 15705358438) (lf 188423) (lf 188423)) (lf 12819243183) (lf 6107586627) (lf 3227955)) (node (lf 83417800140907063963435012) (lf 828762948696850582) (lf 1567303803656110108) (lf 3408249)) (node (lf 10537361557) (lf 4228341791) (lf 132506789404873) (lf 12482723847)) (node (lf 30239724216359) (lf 127008023044291) (lf 136905574121656) (lf 11274977320))) (node (node (lf 1679505) (lf 1080961228892078224) (lf 51132995510293) (lf 3440961)) (node (lf 100615985504407) (lf 3825541145) (lf 14967038159) (lf 3408255)) (node (lf 6375858207) (lf 140200551833775) (lf 130857656139946) (lf 16643981319)) (node (lf 6715398561535624495238) (lf 1044949476249731208) (lf 3162371) (lf 16107601972))) (node (node (lf 1433735) (lf 12550856883) (lf 5839167513) (lf 3490135)) (node (lf 88520954929301) (lf 1531963) (lf 1810593) (lf 12214902838)) (node (lf 10805813401) (lf 13356277955) (lf 131407411994831) (lf 688145)) (node (lf 8560118005452542083208) (lf 14027432133) (lf 3293453) (lf 119859250413626)))) (node (node (node (node (lf 873787397950718084) (lf 17046683732) (lf 873787397950718084) (lf 873787397950718084)) (lf 12684992677) (lf 14027432137) (lf 3227941)) (node (lf 10134659219) (lf 9002839869819446395028) (lf 122610245001371) (lf 3506535)) (node (lf 837756402579759250) (lf 4094124085) (lf 1612349146651181094) (lf 17046741118)) (node (lf 3557105701) (lf 56630151028807) (lf 2007251) (lf 10201235480))) (node (node (node (lf 1237127) (lf 1966314) (lf 1237127) (lf 1237127)) (lf 12819226791) (lf 14430134419) (lf 3473717)) (node (lf 702645114753925252) (lf 3825655861) (lf 1826911) (lf 3506553)) (node (lf 12684861589) (lf 8523341871) (lf 128108608430249) (lf 688135)) (node (lf 56628540203047) (lf 8486466157489772093574) (lf 69826438225983) (lf 15704850472))) (node (node (lf 1679517) (lf 3557187619) (lf 52232641372183) (lf 3424579)) (node (lf 118208171532435) (lf 101717107974313) (lf 17114587295) (lf 1105925)) (node (lf 12819112095) (lf 1144019321196298398) (lf 1957999) (lf 10200743953)) (node (lf 26940786663461) (lf 120410416455883) (lf 3227907) (lf 109963377180726))) (node (node (lf 1695919) (lf 12550824083) (lf 5704851481) (lf 3359067)) (node (lf 828750302635278472) (lf 11584825526706189451290) (lf 843875) (lf 13422862408)) (node (lf 2886000675) (lf 13624729795) (lf 140203773452495) (lf 14630469649)) (node (lf 163830319898658) (lf 5302214727) (lf 3244303) (lf 136351925076026))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x212e16482d10f8d 0x14ba426c2d90f61 0x36c236484f839a 0x214e0e3852e90a3) (w 0x21561be83790aa9 0x1b242bc5e50d99 0x1b142fe48598bfa 0x216e005806d0bb6)) (q (w 0x170a42ec3b308d1 0x1694427485f8686 0xfac27384a2909f 0x218e36a864090c3) (w 0x1442eb86c30bdd 0x219e05a88658016 0x21a628783ed0ab5 0x17c22ebc5d70015))) (q (q (w 0x17f42f8c0510bba 0x21ae28485a88bfb 0x21b62f1863b0519 0x1a52437c0cb0551) (w 0x47425246958bce 0x21ce354869c90e3 0x129243ac6cb0d6d 0x202181c5a70606)) (q (w 0x16ac2d448778486 0x71c29e852e90f3 0x21f6108855c90f7 0x2a43bc41310ed) (w 0x17762ee85db0a02 0x1a5a43fc38d0a2d 0xc7c14548818daa 0x1a8c314488384ba)))) (q (q (q (w 0x168c23646298c2e 0x22161d9853b0a5e 0x221e13782e3056d 0x199a43ac8750c75) (w 0x1aec36c46678d66 0x192a445c6751113 0x1acc310464b8bd6 0x223627f85168c43)) (q (w 0x1ad2447c4e308e1 0x1b5436948819102 0x18fa449c6b51123 0xa3c28b863f8d2a) (w 0xbb42db489589fe 0x1b2c33748978b56 0x9bc16f82b68cdf 0x226e25f846a9133))) (q (q (w 0x11aa44ec4bf0b89 0x1b2c364489f89b6 0x11c2451c6b71143 0xfac25548a5876e) (w 0x179c31248a789c2 0x189618d85ba8bcf 0x22a613782e30569 0x184a449c8930b89)) (q (w 0x101c2e146138d8a 0x151c44b48ab8b8a 0x179435c85b0915b 0x22c635a85b0915f) (w 0x22d636988b38bd6 0x1712308c6c30c21 0x179435c48b7916a 0x1ae61d9846e8bcb))))) (q (q (q (q (w 0x183a444c8890b85 0x1b2c348460f8d1a 0x22e6267846a8d23 0x18ea45dc8b50b81) (w 0x22fe32a88bd8d96 0x14aa460c23f0101 0x13fc29048c38766 0x231e27f851c918b)) (q (w 0x223242bc8570c79 0x145a464c029004e 0x1b4e36985eb0d1e 0x188a465c8570b75) (w 0x15842e046238d76 0x17ac34b88c4919b 0x47418946979162 0x233e464870c9163))) (q (q (w 0xbea45cc43b1171 0x178430248d1863e 0x181634585e180da 0xbbc345c5ab0b6d) (w 0x19ce36a867291a7 0x171233ac6bb0ce9 0x18fc14948d5867a 0x235e44886c68c7f)) (q (w 0x16c246cc5090a55 0x14b246dc5e30d6e 0xcf42e148dd8366 0x1c1423a870091bf) (w 0x238e0e982b691c3 0x18ea472c1b30a65 0xebc237463b91b6 0xada473c4d711b7)))) (q (q (q (w 0x70c0fb48e9838a 0x23ae1d8852a8387 0x75a476c3f9072d 0xedc295852f0ae2) (w 0x74429648ef803a 0x10ec25e48f18ae2 0x23d60e681f891e7 0xe5a052c0a501c9)) (q (w 0x19a247bc37907e6 0x1a2435246698d86 0x23e603685650c06 0xa32453c43b114d) (w 0xc942dd48fb8166 0x175e2ec85d691fb 0xd9a2ecc5ef00a1 0x96c15445ef862e))) (q (q (w 0x17f62fe806c91ff 0x19122edc6c50bb5 0x1482480c2a71112 0xcd415449038376) (w 0x10ce21985d6920b 0x241e171826f0535 0x14ba2f4c5e90cb1 0x74c299465983a6)) (q (w 0x242e17382b69213 0x164a486c443023d 0x11d43be490f8abe 0x244e0cf82929223) (w 0xaf416d80ff0ec1 0x166a48ac08b0112 0x2fa2f5c5eb0d56 0x14c37480db01c2)))))) (q (q (q (q (q (w 0x245e24087608d57 0x1a6a48cc5090aa9 0x247636c891b8d76 0x1b64322c6bb0c89) (w 0x1db413b830e923f 0xe0c1de49218ee2 0x96c14549238b52 0x21f6288887c924b)) (q (w 0x16ec457c8af0d99 0x24a646b85ba924f 0x240a495c271061d 0x1b2447e490389fe) (w 0xb442d845e38bc6 0x24b618f85ba8d93 0x12aa465c8cb0515 0x169c1f688690616))) (q (q (w 0x1aa434e851c8617 0x17fe2ff806c8d3b 0x111600c801d0889 0x2482497c3390b85) (w 0x2486199833d0672 0x12f2498c1c70a59 0xc3a02bc05300ae 0x1c9407280a50146)) (q (w 0xccc2e144bd80de 0x10ec277846a9267 0x11f43bc493580ae 0x24de23483b30eea) (w 0x1de249cc55f0aad 0x11ac06d87610902 0x29e053811e9277 0x1db249ec5530625)))) (q (q (q (w 0x1e2a3b0c76101b6 0x196c324493f8ba2 0x1b3432282a88c93 0x250e31282631283) (w 0x4042a282971245 0x1d9417581f903ea 0x1c9403981b30376 0x1e14046808b0112)) (q (w 0xaac4598640852f 0x12f413882970c83 0x16ec47e83150ed2 0x1db416489430ee2) (w 0xb242358469115e 0x1c403784ad06c6 0x1e2c02b843b09de 0x24d214bc76d127e))) (q (q (w 0x1e4c19e8297018a 0x13bc49b876d127e 0x24ea14bc0570876 0xa5c02b843b09de) (w 0x174c3c540578efa 0x15c25ec78f052f 0x23f415f894080af 0x154c255472584b6)) (q (w 0x1a7634e86da8aa7 0x1a4a306c6bb0c19 0x9dc2d446938d76 0x19c635d86708db7) (w 0x1de23b2c25d0515 0xde41f8476988ea 0x17ee36185fa8ee3 0xfc23c2c4ff106d))))) (q (q (q (q (w 0x1e2e25284a7070a 0x1f72457c16708e1 0x2302459c25d04b6 0x59c23548c18082) (w 0x1ab6356859a9247 0xb141318335054d 0x24de18d87fa926b 0xa7c14d813f017d)) (q (w 0x24ee0b58360827f 0x1a6a49fc34f10ed 0x143432c469b9112 0x222626585c48cb3) (w 0x1ec1ae49418696 0x74c15d435d86be 0x98c1a182fa86bf 0x25160e682b29287))) (q (q (w 0x1e7a4a3c4ff0a3d 0x11a24a4c81308f6 0x10ec235494b8756 0x253e108830c929b) (w 0x3fa4a8c04707ad 0x6341864953808e 0xe6c1ea418f831e 0x28409b80c092ab)) (q (w 0x198e362866292af 0x11ba4acc20f0619 0x2a4adc0c50736 0x11e440945db8bb6) (w 0x14434485f692bb 0x257e097828c8bef 0x25861198231054d 0x15524b1c3290b75)))) (q (q (q (w 0x17ec036496587c2 0x259e10082448bf7 0xa2c31ec6bb0c79 0x25ae023810092d3) (w 0xf524b6c43b08d1 0x15dc2aa496f808e 0x200a4b8c3eb0a12 0xfac2aa495d92ba)) (q (w 0x24ce45a893292e7 0xcc24bac3b90a65 0xc447b497780c2 0x1dc61f9877091ef) (w 0x6a24abc02d12ad 0xbc0d641a9805e 0x6ae01781aa835b 0xe620d7c02f035d))) (q (q (w 0xc41c943998062 0xe5e01883968727 0x6c20ecc04103b1 0x23412a41b1805e) (w 0x30e01680c284ab 0x75a075c03f01d5 0x1040ed41d78082 0x3a601f80e883b7)) (q (w 0x392073c03f01cd 0x10c43b40e5807e 0x12e01e804a90ef 0x5e2024c03d0091) (w 0x23412b41798116 0x236046825284af 0x2fa060c02d0181 0x23c21340bf805a))))))) (q (q (q (q (q (q (w 0x13601e804c84a7 0xef21cac0310729 0x10c1df43bd8086 0xeee02183ba877f) (w 0x2921e0c0430781 0xc447640a5807e 0x2de01280b6884f 0x21ea011c0230089)) (q (w 0xa41c740458a1a 0xe9e01d83a6871f 0x6820e0c0390381 0x9405c41a1804e) (w 0x5ce04281728173 0x33a125c0870495 0x143447840cf806e 0x23b6178895290f7))) (q (q (w 0x24fa1afc27906bd 0x5c47748f18086 0x2e2ef800a91df 0x1422efc5f500a1) (w 0x17e402845f38be6 0x17d6300806c80a3 0x4ca036c60300d9 0x186c0ac41338c32)) (q (w 0x17e631b826c82b3 0xdd2136c63504d9 0x19741ba46018cbe 0xdd633083748c07) (w 0x166a30cc6b10b35 0x1aa41ba459b8d5e 0x186e346867686eb 0x562099c65b0265)))) (q (q (q (w 0x1b5433f41598cb6 0x18de365864c8c6b 0x180a326c6cb0d01 0x1b2c35646038d96) (w 0x180635d86008cb7 0x9b22cdc6bb0b35 0x1b14335426d8d86 0x181e35986068cbb)) (q (w 0x187a305c6b30c15 0x1acc33d461f8d66 0x2e359800a8cbf 0x177a2fcc6b30bf1) (w 0x1a8c2fa45df8d46 0x1b6344806c8beb 0x7a028c65100a1 0x1e400f403f807e))) (q (q (w 0x194636f801e80f3 0x7a019c033003d 0x10400f403d807a 0x10e021801e8083) (w 0x7a03ac075003d 0x1c8c00f407780ee 0x19ae3a4801e8cc3 0x7a33bc739003d)) (q (w 0x1d3400f467b8e5a 0x1a06394801e8cff 0x7a344c731003d 0x1d4400f468d8e7a) (w 0x1aa63ae801e8d47 0x7a356c759003d 0x1d0400f46af8e6a 0x1ace3a2801e8d63))))) (q (q (q (q (w 0x20200fc755003d 0x5404040138026 0x5e00b8080802b 0x8a040c6e30101) (w 0x12a011c083006a 0xac024404b8056 0x136015804c8093 0xca328c0210ca1)) (q (w 0xac01e40338dc2 0x19863738660807b 0x19aa040c6e90101 0x1bec33b466b8e16) (w 0x19ee378867a8cef 0x1a0233fc70f0cfd 0x1bd434446818dda 0x1a3637f868c8d13))) (q (q (w 0x1aa2351c7130d45 0x1c6c35646a98e3e 0x1abe37b86ae8d5b 0x1aca358c7030d61) (w 0x1c5c00f46b38e0e 0x1aee28588ee803f 0xe1a0d4c2190351 0x14ec2db46c387da)) (q (w 0xa7410f81aa8d8b 0x67c44146cb853e 0x6a60c481a88dab 0x1b7e02180410a65) (w 0xad2371c05f023d 0x144400f46e981c2 0x1b543e346fb8a1e 0xb5c16287988e17)))) (q (q (q (w 0x1ec416387948e27 0x22402647138e26 0x16a40c5829a809b 0x142c295471784e6) (w 0x1ca60b480e68e47 0x1552396c50f0b51 0x9cc2d447318b16 0xb414f47358a22)) (q (w 0x240c3f74739805e 0x171239ec7c5107a 0x23543ee47418686 0x1d260b2811e8e8b) (w 0x1d143a6c3390b89 0x1d4620883c08e8b 0x11b2074c16901d1 0x14aa3aac043007e))) (q (q (w 0x10342aa47598a6e 0x1d761088556881b 0x652477c1d10a65 0x11b249fc23d0482) (w 0xf524a9c7550706 0x1562204c4090822 0x98c15349798406 0x1ebc16187b092f7)) (q (w 0xb2c16987c692fb 0x1eba4bec5b112fa 0x21623d7c2d905a2 0x13fc40b46138c26) (w 0x260632d86d692ff 0x182c2ff49838e82 0x184e30981088c17 0x19aa4c2c25d0cb5)))))) (q (q (q (q (q (w 0x1e0400b8013002a 0x261e30385f28f03 0x17f24c4c2d30b61 0xaa21a2c347068a) (w 0x17a436e498b8686 0x263e06d82b4931b 0x17f24c8c0db08d5 0x17124c9c7830e96)) (q (w 0xb6445b4995868e 0x2a4ccc339132f 0x10bc2eb44398872 0x113c28b499b885a) (w 0x14aa227c28f0b2a 0x18ec3b2499d8ace 0x4c020463b833e 0x10a42cd499f802e))) (q (q (w 0x144410385569343 0x22fe45f828c9347 0x18a6085862903fd 0xaa44b0860b019d) (w 0x182e08184a4819f 0x7a6041808703d1 0x26960e983b9133d 0x231a4d3c3b308d9)) (q (w 0x36c4d348c78736 0x26ae19a87ee9353 0xaa42e280c51135 0x84a44dc6430dae) (w 0x140c2ee49ad831a 0x26be29b88c28bbb 0x18ea4d8c43b1321 0x2bc148463b85a6)))) (q (q (q (w 0x26d606d80fc9367 0x1ab24dbc9870171 0x5433d49b9802a 0x12dc2ef86829377) (w 0x1a0e46b85c4896f 0x262a4dec2631135 0x7f42ab498b84c6 0x97418e895e937f)) (q (w 0x257e0e782b2863b 0xd401c819f03c9 0x7960ea8532806b 0x12a24e0c5f50c39) (w 0x14442d449c382ca 0x110c13d85a8938b 0x270e4e184a2938f 0x27261bb83c50725))) (q (q (w 0x23324e5c7490951 0xe7e2b0839f0d3a 0x177234ec8570519 0xa322eec19f1366) (w 0x6140ff48578c7a 0x26ce4e08172830b 0xe4a31dc31f0c75 0x147a1f9c37907e6)) (q (w 0x79a283c507036a 0x257a4e0c2290462 0xf9c129495f84f2 0x26364c685c484a7) (w 0x11a24e6c4751035 0x11f440d49cf8b3e 0x11cc40e49d1901a 0x27560cf81e893a7))))) (q (q (q (q (w 0x267a4ebc4750f6d 0x13324ecc4db09ae 0x276e0aa86058c0a 0x20a247dc2cf11f5) (w 0x114c14849dd8992 0x2284496881b033e 0x171436c86d70c7a 0x277e18f825d0672)) (q (w 0x27860a8822d10b1 0xbe417d85c31156 0x1b5431c864b1122 0x97449684b50be2) (w 0x18ac0ff46d5863e 0x6640a8822d00da 0xbe417d85c31156 0x18f432588911106))) (q (q (w 0x97436a86cd0d8e 0x1d4c40d82cd063e 0x277c19c87890e2a 0x1b5609384b68333) (w 0x1ee22eec5dd10b1 0x5f40ff488393ae 0x21d643a828c93af 0x1f024efc4530519)) (q (w 0x10ac24741998332 0x278e2b3852c891f 0xfa4f2c4c51199 0x7da4f3c015002e) (w 0x21624f4c1cd05ce 0x1a8a4f5c40302ae 0x3924f6c50b0a1a 0x17c44f549ef82c2)))) (q (q (q (w 0xb8c15949f18076 0x140c12f865a93e7 0x2676284899c93eb 0x27de281825f0b35) (w 0x12ac0a083f500c5 0x39a0a0c59f094a 0x221c159809f069e 0x165c14543f585c6)) (q (w 0x27e60ad84fa8b2f 0x27ee187821b0625 0x190a4fec19f0f89 0x196c321486d90da) (w 0x28061bb83c093ff 0x216a501c42507a9 0x1b1a502c3a3074a 0xe2c4324a078bd6))) (q (q (w 0x1bd2505c0b51413 0x7a506c6af04de 0x3400780110ba6 0xb401589b4941f) (w 0x22560cf88949423 0x7dc0fd823504a9 0x7ee02d802b005e 0x95628085030bad)) (q (w 0x1332383c4750e0d 0x17d62fa868708ea 0xf5a343ca110d65 0x16c43564a13884a) (w 0x3c0068a0f142b 0xcf41534a178022 0x3bc07d86ec9433 0x5b4062802d0056)))))))) (q (q (q (q (q (q (q (w 0x286e107855681df 0x1ab416882c91419 0x44007800d141e 0x19da50eca17141b) (w 0x1714357833904ee 0x44007800d11aa 0x1ad444885d10e3e 0x17c44f04a1f943a)) (q (w 0xbec17c83670256 0xc6c49786251156 0x1b9c37080210672 0x51c11885fc93c3) (w 0xd9c09585c31156 0x23f419e82a9054e 0x9dc34486f7064a 0x844f0867704e2))) (q (q (w 0x3412c86e70dc2 0x174438f8011001e 0x1adc31b88a1141a 0x17a435a88631122) (w 0x7c50f8a1d0d82 0x51e008800f001a 0xd9a12cc4810d61 0x120438140ef81de)) (q (w 0x4400786b093c3 0xac5094a0d801a 0x1712509c5450062 0xd2c1548a1d82aa) (w 0xc5425685ba8697 0x288636688fc943f 0x3450789e10d59 0x18124f0c011001e)))) (q (q (q (w 0x16da511c5c51156 0x5740754a258a7a 0xac00680fd0202 0x15ec10a415d805a) (w 0x17ba040c23d0102 0x1ab22f7c2bf066a 0x44007800d08ea 0xc941b24a278e06)) (q (w 0xa9c32286571453 0xafc19d8249036e 0xbc433d86f704b6 0x1bb4513845b02ba) (w 0x44007800d13c2 0x130434188fc836f 0x77c514433b895e 0x17a414582a70d07))) (q (q (w 0x1b6436e863d0c8a 0xc9419e825b057e 0x1a942b285c29457 0x28ac455894100da) (w 0x6ec37386e1067a 0x574178867b0dee 0x344f086ed08b6 0x196a352c011001e)) (q (w 0x8432188bd0bba 0x177637386e1064a 0x25042ee86a5054d 0xafc19e8a2b1156) (w 0x1c0c21486f704b6 0x116c0ae82f10cf6 0x344f086ed144e 0x5760db8011001e))))) (q (q (q (q (w 0x6de10783530625 0x289c0ae85cf0e3d 0x1776121836282bb 0x17f2352c2390aad) (w 0x4ac4a0c2290296 0xd9c2e285c31156 0x289e36c88fd1452 0x190c32288a10cae)) (q (w 0xc9437386e10042 0xd2c04980ce9453 0x224414685c31156 0xd9c32b86530c7a) (w 0xaa406280fb02da 0xb4015833d1452 0x96c15f86e70dc2 0x2784376815d0dee))) (q (q (w 0x178c32a40cf864a 0x1c0c3358367095e 0x3407d88b902da 0xb40158011001e) (w 0x277c38145e3864a 0xaa43928643117a 0x57435985e3018a 0x4419289e10dda)) (q (w 0x96c15f800d001e 0x36407d45e38dee 0x194e016802b02ea 0x19dc18680810b99) (w 0x3c0068333066a 0x1bdc0a3805b0022 0x278437686530bc6 0x3c0ae86b309b2)))) (q (q (q (w 0x33c38f800d0022 0x16c02c82810662 0x16e201851c80b3 0x3ba040c20f0625) (w 0xb401782a1062a 0xaa402c86f5028e 0x269c35940cf8dee 0x11f423a870f0d1a)) (q (w 0x34215865b09fe 0x1c1a077c011001e 0x1adc077866b1172 0x1bdc15480c50b62) (w 0x3400780110b3e 0x1c6a067c0cf0e06 0x16ea067c0cf141e 0x11fc38140ef895e))) (q (q (w 0x1c3c35988850dfe 0x19ec34081bb0196 0x16ac14f82ed05de 0x44007800d005e) (w 0x16437a8147005a 0xa9c0d982a9018a 0x195c2f28a150dee 0x44007800d019e)) (q (w 0x19243608a168197 0x16ac38d40cb8196 0x51c15e82c90e72 0x33e02c86f50dee) (w 0x174400f40cb8196 0x5760068011001e 0x1bdc065833d0e3e 0xd9c4a083648197)))))) (q (q (q (q (q (w 0x17a42e188ab0b8a 0x16c435a86c11122 0x33c37386e10042 0x12d40ae871f067a) (w 0x1c6a0aec6f70e06 0xc540ae82ed8ba6 0x51c016802f0542 0xbb22f1c0590dea)) (q (w 0x16ec36685e50b62 0xa8418a80cf0bc6 0x1bd40a3802d005e 0x3c008801f00b2) (w 0x120405b42ed801a 0x181c005838b08b2 0x8419385b90be6 0x99c2cc86e70dc2))) (q (q (w 0x19bc02c86f704ca 0x2dc0ae85ba816f 0x1c0c2d886b71142 0x33c17685ab0d5a) (w 0x4402c86f50196 0x219202cc00d001e 0x10bc32d40938126 0x5ec14540b784ce)) (q (w 0x98432d40cb8302 0x5764508654819f 0x22e20bdc23f03b1 0x162c2e6418181b6) (w 0x5240a585c485db 0x15ec27385cc8293 0x128c20a85548bc7 0x194e29e89e88c93)))) (q (q (q (w 0xb401785ab053d 0x13042e2402f828e 0x19561a085fc828f 0x1a5a335c39b0d2d) (w 0x97c2eb466f8366 0x19de370802104c2 0x1a92370c2470b25 0x2332352c1d90482)) (q (w 0x38c15d46f78992 0x1c1e26385c48dff 0x841c586770bb1 0x12cc2dd40218dce) (w 0x2c40994677864e 0xc8c01046e782e2 0x22f44468293051e 0x562010c19f0d22))) (q (q (w 0x39a083c107066e 0x15e450d415982c2 0x1a1c37643238a12 0x3c006847f08e6) (w 0x7ea343c0590022 0x22320fdca130a8e 0x1adc348802108aa 0xb9433d819f0b62)) (q (w 0x16423a86b31422 0x1ab450684810dda 0x44007800d141e 0x11bc27983d08043) (w 0x3ec010870f0766 0x1a3437686b301b6 0x1ab423e848108ea 0x3c0068a0d141e))))) (q (q (q (q (w 0xc4016802b0022 0x7ec378402180b2 0x1c0c343868d059a 0x8415e82d10e36) (w 0x86008800f001a 0x11d437689b50d65 0xbc35687030902 0xac008800f001a)) (q (w 0x8437a8059005a 0x1ab412c86808057 0x1bd401582e305c2 0x44007800d0042) (w 0x38c15a400d80b2 0x67412f828e801f 0x860cd88648023 0x84a015c5090a65))) (q (q (w 0x4e408f402d8432 0xc626085c0805f 0x18a02cc4790d19 0x3409f4063801a) (w 0x66e0068952827f 0x10a0fdc00d0dbd 0x343aa4043801a 0x106006804084b3)) (q (w 0xfa03cc00d00f1 0x3403a403f801a 0x1de006807680eb 0x2692279c00d133d) (w 0x344f3467b801a 0x1a1e00689d88d03 0xa9a006c00d0281 0x23920a0c25b057e)))) (q (q (q (w 0xd0c42f82a70abe 0x1bb628985968dbf 0xa6615185a10531 0x5400980170d5d) (w 0x72c29642a38eda 0x145a37ac5390de3 0x165e349863d0b2e 0x12340a781270c25)) (q (w 0x10dc21c44938926 0x10e6289865a886f 0x18a309c53d112d 0xa6c196c32b065a) (w 0x8442ad470384e2 0xadc0bd82b48e1f 0xf5450083d68e37 0x3fc04f80ea8e3f))) (q (q (w 0x26040a347258202 0x47425447398862 0x217e1be83968eab 0xc420aec15d06cd) (w 0x5bc1b34865823a 0xaec0f782b4910b 0x2396488877883df 0x4fa488c3830779)) (q (w 0x1df24a0c29f013e 0xb2448a82db0ec2 0x1b642f285b10ed2 0x13ec26788e48ec3) (w 0x128a472c08f0116 0xcf4437491587da 0x12f648b84bc92a7 0x245e19f85630b85))))))) (q (q (q (q (q (q (w 0xa4a438c44310e1 0x21b44a949818166 0xb1c059832504b6 0x269622085a8933f) (w 0xf6624683d90aa9 0x1df402b84d909f5 0x1e3c23a808f0116 0xb2415549b58b9e)) (q (w 0x277e17485b693b3 0xf44338838908b1 0x11f446a87750db2 0x2ac35584670eda) (w 0x22c044810101fe 0x12fc3b4877d011e 0xa5c3b0878e8d57 0xcc44ab89208ec3))) (q (q (w 0x1db406d82e101f6 0x1aac3b088d50b8a 0x1e0425f84af0856 0x1df402b88e509f6) (w 0x15402980730ed2 0x22c044807100de 0xa5c3c784bd011e 0x16ea029c9b50f26)) (q (w 0x15e1938055896a 0x16a2029c0530ef1 0x96c146406f84e2 0x4ac1b34071864a) (w 0x2261bf83bc80e7 0x13fc0dd869b0a3d 0xb642d8408b867a 0xa5e0c381aa811f)))) (q (q (q (w 0x171225ec26f13e5 0x24a42e1451f8682 0xecc29b899c8d57 0x170c11789468ec3) (w 0x61c09f422f8ac6 0x89c12547698032 0xaca113c36706da 0x10ec447476d838a)) (q (w 0x1de60c481aa8eeb 0xa323bec2eb053d 0x1c6a3c0c0b30582 0x9bc09f89410032) (w 0x36c17082b6827f 0xafc492478f84de 0x13ca447c3250f27 0x14c46044f3802a))) (q (q (w 0x5c00a81fa9183 0x562472c0530026 0x23ac47241598146 0x4c00b867e91d7) (w 0x27b233fc053002a 0x28c4f749218a12 0xb60c4802c924b 0x26b2044c40b0111)) (q (w 0x15d4015499d8472 0x1c3e288870e8057 0x27aa477c50d11dd 0x15c437a49ad8076) (w 0x66e2d1819a8deb 0x264a206c4150819 0x9dc1fa49938e1a 0x26d601d8a0487eb))))) (q (q (q (q (w 0x1612010c0270041 0x1ba22c1c58300fe 0xb1c4a9458584f6 0x1b7e13186de8dd3) (w 0x11aa279c05309e5 0x904279495381c6 0x279e02381f893c3 0xe5a4f4c16710ed)) (q (w 0x27ae1e983d507ee 0x273a436c86d10dd 0x6340ec486f875e 0x286a4f6c2e70626) (w 0x72415949ef8b3a 0x14c00986809403 0x2836051811e940b 0x2412385c70b0f61))) (q (q (w 0x98c3e34a0f857e 0x174c3eb47c98f92 0x8cc20088f89423 0x18d42e285c1091a) (w 0x235c3a644019122 0x17140a984609427 0x60c0ff41538996 0x28560ea852c8307)) (q (w 0x42250bc1c703ed 0x85c0464a298136 0x3460688074811b 0x85e1a182630559) (w 0x2a2156c2f112d5 0x16ac5084a2d82ce 0x37e06f8074945f 0x1f3a518c47d0f95)))) (q (q (q (w 0x12043cb4a3388ea 0x28de02383d0946b 0x1f324f3c54513cd 0x11a251cc7cf08ea) (w 0x4541884a3b875e 0x28fe1dc89ce947b 0x1732506c1611419 0x6c0734a418b02)) (q (w 0x38415d4a438776 0x741f48214948b 0x102c1bf83ee948f 0x292e11d82129493) (w 0x29362aa85590a22 0x156c2aa823d0425 0x247648e8946949f 0xd4c186823d0b99))) (q (q (w 0x128c09d8a0c94a3 0x294e21d84ab0eea 0xadc29789e90a59 0x5c4dd49e980a6) (w 0x14c19649bb80a6 0x3a623380e8865b 0x26e252ac33d108d 0x263a4dcc053002e)) (q (w 0xec42984a5785ca 0x18a52cc5370ade 0x14c43b406380a6 0x12e029804a90ef) (w 0x23c2024c0530091 0x14c00b48f180a6 0x4e0298012802f 0x19ea00ac0530029)))))) (q (q (q (q (q (w 0x14c340467b80a6 0x1a1e02986868d03 0x1c0a006c0530019 0x168c42e405380a6) (w 0x15a42b580128e07 0x170c45588f894b7 0x29762d1855691f3 0x24a52fc20d0029)) (q (w 0x23f414680cb025e 0x191445082a70552 0x170c36c86d70c7a 0x24e19282bf04b6) (w 0x1e62065c2db0f4d 0x16da153c2db0592 0x289a3ccc54705ce 0x289e19286570d9a))) (q (q (w 0xcf428d85050125 0x4541f380628127 0x882282c4a50946 0x239c4604a618b1e) (w 0x29960e682b694c7 0x84a533c0bd0539 0x64e2ac85550326 0x15ac109c24f0b25)) (q (w 0xd461a885cc94d3 0x16062bf85811409 0x23aa451c8a30c49 0xfa535c52d03aa) (w 0x2802536c50d0a16 0x182a537c26f05be 0x182e31282fb095a 0x29c613782df14c9)))) (q (q (q (w 0x5c00980150d65 0xee4009804294e7 0xb7c4a24a75876e 0x187c2f94a7784de) (w 0x15bc2b88a0494f3 0x15e42bb8a0494f7 0x5ac121801494fb 0x5c3544a7f882a)) (q (w 0xedc2994a818026 0x2a164f0852e9507 0x1bfa543c32506cd 0x11f43ce46ff86b2) (w 0x2a0c01f4a898902 0xaec522858114da 0xedc02145818dfe 0xd6406e82ba8dff))) (q (q (w 0x14fc1d6884e81bb 0x29160e482b8909f 0x1d2545c633044d 0x137c2e64a8d84f2) (w 0x3645024a8f86b2 0x16742d2829e9523 0x2a562ba85cc9527 0x281250bc1a5142d)) (q (w 0x2a0254bc5690ad6 0x136c26b8a81802a 0x245622089149533 0x2a6e23a84cf1055) (w 0x22064a388810b61 0x105a51ec32d1479 0xe5c1ca83f7078a 0x742e388f7153b))))) (q (q (q (q (w 0x13442514a9f89ce 0x2a8e54f85d49543 0x13443878583082d 0xe541fb83c50a76) (w 0x2a7c00e839711ee 0x76c0ca4a9f9546 0x20e41d0880c83b7 0x2a9628685a89547)) (q (w 0x2a7c47b858b1539 0x1efa54ec4d1003a 0x1e1428b87d5033e 0x47c26884a6953f) (w 0x6400e839700be 0x2a7654e807d11ee 0x1fca553c3c508d1 0x209a554c7f50852))) (q (q (w 0x302555c81b0852 0x4f607e80ff027a 0x2a7a468c25d11a1 0x4dc08f4a9f8d22) (w 0x12a42d38194955b 0x54460811f0476 0x58c2534aaf8032 0x2abe5578ab182d6)) (q (w 0x129a559c01d0729 0x6408f8ab589a6 0x2ae623a8840956f 0x17143e2808f1091) (w 0x1a3c34a88910d7a 0x2aee3c284bf0a2e 0x171454dca9b103d 0x12fc28b868f1122)))) (q (q (q (w 0x210c36985c4957b 0x2adc47787850666 0x90c2538555097e 0x65c00c8015023e) (w 0x23dc558805f155e 0xf1400e8389072e 0x155a369ca9d1566 0x1e6a557c2430476)) (q (w 0x272c2514ab38902 0x168c1cb88f700be 0x1b4e00e80190da6 0x1ee24e5c08f0f89) (w 0x2ae440c4ab7811e 0x1a5435e8ab71573 0x2ade42087850a2e 0x2afe55b85450ba9))) (q (q (w 0x2afc560c541107d 0xd4c0ca88ef032e 0x10ec00a88c10486 0x128c08d83090b46) (w 0x2afe387827d094e 0x25f42d882bd0535 0x210c2e286d90bca 0x16742d184a90602)) (q (w 0x9f455d8197032a 0xccc3878841097e 0x7d40cb8abc9587 0x1b642f285b1057a) (w 0x210456188430b8a 0x1c3c3c284bf0666 0x2b0e15385b0957b 0x2b1641484770f55))))))))) (q (q (q (q (q (q (q (q (w 0xd4c10588c11579 0x5ac00a834d046e 0x29fc00a88ef1582 0xf3c1e28abf02d6) (w 0xe2447b83950e1e 0x1b4e3698a9d003a 0x29fe1a983550029 0x128a105c20b0329)) (q (w 0xb2445a4a9d89a6 0x1c5e2da8716916b 0x2af602f8061065d 0xfde1e683f70731) (w 0xe541cc801b0dc5 0x16c454f86b6957f 0x2b1e4208a9f8f5e 0x202c564c47d1031))) (q (q (w 0x110422180769597 0x39c5568100959b 0x16c415e82b70146 0x133c27a86d90bca) (w 0x2b1c421826f0b8a 0x172442084bf06ba 0x14dc2a285410666 0x2afc1e7823f0712)) (q (w 0x284556410180f6 0x128c080883e86bb 0x23dc3698acd0952 0x4c37183968203) (w 0x110c03c46e3802e 0x139c2518aad8882 0x139c3718ab489cf 0x23dc558836111ee)))) (q (q (q (w 0x16a2080c6d30202 0x16c442044e78b66 0x16ce2e286d90bca 0x11f44024ab59086) (w 0xb243f0480588ea 0x133c55a8841100a 0x2aea55fc4bf09ce 0x20fc2a085370a8a)) (q (w 0xe440318221032e 0x2aee1be8389157e 0x2afe16882bf0fd9 0x4541838abb00ed) (w 0x12a4251811d0602 0x8ec11b834d159a 0x23dc369833306a6 0x4c3514abb8202))) (q (q (w 0x11d45394acf802e 0x2ab435886ad15a3 0x21c425184410876 0x2b4c2688ace95a7) (w 0x139a567c8f71562 0x11041be84a9060e 0x2b3c47b8541072a 0x40636981011576)) (q (w 0x7a55dc4d1002d 0x40441f4acf8026 0x2b4e175829c8203 0x96256ac0a301cd) (w 0x2b5e27080170026 0x11b256cc26f053d 0x11cc4154adb8dfe 0x2a8c2304add9022))))) (q (q (q (q (w 0x97417d4aa3904e 0x1d5256fc7ff0fb2 0x11d435947558886 0x2932570c6ad0d62) (w 0x293a571c24312f2 0x12a41cb85a300c2 0x1b8e47b86e3002e 0x105442f80611499)) (q (w 0x1b8c55684a3081a 0x40447b8ab115c6 0x110c25246e38da6 0x2b5a526c16300ea) (w 0xc242ad4ad78876 0x2b8e25184a70b46 0x2b96121885500ed 0x15642d183090951))) (q (q (w 0x14ec2c44ae78aaa 0x133c5704ae98a82 0x5c1ca807915d2 0x2b9457385cb082a) (w 0x23dc558875515c6 0x40637181010da6 0x1f5a2e5c2c90b61 0x1b4e3f587c11456)) (q (w 0x12ac09d8163023d 0x109c220801b0277 0x2092371c8f70202 0x1b8a515c81908ea) (w 0x1d2371c10109de 0x9ec0544ae58152 0x2b9e0b3816300ea 0x2b62574c415002d)))) (q (q (q (w 0x2b1440e4aeb85c2 0x120423a87a0958b 0x2bbe0ca807695db 0x2bc6139827504b1) (w 0x4ea579c4bb00c5 0x4ee220801b07da 0x162257ac1671409 0x2bde2ab855b07d6)) (q (w 0x40257ccaaf0412 0x138c4b64afb884e 0x16942888ae495fb 0x9fc13e825895cb) (w 0x13bc0804aff8b52 0xc1e18385a89603 0x2ada581c417002d 0x273c5308ab7832e))) (q (q (w 0xc040318869060e 0x2c0425584bb0612 0x15141be84410712 0x1b8c57d837906ee) (w 0x4041fc83990a6e 0xc1e104855a8603 0x2ba2180c301107d 0x215418484ab02d6)) (q (w 0xde4220855b155e 0x2bec180830986fa 0x134420b43018dc6 0xfe45608398882f) (w 0x2bec18483010202 0x24dc2dd41018dc6 0x109c47b8a9c8603 0x40426982ec8613)))))) (q (q (q (q (q (w 0x1b8e19c87fa85db 0xfcc1c983f90945 0x1c2c18d89428727 0x128a385c637117a) (w 0x1fea42ac42711ee 0x17141a1c7e90686 0x1f1a49bc6b51122 0xaea54ec2c9157e)) (q (w 0x2b06009868109e6 0x2ad21a1c3431569 0xa643d746e38dc6 0x2af455ac6e3057a) (w 0x1d241ae80190356 0x12a4030805f097e 0x13444218771072e 0x1514420842709aa))) (q (q (w 0x2ba61768855072a 0x212257dc16506b9 0x27e408f4a9b9536 0x73c5024b01894e) (w 0x2c1615a82b3007e 0x134458282bd0dc5 0x1b8e25f884309aa 0xaf455e8ab70535)) (q (w 0x210c49b834312fa 0x2c0425f86e31082 0x23dc29b854500be 0x109c1cb839507ee) (w 0x167c2d3843b0886 0x4041c482ed15d2 0xd0e45987c885db 0x12a40d5835d0541)))) (q (q (q (w 0xe5c47b8061157a 0x15644ce82ba86bb 0x1d240538a0d14b6 0x18425184a902ca) (w 0x5961cb88f700be 0xfcc2a785671231 0x128c57d84a887e7 0xbb408081648dc7)) (q (w 0x166c3858aa882cb 0x3f436c86d70e26 0x2a6c17983430e8a 0x13f4288846d06ba) (w 0x12fc08180a7141a 0x128c25486e30aaa 0xf3c1cb88f700be 0xfcc2e88165078a))) (q (q (w 0x6ec44042f385da 0x19fc4dc82a305b2 0x15ac52d85691376 0xfcc29b82f30abe) (w 0x270a0b2c16505da 0x5960b282f391ee 0x16741aec8f70aa9 0xaec04582a2878b)) (q (w 0x2a5c54089bb0cfe 0x15ac52d856913c2 0xbcc2d083c50abe 0x4041f9853702ca) (w 0xe520b2c5d105da 0x59621381650a8a 0xa8e2888a5f0aad 0x1cc2179c31f05fd))))) (q (q (q (q (w 0xbb40b285a311ee 0xbb619e87dc82cb 0x2b521e2c40f0ee1 0x72415982bb05ca) (w 0x20fa385cac107e7 0x297c527471382ca 0x23dc030855b1386 0x14244b88427072e)) (q (w 0x1f26101899c8ee3 0x1d2440c27b1519 0x68c0ca41198232 0x4c00a801e8347) (w 0x1fac3a087fc9167 0x24de35a8891108e 0x156a3b8c7710e25 0x23dc4bec555047a))) (q (q (w 0x2bb440d499d9166 0x24dc2d882bd01fa 0x12a43718a0d07e6 0x12fc1cb88f700be) (w 0x22cc1e7899d0b4a 0x1dc42a4854b108a 0x40442a84d1099e 0x5943898309084e)) (q (w 0x12941e689f882cb 0x109c0b284d50726 0x297c20a84a682cb 0x13545804309823e) (w 0x156c52783090727 0x23dc02f80610aaa 0x110c213839707ee 0x59638981650b46)))) (q (q (q (w 0x16c2184c09f007d 0x23bc0fd43cd90ea 0x98c32d43f391ca 0x1dc613187ec8e27) (w 0x68219ac3350fd5 0x73c15d485594f2 0x8ac0ff48758b4e 0x25220ffc2ff05f6)) (q (w 0xbfe562822b95da 0xaec27988750081 0x2bbc2c448758b4e 0x2a8249bc55713c2) (w 0xb443ed494987d6 0x19261f58648933b 0x27e60b48161094d 0x2002527c3390ff1))) (q (q (w 0x28c01f49ab9356 0x1ff40cc87d68147 0x13cc50282b894b7 0x2a36095836c94f3) (w 0x2a8621d84cf0945 0x2812554c2bd01fd 0x6ec49a4ab781ae 0x2b0616c8882926b)) (q (w 0x11d43fa4ac58b62 0x228c5624ad58fe6 0x189446b892e9147 0x284e509862491af) (w 0x169c25489c3014d 0xa6c17780be814f 0x62c3654ae98542 0x9bc1718ad90b52))))))) (q (q (q (q (q (q (w 0x2bb62e7816495b3 0x2ba415084430dc5 0x296c42340a7814e 0x134412288b294b7) (w 0x156c1c98b010b06 0x6ac0c481870032 0x2af412b85ab014e 0x23dc1cb806100be)) (q (w 0x62c0d54257884e 0x2af412b85ab014e 0xfdc2138aed0202 0xe5c030805f11ee) (w 0xe5429d85470a82 0x2bb452d40a782ca 0x5941ca85470a82 0x75415940a7814e))) (q (q (w 0x95e4fc80e682cb 0xe4e2aa897d0b11 0x1a8a1fbc70f00f2 0x82c00a4583802a) (w 0x1a8e23a88228417 0x13542534aed902e 0x1c3c41f4aef8236 0x2b8257dc755003e)) (q (w 0xcf43f64ae18e1e 0x2c1e11785fc9603 0x2b845508a2b1081 0x29c47b87551542) (w 0x540e7820a95c3 0x2c2e29b85d49613 0xe54570854115f5 0x29e21380a711ee)))) (q (q (q (w 0x1f9a570c2110625 0x29543f54afb867a 0x2c3e0e88014961b 0x14ca588c4810f4d) (w 0x1fa2589c411082a 0x12043d64b15867a 0x2b8258cc81f162f 0x9f44a74ae184fa)) (q (w 0x169424f893c929f 0x2c6e3aa801e927b 0x5a0edc6db03b5 0x11044e1864912fa) (w 0x224446a87e88c93 0x210454e85b10d6a 0x75c589497d9086 0x2136164884c83af))) (q (q (w 0x298455dc2011575 0x153c0d6839100c6 0x2b2c42041ad803a 0x6b60d6854514c3) (w 0x2b2a55dcabb00c5 0xc3455d8b138722 0x4040d6884104e2 0x5c0e48244835b)) (q (w 0x12fc54f897d09a2 0x163c2c581011082 0x2c4c19642458712 0x6b41828841048a) (w 0x14dc53041ad822a 0x11044e184a9035a 0x29c1bc837d0c92 0xdf4324883e835b))))) (q (q (q (q (w 0x6b60d680a706f2 0x6b211ac2350441 0x67c3db41ad89a6 0x8f429942458f9a) (w 0x17c1cc43058472 0xde4254801b0e92 0x25f605381ad0882 0x210c0d58ab51081)) (q (w 0x12fc00e897d0a8a 0x1744e1802f0dc6 0x1104254801b0e92 0x6b41bc837d0c92) (w 0xbe26985d5014e 0x128a02ec58d09f5 0x29c1bc8441005e 0x11cc23b879c805f))) (q (q (w 0x20fc2e9802e835b 0x29c1bc837d0c92 0x209c23b87a8805f 0x135400b40a79036) (w 0x13bc017437989a2 0x202423e881689df 0x8d611c82348dc7 0xe623a4c5410731)) (q (w 0xfc237479d8a76 0x934581497d8086 0x107420b424d8b22 0x105c4b38016882f) (w 0x1104255811b049a 0x169c24c89fa849b 0x10764518ad4882f 0x76224cc3391355)))) (q (q (q (w 0x162c1264235846a 0x164619287d8849b 0xc3410c82350499 0xe24563832d04e2) (w 0xc1c00e89c90202 0xe5c27784bb00c6 0xe642a2885f11ee 0xc1c41f802f07f2)) (q (w 0x12ec03188f710be 0x210211ac02f07f2 0x9362ea8545083a 0x1f412687310725) (w 0x12b411a811f08d2 0x6c1cc885f1392 0x13bc25d88f70956 0xbc1fc83970882))) (q (q (w 0x16c455482fe849b 0x2b5431286cd0bca 0x47c0ad85d1108a 0x93457e8235141a) (w 0x13bc25684ab0976 0xe641e788f71392 0xfe41cb84410036 0xc1c41f4235805e)) (q (w 0x217c47b84bb00c6 0xbc1fc82350e92 0x1f41c9883e849b 0x13bc25584bb023e) (w 0x110400d885f11ee 0xfe411a8749072e 0x8d42e7824d005e 0xfe45858398823f)))))) (q (q (q (q (q (w 0x12aa11ac11f005e 0x93622080170236 0x14fc20e4393884e 0xe4c52988410732) (w 0x290401783f9095a 0x17341e2857f0a4a 0x47c2778235152a 0xfe43ce41018202)) (q (w 0xbe08f8101005e 0x80402183b50499 0x10ec255811d040a 0x80610f83308203) (w 0x1e1c3a78711144d 0xc4411d8214840b 0x15a42aa42159256 0x12e4579423587d6))) (q (q (w 0xed655789588727 0x29ca1e2c56b1435 0x5400b801300b2 0xf3e00989b880b3) (w 0x27ec2d0800d061d 0x27ec1c9400d8b42 0x18a1fcc11d10e2 0x1294251811507c6)) (q (w 0x1dc02c441d8882 0x18c1f183df12fa 0x129425181150236 0xe1a02cc39310e2) (w 0x9042c444ef8756 0x8440ca83eb0aae 0x5ac1e7457f8e1e 0x9fc4324731955e)))) (q (q (q (w 0xd3c1a680148e93 0x217e58088488f3b 0x1f72432cb0d0b89 0x1f823d9c7b30596) (w 0x17f2451c7df08fa 0x274c414495982e2 0xc7c12e82f892cf 0x27260c686a49387)) (q (w 0xbe42e181fd1271 0x1f820fec64f0db2 0x1f7a49cc7cd0586 0x24e24e9c7cb0586) (w 0x24e62d889d308fa 0x128c25584bb1419 0x25b4235808913a7 0x29062678a1b8876))) (q (q (w 0x1a944e481cf15ed 0x27264e688268d4b 0x1e2a4e6c0d3007d 0x1fca3c5c07d09aa) (w 0xb6c3ca4a53925e 0x11f43f94a6185b2 0x133c51547f18fe2 0x1e7c2418802953f)) (q (w 0xeac0214a899512 0x115c1494aa981c2 0x100c0ab860488af 0x21cc45d851d0b86) (w 0x16c435a88910d7a 0xdc4331838e956b 0x22ec28e85c3135a 0x1ad444886bd10e6))))) (q (q (q (q (w 0x4d40bc43718b62 0x2bb20bcc15b026b 0xb743f387a51362 0x2aee25f85b10596) (w 0x1e1c2df8ab91569 0x117c4ed4ab58e9e 0x117e0dd85210556 0x276e3f481811621)) (q (w 0x240da83a70a41 0x132c4ed88249573 0x17c4455885908be 0x1e1c2448057156a) (w 0x218c45087110e9e 0x1af4439822f0d6a 0x26c441249db9032 0xb743f487a708ea))) (q (q (w 0x20644ed8ab58596 0x256c15549db897e 0x1af443981bb0a42 0x1efa4adc6b510c6) (w 0x26c451549db93b6 0xb2c16e87e90f4e 0xb7625f87bf0b62 0x1adc35a889113b5)) (q (w 0xb7641b878505ba 0x228432ac0570ca9 0x1d3c3c386b713b7 0x17042b188cd0e22) (w 0x2a7c55a4ac78b8a 0x206254fc8190b62 0x2a7c35a8891158e 0x86610c8778953f)))) (q (q (q (w 0xb743df8a9f106d 0x156194805485bb 0x289a3bcc3e707f5 0xb4c28b83710b7e) (w 0x1f3439f82450eee 0x23242f284ff0786 0x21cc11786b70d22 0xdc635a88910d7a)) (q (w 0x2a7e3b382d313a9 0x147401c84030be9 0x8bc2df8157128e 0x1ad444886bd10e6) (w 0x60451a4ab589fe 0x23242f28a270f8e 0x2a563c6b70d22 0x199455c899b019e))) (q (q (w 0x17c42ec85f30716 0x22840cf80550a2e 0x1a4446486bd10e6 0x2b1a067c4ff0d6e) (w 0x33c3e787af08be 0x8bc43183c308ea 0x22ac27f86bd10e6 0x1ad44488489156a)) (q (w 0xec01c8520819f 0x2b1c0678370958f 0x2a7c27f86bd10e6 0x2a32067c6bd0bce) (w 0xc9c44685bb03be 0x17a445089f1071e 0x1adc34888c90d82 0xe3c44681e10eee)))))))) (q (q (q (q (q (q (q (w 0x26b430286630746 0x55c4a3851d0806 0x2b1c35b86910b7e 0x1ddc27f86bd10e6) (w 0x1a041a6894e82af 0xeac3f980e1007e 0xc5418d88b9075e 0x5243f0836712da)) (q (w 0x116c302895b0286 0x1b042f484bf0912 0x1ddc35e8873158e 0x77e35a88911156) (w 0x228419380730b75 0x1ce36085e90d6e 0x204c26588590be2 0x1af44398ac703be))) (q (q (w 0x1ad444888ab0eee 0xf0c244815705b2 0x8bc34888c909fe 0x1ad444886bd10e6) (w 0x245433041578d6e 0xc3c104811d0726 0x1dbc18a830d129e 0x214199833906da)) (q (w 0x12e41fd41df810e 0x10a1b8c3e703c3 0x25b41d783ab0546 0x268c43486b2871f) (w 0x5dc02e43fb8412 0x1e841fd839300c6 0x78c07a838f0fea 0x24400383a70a42)))) (q (q (q (w 0x266c32d826d012e 0x176418d86651572 0x15c1b583670be2 0x2b1c46488a10786) (w 0x18a003c69109fe 0x117c00340978412 0x183c35a88630912 0x2b1c36085e90d7e)) (q (w 0x1adc27f86bd10e6 0xb6425f81550286 0x157c23a85f50292 0x122455a85c31156) (w 0x21cc11784ff158e 0x1e35a88910d7a 0x21c04281df06d5 0x79c0dd876b04de))) (q (q (w 0xb640efc0870106 0xdc4003815683c7 0x158c4a34007884a 0x78c00341578372) (w 0x17a408f80cf0502 0xb7435e86c10bce 0x1e047854f097e 0xeac07082a312f9)) (q (w 0x10ec4b6846b075e 0x6e628786c2819f 0x22e40718a97019d 0x92c0a5836a819f) (w 0x17c4455863310b2 0x228402b8ab50bee 0x8bc36085e90d6e 0x1ad444886bd10e6))))) (q (q (q (q (w 0x1bbc244814b8b62 0x1ee20f1c7630e56 0xb243d8426d88ea 0x12fc0f18883019e) (w 0xb742a780070f6e 0x15942f886a0800f 0x13342f8868483c7 0x170c45581e300d6)) (q (w 0x2bb422d80cf15f6 0x1e0c25f848900ae 0x1adc45088170e1a 0xdc20f1c6b51122) (w 0x78c55d438f805e 0xb742a780070f7a 0x78e4ed85c4800f 0x232435a8891119a))) (q (q (w 0x13fc56386b70d22 0x16c435e887302ae 0x47443486b087f7 0x18c4d189fb0412) (w 0x216413b85f10246 0x157c19983410fc2 0x22ec46685c511aa 0x10941c783fb0fe6)) (q (w 0x2b1c35b86911192 0x1af4439815709fe 0x16c435a88910e9a 0x77e0ef8a9e88bf) (w 0xc3c1868115012d 0x13361968271012f 0x153c00381df08bd 0x17a435e85e705ba)))) (q (q (q (w 0x15620efc5b10d82 0x18c10489fb093e 0x216413b85f10246 0x157c19983410fc2) (w 0x1bdc45d85c511aa 0x23241fd88130fe6 0x13fc56386b70d22 0x1d3435e887302ae)) (q (w 0x48e2d886b51122 0xfee3bb84750ef5 0x1c0ef84cf0246 0xb742a78425071e) (w 0x22440f1412385b2 0x1adc35a85610ac6 0x9b20efc5b11176 0xb6c3d887950302))) (q (q (w 0x1cac37781df0592 0x1c09187b70ec6 0x77e00989ba8247 0x1bb40cf84570a2d) (w 0xc5419685bb0fa6 0xccc57d8277012e 0x228445e88910b8a 0x1adc35a87f90d22)) (q (w 0x205c16c808f1332 0x78e210838e811f 0x1c09187bd011e 0xdaa003c2dd0a9e) (w 0x13ba047c085010e 0x1c3a091c50f07da 0x1d2418886ad0936 0x9b61c9820910d2)))))) (q (q (q (q (q (w 0xf14188811b1371 0x1ab41f585110422 0x9b4438891515c6 0x9b619684cd04e2) (w 0x176c4da838b0c01 0x1974135826907ba 0x132c21488590bd6 0x24d43f680cf1052)) (q (w 0x1b1c20385630c8a 0x12242dd88d70d9a 0x13fc3c687570e32 0xb763ff831b097e) (w 0x54417e818305f5 0x17dc2f8862b10b2 0x33c3f641838c6e 0x190c26589351052))) (q (q (w 0x170c2b1818310b2 0x1e343ab87191156 0xbf618d8339097e 0x1fb40c180cf13b9) (w 0x191448d893502ae 0x17c417e86d90dae 0xce418d82dd096a 0x1d5c38c826d0ffe)) (q (w 0x78c40e84bf0f1a 0x143c3a486ac8307 0xf3c398820f0a22 0x133413684d509a2) (w 0x78e212838f065a 0x9b61a7834d079d 0x2c1c583a30c01 0x10a432d826b04d2)))) (q (q (q (w 0x133c06742dd89fe 0xffc2b0851c85fb 0xbf441482dd07ba 0x17cc49a866d0fda) (w 0x12d4322891b00a2 0x1d3450986d90dae 0x12240c181e30ffe 0x1f0c3c687570e32)) (q (w 0x20ec2a7881d09fe 0xe9428e4183800e 0x18f451341e38ac2 0x1c643f6885f0f26) (w 0x195216ec78d0eae 0x1b3451383a5867e 0x55c05a85fc8843 0x108431e891b0526))) (q (q (w 0x20a426484cb033e 0x164416682dd05fa 0x67c3c687570e32 0x2d63e1881d0fb2) (w 0x219a22bc27f07f1 0x117e149838b04c2 0x18f42cb89f70b36 0x1b6446684208937)) (q (w 0x20a421484ff0936 0x20743c687570e32 0x164416682dd05fa 0x1f640cf883b0a9e) (w 0x20ec05a80070f86 0x2d60c1854f000e 0x4a0c1c5110eb9 0x229c18984e5041e))))) (q (q (q (q (w 0xb7608e827f07f2 0x1e00380b51081 0x2d610481a70441 0xfc020889906c5) (w 0xc44108823b149a 0xe4c08a891510e2 0x133419680b500c6 0x20144ae422184e2)) (q (w 0x22425f846905fb 0x1ac4168814a8937 0x1a2401986510cc2 0x15642d1849a8067) (w 0xca0a5c2090aae 0x14142d185570422 0x52c1c9891510e2 0x162c2c7838f0442))) (q (q (w 0x15140ee84890b1a 0x2d2019c4bf000e 0xdc205ac32b04a2 0x604544414b8846) (w 0x11f435843719272 0x151401986e2871f 0x28f40314033800e 0xf14126442384e2)) (q (w 0xf1628783ed046a 0x108e21183e70ab5 0x9fc1fc8a2d0025 0x52c2c7822087f3) (w 0xf9c387402f805e 0x25f406a846a8443 0x13be1f685548937 0x290417e454f8a1e)))) (q (q (q (w 0xcc2c6c0070a8a 0x80c2ce85568067 0x542b582a28407 0x8d628882350b1f) (w 0x1df22fac777096d 0x6944e7846f01ee 0x1640448a9d04fa 0x10ec550805d0302)) (q (w 0x16c417e8a890726 0x151456540598a8a 0xce019805d800e 0xbe00384bf005d) (w 0x21c4356858b1345 0x226a300c3c5095a 0x1fb442f8abf04b6 0x11cc3d588290302))) (q (q (w 0x10ec3ec880f08fe 0x23f445084731052 0x1c2a2880f0c02 0x162c2ab46018fb2) (w 0x21c42d186ad0422 0x162e1e283930a0a 0x207425f802f0c02 0x286c4b3402f8066)) (q (w 0x1c2a284bf101e 0xcc4208033005e 0xccc0a584cc805f 0x1ad4448811f0b8a) (w 0xbf426780588067 0x2d401785450066 0x276a019c58d000e 0x1663b9873b0dfa))))))) (q (q (q (q (q (q (w 0x200a0a5c37105f9 0x4ac545405980b2 0xd0425b837180da 0x1f3419282d111fa) (w 0x2324563847d0eee 0x8bc46685c500b2 0x228443988910bd2 0x1af435a86c10d22)) (q (w 0x774244814b0d6e 0xcc37184ff0a8a 0xce01780070a8a 0x11cc41484cf0b15) (w 0x16605a8545101e 0x1b5c32d84471425 0x6043f6874104c6 0x11fc23987ab1052))) (q (q (w 0x1643ff8545101e 0x180a02cc4ff103a 0x196c130800b073a 0x17cc334899b07ba) (w 0x21fc02a819d0bb2 0xe3427f86911142 0x20a40c0885e816b 0x203c23f84730f56)) (q (w 0x2d436b85c5103a 0x13fc1cf80590fb2 0x1e3441d880f103a 0x122401987190eae) (w 0x1e01780070a8a 0x172017c2790ed9 0x4ac1134033800e 0x1c019884080b3)))) (q (q (q (w 0x22f4227865a800f 0x243425340338d22 0x8ec187405d8946 0x268c3a486a8816b) (w 0xc42095c209078a 0x1aa408d814b84fa 0x15a42b587491502 0xe4c0958209078a)) (q (w 0x204423e881e8257 0x17944e58545073b 0x20021cfc0071092 0x12b442186250256) (w 0xc440b182348257 0x1aa4108827d129e 0x210a1e2c871122a 0x1b3409583c5000e))) (q (q (w 0x180a095c007073e 0x11d441543c58746 0x24d43f780cf089f 0x1f144e586b510c6) (w 0x2042067c81f0a8a 0x212440f80cf08fa 0x1c4008843107a 0x113a095c12b019f)) (q (w 0x8d408d84a50876 0x21c4354881f1092 0x33c50f8843122a 0x1c1cf86cd0256) (w 0x62c0c48422819f 0x2a6c067412b8356 0x252c5784007800e 0x1e00385d4819f))))) (q (q (q (q (w 0x6520c5c2d10f2d 0x12043d442358422 0x133616188fe873f 0x25aa1cfc39f1035) (w 0x162e17580bd02ee 0xce418b825d03f9 0x24bc46f87dc83fb 0x18063648a388b1b)) (q (w 0x1d22301c11d00f1 0x13c41e8460f8412 0x1f5c0fe87fc8ca3 0x1e9424088168cab) (w 0x198e16d85b08cc3 0x126a340c5d1000d 0x35401f468589c6 0x6e622081b88d13))) (q (q (w 0x168c08e85530e91 0x143c1f686488aa7 0x1a860c180768c93 0x11a2271c4e31245) (w 0x1aa621d84a30112 0xbe2066c0cd1369 0x1ab618d8637137e 0x1d235fc9350fd9)) (q (w 0x20ea361c35508ae 0x10ec51d46bf8d7e 0x1bde51b82fe8ddf 0x1a042a486ef1391) (w 0x2aac38987ea8ddf 0x1cc6548846a8e27 0x1d062dd831b0ff9 0x13ec50681771249)))) (q (q (q (w 0x22843a0475d894a 0x6940fa476d8d6e 0x2b0c15e8a9d0d0a 0x1d74256876d0b62) (w 0xf2c1e3823706ae 0x11ac57e88c1140a 0x10ec553812309c6 0x1a042a4854b000e)) (q (w 0xf1e38987fc8247 0xf1a271c4ff06b2 0x245427188b306ae 0x228427f8741095a) (w 0x3fa271c5cd0d6e 0x2812342c15f02ce 0x1a1407f872506ae 0xf0447b86f68ebb))) (q (q (w 0x13dc27c891500ba 0x11c2c586850eba 0x16c417f82bd0c02 0x15242e6812309c6) (w 0x1c37786810a96 0x1adc27f83c68247 0x155c10d832e8783 0x21cc4638afc878f)) (q (w 0xe4c4fc44e38d7a 0x14440ca8551040e 0x7bc06e81f1007e 0x6e445988810566) (w 0x47c28e81b30736 0x15f42af84ff128e 0x1af443984e30782 0x36456140dd8abe)))))) (q (q (q (q (q (w 0x10ec2358a0501c6 0x35c13781ee823f 0x11d43f141ef94f2 0x7bc2e581f18fc2) (w 0xaf408f82ff0c02 0x15f42e380dd0b62 0x1bbc340854b0246 0x1a0441c883f000e)) (q (w 0x47e2bd897281bb 0x104c207838700f1 0x7be55e83f08247 0x11aa1c3c4ff0fa5) (w 0x51431443c1807e 0x8961b28367044a 0x1f021f8c3570b99 0x138e41c87eb126a))) (q (q (w 0x15522a4c9a11051 0x211224bc5a3092e 0x22e206ec68101ba 0xf7c02e454b93a6) (w 0x17603e805f0972 0xc221efc5d301b9 0x2b642d4871b0a1e 0xb8c2d5873504de)) (q (w 0x171e0c380408aa3 0xaaa060c4bb0181 0x11cc4064601923e 0x1c4c32189348c53) (w 0xd82340c7c10fd6 0x221c4f98167155e 0x15442d1826f0d4a 0xf7c3fe84ff0d02)))) (q (q (q (w 0x1bbe06e85cf01ba 0x18a641386291035 0x374377854707be 0x1bbc1ef883e8ddf) (w 0x1bde2e780dc8ddf 0x1c5a3aec3090d95 0x16d43ae851103de 0x274c1d783ab0b52)) (q (w 0x15342358469019e 0x10ec06e85ab07be 0x7bc2a38a1a83df 0xf7c52d86ef01ba) (w 0x9e413d801e83df 0xf7c50d86288b6b 0x1bdc06e81ef0a8e 0x3741ef883881bb))) (q (q (w 0x7be17885b681bb 0x2fa1efc2e30d15 0x1b5a05fc0a1026e 0x226a09bc74d130a) (w 0x190c3744629857e 0x289a345c2630cb6 0xb3c05986e990ae 0x289c3228a0e8ddf)) (q (w 0x1c5e2cd8a268def 0x1db613189ff1269 0x1a2a36ac6d505f5 0x174c40d468b8852) (w 0x1fac4cf87d68efb 0x1a023c9c8470f52 0x3742e78793112e 0x209c27f877d0ba6))))) (q (q (q (q (w 0x195442347938ba6 0x28bc12e859b107e 0x296a32ac59d0b56 0x19523cac2e705c6) (w 0x1e543cbc5b71556 0x37427f87930b9e 0x97437747938ba6 0x1e4c41c46ef8636)) (q (w 0x13fc34047938ba6 0x173c555865503de 0x13fc3c985d301ba 0xba42e787968cab) (w 0x174c06e84ff0caa 0x1ff42e988390f26 0x21cc48146558ba6 0x262c45686470f82))) (q (q (w 0x1c5437782c70fae 0x1bda323c7890ea6 0x16da340c263057e 0x1a043eb8a2f05de) (w 0x1fac19a86470f52 0x211c38a87530f12 0x13ec09a84a48c8f 0x7e40d183c90726)) (q (w 0x73c11b823b14b6 0x22cc582859d0b56 0x38c2da85b712fa 0x191c4d8879501c2) (w 0x174c06e85cf1036 0xebc23580c50736 0x195421d84690756 0x195450d85d31072)))) (q (q (q (w 0x1bba09ac5d30ffa 0xb0443645b58672 0x10d421942c18166 0x11ac55484688867) (w 0x191e38986d6886b 0xdb204ac09503fd 0x291a1b6c085010e 0x136454c465580fe)) (q (w 0x126617b84988d03 0x242233dc1d50cf5 0x4ec48a46ef8a1a 0xbce12e82f28277) (w 0x33a350c57d0d41 0x9f410540cf8b4e 0x1bde13c8b088417 0x2932389c5a315c9))) (q (q (w 0x5c459479382d6 0x1e5e1088a5c8f2b 0x8523d0c5ab15d1 0xe4049421584e2) (w 0xfe608e83f88127 0x1c4a0edcaa503b5 0x139456b47138a1e 0xb0612d82c08f63)) (q (w 0x25520edc27d03b5 0x6cc4228521084a 0x65c3e1804703ee 0xa4440782bd059a) (w 0x18942298473051a 0x18e443988fb0f56 0x3742f586190d8e 0x20a440e84291076)))))))))) (q (q (q (w 0x4d43ff831704ba 0x1f16212896e8c33 0x4d441d84ff0c31 0x1f8e00a86b08c33) (w 0x4c00b80150d19 0x2016226828c9007 0x1f8e00980170fc5 0x1d3436b86370da9)) (q (w 0x207c18b8a130672 0x1b5612e87770e02 0x10a42e98137108d 0x17cc0be800a826f) (w 0x10b422682f90522 0x18f42cd8637085e 0x12d43a686d90dae 0x1d0c5098339062e))) (w 0x4dc3bd882b0e0a 0x12fc12e84890daa 0x9bc61909a6 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1144050660432199899),(5,14647012050793696116740),(6,9039904515644231999642),(7,7932955736791659724959),(8,1387139475112747028),(9,113261375897747),(10,113261375938718),(11,113262785314974),(15,131954415779986),(16,19948788823304006149472262),(17,145140366901257),(21,1148547113099509926),(22,102266259726501),(23,855785096552456355),(24,1720444884026613847),(25,126034132639500296744484900),(26,1333096279584350215),(30,106663500726409),(31,106663500767378),(32,106663836401810),(33,109414427410578),(34,1121523314097201315),(36,11275534473),(37,13423018121),(38,13423149193),(40,224852007059460),(41,9002929945110931480740),(42,208912913965085),(43,25502064669),(44,96725281608434903836590109),(45,13208364209366475989071),(46,999919527692705978),(49,13691617436),(54,14942214005766452543494),(55,1099002567986733237),(56,1387139475247112212),(57,207262103044125),(58,106663500832914),(59,106664373272722),(60,113812473921682),(64,8670825501388973662362),(68,126457461932231),(69,572017632728244265),(70,97318457401512),(71,175926021652497),(73,314467903471044720239298347012),(74,777516411858655131223399243795),(75,71032472495102539003814066),(81,106663500800151),(82,819753549076562071),(83,16107880600),(90,6936818042713390014618),(91,1878054926387961875),(92,10182981046451145187346),(95,10403119253),(96,995415926252937362),(97,98966516727957),(101,128653061988409),(102,17115575191170419564760689313000325124),(103,999917328266600627),(104,873787398823288983),(110,1049465171914481850),(111,968380583385489559),(114,819742003801809042),(115,963857191877664914),(116,1004412130525642903),(117,963870386419851410),(119,208913316880444),(128,549711574064342531236320092331),(131,130869688371029469389119510),(140,986394981894971547),(143,1148547112764137679),(145,72241656596165144261968018),(149,71032472418536396462293157),(153,130869614444426742494085140),(154,1121522765952409786),(155,5050889509923921878589322136346677),(157,8670969634170376544442),(158,6789212551180748734600),(159,604184259195119492702319968408),(160,1396149973036736550),(163,1720444882751512638),(164,210015244001311),(165,846779545692692634),(169,115465033918148490453106719),(171,1612358492499599401),(172,117658147291287),(174,1715905546915610656),(178,8523251547150365376687),(185,1297054836638056472),(188,10805797016),(189,1035932928931324066),(192,120410953146521),(193,130857655820451),(194,163833876693035),(197,810731503931039768),(199,855787295844130979),(201,8781708636061336715436),(204,1080956278068961333),(205,1022435323785953426),(208,1315079681179164706),(209,68310876628332994337489059),(212,98967523492005),(213,94569275629730),(214,109961364037717),(215,98967590576290),(216,98967590600869),(219,9408897926320587399322),(220,1058466322244468931),(224,10846928735012546469922),(225,70124486727690471777525896),(235,571996610686834115616328450210),(236,1035923583082487970),(237,4949467555664269971098787688775843),(239,927837192025522216),(240,986402681362399428),(241,13208440770560141221967),(242,8781690634857772146863),(244,1333096278779002897),(247,1121530463204483225),(248,117659958976566),(253,8781690634857503539346),(254,15496323492081792671797),(255,94911671369464737698168858),(256,103915929772188),(257,1103512766361493677),(258,15496318934051977625653),(261,68311909709049317496742046),(265,8892402627796626956457),(266,70729097265500169176367258),(267,11437553315291882373142),(268,11476992165),(272,1058466322714157219),(274,53170945401783664391400820921965174802),(275,11807285334449940922400),(277,14362542201),(279,1720571878760570927),(282,71032730672951778725888163),(290,98967321477157),(293,167129056133160),(294,67103463590368790980288686),(297,72544220132995625156960456),(298,1751954682080706564),(299,66499000716590270525923474),(300,968389381626019986),(310,9150512907099087233144),(331,94569275646117),(332,846777897163456660),(337,1071985917756203166),(339,100065759666233),(342,9187383865151929393300),(352,26297272802366881110859801),(366,8670956121172135600275),(374,837769594772381754),(377,1414162722144469018),(382,14362935417),(383,16644751512),(384,208922914275420),(385,8191345281054270775475),(386,1040455772025512107),(387,1058470170803527853),(388,106663500767381),(389,8670969634170376511667),(398,11363613216609780801565),(401,129208119943343),(406,112162871140533),(410,131953609662523),(413,4685882870122777395253),(417,102266796671027),(418,314460346356524556152939266052),(421,115463853326510728799469599),(424,1148548761762881719),(430,130857656139973),(431,1040435979809480854),(438,175925887434769),(440,435576883516428751696345298190682005045254),(442,128451984265228652957433923),(444,122610244935854),(451,126455917600820),(455,873787397950611529),(457,14832853164),(458,13423386818),(459,13691822274),(460,13691846853),(462,139651399532665),(463,16107372665),(466,940872816387959581336880070660),(467,12027664488512367419458),(474,8670987631525918818479),(477,963883583378350274),(478,1035941177416278210),(479,1035945575865450695),(480,8191322758108666937490),(482,1032473126219815922666714988611),(483,8781708649255677673628),(486,4464382312605236477972),(487,1117005968963780728),(492,856726446942737800508585238610),(495,136904768413877),(504,1148548761762848943),(505,589329282504779927391449628818),(506,616558823995375301376735379605),(507,5152326321579259692772503294795922),(508,549711573879893098299791671443),(509,14362288145),(512,68623971400984126866392182863551397894),(516,1044957722989633672),(518,129207784693967),(523,8154447284909244899501),(526,8191345281054673428652),(528,8518926495996231675764755834912772),(529,71032730817071915610767530),(531,14832672962),(537,14351958748145626693636),(538,8191322758109136871586),(539,14647124667723489001476),(540,229253677727781),(546,119861130453155),(551,1144031961552986197),(555,999919526551707795),(559,3434430468044277629760501214177675626105847812),(583,12765570287955625025562),(585,3858156880637391879129872562009310750438457350),(587,1071985918763294931),(588,139650191056955),(589,8191322758108666937497),(603,3431499767857807491076),(606,1121500773102297254),(614,11437526295343385714710),(625,11438062316066543304763),(627,1121524415488213170),(631,1071985919098839235),(633,113261375971486),(642,71032583247640519694049452),(643,1612349146650714147),(655,210015244501023),(676,127248593063336578107744306),(677,8191340775257029558458),(679,130857656082627),(680,75264303276668684913254568),(681,71032767724088454567911571),(703,42207857226377295403268904335738962083),(704,631419243434582421274960904354),(705,8634004074683614609554),(706,968378385838825619),(709,905323042246467737),(710,1720477324451766382),(711,1085496716638314654),(712,136351522422845),(715,15532464787827211018276),(717,231453774987314),(729,9150638972698039402552),(730,314462461829107905917286924292),(739,106663836426386),(741,25233924151),(747,14351864145614343290884),(748,213307134967812),(749,14499438098204019703812),(750,1144045709810909342),(751,220453960548356),(752,15089787958356128956422),(753,1148547112294277310),(754,3449209),(755,3481897),(756,3547457),(757,227055728476210),(759,1441184320042999840),(760,216055914037252),(761,217705181478916),(762,418884249006080004),(763,222652983803908),(764,119988027662287466500734994),(765,14351918195407746891782),(766,23575750718063433243213828),(767,14610172612439680614406),(768,14130485214428430385174),(769,8080606256072827879579),(770,235235811468354868127023104006),(771,3252501),(773,7708093142835769588218806753779762),(774,3449113),(775,8670956106328527184019),(776,3186971),(777,136904701288617),(780,69521425968615883208065077),(781,3514711),(783,3252517),(784,3252519),(785,3449129),(786,25502122043),(788,1030031100196445177233451425842),(794,3383643),(795,3416379),(797,66524413337641),(798,3449141),(799,13171245515396144726036),(800,4464391319804625338390),(802,3449143),(803,14131286942032044245051),(804,129207382008003),(805,3383611),(806,3416411),(808,1004413231111372936),(809,9187518980837935972488),(810,932356736383549611),(812,1044962120432017571),(813,229254751731762),(814,3219787),(815,3252569),(816,126454038732902),(817,25233924121),(819,3252551),(820,3187019),(821,896282853212880934),(823,752167665137139768),(824,3449173),(825,3383639),(826,3449175),(827,25502113821),(829,8523364145387386757278),(831,1035941175671111782),(832,122609976328318),(833,96716353217666192903561253),(834,860288694569083016),(835,1004420926081917090),(836,968380583385440407),(837,38387010726462824154325017),(838,900826588974825544),(840,3416421),(841,3449189),(842,3481957),(843,544992184458739750),(845,197370860912702),(846,14056689230934203318292),(848,9408897930169482076306),(849,1035945570160394325),(850,5152326321579259692781848405278887),(852,8486502193984647651528),(853,572017631990104124),(854,126039298403474338616926258),(855,873798394140835894),(856,106663500726356),(857,963876983758012502),(860,1040453574143320214),(861,72846340961481333518287016),(863,93700901641122298884218921),(865,77077212341196320501153951),(866,1121530463137636536),(868,25233924149),(869,73751264213560905136619668),(873,14131286924439724556415),(874,9371369377293085925429),(877,1099002567986733239),(879,7748648061243099940566988172492855),(880,1085498367650955313),(881,126457259958374),(883,130869614557032126341136409),(884,21102752091050697517214522398642061316),(886,1387163115082678325),(887,1071983718196240547),(888,8781695141208057569449),(890,1085494518957334697),(891,68311909709058663345578142),(893,131957167775890),(895,1040449724778561682),(897,1040456323392266441),(899,1720444882751307807),(901,529900603504439915668638515355),(903,129206173786275),(905,8670992119180412764308),(907,21103482312267604205329930272825720836),(909,69520023853916902279889046),(911,70126184003807081819349128),(913,1071984270166769859),(914,64684320570944889677881480),(916,1004420374849577106),(918,1099007515789123762),(920,8191322758109472342169),(922,1099007515789009059),(924,4685914397519326462002),(926,108208232837426736717086790),(928,208923316928604),(930,1720477324451766366),(932,986391685037899923),(934,210015244501051),(936,1035950524204638402),(938,990912328102273171),(940,8892402627248079315142),(942,604173378862733952191225413783),(944,1085496718316462281),(946,11363464597822077575204),(948,73751264213560905069519000),(950,3800470677031586553897),(952,1116992771199557683),(954,1148538315932745878),(956,8670960626971994333380),(958,2039892),(960,93090424327065194845323289),(962,15705358435),(965,8634067138824306417818),(967,968374537346662553),(969,8117553787416043864223),(970,131955221184670),(971,1071985918091944099),(972,1121530461124223145),(974,927846539149631651),(976,75262569062031781012930706),(983,98967321780281),(984,1004423127856693410),(985,6863008542919232012345),(994,8892375589155761365145),(996,1058448178758901927),(1009,113261375897684),(1016,109963646017594),(1025,927851486079336520),(1026,762599174861420613754975330354),(1061,100067638714425),(1062,100066833408057),(1063,8523301092793580413097),(1064,968389381894627481),(1065,8560329705973257412771),(1066,15717511561167955824869380),(1068,14462598659850004201478),(1069,1582191371073917402547305542893572),(1070,1040453574143393993),(1071,1144050657008746559),(1072,9408897944465281007823),(1073,3383607),(1074,14094456518573059727454),(1076,129207314702506),(1077,1099007517198532786),(1079,1103503968926556361),(1080,999920078253678739),(1081,3481959),(1082,522472963416333114554352582802),(1083,131404995747998),(1084,1121520566123536562),(1085,1085495069048692899),(1086,1071985917487964323),(1087,1603335349118509092),(1090,11806195463340117188633),(1091,1121496924677259414),(1092,1720444882482872351),(1093,3137879),(1094,195719982514212),(1095,169328482099236),(1096,3383679),(1097,207266465431614),(1098,31132348864501445294366740),(1101,1030031100196445177233518551090),(1102,210021687222334),(1103,118211594150038),(1104,3416445),(1105,109963377582134),(1106,8523395679382683541654),(1108,1121500773102297238),(1109,210015244378174),(1110,136902688022697),(1111,8191322758108935610527),(1112,8080529691030267969683),(1114,25703686199),(1115,572023679438274616),(1116,14698602646),(1117,572023680512278584),(1118,3416373),(1119,11843079942089057124372),(1120,113262516822174),(1121,8781695141208057897161),(1122,196819494158374),(1125,3394471156330082484260),(1126,1720444883556876367),(1127,23892639749),(1128,1414164371814653978),(1129,136904768397465),(1130,210015244501047),(1131,69826371092539),(1132,1071985919501590726),(1133,999917328669417622),(1134,1071984270166999079),(1136,14362288133),(1137,8523224525002509672598),(1138,8781690634858308944030),(1139,118211393167510),(1140,6789226075724801400982),(1141,71939646596776409353797790),(1142,9187383865151929393302),(1143,1071983718196175011),(1144,1076469725167837367),(1145,995413729310507164),(1146,70126220762173494508462216),(1147,1663173),(1148,945824577172218334003654164486),(1149,11363577188362316300313),(1150,25502122037),(1151,11437260579666835972118),(1152,38387453335714659312222246),(1154,11437247068867953836054),(1155,9187577530382810521764),(1157,9187302805307043135638),(1159,1085495067505197167),(1160,1035952722691031239),(1161,11363464596172608708628),(1162,1058467972988494019),(1163,210015244574767),(1164,130857656180938),(1165,3449191),(1166,210563859537958),(1168,15504007314),(1170,100065961246871),(1171,66526627987512),(1172,25703448636),(1173,855787295844245658),(1174,208913383776309),(1175,210015244632123),(1176,8781695141208057520291),(1177,860257355937202232),(1179,2832521350336371129901869305836789131648417938),(1181,1144036913717919918),(1182,71032767728592055201939643),(1183,8818561578617231671459),(1184,73751264213560904868102295),(1185,11585127268431583174682),(1186,8523251547150365376681),(1187,196819964190758),(1188,1058466873409683663),(1189,999917328870744259),(1190,122060489285782),(1191,1058450378654703779),(1192,8560226109437798326425),(1193,999917328870596767),(1195,12080865429),(1196,193132549993065121718393159684),(1199,855785096552505507),(1200,11437481256048577101871),(1201,208913383727133),(1202,1071985919098740941),(1204,15532428756830967447588),(1208,129208120205519),(1209,1071985919098839247),(1210,8781690634858913194150),(1211,112712626897052),(1212,1071985917487866029),(1213,11437260581316170539046),(1214,999917327796682898),(1215,15435849812),(1216,93090424327065744601022489),(1217,38387010757986372278476850),(1219,152284239626244),(1220,206716306628649),(1222,176480139853886),(1223,7932955736791659724953),(1224,999917328870596761),(1225,8485961683952426270748),(1226,1720444882952609823),(1227,572023679438274601),(1229,14351949740946371952644),(1230,1144013269855313977),(1234,1099002568590778546),(1235,1040449725517078678),(1236,8523364151435908800665),(1237,1144016572148334655),(1239,8892402627248079429833),(1241,193132549993065123368197554182),(1242,2089303612203088261587729672962052),(1243,25388475337673277540794372),(1246,1030031100196445177233719885879),(1248,10920972421984172711944),(1249,1414164371814653994),(1250,1099007515788984483),(1251,1099002568590680211),(1252,16107880569),(1253,1693493109143355513),(1254,873798943896707223),(1255,134705074331846),(1256,16107765881),(1258,1333096279584350225),(1259,163830319898661),(1260,11437526295343385591830),(1263,1121530463204597913),(1264,131405465313438),(1265,8892389116999288766630),(1266,1720444883556851791),(1267,72845197051658138817970329),(1268,574474002033287802400930152614),(1269,1044945627757691016),(1270,41376886793488085464959554867162308762),(1271,1103512766361591983),(1274,229253677752355),(1275,231452701007907),(1277,855786745484386458),(1278,1144006672784990245),(1280,7010591510958326538409),(1281,1085495067035615368),(1282,113261375897751),(1283,209463542431794),(1284,210470661903407706784609124356),(1285,1724175668055334951589790106042372),(1288,16711581748),(1289,69825297350715),(1290,8781695141208057634991),(1291,70126220762172394527023240),(1292,11437553313642615029798),(1294,1720444880804896791),(1296,28186476597),(1297,7748194932568920649095976520384518),(1298,1121530463137497257),(1299,1039908018682140691248810344452),(1300,10404224894390134603803),(1301,15705227385),(1303,16712114228),(1304,900818889641467956),(1305,963869284424654900),(1306,810731503931269172),(1309,999917328870793417),(1311,1103508917198708943),(1313,64685132308770366667554967),(1314,7010591510958125162646),(1316,119860459299015),(1317,860289794953273506),(1319,1035930177400258623),(1320,9408839380075791401135),(1321,1720477320760639572),(1322,139654083371063),(1323,7932955736241568293017),(1324,1085494517682479270),(1325,1144046259231162536),(1326,130857656017066),(1327,1058459173606678686),(1328,92369178271801),(1329,7933005280234777591958),(1330,8523224525002509721750),(1331,73751411801025943633633433),(1332,8892389116997744844969),(1333,71939646596776409353871518),(1334,127008827957394),(1335,855784546662473897),(1336,1040432131384615062),(1337,963883581633183830),(1338,8523364145386782736542),(1339,1040435979809628329),(1341,1085498917339250839),(1342,1076489519061254295),(1343,1148531167496462499),(1345,8781690634858913095846),(1346,72241878051680066983215262),(1347,1441185969377550368),(1348,13423018105),(1351,140203705950367),(1353,1022418282630906004),(1354,1148547113099706558),(1361,846823530906843139965606051862),(1364,7933005284633897877655),(1365,16107880531),(1366,120410684907682),(1367,129207784431791),(1368,990912328102305951),(1369,837753101695492154),(1371,927842140230459543),(1374,13758865594),(1375,136351656124469),(1376,117659019452473),(1377,206720401080441),(1378,206722548695161),(1379,196819494387719),(1380,15704465481),(1381,15705112697),(1382,120410684645538),(1383,8855365003568129261726),(1384,7896134300739042222165),(1385,73751411787513494880067732),(1386,117660227412026),(1389,8523364151433291284626),(1390,1144031966519083093),(1391,777501304935034428973220593690),(1392,1058450378587398298),(1395,63475763726756775992746132),(1397,9002835366218879410324),(1398,126458199482470),(1399,990912328102273183),(1402,113262516879511),(1404,5152326321579259692781848942305453),(1405,1035927978377003071),(1407,9003029039697641357499),(1410,510089936098419493731738828946),(1411,63477898215835742925337425651720830980),(1414,139654084345919),(1415,1040444774828761246),(1418,128655075303487),(1419,1143997876692525141),(1420,139648178307193),(1421,72543666730669564774277282)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2458786 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4dc216c5d30ff9 0x24e0498a18826f 0x270c2fb862b0309 0x171425a86d70c6e) (w 0x20f41118a4f1426 0x13fc38687830cfe 0x135425f84890daa 0x1fe2217c4d309a2)) (q (w 0x186409b842f09fe 0x10be1728a44826f 0x2192244c5410b6d 0x1cb22a0c8470c8e) (w 0xad44af875d159a 0x260a30cca6f04de 0x134c423464784c6 0x22b40d6467f826a))) (q (q (w 0xa8c00f875d01a6 0x192411f8243110e 0x284c41f84ad0c32 0x19fc13782e30f2a) (w 0x135425f85d30a82 0x1df409a84d309a2 0x174c41341ad89fe 0x6b65088a2f035a)) (q (w 0x10b40d685d31071 0x150627f8646835b 0x18661f6821100e9 0x1c5a323c50f1349) (w 0x19fe12d833d057e 0x1b562e0855f0305 0x9dc15a89ed0575 0x143c1f6855c8e2f)))) (q (q (q (w 0x1a862be820f0d42 0x7ba126c3ed0499 0x934361472d8a8e 0x46c570807b09d2) (w 0x9fc08e81b689d3 0xd5427441b78d42 0x1b0e13b890a8d43 0x166a3c1c5e906d5)) (q (w 0x24c33f485784b6 0xc4a049c25b057e 0xf9c1964867822a 0x5453f84e890db) (w 0x21b425544e9836e 0x220608e85a30aa6 0xada34ec69d0b75 0x36c47448839182))) (q (q (w 0x22664948864912f 0x229e1a6834f0f29 0x2802459c2bf11fd 0x1ec2463c277069a) (w 0x1ec627084e5002a 0xdf61e9837d13d5 0x232644388c11151 0x1ff246fc33d0551)) (q (w 0x231c3d844e389c6 0x23a64a687b185ce 0x16ea47fc27d1389 0x228445e865b100a) (w 0xcf415f889b100b 0x2812481c25b064a 0x23a4463886f01c6 0x11b23d8c2e70f62))))) (q (q (q (q (w 0x242612c88e981aa 0xc42436c86d0ab1 0x2a414a80b5816a 0x220427280e90026) (w 0x16a447f8043023a 0x7ba074c43b04e2 0x7240fc41ef8a86 0x220c4c741f9849e)) (q (w 0x17f2127c0db05d2 0xa56388874f0f0e 0x1e2c25e805f0661 0x95c03a8619031a) (w 0xc3c06b8393083a 0x1c5c18989fb08ae 0x46c03d8277069e 0x1ec03e824c84af))) (q (q (w 0x115c5708074849b 0x1a7220ec24d0236 0x1f5c2a1c25b057e 0x2ac412984fa8e9f) (w 0x1d3a129c15f00fa 0x2ec3c5c3150156 0x82400f874907f2 0x12b424b839311fe)) (q (w 0x1f403d858904a6 0x107412682570fd6 0x12943cb87929107 0x30a485c24d0236) (w 0x7c3a483f9065a 0x12ec1c988ff0412 0x220c48584970972 0x1ec2c4824d083a)))) (q (q (q (w 0x21d2061c83f00fa 0x7a24bcae1007e 0xd9a24bc4970f3a 0xba40ac47498292) (w 0x21d62d38b0510ea 0x115c25583eb114d 0x191c47f801f023a 0x12841fb488384ee)) (q (w 0x7c250c5a315c2 0xfac1fb490d8886 0x168c221890d114e 0x20fc13b86471106) (w 0x6e409183be921b 0x245425c83990aaa 0x48e00f850f07da 0x1b3432288b30fad))) (q (q (w 0x2ac05480c50b76 0x154c44083150e9e 0x21c42d48333095a 0x48c13f811d08ae) (w 0x110425040a991fe 0x17743cb41b98886 0x1104221801f0372 0x243441f87eb0152)) (q (w 0xc1c1c940a98186 0x6e61f680c3922a 0x15fa183c3930a09 0x48c00a83b5043e) (w 0x87e43889490a0a 0x48a1ccc25b0f01 0xe4c307894f082e 0x191c24e8496876b)))))) (q (q (q (q (q (w 0x134413b86db138e 0x2c6a1dfc0a909aa 0x229c1df893d0a22 0x9dc05484d10c8e) (w 0x1b0c46082b4877f 0x20fa24bc27705ce 0x13fc41c43bf877e 0x10a43eb825b0b36)) (q (w 0x206c43288270db2 0x1de4029449d8fd6 0x16dc392854d03e6 0x191c1ca84f109ea) (w 0x1ea4177827109aa 0x2b7424e882708ee 0x2a425f83bf1036 0x229c4fd4053907e))) (q (q (w 0x9c405a41f384ee 0x7cc44c849d062a 0xe4c3ca881b15ba 0x12fc02984ad092a) (w 0x14e05484d509a2 0x14c054c1370359 0x8643d040538b5e 0x24ac1868115023a)) (q (w 0x174c02941ad84e2 0x6a4433820080a7 0x82e13e820b03e7 0x115c03f81b900ee) (w 0xefe13f88b0872b 0x95a250c4d50839 0x1a9441f425789aa 0xba415981d90322)))) (q (q (q (w 0x76a278c79904ee 0xcc427d8191082e 0x7640c78187031a 0x1c5c15d811502f2) (w 0x134420c845701ce 0x9dc27882570f2a 0x23fc03b40e78f32 0xc4c08e8875031f)) (q (w 0x1fc13b820f0c8e 0x14c073883f00f6 0x134428780c281cf 0x1c3c00f40c387d6) (w 0x13441f584570186 0x30e41f84a10f2a 0xbc438f84f90e49 0x60a0edc547008e))) (q (q (w 0x1dc0f98511127e 0xc0e22b89150606 0xe4c20b8869031d 0x63e22b820f0606) (w 0x253c186830b003d 0x63e1078457031e 0x20fa181c6d310c9 0x211c18184bf031e)) (q (w 0x1fc073805303b6 0x1f5a061c0c300f6 0x206c3d48b0d0582 0x29a073c8270fd6) (w 0x110c1fb40c38186 0x220c0c7c3eb0b46 0xd343ca82770c8e 0x1e54268883f069e))))) (q (q (q (q (w 0xc2e061834f069a 0x1a141b1807f03b5 0xb020edc04705e2 0x1fbc3ed87ad064a) (w 0x1f5a160c81f1056 0x39e18580e7064a 0x1694389878b0621 0x12b41c982090aae)) (q (w 0x46c0b385891216 0xcc625f836300fa 0x1d4c38a867f0fad 0xcc455784fd0f12) (w 0x211c41384290606 0x39c0ed87eb1036 0x20fc02980c30616 0x30c45680528187))) (q (q (w 0xe4c26a850481cf 0x76e5578af906c6 0x2c141c883e303c1 0x34c07b84fb09a2) (w 0x107c14b8941053e 0x6b4196832b0972 0xb8c13882b3056a 0x191c0c7405380a6)) (q (w 0x229c41f82710aa2 0x39c061825700a6 0x1d5432483f680a7 0x884324801e81ef) (w 0x20fc25c83e70eaa 0x39c06181ad065a 0x110c30c8aee81cf 0x76c21183630726)))) (q (q (q (w 0x2d20c7caaf15f2 0x1e542ee823b10da 0x47444084d109aa 0x63c288850f003e) (w 0x14c073883f04e2 0xc42029c5d30186 0x14c05440c3817e 0x21a400f40538b5e)) (q (w 0x1aa41c9810111fe 0x11a404484ab023a 0x14c26781350876 0xe643d440a9907e) (w 0xc5432188bd01cf 0x96c19980b50552 0x47406a83f9057e 0xc243f582dd04fe))) (q (q (w 0x10ec47f8883003e 0xebc1d5883f018a 0x11a440d87d70152 0x133c09a843b08d6) (w 0x220400f40a980a6 0x20fc13885a90e6a 0x2a413885a90706 0x4d421d84690ba6)) (q (w 0x156a029c053099e 0x2a61c9820907d6 0x115c10081b9126d 0x82405488a7076a) (w 0x95c10f84bb0726 0x16ac2d0859f0b3a 0x27840d1410180a6 0x8440c183930152))))))) (q (q (q (q (q (q (w 0x115c2508123043e 0x2784105418f83b6 0x87c4a781830152 0x76c22b84a10246) (w 0x167c2ce8101031e 0x20fc02985ab0b42 0xacc17487288203 0x83c4f083bf0576)) (q (w 0x48e1a685a113de 0x2b743ca849d107e 0x40425f84d109aa 0x406029881b0b56) (w 0x252427b82ad02b1 0x167c173870b056a 0x27841ca41598b42 0x1e5410789ef061a))) (q (q (w 0x25220c7c5a10b3a 0x255c0ac818f0152 0x16ac2cf859d001a 0x2a602982570202) (w 0x229c4a48af90725 0x14c2cf859d0152 0x18425c85048153 0x8042bf801e8203)) (q (w 0x115c08a80970372 0x4042d0859d001a 0x2a40ed800d8b3e 0x14c2d5859f0b3a) (w 0x127c07b4097907e 0x83c0ed8313092a 0x16842cf859d0246 0x2a626a84d10f2a)))) (q (q (q (w 0x20fa07bc2e7118d 0x25e02980970152 0x2a607b8a05092d 0x20fa04bc5d3012d) (w 0x3de26785ab001a 0x3dc43b8555107d 0x224255811b0b3a 0x25c267859f08d2)) (q (w 0xc3207bc5d300a6 0x1e7437b81a903e6 0x167421a87b101c6 0x4062d585a10b3e) (w 0x343c28903108d 0x363f584cf0b3e 0x3441f8af9060d 0x16ac517859d1036))) (q (q (w 0x21bc2cf846b0202 0x25c02984cf01ee 0x133c09a400d8ba6 0x14c517800d026e) (w 0x14ba006c5cf0b5e 0xeec02283bb0082 0x278429540458a7a 0x2a141f940538a5e)) (q (w 0x60c2bc8014812f 0x54021809681ef 0x115c20e8323002e 0x5c00a83c0812f) (w 0x48e13888788203 0x10602080430a5d 0x14b209ac2430b0d 0x4de02988c110ee))))) (q (q (q (q (w 0x56622084430081 0x63e207840b0ddd 0x211a02fc05f12ed 0xc542ab855f0d56) (w 0xccc30781a3895a 0x93425080750f26 0x340ac83070412 0x5c2bc855482b3)) (q (w 0x4dc22b804107da 0x139a020c00d02b2 0x566126807504fe 0x1e520d4c4ef03f5) (w 0x4a0d4c1a90af2 0x1040ac81a90646 0x11cc3464159801a 0x110c21d86b10d66))) (q (q (w 0x10429d81590882 0x68c1884041801a 0xccc09b811b094a 0x84413e800d012e) (w 0x107407b40978082 0x56636985c281ef 0x30407d41a38582 0x11402681a304a6)) (q (w 0x57c0b38333001a 0xa2c12d87ea808b 0x170c36c863d0fae 0x23b40ca81970582) (w 0x56442340c1838e 0x1142db82bd0182 0x59c199801d0032 0x306006813702be)))) (q (q (q (w 0x157c06082210659 0x46c18883150f2e 0x167c21d8137069e 0x3dc108827d012e) (w 0x139a04bc00d0082 0xcac09540c184fa 0x157c2938045032a 0x6408d83110f2e)) (q (w 0x1e74108827d003a 0x10ec29d853d01ee 0x3402080970182 0x542bc83f2808b) (w 0x30421d83bb008a 0x6400e80970a76 0x10641f800d0082 0x102022c2090aad))) (q (q (w 0x15dc4b940418ba6 0x1060068041107e 0x25e3d4847f1019 0x20fa020c5d30081) (w 0x174c00680410a12 0x14b2060c4d10083 0x2b3a07bc239047a 0x20fc19184d506f2)) (q (w 0x4ae00680c10082 0x4ac00a8323107d 0x20fa060c00d0182 0x30408d816b15c2) (w 0x14aa020c0410256 0x102060c411082a 0x24a42e040418ba6 0x4de43d80148257)))))) (q (q (q (q (q (w 0x1b120acc5cf0081 0x27a44a241a385de 0x1bc20d4c1cd05ce 0x72c29841ad8af2) (w 0x72e12885928373 0x1f620edc2e10569 0x1c7a0f0cabf1096 0x27543b141f3808e)) (q (w 0x11c0fc41fb8ece 0x71415d420185ca 0x87e0b385cc8417 0x182a0dcc53f0371) (w 0x203a110c2630636 0x11d43a1423d871a 0x9bc06b81da849b 0x167428686ca83b7))) (q (q (w 0x14241ac88e484a7 0x40212bca950aea 0x25c412b41018026 0x9fe2e8883e84af) (w 0x1faa14bc475104d 0x18dc26987fd0442 0x8863fe83351142 0x190c48280c51171)) (q (w 0x1fac13182c90442 0x160a110c43b0ffa 0x26ca154c0170026 0x2b42092c145024a) (w 0x281400980430eea 0x13a435087e3002e 0x88414b4145836e 0x9fc2e881451036)))) (q (q (q (w 0x6de2be83f0828b 0x10ec45c80e30201 0x5144e484d3036e 0x180a080c5d104fe) (w 0x21f455684ab0a9e 0x5161f5857b09a6 0x134c2f1825706b5 0x6de03f814500fa)) (q (w 0x9fc080814515a9 0x95e20c89508443 0x2b14115839705fa 0x3742f1813b00ba) (w 0x218202ec14509a6 0x1894256811f0b46 0x88402e86b71142 0x17613f8101036e))) (q (q (w 0x174269843b0a95 0x9fc08083eb028a 0x1742e8884480bb 0x37616387aa80bb) (w 0x207202ec5cf00b9 0x19145134101847a 0xa2c3418a18823f 0x1b4431e86450bd2)) (q (w 0xc9419e88fd144e 0x5162e988468277 0x6de0d281c503ed 0x27aa01fc03f01d6) (w 0x70c00a803f075e 0x1a01fc01d034a 0x9244ac400780ba 0x6a2075c36506ce))))) (q (q (q (q (w 0x8ae28482218a7a 0x8862d0859d0441 0x230211ec3250dd1 0xadc15a84db09ae) (w 0xace2cf85a11322 0xa6a160c3cb0099 0xb1e2d3843d0b8e 0x1faa09ec0db0279)) (q (w 0xb7658687d71166 0xc0e18b88bf0bdd 0xc0a183c16908d1 0xcf43f2430384b6) (w 0x26ac24c82ec8617 0xc5e45089bc85db 0x269c4d780d914f5 0x29437f83068663))) (q (q (w 0x11b2052c26f04e6 0xc1e060805302d2 0xcd64e7859d0b3e 0x36406a803f0085) (w 0x1a1a01fc04705d6 0x1c8c297885d0482 0x27ac1be801d06f6 0xf450142418766)) (q (w 0x5400b80130086 0xd6c1c7880286b7 0xf3c00a80170026 0x157c2aa82a886b7) (w 0xde621283d08553 0xaf416582b70d5d 0x4c15488bb0b4e 0x281400b801509e6)))) (q (q (q (w 0x1a0447b81df04b2 0x25f42a28379097e 0x11f453988030336 0x28141ad86b108ea) (w 0x5c0098043007a 0x4c00f83cf002a 0x1e52009c017002a 0x8f200ac0130ba6)) (q (w 0x5e19e82bf04b6 0xf6212854507a9 0x852021c2d1144d 0x66c28780d90242) (w 0x66e138843d0b52 0x1e403b80750029 0x2d41b1892a80eb 0x11aa03bc2710242))) (q (q (w 0xb8c14e4079887a 0x85603f836283bf 0x171212cc3590029 0x26da119c5c10466) (w 0x14008828b025a 0x10dc2f54011833a 0x218c10b851b037a 0xeac01f412d84c6)) (q (w 0x85e05e832e807f 0x26ba01ec0470079 0x6cc480428b8ada 0x263a154c55f0a5e) (w 0x14244f142cb85c2 0xd6e3438470865f 0xde62b8856f0029 0xdf60e68539065d)))))))) (q (q (q (q (q (q (q (w 0xe0e4158475103d 0x22ba1c6c4af103d 0x110403a438f82d6 0x9cc56d43918886) (w 0x11fc40743938b4e 0xe5654487ab103a 0x1bfc299838f1181 0xbfc1d98394871f)) (q (w 0x29605283928733 0x2a4a029c0c100a5 0x14c402481ed03d6 0x14dc1bc805313d6) (w 0x142404f883f0183 0x11a4236816900a6 0x6c1cc82ff072a 0x7b617a875c83d7))) (q (q (w 0x155c29987c90029 0x5a441f8a7d081a 0xc8c1f0801485eb 0xcb441f8a7d0aaa) (w 0x5a40f6859d05ea 0x19420f6c46908da 0xa840d58061072e 0x6c04f82750032)) (q (w 0xbd6236804908d2 0x155a0ebc1d70029 0x75c182883f14fa 0x640f682f50b3a) (w 0x6c04f80c104ea 0x11b4070846902d2 0x7ac29f82ff0732 0x22ec3d6409f872a)))) (q (q (q (w 0x12042e0881e8183 0x16c435a88910182 0x4d40b282bd108a 0x79429b855f0af2) (w 0x29b407280a500a6 0x135c26c809f002a 0x11b423484bf02d2 0x27e1ca82ff0732)) (q (w 0x27ac29781c70091 0x149c10f80e4814b 0xac41f40c183a6 0x14dc26c86b90182) (w 0x10f421f8075014a 0xe6417f809f0b46 0x29429b85d5072a 0x168c21e843f00ea))) (q (q (w 0x27c17f8399072a 0xedc18384688057 0x235c3ff409f8a16 0x29242ac40a59092) (w 0x396108814a8183 0x143c27383850aa9 0x157c15a80d300ea 0x17142e086d50666)) (q (w 0x155209ac9df04ee 0x35c00a807507d2 0x157c15a89ef01a6 0x17142e086d50666) (w 0x20fc13b81350b3a 0xd4c00a41358ba6 0x27d4005414b86aa 0x5a61788a248017))))) (q (q (q (q (w 0xc44186816306c5 0x1f403f8360838f 0x2061a6808083af 0x1d20f5c3251301) (w 0xa720f6c43f087a 0x1572061c2190186 0x11ac23785a30816 0x249400a84eb0af6)) (q (w 0xc3418881c702c6 0xd8c275846a843f 0x5ac23542f580fa 0x28418782f5002a) (w 0x16a428780750612 0x86410882a103da 0x16ac13882e3043e 0x284061829a8143))) (q (q (w 0x2d2050c5ab04e2 0x25e205fc271017e 0x143c074806107de 0x23fc2d4846d0356) (w 0xa7452e807f04e2 0x90c49280bf0542 0x83c05a830d069a 0x28605085ab04e2)) (q (w 0x156a05fc57712e9 0x30e2d18557081e 0x852074c2710621 0x12bc41841ab80fa) (w 0x15ac00a42158d56 0x18b4113421f8ad2 0x137c00a42a18bf6 0xc161778a6685eb)))) (q (q (q (w 0xa7217ac4dd05e9 0x1d2183c0bb05c2 0x1d32139c27304ea 0xce43fb42758982) (w 0xc3e071846e8613 0xd4e2bd857d0029 0xd560f68a5f14b9 0xe162e980971035)) (q (w 0x4ee12d82cd0275 0x4f621f82e90279 0x173c257813b108d 0x1d4c3c4881b0fd6) (w 0x174c21d88310e2a 0x4ee1c2804d027a 0x284409d85d30f81 0x7bc0b488388277))) (q (q (w 0x4ee1c2859f0276 0xba409e88970099 0x4f61c281ed0b4e 0x211a0f7c5971441) (w 0xedc39143858b9e 0xe662e9883e8727 0x194c47a821d035d 0x87619e87da835f)) (q (w 0x6be29e82e7035d 0xd7a173c8570fd5 0xe3a1dac6ff08ce 0x93c43b827904f6) (w 0x21441dc899102d6 0xed62c283b4871f 0x5ac1c785a5049d 0x264442883b9076a)))))) (q (q (q (q (q (w 0x238c0f6438f85d2 0xba406d838f0b4e 0x5d41aa883e871f 0x13d423783b90a4a) (w 0x5a402685b701fe 0x20fa0b4c59f0d8a 0x155c41f43b594fa 0x11941da8533031a)) (q (w 0x7b42d1816901b2 0xecc15488c282d3 0x211c52a813b0a76 0x1f5c12d85a30a32) (w 0xaf417787eb0b9e 0x25a209dc38f02d2 0x5a60cf8a27064a 0xaa6490852311d1))) (q (q (w 0x18f440d86ed1205 0x295415f8a27064a 0x4ec3c487530e2a 0xe3c3f587d7108e) (w 0x1ff418b8740876b 0x184c3e082c50246 0x226c356883e8247 0x11a43fe852504c6)) (q (w 0x12bc41884cf0082 0x206c52a82c50246 0xaa4423838f0fd6 0x234c30987c10276) (w 0x3545364123876a 0x48e2e781228277 0x1ff441f850903f9 0xc9407788310082)))) (q (q (q (w 0x1b342e788470fae 0x68c3eb41fd9036 0x11742e242a9945e 0x277c58686d305ba) (w 0x7f4322853b0e5a 0x11cc40682a90502 0x211c09188271036 0x100436342dd8b9e)) (q (w 0x130419d80ef0682 0x104149883108a6 0x1f0452d82cd033e 0x206c42387890ea6) (w 0x10631e83250502 0x1fac17382bf0dd9 0x18f416e80410442 0xaa4140832503fa))) (q (q (w 0x206c5558473101a 0x173c09188270a32 0x16243ce895e8083 0x139c10880c30aae) (w 0x48e13b86fb00ea 0x34e00c80d30e35 0x195c17d812506cd 0x19142b085630c6e)) (q (w 0xb140dd89010c86 0x1d4c3f584e304c6 0xce43e088390f12 0xb0434241fd8ffa) (w 0x73c49d88c908de 0x1e3c15a88e70e36 0x234c0fe80db04de 0x16f418d804101da))))) (q (q (q (q (w 0x1ff40cc87d705de 0x7f6257881a8333 0x66441384c11426 0x3441841998ffa) (w 0xe1402081990553 0x1c6c473879c8333 0x9dc17480db0596 0x3422284e68583)) (q (w 0xba415b871b0322 0x48c41f419184ee 0x10643ca401d803a 0xdec09083d10102) (w 0x1b2c00f80bd01f2 0x20fc1cd8551003a 0x4d436c867508c2 0x34c2e788470982))) (q (q (w 0x35c06285ab04ee 0x3441884310322 0xb0441382e907be 0xa4a00ec0410332) (w 0x117c2cb401f9416 0x1b34465863d13ee 0x20c421580ef095e 0xb340cf881b001a)) (q (w 0x1c5400e87d7064a 0x1f0402087890ea6 0xb1412d8168803b 0xaac06688c481a7) (w 0x99413386451236 0x13fc0a387390db2 0x17ec33c8486819b 0x3e62578899098e)))) (q (q (q (w 0x86403b807b038d 0xa7414d83050176 0x33440d80f9062a 0x9c4177800d1062) (w 0x158c0698a2f0fae 0x1d4c38a808b0ac2 0xf0c2d780ed0f12 0x1fac0dd82c50332)) (q (w 0x211c3e080411072 0x50200ec01d161a 0x173c00e4077823e 0x1040fe82a8803b) (w 0x336020800c80f7 0x10dc0b68631044d 0x6742cd85e9055a 0x232c36686d10156))) (q (q (w 0x96c15f88fd0a86 0x7743a98715064a 0x13fc0668831003a 0x1ee03d80411072) (w 0x7403d8a2f0e59 0x13044c8882680f7 0x9743fe8135097e 0x173c2cd8891108e)) (q (w 0x10ac07786cd0d8e 0x3419284ff1062 0x1e642cf8a2f1036 0x74178807b0fd6) (w 0x264200ec0411072 0x171441384bf027a 0x2244140801d0676 0x191404987eb0d8e))))))) (q (q (q (q (q (q (w 0x20e425788fd0d9a 0x10400688310856 0x1e243a988471036 0x1304551407b8e2a) (w 0xad44c780c5104e 0xccc19c87fd04ee 0x24c3f582e900f6 0x23f436686450cea)) (q (w 0x20e43c487530e2a 0x206c257842b003a 0x211c020800d1062 0x1184445813480f7) (w 0x36c41383a10982 0x2c3445487fd018a 0x203441c83330672 0x34418842b003a))) (q (q (w 0xbbc423881b0082 0x2642066c07b0fae 0xc5426b8307058e 0x22841a780ef049e) (w 0x171450986d70ffa 0xb2c3c782ef095e 0x20c44238473104e 0x74406881b001a)) (q (w 0x20fa07cc26f0082 0xef4209818d0aba 0x11bc2d181ed0112 0x3e425f899100f2) (w 0x1f5c51780db0f1e 0x334239882700f6 0x10400e880d1036 0x634061883e80f3)))) (q (q (q (w 0x6942a640cd83da 0x169c2d1819501f3 0xa7c10b829a823f 0x47c10381890422) (w 0x7b417780cd0b4e 0xd5407c893e819b 0xef423780d9002a 0x169c21e81ed019a)) (q (w 0x4b436340cd8b46 0x17fa07cc62511ae 0x1ff446b80f90ac6 0x31406a86fb00de) (w 0x131426380cd08d6 0x1e243a98715097e 0x209c03d87d7145e 0x20fc41c884708e6))) (q (q (w 0x20c425780790fd6 0x74406881b001a 0x66c03a406f8082 0x2ec07480e50412) (w 0x123c14e83050206 0xc543fe864d04e2 0x219444c8a130dae 0x209c03c883f00de)) (q (w 0x28bc3eb82ef08e6 0x12bc00e880d00f6 0x10400688311036 0x36c159401d908e) (w 0x762e7801c80df 0x234c3eb85cf00f5 0x44c03a401d803a 0x1614017807480f3))))) (q (q (q (q (w 0x33600e80a680f7 0x1ea206ac21d0f8d 0x90c1aa40f9803a 0x482089c1d706c2) (w 0x6c09040198032 0x24604880748037 0x1d208fc27b00e9 0x2ec03a411d823a)) (q (w 0x38607080748177 0x1d208bc11700e9 0x9e408f40758222 0x246208fc84f0223) (w 0x9bc16541218aea 0x20613b80808247 0x27a096c1ed0869 0x9e444b409f887a))) (q (q (w 0x4f621e894a826b 0xc0a0a0c2cf03d5 0x7b41ad4169857e 0x6462de88648313) (w 0x1da0cac5bd1131 0xb5c0754077857e 0x16542cc803281d7 0x984057828e8067)) (q (w 0x66e33782ba8333 0x1ffa0e3c3411111 0x12043f941eb88ea 0x136c06c86b8842f) (w 0xd540c680c2843b 0x1ae40f68a7d0a66 0x142410e83b310ba 0x142419887fc831b)))) (q (q (q (w 0x12043cd84630ff6 0x1ecc45d42278fe6 0x14fc2af82430576 0x7b402988ef03a2) (w 0x89c4d385a30b4e 0x135c26c80151002 0x1e6c10e83b3097e 0x1fea0e8c7f30902)) (q (w 0x12043cd81d1031a 0x9041e9418d8fe6 0x22b4024853b0766 0x26440e486868093) (w 0x17ea0e8c1ed0f1e 0x27d2113c4070452 0x1f72019c19d0066 0x47c115419d80de))) (q (q (w 0x90618a83688457 0x9e4137804b035d 0x8840d4822b13be 0x10b40f541a98a7a) (w 0x7ae3f981af8fea 0x8860f583b30669 0x8ae21682c90ffd 0x1fea127c5d10ff9)) (q (w 0xeac07180e10b1e 0x167c43789cf08d6 0x9ee19280ee84f3 0x1cdc3f980570bf9) (w 0xd0445086f90ede 0x12fc46685c50466 0x1adc35a889104f2 0x8843fc824f1002)))))) (q (q (q (q (q (w 0x10b43ff87fd0b62 0x85c3cd42798fba 0x1ffc13c82bd033a 0x215428b4217885a) (w 0x99c3f980731412 0x237c26681bb037a 0x11ac1cd80c50d2e 0x218c3a284bf139e)) (q (w 0x1adc35a86911122 0x8ac17684ff0b96 0x1dbc39b8217054a 0x167c21687ff0df2) (w 0x8843fc824f1002 0x131c28f41bd83d6 0x17142638b0683d7 0x279445083a500ae))) (q (q (w 0x1fcc3fe85d11002 0x1af435a88731122 0x1be43b787370d6e 0x6f428c80070fee) (w 0x6743cd41bd885a 0x1fcc23a84810fea 0x6f42d882bd0456 0x6ba0cec42d0ffe)) (q (w 0x1fe421687ff031a 0x10a0c6c7f3033a 0x96c1a5419d867a 0x6343f841af8586) (w 0x16a0c6c42d0ffe 0x6a02dc8cd0ac2 0x6200dc0a302c2 0x210200cc01b02c2)))) (q (q (q (w 0x1efc16c801b8732 0x6f62e988408147 0x85e3c38b07106d 0x7b2110c1ed08d9) (w 0x14a115c5a310a6 0x11b423480d90276 0x4dc07040538456 0x4de1db83b901c6)) (q (w 0x4ee1bc839301c1 0x7e40dc83c90b25 0x59c00a8379046e 0x47c29b894514ca) (w 0x88208fc1cd14b2 0x20fc29b83b30cb2 0x6e4071813a8373 0x20fc29b83b30cb2))) (q (q (w 0x6e620d83d48277 0x7e61bc88c10a61 0x174c420813b1455 0x11e409dc80b107e) (w 0x8ae41f85d31082 0xadc15d82bd1265 0x2094071855f0a52 0xe6442083790456)) (q (w 0x93e41f856d1086 0x8ac41284db061d 0x93a133c83f06f2 0x8ac41283b70222) (w 0x1bbc110424f84ce 0x120c4204221849e 0x1e9c1c9853504cf 0x20fc11080db01c2))))) (q (q (q (q (w 0x88612786ef0276 0x9e626b84db0029 0x384158850b0a65 0x174c2d9428f8dde) (w 0x12fc23382b7057a 0xccc1db8111107e 0x8841ab884303aa 0xaa62d1846a853b)) (q (w 0xa52156c52d026e 0xc0445585b90e92 0x1cc45088910bd2 0x16c435b86b50d82) (w 0x14d442042b18146 0xac641f85390562 0xd34421829d055a 0x20fc11181d506ae))) (q (q (w 0x88e1108333049e 0x38c12782a90a59 0xee4111801502d6 0x7b44a9424f8442) (w 0x540b5824f03a6 0x93e11083b90446 0x17a418085b906c9 0x92435b86c11142)) (q (w 0x1efc05182b10b62 0x93c29a85391082 0x541ac834f1086 0xee441f83330446) (w 0x7b444f42238442 0x92611180e306be 0x36c29a82670f4d 0x92433d82bb026e)))) (q (q (q (w 0xedc088813b107e 0x209209bc2230442 0x16c209bc1370456 0x1c0c4d7413b8146) (w 0x2b244058a2b0443 0x1fa446a84bf107e 0x4dc58a85c30abe 0x8ae125836a8447)) (q (w 0x4dc3f488b50445 0x88e13f8842826f 0x20dc09bc01b026e 0x92e25989628493) (w 0x9245638711042d 0x16ea10bc1370f0a 0xd043a4415d82ba 0x1484118851c849f))) (q (q (w 0xe6456488408463 0xa7626d895284cf 0xddc05d89cd01f9 0x6dc21287c507ae) (w 0x1fa43ea81b7808e 0x20fc15e82c905a2 0x4a154c2671016 0x2ec0ba81a50386)) (q (w 0x11c01f80fd01fe 0x16c2009c3ab075e 0x206424087a70552 0x202c41f813b0a8a) (w 0x8143ea403f84ce 0x179417282eb162a 0xdc414a40fd807e 0x23f41b680430682))))))))) (q (q (q (q (q (q (q (q (w 0x22842f28711064a 0x245c36085e90d6e 0x1e14124805b158e 0x224435e8873026e) (w 0x2c52021c03f0d6a 0x99c405883f036e 0x3f40ee80430faa 0x18bc0a4822a8087)) (q (w 0x23c03985f1052a 0x245c36085e90e22 0x92401f86b51122 0xc9c0b882a081fb) (w 0x10c14a87a7009e 0x2b1c02d80fd0682 0x1af443981370f0a 0x224448b86c10bd2))) (q (q (w 0x774124803f0d6a 0xb6c15487a68087 0x15c40c40438086 0x3f601f86b71142) (w 0x170c1b5855f0dc1 0x16c10b83410292 0x1e1402180a301fa 0x1af44398249026e)) (q (w 0x1b042f486b51122 0x202c41f8425007e 0x19dc10b404384ce 0x1c02d882f03d6) (w 0x228443988910086 0xfc35b86bd0d6a 0x16bc12481370f0a 0x1e41f81bd0446)))) (q (q (q (w 0x74201fc24315e9 0x9bc0ef4043826a 0x3dc04685928147 0x3de2d581a2811b) (w 0x1605c80050129 0x2a1a04ac0c9020d 0x2c3a064c34102de 0x7b4295852d0772)) (q (w 0xd3400a40fd8b46 0x4aa083c30d069e 0x155a09bc4af0982 0x7c2cb408d811a) (w 0x1b34130825f0c7a 0xb3419288fd1196 0x1304509401f833e 0x11dc07c413b895e))) (q (q (w 0xc54050883e8347 0x1da425e8333042a 0x16ac171812d0582 0x4b646b842d001a) (w 0x6f60b8832702b9 0x55c2b1833f0d35 0x2c342df812c82af 0x55c2fd85d9037a)) (q (w 0x13142578827019e 0x20e416b84c1098e 0x1e243e080f91062 0x3425f87530e2a) (w 0xfd2067c81b028a 0x28c05089470366 0x1fac18a883f1236 0x1704045812b0db2))))) (q (q (q (q (w 0x20e43e0801d0b56 0x28e0a28a13085a 0x4fc2a8821914b9 0x28418a819505c6) (w 0x28c2af883f019a 0x20c42578a13085a 0x51400685ab003a 0x29a050c0cf1036)) (q (w 0x12605080f70092 0xad2050c1ed0539 0x17aa051c165156e 0x1232053c50304d2) (w 0x3361d383ff0806 0x263a067c31b124d 0x3de137878f02f6 0x2a095c4b3124d))) (q (q (w 0x196c39086e50a02 0x614179400b84ba 0x2c30a86270216 0x19c032804f0c6e) (w 0xa42005c25d0cb6 0x196c00580af0a26 0x97418f84af117a 0x604161876a8017)) (q (w 0x10a4226877b051a 0x974240875f0016 0x12bc3bf88bd063e 0x4b628481a88017) (w 0xe6409681690ed5 0x974148819f0ec6 0x4b60068085063e 0x2cc3af85d30081)))) (q (q (q (w 0x2c3c6800d025a 0x24b445e84af0efe 0x1e42005c7771142 0x23ec07c40418b9e) (w 0x97445e831f1036 0x1ac08540f98ba6 0x10dc0be82f2825b 0x1c6442d413f8916)) (q (w 0x11d441041698eae 0x20c4077881a82f7 0x6564eb89c28303 0xc7c02e85d10301) (w 0x4fc21c41819142 0xc7c2dd863704ba 0x4b40c2413f9142 0x42c0a789c311a2))) (q (q (w 0x97422680af0cb6 0x15418f85bb0c6e 0x140ff84af1142 0x17dc30b86090c56) (w 0x18dc12e89f50bbe 0x16ec09780250016 0xc7c14888a1063e 0x1762002c25d117a)) (q (w 0xb54056875704aa 0x3e4005865b000a 0x16ec09780250eca 0x97418f82911142) (w 0x2c4c34005917a 0x2b407980b8815b 0x1d94002844d0132 0x22842dd812f004a)))))) (q (q (q (q (q (w 0x22f412e831f0522 0x12cc09f85f2800b 0xc7c2dd80270016 0x7fa012c0051142) (w 0x12dc012848b0006 0x18dc45e828d089a 0x144c32d85f70c56 0x9c450831f0b76)) (q (w 0xe12e800b000a 0x42c035814f0329 0x18dc12e81ff013a 0x17dc31585df0c2e) (w 0x1418f800b004e 0x49c289865b0916 0xce44e188d102fa 0x16ec002863704ba))) (q (q (w 0xc72002c8a1063e 0xc7c14085bb133a 0x3e442488bd1142 0xa005c181000a) (w 0x2124140800b133a 0xe0c080f9000a 0x162dd83270bed 0x1600284b30bed)) (q (w 0xe9a005c2090621 0x141c0da88c5080a 0x2660718a7c804b 0x1dca04ec5350f11) (w 0x1ddc04e878d08fa 0x27429b8788813b 0x79c0d9832e813b 0x2b62d886bd0bce)))) (q (q (q (w 0x2b2057c5d30f11 0x1e3416c8083013a 0x2763c48087015e 0xa52056c4810eed) (w 0x19c032804f013a 0x188c0fd409d80d2 0xb34192836d0cae 0x1dea079c1dd0502)) (q (w 0x1dcc3bb80f988e6 0x3d43af84890f1e 0x221c14f80c50156 0x6ec3b5826f05c6) (w 0x7a40f381970366 0x264c0438083010a 0x19c034804f013a 0x1834517876700ca))) (q (q (w 0x2ae07986570c46 0x76403f8239020d 0x9c448384bd030e 0x1dac19e804081eb) (w 0xc6c199876f01ea 0x2ac1b6808f062a 0x28bc3b3809d03ba 0x61c3c7404181e6)) (q (w 0x241c239877b01ee 0xaf404e81dd062a 0xb143b582d70ebe 0xccc09180f88157) (w 0x3bc36885e906d2 0x1ddc006877f0156 0x1d7c3b584890ee6 0x10415e82d7058a))))) (q (q (q (q (w 0x2140798767145e 0xdb2020c09d010e 0x1043c440ab864a 0x3ce2e887908083) (w 0x1d9a07ac0ad0f19 0x17a41fd878f0156 0x6ec3b581b30d82 0x16c435e85e703ce)) (q (w 0x21c04180410f1a 0x1a4027809d1326 0x3d2027c06500ce 0x13e027875f0082) (w 0x13a032c0ad0ebd 0x106020878d05b2 0x1dac3b3804307f5 0xb6c16482d10ebe))) (q (q (w 0x13e15e80410ec6 0x7b2033c2df0085 0x1a64a08469034a 0x10bc199898d011d) (w 0x136426b8791002a 0x7b40508991097e 0x1d8c17280db026a 0xfec032804f0082)) (q (w 0x19603a80628083 0x2141b5833d01e5 0x1043b5804f010e 0x1d606286b88083) (w 0x16c436085e90081 0x1e32020c789009e 0x18a020c041015e 0x82408b810d07ca)))) (q (q (q (w 0x11d439f404f8422 0x10c426084608107 0x173c3ad800d0e8e 0xec462869f0c36) (w 0x1d5c28c8039006e 0x8441e3400d8106 0x174c3a940838aae 0xec1688696810b)) (q (w 0x21e04287570072 0x1c9c39580430e65 0xaf416d82d90592 0xe401d86970eae) (w 0x21c397800d0e86 0x4d2006c0850eae 0x11d43ab403b85ca 0x14a043c73f010a))) (q (q (w 0x1cea029c53f0766 0xa2c3a9408f88fa 0x343a584d90e06 0x1d5c04780870e86) (w 0xaaa043c73f010a 0x21c3ad8037067a 0xde01c86b510c6 0xa3c0f6889d08e1)) (q (w 0xee43a983790dde 0xccc1a6834f002a 0xaa01cc00d0e96 0x343a580390246) (w 0x2244043875b010a 0xde01b87330d6a 0x157c25f8221011d 0xce43a985c30b8a))))))) (q (q (q (q (q (q (w 0x1d2c39f80850eae 0x1cdc35a8891001a 0xde043875b006e 0x179c01b80350e5d) (w 0x2143ab85b10d7a 0x934042875705b2 0xd639f80850eae 0x93201bc37914d5)) (q (w 0x1d2c23e873b00a6 0x1cfc0428757001a 0x1c9a006c0350e56 0x1d5c39f800d0902) (w 0x1434344400d810a 0xcc41d986bb08da 0x20ec2a087ec806b 0x1ffa01cc8490ffe))) (q (q (w 0x1db43f640858ee2 0x13fc41d87ff0f86 0x213406740879076 0x27602085d8811f) (w 0x17ca050c0410be1 0x10402840ab8082 0x2b602085f680a3 0x1b2057c0410bbd)) (q (w 0x1782036c00d0082 0x17ea079c00d0082 0x17fa07ac041001a 0x216207cc00d0082) (w 0x175a085c00d0082 0x342ed410d801a 0x1040068344822f 0x4b6006899a824f)))) (q (q (q (w 0x8209ac0411369 0x124a010c00d0082 0x100209fc00d0082 0x9520a7c00d0082) (w 0x3447c417d801a 0x1041d241818082 0x343024185801a 0x10421041958082)) (q (w 0x1042da41a9801a 0x10404941b5801a 0x342194093801a 0x74602088548387) (w 0x49600680410249 0x3ae006804101d5 0x77e00680410479 0x5e0068041002d))) (q (q (w 0x79e00680411411 0x1da008c0410021 0x34a03bc00d0082 0x2c1a069c041001a) (w 0x89a0f4c041001a 0x7a0fdc041001a 0x288a00fc041001a 0x6720ffc00d0082)) (q (w 0x5a2006c00d0082 0x10400241698082 0x1c1400b87ce800b 0x1060d18826802f) (w 0x17d20cec0850bd5 0xcb405a41318262 0x49609283668347 0x272102c35704b1))))) (q (q (q (q (w 0x34407d421583f6 0x18840e040d182ea 0x24742e140fb81f2 0x85e2e988308383) (w 0x6da041c5110105 0x7ec1b541b78a8a 0x56c0b080fe83f7 0x5861d881b882b7)) (q (w 0x1faa056c0ad0c65 0x4e400c41b98592 0x4e60c381d88033 0x720bec17d0a2d) (w 0x8cc08541878ba6 0x135c43741d983d6 0x5060cf81408433 0x122111ca0711f9))) (q (q (w 0x89e2e788ad0ba6 0x743d481410f81 0x1f5c47e86cd0c7a 0x89c0ac8217095e) (w 0x1cb407387ea8283 0xcf431440e78f32 0xa74054423384b6 0x167c10c82330fd6)) (q (w 0x1b34450863d01ce 0x5043eb88fd064a 0x85c25785cf028a 0x2a62e9822702b2) (w 0x102024c8ad0091 0x1ea2020c0a90ba6 0x51438a801d036a 0x1f5c020842d0b9e)))) (q (q (q (w 0x762e985cf0092 0x174c00e8187012d 0x5d406b80fe803b 0x11ac26b89108083) (w 0x94a024c5a308da 0x25e286850b0176 0x3d200ec01d0ef9 0x1da054c1eb13ca)) (q (w 0xec0f64077867a 0x7b4070846c81cf 0xecc29b8659013e 0xb640dd864081eb) (w 0x56624088148283 0x3ea0bac64d07b1 0x3ee27f88c50462 0x20520c3c27d0469))) (q (q (w 0x1e8c02181b582f6 0xb4416d87e50fa2 0x20cc2d885cb057a 0x10c3f24227842e) (w 0xaf416c82c90f76 0x16c4021c2171066 0x24a118c2171066 0x18f432280710896)) (q (w 0x1b244194071801a 0xc35b4093842e 0x174441a40938126 0x85c16888328467) (w 0x16c0f442358fa2 0x10c0bd423d89fe 0x85c41982db0f46 0x622021c815046a)))))) (q (q (q (q (q (w 0x1e8a0bdc6ef051e 0x1954032415982b2 0x824027801507c2 0x105400a404f841e) (w 0x22ea032c24302d6 0x12fc10b88330086 0x15cc41842358abe 0x8d611a883505ea)) (q (w 0x20d425f8893044d 0x89c4cb87ba844f 0x85c41982f5106a 0x1e8a113c333097e) (w 0x1b643c785e50cc6 0x1fdc049874d0fa2 0x85c419823f069a 0x85c45b88328493))) (q (q (w 0x9243f282c9049b 0x85c41988350666 0x1fc0b584bf09da 0x56203fc5c9044e) (w 0x12fc126830b0246 0x20d410b88330086 0x20ba0acc07f09b2 0x7b4236805f0182)) (q (w 0xaec11c81cf020e 0xc2413b84d7046a 0x9e425f824d0616 0x136441a804300fe) (w 0x41c00c831280bf 0x83c003401984ee 0xc240ac805f0032 0x1fc25f824d0616)))) (q (q (q (w 0x136441a84d704f2 0x85c41981b50086 0x20b403a88b28033 0xcf400680710c8a) (w 0x11f441088070466 0x205400c870908ea 0x85c41982c91062 0x6cc17589e680bf)) (q (w 0x5044ec82470f76 0x7fc0a4815506d6 0x157c110882d122e 0x6419e85c311aa) (w 0x1ad443188910592 0x1e8c11886c10bd2 0x201c23a88210902 0x205410b883308fa))) (q (q (w 0x20c402f87d10466 0x1e741cd819a80bf 0x7b4473846f105a 0x201c4c880db01ea) (w 0x120423e88210f46 0x24c3fb827708ea 0x1f9440a80191066 0x10c10b883100be)) (q (w 0x11bc335882c80e3 0x1e3c06d80f50366 0x11f441087a3100e 0x6441984750902) (w 0x20c402f87e5102a 0x1c43e88043042e 0x10e07389908033 0x17e0f682110185))))) (q (q (q (q (w 0x236a038c13d0d11 0x48c10280db09d6 0x1fe0a2884880eb 0x762049c42d0ffd) (w 0x259403140c193ca 0x39e13b886a8187 0x25a07ac511030d 0x17400c40978b4a)) (q (w 0x41e16d87ac80bb 0x2a5209ec0f30d4d 0x13c2aa414585ea 0x3743f6404f8aae) (w 0x7ca06ec01d054e 0x7404341558a8a 0x12440a88a28810f 0x7441d4159891a))) (q (q (w 0x61e00e87aa82d7 0x20720cdc01d0fb1 0x7441441b5803a 0x76600e880e839f) (w 0x21120f9c01d0b59 0x743f64205803a 0x85e00e8718841f 0x1752110c01d0f85)) (q (w 0x7417f4227803a 0x8ce00e8ade8463 0x217a11ac01d0b21 0x742a44239803a) (w 0x93600e86be8493 0x402129c01d04d9 0x741ca4101803a 0xae00e802a84ab)))) (q (q (q (w 0x4a052c01d0149 0x7401c4013803a 0x5a600e81688073 0x672042c01d0109) (w 0x740f0419d803a 0x5fe0bf8224803b 0x78606d82e5056d 0x1694088837f0ab9)) (q (w 0x10bc0f0823b0486 0x264442882790392 0x78606d803b03da 0xedc541806508e1) (w 0x299415c85a50222 0x129c00c4065839a 0xec0f68064844b 0x1ebc110403b81b6))) (q (q (w 0x32e065801a80cb 0x24a11dcacb0035 0xe7c10242438fe2 0x7c60f8820e84b3) (w 0xea133c1b90409 0x14240d6403b85ca 0x8062a28200835b 0x2a0a05fc509017d)) (q (w 0x14dc0b0426d8a16 0x9f62758a3a82c3 0x742145c9cb00fd 0xa40f34027804e) (w 0x6de17081b68053 0x85a07bc2e101ed 0xb3c06441d191c2 0xd602980348193)))))))) (q (q (q (q (q (q (q (w 0x42029c4c30129 0xbac00940018002 0x4e00480248023 0x62012c43b0031) (w 0xf9c00c40958722 0xa3e1f6801883cf 0x62148c4e10031 0x12e400c429587d6)) (q (w 0xa8625d8018853f 0x62153c4cf0031 0x135400c42a989a2 0xac62728018855b) (w 0x6208dc11b0031 0x43c00c4115822a 0x1e603c8018821f 0x6208ec11d0031))) (q (q (w 0x129400c41198232 0xad625180188567 0x13a00cc4a90031 0x26a401a404f8306) (w 0x14e0b78052806b 0x20acc59902b1 0x9e4021400184be 0x5dc15084fa8087)) (q (w 0x1e3c11f81228573 0xebc10c8068847f 0x47a034c279002a 0xb14110411f85be) (w 0x3ba10cc84d041e 0x5d215dc42b140e 0x253a0bac4af0856 0xafe0f6805f0296)))) (q (q (q (w 0xaa160c5d10fad 0x86c15782990176 0x63c525802d0a66 0x541a8840b07d2) (w 0x48454782f5028a 0xb628485750aae 0x8342c082e10461 0xb40ea835702ca)) (q (w 0x9bc28485750aae 0x25a016c27f0582 0x9bc17089cd14ca 0x33a04bc50d0a16) (w 0x206c16d8121895e 0x143457f41458f52 0xac4148801482cb 0xd629b8034831f))) (q (q (w 0x1c60f6807108d5 0x7620eac1030565 0x4a422c420d88e6 0x104c38f41298ce2) (w 0xa84031421b87aa 0xe041de427f853e 0x11cc0e7429188de 0xa7e26d84fa8533)) (q (w 0x19614082d300c9 0xad2150c1e70569 0x254154c2950552 0x45415942af84fe) (w 0xa542aa411580c6 0xac604a82b2852b 0x1cc20eac1d51285 0x79c03142c384f2))))) (q (q (q (q (w 0x126a162c555008a 0xb160c182c50a1e 0xa5628485770529 0x9e40f6809f0935) (w 0xc8c0f682c2813f 0x143449842c78306 0xb1601282c48597 0xd242b181bf0381)) (q (w 0xa3c2878554837f 0x7040c1811c8383 0xb4e0f3855a823b 0x7d40b3823706c1) (w 0x6940e2802f056e 0xce43fe402f84de 0xb6c0c541a5908e 0x47408d821e8317))) (q (q (w 0x7160f38019023b 0x11ac1db81650d11 0x9415a416588d2 0x4f609e8564846f) (w 0x2fa040c0810029 0x94c2bb83b902f6 0x9442e40bf869a 0x7b413c885c82f7)) (q (w 0x14241d986ef03ca 0x79404c86b883cb 0x2642bc82788133 0xa9c234409983ca) (w 0xffc24641e5804a 0x7843d74253898a 0x78411042d58316 0xb7616782cd030e)))) (q (q (q (w 0x9dc52b834d0085 0x46c15682b285c7 0xab604481e48237 0x10a173c1b705f9) (w 0x208c3d280438402 0xba621281548403 0xbbe287839b1211 0xaca178c4d7147d)) (q (w 0x4e43c742f3895a 0x944c84139847e 0x6c40e980f485eb 0xdf4073804503da) (w 0x5ea073c5670a12 0x1d8412a40f5854e 0x3f20bdc231000e 0x87429b803506f2))) (q (q (w 0x11f43e787cb006b 0x11aa07ec17b08ea 0x8ea0d8c2a7004a 0xbfe0bd8a2b006a) (w 0x74c088809510d5 0x14dc3ac832f075a 0x27a088c5670a12 0x159c29c81ad0596)) (q (w 0x274014817c813f 0x22f401980550332 0x262435b86911142 0x114c493417d833e) (w 0xdf40f88017064a 0x20ac382817d0f72 0x11d407e82d105fe 0x1bf40be87b4802f)))))) (q (q (q (q (q (w 0x11f400b8035013e 0x5ec17f80fd05a2 0x181c05c8912802f 0xeb405583250122) (w 0x4443ac824b0306 0xd62b385090e02 0x22f401a800d0fc1 0x1adc2f287f31142)) (q (w 0x1c043db89890c76 0x237403b40358f9a 0x159c01a837d0fc2 0xbf429b80070a12) (w 0x1c040bd80ed03e6 0x5c3e682d1103e 0x91444787e0806b 0x20643f9809f01ce))) (q (q (w 0x16c435b88bd0006 0x5c3e682d1006a 0x5e2e8817b03e6 0x6a01ac23901a5) (w 0x53c3634077802e 0x23ac0a1823501de 0x44450a84af0982 0x7cc03b85090ace)) (q (w 0x14dc214807f0a32 0x6d40e7847303b2 0xd41104077802e 0xd6107807f042e) (w 0xd4023835d07ad 0x1dc00d85090ace 0x11cc0ec8537084a 0x6d40cd817b039e)))) (q (q (q (w 0x12bc00f4077802e 0x7e06d82210362 0xd601a82170076 0x1dc01a809f0035) (w 0x5c0da819b02f6 0x15c0f440178ba2 0x21cc448805b03d6 0x1adc35e86b51142)) (q (w 0x1c16a80358b62 0x1bcc51a80db0362 0x1de3e983870fb6 0x157c1a582c50685) (w 0xae406a85c303fe 0x109422d87db054e 0x272048c7c7003a 0x24402b80b98152))) (q (q (w 0x22444318a35000e 0x6fc35b86b51142 0x1dc00e87c70b62 0x5c3e98a330de6) (w 0x6a203bca310fb6 0x1e94048c4ff00b6 0x21cc44888cf0902 0x1af435a85e50d22)) (q (w 0x2c5c0c585b10d6e 0x1a8a069c077002e 0x21cc44888cf0122 0x1af435a85e50d22) (w 0x5c22785b10d6e 0x6c206ac07705a2 0x1f9a073c0db03d6 0x3b43de8201001a))))) (q (q (q (q (w 0x233c0be809108b6 0x179434888731122 0x16c435b86bd0d6a 0x145a006c2d1002e) (w 0x1fbc01482e313fa 0x4b432d825b04c2 0xcc02a8801013a 0x1adc34888a10006)) (q (w 0x20f427f871d0b62 0x34c06a82d1001a 0x2022006c01700ee 0x19401a403388fa) (w 0x1f7c06d82e30362 0x13fc02d81e9035e 0x228402a8691119e 0x95423e82431022))) (q (q (w 0xc439889110c6 0xbf435b86bd0d6a 0x1dc00680330d92 0x5e4159400d802e) (w 0x94153842509f6 0x362e8800c8067 0xca4493812f0799 0x15616887cc806b)) (q (w 0x7940d888ff1551 0xdcc0a94065804a 0x2740f4813f021a 0x1934260824b028e) (w 0x27d411788a10006 0x71c09a80fa80ef 0x17d4098812f1226 0x204c03b88fd0e02)))) (q (q (q (w 0x8bc4508673117a 0x1af443986b51122 0x16c435b89f50e02 0x228412580b880ef) (w 0x1dc032822f0e02 0x196c12d82610fc2 0x1adc40c80030fe6 0x224435e887300b6)) (q (w 0x70a032c5b10d6a 0x1212000c47b0002 0x7a433e80010192 0x166401a8051013a) (w 0x22442f4805b00ca 0x1ad436088bd10e6 0x1c042d886b70d7a 0x174440f40018786))) (q (q (w 0x7cc02a8001006b 0x5c40b897f0f9a 0x4741794001801a 0xca41538025124e) (w 0x39c3f040558496 0x16c02a81e9035e 0x224443187f31032 0x1ad4450800310e6)) (q (w 0x1c042d886b70d7a 0x1f3412a82fd05a2 0x25fc0008035102e 0xca000c017001a) (w 0x12b425782a705ea 0xa2414381ee8007 0x19c4510400d88a6 0x6d4118800308b2))))))) (q (w 0xd612d820f0b32 0xff4290891b0351 0x7dc0aa839b0366 0x784023803d05ca) (w 0x65c0cf82210a8a 0x1fc0b584ff042e 0x55884a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16174710905),(1,8892299027961088811093),(2,222676606738436),(3,234),(5,8670816494189718904986),(6,3136252768095167733781),(7,7932955736791659724959),(8,70125630542933125896675481),(9,108210888596563415215185955),(10,13825851550),(11,16175128756),(12,990907380299677786),(13,1917048),(14,12215287865),(15,532369531447756012977165606916),(16,297260117878079506),(17,145140366901257),(18,14430134362),(19,234209173339127836),(20,382843903759581202),(21,15503630488),(22,140203236188212),(23,628929761796811337279447785608),(24,1720444884026613847),(25,8892321553657015500890),(26,596747853066339595367347544084),(27,72846340961487381234901150),(28,76775275885572453290459218),(29,1040449723704877209),(30,1085478024403820697),(31,131405465510039),(32,828762947421675656),(33,8892299027961089433753),(34,1071985919098577069),(36,1035952723295010966),(37,13423018121),(38,13423149193),(39,1071985919098577051),(40,27447754756),(41,15975290243231277899801),(42,2832522711465838751751768358709151436946972709),(43,25502064669),(44,96725281608434903836590109),(45,14094924830806597451855),(46,2089050),(47,1058464124093718715),(49,13691617436),(51,968374537346687129),(52,35727079606666592988227140770675753111),(54,222656339492894),(55,1103500118555287705),(56,999917328266444953),(57,207262103044125),(58,9408807862024956977305),(60,873787398689087578),(61,7932973754488771240105),(63,17046683768),(64,8670897558983346995354),(65,1071985916615352476),(66,102266796179507),(67,8486340043503918055506),(68,126457461932231),(69,572017632728244265),(70,596759038692835039703073423528),(71,819747499279089723),(72,8519557927927262401009396455219204),(73,12483231802),(74,14161297498),(75,1040456320774742169),(76,1058472920455127223),(78,26038468612),(79,8892389116448458743961),(80,26374012932),(81,69823066997088299727077529),(82,1144016567987454044),(83,227054654545955),(84,14353287334229588009006),(85,26575339524),(86,20468432900),(87,26910883844),(90,846779546229661850),(91,1878054926387961875),(93,873797844385079445),(95,71032915266500453622800504),(96,14463967798671845343323),(97,8781708649256885518492),(101,15704719417),(102,7018520887577743580537522093613122),(103,66526627979320),(104,7158066371160383324296),(110,12215058489),(111,968380583385489559),(112,968380584794800279),(114,1058449279075770522),(116,846779546430947482),(117,792305201483792364863974744068),(119,208913316880444),(121,224855362748446),(122,127008023060570),(123,69521167552051121539530905),(124,217708537167902),(125,886396200846194710691126198302),(128,13422755909),(131,1143997876692525113),(133,215509513912350),(135,87421711769690),(137,76775460483633527263805598),(138,67103500501872435883507802),(139,1769950939722170372),(140,873787398823305306),(141,990907379293085786),(142,1085496715363180634),(143,8892371085555127460009),(144,544985588395630648),(145,968378385771700377),(146,792305201483792373111385710616),(147,4685824310131736936452),(148,127242837098200336062226461),(149,544985586717884445),(153,130869614444426742494085140),(154,255041944849009797557095907332),(155,4685968440714855096380),(156,69521167552051121539555481),(157,572007186294284347),(158,499955638966009886),(160,4464575970687882436630),(162,1080947481573548091),(163,1720444882751512638),(164,210015244001311),(165,140201558532283),(170,596756620066324459212292563097),(171,69825900961833),(172,856739739850376759401481920540),(173,828749753013706888),(174,414365254605537312),(176,1085494517682479240),(178,73752998392171762340552857),(180,36270652577777240387076114),(181,15436021862),(185,1297054836638056472),(186,126039298403474340764672085),(191,53170945401783664391400823670744244242),(192,14093884485546027630622),(193,130857655820451),(194,14020097499906414469124),(195,10201530392),(196,7932991760090046677142),(198,16443195450),(199,122609976328282),(200,1720507011265716318),(201,8781708636061336715436),(202,3505286745255513014302),(205,12080578612),(206,15237848374478392541266),(208,1315079681179164706),(209,7527113854721564467354),(210,139654084378687),(213,139651869827254),(216,14429634650),(218,983124),(219,8892235967670567379097),(220,131953610137657),(222,414365254336880665),(223,69825901027375),(224,130857655885914),(226,72846451592403431766581338),(227,210015244443679),(229,8892402627796626940073),(231,14362280022),(232,1753093),(234,6369226327422735505283689461801015),(235,139651869827258),(236,13422755912),(237,855784546662342809),(239,38385682421260335827812356),(240,1058464122214359193),(241,13208440770560141221967),(242,14430027866),(243,129206375243866),(244,945894393560822947700879360004),(245,210015244476447),(246,14430134434),(248,14362787894),(252,72846340961476385917362334),(253,963214068725200084622234615838),(254,16106889307),(255,115457101651563058035015710),(257,1103512766361493677),(258,1966200),(261,7010587004609316020374),(262,109959216554069),(263,12214796342),(265,8892402627796626956457),(266,4095605053268169031684),(267,983045),(268,12215189561),(269,72241878047169870420320392),(270,1040449724912754841),(271,132507192090782),(272,11275272232),(273,441403346520547378),(274,999920077112557658),(275,2081008),(277,96725281468821115693760544),(279,1720571878760570927),(280,1753240),(281,94907539839257717953232922),(282,12080578621),(283,999920077985366106),(284,139650191523903),(285,1917128),(286,115465624213967641761775620),(287,968374537346736281),(288,1441255788768526368),(289,13423296570),(292,15533122346360974778418),(294,11438017253677828890665),(295,14094753694017871347743),(297,104576769284041344838918215),(298,1638552),(299,8560221605838170955929),(300,1966232),(307,16107618361),(310,1071983719337189542),(313,13020602547),(314,1720444882751512635),(316,14967038126),(317,208913316880437),(318,1148536116574019785),(319,14832468058),(325,206725233049726),(327,129206240960602),(328,69521425950599836773974166),(330,129208120107098),(331,131955757621333),(332,117655797932105),(334,118211594346655),(335,990910129481449631),(336,8670969634721139105882),(337,1071985917756203166),(339,14967038042),(340,1058466872805679194),(342,1035946125419937882),(343,1058459723429593178),(344,999920074428203098),(345,999920077649428570),(346,999920077649821786),(349,441402796966117426),(351,9408897941715964887227),(352,17114234932),(353,968389382431424665),(355,71939757277234804632805529),(357,1071984270166532259),(361,1058470171004715098),(366,8670938089176741388341),(369,968376736504160409),(371,72845676662503204417904761),(372,72846267097938897615003801),(374,139650460467263),(375,71032767692558307628884039),(376,134705678311631),(382,14362935417),(401,129208119943343),(406,112162871140533),(425,140203773485214),(442,128451984265228652957433923),(444,132507192058014),(446,1085496718316200105),(449,139652339056761),(454,139646433206363),(457,1071984270166909123),(459,13691822274),(462,139651399532665),(463,16107372665),(482,1032473126219815922666714988611),(516,1044957722989633672),(531,14832672962),(583,12765570287955625025562),(709,905323042246467737),(710,1720477324451766382),(711,1085496716638314654),(717,231453774987314),(741,25233924151),(754,3449209),(755,3481897),(756,3547457),(757,227055728476210),(764,119988027662287466500734994),(768,14130485214428430385174),(776,3186971),(783,3252517),(786,25502122043),(794,3383643),(795,3416379),(798,3449141),(799,13171245515396144726036),(802,3449143),(805,3383611),(806,3416411),(813,229254751731762),(814,3219787),(815,3252569),(816,126454038732902),(819,3252551),(820,3187019),(824,3449173),(826,3449175),(829,8523364145387386757278),(834,860288694569083016),(836,968380583385440407),(837,38387010726462824154325017),(840,3416421),(841,3449189),(842,3481957),(846,3394471156330082484244),(853,572017631990104124),(879,7748648061243099940566988172492855),(881,126457259958374),(883,130869614557032126341136409),(890,1085494518957334697),(899,1720444882751307807),(903,129206173786275),(914,64684320570944889677881480),(926,108208232837426736717086790),(928,208923316928604),(930,1720477324451766366),(934,210015244501051),(936,1035950524204638402),(961,1950092727270375456),(967,968374537346662553),(1026,126034132639502495969091634),(1062,100066833408057),(1070,1040453574143393993),(1073,3383607),(1081,3481959),(1083,131404995747998),(1086,1071985917487964323),(1087,1603335349118509092),(1090,11806195463340117188633),(1094,195719982514212),(1096,3383679),(1098,31132348864501445294366740),(1104,3416445),(1105,109963377582134),(1106,8523395679382683541654),(1120,113262516822174),(1123,842274297670394025),(1127,23892639749),(1130,210015244501047),(1132,1071985919501590726),(1139,118211393167510),(1144,1076469725167837367),(1145,995413729310507164),(1147,1663173),(1159,1085495067505197167),(1165,3449191),(1170,100065961246871),(1171,66526627987512),(1173,855787295844245658),(1175,210015244632123),(1181,1144036913717919918),(1185,11585127268431583174682),(1200,11437481256048577101871),(1213,11437260581316170539046),(1223,7932955736791659724953),(1224,999917328870596761),(1226,1720444882952609823),(1248,10920972421984172711944),(1252,16107880569),(1256,16107765881),(1266,1720444883556851791),(1268,574474002033287802400930152614),(1289,69825297350715),(1291,70126220762172394527023240),(1294,1720444880804896791),(1296,28186476597),(1313,64685132308770366667554967),(1319,1035930177400258623),(1320,9408839380075791401135),(1321,1720477320760639572),(1328,92369178271801),(1329,7933005280234777591958),(1332,8892389116997744844969),(1336,1040432131384615062),(1338,8523364145386782736542),(1339,1040435979809628329),(1367,129207784431791),(1369,837753101695492154),(1374,13758865594),(1376,117659019452473),(1377,206720401080441),(1385,73751411787513494880067732),(1386,117660227412026),(1392,1058450378587398298),(1395,63475763726756775992746132),(1397,9002835366218879410324),(1398,126458199482470),(1405,1035927978377003071),(1420,139648178307193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2458786 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x8d402a863f0a2d 0x96c107801b006a 0x6d40b584ff001a 0x18f4510400d8336) (w 0x145401483290526 0x9840da845108aa 0x40cd800d04be 0xc11c400d802e)) (q (w 0x2cc11a81df0d3a 0x66c10b8231030e 0x34000807f036a 0x1a3c22585ea8007) (w 0x13fc0cf888d112a 0x60c04a81c4806b 0x1474534855f0326 0x109c1cb869900c2))) (q (q (w 0xddc15d801b100a 0xf5c1cd823511ee 0x8842a28047007a 0x6d40cd8003006a) (w 0x5c000816b09fe 0x88a001c00d084a 0x66c001844908a2 0x5c0b584ff036a)) (q (w 0x88a001c00d0002 0x17aa006c4530896 0xa3434e8639088e 0x360cd8235001a) (w 0x96c10781e1003d 0x11cc0e7800d0036 0x85c00181d904aa 0x5ac27f81b50336)))) (q (q (q (w 0xe2e88001002e 0x1a5415786cf01dd 0x13fc00d85170e1e 0x102c1c481cb02d6) (w 0xf40aa83d70436 0x61c2a282e3008e 0x24c16682cf0442 0x66c12e82850506)) (q (w 0x740008017036a 0x8ca006c4250006 0x6c081811d030a 0x102c15d8427044a) (w 0x1b341fe84090752 0x55403f83d70c9e 0x1744023803d0492 0x8840c385450086))) (q (q (w 0x3411a82cd059e 0x6d40cd8217084a 0x400b816b09fe 0x6a006c003003a) (w 0x76423981cf05ba 0x6d4001801d001a 0x1f5c000c0010336 0x274413d80f48007)) (q (w 0x1adc4508475104e 0x400182d10b62 0x211c04888388007 0x1a444398891119e) (w 0x1adc35e86b50bca 0x363eb82d10b62 0x16c435b88a104f5 0x3402e82c105a2))))) (q (q (q (q (w 0x440d80010006 0x232000c001040a 0x159c28484250a6e 0x3606f846a8007) (w 0x2a404e83270255 0x5e2d886b51122 0x16c0f481270e0d 0xc84095401d89fe)) (q (w 0x224435e8873003a 0x249a00ec5b10d6a 0x1b4193863300b2 0x13fc02d822f047a) (w 0x1cc056822a803f 0x17a400f81490682 0x1af4439822f0d82 0x7e2d886b51122))) (q (q (w 0x46c08e82a90101 0x10e02280c2806b 0x11c4071858f01c1 0xaa415a8089051e) (w 0x12b4022c025054e 0xa74071829080ab 0x7b202cc07d09b6 0xa74071834f0416)) (q (w 0xd3c007405b84ee 0x18601282a0801f 0x52032c4cb1329 0x9fa036c11b0552) (w 0x20603680778412 0x23601282a71321 0x452048c3470e0d 0x94153827f00c2)))) (q (q (q (w 0x2b613e82c280c3 0x2002059c2810001 0x2e63fc86f9003e 0x1fcc00b808d1565) (w 0x8bc35b8691119e 0x1af443986b51122 0xa8c07040c38b62 0x6c410f83af0756)) (q (w 0x326012829d03ca 0x32402284ad019d 0x2340038259003a 0x1a4446780c3003a) (w 0xd92061c5b10d6e 0x1d34497824f042a 0x1b0403988910bd2 0x34e18d85b10d6a))) (q (q (w 0x35638687f9149e 0xcc02240c38186 0x12bc42380df811a 0x20040678007095a) (w 0x8f2061c0c3103e 0x1cc4398891143a 0x16c40a086bd0d6a 0x1fe437c87dd0172)) (q (w 0x233c06940b985da 0xbb42d886b70d22 0x25ea05cc0c30172 0x17a417c82fb02fe) (w 0x1cc31b80b710c6 0x16c435b86b50d82 0x13fc18d82630576 0x20f440f88010fde)))))) (q (q (q (q (q (w 0x2e606182ed0172 0xc6c19c824f03fd 0x8f419c80728187 0x2b5400e80c300ca) (w 0x22442f488cf045e 0x1ad4360869110e6 0x2e42d886b70d7a 0x7605c838301aa)) (q (w 0x72032c3371109 0x1d400040738ba2 0x22840fe874080eb 0x17405cc5b10d6e) (w 0x1ff200ec073003a 0xc643734073828a 0x2061c1050962 0x9d440940cf823e))) (q (q (w 0x356257881f0fe6 0x39e1bc82130029 0xeb407380bb01a1 0x11c01e8a1702c2) (w 0x4212853705d6 0x400e802b01a3 0xe001800681cf 0x1faa073c01d01ce)) (q (w 0x224400e87fd0dbe 0x3d642386b510c6 0xadc25681d30561 0x228406b81630e82) (w 0x2abc49d86b706c2 0x39c17080a30b62 0x7414a850904de 0x69406940a38002)))) (q (q (q (w 0xaa069c0e7108e 0x28e000801d0146 0x34e07380d30ff9 0x28e07380a3107d) (w 0x22443a0809901a9 0x16c435b86b51142 0x1c05180e7003a 0xecc07a85b08133)) (q (w 0x74284809901ce 0x2640e880d28133 0x39c05c4099800e 0x3204cc09900ba) (w 0x1bd41658a75031e 0x142401288d90726 0x26417e85390ace 0x2ec573400d803a))) (q (q (w 0x48c3c781d31182 0xa8c03c40a38002 0x5203cc1c1021e 0x18c10182070232) (w 0xaa031c1c100f2 0x1e6000801d011a 0x18c15984ad011d 0x79c13985a9031a)) (q (w 0xa542aa85570382 0x1e4000801d0a12 0x342b38025054e 0x3604c82fd003a) (w 0x34031c05d044d 0x101c114813c801b 0x294c19c874d06ca 0x189404884af0b72))))) (q (q (q (q (w 0x1ad4448801d0a32 0x228412186c10bd2 0x3404c85b10d6e 0x74090881e803b) (w 0x174400680990486 0x7405c800c803b 0xbc070400d800e 0x29c401d826d0096)) (q (w 0x7600082df039a 0x164a015c02b0001 0x239a017c41b0ad2 0x95401dc00100d2) (w 0x1e616d87a480d3 0x19c12a80c90195 0x1ea047c00d0002 0x11a41b780e30226))) (q (q (w 0x42c1cd811708de 0x131c065891b01f6 0x1b341358269097e 0xaec50985630ac2) (w 0x13fc25786ab0b76 0x1e6c3cf83390636 0xa9415e82db0dd6 0x23c006810703ba)) (q (w 0x4006806700f2 0x8c400082e700f3 0x19c17e407980f2 0xf24479829e811f) (w 0x11bc05e8abd00b2 0xd840af868508d6 0x1bc575829b04f2 0x4e411f812301b6)))) (q (q (q (w 0x1eda02cc00104de 0x164560409185b2 0x3415e807914c2 0xf42a2801080f3) (w 0xb2445140118002 0x26606e884d0022 0xb240f840b9801a 0x1e405c800d017b)) (q (w 0x740eb803e80f3 0x40678a7714e2 0x36c45280a2803b 0x75c49d81d303da) (w 0xfe4c7823f0f1e 0x3415e801d14c2 0x76000826f00f2 0x59c0fc80971485))) (q (q (w 0x29dc53881d713d2 0x9bc29c80cf039a 0x1e400e8ac10002 0x1a00ec00d057a) (w 0x213406e80a3813e 0x7403c80bd001a 0x19c14b401d801a 0x400e80799036)) (q (w 0x2e400e81b88173 0xb6c3d440b9801a 0x2e600680b9003a 0x2e400e82d90f81) (w 0x9bc01f401d801a 0x174403c403f8002 0x7203cc001003a 0x1e413380b98ba2))))))) (q (q (q (q (q (q (w 0x26405e4079801a 0x1d416c87b48133 0x2134048847d1582 0x3600e800d00f2) (w 0x7402e80b900e5 0xb4c196400d801a 0x47410880e50a22 0xa9c11b401d8002)) (q (w 0x1b40f381a280bb 0x1e0a00cc0950032 0x164c360816d048e 0x86c2d884fb067a) (w 0x4405e875103e2 0xf41bb80d1036e 0x1514023842507ae 0xf41bb84270002))) (q (q (w 0x1514212804707ae 0x11d4008882a80db 0x2036c06d103e 0x233c00f4073811e) (w 0x16c435b86910dc6 0x77417e80990146 0x1b6036839d00e6 0x25c01b834f03b5)) (q (w 0xc9c11e40378a6e 0x7404a803480e7 0x342568007006b 0xd403b80e880eb) (w 0x16ec0038315023a 0x16c435b88a100ea 0x201ac001001a 0x2b0401a4037806e)))) (q (q (q (w 0x6201ac06d011a 0x1c00cc11d003a 0x1d60008271095a 0x2d407480950101) (w 0x1c18a811d003a 0x1adc45080750b76 0x213400682710b62 0x1b401a801d8002)) (q (w 0x4138801880eb 0x205c0ab80168033 0x12bc38087b70122 0x1de0f5823c802f) (w 0x1af435a88731122 0x7442d88927064e 0x1e600b8ac115da 0x263c06d800f14c5))) (q (q (w 0x417082710f1e 0x20403c83828103 0x1d4036800d006e 0x8c4e085c2806f) (w 0x17b457d87bd0302 0x7ac19380a1047a 0x233c426892701da 0x1a442f388731122)) (q (w 0x5c35b86bd0d6a 0xc011c84d0b62 0xdcc0ac408d8786 0x13fc30b80cd0cb6) (w 0x20f439e80af0cca 0x21cc02b80030142 0x12bc23a88a10c9a 0x207c35b86bd0856))))) (q (q (q (q (w 0xdc046871d0516 0x3417b83c300ea 0x19ec0c4403780da 0x21f411d407583a6) (w 0x9e4237808910ee 0x263c06d823f001e 0x34138807901ee 0x1d203cc00105c2)) (q (w 0x1043c780db047e 0x1e400082e105fa 0x1b401a839d009a 0x5cc0fd4035806e) (w 0xcf446a861d0b86 0x1f840f580af013a 0x3b425784b30e02 0x1b8c0f580728083))) (q (q (w 0xbf2039c691119e 0x13c49581ab058e 0xc5403985090ace 0x740208927000e) (w 0x1af443986b7001a 0x1b042f486b51122 0xdc01a884d0b62 0xdc1ce800100da)) (q (w 0x6613f8018803b 0x200ec5d10039 0xb84000403585d6 0x10616f8000806f) (w 0x2027c1a70001 0x9c4000406d8656 0x1d605981a080e7 0x203cc29b0001)))) (q (q (q (w 0x2cc2fc408d9256 0x2465698000811f 0x9a04ac58b0001 0x3a400040278166) (w 0x2660918000812f 0x2051c0bb0001 0x6dc000406780ce 0x2e607b8000816b)) (q (w 0x2016c0b30059 0x4e400040b3847e 0x18e00e80628003 0x74006808113a1) (w 0x60c03889d08177 0x6442e184bf0abe 0xcf42e586b51122 0x2ec3f5800d107e))) (q (q (w 0x2f600e8847003a 0xd4c0a5815b15c1 0x11c03881830af6 0x744e84071806a) (w 0x2f426c80708197 0x74065883f001a 0xafc52880ac80e3 0xc54011884709b2)) (q (w 0xf0c038884d124e 0x20fc40d84af0196 0x2ec031800d00e6 0x17c00a4023803a) (w 0x32c13c821d10ba 0x74006883f0646 0x744e440238046 0xb6c00f401d8046)))))) (q (q (q (q (q (w 0x5400e80688047 0x1044638073001e 0x8c40b400f801a 0x8e00e879f103e) (w 0x12043d6801f0f49 0x1a444678023003a 0x3c06e8ac30d6e 0x7411881dd003a)) (q (w 0x7e00e8258801f 0x25a007c00f0ba2 0x474030806d0412 0x5c1c6400d801a) (w 0x8e00e8660802f 0xc9c01180771631 0x1ad444886bd10e6 0x16c435b8691119e))) (q (q (w 0x745308017124e 0x74118800d001e 0x1744003801d073e 0x3600e802b003e) (w 0x1cc08e800b0031 0x52005c01900da 0x3410b400f8076 0x23dc21382b4802b)) (q (w 0xf402383d706ee 0x75200bc4250a8a 0x284c36b84ad0c6e 0x83c049831b0e8a) (w 0xab402e4019801a 0x192c0a88942803b 0x18942b086c7032a 0x6400e84ad014a)))) (q (q (q (w 0x941538017037e 0x19c10780850576 0x5ac27f807f08b6 0x340da80930636) (w 0x3405a820c802f 0x284116810a803b 0x1b6402b82f90b1a 0x1b1c26584c90c9e)) (q (w 0x2140ce80390492 0x5c0e78429003a 0xce418d816b09fe 0x540da807f0126) (w 0x2840854017801a 0x158c26380c3003b 0x29450986d10ac2 0x24c18d84af01de))) (q (q (w 0x5400681b500fe 0x1fc02a8a12803f 0x7c04980070192 0x340b58017030e) (w 0x1ec0a183608047 0x7d40e081950392 0x9442af85610ac6 0x12b413f80a5009e)) (q (w 0x324025802301be 0x7c003807f08b6 0x10400b816b030e 0x9444874023801a) (w 0xe6256827f014a 0x8e00b80230461 0x109401985450071 0x24942384033801a))))) (q (q (q (q (w 0xa9c02e82b30112 0x5bc0ca4039804a 0x29401dc15d0ac2 0xcc0df8039095a) (w 0x116c15380250032 0x7c03f83390636 0x83c049816b030e 0x3400b802301ba)) (q (w 0x6434581ce8033 0x5c0c38023041e 0x5ac27f807f036a 0x16200bc00d0126) (w 0x4944a14019806e 0x19142b086370cae 0x864126808b0c86 0x55c19c831b041e))) (q (q (w 0x7e006816b0442 0x9ac01083dd0789 0x246c124888d03c6 0x1b6436b84510d26) (w 0x19a40e784290e9a 0x13fc03f84b5013a 0x8600a800d02d6 0x8426584c90215)) (q (w 0x73c0ab84b50142 0x3400a816b00fe 0xf741c583748043 0x19b4135813502d2) (w 0x1b1c0798249014e 0x158426586cd0d9e 0x840528a130c4a 0x13fc03f81570126)))) (q (q (q (w 0x340e7842902d6 0x6d409d8021802a 0x3b400f8019039e 0x5c110809300fe) (w 0xec5094019801a 0x32402284ad014a 0x1fc0ab83390636 0x6422d818705ae)) (q (w 0x24c00380170442 0x3aa00fc00d02d6 0x1b442b084c70bd2 0x12bc07780a51426) (w 0xce418d81b5003e 0x5ac00b82210126 0x5400c818700fe 0x122c0ff401f801a))) (q (q (w 0x1b64312894300ca 0x191445086370cae 0x83c12680870c86 0xce418d845b003e) (w 0x1fc0b581570126 0x88400c818705ae 0x6d200fc00d002e 0x7c00b82210042)) (q (w 0x78c0854021801a 0x12cc48d80530142 0x51c50986d90dba 0x7c0e780210982) (w 0x8840ab8019030e 0x1fc0498339002e 0x3400a816b09fe 0x34005801a802f)))))))) (q (q (q (q (q (q (w 0x9c01485168017 0x228405b826500ae 0x1b6436b86930b36 0x83c0ee84ff11aa) (w 0x340da842b00ce 0x99403a887e8033 0xc9c36682bb0d26 0x187c00a80a100ae)) (q (w 0x7640df80f90216 0x4400681b509fe 0x2c00c84c7098a 0x1fc0ee8067041e) (w 0x46006801702d6 0x6a005c00b002d 0x23c403c81770106 0x1bc13c80ff08de))) (q (q (w 0x26405c8001009a 0x20401b80b301b6 0xbba000c00d00e6 0x5d40c185210b46) (w 0x235436c86d71236 0x3e432f84868033 0x116c1e18019098e 0x6600684ff01da)) (q (w 0x5d415580c50091 0x235436c86d70c8a 0x57200fc00d00fe 0x15c19386cd0252) (w 0x7c263810b0142 0x6c2b080190202 0x8e40dd808b0abe 0x12bc000820f0432)))) (q (q (q (w 0x55c0da800b0856 0x5ac03f80110442 0x60068015002e 0x10402d88c7001d) (w 0x1ac115400f80e6 0x116430b80f10212 0x123c3198029015e 0x17a4132800500ae)) (q (w 0x166c450864d016e 0x1b6436b86dd0ce2 0x54257842b11aa 0x12bc0de801c800b) (w 0x131c26281bf002a 0x83c06e8239000a 0x1fc0da8255001e 0x7740c382f709fe))) (q (q (w 0x400b816b001a 0x1472002c00d0016 0x1b5c48d864d04a6 0x3e4f285610db2) (w 0x11fc04d8013011d 0xc9c0b880b10266 0x284333891b0b36 0x42c07c86cd0da2)) (q (w 0x5427f8341030a 0x23c00483da8023 0x123c0ac80098136 0x1b6436b859b0c9a) (w 0x184433480a9098e 0x28404e80ab0216 0xb5c0ab8011037a 0x13fc21584af001e))))) (q (q (q (q (w 0x31c3004011802a 0x28404e810b0152 0x4419e81bb037a 0x6d421584af001e) (w 0x14110815705ae 0x116c00081870016 0xbdc0b584ff00fe 0x60068015002e)) (q (w 0x91c04885e90481 0x28c2ce86dd02da 0x10c46a8725005e 0x1f412b83770306) (w 0x11c04a820f0472 0xd405a82e9007a 0x1514003801700e6 0x13040da847303b2))) (q (q (w 0x40e7807f0016 0x42af8231001a 0x8c405a8362800b 0x26c04681090286) (w 0x29a430b848f0206 0x1b5c05782490c9a 0xc418a83270db2 0x13fc2a28005026e)) (q (w 0x764212801705ee 0x12bc003816b08e6 0x1fc00584c1036a 0x540068001039e) (w 0x123c004848c800b 0x1b3436382490c6a 0x30407c81850cba 0x5ac46a81c7028e)))) (q (q (q (w 0x12bc0e784c10862 0x1182003c015001a 0x19b40a683db0746 0x123405080510216) (w 0x22843268057091e 0x1c36c86d70cea 0x141108157001e 0x10c426081b5095e)) (q (w 0xbdc00081cf0016 0x1fc0b584ff002e 0x62e8800d002a 0x364344858f0035) (w 0x7940d883b9076e 0xa002c00d0002 0x834000800781a2 0x340da8005039e))) (q (q (w 0xfa002c0010056 0x3401b8099017e 0x2e01580008013 0x76400580090531) (w 0x6c016837d0006 0xe00681b50002 0x6d446a81750dad 0x19144b04009801a)) (q (w 0x294312813d0d9a 0x428c8093010a 0x83c0da8005095e 0x592005c00d0006) (w 0x2c163805f05e2 0x2425f84c5098e 0x14242b3809f0432 0xac10780050036)))))) (q (w 0x34001807f0002 0x11cc00381d88007 0xac0da8003039e 0x62e8800d0002) (w 0x800d0409 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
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
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h50 h52 h54 h58 h59 h61 h62 h64 h106 h112 h114 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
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
  have u118 := (R u54 Z2753 54)
  have u53 := (R u62 (R u54 (R u50 Z2758 50) 54) 62)
  have u56 := (R u62 (R u54 (R u50 Z2764 50) 54) 62)
  have u38 := (R u62 (R u54 (R u50 Z2770 50) 54) 62)
  have u22 := (R u62 (R u54 (R u50 Z2771 50) 54) 62)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4089,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1032,(R u7 Z1974 7),Z3386⟩,⟨(R u71 (R Z314 u69 69) 71),Z1269,(R u44 Z2239 44),Z3735⟩,⟨(R Z579 u108 108),Z1457,(R u57 (R u50 Z2496 50) 57),(R Z3917 u106 106)⟩,⟨(R u1 Z806 1),(R u65 Z1681 65),Z2850,Z3998⟩⟩,⟨⟨⟨Z35,Z4123,Z35,Z35⟩,(R Z1105 u118 118),Z2049,Z3501⟩,⟨(R u65 Z399 65),Z1320,Z2320,Z3820⟩,⟨(R Z628 u69 69),(R u62 Z1491 62),(R (R Z2618 u52 52) u59 59),Z3939⟩,⟨(R Z866 u22 22),Z1754,(R u121 Z2934 121),Z4022⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4159 u53 53),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1155 71),(R u121 Z2107 121),Z3572⟩,⟨(R Z472 u106 106),Z1378,Z2394,Z3864⟩,⟨(R u70 Z679 70),(R u32 Z1544 32),Z2690,(R Z3958 u106 106)⟩,⟨Z919,Z1798,(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z4044 u56 56)⟩⟩,⟨⟨(R u70 Z279 70),(R u57 Z1226 57),(R Z2196 u59 59),Z3627⟩,⟨Z516,Z1404,Z2419,Z3897⟩,⟨(R u71 Z723 71),(R Z1584 u96 96),Z2823,Z3980⟩,⟨Z953,Z1881,Z3328,(R Z4066 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4107,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1039,(R u71 Z1993 71),Z3417⟩,⟨(R u71 (R u70 Z342 70) 71),Z1277,Z2276,Z3756⟩,⟨(R Z601 u5 5),Z1468,(R u121 Z2525 121),Z3921⟩,⟨(R u65 Z824 65),Z1693,Z2857,(R Z4007 u56 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4129,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1120 7),(R u57 Z2067 57),Z3522⟩,⟨Z417,(R Z1345 u59 59),(R Z2327 u125 125),Z3830⟩,⟨(R u6 Z644 6),(R u62 Z1500 62),Z2639,Z3944⟩,⟨Z892,Z1773,(R (R (R u121 Z2945 121) u123 123) u125 125),(R Z4028 u56 56)⟩⟩,⟨⟨⟨Z188,Z4166,Z188,Z188⟩,(R u32 Z1168 32),(R u44 Z2119 44),Z3579⟩,⟨Z481,(R u32 Z1382 32),Z2399,Z3874⟩,⟨(R u7 Z694 7),Z1552,(R Z2694 u114 114),Z3962⟩,⟨Z929,Z1832,(R u128 Z3247 128),Z4049⟩⟩,⟨⟨(R u7 Z287 7),(R u57 Z1234 57),(R (R Z2217 u108 108) u123 123),Z3661⟩,⟨Z525,Z1411,Z2424,Z3902⟩,⟨(R u71 Z730 71),(R (R u32 Z1611 32) u64 64),Z2835,Z3984⟩,⟨(R Z977 u52 52),Z1890,Z3339,(R Z4072 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4112,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1048,(R u71 Z2002 71),Z3441⟩,⟨Z368,(R Z1294 u58 58),(R Z2301 u61 61),Z3776⟩,⟨Z612,(R Z1479 u125 125),(R u121 Z2532 121),(R Z3929 u53 53)⟩,⟨(R u65 Z834 65),Z1720,Z2904,Z4013⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4136 u56 56),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1129 7),(R u57 Z2076 57),Z3547⟩,⟨Z434,Z1365,Z2336,Z3839⟩,⟨(R u6 Z653 6),(R (R Z1533 u96 96) u126 126),(R Z2645 u123 123),Z3948⟩,⟨(R Z897 u114 114),Z1778,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4033⟩⟩,⟨⟨(R (R (R u6 (R Z264 u5 5) 6) u22 22) u38 38),Z1202,(R u44 Z2128 44),Z3613⟩,⟨Z501,(R u32 Z1388 32),(R u112 Z2410 112),Z3879⟩,⟨(R u7 Z701 7),Z1573,Z2742,(R Z3970 u53 53)⟩,⟨Z937,(R Z1847 u108 108),(R u128 (R u112 Z3298 112) 128),Z4054⟩⟩,⟨⟨(R u71 Z302 71),(R u121 Z1249 121),(R Z2222 u123 123),Z3710⟩,⟨(R u44 Z540 44),Z1421,(R u128 (R u112 Z2469 112) 128),Z3906⟩,⟨(R u32 Z751 32),(R u1 Z1644 1),Z2839,Z3988⟩,⟨Z992,(R Z1901 u69 69),Z3373,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4118 u53 53) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1089 70),(R u112 Z2042 112),Z3458⟩,⟨(R u1 Z377 1),Z1316,Z2309,Z3786⟩,⟨Z619,(R u32 Z1484 32),Z2594,Z3933⟩,⟨Z847,(R (R Z1745 u106 106) u114 114),(R u57 Z2928 57),Z4017⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4154 u56 56),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1148 71),(R u57 Z2083 57),Z3563⟩,⟨Z443,(R Z1373 u123 123),(R u112 Z2357 112),Z3860⟩,⟨(R u70 Z667 70),(R u32 Z1538 32),Z2680,Z3952⟩,⟨Z905,Z1789,(R u62 (R u54 Z3178 54) 62),Z4038⟩⟩,⟨⟨(R u70 Z274 70),Z1216,(R Z2142 u58 58),Z3619⟩,⟨Z507,(R u32 Z1393 32),(R u112 Z2414 112),Z3883⟩,⟨Z709,Z1579,(R (R Z2750 u118 118) u125 125),Z3974⟩,⟨Z947,Z1852,Z3318,Z4060⟩⟩,⟨⟨(R u71 Z310 71),(R u121 Z1257 121),(R u44 Z2231 44),Z3725⟩,⟨Z555,(R Z1450 u61 61),(R u128 (R u112 Z2481 112) 128),Z3911⟩,⟨(R Z786 u96 96),(R u65 Z1673 65),Z2845,(R Z3994 u106 106)⟩,⟨Z1002,(R u70 Z1949 70),Z3380,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4102 u106 106),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1034,(R u7 Z1976 7),Z3388⟩,⟨(R u7 (R u6 Z316 6) 7),Z1270,(R u44 Z2243 44),Z3746⟩,⟨Z580,Z1460,(R u57 (R u50 Z2497 50) 57),(R Z3918 u106 106)⟩,⟨(R u1 Z809 1),(R u65 Z1682 65),Z2853,Z4003⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4126,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1110,(R u112 Z2051 112),Z3510⟩,⟨(R u65 Z405 65),Z1321,(R Z2323 u125 125),Z3823⟩,⟨Z633,(R u32 Z1493 32),Z2623,Z3941⟩,⟨Z872,Z1760,(R u121 Z2942 121),Z4023⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4161 u53 53),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1156 71),(R u121 Z2109 121),Z3574⟩,⟨(R Z473 u106 106),Z1379,Z2395,Z3866⟩,⟨Z686,Z1547,Z2691,Z3959⟩,⟨Z925,Z1799,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4045⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z1229 57),Z2209,Z3633⟩,⟨Z519,Z1405,Z2420,Z3898⟩,⟨(R u71 Z726 71),(R Z1585 u96 96),Z2824,Z3981⟩,⟨Z957,Z1883,Z3331,Z4067⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4108 u53 53),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1041,(R u71 Z1997 71),Z3425⟩,⟨(R u71 (R u70 Z343 70) 71),(R Z1291 u58 58),Z2283,Z3757⟩,⟨(R Z602 u5 5),Z1471,(R u121 Z2528 121),Z3922⟩,⟨(R u65 Z828 65),(R u50 Z1701 50),(R u128 Z2890 128),(R Z4008 u56 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4131,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1124 7),(R u57 Z2070 57),Z3524⟩,⟨Z421,(R Z1347 u59 59),(R Z2328 u125 125),Z3833⟩,⟨(R u6 Z648 6),Z1512,(R Z2641 u123 123),Z3945⟩,⟨(R Z894 u114 114),Z1774,(R u121 Z2976 121),Z4029⟩⟩,⟨⟨Z189,(R (R Z1186 u22 22) u56 56),(R u44 Z2121 44),Z3589⟩,⟨Z484,Z1384,Z2401,Z3875⟩,⟨(R u7 Z695 7),Z1553,(R Z2695 u114 114),Z3967⟩,⟨Z931,Z1835,Z3257,Z4051⟩⟩,⟨⟨(R u7 Z295 7),(R u57 Z1235 57),(R (R Z2219 u108 108) u123 123),Z3663⟩,⟨Z526,Z1415,Z2425,Z3903⟩,⟨(R u71 Z732 71),(R (R u32 Z1612 32) u64 64),Z2836,Z3985⟩,⟨Z980,Z1892,Z3341,(R Z4073 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4113 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1051 u69 69),(R u71 Z2003 71),Z3443⟩,⟨(R u1 Z370 1),(R Z1295 u58 58),(R Z2302 u61 61),Z3778⟩,⟨Z613,(R Z1480 u125 125),(R u54 (R u50 Z2548 50) 54),(R Z3930 u53 53)⟩,⟨(R u65 Z837 65),(R Z1742 u114 114),(R Z2908 u118 118),Z4014⟩⟩,⟨⟨⟨Z88,Z4137,Z88,Z88⟩,(R u7 Z1130 7),(R u57 Z2078 57),Z3550⟩,⟨Z437,(R Z1370 u123 123),(R u62 Z2339 62),Z3854⟩,⟨Z656,Z1534,(R Z2646 u123 123),Z3949⟩,⟨Z898,Z1780,(R u128 Z3089 128),Z4034⟩⟩,⟨⟨(R u70 Z271 70),(R Z1210 u96 96),(R u44 Z2130 44),Z3614⟩,⟨Z503,Z1390,(R u112 Z2411 112),Z3880⟩,⟨(R u7 Z703 7),Z1575,Z2745,(R Z3971 u56 56)⟩,⟨Z939,(R Z1849 u108 108),(R u128 (R u112 Z3307 112) 128),Z4057⟩⟩,⟨⟨(R u71 Z303 71),(R u121 Z1251 121),(R u44 Z2225 44),Z3716⟩,⟨(R u44 Z543 44),(R Z1423 u96 96),(R u112 Z2470 112),Z3907⟩,⟨(R Z761 u48 48),(R u1 Z1653 1),Z2841,Z3991⟩,⟨Z993,(R u70 Z1938 70),Z3375,(R Z4079 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4119 u56 56) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1091 70),Z2043,Z3467⟩,⟨(R u1 Z385 1),Z1317,Z2311,Z3787⟩,⟨Z622,(R u62 (R u32 Z1485 32) 62),Z2607,Z3934⟩,⟨(R u50 Z849 50),Z1746,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4018⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4155,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1150 71),(R u121 Z2102 121),Z3564⟩,⟨Z450,(R Z1374 u123 123),(R u112 Z2359 112),Z3861⟩,⟨(R u70 Z668 70),(R u32 Z1539 32),Z2681,Z3955⟩,⟨Z907,Z1794,(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),Z4039⟩⟩,⟨⟨(R u70 Z275 70),(R u57 Z1220 57),Z2170,Z3620⟩,⟨Z510,(R u32 Z1394 32),(R u112 Z2415 112),Z3884⟩,⟨(R u71 Z714 71),(R Z1581 u96 96),(R (R Z2751 u118 118) u125 125),Z3977⟩,⟨Z949,(R (R (R Z1875 u5 5) u38 38) u53 53),Z3319,Z4062⟩⟩,⟨⟨(R u71 Z311 71),(R u121 Z1258 121),(R u44 Z2233 44),Z3727⟩,⟨(R Z575 u108 108),(R Z1451 u61 61),(R u112 (R Z2483 u108 108) 112),Z3912⟩,⟨(R u1 Z795 1),(R u65 Z1675 65),Z2846,Z3995⟩,⟨Z1003,(R Z1952 u118 118),Z3382,(R Z4085 u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4103,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1035,(R u7 Z1977 7),Z3390⟩,⟨(R u7 (R u6 Z317 6) 7),Z1271,(R (R u44 Z2245 44) u48 48),Z3752⟩,⟨Z590,Z1462,(R u57 Z2502 57),Z3919⟩,⟨(R u1 Z811 1),(R u65 Z1684 65),Z2854,Z4004⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4127 u53 53),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1113 7),(R u112 Z2054 112),Z3512⟩,⟨(R u65 Z408 65),Z1322,(R Z2325 u125 125),Z3824⟩,⟨(R u6 Z635 6),(R u62 (R u32 Z1494 32) 62),Z2626,Z3942⟩,⟨Z873,Z1763,(R u121 Z2943 121),Z4026⟩⟩,⟨⟨⟨Z163,(R Z4162 u56 56),Z163,Z163⟩,Z1158,(R Z2112 u106 106),Z3575⟩,⟨Z474,(R u32 Z1380 32),Z2396,Z3868⟩,⟨(R u7 Z688 7),Z1549,Z2692,Z3960⟩,⟨Z926,Z1828,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4047⟩⟩,⟨⟨(R u7 Z285 7),(R u57 Z1231 57),Z2211,Z3644⟩,⟨Z521,Z1409,Z2421,Z3899⟩,⟨(R u71 Z727 71),(R (R u32 Z1609 32) u64 64),(R (R Z2829 u53 53) u56 56),Z3982⟩,⟨(R Z975 u52 52),Z1884,Z3333,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4109 u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1043,(R u71 Z1999 71),Z3434⟩,⟨(R u71 (R u70 Z344 70) 71),(R Z1292 u58 58),(R Z2297 u61 61),Z3763⟩,⟨Z609,(R Z1476 u125 125),(R u121 Z2529 121),Z3927⟩,⟨(R u65 Z830 65),(R u50 Z1707 50),(R u128 Z2902 128),Z4009⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4134,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1126 7),(R u57 Z2072 57),Z3545⟩,⟨Z424,(R Z1348 u59 59),Z2329,Z3835⟩,⟨(R u6 Z650 6),Z1513,(R Z2642 u123 123),Z3946⟩,⟨(R Z895 u114 114),Z1775,(R (R (R Z2998 u106 106) u114 114) u126 126),Z4031⟩⟩,⟨⟨Z190,Z1193,Z2124,Z3591⟩,⟨Z493,(R u32 Z1386 32),(R Z2404 u48 48),Z3876⟩,⟨(R u7 Z697 7),Z1571,(R Z2696 u114 114),Z3968⟩,⟨Z933,Z1837,(R (R Z3263 u123 123) u125 125),(R Z4052 u106 106)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1237,(R (R Z2220 u108 108) u123 123),Z3670⟩,⟨Z527,Z1416,Z2434,Z3904⟩,⟨Z739,(R (R u32 Z1613 32) u64 64),Z2837,Z3986⟩,⟨Z985,Z1895,Z3352,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4114 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1053 u69 69),(R u71 Z2004 71),Z3445⟩,⟨(R u1 Z373 1),Z1307,Z2306,Z3780⟩,⟨Z616,Z1481,(R u54 (R u50 Z2560 50) 54),(R Z3931 u56 56)⟩,⟨Z840,(R (R Z1743 u106 106) u114 114),(R u57 Z2926 57),Z4015⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4139,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1142 71),(R u57 Z2080 57),Z3553⟩,⟨Z440,(R Z1371 u123 123),(R u62 Z2348 62),Z3858⟩,⟨(R u70 Z661 70),(R u32 Z1535 32),Z2678,Z3950⟩,⟨Z902,Z1783,(R u128 Z3096 128),Z4036⟩⟩,⟨⟨(R u70 Z272 70),(R Z1213 u96 96),(R u44 Z2132 44),Z3615⟩,⟨Z504,Z1391,(R u112 Z2412 112),Z3881⟩,⟨(R u7 Z704 7),Z1576,(R (R Z2747 u118 118) u125 125),(R Z3972 u56 56)⟩,⟨Z942,(R Z1850 u108 108),(R u128 (R (R Z3312 u96 96) u126 126) 128),(R Z4058 u53 53)⟩⟩,⟨⟨(R u71 Z308 71),(R u121 Z1252 121),(R u44 Z2226 44),Z3719⟩,⟨Z548,(R Z1426 u96 96),(R u128 (R u112 Z2471 112) 128),Z3908⟩,⟨(R u112 Z772 112),Z1661,Z2843,Z3992⟩,⟨Z998,(R u70 Z1940 70),Z3376,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4120 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1095 70),(R u112 Z2045 112),Z3472⟩,⟨(R u1 Z386 1),Z1318,Z2315,Z3789⟩,⟨Z625,Z1487,(R (R Z2615 u52 52) u59 59),Z3937⟩,⟨(R u50 Z854 50),Z1749,(R u121 Z2932 121),Z4020⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4157,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1152 71),(R u121 Z2104 121),Z3566⟩,⟨Z459,Z1375,(R (R Z2380 u106 106) u126 126),Z3862⟩,⟨(R u70 Z670 70),(R u32 Z1541 32),Z2682,Z3956⟩,⟨Z913,Z1795,Z3211,Z4042⟩⟩,⟨⟨(R u70 Z277 70),(R u57 Z1223 57),(R u44 Z2177 44),Z3623⟩,⟨Z512,Z1395,(R u112 Z2416 112),Z3886⟩,⟨(R u71 Z717 71),(R Z1582 u96 96),(R Z2752 u125 125),Z3978⟩,⟨Z951,(R (R (R Z1876 u5 5) u38 38) u53 53),Z3320,Z4063⟩⟩,⟨⟨(R u71 Z312 71),(R u121 Z1260 121),(R u44 Z2237 44),Z3732⟩,⟨(R Z577 u108 108),(R Z1452 u61 61),Z2488,Z3915⟩,⟨(R u1 Z798 1),(R u65 Z1676 65),Z2847,Z3996⟩,⟨Z1004,Z1958,Z3384,(R Z4086 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4104,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1037,(R u7 Z1978 7),Z3415⟩,⟨(R u7 (R u6 Z318 6) 7),Z1275,(R (R u44 Z2248 44) u48 48),Z3754⟩,⟨Z596,Z1466,(R u57 Z2503 57),Z3920⟩,⟨(R u65 Z821 65),Z1687,Z2856,(R Z4005 u53 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4128 u56 56),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1118 7),Z2060,Z3521⟩,⟨(R u65 Z411 65),(R Z1344 u59 59),(R Z2326 u125 125),Z3825⟩,⟨(R u6 Z642 6),(R u62 (R u32 Z1497 32) 62),Z2627,Z3943⟩,⟨Z882,Z1768,(R u121 Z2944 121),(R Z4027 u53 53)⟩⟩,⟨⟨⟨Z187,(R Z4164 u56 56),Z187,Z187⟩,Z1163,(R u44 Z2118 44),Z3577⟩,⟨Z480,(R u32 Z1381 32),Z2398,Z3873⟩,⟨(R u7 Z691 7),Z1550,Z2693,Z3961⟩,⟨Z928,Z1831,(R u128 Z3246 128),Z4048⟩⟩,⟨⟨(R u7 Z286 7),(R u57 Z1232 57),Z2214,Z3645⟩,⟨Z522,Z1410,Z2422,Z3901⟩,⟨(R u71 Z729 71),(R (R u32 Z1610 32) u64 64),Z2833,Z3983⟩,⟨(R Z976 u52 52),Z1886,Z3335,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4110,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1045,(R u71 Z2000 71),Z3437⟩,⟨(R u71 (R u70 Z345 70) 71),(R Z1293 u58 58),(R Z2299 u61 61),Z3775⟩,⟨Z610,(R Z1477 u125 125),(R u121 Z2531 121),Z3928⟩,⟨(R u65 Z832 65),(R Z1715 u38 38),(R u128 Z2903 128),Z4010⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4135 u53 53),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1127 7),(R u57 Z2074 57),Z3546⟩,⟨Z431,Z1353,(R u62 Z2335 62),Z3837⟩,⟨(R u6 Z651 6),(R (R Z1531 u96 96) u126 126),(R Z2644 u123 123),Z3947⟩,⟨(R Z896 u114 114),Z1777,Z3052,Z4032⟩⟩,⟨⟨(R u6 Z255 6),Z1196,Z2126,Z3593⟩,⟨Z496,(R u32 Z1387 32),(R u112 Z2409 112),Z3877⟩,⟨(R u7 Z700 7),Z1572,(R Z2697 u114 114),(R Z3969 u53 53)⟩,⟨Z935,Z1841,(R u128 (R u112 Z3296 112) 128),Z4053⟩⟩,⟨⟨(R u71 Z301 71),(R u121 Z1246 121),(R (R Z2221 u108 108) u123 123),Z3708⟩,⟨(R u44 Z534 44),Z1417,(R u128 (R u112 Z2464 112) 128),Z3905⟩,⟨(R u32 Z745 32),Z1640,Z2838,Z3987⟩,⟨Z986,(R Z1900 u69 69),Z3372,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4117 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1086 70),Z2005,Z3446⟩,⟨(R u1 Z376 1),Z1315,Z2307,Z3784⟩,⟨Z618,(R u32 Z1482 32),(R (R (R u50 Z2565 50) u52 52) u58 58),(R Z3932 u56 56)⟩,⟨Z845,(R (R Z1744 u106 106) u114 114),(R u57 Z2927 57),Z4016⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4153 u53 53),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1144 71),(R u57 Z2081 57),Z3557⟩,⟨Z442,(R Z1372 u123 123),(R (R Z2351 u38 38) u48 48),Z3859⟩,⟨(R u70 Z664 70),(R u32 Z1537 32),Z2679,Z3951⟩,⟨Z903,Z1786,(R (R Z3102 u108 108) u123 123),(R Z4037 u106 106)⟩⟩,⟨⟨(R u70 Z273 70),(R Z1215 u96 96),Z2135,Z3616⟩,⟨Z506,(R u32 Z1392 32),(R u112 Z2413 112),Z3882⟩,⟨(R u7 Z706 7),Z1578,(R (R Z2748 u118 118) u125 125),Z3973⟩,⟨Z945,(R Z1851 u108 108),Z3317,(R Z4059 u56 56)⟩⟩,⟨⟨(R u71 Z309 71),(R u121 Z1255 121),(R u44 Z2227 44),Z3722⟩,⟨Z554,Z1428,(R u128 (R u112 Z2477 112) 128),Z3910⟩,⟨(R u112 Z778 112),(R u65 Z1670 65),Z2844,(R Z3993 u106 106)⟩,⟨Z1001,(R u70 Z1944 70),Z3378,Z4081⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4122 u106 106),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1100 70),(R u112 Z2048 112),Z3491⟩,⟨(R u65 Z396 65),Z1319,Z2317,Z3791⟩,⟨(R Z627 u69 69),(R u62 Z1488 62),(R (R Z2616 u52 52) u59 59),Z3938⟩,⟨(R u50 Z860 50),Z1752,(R u121 Z2933 121),(R Z4021 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4158 u53 53) u56 56),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1153 71),(R u121 Z2106 121),Z3568⟩,⟨(R Z469 u106 106),(R u32 Z1376 32),Z2382,Z3863⟩,⟨(R u70 Z676 70),(R u32 Z1543 32),Z2683,(R Z3957 u106 106)⟩,⟨Z916,Z1797,Z3231,(R Z4043 u53 53)⟩⟩,⟨⟨(R u70 Z278 70),(R u57 Z1225 57),Z2188,Z3625⟩,⟨Z513,Z1403,(R u112 Z2418 112),Z3896⟩,⟨(R u71 Z720 71),(R Z1583 u96 96),Z2806,Z3979⟩,⟨Z952,Z1880,Z3321,Z4065⟩⟩,⟨⟨(R u71 Z313 71),(R u121 Z1261 121),(R u44 Z2238 44),Z3733⟩,⟨(R Z578 u108 108),(R Z1453 u61 61),(R u57 (R u50 Z2490 50) 57),Z3916⟩,⟨(R u1 Z804 1),(R u65 Z1679 65),Z2849,Z3997⟩,⟨(R (R (R Z1027 u5 5) u22 22) u53 53),(R u7 Z1971 7),Z3385,Z4087⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
