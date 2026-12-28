import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s2314781 : Store4 := (node (node (node (node (node (lf 286739) (lf 3691405347) (lf 122060220809414) (lf 140754603065566)) (node (lf 88520954912905) (lf 68723570860077) (lf 14966988961) (lf 3522871)) (node (lf 3422871587) (lf 13758963909) (lf 131407546245347) (lf 3539321)) (node (lf 129204227498147) (lf 14832738507) (lf 140203773485263) (lf 138550948364346))) (node (node (lf 1417373) (lf 11437260579666835849238) (lf 122610245001371) (lf 3162371)) (node (lf 120409073868947) (lf 8523341871) (lf 15772475619) (lf 3195211)) (node (lf 11544076450) (lf 127008023109831) (lf 7315742765) (lf 1245208)) (node (lf 7315365933) (lf 6375989319) (lf 141303419363565) (lf 139652339056726))) (node (node (lf 10403094675) (lf 8120639529) (lf 14832853149) (lf 3260685)) (node (lf 14832345237) (lf 1144019321196232862) (lf 128108608643271) (lf 3424613)) (node (lf 127005338443943) (lf 128106595131529) (lf 1135039063399170220) (lf 126455112319016)) (node (lf 3154468903) (lf 16174948559) (lf 203416228479026) (lf 139654620758136))) (node (node (lf 47832447049751) (lf 11584834533905444192282) (lf 14967070935) (lf 3178789)) (node (lf 14966579355) (lf 13356277955) (lf 136905372803273) (lf 3408241)) (node (lf 101716168335497) (lf 129206375243971) (lf 69826438291535) (lf 102266795671606)) (node (lf 1450033) (lf 14698569923) (lf 1711436585126035516) (lf 1450033)))) (node (node (node (lf 1597587) (lf 12282388643) (lf 999917328870719638) (lf 140203706269886)) (node (lf 828746454143238280) (lf 139100906021021) (lf 122060556337312) (lf 3522875)) (node (lf 11476983971) (lf 56630151028807) (lf 131407411962027) (lf 3391869)) (node (lf 129205167055019) (lf 15906513101) (lf 9372026984762366017742) (lf 126457259802696))) (node (node (lf 647199) (lf 855785096552530086) (lf 990912328639266970) (lf 3227907)) (node (lf 1286173) (lf 69823216672815) (lf 15772442787) (lf 3342673)) (node (lf 56627600613411) (lf 1646665) (lf 8389501005) (lf 117657945423896)) (node (lf 15906218155) (lf 14966989007) (lf 132507192074449) (lf 131956831289446))) (node (node (lf 14161207443) (lf 136901614297241) (lf 16980353229) (lf 3211535)) (node (lf 2214846491) (lf 4094107697) (lf 131407143297191) (lf 3424615)) (node (lf 127005875298467) (lf 1044949476249747592) (lf 62129856929871) (lf 139649252048936)) (node (lf 7449600047) (lf 1080978823360118984) (lf 15168323762) (lf 7449600047))) (node (node (lf 100615985504407) (lf 103916399583387) (lf 14967038159) (lf 3309863)) (node (lf 8191210140627843104918) (lf 13624729795) (lf 1117024664621465800) (lf 3359091)) (node (lf 8560081976655523119240) (lf 129207314768067) (lf 132507192090855) (lf 126456051843126)) (node (lf 62125695672361) (lf 14765670596) (lf 140754468831420) (lf 62125695672361)))) (node (node (node (lf 145140366901257) (lf 837769598262853778) (lf 8120770585) (lf 141304358969585)) (node (lf 10404224882845128286226) (lf 138551150084252) (lf 140752254009504) (lf 3547567)) (node (lf 8338730055520019054755) (lf 12027736546106405347394) (lf 1071986469458690218) (lf 3539325)) (node (lf 3288703019) (lf 8707854109071898132676) (lf 9372026984762097385646) (lf 138551887888456))) (node (node (lf 1695919) (lf 855784546461073558) (lf 68725718605853) (lf 3449251)) (node (lf 10805813403) (lf 140200551866551) (lf 195719646969892) (lf 3391835)) (node (lf 56628540137507) (lf 44535120437257) (lf 132507057873069) (lf 131951596797976)) (node (lf 12684992677) (lf 16040714443) (lf 132506789224625) (lf 131957099724906))) (node (node (lf 10268876947) (lf 136351858475160) (lf 1826911) (lf 3326223)) (node (lf 6375596055) (lf 1441185969646010400) (lf 1071984270166769830) (lf 3441003)) (node (lf 1035927981128999074) (lf 58829979623499) (lf 62129856897071) (lf 1753174)) (node (lf 16040468655) (lf 6107586579) (lf 17181909224) (lf 16040468655))) (node (node (lf 118209782210711) (lf 102816351084699) (lf 17114587295) (lf 3195179)) (node (lf 88521357631641) (lf 8338874188302428700867) (lf 1117024664621220008) (lf 3506547)) (node (lf 1400875) (lf 6241755211) (lf 140203907735783) (lf 138550679928886)) (node (lf 132503030849709) (lf 120960373522580) (lf 2089087) (lf 132503030849709)))) (node (node (node (lf 13423149193) (lf 30239992635415) (lf 12765570287955625001034) (lf 17249050873)) (node (lf 120409073885339) (lf 8523341883) (lf 811075) (lf 3342661)) (node (lf 1315075283132653602) (lf 127007486189767) (lf 1941613) (lf 3441023)) (node (lf 3288703013) (lf 6376005711) (lf 1657386792662171696) (lf 128657222615126))) (node (node (lf 1812127763) (lf 8120639543) (lf 16980353243) (lf 3211529)) (node (lf 10805813397) (lf 140200551833759) (lf 1612349146651181126) (lf 3342687)) (node (lf 10847144912193109418018) (lf 128107132035271) (lf 139104396091565) (lf 1376296)) (node (lf 1433647) (lf 1712209) (lf 9445818464106941382832) (lf 136355548954736))) (node (node (lf 1237015) (lf 32439015923739) (lf 69825364451359) (lf 3277083)) (node (lf 12819112095) (lf 1597507) (lf 132506789404841) (lf 3285391)) (node (lf 31339370061863) (lf 12175328513094859710530) (lf 61030076833871) (lf 1966192)) (node (lf 12819226791) (lf 1728659) (lf 208915598770268) (lf 12819226791))) (node (node (lf 1253401) (lf 846779546229620890) (lf 140202699579551) (lf 3359031)) (node (lf 2617548835) (lf 1459208065542299714) (lf 13355938164705535475754) (lf 3408249)) (node (lf 10994736874783114616866) (lf 6241755205) (lf 140203907735727) (lf 126456320278586)) (node (lf 131953275027628) (lf 5839052823) (lf 210015244501054) (lf 131953275027628))))) (node (node (node (node (lf 548899) (lf 3691405331) (lf 122060220809366) (lf 140754603065534)) (node (lf 101715631349909) (lf 8389107757) (lf 17248805025) (lf 3359035)) (node (lf 3422904355) (lf 112163609419970) (lf 131407546245323) (lf 3187075)) (node (lf 129205167038635) (lf 15906480331) (lf 140203773485231) (lf 139650460008506))) (node (node (lf 1679517) (lf 101717107957911) (lf 999920078253867210) (lf 3187075)) (node (lf 837756402579759250) (lf 8523341855) (lf 15504007363) (lf 3293515)) (node (lf 11544101029) (lf 963883583378350274) (lf 8389533805) (lf 100065759117336)) (node (lf 11879686315) (lf 7449862223) (lf 132507192107217) (lf 128657491050586))) (node (node (lf 12013707411) (lf 8120639513) (lf 1810637) (lf 3293453)) (node (lf 14832607389) (lf 1144019320927797406) (lf 131407277777063) (lf 3457381)) (node (lf 127005875314855) (lf 1044949476249747652) (lf 1957999) (lf 128654135607336)) (node (lf 4228243499) (lf 14027432137) (lf 1859795) (lf 139654889193596))) (node (node (lf 10256777031044749778962) (lf 105016045559963) (lf 14967070927) (lf 3309861)) (node (lf 12819095703) (lf 13624713411) (lf 136905372803241) (lf 3441009)) (node (lf 128105521160359) (lf 129207314784459) (lf 69826438291503) (lf 109963377180726)) (node (lf 3288719401) (lf 14698569875) (lf 141304224653533) (lf 3288719401)))) (node (node (node (lf 1597603) (lf 12282388627) (lf 8120885321) (lf 141304359002361)) (node (lf 828750302635278472) (lf 103916332482716) (lf 140752388325536) (lf 3350935)) (node (lf 12013854883) (lf 56630687899719) (lf 131407411765419) (lf 3416479)) (node (lf 129205167022243) (lf 14832738501) (lf 9372026984762366017710) (lf 128656283091016))) (node (node (lf 148439304618014) (lf 855785096552530070) (lf 999919527894007962) (lf 3326211)) (node (lf 2214830107) (lf 69823216672799) (lf 1053968771877191842) (lf 3408215)) (node (lf 30239724216359) (lf 44535120453701) (lf 8389500973) (lf 119856968712216)) (node (lf 11879686309) (lf 16040730831) (lf 141303419347177) (lf 136354877866086))) (node (node (lf 12013756563) (lf 136901614182553) (lf 16980353181) (lf 3244303)) (node (lf 2214846487) (lf 3825606689) (lf 1071984270166999238) (lf 3457383)) (node (lf 127005875364007) (lf 1044949476249731208) (lf 62129856929839) (lf 1490998)) (node (lf 11879702699) (lf 1728595) (lf 2039929) (lf 11879702699))) (node (node (lf 118208171548823) (lf 105015911276715) (lf 17114587351) (lf 3326247)) (node (lf 2214846489) (lf 14161600707) (lf 1117024664621465768) (lf 3391859)) (node (lf 8560118005452542083208) (lf 981897982156300482) (lf 140203907735787) (lf 128655075131446)) (node (lf 7583703081) (lf 120960373522580) (lf 140754468700348) (lf 7583703081)))) (node (node (node (lf 110512261243017) (lf 1499191) (lf 1794139) (lf 17249067257)) (node (lf 102815008792731) (lf 1564735) (lf 1859683) (lf 3178821)) (node (lf 1351717) (lf 118210990497987) (lf 1071986469458493610) (lf 3359103)) (node (lf 3020251173) (lf 1695823) (lf 1974385) (lf 139651399532616))) (node (node (lf 13825851550) (lf 1515577) (lf 1567303803656044572) (lf 3482023)) (node (lf 10537361557) (lf 140200551866543) (lf 1603340847549022244) (lf 3490139)) (node (lf 56628540203047) (lf 5436416009) (lf 139104127639757) (lf 136349643374616)) (node (lf 15906218149) (lf 14966972615) (lf 9445818464107210014928) (lf 136355146301546))) (node (node (lf 10537312403) (lf 136351858360472) (lf 69825364451415) (lf 3391763)) (node (lf 6375858207) (lf 1441185969645944864) (lf 1071983720075411622) (lf 3457387)) (node (lf 1035927981531652258) (lf 58829979639883) (lf 69826572574799) (lf 1785946)) (node (lf 11745452199) (lf 1761491) (lf 17181909176) (lf 11745452199))) (node (node (lf 819742003801809042) (lf 855787295844221098) (lf 140202699612367) (lf 3309867)) (node (lf 10805829785) (lf 1613893) (lf 1925227) (lf 3539315)) (node (lf 58827831877675) (lf 7315497035) (lf 132507192058063) (lf 139650191573046)) (node (lf 132503030849705) (lf 14765555860) (lf 69826438225983) (lf 132503030849705)))) (node (node (node (lf 368669) (lf 11437260579666835947558) (lf 12765561280206010400794) (lf 17249050865)) (node (lf 102815008776339) (lf 4228309039) (lf 811043) (lf 3211591)) (node (lf 95119098552483) (lf 127008023060679) (lf 7584194667) (lf 3473791)) (node (lf 4094042157) (lf 7449747535) (lf 1657386792661942320) (lf 131955757547606))) (node (node (lf 5570224147) (lf 31339772715033) (lf 14832853149) (lf 3178765)) (node (lf 12684894365) (lf 860289795624386718) (lf 1612349146651181094) (lf 3514795)) (node (lf 100616656707747) (lf 114912455614601) (lf 1135039063399416012) (lf 102265856147496)) (node (lf 3288719399) (lf 1513254010252525640) (lf 811091) (lf 138554572243056))) (node (node (lf 47832447000599) (lf 11584834534455804051498) (lf 69825364418639) (lf 3522847)) (node (lf 14966595743) (lf 4765294659) (lf 136904835915977) (lf 3309935)) (node (lf 10920724719606218145800) (lf 120410416455883) (lf 61030076833839) (lf 2031736)) (node (lf 16040452263) (lf 14698602707) (lf 208915598770236) (lf 16040452263))) (node (node (lf 88520954929301) (lf 855786745484361882) (lf 9371950412022486253726) (lf 3408183)) (node (lf 2885984291) (lf 112713432342723) (lf 13355938164705535279146) (lf 3424633)) (node (lf 102816082665643) (lf 7315628109) (lf 140203773485287) (lf 128655343566906)) (node (lf 131953275027624) (lf 12617996332616565440534) (lf 1720444884026638398) (lf 131953275027624))))) (node (node (node (node (lf 141841429446674) (lf 3959840803) (lf 118211594469526) (lf 140754602934462)) (node (lf 101715631349897) (lf 8389107741) (lf 17248788689) (lf 3391803)) (node (lf 11476967587) (lf 1630279) (lf 131407546245291) (lf 3219847)) (node (lf 102816082649251) (lf 14027432133) (lf 140203773452495) (lf 117661166649416))) (node (node (lf 1679533) (lf 105015777091735) (lf 999920078253867162) (lf 3195139)) (node (lf 981871590655615122) (lf 69823216705591) (lf 15504007331) (lf 3178833)) (node (lf 1368103) (lf 1035941177416278210) (lf 7584194605) (lf 102264782405656)) (node (lf 11611234469) (lf 14027448523) (lf 132507192107185) (lf 131956025983066))) (node (node (lf 10403111059) (lf 101717107875993) (lf 2072797) (lf 3326221)) (node (lf 8117414157133615939732) (lf 4228358193) (lf 128108608413863) (lf 3359079)) (node (lf 100617059360931) (lf 936859236700815496) (lf 62129856929895) (lf 136350717116456)) (node (lf 4228243495) (lf 16174948557) (lf 1859763) (lf 4228243495))) (node (node (lf 100615582834835) (lf 103916399648939) (lf 17114587355) (lf 3162407)) (node (lf 14966579351) (lf 14161584323) (lf 132506789159081) (lf 3457393)) (node (lf 6789194545579406164104) (lf 129206509461699) (lf 110620845065368920025317422) (lf 117659958689846)) (node (lf 7583703087) (lf 14161584277) (lf 141304224653501) (lf 7583703087)))) (node (node (node (lf 13020446866) (lf 12550824099) (lf 5839069209) (lf 141304359002353)) (node (lf 50031738724379) (lf 138551150198956) (lf 1153043565163184288) (lf 3408193)) (node (lf 15235080355) (lf 56630687883331) (lf 129207851638955) (lf 3441021)) (node (lf 837765199746654370) (lf 15906480325) (lf 8855513644349823500462) (lf 131954818023496))) (node (node (lf 1433759) (lf 828762948696850582) (lf 1810525) (lf 3350935)) (node (lf 6241394717) (lf 105015911309487) (lf 195720318304324) (lf 3424599)) (node (lf 56628003282983) (lf 5436416071) (lf 139104396091627) (lf 126454038577176)) (node (lf 12685025453) (lf 13893198023) (lf 132507057856721) (lf 138553901154406))) (node (node (lf 14161240211) (lf 101717040758936) (lf 16980353229) (lf 3260687)) (node (lf 4228128799) (lf 11806195463340117327904) (lf 1071984270166999206) (lf 3359083)) (node (lf 819750800968704162) (lf 1663051) (lf 69826572574823) (lf 1523770)) (node (lf 11879702695) (lf 6107619411) (lf 25233924152) (lf 11879702695))) (node (node (lf 118209782161559) (lf 105015911276699) (lf 14967038111) (lf 3457321)) (node (lf 2214830105) (lf 15235342531) (lf 1080992019110232232) (lf 3424627)) (node (lf 8560118009301034123400) (lf 1053955576194228418) (lf 132507192090831) (lf 131953610063926)) (node (lf 11216124826914795126824) (lf 14765670548) (lf 1153060608667254972) (lf 11216124826914795126824)))) (node (node (node (lf 11275534473) (lf 34638441930791) (lf 51133398278219) (lf 17249067249)) (node (lf 120407194837147) (lf 4228341815) (lf 843875) (lf 3195205)) (node (lf 2751766563) (lf 127007083520195) (lf 1062978719843958954) (lf 3383707)) (node (lf 4094009387) (lf 5436465227) (lf 62129856946257) (lf 119861129461846))) (node (node (lf 1543675923) (lf 3825655849) (lf 1810651) (lf 3547567)) (node (lf 12684861595) (lf 140200551866527) (lf 195720318058532) (lf 3277149)) (node (lf 10846928735012546469922) (lf 114912455614661) (lf 139104127639725) (lf 138548666662936)) (node (lf 15906349229) (lf 16040714439) (lf 8892402629997261095088) (lf 138554169589866))) (node (node (lf 10537345173) (lf 1531963) (lf 52232909938719) (lf 3227927)) (node (lf 86441664369572614550798358) (lf 1441185969377509408) (lf 136905372803303) (lf 3162479)) (node (lf 1384489) (lf 58829979607107) (lf 69826572574767) (lf 1884262)) (node (lf 12819226795) (lf 1794259) (lf 16712007864) (lf 12819226795))) (node (node (lf 963857191877664914) (lf 855787295844221082) (lf 140202699612319) (lf 3244337)) (node (lf 10805813401) (lf 4899512387) (lf 61030076801067) (lf 3252619)) (node (lf 58827831861283) (lf 5436448837) (lf 132507192058031) (lf 109963645616186)) (node (lf 132503030833321) (lf 1761367) (lf 210015244632158) (lf 132503030833321)))) (node (node (node (lf 630829) (lf 11437260579666835947542) (lf 12765570287405265141786) (lf 17249018097)) (node (lf 120407194820755) (lf 4228309023) (lf 7181492323) (lf 3342663)) (node (lf 94569275629730) (lf 127007486173379) (lf 68727060930667) (lf 3506559)) (node (lf 7315267629) (lf 5302214727) (lf 1657386792527724592) (lf 136353804124246))) (node (node (lf 82814444134824463330082835) (lf 66524279136297) (lf 14832853197) (lf 3195149)) (node (lf 14832378013) (lf 1144019321196298414) (lf 1612345298024710182) (lf 3375461)) (node (lf 127004935774371) (lf 128107132035269) (lf 1135039063399415980) (lf 109962437656616)) (node (lf 4228259887) (lf 114912858317001) (lf 811059) (lf 139654083887216))) (node (node (lf 30238650327059) (lf 11584834534455804051482) (lf 69825364418591) (lf 3178785)) (node (lf 10671579287) (lf 5033730115) (lf 136904835915945) (lf 3342703)) (node (lf 10920724719606218129416) (lf 129206509478091) (lf 69826438324303) (lf 2064508)) (node (lf 16040583343) (lf 14430134467) (lf 208915598639164) (lf 16040583343))) (node (node (lf 101715094462613) (lf 1548349) (lf 17248805085) (lf 3424567)) (node (lf 3422855203) (lf 13490495683) (lf 13355929156955920744490) (lf 3449251)) (node (lf 129204361732267) (lf 14027432139) (lf 131407411994831) (lf 131953878499386)) (node (lf 1466419) (lf 122609976631447) (lf 1720444884026638398) (lf 1466419))))) (node (node (node (node (lf 1335443) (lf 12550856883) (lf 122060220711062) (lf 1153061708313116862)) (node (lf 828750302635278484) (lf 139100906021037) (lf 140752388325584) (lf 3440955)) (node (lf 15235063971) (lf 56629748359235) (lf 130307900137643) (lf 3375485)) (node (lf 129204361715875) (lf 14832771277) (lf 140203773452463) (lf 119860189937736))) (node (node (lf 13691617436) (lf 101717107859607) (lf 999920078253801626) (lf 3219847)) (node (lf 981886983818403986) (lf 69823216705583) (lf 15772442819) (lf 3211601)) (node (lf 30239321546787) (lf 1035945575865442498) (lf 68727060930637) (lf 109961363914776)) (node (lf 12684992683) (lf 14027448519) (lf 141303419363561) (lf 128658296356966))) (node (node (lf 12013723795) (lf 136901614297257) (lf 1810589) (lf 3162383)) (node (lf 1302559) (lf 4228325425) (lf 131407143526567) (lf 3408231)) (node (lf 127005338427555) (lf 1044945627757707400) (lf 69826572574827) (lf 138549740404776)) (node (lf 7449468967) (lf 16174948553) (lf 1728691) (lf 7449468967))) (node (node (lf 118207768879251) (lf 103916399648923) (lf 14967070879) (lf 3227943)) (node (lf 14966841503) (lf 15235326147) (lf 136904835670185) (lf 3482023)) (node (lf 8560118009301034123428) (lf 129207314800843) (lf 110621361574202983892762670) (lf 119858981978166)) (node (lf 3288703017) (lf 14832672917) (lf 140754468831452) (lf 3288703017)))) (node (node (node (lf 40134926082057) (lf 12550824083) (lf 8120885273) (lf 17249067261)) (node (lf 50031738740763) (lf 138551150198940) (lf 140752388227232) (lf 3522881)) (node (lf 15235113123) (lf 12027664488512367419458) (lf 1071986469458690250) (lf 3473789)) (node (lf 1053937981860438178) (lf 15906611405) (lf 9372026984762365821102) (lf 136352864600136))) (node (node (lf 1695903) (lf 855785096552431766) (lf 68725718605901) (lf 3416479)) (node (lf 6241624093) (lf 105015911309471) (lf 195720318304292) (lf 3359067)) (node (lf 56628540153895) (lf 5436416069) (lf 132507057873101) (lf 128653061865496)) (node (lf 15906250925) (lf 14966972619) (lf 141303419314353) (lf 139653412798566))) (node (node (lf 7748434236364146507923) (lf 136351858475176) (lf 16980353181) (lf 3293455)) (node (lf 6375612447) (lf 1441185969646010416) (lf 1044962122311188646) (lf 3391851)) (node (lf 1035923583082487970) (lf 50032947060803) (lf 62129856897103) (lf 1638472)) (node (lf 12819243183) (lf 6107586627) (lf 141303956185273) (lf 12819243183))) (node (node (lf 118209782145171) (lf 105015911211163) (lf 17114587343) (lf 3162411)) (node (lf 1297054836638056472) (lf 15235375299) (lf 1117020816129196200) (lf 3473779)) (node (lf 8560118009301034107016) (lf 5167996997) (lf 132507192090799) (lf 136351656640566)) (node (lf 97318524526761) (lf 14094467220) (lf 139104060407996) (lf 97318524526761)))) (node (node (node (lf 13423018121) (lf 31339772698647) (lf 51133398278171) (lf 141304224751857)) (node (lf 102814874558611) (lf 4228341791) (lf 876643) (lf 3227973)) (node (lf 3020234789) (lf 118211393167559) (lf 1071985919098699946) (lf 3408255)) (node (lf 7315234859) (lf 5436465223) (lf 1657386792662171728) (lf 126458199326806))) (node (node (lf 3422724115) (lf 3825655833) (lf 14832853197) (lf 3383707)) (node (lf 14832345243) (lf 140200551833775) (lf 1892455) (lf 3318163)) (node (lf 10847144907794660253730) (lf 128106595147973) (lf 139104396091597) (lf 139648178307096)) (node (lf 8707709976289488486564) (lf 16040845519) (lf 9445818464107209818288) (lf 139653681234026))) (node (node (lf 85772108734610) (lf 34638710399019) (lf 69825364451407) (lf 3162395)) (node (lf 10805829787) (lf 1441184869865881632) (lf 132506789404873) (lf 3211631)) (node (lf 26940786663461) (lf 12175256455500821782594) (lf 69826438324327) (lf 1917034)) (node (lf 16040452267) (lf 1728707) (lf 2072701) (lf 16040452267))) (node (node (lf 963870386017198226) (lf 855787295844155546) (lf 140202699579599) (lf 3309873)) (node (lf 88521290514584) (lf 5167980613) (lf 13355938164705535475786) (lf 3375481)) (node (lf 10994520702001000833058) (lf 6241787981) (lf 140203907735759) (lf 117660227125306)) (node (lf 97318457409704) (lf 6376054855) (lf 210015244632126) (lf 97318457409704)))) (node (node (node (lf 147339658756124) (lf 11437233557518980268054) (lf 122610379350219) (lf 1157564759124410608)) (node (lf 120409073901723) (lf 8523341879) (lf 7181459491) (lf 3162443)) (node (lf 11275640994) (lf 127008023044291) (lf 8389501035) (lf 3539327)) (node (lf 4094009381) (lf 6375989323) (lf 132507192107241) (lf 138552827412566))) (node (node (lf 10134659219) (lf 3825541145) (lf 16980353243) (lf 3244301)) (node (lf 12684861589) (lf 1144019321196298398) (lf 1612349146650951718) (lf 3391845)) (node (lf 100617059377319) (lf 114912455598217) (lf 1080994218401956012) (lf 117659019165736)) (node (lf 7449485359) (lf 14027448521) (lf 679987) (lf 138555109113976))) (node (node (lf 47832446984211) (lf 11584834534455803985946) (lf 12913148743045081579550) (lf 3277089)) (node (lf 12819095707) (lf 5033746499) (lf 128108608430249) (lf 3375473)) (node (lf 128104447402149) (lf 120410282221763) (lf 69826438324271) (lf 2080894)) (node (lf 8781505959783715651750) (lf 14430134419) (lf 1711436585126035516) (lf 8781505959783715651750))) (node (node (lf 88520954929289) (lf 8389107771) (lf 17248805073) (lf 3473719)) (node (lf 2886000675) (lf 13758931139) (lf 13355938164155175485482) (lf 3473785)) (node (lf 102815948431523) (lf 13758980293) (lf 131407411994799) (lf 136351925076026)) (node (lf 3959873587) (lf 122609976533143) (lf 141304358756543) (lf 3959873587))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d923e2c2390e95 0x133a3e3c7630816 0x1b420247c98286 0x1f3609e84ce8f97) (w 0x1f3e17382e30a1d 0x173437487150ded 0x18c438647d18b82 0xaa3eac5d90fa7)) (q (w 0xc6c20047d78c92 0x1f6e15285f68fb3 0x108a3e4c5c50f91 0x9a3eec36708e6) (w 0x19e23efc5350a66 0x1f8637b86798e2a 0xda428a47e38436 0x188400247e5894e))) (q (q (w 0x7c313863c8c43 0x442324c6490c7b 0xe0c01347e783b2 0x1fa62888517036a) (w 0x17223f5c2890fbd 0x4bc10d47ed8942 0x1fc602d821c8fdf 0x1092361c6330d85)) (q (w 0x39c21247f38142 0x11e430447f584ea 0x1b9c36547f7856a 0x1be23fdc67f0ff3) (w 0x18023fec6bf0e16 0x10923ffc5770c1a 0x179a400c5c704ce 0x61413d48038706)))) (q (q (q (w 0x201e3088600900b 0x1b32404c1dd0065 0x13da366c7070e2a 0x13e2405c4970a3e) (w 0x145a406c4970a36 0xed4019480f8316 0xed440448118b0e 0x1a7c38186929027)) (q (w 0x20561e984028d27 0x189c31284990009 0x200e1c088028c4f 0x1b1240bc495095d) (w 0x18742e848198e2a 0x20761e984049037 0x1c6240fc31b099d 0xc6c40e48218dfa))) (q (q (w 0x1a0e31b86829047 0x1b8a333c6f50ccd 0x1bda412c6fb0dfa 0x1c5438948279032) (w 0x17dc415c6f71053 0xf5421a8424905b 0x20c62358402905f 0xf1c247483387a6)) (q (w 0x20de2288402906b 0xc9241cc46d0805 0xf741d385d10672 0x11ac2478403080e) (w 0x1c2c38443398c26 0x180a41dc6f90e13 0x18cc336483d8ae2 0x19b613f85dc8c67))))) (q (q (q (q (w 0x17da41fc82b0bf1 0x1732420c5f90746 0x1732421c6310df6 0x1c4c31b88458dee) (w 0x195a424c5f7108f 0x211c2fc46578e06 0x18c631886fa9097 0x101a426c30107d1)) (q (w 0x13842e8484f8636 0x208641085f690a3 0x20b62e6854d1059 0x1afa29cc539004d) (w 0x118420148538e16 0x215e42385f490ab 0x12e242cc39b0be9 0x13542e8485b860a))) (q (q (w 0x217e0ec803290bb 0x1802430c31b0995 0x219623b88638b0a 0x219e10382b104e9) (w 0x12ea434c1430999 0x12f2435c4950a9a 0x125425c486d892a 0x14dc29c486f8a9a)) (q (w 0x14e623586048a6f 0x17d2438c8290d79 0x1b1443648738ac2 0xc92422c8450c6e) (w 0xf6c42a487585c2 0x21de2e2851090ab 0x194243cc8710be9 0x1ae4316c02b0c5a)))) (q (q (q (w 0x1ae61cc88588ca3 0x216613f85230bb5 0x21ee24e830b0971 0x1ab240cc8190d79) (w 0xa7c2fc46ad8dfa 0x201e2b5880690fb 0x176443fc8290e0d 0x220e37c85cc9103)) (q (w 0x22a442c29f0bed 0x52411644838906 0x222609d822c910f 0x532445c3190995) (w 0xc7c26584cf0aea 0x50c0b6488d8016 0x17a42278536911f 0xf54212444f8bd6))) (q (q (w 0xa3c010828c9123 0xa3e381869e851b 0x159432786b70db5 0x1f54360469f8056) (w 0x147c2ec4893895a 0x18863118620912b 0x7a311c7d50df5 0x146440b463b8c76)) (q (w 0x13e41b983568df7 0x1924015437389fe 0x1896382862489ff 0x125c324c51b0959) (w 0x86c410867c8fab 0x226628f85da912f 0x87244dc12f0979 0x12b244ec05b052a)))))) (q (q (q (q (q (w 0x155c25d489f85ee 0x1f4e3e986c09143 0x872451c1570b31 0x1f4c44c48a583fe) (w 0x22a62ab84b8914f 0x172231ac6350d1d 0x1afc257468f8956 0x133a317c6f90c5e)) (q (w 0x52426946bf8292 0x22b62a385f49157 0x56a457c1eb0b31 0x1ba42e048b183d6) (w 0x128428746e98c6e 0x22d637e86c89167 0x1bf433e48b78e32 0x86c45cc7190cfb))) (q (q (w 0x22f614f887d1177 0xd2245fc12f0975 0x12b2460c31b09b6 0x1c642fa48c38a32) (w 0x1426284827a918b 0x203a463c2f30689 0x11f42e9480f8952 0x1774421870c9193)) (q (w 0x232e31185cc9087 0x1764466c87f0be9 0x234638a86de919f 0x148c31147138e26) (w 0x1c1c2ec46238b9a 0x12b231bc6c50c6e 0x1b3427c48d38a46 0x235628e85d88d9b)))) (q (q (q (w 0x87246bc3d30fb1 0x1b2c25c48d99172 0x192c01546cb8dce 0x236e14c85f68c97) (w 0x1b9246ec3d30801 0xc7c20046e58dce 0x18342b8860091bf 0x12e02580a291c3)) (q (w 0x165a471c50d04f5 0x1a4434048e58a46 0x148c31b886e8d03 0x1b2e365871a8c6f) (w 0x1722360c6fd0d81 0x15ec300486f840e 0x23a60f5859c91cf 0xfb236ac7030da9))) (q (q (w 0x2fc29b48eb817e 0x12e440c84ac91db 0x23be171836c9033 0x1e9a323c7030c8d) (w 0x1022478c495092e 0xf4c1f648f381c6 0x23de235860091eb 0x38c19c48f98c22)) (q (w 0xcc23c860501b2 0x23e42bb85790ae2 0x15e42dc43398c22 0xacc30145b983e6) (w 0x1bac2e048f98af2 0x7fc14a821a8dd7 0xa2a47ec23511f7 0x9a47fc023004a))))) (q (q (q (q (w 0xb3a480c4490896 0x1b22481c1eb0532 0x129435f48219042 0x117622e85f88d7f) (w 0xaf615f802d0579 0xafe07180e71029 0x6d405a8803004d 0x17ac482c8910846)) (q (w 0x14fa483c3d5087e 0x8c2484c0230042 0xa9412e490b8292 0x1b2425d490d83fe) (w 0x50c11446c98dfa 0x12d424c82f8921f 0x9429e4911895e 0x2d43f4453b8a76))) (q (q (w 0x1b8229ec27b04e6 0x1664489c5db0e12 0x245e24a84ba922b 0x2452362c8d10d89) (w 0x62c13948d18a46 0x246e2ab85f49233 0x9ca48ec5430c11 0x48248fc10b0212)) (q (w 0x1c1434a4921820a 0x1a5e37a86968d2b 0x101a43bc87704e5 0x18940024923860a) (w 0x244e48985968c4b 0x190a492c51d0bb5 0x86a321c01f0d6e 0xaa0e4c1c9038e)))) (q (q (q (w 0x60c13946478c8e 0x14bc2988026924f 0x24a60bd81de8a5f 0x1b4a367c70b0d9d) (w 0xf6c20046d38dce 0x24ae00983488dcf 0xd9c250857d0a1d 0xcae1958596925b)) (q (w 0x134a389c7130bed 0x94148492f8642 0x24ce0d181f89263 0x16f41008119095d) (w 0x23be1bf88ee926b 0x242a490c1a51241 0x125440c490b8412 0x18a631480049033))) (q (q (w 0x7a002c62b0009 0x18fc00f462b8c82 0x7e322801e8c7f 0xaa320c64d0055) (w 0x194c01e402b8c9e 0x35632d80d4807b 0x1702322c6ef0b81 0x1bc42e0464d8dda)) (q (w 0x170637985c08c9f 0x1a22329c6bb0d65 0x1a4406a465b8d22 0x1a2638a86ae81ab) (w 0x1ac2342c70b0d09 0x1c2c01e46918e16 0x1abe38586ea807b 0x1992326c6fd0c99))))))) (q (q (q (q (q (q (w 0x1c0c33746658e06 0x19c638286708cdf 0x1952350c7050d41 0x1bd431446558dea) (w 0x18ae36c862a8c53 0x1a8a320c6d90c81 0x1adc01546a38d6e 0x19ae345866a8057)) (q (w 0x7a002c68b0009 0x72c499401f8d16 0x1a2e251888c8397 0x472358c117102d) (w 0x6a428b411d834a 0x8d416741a58a1e 0x136c2ea46b3852a 0x107c18183e88d6f))) (q (q (w 0x107e1ea836906c6 0x1c8435dc2490e95 0x476082811c8db3 0x69628781a50a81) (w 0x8aa375c2e305fe 0x3041f446ed80de 0x12a400646ef87de 0x132a379c4a70de3)) (q (w 0xc041a246f58946 0x1c0e07280748dfb 0x1c161eb84a70b91 0x1ec2385c2a50bf1) (w 0x12b238ac5230a3e 0x21f43b0488d892e 0x24de28f84ac9267 0x22343db493991e2)))) (q (q (q (w 0x24f607080a29277 0x1eda49fc54509ed 0x24ee49d89418a3e 0x24cc4a1c2990bf1) (w 0x228624e88a09267 0xbc24a2c3b3064d 0x143a4a3c3b3075e 0x14bc28849498a5e)) (q (w 0x76c088494b8316 0x147c3b5494d83ae 0x254641d8898929f 0xb3a4a9c18b0a79) (w 0xd224aac29504fe 0xca4abc3a90766 0x144a4acc47708f2 0x7fc10d495b82fa))) (q (q (w 0x1ce411e874a92bb 0x2586120873892bf 0x1a724b1c4950d5d 0x161ce8311000a) (w 0x53a188c6af0e2d 0x1954325469d8412 0x259626d85d08cab 0x174a4b3c0390839)) (q (w 0xa9410e49698492 0x25b6147863a92d7 0x5740ad80f90271 0x25be036822a8273) (w 0x100a4b8c1eb059d 0x25d61e9897380da 0x18a24bbc9610b99 0x16440a497987a2))))) (q (q (q (q (w 0x10fc1f6497b88a2 0x10449e497d87aa 0x2fc01388030852 0x6d41ea890712fa) (w 0x241e21f85eb0bce 0x17a249ec3af11dd 0x24142f3497f8fbe 0x60428849058bd6)) (q (w 0x195403149818952 0xca031c21d0392 0xc6c20246558642 0x324c2c06d1307) (w 0x1dca4c3c2090416 0x16441b4989852a 0x19ec38b821d0bf2 0x189e24d8626906f))) (q (q (w 0x1d624c5c4d710c1 0x1d524c6c7570a8e 0x1d5a4c7c7590a9a 0x13d40bc4991892e) (w 0x10cc31586b489eb 0x1ad61e983ee8867 0x1f8e09787e30b99 0x1ac24b5c1ff12d5)) (q (w 0x65c12d49938a56 0xfc20cbc2810bb6 0x10402b42818166 0x51411449958166) (w 0x26660a584d2932f 0x10a24cdc6410cbd 0x12a42e4499d81c2 0x108a4d0c209133f)))) (q (q (q (w 0xeb41b6499d933a 0xb8419b830286db 0xc2436588729347 0x266c07743098ac2) (w 0x266e24a87ae8d97 0xfc24d2c3d307d1 0x45c48849a7932a 0xc0a4d4c6950c7a)) (q (w 0x26b617189ab86fe 0x71c0ad49af87d2 0x228c40b415b837e 0x265a451c86b0a46) (w 0x13542ea49978412 0xeec00f86a89363 0x26d624e86ae9367 0x17aa4dbc5470bed))) (q (q (w 0x111447a49b9888a 0x26f62aa85f69377 0x21c445642a7854e 0x15343d349bf8faa) (w 0xc0a4e0c5f5115a 0x194422f49c38886 0xf5421a83ec88bf 0x271617083028ca3)) (q (w 0x23d41f784431345 0x27260da828a938f 0xe142e8833d0791 0xfcc248848b0752) (w 0x10624e5c619088a 0x5e2344c7070d12 0x17aa4e6c0fb0326 0xfc02b49cf8c36)))))) (q (q (q (q (q (w 0x274e22b85f493a3 0x2756208840d0f39 0x275e20283b310e9 0x21ca4ecc5690999) (w 0xc044d249db88ae 0x8740e2821e93bb 0xe8406987d693bf 0x128c252800c93c3)) (q (w 0x21ac362859893c7 0x153429181c5037a 0xbcc21689a493cb 0x279e38484ad0bb2) (w 0x2bc4f2863d13c1 0x176c2fb819f05ee 0x20a440b84ad0bb2 0x1b8436f86c10e12))) (q (q (w 0x153424a85230dc6 0xbdc196859685ef 0x12b217bc54d0a46 0x1c6c36086e50656) (w 0x148c17b85f50e32 0x46217bc54d092a 0x2bc195c6430cc6 0x176c0cf80f906f2)) (q (w 0x12b443588a30bb2 0x22d438486e5102e 0x1c6438b871b0d82 0x1b7e2a684950a46) (w 0xdd61d083750775 0x1764435c3770775 0xdd425686c30e1e 0x148c2cb86470d4a)))) (q (q (q (w 0x17dc4f280d3092a 0x1b7c2fa83a105ee 0x1a5417c43758a9a 0xfdc187469586f2) (w 0x176416d86950d36 0x1b843608709095a 0xbdc1d083750dc6 0x1b7c2fa84950a46)) (q (w 0xcbc1dd42db8a9a 0x67c00f86b90d52 0x205c2ed8597015e 0xde442987090dc6) (w 0x206431b86c7116a 0x153436f82db0972 0xbe216dc523092a 0xac413942f786de))) (q (q (w 0x2ec05f89ca861f 0x124406d80f686eb 0x9c1c483f7890e 0x179c2f581b506ea) (w 0x107c2144375888a 0x194421a8995084a 0xddc4d9441f87aa 0x176c2ec82850506)) (q (w 0x24401c83fa8c6f 0x1b843568691083a 0x22bc1e686570dc6 0xe6c1cc84330c76) (w 0xddc0148395072e 0xa1413f85d90c6e 0xa629185db0506 0x8744ef829d0c8d))))) (q (q (q (q (w 0xeec4d486a6872b 0x22bc42986e0883b 0x125c2a384ad0caf 0x1b94014859c8d2b) (w 0x7ac38b871b0e12 0x3fc0bb40298a46 0x35c24441c18382 0x165c41285cc8d37)) (q (w 0x9d40d3827a8d4f 0x1b7e0d482788d53 0x12b2451c6af0cf5 0x12424d4c70d0d82) (w 0xb8419349b3878e 0x277e04c84289397 0xa244f2c38d004d 0x27a62f585e7050e))) (q (q (w 0x179a483c907087e 0x27ae4808027071a 0x27b614a88a30439 0x27ae143828913d5) (w 0x178629582830bc1 0x1c1a4f7c3af0851 0x7ac35949f18dd2 0x27ce12585d28d67)) (q (w 0x17324fac46f0ffd 0xa7c10d462f8c5e 0x27e60c4851093ef 0x27ee15481c90bed) (w 0x16624fec4650c09 0x18020e4c1e50392 0x116c2fd41e58c1e 0xcb425c49ff8aa6)))) (q (q (q (w 0x124c357432d8b2e 0x280e16e83569403 0x17621f8c3d507e1 0x3442fc4a0586f2) (w 0x191a068c2ab043a 0x138c12642ab8aba 0x17e4420845e940f 0x282626e85d488bf)) (q (w 0x9ea505c9630cf5 0xb0a506c1890566 0xe8425c4a0f83ba 0x284e0c4827a9423) (w 0x180242ec61d10b9 0x4941104a1588de 0x6ec1674a1780b2 0x1c243464a19838a))) (q (q (w 0x287616785db1437 0x215250fc1d9029d 0x169c302485580da 0x73c0fc4a218c12) (w 0x33406785f883f3 0x16042398608819b 0x108c1db850e819f 0x289630686049447)) (q (w 0x180a513c4530bf1 0x12642584a298562 0x155c2fb42f585ea 0x168e2d1848c9457) (w 0x1d2516c4531159 0xa0c2ed4a2f81ba 0x18343014a318a56 0x28d62bd86029467)))))))) (q (q (q (q (q (q (q (w 0x28de250857f13f1 0x179a51cc4e31035 0x12842694a3b8c1e 0x28fe30785ea947b) (w 0x28a520c54309a5 0x114c2fa4a43816a 0x291e1c68302948b 0x292606180b704ed)) (q (w 0x1d5a525c54309ed 0x12438145458a8a 0xf544f788908e07 0x17343fe87d493df) (w 0x3340df87d6949b 0x227a0dfc5f71082 0x504266489f8a52 0x29461e38486949f))) (q (q (w 0x17ac2f382890a6d 0x14dc14385e894a7 0x294c52ac44b1202 0xf3e1e7897894af) (w 0x25e61c780c3004d 0x7ac2e688250b31 0x1c76329871c904b 0x324dec1bd1379)) (q (w 0x296e1068a59841e 0x140c0d987e70a79 0x18b436e453d8952 0x29760c585148fcf) (w 0x287e1168a1f0455 0x297e38f8635059d 0x13da4d5c7cf1355 0x9fc3b04a618a36)))) (q (q (q (w 0xd244e5834a94c7 0x12402385c89397 0xf341888a26808f 0x1abc33d87f094cb) (w 0x29a61738a4694cf 0x10a2535c2e70605 0x148c4494a6d8142 0x29be28f84ae9127)) (q (w 0x12c2075c0eb05a1 0x58c11544b18ffa 0x67416741638462 0x20fe14c883e833b) (w 0x236a538c3690845 0xe8c2cb4a738a8e 0xa0c16743998732 0x29de13f85da94eb))) (q (q (w 0x17da3f9c3e30fe5 0x1722154c5550552 0x1a741174a7987c2 0x8e4110469d8456) (w 0x29f612485d494f7 0x172253fc0ad05a1 0x8e442440438086 0x14b42f34849853e)) (q (w 0x2a0e17483249503 0x22ba364c12f0d91 0x12ea389c5470e26 0xa7c24a812f1042) (w 0x2a1612085cc9043 0x7b2543c2a30bf1 0x2402b4a898336 0x17dc0e289169517))))) (q (q (q (q (w 0x1f9c2b345638ac6 0x126c07c84ae8fcf 0x2a3e17e83e8951b 0xb4416b81bd03d9) (w 0xb5e14a88a4837b 0x1442452c13b0451 0x216c1a24a918316 0x42e085814c90b7)) (q (w 0x15a359c27f0d65 0xac41144a93800e 0x1145174a95840e 0x222e4458032945f) (w 0xd1e1a383a70695 0xc3a541c3ad1505 0xb7417b430f840e 0xbde2bd8a3c85bb))) (q (q (w 0x22a252ec4a914b9 0xb7c00248a9893a 0xb7e24b8a60800b 0x162a375c2e70dd5) (w 0x9a2c4c5890062 0x82c376458b8166 0x24e627989388ddb 0x100a34ac51b0d29)) (q (w 0x76c0194a6180e2 0x2a660718812952f 0x180a54dc1dd0b19 0x16043004a9d8b06) (w 0x2a7615b8a9c953f 0x8a2550c0bf0521 0x15143aa4aa3827e 0x125425645458eb2)))) (q (q (q (w 0x181454c8600954b 0x2aa602280a2954f 0x1d2a555c5230eb1 0x2062556c74d03fe) (w 0x125c49b4aaf8616 0x2ac62ab8820926f 0x2062559c87f1285 0x5e240cc30b0aae)) (q (w 0xd3440541038206 0x2336466889482f3 0x2ad646d887f14ed 0x1d6255bc1a303ed) (w 0x1b942cc4ab985b6 0x2af630986049577 0x109255fc3c9090d 0x1802560c0950876))) (q (q (w 0x8e42e64ac38aee 0x2b1e2058750958b 0x25442e64ac98e9e 0x2b2e2ab875692a3) (w 0xc5e234831711b9 0x2aa2566c0b901ed 0x161c3044aa981ba 0x207e26f881e959f)) (q (w 0x2b061b18ac1004d 0x2b460058365031d 0x2b4e1d682e906d5 0x144c25481d50319) (w 0x111c013418d8a1e 0x75c3044ad58886 0x1ca56bc2b304e6 0x2a642664ad9807e)))))) (q (q (q (q (q (w 0x168a54cc22d099e 0x1f7c28845a38b42 0x286e50d8a7695b7 0xf2256ec61d10a1) (w 0xe1e245848f070e 0x8c256fc29f0f79 0x25ba570c603152e 0x2d40524ae3848a)) (q (w 0xcc56b81d704f6 0x1c43048401076a 0x81c419846b00de 0x6c40904ad787a6) (w 0x29be24b8a6e95cb 0x10f6220843d004d 0x15cc220c31909a1 0x1441f64ae789ae))) (q (q (w 0x75c2b6803295d3 0x1bce379850f0a2a 0x15b4575c56f0065 0x2bbe0bf827295db) (w 0x8d4100812713ed 0x6760d0819c824f 0x6862fb88410d3d 0x134a34fc3d30ea1)) (q (w 0x170c2c286090766 0x226428f86cc95e3 0x186c52b4af3892e 0x2bd63068a5294af) (w 0x2bd257bc2871201 0x1d9252ac60d14aa 0xd4427f4af5853e 0x2be6143802686a3)))) (q (q (q (w 0x161c3014afb8512 0x2bfe2228a3a95fb 0x6fa0c3c1870065 0x10bc218819d0c7a) (w 0x19b453b82d1059e 0x3a20cec27f0532 0x6fe07982b900d2 0x1c8a580c2b7159d)) (q (w 0x1752391c2430472 0x14e2581c4e7048e 0x111451f45398c1e 0x249e1438926947f) (w 0x2c1612482470029 0x108c04c8363004d 0x2fc4f24b079122 0x6da4f2c8f5134a))) (q (q (w 0x6da584c5af0b56 0xd9c58481fb0a76 0xc40178027014a 0x2c2e0a1822c83f7) (w 0x2b02155c55f0555 0xac4304455f88ce 0x16142c380329583 0x20ee41d866c961b)) (q (w 0xc8a587cad507d9 0xf242444b11874e 0x2aee28e8aba9627 0x2ec07b4b158dfe) (w 0xcc2c2892e962f 0xca58cc149094a 0xca2b9c5730aea 0x20222bac57f0afa))))) (q (q (q (q (w 0x12ba404c3b701ce 0x16da32bc51b0cae 0xc7c2694b1b839e 0x2c360388b0c963b) (w 0x8ba58fc31f0019 0x1102590c2b900d2 0x11bc0f244418b0a 0x2c9623e83e89647)) (q (w 0x1f22590c2451641 0x8ba3e4c4df062a 0x1bbc02b4b27827e 0xae40194b2987de) (w 0x8c2596c2b71657 0x15e45194b2f827e 0xae423886089467 0x2cce03282529663))) (q (q (w 0xca59ac1d90299 0x100c1908b3780d6 0x15ec3044b398802 0x27bc47784289677) (w 0xe2c2484b3d87aa 0x11a40194b3f870a 0x156c25d4b4188da 0x29c61f08a708ab7)) (q (w 0x209e48b88270b99 0x9ea5a1c1d90585 0x10ca5a2c0e301ba 0x41c0fd4b4786ee) (w 0x17bc30f84e70b92 0x109413782630132 0xd6c106800707aa 0x1d5c11c8a4c9693)))) (q (q (q (w 0x2d2e3ad874b0eb2 0x2d3615882f306ce 0x2d345a7c3d50845 0xcf42434b4d88e6) (w 0x2d4e205874e96a3 0x2d5621382630bdd 0xd6c5abcafb0bdd 0x139c0fd4b5596aa)) (q (w 0xec40838a6b0c02 0x26421185c906b6 0x27bc1ea826f04c6 0x2d545a6820d000e) (w 0x1f543cc410788e6 0x26fc3da47d58f36 0x108a4dfc7bb0f86 0x12942e44b4d88c6))) (q (q (w 0x2d661ea8b4c96ab 0xe941818b49090d 0x27bc5ac835b0842 0x1722083c1070016) (w 0x11cc5a74b49841a 0xe9430a848696b7 0x17325adc47316b6 0x1ff449d44b18962)) (q (w 0x28ac43889388ffb 0x2d763d987ab0f7e 0x2d744b088f10961 0x121c0fd81130ebe) (w 0xe9418184d709ca 0xbcc211835b06ce 0xf5400580070526 0x17bc5ad809904de))))))) (q (q (q (q (q (q (w 0x7ee08389ef04c6 0x1efa1d2c4a51691 0x7ea258c7b3126e 0x24e43ab41fb88c6) (w 0x17e25adc6c11693 0x2d625afcb5b0e32 0x7ec270830306fe 0x12ea083c1070016)) (q (w 0x28c4f741fb893a 0x2c00383030046 0x28a5acc02f020e 0x118c2444b618166) (w 0x1c4f780a30162 0x41c5ac833d005e 0x17e42e687c0820f 0x1af436188290dfe))) (q (q (w 0x2d8e5ae87c096b3 0x2d960ee81d50a21 0x121a5b3ca850e91 0x1ff45b34b698c3e) (w 0x1c8c2e647fd8f86 0x1ed428d87ba96cf 0xad40194b6b8e2a 0x4425b7c2b316db)) (q (w 0x11942114b71830a 0x2d925bac8ef16e7 0x102c3d04b778952 0x2d841f64b798f26) (w 0xb41ea8007167a 0x37c4484b7b96ee 0x10343994b7d81ce 0xca5bfc78f0f3a)))) (q (q (q (w 0x2dee0838b7d16f6 0x2e063c8840b0f3d 0x2d7e3ae8b5f0ebd 0x83414982f316aa) (w 0xf54477842308a2 0xacc59e82630bde 0x2dec0838b7d0066 0x41c5be803316ee)) (q (w 0x2dde1c285b6820f 0x1ee25bdc93b0f85 0x1c542ed4b8385b6 0x1ed432487ba970b) (w 0x2d860208b608c93 0x1c6431885cd0961 0x12c65ac8b7b0bf2 0xfb25acc4630065))) (q (q (w 0x2cf406f8b6107aa 0x1dfc526877c970f 0x155c3d64b898ef6 0x1d25c6c7b51717) (w 0xb841914b8f808a 0x2e465b083ec8647 0x1eba191c3370645 0x1e843c98941155e)) (q (w 0x147c40c47af8f86 0x1efc3c7879d0f56 0x2b2c3aa48198f66 0x2abe4d68b4e9283) (w 0x1e843c9840b0f81 0x2e4e17f80269597 0x2d625cac2e30019 0xf545b94b97855a))))) (q (q (q (q (w 0xb9c2698b5e96e7 0x283c5a1800d05c2 0xa4c1798b9716e6 0x114413185ef16fa) (w 0x2cf40508b950846 0x98e1ea8b87020e 0x28aa5a1c0310575 0x22a2188c49d0622)) (q (w 0x6dc0134b5f916e 0x1df25b9c053051a 0x1d7a5c3c7790a9a 0xf8c536498d931a) (w 0x2e5e01983af14db 0x2e563f98b950845 0x6325ccc8b71455 0x1eaa0c6c1dd12b6))) (q (q (w 0x256e3e087bf1706 0x1d6c425c84b0ebd 0xa4c15e822d0466 0xf541f6803f03b2) (w 0xfdc30c8b729707 0x11945c184e7023e 0x2d84029889108a2 0x3419e8ae907da)) (q (w 0x1f3c4d585c506c6 0x7540e78b65031a 0x98c5be83d503ba 0x2e44212418d820e) (w 0x2df423289ab87aa 0x6360c68b7d0582 0x37c00683e30849 0x7743e7800c96e7)))) (q (q (q (w 0x170c13784289707 0x325cdc50f0a26 0x6345cec7f314e2 0x325cfc10704c6) (w 0x103c39b4ba18fe6 0x20a42fc8ba38f42 0x2e963ad8b670dee 0x1c5c3848aab0bb5)) (q (w 0x13843ae875f0bf2 0x20740138287174a 0x9f41f68ad900a6 0x26b413c833715d2) (w 0x2e6c2e280a106c6 0x7541568b651706 0x41c14981dd0566 0x2df41ea818d04c6))) (q (q (w 0x2e6a5c1cb9f08a2 0x325cdc9ad1012 0x98c0838b9b05fa 0x6345cf8b83172e) (w 0x50c269410796fa 0x98e0ee8b1a831b 0x1d5a58dc1110019 0x1f8a46ac75911aa)) (q (w 0x38c01947e3847a 0x2e6e106811e9707 0xc0a5cfca5b0b91 0x234c3e14ba589ca) (w 0x60c28a48d38f7a 0x2ea62708302974f 0x41a5d5c8f11351 0x155c3d84107886a)))))) (q (q (q (q (q (w 0x151c3d347a98f52 0x23ba3d4c7a90a9a 0x1ec621189ab005e 0x288608384651441) (w 0x1dfc3b782a516c5 0x2eb614c877a96c7 0x26b4181838b0845 0x2ec621a87b0975f)) (q (w 0x253e3b5894f1119 0x22523bdc9370ef5 0x1edc3e18b7b0fa6 0x253c152877a926f) (w 0x1e0415287708ef7 0xcc0a58230929f 0x2dee2148aa90096 0x2aa40258b2f0065))) (q (q (w 0x119c5bd84ef0852 0x1dea025c46311de 0x17344a786f910a6 0x253e4af877b8962) (w 0x147c38588711119 0x1dfc3d987bf0ede 0x11842288acb129e 0x1ca4205872690e3)) (q (w 0x1dec11c87c68e4f 0x21c426c8acb16c6 0xbcc18180230096 0x118421a8451020e) (w 0x1f02025ca211762 0x2e2c2fa477b8ffa 0x1bdc42988291272 0x12c42e68bad0df2)))) (q (q (q (w 0x1dec22882f312c2 0x155c43c47fd85e6 0x1ecc3df87ab1272 0xbcc3bd84510ffa) (w 0x2ec402584d709ca 0x3845b0404b9442 0x1ff659e897d0ef7 0x12c438c43f0f62)) (q (w 0x340a280328097 0xf5402548798452 0x14c12988788097 0x3243cc3ed00aa) (w 0x25f61f6894f80a6 0x104510c9810019 0x22ca597c4250b16 0x2d8e4d684ef0ad2))) (q (q (w 0x2dee211877b0851 0xca5c5c94f004d 0x14440c38b8b02fa 0x1ec041869c9763) (w 0x6dc24883f703e2 0x21e408f80271612 0x2ec414684a90a1a 0xd9c180833d15d6)) (q (w 0x261c08383ed16f6 0x1ee0258b6309ae 0x215a34ec467165d 0x119c5a8487992c2) (w 0xfb403d869d0b4e 0x1ee0258b630602 0x54401381f103bd 0x12a4286897d0066))))) (q (q (q (q (w 0xfb45bd83671762 0x135c03d81070602 0x12c576804b16c6 0x35c04580568a1b) (w 0x109405980411552 0x14341f6824f08ce 0x12c5b1834100f6 0x8a4599800c80f7)) (q (w 0x2884013450d8462 0x224204ac095013a 0xd8c04a809d88ce 0x2dec1f6469d933a) (w 0x10d403d8ba506fe 0x12a40c3851080f7 0x288601f800c92fb 0xf5403d4aeb880a))) (q (q (w 0x2cce14f876080f7 0x1ec21f861b1501 0xec4477404b8096 0x2cf43bd83ec80f7) (w 0x2d4621a87b18f62 0x108a5b1c46111b9 0x1ee232860900f6 0x2ec62c3814109a5)) (q (w 0x8a41188245171d 0xf545a84b8f827e 0x2ece016859096a3 0xd9c1f689ab165e) (w 0x164404a4b2f8846 0x25f40064bb5805a 0x17d44cd88d2976f 0x1be437b88531052)))) (q (q (q (w 0x266e06b89aa91a7 0x2ebc212833d0912 0x26aa5dcc43508ca 0x74c2694bbb886a) (w 0xcc250857f0a22 0x2eec23084630646 0x75c28a432396a2 0x5f45c54bbd8a1e)) (q (w 0x2ef41b1897d0a22 0x2e430f849082fb 0x10e021800c8c3f 0x59430f80270236) (w 0x74446985cd0466 0xfb40be854303b6 0xcc5de836312b6 0x1c820bec43505e6))) (q (q (w 0x2ba430fc751081e 0xcf40be84a9001a 0x13a4275895b0682 0x114423184610646) (w 0x2d445dc84351776 0xcf434d417d8096 0x5f42338baf084a 0x21c40bec3d5086a)) (q (w 0x234e42b875e90e3 0x2a5c0b282330eb6 0xa645c3495b8a86 0x1c8c469884b0ebe) (w 0x58c3ad800d15d2 0x25f456d8a210b8a 0x69c19184eb12b6 0x9c1a081ad0362))))))))) (q (q (q (q (q (q (q (q (w 0x2dec05f8363135a 0x26ac22884630ca2 0x41c4388bb90bde 0x12e0be843f0096) (w 0xcf4233869b0849 0x10fc025899d135a 0x7fc357404b82fa 0x5f60ff876e82c7)) (q (w 0x592025c3d50095 0x2c6a191c01704a2 0x2d3234dc511152e 0x2ed4212472386ce) (w 0x1a6a425c72308ce 0xd9c5114871830e 0x256e02a8b0e91a7 0x12324d5c05507d9))) (q (q (w 0x25406b85a70b52 0x109a04ac4671122 0x1e0a511c0e501ba 0x11400649899312) (w 0x2d3628e85989637 0x1e12192c3b30649 0x1c9e39389d5081e 0x2756114807d0461)) (q (w 0x108a5a8c9870b91 0x1d325dac3db08c2 0x4bc47e4bb984fe 0x19b443f88da91fb) (w 0x2ace559866c90ff 0x23424fec61313f9 0x27f40254bbb83d6 0x9241fb4bbf820e)))) (q (q (q (w 0x23f43a54bc18b9e 0x2d825e1c7550e72 0x2cf44778bc5805e 0x1d2a5e3c3d516f6) (w 0x1f6a5e4c739117e 0x153411d82a51176 0x1ce4390874b025e 0x2ab43a687590eaa)) (q (w 0x17145108a1e8477 0x22ee5e08b51132e 0x1c6433e8bc30e99 0x114401988bb1266) (w 0x41c597884b0e46 0xcf4328843507aa 0x12c273875f0602 0x194421a8bc7177e))) (q (q (w 0x344cb823a9097 0x173c23184670066 0x14c05c84910912 0x41c3af884b00aa) (w 0xcf43288435177e 0x2dea11dc04b09ce 0xf5411d85cf935a 0x173a11dc651086a)) (q (w 0x10d41ea823b09c2 0x173a11dc04b0ca2 0x10d4328823b09b6 0x2082025c04b07aa) (w 0x1d1c3b8823b8a9a 0x1d2425c7ad0f76 0x18642f348bb9446 0x1f1e3e3876e932f))))) (q (q (q (q (w 0x16462878bbd0b21 0x287e3c4840b0f2d 0x1dba511cb710065 0x2d765ae8b2f853e) (w 0x1cfc3cc8ab10ec9 0x158c27f4ab18f2e 0x229e453893896e3 0x13e25bdc18b04f5)) (q (w 0xa7c3b44bbf8d9e 0x1db656f876c9783 0x249256fc15f03bd 0xca28ec51d0d9a) (w 0xedc2694147828e 0xe9400646cd8766 0xf540258b3d0142 0x3410785c89787))) (q (q (w 0x12c25083d5178f 0x29b40064bcb9786 0xcc04f827a979b 0x28dc5e5820d0316) (w 0x12c0838bc3125a 0x2f0e14f876a925b 0x10941bf8099004d 0x24f45e64bcb8846)) (q (w 0xf540258b95179f 0x1ecc45387be97a3 0xf54083807a97a7 0x9cc1438b6880f7) (w 0xcf41068bcb02fe 0x1ea42fa4b6989d2 0x1b04414893b17ab 0x2d6249dc70d0e0e)))) (q (q (q (w 0x9f45ebc273030a 0xbcc4df893b170a 0x9a49dc451041a 0x267449d82870602) (w 0x24f4214809909d2 0x24b45e8807b16d2 0x2f6602583d5020e 0x17ba5edc4631445)) (q (w 0x24f44ce893b17b2 0x2f441ea810716d2 0x1ee496807b0096 0x1be44298b490eb9) (w 0xa1c3ad893b92ee 0x2f2c272817f04e6 0xf5408382f3175e 0x24b40258bd1041a))) (q (q (w 0x24ec5e94b4980f6 0x2ebe1798b6984fa 0x247c08e810f17b5 0x8340838baf04e6) (w 0x24f44ce892d17a2 0x47602583d51692 0x229e3db88a70f85 0x24f421480990521)) (q (w 0x9402583d51692 0x2f5c03d811d174a 0x26745e8820d020e 0xf540258b49127a) (w 0x1d042ab8742823b 0x17b630d85ec8e83 0x1ec0258a570239 0x6c4378869a80f7)))))) (q (q (q (q (q (w 0x60c04f87f31002 0x47452d8272823b 0x109458383670306 0xf5402581070846) (w 0x394027411d80f6 0x1bc61068b7a8d37 0x2d2621482690a29 0x1bce536899d0de5)) (q (w 0x16442108a5b04e9 0x3434d8b9694db 0x60c0c48027017e 0x10843788a5904f6) (w 0x296413a469b9692 0x41c3798b7b8842 0x47403d83d50096 0x246610689188de7))) (q (q (w 0x1ec02581070de6 0x3434e8b968de7 0x296413d81890a16 0x238a34ecb490842) (w 0x2f34471c5c50842 0x1bc234ec69d14b3 0x1a72210ca5d0842 0x1ec08e842107aa)) (q (w 0x1a7637981070096 0x12c08e846514d9 0x234c496869d020e 0x108452c807b07aa) (w 0x41c025807b023a 0x2d241bf869a8d3b 0x474210869d14b2 0x1ec1ea804b020e)))) (q (q (q (w 0x24645bd8bcc80f7 0x145208ec1070096 0x4745d0469b84e2 0x47602581071232) (w 0x10841ea88e3178d 0x10845e681070096 0x21c2210c1070096 0x6c41b3800d0952)) (q (w 0x10945838801013e 0x47421087f30846 0x2f5a08ec3d50096 0x24f44ce8bcd041a) (w 0x2f2c1068aee8843 0x12c0838421172a 0x2ea2210c11d07aa 0x24f421480991262))) (q (q (w 0x12c1ea807b0842 0x2e14324469d823a 0x1c6438b86c10e12 0x23c445387a90bea) (w 0x1144179869d0c93 0x99c13e8bcf16aa 0x108408e893d0852 0x23e234ec04b07aa)) (q (w 0x26a45c246f38c22 0x2dac13e82f30eba 0x11cc01986f311e2 0x1ec5e78b550d3a) (w 0x24f42148267133a 0x12c21083d5023a 0x2e1234ec07b132e 0x2ea45b5875d1756))))) (q (q (q (q (w 0x20041bf8b55050e 0x1a742118b951796 0xbcc08e842104fa 0x12e03d83d50096) (w 0x26744698bbd0065 0x1f1442b407b87c2 0x77c2a18b5d023b 0x47440c415f82be)) (q (w 0x9c1c285b70a86 0x9c4565815f036e 0x7cc1798267040e 0x2ddc013411d89de) (w 0x1daa0afc17b03ae 0x155c414842190fa 0x12c442b86f71782 0x229c5e987c50b9a))) (q (q (w 0x22ec03f84908963 0x215c119822f02ca 0x4fc0ef85430b52 0x2f4c45384b103e6) (w 0x57c139827d15ca 0xbcc27781f3023a 0x2640058009020e 0xb9c03d83e10852)) (q (w 0x6da03fc04b05c6 0x47c0bd81f116d2 0x1fc17d84e5004e 0xbcc23184610066) (w 0x1ec04c84510016 0xf84214899d05ce 0x16da03fc04b05c6 0x1b3208ec3a9076e)))) (q (q (q (w 0x68c13982070216 0x6da085c033023a 0xb9c08581f102be 0x4760a686cc8217) (w 0x2e4a0a6c1cd09a5 0x42e005811f0216 0x41c08582670b91 0x10a404c82e709b2)) (q (w 0x12c1f082e3133a 0x5ec5ac407f80fe 0xbec0138b090217 0x57e00584ef023e) (w 0x68e0bd8adf036d 0x57c23180331726 0x57e2d785a7020e 0x118c019813f03bd))) (q (q (w 0x2f4c228893b0962 0x9f42d785a7020e 0x2640af826905e6 0x9c08581b682bf) (w 0x26417f800b023e 0x42e0af84d90b5e 0x10a413382e70b91 0x1fc08582e307c2)) (q (w 0x1ec1f0899d0852 0x1fe02582e305ce 0x1fc02582fd09d1 0x1084456876c8217) (w 0x81c5a5411f8bf2 0x118c019817b04e6 0xbfc01382f3020e 0x150c0c6415f8132))))))) (q (q (q (q (q (q (w 0x1c1c41485f5023e 0x57c13e85db0ebe 0x26fc5b582e705c2 0xbf427882f308a2) (w 0x10a44ce807f0216 0xb8c173807b07c2 0x2be203fc4650096 0x1fc085c5ef05fe)) (q (w 0xb8c1f084290132 0x75c269407f8096 0x1ec3d8415f83a6 0x6361f082e305ce) (w 0xf84211804b00fe 0x24a203fc04b05c6 0x9c0a885b10b52 0x2c17f886f0922))) (q (q (w 0x187426a84e305ce 0x26423384630066 0x54617183e10852 0x1d743d78b5b1189) (w 0x9c0f885b70a86 0x120430e82f305fe 0x1184270845102a2 0x27f41738bbd09aa)) (q (w 0xf842148099020e 0x118c019807f05c6 0x1ec20a8c04b08ce 0xcc5de815107c2) (w 0xb8c173846708c6 0x1fc30e85e70096 0x6dc0e8814c82a3 0x13b42e482671736)))) (q (q (q (w 0x9f4324414d82f6 0x13740f785890346 0xbf417f8027029a 0x53617382e105e6) (w 0x1b040bdc88d0ead 0x5320d1cb6b0e32 0x10a404c815108a2 0x1ec083807f13fa)) (q (w 0x2674231803305ce 0x1fe02583e105c6 0x1fe03f818d0095 0x26742e482671485) (w 0x108a083c5ef0852 0xb8c173810700fe 0x10d4025800907c2 0x1e2447e87628097))) (q (q (w 0x23f203fc7750e7a 0x69c28a41078ff6 0x54614c8988829b 0xf84019809f0855) (w 0x1eac45487b2831b 0x77e354843c83a3 0x7be1ea843507d1 0x7c61b3856d0a1d)) (q (w 0x1fca134c56f13f1 0x17da0efc0a103be 0xab401942fb9102 0x10f444842af855e) (w 0x120659787c08753 0x9e2258c7a90bed 0x2c1c21385c70a0e 0x3b607684fe89df))))) (q (q (q (q (w 0x108c215843b1551 0xf6c37384031506 0x22d4454442b88c2 0xe661cc83a10dc6) (w 0x1c6a27fc0650019 0x236c3a645898da6 0x7ac55d871a8b4f 0x5e421145af91b6)) (q (w 0x1b3c3848895085a 0x155c43c845107aa 0x1d5c4bb86f90eaa 0x10f424341798eba) (w 0x192621a8a508b63 0x1a762d5804b07d1 0x11441ea843f120a 0x5e62ab817910f2))) (q (q (w 0x3da366c61b14a1 0x1d52371c0d70162 0x280a0bcc75702f2 0x67c057839d12da) (w 0x24e444c880b06f2 0x1c6436088cd14de 0x17d438b86cf0e12 0x1dae1cf8a028dcf)) (q (w 0x1db638c86311509 0x1ebe17988c30095 0x79c53a47b183de 0x14a45028aa483cf) (w 0x17723e0c70910a6 0x1be4384828514fe 0x12b2400c7010c6a 0xe5c25c437b86f6)))) (q (q (q (w 0x21c602581ee9033 0x10f424880b90ca1 0x14c42d585ad0a5e 0x28c20bcc17910e2) (w 0x77a3e9c9930fa6 0x8344a941df841e 0x22dc0e848798952 0x1ecc2ab86e70bea)) (q (w 0x5e43ad41d18f56 0x12a4134803282f3 0x7c4134818c9103 0x320f8c4a706d2) (w 0x1c8c3f9809f1102 0x11440f88435105e 0x2ec24641f187aa 0x14bc04c843d09de))) (q (q (w 0x7c42d585ad0a62 0x19c20141f188a2 0x6040db4269801a 0x2545c8411b8236) (w 0x9421a882f14e2 0xf541f4409587aa 0x7c42288094836f 0xd8c2c583ea812b)) (q (w 0xf5421e83a90846 0x25604a804b08a2 0x16b42d584510b61 0x2d3a04ac0950a62) (w 0x1b0c38785d9085a 0x12c3d789ad0a32 0x11440bc84e503de 0x12ba0f8c09511e2)))))) (q (q (q (q (q (w 0xa940e085210326 0x199c1b980ff026a 0x34c32586710d42 0x7141d089e1060e) (w 0x20a445088a91456 0x1bdc42986cf0ff2 0x1f120c9c6f90dfe 0x10443cf873512ea)) (q (w 0x2e340c985cd0816 0x7c43d687b50f22 0x5e427281550826 0x1d6c04a88f108a2) (w 0x5e4272874e812b 0x1c6436087b08327 0x26b44ef852e8383 0xf5421a81b70096))) (q (q (w 0x1dda0e2c17909ca 0x1394205842b1286 0x2ed44d681ee83e3 0x7c40bc4373886a) (w 0x64e0e280950326 0xdcc50f84950f61 0x13940c987190d82 0x7044a1419382f2)) (q (w 0x1eac24a81c50efe 0x22920c9c193012a 0x13941b941c18412 0x1b9c5af41c582f2) (w 0x1e2c0f8c5570bea 0x7c60f8879886e7 0x7c2056c0ad0379 0x2e0450f83730816)))) (q (q (q (w 0x139404a8193038a 0x1efa0dec41302f2 0x2540c981bd03a2 0x12c0db40958826) (w 0x64e04a84390a5a 0x294a0dec9af0845 0x7161ea843f0d3a 0xf540bc84e50379)) (q (w 0x6da0bcc095087e 0x10fc0bc81c50ffa 0xfc204ac0950326 0x23b405a8179967a) (w 0x113c54085e70a6e 0x75413a4193887e 0x7161068278836f 0x179a04ac0950ebd))) (q (q (w 0xf0c24341d191da 0x2ae43ae41f1886e 0xe8604a875506e7 0x4421d4c4a90221) (w 0x103c3cb43eb8316 0xe843af43f18e5a 0xd6c1af83268743 0x31602a80c4864f)) (q (w 0x1d821adc7df0bdd 0x216a1afc8db110a 0xee424a854d0f5e 0x1b943fc842b8b2e) (w 0x153437c86ff10a6 0x123602a8650886f 0x1f7a277c36315f5 0x12361d08871091a))))) (q (q (q (q (w 0x1b0445a86e50855 0x592215c7190e36 0x6cc0d785218276 0x8cc3e2853f001a) (w 0x7bc2e6830105fa 0x4c21b83d515d2 0x10e4275848d0eb2 0x146404a84e90742)) (q (w 0x22822d5c75510e2 0x5943688125116a 0x5c40e58921101a 0xe4419383448b5b) (w 0xf0c0f885e50096 0x81c2d6827315f6 0xa4c2408855048a 0x246c515877f08a2))) (q (q (w 0xe8421c842b11b6 0x1ea427484eb0026 0x12343d9851b0f56 0x7c604a85ab0f72) (w 0x1732193c0a10019 0x7bc1a084370486 0x21c428c87590e42 0xe4604a84e903e2)) (q (w 0x7bc21bc9951679 0xe443aa44818ca2 0x1dfc14986f08723 0x10ac22888db0bf6) (w 0xd0417e882f001a 0x19440f7899500a6 0x13a443885190fbe 0x1ee42a681f10742)))) (q (q (q (w 0x14e1c887ab012a 0x7c41d084390901 0x32c077405380a6 0x14e029875e812b) (w 0x154448b81bb0b31 0x2b12065c7f90dca 0x19c00641f19076 0x129c1b4807a8683)) (q (w 0xacc43c800c80f7 0xe8615b86028723 0x86625e82190dd1 0x77e15a81df0019) (w 0x10ae47e87fb1135 0x100a240c0df0c11 0x127449f448d966e 0x16ae07a84888aa3))) (q (q (w 0x157e21e855f0845 0x16b6017802d0b19 0xdea2d8c4950ea9 0xadc304437986f2) (w 0x17ee0178b4286f7 0x241234ecaad0d5d 0x123a361c3d5087e 0x155c3c946e781b2)) (q (w 0x25043af472d8f16 0x1ebe00480728f23 0x22fa3d8c11314dd 0x22fa362c8af0d8a) (w 0xbc5d94107820e 0x12244cd882e8fe7 0x1fee21a81ef067a 0x2aba3fec0d9070d)))))))) (q (q (q (q (q (q (q (w 0x1fee21a81ef0ff6 0x1ce2389c51b0e25 0x146c3ab483b915e 0x1fee3fd85d090b7) (w 0x23f2440c24b0ba9 0x2272448c1ff1146 0x1c8244ac1ff046e 0x185c2e84237846e)) (q (w 0x229630c85d0913b 0x1c0a453c1b512f1 0xdbc50143fd87fa 0x22de0188ad08e07) (w 0x1daa393c5cb0e4d 0x9540a8436f86de 0x1dae254894a82a3 0x22aa45dc14b0ca9))) (q (q (w 0x6d44f248ab894a 0x6fe23881be9187 0x2b5a1c8c5830721 0x83451148c58562) (w 0x236e0738b7291a7 0x2e3a29ec18b0a79 0x17c408f4905805a 0x2d941c18ad2823f)) (q (w 0x134c01981d50a2e 0x11bc30180e710be 0x184c30084650942 0x229c46149178af6) (w 0x14f6106853c9187 0xdd246fc3dd11bd 0x90441243758c32 0x16be2a385ae904b)))) (q (q (q (w 0x122a48dc3c71255 0x2c108492181e6 0x91459342118012 0x5ac0e681529253) (w 0x129c53c415382de 0xa4c2a18878839b 0x145a495c5f90bea 0xe44253892d86d2)) (q (w 0x6321c8c5830312 0xb423a81df06d2 0x28320c6c09f0de2 0x2861c8820f0142) (w 0x18120efc2b50319 0x1aa40c7420f856a 0x33c0c680328723 0x80c31440cf8142))) (q (q (w 0x11d642f822c831b 0xa42314c06d1111 0x6c40914291836a 0x216e42d87589113) (w 0x1d0a49cc2350e71 0x22a23a1c7a71042 0xab455147a79732 0x8344cf493b840e)) (q (w 0x252e28f8756927f 0x1d8a4a9c0670809 0x1e24396873d1042 0x6de0db82788e5b) (w 0x1cf60f9813f02d9 0x1b4124847512dd 0x2536091894c88eb 0x25b601180210a81))))) (q (q (q (q (w 0xdce3aa83730ebd 0xb42442c7a91109 0x13b42e8496f819a 0x6cc090497593e6) (w 0x1d1c38987b492f3 0x13e23dac7c30f76 0x14bc28947bb893a 0x13341da84ce932f)) (q (w 0x133c54b84ca9337 0x132c0ed858e933b 0xc8420041db899e 0x13dc2c485f6933f) (w 0x26a60ee858e8b13 0x267442f88130999 0x1d264b88748937f 0x22aa4b8c17f04f1))) (q (q (w 0x24c24f0c3b1075a 0xcd424449318046 0x60c2988510866b 0xd240b085d48a63) (w 0x74c0eb84cc82c3 0xe461c8827a93cb 0xece1d983b70995 0x2b3a4fcc29f0ee1)) (q (w 0xacc57e49fd8566 0x28162bf85169407 0x266c18c83bf02c1 0xc662bf8a4e82c3) (w 0x7ba506c4e70ba1 0x2dd40f74907920e 0x108a511c3d5086a 0x11cc30083b1086a)))) (q (q (q (w 0x145a511c3d51446 0x144c515c9ad14d2 0x11943fd4a43935a 0x293e2c08b6e8ff7) (w 0x1802239c47316dd 0x288c3fd8473149e 0x33e51187fb019e 0x33a239c5231225)) (q (w 0x146455240cf8c26 0x288e30985d08ff7 0x6f2361c60f0d85 0x6f621a846507aa) (w 0x16d24e4c9091391 0x5be0fa816f0366 0x59a0fac5ad0901 0x24943ae448189be))) (q (q (w 0x1c0a492c7570eb2 0x194216ec2dd0d26 0xd2405880f70102 0xbc1df83ad0912) (w 0x14ec0f788ef0096 0x119441786c30846 0x1a4e0de83d5086a 0x6942a08369176d)) (q (w 0x1d6a2a0c0230042 0x28405147038f8a 0x1fec4c040a1805a 0x1fee00989ca8147) (w 0x28400684a90a81 0x1d62050c02d0b06 0x140c08d81e10b36 0x1b943aa80a30a86)))))) (q (q (q (q (q (w 0x93c37c86ff10a6 0x26543e2808b0b9a 0x157c21183ed1342 0xee4067875b01ba) (w 0x20bc06b828d0912 0x1a4c21a87dd03be 0xcfc23286c307aa 0x2df406b8b3b0912)) (q (w 0x7bc1798033001a 0x10d43ee8a710142 0x20bc0de86c307aa 0x1942050c69308ca) (w 0x119441780a10082 0x914009873c8143 0x51410482308147 0x63c18740cf856e))) (q (q (w 0x46e0a1844081af 0x19220efc1870a2d 0x6f405084650c2a 0x17ac4e485e68143) (w 0x128426e8318837b 0xa362bc83a0849f 0x180219fc9f114ed 0x18dc47444418b0e)) (q (w 0x1506158860488cb 0x2ae06480ab0d95 0xb7a064c58306f5 0x2a9c200437b8a8e) (w 0xedc247455f9062 0xe24248459b8756 0x28402946498bce 0x1a4e235840080a7)))) (q (q (q (w 0xbc62e285c705e1 0xb3c16881e301d9 0x78e24f86ae81db 0x127e2f48af70bcd) (w 0x2a340cc81570655 0xfa20abc8170b32 0x14d448041998d3e 0xc9420245358bd6)) (q (w 0x2ca401f8009102a 0xc0a01fc3d307de 0x1cc1f68009089a 0x21d446e407395b2) (w 0x1cc192c02f01ca 0x275c40a45e987a6 0x91c01f85e90d87 0x17442e989f309ba))) (q (q (w 0x1b0a2f4c3d3141a 0x8344b846c387a6 0xc961928ad88d97 0x9402b80070241) (w 0x39403940578046 0x1ce1e984050802 0x27a22f4c6190bd1 0x2a8413a47c5888a)) (q (w 0xbc56c47dd8d52 0x1d9a418c6c310ea 0x5445994767853e 0x37c50741519312) (w 0x1dc24b8c27904e6 0x534013498194c6 0x30c253838b05c6 0x156427b414d914e))))) (q (q (q (q (w 0x1a7c1f644f786a6 0x26261da83488ab3 0x123c4e4c0bd01ed 0x1ac2b949d7890e) (w 0x25524c5c9831316 0x39420249559436 0x26724f8c3b3133a 0x23d250dc3ff01ca)) (q (w 0x662527c3ef0716 0x135c1a441998816 0x11141f64a59878e 0xf0e1e186fc94c7) (w 0x28fc22281b51475 0x29b62228a808dfb 0x225c38c85bd0d91 0x14d2364c12f0bee))) (q (q (w 0x13941a445358fd6 0x14d424f4897878e 0x14d628d878a893f 0xfa41f6838d0b15) (w 0x29d601882c294e3 0x17ec30183b70c09 0x1124253836a94f3 0x29fe51d85110a26)) (q (w 0x16dc17783c106d5 0x29b2177c5130fd2 0x29943a843c18c32 0x17ac225897e8fd3) (w 0xcc2378a9e8bd7 0xae408d803292ff 0x2724243411b856e 0x1ddc0ff87649393)))) (q (q (q (w 0x276625089d89507 0x17641bbc37711d1 0x1b7429487c10aca 0x1c243eb862d0c7a) (w 0x2a7e20787348c5b 0x27660a184d913b1 0x1ee2550c5c707d1 0x39c47947b98a8e)) (q (w 0xf8c1f0800c91e7 0x13344cd858e87c3 0x134c479885e87c7 0xecc4ce458f963e) (w 0x47608e80328767 0x1cba353c51b0d4d 0xfb2479c7370a8e 0x1c9c5bf499b888e))) (q (q (w 0x101450d84008e4f 0xc7c4f884009437 0x103c3cd49f18946 0xbf41a147318e62) (w 0x62c0e24343862a 0x2a8e1258a08838b 0x9e413980df0585 0x55e2928156954f)) (q (w 0x149601780310581 0x2bec30b844d14a5 0x15406183ec94a7 0x284e1568a128187) (w 0x32554c38b07dd 0xdaa1efc3df07ba 0xe0e28885170706 0x2abe2e183dd07b6))))))) (q (q (q (q (q (q (w 0x1452497c57d125d 0x170c55cc5110762 0x1d1c11981669577 0x2a142e68113024a) (w 0x22d431888170976 0x1efc2fb87190d82 0x168a0b3c4950f86 0x146414982fb085a)) (q (w 0x12ee06c80e70a86 0x168e0ff88a312b9 0x15bc2b684bb0065 0x12ec2b5875e8977) (w 0x1eb42e881668977 0x16842d2856b0976 0xa4c2a185690b3e 0x29d20b3c52d0a32))) (q (q (w 0x126c09b44bb805e 0x20642cb456d892a 0x1a242ec454f8a9e 0x167e30c89688adf) (w 0x120419d89790b69 0x2b9c01981f30e7a 0x7ce0a184d909a2 0x5c0b7812102d5)) (q (w 0x1bc03281f31622 0x15cc4f184a509a2 0x243c58580e31532 0xca032c14309b2) (w 0x28ea090c46f08e2 0x1c7420c41f39202 0x120622285ec8677 0x2afa2d0c4531285)))) (q (q (q (w 0x16961c38023017a 0x195a2f6cb3f1345 0x11641b74657892e 0x5dc33986a30056) (w 0x4540bb436f873e 0x1f5c3388657022e 0x1b3c40682df06a6 0xa8c28d88af0dc2)) (q (w 0x1a5208ac7130542 0x4543a981ef05e6 0x1f641db8a1a822b 0x18021cfc4db0636) (w 0x289228dc60301ce 0x3232bca330242 0x289c3a8404f809e 0x195c1468b2a8d13))) (q (q (w 0x294c227465793ea 0x74453146a38c2e 0x64a0e8c44f088a 0x2ab432241938c2e) (w 0x1d4a322c7f9092a 0x1916322871d879a 0xc2c24a889b0e71 0x138c0c986a30c8a)) (q (w 0x13543aa874b113a 0x282a322c751113a 0x1e1c3c4807f079a 0x1a8c55686450f0a) (w 0x227427084d509c6 0xf044a0407f8326 0x19fc3fc875f1792 0x135403f833909c6))))) (q (q (q (q (w 0x1d3203fc495113a 0x1ce43a588fd14ae 0x1d5403f889d09c6 0xbba03fc89d09aa) (w 0xfba0c9c1a7035a 0x101403980e515b2 0x23fc53540738802 0x1b0c111844f0b92)) (q (w 0xbbe14a85a281cb 0xce644e84e10e9d 0x1fc4b4840d0e41 0xce619c87510c2e) (w 0xf4c2e980e5007d 0x25a444e84e109aa 0x1a8c30b807f0672 0x396206875080ff))) (q (q (w 0x1fc1ba43398e42 0xd461a9835086eb 0xca1a9c13d103d 0x2aba1e0c5810b06) (w 0x2b0a26ac3df030e 0x281c2e9461788ee 0x169407b46458ba2 0x8fc39c40f7870e)) (q (w 0x1ce233fc7210b4b 0x1a8e3ac8bb91776 0x272207bc7fd01ed 0x1d6239ec59b0756) (w 0x13b240cc7570e26 0x1b2240fc5d30c3a 0x1ce43af898f053e 0x11405246c9896e)))) (q (q (q (w 0x75c187827b0512 0xedc2d6858d15c2 0x81c15885410c06 0x218c2208b6c808b) (w 0x186448342898c0a 0x2fc0d8828a8883 0x163618f86f48363 0x2182431c2471411)) (q (w 0x10d421b439f873e 0x2a8c21bc65103de 0x228e14f875e913b 0x10da11bc2370e95) (w 0x14ec43885d50496 0x162a125ca390882 0xfa41f68b3d0602 0x26fa21bc3d5087a))) (q (q (w 0xffc485458b81ce 0x82c2c74907963e 0x39c23a88130412 0x82e3e5832112e6) (w 0x11d22c7c6ed120d 0x163c073820b0b8a 0x9244b987cb0642 0x171c44383de8417)) (q (w 0x82e124806d0416 0x163e4f184c112a5 0xe7c033c06713c5 0x1fba376c4db1306) (w 0x291c28747ef9172 0xf22409c9ad0dd6 0x221e245849108de 0x222a2afc3d30abd)))))) (q (q (q (q (q (w 0xc6618c80330afa 0x482445c45315e9 0x184c30286030b06 0xad4159897e9173) (w 0x2552483c6131172 0xae44bf495383d6 0x11c03b4955953a 0x83e1078032808f)) (q (w 0x228c3a5495d92b2 0x25fe4fc87c292f3 0x260e2fa8943170d 0x101423c847709a9) (w 0x1cf40f24477880e 0x1c03b44798c1e 0x1d6003807480ef 0x292003c0070149))) (q (q (w 0x2405340a58012 0x126024800c8013 0x32020c0410019 0x13400640a787b2) (w 0x146028800c809b 0x32037c06f0019 0x25c006409b8136 0x25e1eb80a6801b)) (q (w 0x22ca053c7c9130d 0x81c50943d98af6 0x1f2605088c489ab 0x27c2366c4450d99) (w 0xf845ca48b387ba 0x27261ef8aea918b 0x13da314c2090c51 0x3840fa44f7893a)))) (q (q (q (w 0x7d624a86c481c3 0x14322a7c4950a9d 0x17c4396450d930e 0x11605080448d8b) (w 0x3b200ec01d02ad 0x25c2e440ed847e 0xe9c23488dc82af 0x1294510423f8792)) (q (w 0xf1c58843a78946 0x217c2dc84a309a2 0x146c23581210b16 0x13642b8883d14f2) (w 0x48430243c991c2 0x1cb64aa8a9d0b17 0x29042fa483d8c1e 0x17da470c45107fe))) (q (q (w 0x11724f1c5550542 0x1f045b8445d8546 0x11b4035884e93e3 0xc6c23f88dc93eb) (w 0x17aa23fc9651182 0x112c48084490326 0x284296856b1502 0x69c5918a7e8327)) (q (w 0x7ce2f580a103e6 0x16e2225c4450379 0x184c506452d89ca 0x230630989748b73) (w 0x184c2afc46b0abd 0x281e4aa88b893f3 0x2d8a505c05907f5 0xb8c1f44a0d8636))))) (q (q (q (q (w 0xe161c2823e9427 0x1d245dc8bb0461 0x18644b24a1b81c6 0x290622888d69467) (w 0x2a1a4bec6fb12f9 0x186c5364a5388b2 0x21cc2b08a1094db 0x2c6c06e80a48ac3)) (q (w 0x21cc06e800690e7 0x2846090860690e7 0x1f362e187cd07bd 0x100403580670765) (w 0x78a033c7cd080a 0x11ac46e41e38402 0x29d622188f48767 0x134626c814309a1))) (q (q (w 0x180253fc5710fed 0x2a0630a88f90242 0xfa044c0510111 0xe2c1fb4a878492) (w 0x17221e2c023078a 0x185c4ae42238446 0x25ba308c6110de6 0x71c25c46178546)) (q (w 0xe2c53546f3897a 0x25762368a608717 0x242a4b7c85313cd 0x27841578033168a) (w 0x28dc04b8a5d0316 0x279e250820710de 0x97c077801b0205 0x16bc32e867104ba)))) (q (q (q (w 0x191c3eb85a50156 0x11742a982cf05a6 0x2ee4351829903d6 0x20a43418635054e) (w 0x1d4439c87070e22 0x148c53b874d0eb2 0x40e3ac874d0eba 0x82c5dc867f1205)) (q (w 0x1d642f883730e72 0x97e388863504aa 0x1ce412f86b30e95 0x97e38886350eb2) (w 0x18c412f89770eb5 0x1d642918a770e1a 0x93c13e8aa684bf 0x1c2439c85db1606))) (q (q (w 0x114c49587170052 0xf5404b87530316 0xca429184a10b92 0x141fd40298ebe) (w 0x1c6410182010d5a 0x114c1e68a6500b6 0x1d4c3908a270b12 0x92c551874b12f2)) (q (w 0x264434a87391606 0x296c014898d0eae 0x148c2c982f305fa 0x163af84b70652) (w 0x265413e817104f1 0x2a8c0fe85db101a 0x193438486cf07e6 0x1c6438b842d0e72)))))))))) (q (q (q (q (q (w 0x264452288cd022a 0x164c3a6898d0eae 0xf343af84530a46 0xfa42428342854f) (w 0xa9c01485c714b6 0x288c00281ef0ea6 0x163a684db12ca 0x180c09081d7061d)) (q (w 0x2344158854104fa 0x148c0fa81eb0e96 0x151439c874d0c26 0x1d54511890709ce) (w 0x1d342eb800506e6 0x482002c7510b26 0xa630982891406 0x1d6415b89530e95))) (q (q (w 0x1d340908afd03eb 0x216c2e982330052 0x288c26e8739122e 0x2bf42c542898c26) (w 0xade09782ee854f 0x1a3a169c613054d 0x58c3b1404d809a 0xfcc041864882c7)) (q (w 0x174c3e282ef95f6 0x111430989b906ea 0x1804144875c8687 0x245c309885d0896) (w 0xe8401940298052 0x1a8a144cb230a36 0xe8409044858a8a 0x146e30983a18c02)))) (q (q (q (w 0x180c30082b30241 0x1506206874e8567 0x1d722c5c6d90ea2 0xa41598485890a) (w 0x16e451184e10c26 0x1ce429181f48b4b 0x180409087590eba 0xacc3a685a51172)) (q (w 0x138430985d30466 0xfca0fac5b91446 0x3d405f8491067a 0x17ac0f987df114e) (w 0x146c0fa824d1446 0x112c30985d30b72 0x288c15984e103ea 0x17ec07b41f38c26))) (q (q (w 0x11ac07241f58c0e 0xacc4ba872103ea 0x1d3c28d80290c26 0x1a4c3a840e583e6) (w 0xadc182830b0796 0x39427187390856 0xacc3a6874b0e9e 0x174c1198a230a36)) (q (w 0x1d5424a81f30c26 0x7745c140298052 0x1d1c24a810681cb 0x11ca083c7710f5a) (w 0xee408387591772 0x281c15d80d9091e 0x7742a1874d090a 0x25944288029157a))))) (q (q (q (q (w 0x1d72083c6130b72 0x1d641a282f31126 0x121c4eb8085085a 0x23c41df859b076a) (w 0x41c4838b6f056a 0x21442e98abd0052 0xd0c042c61312ca 0x17ec4b48478820f)) (q (w 0x7ce3098a9b0b5a 0xaec12684451241 0x21408381f3140e 0x174c42889650b72) (w 0xa455e81dd0c26 0x41e2258484810b 0xd0c3ac80050eb9 0x214090857913f2))) (q (q (w 0x16e408382550052 0x4842c185790b0e 0x160148613010a 0x2304042c3390e9d) (w 0x27e401481210af2 0xbc39e4107800a 0x1401488c101ee 0x1b9c01940f78c26)) (q (w 0x77407b85770b52 0x184c51181070c0a 0xbc3fe40f78052 0x161416981210066) (w 0x184c07b85710b0e 0x100a002c0050052 0x24e436440298906 0x1d2207bc7550e96)))) (q (q (q (w 0x1c2431a874b106e 0x1d745dc88590e22 0x1d643a68aad02a2 0x12845cf41078466) (w 0x1d5a0fac8b303e7 0x25e40fa82bb8e26 0x1d7c16d87550e72 0x29f43ac8881020e)) (q (w 0x141e988a50baa 0x212c0fa87b485a7 0x41c16987c312fe 0x22942ea888114fa) (w 0x1ad2083c3d3000a 0x15d40af8a371456 0x1014236811d00fa 0x2e7c49f831f0802))) (w 0xaec39c411d8416 0x1d6408e829f03eb 0xf4c08384ed0b1e 0x23b)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2089209),(3,981874339568910491),(4,981891933634003099),(6,873801142919995547),(14,911231467481445197567542747164),(15,224855228514332),(20,77681416956048706668511368),(21,222656339492894),(30,126033542186047456325828627),(31,1035946125218578584),(32,106663500800149),(33,1017928977527095445),(34,633902378470248627224138178743),(35,1017931175744962711),(36,116011497177239),(37,129758010237125),(38,8634112161074939969691),(39,63475763668198435427893396),(40,106663500783765),(41,136355080093915),(43,112711016054933),(49,421968579764885573702909716409178833223698),(50,72846303901342956650905769),(51,8560329699925943459993),(55,968380584794800279),(57,76472491136442876606988440),(58,963859941059395735),(59,963870386755403927),(61,1062978719441445059),(63,16980582641),(66,14362935448),(68,7158165452001452933256),(74,1297054836503805975),(75,1728674),(77,873801142920011931),(78,120960977199258),(80,2089179),(81,72846340826355751168843929),(82,981891931754954907),(83,1040442027123564713),(85,351306061917151256),(86,6491123774565774360724352868352029),(97,115461405778073),(98,8117414157133615939737),(100,1148547112495407279),(101,1914091971288031279),(102,210015244001311),(103,1148518522038804630),(104,115463853326510728799469599),(106,130869688240410236721250326),(107,631420149132809441467375648930),(112,9408920470160737034395),(114,131405465510039),(117,11806195463340117188633),(118,6490564214786541294169268628471833),(123,1144046262183968936),(129,9298239994720410730623),(131,1121528264181604505),(133,76473265944728319213133980),(138,4685981961960439627817),(141,77077581330124838779936937),(142,41377089679485053028642533624574369847),(143,14094393464879741657182),(144,17114587310),(147,1396185707164540963),(156,6004321182253668927820097734909960),(163,1040444774828761246),(166,1058467421688979645),(168,139650460467263),(169,574473698252265855907775398024),(171,15168061602),(173,10920972421984172711944),(175,1040455772025512107),(176,75264192600716639987114153),(177,126037896212163589038473275),(179,1085498917742534847),(183,596759038582046463027678879880),(188,1053963273781854356),(189,195728774103108),(190,1116992771199557683),(195,1058459173606678686),(198,1787965339641208866),(201,1153061709319905515),(203,114859537981652103437107245),(204,120959433384009),(206,945901049773382152846901207096),(208,945824577541351404649922805790),(209,1725017211856044100),(210,76171182144862937689981130),(216,103916332425365),(219,846779546229661850),(222,9445872508402115772602),(223,1148518520964989081),(224,855785096552456355),(226,1058449279075770522),(228,911217564834510596294926811183),(229,16107577515),(230,129207314702514),(232,140754468872402),(237,628946084140271246017618886854),(239,71939757254711858424995998),(241,1878059873988960291),(242,140204713033950),(243,11806479191216153272361),(247,1794244),(248,563016480049291319),(249,1058472920119525563),(250,1053934680305180734),(252,131954214576300),(253,1612349146919657510),(261,1121523315238166681),(263,9445881505703886545070),(264,107214867447987),(268,1022646675111050293410137563159),(273,1017928976923287703),(283,12215058489),(285,572019281995685929),(287,1080982122096328904),(293,136904902926505),(295,1121525515335098537),(303,76171182041243305976504379),(305,9445818463005819003055),(308,8191322758108666937497),(320,990907379897049243),(324,1153061709319880887),(326,1153061708514123951),(327,3187019),(328,138554371448988),(339,140754603008190),(340,1720444884227645487),(341,1751970081485447198),(343,113262516986039),(345,140754603065531),(347,31133455786242757116747817),(350,139650796044470),(351,14429970591),(363,1396148323836420118),(366,405366852450582597),(367,1630365194897940554),(375,633901772789655527919218794649),(376,909835989534924979),(378,195717969240100),(379,1148547113099509926),(381,4686036005156035461182),(388,4685936919366223913033),(391,1148521271623344298),(392,4685954936512707018802),(395,14430101705),(396,71032952232065437472727198),(401,614078712491936917093268881560),(402,569517405213664151447910146197),(403,986394983572717723),(405,2804103279580172009500),(406,911232071944355007634801967177),(410,8191345271159337296032),(413,14130629349410131820618),(415,4612172461068717088818),(416,968380583385440407),(419,1044948926493917320),(424,32342123319908009335046172),(425,8523413693780588830883),(429,1139539913106489500),(431,1720477324451766382),(438,1053954476615459010),(439,2576101250941131395784070798860322),(441,139654890127590),(442,16980582552),(443,13577312604387992510505),(444,195719647174733),(445,1630372891680661578),(449,71939757254718455763452074),(450,1080982122096296133),(451,9445813951709476094112),(453,124809402450117),(456,70729171052474814881349786),(458,117579473290159948114051094),(460,38387564223372725196677199),(463,75264192600716640524058825),(464,140754603065527),(466,127007687401635),(467,127008827957397),(468,8670771448846790983843),(473,17114521798),(480,140203773485214),(481,112713432350856),(482,1153054009516925080),(484,633902378470253129171545276585),(487,218259165700130),(492,1148547663124029642),(495,14430134434),(496,14698569890),(497,628946084140271246017618624678),(501,71032730672951778725888163),(504,1035945572240924774),(507,1153042464845824152),(510,122609707712663),(526,881445951957044213214049804316),(527,129207314743448),(528,14094366414690983952478),(537,418884248469340188),(539,128657558937772),(542,14832853164),(544,16980582619),(549,1153060608935805114),(551,140754468872380),(558,210015244443679),(559,115457101651563058035015710),(562,940945655644488539371551129641),(570,75263565298804501731590297),(571,9408911463510231793814),(575,1121523315238314120),(576,139104396083388),(582,8191322758109472342169),(591,140754468823227),(600,14094393464882962882622),(605,139651869827254),(616,8892402627246200119465),(618,1058448729051619482),(631,9335110967619613073595),(634,90069069184355891866329122),(635,13355929156956256428111),(639,873798943896707223),(644,72241988714110318246510746),(646,74960559008592153927794850),(654,37783101322572609528234026),(656,55617340003330373889319048),(658,139651869827258),(662,77380661380295731948413097),(663,132507057873052),(664,8892402629447102455981),(666,1053952271551668296),(667,139104396091548),(668,140204712845502),(669,138554573168874),(670,71637525696214962529476771),(672,13422485529),(674,131957100691567),(679,13578415989046484197455),(680,13355951675504417628234),(684,14765162582),(685,13208350698567593484326),(687,17181958359),(688,14094924830806597451855),(689,1720571878760570927),(694,1324112719359836199),(695,37782916783066031587999818),(697,132507192058014),(698,131407411994782),(708,38387453542908282603651134),(709,1121513968382713910),(710,1071984270166909123),(711,8597223194671573516441),(712,628946084214071732561583390922),(719,139104932520089),(720,1720444882751512635),(721,29621708125842119395303462),(723,210019204194414),(725,999920077515235481),(728,1884259),(736,237501088940082),(743,66499000698574775524999317),(752,208915598639149),(756,139104932782249),(757,140754468823228),(758,1153049611067760800),(765,113812272791734),(776,1148554810352132283),(779,14094753694017871347743),(783,14362542201),(784,213859441066002),(785,563016481458847800),(786,216058464321554),(787,26374594578),(788,7932928714643200041113),(789,220457182003228),(790,567652135047507518371654696788342975217692),(791,544994935116857380),(792,3449209),(793,3481897),(794,3547457),(795,14020088505351744897096),(797,213310356422684),(798,216059135492124),(799,217708402933788),(800,220457316237342),(801,222656205258780),(802,1153058409979232408),(803,213860246470686),(804,1153060607593390240),(805,217708537167902),(806,231453774987314),(807,235302065684530),(808,1794196),(809,3514715),(810,1040449724778659998),(811,1153061709319905463),(813,3547451),(818,3186983),(819,3252519),(821,3350823),(822,208915598639163),(823,3186987),(828,3383607),(830,3449143),(832,3547447),(834,3416379),(836,1720492713923272766),(837,72846340961481333518287016),(840,3416411),(842,572019282264227881),(843,3252549),(845,71335294344902343807885467),(846,1878103311409496146),(847,1728598),(848,3219787),(851,4464621033075925188664),(852,855786745484386458),(854,3449175),(855,229254751731762),(856,1603340847884378153),(859,136904701452472),(860,210015244394575),(861,136901614051382),(863,1044962120432017571),(864,3449189),(865,1035946125218586774),(866,70730646850549705421611080),(869,846779545894019226),(870,139104395968713),(871,3416427),(873,3481963),(874,3187055),(876,136901613240344),(879,8744603470484557111450),(881,10805797016),(882,3481969),(884,227055728476210),(885,9298240007917838835907),(886,9187518998432873783449),(887,14094467229),(888,1058450378587398298),(889,1612345298024710191),(890,1071984270166769859),(893,195728975388708),(894,17114833069),(897,16644489273),(898,15772180658),(900,3416445),(901,1720444882952609847),(906,131957099831405),(910,14630445139),(913,1058466873409683663),(915,136353804779672),(918,140754603040951),(920,1080981568514629744),(928,8634112146777865838632),(929,70730646706404276883505207),(947,981884782848458815),(949,8892402629444485013660),(950,25703686185),(957,122608030015637),(968,139653682085999),(979,572015983460925502),(980,1080992568865448047),(983,878301993499820183),(984,195724143730795),(988,9150665994297548857451),(989,13355938164705535516714),(992,229256563843149),(994,140754468511931),(995,1117010368755318838),(996,140202162479287),(997,968389381894627481),(998,8560329699926816112809),(999,1071986469458452675),(1000,544989436484976690),(1001,68726389317673),(1002,13135162773048992120900),(1003,215509513912350),(1004,1040453574143393993),(1005,1720444884026351671),(1006,9298014799895098245269),(1007,139104127639708),(1008,3088695),(1009,4464575970687882510377),(1010,1062978719374139562),(1011,38085258972482823352860702),(1012,7895778474582541320242),(1013,1139541013624758459),(1014,129208120131762),(1015,115758447536633894559694889),(1016,93694961032856553415655449),(1017,1144046262788341919),(1018,544759813722670512407171031194),(1019,1148548761293119647),(1020,3481959),(1021,574473699359187614264108327065),(1023,1148557009375445199),(1024,1697925783156621341),(1025,140754468577483),(1026,7010605019008228155546),(1027,1148554810352296158),(1028,16040845503),(1029,1630371791967707210),(1030,1630365194897940522),(1031,1071985917487964323),(1032,1148549312122773662),(1033,76171182144862937689948357),(1034,14899929238),(1035,195720318345252),(1036,1080992561952702505),(1037,16712081640),(1038,14430027926),(1039,9187528013877794504872),(1040,572017632728244265),(1041,127008023060630),(1042,544997684701659177),(1043,544996034964029478),(1044,3383679),(1045,3137913),(1046,4686017992406457630776),(1047,14899962010),(1048,569517405213673166895515369621),(1049,17114521750),(1050,1153054010657808544),(1051,1030031100196445177233518551090),(1052,118211594150038),(1053,1657417029433278572),(1054,140204713009335),(1055,207266465431611),(1056,210015244378174),(1057,563016480049299512),(1058,544992184458739750),(1059,25703686200),(1060,69827109437495),(1062,120960373596361),(1063,1040453574143320214),(1064,140754200436937),(1065,3416421),(1066,120410953146521),(1067,572023680512278584),(1068,208915598811195),(1069,16108044397),(1070,16712081639),(1071,113262516822174),(1072,8781695141208057897161),(1073,136904701305001),(1074,1153061707843297487),(1075,1148521271623344282),(1076,8781695141208057634985),(1077,1513260607523635272),(1078,196819494158374),(1079,124258908332215),(1080,15839600859),(1081,119857237680279),(1082,1035941177416278213),(1083,71939794188723605458084010),(1084,1071985916682657955),(1085,13208364211565834723401),(1086,210015244501047),(1087,572025879535517755),(1089,27918278712),(1090,14094393464882962882615),(1091,77380661375798729592340640),(1092,12684951717),(1093,7896026188505233973311),(1094,195720318378052),(1095,70126220762173494508462216),(1096,3800470677031586553897),(1098,1396163717200535577),(1099,1085478024403820680),(1100,208915598762044),(1101,13208332681418425950249),(1102,1121524965579645097),(1103,1603350193397932105),(1104,1612358492768493606),(1105,17046167607),(1106,16980582632),(1107,15906611389),(1108,1612358492768493638),(1109,1071983718196240547),(1110,1720444884228071518),(1111,1657386792662171689),(1112,10920981429183024775176),(1113,127558852731075),(1114,3449191),(1115,932356736383549611),(1117,571993285255309899204398399638),(1118,4685896363877215911974),(1119,13208364209366475661353),(1121,15906562237),(1122,8191345281054807646370),(1123,936859236700323909),(1124,136904164745400),(1125,563016481123303480),(1127,4686036005156035477596),(1129,68311909709049317496742046),(1130,1711499815500619868),(1131,127008492937417),(1132,14130485214428430483478),(1133,8117553787416043864223),(1134,14899929286),(1135,127008492937411),(1136,945856013819046017100032434303),(1137,71032767728592055201939643),(1138,1657393389933281360),(1139,1153061708111864030),(1140,1657386792527724585),(1141,120960373465245),(1142,1139543212782231701),(1143,128656686538949),(1144,15705358435),(1145,9371999915327724838936),(1146,14765711508),(1147,140754603065559),(1148,1153061708514156719),(1149,1396148323836420134),(1150,1396172513293557801),(1151,13758865594),(1152,16980353196),(1154,64684541936387270565503131),(1156,131957302050973),(1157,1040435979809480854),(1158,11585127268431583174682),(1159,8523251547150365376681),(1160,13135541006139197554724),(1161,4612194985665668710460),(1162,4612194985665668546608),(1164,1058450378654703779),(1165,8892375589155761365145),(1166,140202632265839),(1167,855787295844130979),(1169,122060220317767),(1170,1711506412973932604),(1171,9335110951675620638893),(1172,7010587002960048496790),(1173,14094370921041806483550),(1174,8781708649257691013290),(1175,8671010170416655884454),(1176,16913113277),(1177,1720477324451766366),(1178,107605171330660042675683368),(1179,9372081025201866506308),(1180,11274756151),(1181,842274297670394025),(1182,128657827389637),(1183,129206710657187),(1184,128658296529007),(1185,210015244501051),(1186,1035950524204638402),(1187,8338932739496235008195),(1188,8892402629447102578844),(1189,15704498285),(1190,72241656452032362389504163),(1191,106663500816533),(1192,563016481055932472),(1194,1153061708111536311),(1195,1044957722989633672),(1196,140202699579566),(1197,115460264927385),(1198,118211594346655),(1199,100066833408057),(1200,11275280441),(1201,229255087276082),(1203,104575551794423932041486355),(1204,140754199961753),(1205,11437553315291949621270),(1206,138554573168797),(1207,1878119250502975586),(1208,76775607935975732257636522),(1209,999917328870596761),(1211,25234309241),(1212,17047142463),(1213,14429184023),(1214,881485247728355371951600754724),(1216,1135009372893061174),(1217,14094393462680986837086),(1218,8523364151435908800665),(1219,13020618931),(1220,8818588616709818097800),(1221,72846304045475188969119897),(1222,139654084771951),(1223,131956831412335),(1224,1917027),(1225,1603350193733214249),(1226,10403119253),(1227,8892402629445491703964),(1228,8781690634857772146863),(1229,14094147732),(1230,8560329705973794521246),(1231,1040453574143393999),(1232,129206710624419),(1233,128106796474565),(1234,14765711556),(1235,990907379897032856),(1236,9372026984762365821119),(1237,120960373203097),(1238,13624737989),(1239,120960373579976),(1240,136905372786872),(1241,1153054010523590816),(1242,1878059875398467634),(1243,1720444884228071486),(1244,17181941948),(1245,16980304020),(1246,1720444884227596335),(1247,8560329705973794463902),(1248,14094366441079263076446),(1249,121509458256066),(1250,112163609436357),(1251,1049456924771803284),(1252,968382784556253333),(1253,70126184003807081819349128),(1254,1342130966160039973),(1255,139104395952316),(1256,85772108750997),(1257,1720444884026613839),(1258,7010587004609114611861),(1260,1085496718316200105),(1261,1720444883556851791),(1262,120960709140681),(1263,8117553796212875288733),(1264,1040445327000658083),(1265,210015244656687),(1266,1044962122311000235),(1267,1062978720179380407),(1268,1153060607593324731),(1269,1153060606049755323),(1270,29621708112329671178600470),(1271,120960977592474),(1272,69293758047160790948467864244087668764),(1273,140754199847065),(1274,1040449724912754841),(1275,11437553313642615029798),(1277,115463853326510728799469615),(1278,1148544913472184495),(1279,14093884491595019575358),(1280,229263408775218),(1282,8671010170415783207082),(1284,136904701313193),(1285,12618253041643951898694),(1286,127008291610825),(1287,1144045709810909342),(1288,1153061708312854702),(1289,120960373579971),(1290,140754603065551),(1291,11437733509854981980215),(1292,1441184869865873447),(1293,963875334557728919),(1294,4612172441276031369264),(1295,1035945575462150246),(1296,106663500767381),(1298,1148557009375445182),(1299,1720444882751512638),(1300,1153061708312830135),(1302,14093884491596361850967),(1303,117658147291287),(1304,25502392365),(1305,139104932913353),(1306,1153061708111863998),(1307,1062978720179380399),(1308,16712081577),(1309,140204713017564),(1310,1071985919434211494),(1311,17114833084),(1312,127008023060575),(1313,1071985917353828522),(1314,1720444884026613847),(1315,130305551278274),(1316,995399983804268701),(1317,13356519129057466269770),(1318,544997684500004920),(1319,118211594526868),(1320,1153054010657964233),(1321,210015244476447),(1322,140204713058491),(1323,16980517051),(1324,1085494517279801480),(1325,13020651699),(1326,1062978718233223331),(1327,1724912746170351664),(1329,16980263060),(1331,242662544862056434120058617881),(1332,130307363242181),(1333,124808261599429),(1334,16980517099),(1335,195721459228708),(1336,1067474072060133531),(1337,1720444884228071483),(1338,14430085268),(1339,208915598770235),(1340,1153061706232447158),(1341,11437526295343385591830),(1343,9408924972110090559647),(1344,140203907727547),(1345,963872587053187123),(1346,25233924137),(1347,75264118741668456721490103),(1348,11216124833512066236456),(1349,107212853936277),(1350,195720317820963),(1351,120960373563587),(1352,8781713157805590405283),(1353,89620667891861),(1354,1148520721666203814),(1355,131405465313438),(1358,1153061708111470767),(1359,1134990677303566423),(1360,14765555891),(1361,136904701190297),(1362,195720318345284),(1363,76773726363573865208463530),(1364,121510129410196),(1365,16107151469),(1366,12483739699),(1368,70730646913600100204798038),(1369,572025878461775931),(1370,572025879535648827),(1371,97318457401512),(1372,1062978719843999914),(1373,1062978718837366954),(1376,1148548761762881719),(1378,25233924151),(1379,14362288201),(1380,14362935417),(1382,88521290481813),(1385,119860459299015),(1386,1810604),(1388,819742003801809045),(1389,9335124487216131555484),(1390,16712081609),(1392,633902376736029476273035395222),(1393,7932955736241568293017),(1394,12684927138),(1398,132507192090782),(1400,9408879925118163730598),(1401,563010433741979690),(1405,139101912670395),(1407,17114833132),(1408,1148544913472151727),(1409,136902688039081),(1410,136901614297225),(1413,8523224525002509721750),(1414,9408915964910835785879),(1415,14094270612),(1417,72543740522151658934304928),(1418,13909408043660213051440),(1419,103914654646424),(1420,77077544364569200577241246),(1422,8781690634858913095846),(1424,9408663729243554046105),(1425,140204713033935),(1426,141302211166404),(1430,140201558532279),(1432,140203705950367),(1434,860287595661549730),(1436,8523395679382683369625),(1437,1148547113099706558),(1439,140751247286432),(1440,14967038126),(1442,842270998262964375),(1443,418884248804884508),(1445,1117024664688181316),(1446,13577366650333441122352),(1448,124258908389559),(1449,13422764119),(1451,1139540462862434491),(1456,102265185853589),(1458,1062978719843868847),(1459,206720401080441),(1461,138554573144173),(1463,140201558532283),(1468,1144031966519083129),(1474,1711499815500619836),(1476,74962256307206961366515768),(1477,918840988155527317),(1486,8670969634721742938274),(1487,124258908389563),(1489,1144031963297857657),(1491,8707921672961711890605),(1494,1053944575909773375),(1496,9408879933363896836265),(1500,12483272765),(1503,15385080012813586153514),(1504,1035927978377003071),(1505,1053942376886517823),(1506,113811936993429),(1508,13208688504274579939426),(1514,14094393464882962882654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2314781,get4 s2314781 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2314781 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aea15dc0050ebd 0x22f208ec2bb023a 0x134c0fe8451024a 0x15d42e4831f11be) (w 0x24e414f81f5173e 0x174c014806b0e96 0x643ac82bb023a 0x13b410583d30b1e)) (q (w 0x97c3af4019820e 0x1ae3a680298eba 0xdca00cc0050032 0x1400c811d89ba) (w 0xe144d24019820e 0x26ec22280830922 0x6430c85d30c32 0x41e4b787168033))) (q (q (w 0xc0c1f741f5910a 0x10142368ad90f5e 0x10a105c3d30802 0x130418f80439526) (w 0xf4c00c803f0dde 0x130402142d38ba2 0xb844d188310046 0x17441e9801905a6)) (q (w 0xb4e1e989c68087 0x2692014c4450051 0xab43a680290bda 0xcc4c383ff0462) (w 0xc8418f84c5070e 0x91c4ae84ed159a 0x6400282d30086 0xa62e985d107a6)))) (q (q (q (w 0x2b342488b3f047d 0x10e00c89a511ea 0x8fe5458a931391 0x15fc0d188e1126d) (w 0xfbc1798a6b1332 0x110c2238445047e 0x89c2768043085a 0x174c00c8005048e)) (q (w 0x11a401984050ba2 0xf4c014840108da 0x82c56c8a748087 0x1004202846d0086) (w 0xa61e980190052 0x15fc4d4827700d5 0x2654276899902be 0x88c2ea4043823a))) (q (q (w 0xcc56c8a6b0086 0x11a42368023017e 0x142008405047e 0x2694014861907a6) (w 0x1d5a021c01911ea 0x97c34a874d146e 0x18643ac87390eba 0x291c3af89a505e6)) (q (w 0x20e432a8029000a 0x2a4c51086c307a6 0x23d400c83030046 0x1ae4d2804305c2) (w 0x1c2408eca770eb9 0x1d343af811f0e2e 0x5a40fc81cb04ee 0x218c127814116d6))))) (q (q (q (q (w 0x114432a806b09ba 0x288440a86c31072 0x9402b89311526 0x10c17083030046) (w 0x144d288f5132a 0x18641e98019002e 0x27141f740438052 0x111c40a88dd13a2)) (q (w 0xa4021847d0886 0x2d9a014c3d30032 0x1db42fb40438c62 0x175202bc5f112f2) (w 0xaea035c24d103e 0x175427087590476 0x1d2c3aa824d00d6 0x1adc2a0406b8e72))) (q (q (w 0x164c01441418e42 0x1d620afc7510d6e 0x1ac0a0815f1362 0x10443a7406b849a) (w 0x1ac3ad8721141a 0x1d6a0a0c7530ea2 0x1ac0a08721081e 0x1a0438089768283)) (q (w 0x29620afc06b0eb6 0x1c84208874f0636 0x5a6035875b002a 0xc6c4278a1709a5) (w 0x49427884cc8347 0x68c3a7800f1162 0x18cc41485f908a2 0x128454286ff0dee)))) (q (q (q (w 0x25e402b8543131a 0x1c843a589390ebe 0x5a43ac873902be 0x20ca007c06b0eb6) (w 0x11ac43281e501ca 0x3e007860f0a72 0x1d4202bc121041d 0x1c8400780e5881e)) (q (w 0x2d32007c06b0eb6 0x176a0b4c75903d6 0x18220d1c2c51296 0x2d343ac41cb88d6) (w 0x68c0e585430ae2 0x68e3ab82930eba 0xcc1108125125d 0x128459d87f70526))) (q (q (w 0x267a0e5c9fd0af6 0x161419084d30b86 0xd4438a8a4a841f 0xcc0638a7f0fee) (w 0x16f4092812b041e 0x874110880103ce 0x1c240e587570346 0x1bfc37286f90d9e)) (q (w 0x11ac4fe87010c6a 0x1d6c3ae840f0ea2 0x150c2b881688347 0xcc190840682d3) (w 0x27f439c81690fee 0xcc190847682d3 0x5a43ab857b0fee 0x1640d1416993fa)))))) (q (q (q (q (q (w 0x11ac37f86e502d2 0x57c542840f0ea2 0x1d743a587391272 0x1ac3ad8141001e) (w 0x16441941698e42 0x1d440b4874d05ae 0x1ac3ad815f081e 0x5a63a589390e42)) (q (w 0x244217834f0835 0x1f5c32c863d0c4a 0x16fc101812b0c82 0x205402c821d0442) (w 0x210440081e708a2 0x49c0ce887d14a6 0x1d440b4875f12f2 0x1a444148635081e))) (q (q (w 0x1be437b87010e12 0x57c007875d150a 0x1d2c49c87390282 0x3e035875b0e42) (w 0x16f4235891d117d 0x88410f82931146 0x248c25f4091825e 0xa4c45186090a86)) (q (w 0x16f449184bc824f 0x16409781270436 0x1fe437b86790122 0x21f43af40918dfe) (w 0x20a4048845108d6 0x2d9c3ad80e50dee 0x1d543a587211272 0x1ce4035875b001e)))) (q (q (q (w 0x279455b85b4801f 0x154c22b885680d7 0x3964ca87dc8123 0x294c32382ab13a5) (w 0x4ae26f888e824f 0xca0a0c09f0fe9 0x6dc2128429075e 0x11b43d741418282)) (q (w 0x57e1ee8401080a 0x27bc01988db11c5 0x2e7419384d50852 0x7341ea886f1342) (w 0x21c42ea4169840e 0x68e29d8870833b 0x1e8a0e5c0051319 0xdd20e6c7a50a8e))) (q (q (w 0x11143e289b905de 0x51a0f3c6190ba6 0xf7c26584cd0642 0x11f447a41478b86) (w 0x218441188d7074e 0x23d41c583ee841f 0x1fbc513422387a6 0x1d443a989790e72)) (q (w 0x89e2f882130eaa 0x133211dc2af04e5 0x9cc4b88aa703b2 0x14541d8836a83b3) (w 0x37c00342478a22 0x97e02883ec849f 0x42a155c07d0d85 0xfb41f480550fbe))))) (q (q (q (q (w 0x1ac288410b87ae 0x136c1e9839e80d7 0xb4e44587668577 0x50216dc5f50bee) (w 0xf84193842909de 0x2c254824685df 0xce602883ee8643 0x27621a809f0139)) (q (w 0x81624d82050dd1 0xf84462893d0851 0xd0e13f8842867b 0xd3e17e8a8b07dd) (w 0x2c3a1c3c4311085 0xda452d438b812e 0x9c56a884c873f 0xa1429486428773))) (q (q (w 0x190a1eec5dd0bb2 0xf761ee8431085e 0xda403d8ba70879 0x119c21243ff894e) (w 0x116c22b8794880f 0x261c17e8aa08837 0x6a60d48a708857 0x15a221c00d004d)) (q (w 0x185454088f90aee 0x115e4ac8b3880af 0x2a9a0d2cad30349 0x116e016802f0476) (w 0x26c0498361004d 0x632049c18b0306 0x914314418d8402 0x11ce234897288db)))) (q (q (q (w 0x19a146c28d12b1 0x1f62033c4df0636 0x11de18d84df0f9a 0x2c041ef80711631) (w 0x1c623587d9109e 0xfa406189eb0515 0x183c37e8445147e 0x14641a685128187)) (q (w 0x9840ca84f488f3 0xe433986af121a 0xe8c031802b0076 0xa944b589fb01a2) (w 0x1a140ff87db0e16 0x101425283408073 0xee4c5831b0d16 0xc62130c8730809))) (q (q (w 0xe0a18cc4df0942 0x1dfa1a0c517075e 0x22443b7417d82fa 0xc0a1d1c77f0e8a) (w 0x255450843af878a 0xfa2241c56b153a 0x286c11443af875e 0xe8c3d54485845a)) (q (w 0x29741c083208747 0x12fe4af8342897b 0x2622260c71d0ea1 0xf540a044c58756) (w 0x132e5df86e08283 0x1eca1d4c18b0751 0x252c2ec44e38f72 0x13be03e83ee89db))))))) (q (q (q (q (q (q (w 0x138a27ac7a910ad 0xc9c19e44e38396 0x16640dd88a0867b 0x146e2a686e50ff2) (w 0x26f40e184cb1699 0x153428d871b136e 0xb242cc41c3893a 0x1c6c38486e50bb6)) (q (w 0x15342fb882d0e2e 0x1a9415186468593 0xeea265c2c90386 0x17642a8859706e2) (w 0x1c6c38486cf0dca 0xdc431e43bb8e2e 0x176c2ec80af032a 0x3fc0ac8134832b))) (q (q (w 0x22842e68599042a 0x1c3c45a86310dca 0x15443dd81950e1a 0x192c33387d70a9a) (w 0x34e0e182c901a6 0x1b842ec886b0b2d 0x34c36986cf0e1e 0x153426583bb115a)) (q (w 0x12e41ce855081ff 0x1c6438b88b50d9e 0x12742a683990bea 0x22d4372832c82b3) (w 0xcb20cac7190e36 0x1b4436788b50dc2 0x3fc0ca88ad01a6 0x34e0ac849d0a9a)))) (q (q (q (w 0x3fe2f189ab0fbd 0x566250857d0a2d 0xfca0cac3a707d9 0x1fcc16041c393aa) (w 0x8261048484842b 0x85610a85811659 0x4d2164c3250d85 0x296a192c64b0cce)) (q (w 0xb2447a432d85e2 0x154c3eb42c9934a 0x148c0f58a1c8733 0xc041de834a873b) (w 0x5ac0d5816c8697 0x4ec27f808882d7 0x9c1a382fd02d6 0x22600982450696))) (q (q (w 0xfb20b6c6430ced 0x214c0bd41ab8b86 0xbcc28c85cd0df2 0xefc0c383828697) (w 0x150c244882f01d2 0x1d7c499835f08a2 0x20a45a882bd00ee 0x12a40e285cd0dee)) (q (w 0x1544a780b30172 0xf9417e834b0fbe 0x1c9203bca3f088a 0x7142e68453107e) (w 0x154059872b0e6e 0x61e2078a3f0fbe 0x1cdc479845310ad 0xaf620787310e56))))) (q (q (q (q (w 0xd2e0a4829313a9 0xe9e4e0811f0bf2 0x1e8c16f82dd1119 0xe9c20d8453039a) (w 0x1bdc42986cf1052 0xca43ac85cd0df2 0x25c0c3875f057a 0x7bc55083e90d3e)) (q (w 0x14644dc861b00ee 0x1ef203bca3f088a 0x17ba0c3c7b7149a 0x29343c641cd888a) (w 0xaf63ea840b0f16 0x1e2c3c98a2d0f19 0x7bc0cc87870f0a 0x214c41482bd05e6))) (q (q (w 0x14dc2e686f90dee 0x1dc393805506b6 0x11142e58a3f039a 0xacc408894480ef) (w 0x9c040828b0786 0x2c5c24380db017e 0x36c1c683e907ae 0x9c3248389090e)) (q (w 0x179422280bf036a 0x277c1cf814081b7 0xf5421f835b0132 0x66605a88728283) (w 0x217a0e6c36b0a25 0x29a42e442bd81ce 0x6761ea819d03de 0x45216ec13b0751)))) (q (q (q (w 0x151c27988190532 0xe361ba875c822b 0x167c03f800501ed 0x28cc45284e7071a) (w 0x9f452f40f78eba 0x7ac3ab85eb144e 0x54439c81150ea2 0x1d4c3af861900fe)) (q (w 0x644f981e7000a 0x18642e982330b3e 0xdd4220807f0eb2 0x16446c85fc8033) (w 0x1d7c200840508a2 0x3dc00c4115800a 0x93c13c40198eba 0x191207bc9190316))) (q (q (w 0x1a404543758c3a 0x279413b408b81e6 0xd410e438d937e 0x294c4ed8646806b) (w 0xf540b485ce873f 0xe9e21a81ef0ca2 0x62c48c89310641 0x22405180328753)) (q (w 0xf7c03784048777 0xc6c26b86bf1166 0x191c141863a877b 0xf0e2ca839b0bb6) (w 0x29ea1bbc52706ed 0x90409785cd0fc2 0x177c0b884788483 0x194c386825b0832)))))) (q (q (q (q (q (w 0x1704327864d0cb6 0x208c23e819487af 0x6561e982bb11ae 0x10fc0a085e500f5) (w 0x21b4379832480f7 0x296c1774141892a 0x1ee24f843f00f6 0xfa41f683011715)) (q (w 0xec454b42ef812e 0xec628a85110fe6 0xf9613b89e5031d 0x1d4a1f5c20d07d5) (w 0x1ffc59644198142 0x183432b441b944a 0x18142c38120887f 0x183c41e82b3008a))) (q (q (w 0x11e60cc8272808b 0x86c1bb8a8d026d 0x1b7414e863d0cd6 0x7242b387e70dae) (w 0x80410d41c98a46 0x13941dd429d951a 0x12542b089f086ef 0x132e04b83ec890b)) (q (w 0x10ca273c62b0cbd 0x110a219c19f06f2 0x24c019835d116e 0x30a049c1890306) (w 0x66413d435d8796 0xf2e103823b0333 0x29da221c10b00a1 0x146e38484ff9296)))) (q (q (q (w 0xa2a293c5cd0df2 0x27a41f945419212 0x25c54782ee8a8f 0xfcc085830285df) (w 0x2522a6c02300aa 0x2d4003409589ce 0x80c02e821e89cf 0x226c11e83070c42)) (q (w 0x19e437f87f9025e 0x4031423d8dee 0x642081ff0072 0x2a4201ac0370069) (w 0x110c2ac40378952 0x18e48082ee8073 0x11d400a847f06e5 0x164c0148b03062e))) (q (q (w 0x561e9895d0bae 0x25a401f83c514d5 0xfe42e861d15ba 0x21bc01f80150eb1) (w 0x20ea00ac20707a6 0xfe522871b0dca 0x25b404b829101ed 0xfc27189e70fda)) (q (w 0x1d4c10385cb0ea2 0xdcc29185930bae 0x1d7c2c980150bae 0x3dc431837281ef) (w 0x21207bc5d70b26 0xdcc30e8add12d2 0x1d6200ac5d7002a 0x5607b801510ba))))) (q (q (q (q (w 0x3de42e82bb0051 0x1ba15dc2070fd9 0xf4c1038705127e 0xfae25483ea860f) (w 0x2224091802106b5 0x5400c412387d6 0x97e04b825e802b 0x6660848199123d)) (q (w 0xea200ac0050029 0x2d406b43a98522 0x81c0ce40d78042 0x13840d1419d802a) (w 0x54220819d0baa 0x27bc1f38346833b 0xab41128033009e 0x12ac19384db0d52))) (q (q (w 0x2c1410385c9013a 0xf5421b8021069e 0x13e0ce8249002a 0x840278a930ca1) (w 0x540ce8249086e 0x68e21a89ee809f 0xcc0d189950ca1 0x54124809d055a)) (q (w 0xb9c1f741a3833a 0x28bc118810d064e 0x9240d180e50446 0xf542e4804f033a) (w 0x13e00a8441040e 0x13c354843d02f1 0x67412481a301ca 0x13e00a82070882)))) (q (q (q (w 0x54027843502d1 0x12841ba8372802b 0x10a41b48b9f04be 0x1ec0508015086a) (w 0x283a027c3d5127e 0x270c19c407b8782 0xdcc1ba8add04be 0x2e7c25080e5812e)) (q (w 0x127a0b4c015012e 0x140b441798c16 0xcec513416983ce 0x1d4c3a884c108a6) (w 0x2a84216819d869a 0xb8c1b28b6f0ebe 0x5a4382804f0526 0xbf417f8b128347))) (q (q (w 0x1d7c17d842d07d2 0xbc06c80e7056a 0x150c03d851902ce 0x1d740d185170a2a) (w 0x129c04b8293002a 0x79c0b4870504d6 0x11f403e85d28347 0xfbc46e8405047e)) (q (w 0xb8c17489a50dde 0x68c15f807b0a2e 0x5a438284a704d6 0x12f203ec015012e) (w 0x25b20b4c18b114e 0x1425d838302ce 0x62c254800b002a 0x7143f58291009e)))))))) (q (q (q (q (q (q (q (w 0x364244416780fa 0x2aec1be88090066 0xc8452e803716ca 0x62c0e2816902ce) (w 0x13c03e893f0952 0x201c0bc896c809f 0x1ec1c183410976 0x8c12380df002a)) (q (w 0x9b438284a9049e 0x13c137893f07aa 0x12845b780e480fb 0x9b4382807d02ae) (w 0x12ea0b3c015009e 0x59e00a8167000a 0x1f7c22684bb0399 0x1ec0d5816702f2))) (q (q (w 0xc9c0208157001a 0x9bc06f870500fa 0x13e00a804f04da 0x1284493800501c9) (w 0x21e400a85c5094e 0xfba03dc04f004e 0x2e7c56d85310dd6 0x21e404b802700f6)) (q (w 0x21e4265407b809e 0x292403d407d809e 0x144a03dc04f00fa 0x1ec06fc38f0702) (w 0x1043ee407b80fa 0x144457d85c5094e 0x67203ec87910ee 0x69440e875f1146)))) (q (q (q (w 0x171443980050a2e 0x1f7c297827304ee 0x37c013807d036a 0x543a5842d1492) (w 0x145a03ec07b009e 0x25c2e28a5b1426 0x1f603e804f10f2 0x37e382804104f5)) (q (w 0x13c43c807b00fa 0x1c14193827a80f7 0x17144968a5a80fb 0x13c43c807b00fa) (w 0x1c1402081aa80f7 0x2aa4027887902ae 0x60c0068041004e 0x13c43c80970e0a))) (q (q (w 0x60c56a407d80f6 0x79c498416780f6 0x59c1f482ef14d6 0x25c0ab807d04ea) (w 0x13c43c807b0306 0x252402a837480fb 0xc741b941698b8a 0x1bac4a3832d0c12)) (q (w 0x21e404b801502d2 0x1f452d85c5009e 0x5a60f3807b0a0e 0x13c43c81830715) (w 0x3120b4c16900f6 0x204c56a837501e2 0xbf417f802703ce 0x17140c1801505e2))))) (q (q (q (q (w 0x1f4138826514b6 0x6240b480330a0e 0x59c1f440c580f6 0xb840278879012e) (w 0x31603e8a5b018a 0x1f3c1b086ef004d 0x60c04b80c50a1e 0x296c2e2804f10f2)) (q (w 0x29c203dc07b00fa 0xa203ec0211492 0xc4c01440c585fa 0x1f429780c5065a) (w 0x230c0ab8b9f04ee 0x13c28085050a06 0x3161e9893f00f6 0x2e9c3f282e904c1))) (q (q (w 0x9cc13b85c514b6 0xf0407240f18306 0x99c38281f30136 0xa1c49f807b002a) (w 0x13c1e980c501e2 0x57c27788c882af 0x53417484050802 0x1aa42e28a5b174e)) (q (w 0x314078801502ae 0x2e9a078c04f07a6 0x5362e28a5b05c6 0x3c41f488f501be) (w 0xf4c49f804f0306 0xd8434d40df818a 0x1060208705094e 0x9c17f8ad51349)))) (q (q (q (w 0x14245cf40f181be 0x104078815794b6 0x13c06f8027149e 0x3141e9893f00f6) (w 0xb844ad820a8083 0x1bbc010802305fa 0x340ab40c587a6 0xf4c49f8041018a)) (q (w 0x3603d804f002a 0x1061db83ab0911 0x49426784dd001d 0x8dc38c867d13ee) (w 0x11441ba85910bea 0x1d7c020803301d2 0x142c37782e1000a 0x2e413b80470312))) (q (q (w 0x266c05f80c100aa 0x342a180150e96 0x55c38281fd094e 0xfa023c04f00f6) (w 0x217455187590a46 0x2e6002875f0032 0x89c060ca3906e5 0x7f400a874b0172)) (q (w 0x1d4c002875f03ce 0x28e455183728173 0x543a580b91272 0x1d4405cc1e7000a) (w 0x1ec2a183ff018b 0x37e5458705001a 0x13c03d8157008e 0xbfc0a6802681d3)))))) (q (q (q (q (q (w 0x1c1402380e907de 0x11e027807b02ae 0xfa417f88eb004d 0x141413b81b5114e) (w 0x1ec0278157008e 0x9c4027807c808f 0x15fc1b9407d808e 0x2e404e87230066)) (q (w 0x1ec2a180050ea2 0x14bc1f68a8b001a 0x1f6382807d0fbe 0x2a2c1f381ef0189) (w 0x2924006807b0a86 0x11c382827100fa 0xb4c17d409d809e 0x14328875f119e))) (q (q (w 0x1f7c04e875d085a 0x5428c807d1492 0x3403d8543009e 0x36023870504e2) (w 0x145417180df07dd 0x1c1413884a7001a 0x2924140407d808e 0x3428a82e300fa)) (q (w 0x13c38284a704e2 0x79c072400d808e 0x2e7c04d84a10782 0x5449f8047001a) (w 0x2d41d4400d80f6 0xf540f386f11232 0x36027800d012e 0x941814047913a)))) (q (q (q (w 0xb0c09e816107ca 0x3400a83e30066 0x9642e800509ba 0x137401280310719) (w 0xfec02d8720804b 0xbe01781db060a 0xb8437a80411339 0x114c0178acd004a)) (q (w 0xfa44ca8751079a 0x2a8c26e874b07da 0x10b438c86ad0ea6 0x252c2ed827d09da) (w 0x1c5c38481e70eba 0x21740e5804705b6 0x54002875f001a 0x4f40c283e2804b))) (q (q (w 0x942e3809703b2 0x252c2ed827d09ba 0x1c5c38481e70eba 0x21740e5804705b6) (w 0x54002875f001a 0xbe27c8756804b 0x6ac4ca827902e2 0x9f401284930b8a)) (q (w 0x252c27685db085a 0x1c240f3875d1546 0x11c16d87170d9e 0x1d7c006885d0396) (w 0xa2012c015000a 0x942e8819510ba 0x12c0ed402589ba 0x14ec23184a305c2))))) (q (q (q (q (w 0x7bc1d288c5067a 0x1400683d5086a 0x1d62023c85d03ce 0x72c0128751007e) (w 0x143af800d10ba 0x3dc01fc0470ea6 0x1adc376824c808f 0x170c01f885d0052)) (q (w 0x960238015004a 0x34012894b0031 0x17a400280c0804b 0x252c0fa403f804a) (w 0x1d2c00280190ebe 0x9400688f1002a 0x2f0408385f6808f 0x54308875f11e2))) (q (q (w 0x1d74006894b004a 0xcaa025c04700fe 0x13e425980af01f6 0x1b3c17985db1462) (w 0xdc44d286c10e12 0x162421687190e2e 0x20843a182fb0bee 0xfc478874b053e)) (q (w 0x9400a86110ebe 0x1fc3ae800d1296 0x1082025c04b008e 0x19ec38b822112f6) (w 0x4bc5e1896f046a 0x54478874b0aae 0x1d0403f875d1296 0x18443af80250096)))) (q (q (q (w 0x1d5401f800d008e 0x943aa403f804a 0x140f38372808f 0x1e9c3ab404b804a) (w 0x1b1414f8ab10616 0x1451c8add0ebe 0x9400680150e96 0x360258047007e)) (q (w 0xfb44d282ab0591 0x19b43a6401587a6 0x54384842d001a 0x84c0ff82a5106e) (w 0x1d3400c80050ebe 0x2b7442e83d3001a 0x3b200ac61d0ba6 0x1c7c217863501d6))) (q (q (w 0x11442fc8ab30612 0x1d3c46e87d30532 0x1d542d88bb90e72 0x1d4c1e289a30e42) (w 0x1d2c1d38a8712d2 0x187451c85d3002a 0x1d7c42e881b15ba 0x343a68019000a)) (q (w 0x141b940158052 0xe72012c0190bae 0x1adc11987390532 0x1d345dc8759004a) (w 0x64002875f001a 0xa42eb8102807f 0x3400c80050ebe 0x1fc4390403f807e))))))) (q (q (q (q (q (q (w 0x1d4c51387190cfa 0x107c2038318808f 0x194421a824b132a 0x8cc0238aa307aa) (w 0x2a8c3a58151155a 0x3401288631412 0x11e01f80050ebe 0xc6c10785430229)) (q (w 0x174434f87510052 0x1d2c0a88aad0466 0x944318a0909ba 0xfc023800d000a) (w 0xadc20686d8804b 0x21c400a87510982 0x8cc2e885191296 0x16c451c87390ba6))) (q (q (w 0x1d5430e88510e9e 0x1d3400c802510ba 0x23f42c54029801a 0x1c344a0867d002a) (w 0x1d540148a77156a 0x1d7c006874d0e72 0x6442e8a39000a 0x18742e9823310a2)) (q (w 0x14d43c64005804a 0x560ff89ec801b 0xdda00cc5710741 0x22c2478487017a) (w 0x4c12283c70242 0xa60908b3a804b 0x143a01fc1210c11 0x9ea023c5110126)))) (q (q (q (w 0x2d14025c27309ce 0x63c0108872809f 0x242c04b405b8722 0x15c070407b8562) (w 0x53c084804b04f6 0xac411880a100f6 0x484560404b840e 0x1724086814f098e)) (q (w 0x81c15882310096 0x13406b80a48097 0x4ec1c8805701c2 0x284118804b0286) (w 0x11e2025c2b1040e 0x234a02dc39100b6 0x37437180b70082 0x664027810f020a))) (q (q (w 0xff456082070142 0x10615881c1048a 0x143df8af30f65 0x103c579872e80f7) (w 0x9f403d869f153e 0x81c050804f02e2 0x9141fe8ac10a86 0x21ca03dc2b10382)) (q (w 0x28403d88670082 0x1be4367802e8083 0x1d6c017c8f10b9a 0x142a1857716d6) (w 0x1a44698af1007e 0x1040b8810504a6 0x8cc027810f0b92 0x12c02d8199152a))))) (q (q (q (q (w 0x1410380a10562 0x2b840eb83ca8083 0xac410380a11452 0x25a025c02d0062) (w 0xc415883cb030a 0xb9c277404f8142 0x2a540c2850d04a6 0xc415883cb03a6)) (q (w 0x10402785c90142 0xfb202dc005040e 0x81c02d89050fba 0x75c560804b08fa) (w 0x28401882b10796 0x2b042358041009e 0xac405083cb03ae 0x292025c0410062))) (q (q (w 0x9cc13d804d016a 0x8c406781d30296 0x284020802d0096 0x120a020c2b1040e) (w 0x2ab44b1404b8c2a 0x185450a404d8df2 0x105c12e404f8ad6 0x1ee228860080b7)) (q (w 0x1b1c436821707f6 0xc2c24a86af0d56 0x5f43ce878f079a 0x8e400280a10ea6) (w 0x1f1a03ec0050f8e 0x2a0c3e8407f800a 0x1dd40b188828127 0x125426080930816)))) (q (q (q (w 0xb440cb80948127 0x273417a409584fe 0xb3204dc66f0c42 0x197431d80ef0322) (w 0x96c12e808d0136 0x1a3435e8687113e 0x4cc098806100be 0x5435786e90c9a)) (q (w 0xf3413f84950b46 0x1e743c7877f0f7e 0x1f403f809302fa 0x2843a9808500f2) (w 0x7c43cf405f800a 0x23dc279805e80fb 0x1fe27287fa80bf 0x260442184bf046e))) (q (q (w 0x1cd2046c3c70ee2 0xadc533874700fe 0x12dc11c8343092a 0x12dc04681ff078e) (w 0x4842978262811b 0x1854248848701ea 0x1342e64093878e 0x8dc0508753079a)) (q (w 0x234026c42d0126 0x23dc0508753079a 0x13c5b7819300be 0x15ac02586150526) (w 0x29442968120811b 0x1f43f1842d0e7e 0x23dc04687651506 0x2dbc0c9805f078e)))))) (q (q (q (q (q (w 0x12c30a8293009e 0x13402f407d8ad6 0x23dc3bb81930096 0x2dbc03e856b0c2a) (w 0x902026c293009e 0x1394186873b0432 0x14a431d85b30c42 0x1342ec85e10a32)) (q (w 0x1abc3fc82010406 0x1be437f86f70e12 0x8e424a8ac51002 0x1e043bb8761079a) (w 0x23dc050875300fa 0x2dbc0c9805f078e 0x12c30a8293009e 0x1fc399404d8ad6))) (q (q (w 0x1abc1d1867b112a 0x1e743bf83cd092a 0xf1c026876f02fa 0x13c5b7819300be) (w 0x12c0508753096e 0xa4c2b5861511ee 0xba41c1404d800a 0x217c0ea82f7140a)) (q (w 0x128447380e70242 0x10b4049404f8142 0xd342b783f1143e 0x1eb45b285170a32) (w 0x23dc3cb83cd0f56 0x1d4c026856b0c2a 0x17e00281d50142 0x1c1c218842f0129)))) (q (q (q (w 0x54533868d0cb6 0x28042e086e907ae 0x7fc149805f0926 0x1d4c47b8797079a) (w 0x1de43d6827f0142 0x13c3d587690472 0x15ac30a804b0bf6 0x185403d8005009a)) (q (w 0x20d450f40158ad6 0xcc06c80050f56 0x17ec02780150242 0x15ac30a88f70096) (w 0x64a00ac057009a 0xf7436d404b8c2a 0x12c00a8602809b 0x13aa00ac56b0c2a))) (q (q (w 0x14278404b800a 0x1ee00284e880bf 0x94203ec0050eb5 0x14129408d800a) (w 0x2560028b4a8127 0xc8a04dc0050a19 0x145c4409d800a 0x14e0028052814b)) (q (w 0x8b2002c0050e05 0x19205bc06d048a 0x134443482ed0b8a 0x2c41dd406589b2) (w 0x5bc21e84270912 0x22c23183ad076a 0x4c48d83c71396 0x21543a88b5300a6))))) (q (q (q (q (w 0x1c844b080050466 0x1c5406940538486 0xc1444b80b18eb2 0x22d43a780131152) (w 0x1d5c52287190816 0x11541fc80d48173 0x5d4326832504b2 0xe5c0dd82c70596)) (q (w 0x245428e870d0e22 0x1c5448984b903f6 0x1d5c24e8759124a 0x28c30a8024817b) (w 0x1d3c05e802589ca 0x1d5c0aa821310f6 0x2e43af80410e9a 0x1b1a051c2430e42))) (q (q (w 0x1d345dc80a30a36 0x130405c875f0082 0x1d544b080050ea6 0x1d443ae82430e42) (w 0x14c058875e8147 0x1d5c3ae87550142 0x15140128b5280a7 0x258400280a30f22)) (q (w 0x14c3a882430e42 0x1a1402d8310804b 0x2ee438b81fd10fe 0x17d405b82930e9a) (w 0x1e4409f89291276 0x11442358b410ebe 0x1b423683df12e6 0x1d5c0298753004a)))) (q (q (q (w 0x1d544b080050466 0x963ae82430e42 0x17144c382e90a2d 0x24a405b81d503ba) (w 0x25cc3e58b41027e 0x14e036846d07be 0x21a02dc4e506e5 0x81c4c380090166)) (q (w 0x1a407981bf0456 0x8cc05083c10572 0x941218721000a 0x22c26280328013) (w 0x102c3a7801300b6 0x14c3a882330012 0x25841218721004a 0x21643a64009800a))) (q (q (w 0x1154505822c80b7 0xc144368141024a 0x193417981fd068a 0x16c42918aa5040a) (w 0x1c1c36086ad116a 0x4c1df805b0e1a 0x13043a881550426 0x2d4c1c9874d00a6)) (q (w 0x2b043ac8b310066 0x2843a980150242 0x1d443ae87550466 0x90c390802500a6) (w 0x26004800512c2 0x4ac0b581f9121d 0x102202dc143014e 0x261c18f8b1d1012))))))))) (q (q (q (q (q (q (q (q (w 0x50c585822f0b8a 0x2b8c15e80b6810f 0x4c26f805a8143 0x11b41ef808680b7) (w 0x15cc032408780da 0x29e25283528147 0x2772058c60f0511 0x91404340b3889a)) (q (w 0x2de26f811a810f 0x8ea05cc3d3133d 0x128c58e40bd840e 0x11602b80448183) (w 0x1922062c20d05b9 0x186c0e840cf8892 0xee033803a81a7 0xf22033c1dd0429))) (q (q (w 0x36c51f40d58c2a 0x3661ea875281af 0x1d4a06dc3db0ea5 0xd8c3a940dd87c2) (w 0x3861b4875281bf 0x1d4a072c3670ea5 0x10e43a940e7886a 0x3ae21d875281d3)) (q (w 0x1d4a076c4610ea5 0x119c3a940ef88c6 0x27e04f875281e3 0x1d4a04cc0990ea5) (w 0x10943a940f7864e 0x41621187528207 0xdaa083c4290ea5 0x104c00341098826)))) (q (q (q (w 0x436209847a800f 0x11205cc4690171 0xdc02340458562 0xee4c2803a806f) (w 0x2bfa023c43f01a9 0xf4c03940d581ae 0x6e00d801c80e7 0x122200ec0d901a5)) (q (w 0x2e1206bc0f501d6 0x1044390410f9772 0xf344198750822b 0x1406480088237) (w 0x28642ad40c980fa 0x2ee44a8412b893a 0x1d5c03e875d004a 0x140228024825f))) (q (q (w 0xa3420d413380fa 0x10fc225413d8c1a 0x1401281330c1e 0x17401e413380fa) (w 0xa5c1e88203006a 0x188409a8177011e 0x1984332866f0c8e 0x13dc457811906aa)) (q (w 0x19e400d82df101a 0x214c36786e50196 0x1be437f86f701f2 0x216c2e688270c5e) (w 0x1d542d887590a8a 0x2ab200dc75700fa 0x1d3201ac255087e 0x26d400d803500ae))))) (q (q (q (q (w 0x173437c87570832 0xd603e87550266 0xf3c0b9867503d9 0x23ec098825b059e) (w 0x1d2c095829511fa 0x113c09e874d04fa 0x16fc1e6875114aa 0x1fe433c8635006a)) (q (w 0x1bfc37b87010d0a 0x1f43aa85cd0df2 0x6c30685930eae 0x4ba01ac4190266) (w 0x4cc00d803500ae 0xc195401b8832 0x18fc34b846505f2 0xc141d98750806b))) (q (q (w 0xd454688450816 0x1fe42a785db0506 0x1bfc3728853095a 0x10c42e686f90e12) (w 0x18bc20c8623085e 0x1d643ae85230b62 0x1f43aa801b002a 0x102c3e48750807b)) (q (w 0xf4195823d0e96 0x18f431d87d7006a 0x176c2a78bb90506 0x1b943fc80cb095a) (w 0x10bc21888530e12 0x188c31786f90dfe 0x1d542d884190b9a 0x1d643ae852300fa)))) (q (q (q (w 0xcfa01ac01b002a 0x8a43a683cd03fa 0x17fc49d813f0ea2 0x324396800908d6) (w 0xd4119800512c2 0x16c420c875d0a46 0x1f400d80150eb2 0x6c41e80048013)) (q (w 0x127c00d40358012 0x106201ec0090c1e 0x164357805d8236 0xf43a68aad05ae) (w 0x242d8883d0e96 0x173437b86790df2 0x2600d807d006a 0x183c591804f1469))) (q (q (w 0xd63ae801b8af6 0xcc400d84650eb9 0x12bc25a815d1322 0x1be438488530012) (w 0x1b9447481eb0c66 0x1343ae403d8dfe 0x17c4279801b0ace 0x13600484b70832)) (q (w 0x2442d85230069 0x27f401940358b26 0x13e23580b90fee 0x794027810f0eb9) (w 0x23e23585930012 0x166422b81e10139 0x150c2c38b0d0992 0x1a7c4198401011e)))))) (q (q (q (q (q (w 0x1c2401a800908ee 0x11ac37f86e50df2 0x2c8c08e408f8ea2 0x21e0438ac8813b) (w 0x261c4878721016e 0x8cc00289610486 0x27205bc00900fa 0xac4596874d0b0a)) (q (w 0x1c43a8409d8012 0x1c84208840f0e9e 0x50c04e8229048a 0x1c6004807d130e) (w 0x1d743ab87b1011d 0xfd423585391676 0x23e37c88530012 0x46449a849b0d5d))) (q (q (w 0x190c34c86631222 0x10bc2188283003e 0x1c2442986230bb6 0x112a00fc5cd0df2) (w 0x6c22280d50a8e 0x1d3c00f875d0c1e 0x10643a883cd0816 0xd42c9800900fa)) (q (w 0x2dbc16b874c803f 0x23c41980b900b2 0x554038874b003e 0x1be438480350012) (w 0x2dc2e686f70cf2 0x56c026401f80fa 0x1ce4197833302f6 0x18dc3ae404d8736)))) (q (q (q (w 0x3c1ae869c80e3 0xacc4c880b1011f 0x134038860f0036 0x150c1cd803d022e) (w 0x7c39c883b11d2 0x214c38486e50c66 0x2dc2e686f90dfe 0x6e03e8009006a)) (q (w 0x643ae80050a4d 0x185400a807d008e 0x6c3ac80570e9a 0x10fc04740198012) (w 0x1be438484ff0eba 0x5403e899112ee 0x6400ac0570e9a 0x134a00cc01b0eb2))) (q (q (w 0x2b2200dc5c905d6 0x136437a858d062a 0x6403e8571002a 0xc7c56340158012) (w 0x2400fc3150e9e 0x86a01ec07d0032 0xa0c149863f031a 0x10bc21885db007e)) (q (w 0x1bdc46587090cf2 0x173401a875d0df2 0x484002874b03ca 0x134c5d881250286) (w 0xb6403e8419007a 0x1d6400480190946 0xcbc3534035802a 0x1d6403e8005012a))))) (q (q (q (q (w 0xd42bd87570a86 0x2426f874f002a 0xf45908114807b 0x1f426f84c30e9e) (w 0xd42c385850066 0x78c0bb403d8012 0x1641a8805d09f6 0x63410d821f0536)) (q (w 0x10bc321863f0ce6 0x1c5446a82850506 0xa9c307875d124a 0x19e447d874d16de) (w 0x1be437b87090d9e 0x150c00a801905b2 0x31c20c857b0eae 0x242c385850066))) (q (q (w 0x50c002874b0b9a 0x128c03e84cf024a 0xf401a80090032 0x1f400c8009003e) (w 0x1d7458a8976803f 0xd639c81eb00fa 0x150c2bd885b1049 0x1f400a87590012)) (q (w 0x6a01ec01f0e72 0xacc1538b350422 0x128c005860f0162 0xf400f80090032) (w 0x63403083948037 0x18fc31d874b0ea2 0xa0c1e18041009e 0x10c449288e91772)))) (q (q (q (w 0x232c2a4854b085e 0x10643ab80350e2a 0x258400c82d90012 0x1be4384875d007a) (w 0x1bdc33c86ff0dca 0x1f439c801b12ee 0xd600f80150eb2 0xe6c31f818d0391)) (q (w 0x23a421784310506 0x10642f888cb0bb6 0x6416c8009096e 0x1c24429875d12c2) (w 0x19e437f86e50df2 0x1f439c89770dee 0x13cc00d80150eb2 0xfe00f874b006a))) (q (q (w 0x6c3ae80151555 0x10401f85988083 0x25dc37f86e503d6 0x543ac807d0e72) (w 0x6241874015803e 0x2743a6827d0052 0x1d740048a770bb6 0x1f44bb86f90e12)) (q (w 0x5400d8035003e 0xd944cc80328037 0x6c28c83d905d2 0xf401a80151662) (w 0x5600480190946 0x6610480490459 0x6e25284a300a1 0x3a400fc0d907d9))))))) (q (q (q (q (q (q (w 0x23bc5e281028053 0x1dec0834035927a 0xd41f4403d820a 0xa606c8029007a) (w 0x41201ac4d70075 0x50c1f1403b869a 0x106174836c807f 0x16cc0d684e503ed)) (q (w 0x242a023c3c70b6e 0x2d04246404980ea 0x14c406f8026809b 0x129c134404f8a1e) (w 0xe6202bc76b009e 0x36c02b405d8aaa 0x384253850e80af 0x1843b580f680c3))) (q (q (w 0x15741ab40718132 0x42203ac4fd09f2 0x2c3b5880f0046 0x2760728104811f) (w 0x24041f680bf0bdd 0x2a92058c53f004e 0x2c92006c789001a 0x2654083810306fe)) (q (w 0xb0205bc0d9003e 0x8b40b280e3039e 0x822063c13b0382 0xb9452340c98276) (w 0x1ce17080728197 0xf4c1f485ef148e 0x1e6c14f89b681c7 0x47a074c7990eca)))) (q (q (q (w 0x32c1f940f988a6 0x2eb4516877c8197 0x43e2298a271286 0x1e643cd8a730eed) (w 0x211c4a1410f821e 0x3e407440a5814a 0x1b2c22d800681d3 0x24f408140f982fe)) (q (w 0x27840ac4115820e 0x1e0c44a87a0822f 0x1cda08cc7370ee6 0x46e39487250b42) (w 0x200c4f589a7020d 0x3642228afb016e 0xfa41798094816f 0x1114042811d87a6))) (q (q (w 0x1ec0a9800e824b 0xc0c57288ff03e6 0x38c05f8a8b1526 0xf4c1f48017011a) (w 0x111409280851376 0x186c03983ae802f 0x2141e9844507d2 0x265408a4017802e)) (q (w 0x111406c83e914c6 0x20a40748ba280e7 0x1ce0398b670dee 0x1ee05b8a5b036d) (w 0xcc03d89330231 0x40c072845101e2 0x298c17e8995020e 0x5c22280d907d2))))) (q (q (q (q (w 0x1ee33c882900e6 0xd6c0e2802100c5 0xa1c5498062811b 0x2364ca808d017e) (w 0x156404b84531255 0x1a2205bc08d07da 0x5c22280b702a2 0x1bdc03d882900e6)) (q (w 0x17ba039c75f16ce 0x2bec52d80b10dbe 0x47c52084b080f7 0x61c03d8151108e) (w 0xbcc05983d3000a 0x263a05bc9a505fa 0xd7c499845111ae 0x23402187190ebe))) (q (q (w 0x1cc4dd8995016e 0x10e03e8017088a 0xfdc24880bb139d 0x10c30d8073878e) (w 0x47a00bc445002e 0xfa44d6810508a2 0x1d7c22280e901b2 0x142e686f71052)) (q (w 0x2de52e80508087 0x1a2200fc0df003e 0x24fc01c40bf92f2 0x298a01cc4450d3e) (w 0x114c495809700a2 0x1f7c57d801f0072 0x11142a6810b06b6 0x3644d78104803f)))) (q (q (q (w 0x1d94000877681c7 0x11440718a2708b2 0x7c0a889330bee 0x10c00b8079088a) (w 0x1bdc33c88290df2 0x63af80050b9a 0x145200fc445023a 0xa2c0d389ad14d6)) (q (w 0x1f7c01c804391fe 0x269402a801f06b6 0x111400083f511ea 0x1f7c0214001802e) (w 0x403e401f86b6 0x29b44c887e88003 0x2de452b8aad003a 0xe60008a5702a2))) (q (q (w 0x1642e687e112d5 0xb843a5874d103a 0x23fc4d280050606 0x23d402a85370902) (w 0x5c01c8a57088a 0x603e875f0002 0xe64c688490e95 0x298c4268afb00ed)) (q (w 0x10e0008005088a 0x10c06c884701d1 0x211c0874043800a 0x1422280430052) (w 0x278c055825c8087 0x2bec168874d155a 0x213402a835b04fa 0x2fc4ff80d914c6)))))) (q (q (q (q (q (w 0x1c0434288290c6a 0x1d442e686f90dee 0x14222875912f2 0x5c000804300f2) (w 0x213407f8b568087 0x10c3af4077893e 0x1fcc5b0404380fa 0x42407688d70206)) (q (w 0x60428a85111572 0xf4c03b87df0952 0x14402a80b3004e 0x111447a89a505fa) (w 0x10c4d282f3012a 0x10e0008017088a 0x124407a85370bcd 0x4021861b078e))) (q (q (w 0x2012000c445002e 0x11bc090800716de 0xe24067848701e6 0x106429f81bd1212) (w 0x183c2228a3b0dfa 0x1e06180970b8e 0x1f7c29980bb110d 0x5c0038084802f)) (q (w 0x183c2228a3b147e 0xf040ef40078002 0x42405d848b08e2 0x27ac53c80270a7e) (w 0xfcc0d5800b0602 0x1064003806301aa 0x111451d86fd147e 0x30a003c0010c1e)))) (q (q (q (w 0x2142228a3b0196 0x183c2af800711da 0x11140008a3b147e 0x1c29b80bb1366) (w 0x28fc51d860f0abe 0x1d62000c4450002 0x1d443af8757145a 0x17bc0d480bc800f)) (q (w 0x1440a289d4802f 0xab400b8afb05fe 0x41c07880ef0066 0x81c4d68a6301c6) (w 0x111404283e90002 0x18e00d886e8087 0x1b043ea840b0019 0x2da003c0070e32))) (q (q (w 0x18c00380ff0216 0x298c00087c50086 0x2141f489ad05e6 0x2d4c3ea4007888a) (w 0x43c3af400d8d82 0xf400f800d0e32 0x15417989ad000e 0x2142228a6307d2)) (q (w 0x2f541a58a26800f 0x2d4c34f400d88a6 0xa4c0e14007800e 0x1e003807c803f) (w 0xc04046899500f5 0x12a01ec3e905fa 0x20c04083490a42 0x3bc08284890082))))) (q (q (q (q (w 0x3e40d981af077e 0x18c03d80b1002e 0xf403b805500a2 0x298c2158afb0bde) (w 0x11141f482fd0602 0x1d5c42d888c802f 0x43c38c86c1007b 0x5c179875f0052)) (q (w 0x1c22283e90002 0x6c41d881108053 0xd6c3ef84a90302 0x1441dc80290fda) (w 0x298c215861f00aa 0x5c22283e905fa 0xa603e8001000e 0xfc01682ad0091))) (q (q (w 0x52400c809309be 0x2582005c00b0b86 0x13d200cc2330192 0x114c49580190016) (w 0x642e686f71052 0x4003842b0ebe 0x1a7c04b80d9088a 0xcdc266400b8052)) (q (w 0x29141f985431156 0x360a4842b001a 0x17344bb823300b5 0x3600687190c62) (w 0xf418283bf118d 0x70400984b9055e 0x22d411989610eaa 0x23c438c88570d82)))) (q (q (q (w 0x114c0068bd50f52 0xf6122805a805b 0x2aea01fc1490246 0x22c49d80330df6) (w 0x4c12287550226 0x18c401f8977018a 0x24ac0c587190d82 0x42228453005a)) (q (w 0x1a7c04b80d90b86 0xa4003800b0ebe 0x20a4207811a8017 0x400c85cd0dee) (w 0xa434f809701b2 0x216c40b40198016 0x9143aa80c70226 0x1b0431889770026))) (q (q (w 0x10ac087800d0e32 0x289c19b801e801b 0x150c4148a3d099a 0x25844bb88570dee) (w 0x114c2158149007a 0x1494033897c803f 0x31c0e0808b0226 0x25dc11987550026)) (q (w 0x1c6436086310b9a 0x114c006801f1306 0x2c00c875f0856 0x1c00084450d3e) (w 0xa404b80d90b86 0x22ec255400780fa 0x274411f82ad09aa 0x12240118b411526)))))))) (q (q (q (q (q (w 0x21bc1c282e714d6 0xfa44ae8207002e 0x26ec4ca844507a6 0x3612187208017) (w 0x74c3f680c1130d 0x150c4148a431306 0x2942e688570dee 0xbcc1e9875f001a)) (q (w 0x12242288b4100fa 0x2c22283e9070a 0x26ec1e9895d159a 0x260a00bc001000e) (w 0x114400cc5cd1056 0x7e1e988230806 0x29c252894d1155 0xcd420040238636))) (q (q (w 0x8401180188053 0x3400f89d100de 0xa4228807d0ebe 0xc5c21582fd0066) (w 0x11141f4800b002e 0x41e9895d159a 0x26fa005c0071376 0x5e43a805f0036)) (q (w 0x5c03e801f0ebd 0x275415689730142 0x1440a2822d0466 0x257423980331376) (w 0xfa43e582e1130e 0x2c036844507a6 0x1ca003c001000e 0x1c042861b088a)))) (q (q (q (w 0x5e564807c8017 0x120401883b7008d 0x3d40798537021a 0x111436683c70922) (w 0x2c00b801d0c36 0xf4c069400b800e 0x1502003c00b000e 0x11437e8a3b107a)) (q (w 0x4003843f147e 0x27c5764001888a 0x37c083800780e2 0xb5454482d08017) (w 0x340298960802f 0x2c2c03480a28033 0x6e119800d12c2 0xea00ec3c700fd))) (q (q (w 0x7e456837b08a2 0x274081809f0065 0xd42b981468043 0x100a011c9f509ae) (w 0x2ab2014c0ed01b6 0x117c2a180d100ae 0x35c4bc852f0bee 0xf1c1fa875f01da)) (q (w 0xaba016c74b000a 0x37448c818b022e 0x1ae447240318576 0x12ba01ac7d700ba) (w 0x1aa01dc0af0866 0x15a425083c709ae 0x68414c874c807f 0x257401981b9146e))))) (q (q (q (q (w 0x102c3a8869f0172 0x12dc529803f0e9e 0xfe41487590ebe 0x36403089870fd9) (w 0x252c28f8569007e 0x173437b87590a32 0x4201fc0010eba 0xa841628139081e)) (q (w 0xca41de8751144e 0x18e44148213096e 0x26c04787568023 0x52c15681270182) (w 0x25742b980330372 0x102c3a8869f0172 0x18ec33480110e9e 0x1d6421783dd0c7a))) (q (q (w 0x2ee439c8a311052 0x4600080af0eba 0x36401d849310dd 0x232c2ed8bb90022) (w 0x1bdc3af875d007e 0x18cc37c870910a6 0x4600085cd0dfe 0x1ba403a841509f9)) (q (w 0xa3c00180fd01f6 0xde4057863b0656 0x252c2768a6f1132 0x5544ec87571322) (w 0x1c243678a310022 0x173437c86f710a6 0x43ac875f0eba 0x574198841c8007)))) (q (w 0x67c0f484b50b3a 0x18cc37286f910a6 0x191a008c5cd0dfe 0x4431d89e314a6) (w 0x1bdc4148091085e 0x1be438485db015e 0x4631185230b9a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,253),(1,9371986421571809837112),(2,1491001),(3,8892393622245230207066),(4,2089190),(5,596758434229871177646676074586),(6,10201538617),(7,12215189656),(8,38388007003780587110989865),(10,255),(11,792373507637284014229966618656),(12,1058464122213965881),(13,8892371075659186774073),(14,72846267097938897615003801),(15,945895605918218872143764873306),(16,71032583247635570348114010),(17,1085494518219350169),(18,1135035764393844793),(20,14429634650),(21,222656339492894),(22,520002969392359435120896171289180944154670),(23,70730646494725748413628458),(24,8671010149524055711834),(26,970660456792886996737064288286),(27,8781713157805590405275),(28,9372026982010096443513),(29,13134568223123268386877),(30,8855477597407708258457),(38,968389382431424665),(39,596759038729742035897977897050),(50,8892402627245260595369),(62,120),(63,596756620066324459212292563097),(67,8523296582595943538809),(68,70125335395019149645414553),(72,4686017992405652463672),(76,102814874558554),(86,6491123774565774360724352868352029),(92,15503909071),(95,14094456504279408566363),(102,210015244001311),(104,115463853326510728799469599),(108,1728602),(111,129206375243866),(112,129206240960602),(113,122060556271706),(115,1810522),(117,14832345178),(118,14967038042),(123,873801142919979098),(129,999920077649428570),(130,999920077649821786),(132,927853687049044059),(182,167680623869980),(208,945824577541351404649922805790),(334,107605835413450544845873187),(340,1720444884227645487),(387,1058464122482909335),(395,14430101705),(405,2804103279580172009500),(439,2576101250941131395784070798860322),(441,139654890127590),(444,195719647174733),(451,4612231004014105788445),(463,14353287334229588009006),(494,1824166764683681836),(558,210015244443679),(578,8458710699116307488826641302667292),(618,1058448729051619482),(663,132507057873052),(670,71637525696214962529476771),(688,14094924830806597451855),(689,1720571878760570927),(694,1324112719359836199),(723,210019204194414),(725,999920077515235481),(728,1884259),(779,14094753694017871347743),(783,14362542201),(785,563016481458847800),(787,26374594578),(790,567652135047507518371654696788342975217692),(791,544994935116857380),(794,3547457),(797,213310356422684),(798,216059135492124),(803,213860246470686),(805,217708537167902),(819,3252519),(828,3383607),(840,3416411),(847,1728598),(848,3219787),(852,855786745484386458),(856,1603340847884378153),(871,3416427),(874,3187055),(882,3481969),(898,15772180658),(900,3416445),(992,229256563843149),(1020,3481959),(1024,1697925783156621341),(1029,1630371791967707210),(1043,544996034964029478),(1044,3383679),(1056,210015244378174),(1057,563016480049299512),(1065,3416421),(1067,572023680512278584),(1086,210015244501047),(1103,1603350193397932105),(1125,563016481123303480),(1140,1657386792527724585),(1176,16913113277),(1184,128658296529007),(1189,15704498285),(1195,1044957722989633672),(1198,118211594346655),(1200,11275280441),(1203,104575551794423932041486355),(1212,17047142463),(1224,1917027),(1225,1603350193733214249),(1227,8892402629445491703964),(1260,1085496718316200105),(1265,210015244656687),(1272,69293758047160790948467864244087668764),(1277,115463853326510728799469615),(1304,25502392365),(1321,210015244476447),(1335,195721459228708),(1339,208915598770235),(1341,11437526295343385591830),(1362,195720318345284),(1366,12483739699),(1370,572025879535648827),(1398,132507192090782),(1443,418884248804884508),(1449,13422764119),(1500,12483272765),(1508,13208688504274579939426)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2314781 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0xfe5188b4711d1 0x106529863d0069 0x1d742178a3113c6 0x1bfc37286f90e12) (w 0x10e00086f71052 0x2ee400f80310ead 0x9f4057804301b2 0x1c2436788290bb6)) (q (w 0x173421686f90dee 0x1d7400185230c46 0x18ea001c0010ebe 0x6843238497113e) (w 0x8c026874f0372 0xf4c05c88411002 0x25e40078a3114a6 0x1d7c3ae84b7017e))) (q (q (w 0x1be438488530006 0x1d642e686f71052 0x3ac010401f8002 0x6e44fd8aad009e) (w 0x128431d86d50aca 0x14644a5851f0a52 0x36433c8829096e 0x14bc01b40238a86)) (q (w 0xec018c4931322 0x10b45dc81030132 0x150c01188cb0bb6 0x17dc420880108a2) (w 0x3644bc8a3110fa 0x1d7c3ae8759003e 0x1c2442980030e96 0x173437b88290df2)))) (q (q (q (w 0x2bc01f401f8002 0x148c31180110bb6 0x1bfc38486e5003e 0x1d7439c85cd0df2) (w 0x4da008c0010ebe 0x29ec10e81c70202 0x1144334840300b2 0x21f42fb83dd07a6)) (q (w 0x20a433c8a31017e 0x173437c86f70e12 0x1d2c3af875d096e 0x554001800112f2) (w 0xcac257401f8022 0x40c04c803106f2 0xa7453b842d0e9a 0x11442a180231196))) (q (q (w 0x28c443e85f71082 0x214c38488290cf2 0x173437c86f71002 0x3643ac874b0eba) (w 0x1d7c00f89790002 0x7e00881550006 0x86c10f85f312cd 0x189c33383590ada)) (q (w 0x34401a864b0d42 0x16642dd85bd0932 0x67c0cd8a6f0c5e 0x1be434888530a46) (w 0xaa433c86ff0dca 0x10bc2e686f71052 0x24421780410c46 0x20a415486ff0dca))))) (q (q (q (q (w 0x1c242ed80af0dee 0x188c29185cd0df2 0xdc29e80268047 0x37c070809901ee) (w 0x150c08281030042 0x2ee42fb84510942 0x36414f887d0072 0x1c2441485db0046)) (q (w 0x173421686f90dee 0x7c2c985230c46 0xc3a5801102aa 0xe000875d0ebe) (w 0x4607680e701c5 0x1d72001c0150005 0x95c1b7401f8002 0x1ac42ed880b0bee))) (q (q (w 0x1c243678829154a 0x1bdc096812910a6 0x209c42b802f0df2 0x1d5c39c89410b9a) (w 0x252c001875f0eaa 0x20043164021803e 0x2ee42d382990c2e 0x1b9401084f304aa)) (q (w 0x214c4c987010c6a 0x15842b187390df2 0x1bfc3fc86f71052 0xc2d887550b9a) (w 0x9a011c01f0ebe 0x364003800b0d52 0x25e42168431040e 0x200429788430526)))) (q (q (q (w 0x11744f880a9050a 0x1ce437c88531326 0x1fe437b88290ac2 0x1d343af85cd0dfe) (w 0xa40848996800f 0xc1c3828931016a 0x1354156818904e6 0x257418b8aed0066)) (q (w 0x18b2005c001040e 0x21f4400802d08b2 0x1d2c4bc800f1792 0x19e437284f30016) (w 0x1ce437c88531326 0x1bdc41485610ac6 0x1d7c2e686ff0ff2 0x18ec14283868017))) (q (q (w 0x173437b8829073e 0x1d4434f800b0022 0x158c011874d000e 0x1f043fc88291326) (w 0x1be437f86f710a6 0x16c43aa87390b9a 0x7c00183730ebe 0x12ba003c0010042)) (q (w 0x2e29585db033e 0x210a007c0030ea9 0xac1428677015a 0x12542b08563090a) (w 0x20040b680168023 0x18d400880cd0546 0x214c384800b0e02 0x158c37c87c1092a)))))) (q (q (q (w 0x1bdc41486ff0ff2 0x1d7c2c981550b9a 0xdcc00f8007001e 0xe00a80010006) (w 0x92003c00106e5 0x255c2d540018002 0x1394009807f0112 0xc03e400b878e)) (q (w 0x1400c8000801f 0x2a000c07d001e 0x742728089088e 0x43a8800516a6) (w 0x187a005c00f12c2 0x603e800b0002 0x1d342a1894b1569 0x81c4ec80650ebe))) (q (w 0x8cc00d8961002a 0x3c00f80050002 0x24003800180fa 0x3401e8086800f) (w 0x4001800512c2 0x7d000e 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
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
  intro h26 h32 h44 h50 h52 h58 h59 h61 h64 h90 h96 h106 h112 h114 h122 h123 h125
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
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
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3907 u26 26) u90 90)
  have u66 := (R (R Z3908 u26 26) u90 90)
  have u3 := (R (R Z3947 u26 26) u90 90)
  have u67 := (R (R Z3948 u26 26) u90 90)
  have u8 := (R (R Z3983 u26 26) u90 90)
  have u72 := (R (R Z3984 u26 26) u90 90)
  have good : Claims4 f s2314781 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z1231 57),(R (R Z2217 u108 108) u123 123),(R (R Z3258 u123 123) u125 125)⟩,⟨Z564,Z1490,(R u112 Z2470 112),Z3579⟩,⟨(R u1 Z806 1),(R u106 Z1730 106),Z2727,Z3864⟩,⟨Z1037,(R u70 Z1940 70),Z2846,Z4088⟩⟩,⟨⟨(R u70 Z277 70),(R Z1347 u59 59),Z2317,Z3317⟩,⟨Z625,(R u32 Z1543 32),(R u121 Z2525 121),Z3663⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),Z1789,(R u50 Z2760 50),(R (R Z4016 u26 26) u90 90)⟩,⟨(R u6 Z1077 6),(R u7 Z1976 7),Z2887,Z4131⟩⟩,⟨⟨(R u65 Z399 65),(R u32 Z1393 32),(R u106 Z2362 106),Z3376⟩,⟨(R u70 Z677 70),(R Z1584 u96 96),Z2623,Z3778⟩,⟨Z931,Z1841,(R Z2805 u114 114),Z4042⟩,⟨(R u7 Z1122 7),(R u112 Z2045 112),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4166⟩⟩,⟨⟨Z493,(R Z1454 u61 61),(R u112 Z2409 112),Z3488⟩,⟨(R u71 Z727 71),(R u65 Z1670 65),Z2690,Z3827⟩,⟨Z985,Z1884,Z2823,Z4063⟩,⟨Z1163,(R u121 Z2107 121),(R (R Z3184 u58 58) u64 64),Z1163⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z1257 121),(R Z2222 u123 123),(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z577 u108 108),Z1517,(R u112 (R Z2483 u108 108) 112),Z3596⟩,⟨(R u65 Z830 65),Z1752,Z2739,Z3874⟩,⟨Z1045,(R u70 Z1947 70),Z2853,Z4107⟩⟩,⟨⟨(R u7 Z296 7),(R Z1370 u123 123),(R Z2327 u125 125),Z3321⟩,⟨Z633,Z1552,(R u121 Z2532 121),Z3696⟩,⟨Z902,Z1799,(R u50 Z2770 50),Z4022⟩,⟨(R u70 Z1093 70),(R u71 Z1993 71),Z2891,Z4154⟩⟩,⟨⟨(R u65 Z409 65),Z1411,(R u112 Z2369 112),Z3384⟩,⟨(R u7 Z688 7),(R u32 Z1598 32),Z2639,Z3787⟩,⟨Z939,(R Z1850 u108 108),Z2809,Z4047⟩,⟨(R u7 Z1130 7),(R Z2060 u72 72),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u7 Z1130 7)⟩⟩,⟨⟨Z506,Z1462,(R u112 Z2413 112),Z3505⟩,⟨Z735,(R u65 Z1679 65),(R Z2694 u114 114),Z3833⟩,⟨Z1000,Z1895,Z2833,Z4071⟩,⟨Z1176,(R (R (R u106 Z2164 106) u108 108) u122 122),(R (R Z3206 u122 122) u125 125),Z1176⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R Z1263 u90 90),(R u44 Z2243 44),Z3295⟩,⟨(R Z601 u5 5),(R (R Z1533 u90 90) u96 96),(R u112 (R Z2487 u108 108) 112),Z3620⟩,⟨Z840,(R Z1769 u3 3),(R Z2748 u125 125),Z3879⟩,⟨(R u6 Z1060 6),Z1952,Z2857,Z4111⟩⟩,⟨⟨(R u71 Z313 71),(R Z1374 u123 123),Z2339,Z3333⟩,⟨(R u70 Z661 70),Z1573,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3735⟩,⟨Z913,Z1812,Z2783,Z4028⟩,⟨(R u70 Z1100 70),(R u71 Z2000 71),Z2904,Z4158⟩⟩,⟨⟨(R u106 Z451 106),(R (R Z1424 u90 90) u96 96),Z2382,Z3390⟩,⟨(R u7 Z704 7),(R (R u32 Z1610 32) u64 64),(R Z2645 u123 123),Z3805⟩,⟨(R Z948 u67 67),Z1860,Z2813,(R (R Z4053 u26 26) u90 90)⟩,⟨(R u71 Z1146 71),(R u57 Z2083 57),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u71 Z1146 71)⟩⟩,⟨⟨Z519,Z1471,(R u112 Z2418 112),Z3519⟩,⟨Z766,Z1687,(R Z2699 u114 114),Z3840⟩,⟨Z1004,(R u6 Z1914 6),Z2837,Z4075⟩,⟨Z1193,(R (R u106 Z2168 106) u122 122),Z3211,Z1193⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1336,(R Z2297 u61 61),(R u112 Z3302 112)⟩,⟨Z616,(R u32 Z1538 32),(R u57 (R u50 Z2496 50) 57),Z3641⟩,⟨(R (R Z866 u2 2) u26 26),Z1778,Z2753,Z3883⟩,⟨(R u6 Z1069 6),(R u7 Z1967 7),(R (R Z2881 u52 52) u64 64),Z4127⟩⟩,⟨⟨(R u1 Z379 1),(R u32 Z1382 32),(R u112 Z2358 112),Z3352⟩,⟨(R u70 Z670 70),Z1579,(R (R Z2615 u52 52) u59 59),Z3757⟩,⟨(R Z924 u3 3),Z1831,Z2794,(R (R Z4032 u26 26) u90 90)⟩,⟨Z1110,Z2011,Z2910,Z4162⟩⟩,⟨⟨Z474,Z1445,Z2398,Z3446⟩,⟨(R u71 Z720 71),Z1640,Z2680,Z3823⟩,⟨Z956,(R Z1875 u5 5),Z2818,(R (R Z4059 u26 26) u90 90)⟩,⟨(R u71 Z1153 71),(R u121 (R u106 Z2100 106) 121),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u71 Z1153 71)⟩⟩,⟨⟨Z527,(R Z1479 u125 125),Z2427,Z3572⟩,⟨(R u1 Z795 1),(R (R Z1715 u2 2) u42 42),(R Z2722 u61 61),Z3859⟩,⟨(R Z1027 u5 5),(R u6 Z1923 6),Z2841,Z4084⟩,⟨(R (R Z1213 u72 72) u96 96),(R u44 Z2179 44),(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R Z1213 u72 72) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z1232 57),(R (R Z2219 u108 108) u123 123),(R (R Z3259 u123 123) u125 125)⟩,⟨Z565,(R u32 Z1496 32),(R u112 Z2471 112),Z3589⟩,⟨(R u1 Z809 1),(R (R Z1742 u66 66) u114 114),Z2729,Z3866⟩,⟨Z1039,(R u70 Z1941 70),Z2847,Z4089⟩⟩,⟨⟨(R u70 Z278 70),Z1351,(R Z2323 u125 125),Z3318⟩,⟨(R Z627 u69 69),(R u32 Z1544 32),(R u121 Z2528 121),Z3668⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),(R Z1794 u67 67),(R u50 Z2764 50),Z4017⟩,⟨(R u70 Z1086 70),(R u7 Z1978 7),Z2888,Z4135⟩⟩,⟨⟨(R u65 Z402 65),(R u32 Z1394 32),(R u112 (R u106 Z2366 106) 112),Z3378⟩,⟨(R u70 Z679 70),(R Z1585 u96 96),Z2627,Z3780⟩,⟨Z933,(R Z1846 u108 108),Z2806,Z4043⟩,⟨(R u7 Z1124 7),(R u112 Z2048 112),(R u121 Z2942 121),Z4167⟩⟩,⟨⟨(R Z496 u3 3),Z1457,(R u112 Z2410 112),Z3495⟩,⟨(R u71 Z729 71),(R u65 Z1673 65),Z2691,Z3828⟩,⟨Z986,Z1886,Z2824,Z4065⟩,⟨(R u32 Z1168 32),(R u121 Z2109 121),Z3198,(R u32 Z1168 32)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z1258 121),(R u44 Z2231 44),Z3291⟩,⟨(R Z578 u108 108),(R (R Z1528 u90 90) u96 96),(R u112 (R Z2484 u108 108) 112),Z3613⟩,⟨(R u65 Z832 65),Z1754,Z2742,Z3875⟩,⟨Z1048,(R u70 Z1949 70),Z2854,Z4108⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z1371 u123 123),(R Z2328 u125 125),Z3327⟩,⟨(R u6 Z635 6),Z1553,(R Z2537 u114 114),Z3718⟩,⟨Z903,Z1800,(R u50 Z2771 50),Z4023⟩,⟨(R u70 Z1095 70),(R u71 Z1994 71),Z2896,Z4155⟩⟩,⟨⟨(R u65 Z411 65),Z1421,(R u112 Z2371 112),Z3385⟩,⟨(R u7 Z691 7),(R u32 Z1604 32),(R Z2641 u123 123),Z3789⟩,⟨Z942,(R Z1851 u108 108),Z2810,(R (R Z4048 u26 26) u90 90)⟩,⟨(R u71 Z1139 71),Z2064,Z3052,(R u71 Z1139 71)⟩⟩,⟨⟨Z507,Z1465,(R u112 Z2414 112),Z3506⟩,⟨(R u32 Z745 32),(R u65 Z1681 65),(R Z2695 u114 114),Z3835⟩,⟨Z1001,(R Z1900 u69 69),Z2834,Z4072⟩,⟨(R u32 Z1181 32),(R (R u106 Z2165 106) u108 108),(R (R Z3207 u122 122) u125 125),(R u32 Z1181 32)⟩⟩⟩,⟨⟨⟨Z187,Z1322,Z2276,(R u112 Z3296 112)⟩,⟨Z609,Z1534,Z2488,Z3632⟩,⟨Z845,Z1774,(R Z2750 u125 125),Z3880⟩,⟨(R u6 Z1063 6),Z1958,Z2859,Z4112⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1375,(R (R Z2351 u42 42) u48 48),Z3335⟩,⟨(R u70 Z664 70),Z1575,(R (R u50 Z2566 50) u58 58),Z3739⟩,⟨Z916,(R u44 Z1817 44),Z2787,Z4029⟩,⟨(R u70 Z1102 70),(R u71 Z2002 71),Z2906,Z4159⟩⟩,⟨⟨(R u106 Z454 106),(R (R Z1427 u90 90) u96 96),Z2394,Z3403⟩,⟨(R u7 Z706 7),(R (R u32 Z1611 32) u64 64),(R Z2646 u123 123),Z3806⟩,⟨(R Z950 u67 67),Z1866,Z2814,(R (R Z4054 u26 26) u90 90)⟩,⟨(R u71 Z1148 71),(R u121 (R u106 Z2093 106) 121),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u71 Z1148 71)⟩⟩,⟨⟨(R Z521 u67 67),(R Z1476 u125 125),Z2422,Z3524⟩,⟨(R u112 Z772 112),Z1693,Z2700,Z3841⟩,⟨Z1013,(R u6 Z1915 6),Z2838,Z4076⟩,⟨Z1196,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3231,Z1196⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z1344 u59 59),(R Z2301 u61 61),(R u112 Z3304 112)⟩,⟨Z618,(R u32 Z1539 32),(R u57 (R u50 Z2497 50) 57),Z3644⟩,⟨Z872,Z1780,(R u50 Z2754 50),Z3884⟩,⟨(R u6 Z1071 6),(R u7 Z1968 7),(R (R Z2884 u52 52) u64 64),Z4128⟩⟩,⟨⟨(R u1 Z383 1),Z1383,(R u112 Z2359 112),Z3372⟩,⟨(R u70 Z673 70),(R Z1581 u96 96),(R (R Z2616 u52 52) u59 59),Z3763⟩,⟨Z926,Z1832,(R Z2800 u114 114),Z4034⟩,⟨(R u7 Z1116 7),(R (R Z2033 u8 8) u48 48),(R u57 Z2926 57),Z4163⟩⟩,⟨⟨Z484,(R Z1450 u61 61),Z2399,Z3467⟩,⟨(R u71 Z721 71),(R u1 Z1644 1),Z2681,Z3824⟩,⟨(R Z976 u52 52),Z1880,Z2819,(R (R Z4060 u26 26) u90 90)⟩,⟨(R u71 Z1155 71),(R u121 Z2102 121),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u71 Z1155 71)⟩⟩,⟨⟨Z554,(R Z1480 u125 125),Z2434,Z3574⟩,⟨(R u1 Z798 1),Z1720,(R Z2724 u61 61),Z3860⟩,⟨Z1032,(R u6 Z1925 6),Z2843,Z4085⟩,⟨(R (R Z1214 u72 72) u96 96),(R Z2196 u59 59),(R (R Z3236 u59 59) u64 64),(R (R Z1214 u72 72) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u57 Z1234 57),(R (R Z2220 u108 108) u123 123),(R (R Z3260 u123 123) u125 125)⟩,⟨Z570,(R u32 Z1497 32),(R u112 Z2475 112),Z3591⟩,⟨(R u65 Z824 65),Z1746,Z2730,Z3868⟩,⟨Z1041,(R u70 Z1944 70),Z2849,Z4103⟩⟩,⟨⟨(R u70 Z279 70),Z1354,(R Z2325 u125 125),Z3319⟩,⟨(R Z628 u69 69),Z1547,(R u121 Z2529 121),Z3689⟩,⟨Z898,(R Z1795 u67 67),(R u50 Z2766 50),Z4018⟩,⟨(R u70 Z1089 70),(R u71 Z1988 71),Z2889,Z4136⟩⟩,⟨⟨(R u65 Z405 65),Z1409,(R u112 (R u106 Z2367 106) 112),Z3380⟩,⟨Z682,(R u32 Z1589 32),Z2630,Z3784⟩,⟨Z935,(R Z1847 u108 108),Z2807,Z4045⟩,⟨(R u7 Z1127 7),(R u112 Z2051 112),(R u121 Z2943 121),(R u7 Z1127 7)⟩⟩,⟨⟨Z503,Z1459,(R u112 Z2411 112),Z3498⟩,⟨(R u71 Z730 71),(R u65 Z1675 65),Z2692,Z3829⟩,⟨Z998,Z1890,Z2829,Z4067⟩,⟨(R u32 Z1172 32),(R u106 Z2152 106),Z3199,(R u32 Z1172 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u121 Z1260 121),(R u44 Z2232 44),Z3292⟩,⟨Z590,(R (R Z1529 u90 90) u96 96),(R u112 Z2485 112),Z3615⟩,⟨(R u65 Z834 65),Z1760,Z2745,Z3876⟩,⟨(R Z1051 u69 69),(R u70 Z1950 70),Z2855,Z4109⟩⟩,⟨⟨(R u71 Z311 71),(R Z1372 u123 123),Z2329,Z3328⟩,⟨(R u6 Z648 6),Z1571,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3719⟩,⟨Z905,(R u44 Z1804 44),Z2781,Z4026⟩,⟨(R u70 Z1097 70),(R u71 Z1997 71),Z2897,Z4156⟩⟩,⟨⟨(R u65 Z412 65),(R (R Z1422 u90 90) u96 96),(R u106 Z2372 106),Z3386⟩,⟨(R u7 Z694 7),(R u32 Z1608 32),(R Z2642 u123 123),Z3801⟩,⟨(R Z945 u67 67),Z1852,Z2811,(R (R Z4049 u26 26) u90 90)⟩,⟨(R u71 Z1142 71),(R u57 Z2076 57),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u71 Z1142 71)⟩⟩,⟨⟨Z510,Z1466,(R u112 Z2415 112),Z3512⟩,⟨(R u32 Z751 32),(R u65 Z1682 65),(R Z2696 u114 114),Z3837⟩,⟨Z1002,(R Z1901 u69 69),Z2835,Z4073⟩,⟨(R Z1186 u8 8),(R (R (R u106 Z2166 106) u108 108) u122 122),(R Z3208 u125 125),(R Z1186 u8 8)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1327,Z2281,(R u112 Z3298 112)⟩,⟨Z610,(R u32 Z1535 32),(R u57 (R u50 Z2490 50) 57),Z3633⟩,⟨(R u50 Z849 50),Z1775,(R Z2751 u125 125),Z3881⟩,⟨(R u6 Z1065 6),(R u7 Z1962 7),Z2862,Z4123⟩⟩,⟨⟨(R u1 Z370 1),(R u32 Z1380 32),(R u112 (R u106 Z2356 106) 112),Z3339⟩,⟨(R u70 Z667 70),Z1576,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3746⟩,⟨(R Z919 u3 3),Z1826,Z2788,Z4030⟩,⟨(R u70 Z1103 70),(R u71 Z2003 71),Z2908,Z4160⟩⟩,⟨⟨(R u106 Z460 106),Z1428,Z2395,Z3425⟩,⟨Z709,(R (R u32 Z1612 32) u64 64),Z2678,Z3818⟩,⟨Z951,Z1869,Z2815,(R (R Z4057 u26 26) u90 90)⟩,⟨(R u71 Z1150 71),(R u121 (R u106 Z2096 106) 121),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u71 Z1150 71)⟩⟩,⟨⟨(R Z522 u67 67),(R Z1477 u125 125),Z2424,Z3547⟩,⟨(R u112 Z778 112),(R u50 Z1696 50),Z2713,Z3854⟩,⟨Z1022,(R u6 Z1918 6),Z2839,Z4078⟩,⟨Z1202,Z2170,(R (R (R Z3232 u59 59) u61 61) u64 64),Z1202⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z1345 u59 59),(R Z2302 u61 61),(R u112 Z3307 112)⟩,⟨Z619,(R u32 Z1540 32),(R u57 Z2499 57),Z3651⟩,⟨(R (R Z892 u66 66) u90 90),Z1784,Z2755,Z3885⟩,⟨(R u6 Z1073 6),(R u7 Z1971 7),(R (R Z2885 u52 52) u64 64),Z4129⟩⟩,⟨⟨Z391,Z1384,(R u106 Z2360 106),Z3373⟩,⟨(R u70 Z674 70),(R Z1582 u96 96),(R (R Z2618 u52 52) u59 59),Z3775⟩,⟨Z928,Z1837,(R Z2801 u114 114),Z4036⟩,⟨(R u7 Z1118 7),Z2038,(R u57 Z2927 57),Z4164⟩⟩,⟨⟨Z486,(R Z1451 u61 61),Z2401,Z3469⟩,⟨(R u71 Z723 71),(R u1 Z1647 1),Z2682,Z3825⟩,⟨(R Z977 u52 52),Z1881,Z2820,(R (R Z4061 u26 26) u90 90)⟩,⟨(R u71 Z1156 71),(R u121 Z2104 121),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u71 Z1156 71)⟩⟩,⟨⟨Z556,Z1481,(R u112 Z2464 112),Z3575⟩,⟨(R u1 Z800 1),(R u106 Z1721 106),(R Z2725 u61 61),Z3861⟩,⟨Z1034,(R u70 Z1935 70),Z2844,Z4086⟩,⟨Z1216,Z2209,(R (R Z3237 u59 59) u61 61),Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u121 Z1255 121),(R (R Z2221 u108 108) u123 123),(R Z3262 u123 123)⟩,⟨(R Z576 u108 108),Z1516,(R u112 (R Z2482 u108 108) 112),Z3593⟩,⟨(R u65 Z828 65),Z1749,Z2736,Z3873⟩,⟨Z1043,(R u70 Z1946 70),Z2850,Z4104⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1356,(R Z2326 u125 125),Z3320⟩,⟨(R Z631 u69 69),Z1549,(R u121 Z2531 121),Z3690⟩,⟨Z900,(R Z1798 u67 67),Z2767,Z4020⟩,⟨(R u70 Z1091 70),(R u71 Z1991 71),Z2890,Z4153⟩⟩,⟨⟨(R u65 Z408 65),Z1410,(R u112 (R u106 Z2368 106) 112),Z3382⟩,⟨Z686,(R u32 Z1592 32),Z2633,Z3786⟩,⟨Z937,(R Z1849 u108 108),Z2808,Z4046⟩,⟨(R u7 Z1129 7),(R u112 Z2054 112),(R u121 Z2944 121),(R u7 Z1129 7)⟩⟩,⟨⟨Z504,Z1460,(R u112 Z2412 112),Z3501⟩,⟨(R u71 Z732 71),(R u65 Z1676 65),Z2693,Z3830⟩,⟨Z999,Z1892,Z2832,Z4068⟩,⟨(R u32 Z1174 32),(R u106 Z2161 106),(R (R Z3205 u122 122) u125 125),(R u32 Z1174 32)⟩⟩⟩,⟨⟨⟨Z161,(R u121 Z1261 121),(R u44 Z2233 44),(R u112 Z3293 112)⟩,⟨Z596,(R (R Z1530 u90 90) u96 96),(R u112 (R Z2486 u108 108) 112),Z3619⟩,⟨(R u65 Z837 65),(R Z1768 u3 3),(R Z2747 u125 125),Z3877⟩,⟨(R Z1053 u69 69),(R u70 Z1951 70),Z2856,Z4110⟩⟩,⟨⟨(R u71 Z312 71),(R Z1373 u123 123),Z2337,Z3331⟩,⟨(R u6 Z653 6),Z1572,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3733⟩,⟨Z907,(R u44 Z1810 44),Z2782,Z4027⟩,⟨(R u70 Z1099 70),(R u71 Z1999 71),Z2903,Z4157⟩⟩,⟨⟨Z417,(R (R Z1423 u90 90) u96 96),(R u106 Z2374 106),Z3388⟩,⟨(R u7 Z695 7),(R (R u32 Z1609 32) u64 64),(R Z2644 u123 123),Z3803⟩,⟨(R Z947 u67 67),Z1857,Z2812,(R (R Z4051 u26 26) u90 90)⟩,⟨(R u71 Z1144 71),(R u57 Z2081 57),Z3096,(R u71 Z1144 71)⟩⟩,⟨⟨Z516,Z1468,(R u112 Z2416 112),Z3517⟩,⟨(R (R Z761 u8 8) u48 48),(R u65 Z1685 65),(R Z2697 u114 114),Z3839⟩,⟨Z1003,(R u6 Z1912 6),Z2836,Z4074⟩,⟨Z1190,(R (R (R u106 Z2167 106) u108 108) u122 122),(R (R Z3209 u122 122) u125 125),Z1190⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1330,Z2283,Z3301⟩,⟨Z612,(R u32 Z1537 32),(R u57 (R u50 Z2493 50) 57),Z3635⟩,⟨(R u50 Z858 50),Z1777,(R Z2752 u125 125),Z3882⟩,⟨(R u6 Z1067 6),(R u7 Z1965 7),(R (R Z2880 u52 52) u64 64),Z4126⟩⟩,⟨⟨(R u1 Z376 1),(R u32 Z1381 32),(R u112 Z2357 112),Z3341⟩,⟨(R u70 Z668 70),Z1578,Z2594,Z3756⟩,⟨(R Z921 u3 3),Z1828,Z2793,Z4031⟩,⟨Z1105,(R u71 Z2004 71),Z2909,Z4161⟩⟩,⟨⟨(R (R Z468 u66 66) u90 90),Z1430,Z2396,Z3441⟩,⟨(R u71 Z714 71),(R (R u32 Z1613 32) u64 64),Z2679,Z3820⟩,⟨Z952,(R Z1874 u5 5),Z2817,(R (R Z4058 u26 26) u90 90)⟩,⟨(R u71 Z1152 71),(R u121 (R u106 Z2098 106) 121),Z3158,(R u71 Z1152 71)⟩⟩,⟨⟨(R Z524 u67 67),(R Z1478 u125 125),Z2425,Z3550⟩,⟨(R (R Z786 u72 72) u96 96),(R u50 Z1705 50),(R Z2721 u61 61),Z3858⟩,⟨(R Z1025 u5 5),(R u6 Z1920 6),Z2840,Z4080⟩,⟨(R (R Z1210 u72 72) u96 96),(R u44 Z2175 44),(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R Z1210 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z1346 u59 59),Z2304,(R Z3312 u96 96)⟩,⟨Z622,(R u32 Z1541 32),(R u57 Z2506 57),Z3661⟩,⟨(R (R (R Z895 u66 66) u90 90) u114 114),Z1786,(R u50 Z2758 50),Z3886⟩,⟨(R u6 Z1074 6),(R u7 Z1973 7),Z2886,Z4130⟩⟩,⟨⟨(R u65 Z396 65),(R u32 Z1392 32),(R u106 Z2361 106),Z3375⟩,⟨(R u70 Z676 70),(R Z1583 u96 96),(R (R Z2619 u52 52) u59 59),Z3776⟩,⟨Z929,Z1838,(R Z2802 u114 114),Z4038⟩,⟨(R u7 Z1120 7),(R u112 Z2042 112),(R u57 Z2928 57),Z4165⟩⟩,⟨⟨Z490,(R Z1452 u61 61),(R Z2404 u48 48),Z3472⟩,⟨(R u71 Z726 71),(R u1 Z1653 1),Z2683,Z3826⟩,⟨Z981,Z1883,Z2821,(R (R Z4062 u26 26) u90 90)⟩,⟨Z1158,(R u121 Z2106 121),(R (R Z3183 u58 58) u61 61),Z1158⟩⟩,⟨⟨Z558,(R u32 Z1485 32),(R u112 Z2469 112),Z3577⟩,⟨(R u1 Z804 1),(R u106 Z1724 106),(R Z2726 u61 61),Z3862⟩,⟨Z1035,(R u70 Z1938 70),Z2845,Z4087⟩,⟨(R u57 Z1229 57),Z2214,Z3247,(R u57 Z1229 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
