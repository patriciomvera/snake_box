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
private def s2476096 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 0x6b02600ac018) (lf 548883) (lf 548883)) (lf 15906218155) (lf 16040714443) (lf 0xbf01fc0dc03e)) (node (node (lf 1187977) (lf 0x7803a80e006a) (lf 1187977) (lf 1187977)) (lf 1515577) (lf 14832853149) (lf 3309863)) (node (lf 0xba04f0270136092) (lf 8523341871) (lf 0x7c83c41d20e7) (lf 3424615)) (node (lf 11611185315) (lf 1646665) (lf 69826438324271) (lf 16107044869))) (node (node (node (lf 1613957) (lf 0x7c02a00f0028) (lf 1613957) (lf 1613957)) (lf 7449600047) (lf 6107586579) (lf 0x8083fc1f20f1)) (node (lf 10537345173) (lf 0x7c82e416e099) (lf 69825364418591) (lf 3359031)) (node (lf 14832378013) (lf 0xfe05f82d815c09e) (lf 0x16a03701b00d602a) (lf 3359091)) (node (lf 0x7382bc1520a7) (lf 1663051) (lf 0x7f83bc1ce0cf) (lf 12482723847))) (node (node (node (lf 630801) (lf 0x7302e80cc03a) (lf 630801) (lf 630801)) (lf 0x7882c415e0ad) (lf 14899929238) (lf 3350935)) (node (lf 0x5b827c12e093) (lf 0x5f82ec15609b) (lf 0x7f837c1ae09f) (lf 3547567)) (node (lf 12819112095) (lf 1614019) (lf 8389533805) (lf 3375485)) (node (lf 0x1d00b80548298148088) (lf 5167996997) (lf 0x7883b41d20d1) (lf 16912539772))) (node (node (node (lf 647199) (lf 0x7503580d4056) (lf 647199) (lf 647199)) (lf 12617973908) (lf 0x6f836c19609b) (lf 3293455)) (node (lf 0xb8050026412c088) (lf 12685107373) (lf 1925283) (lf 3424599)) (node (lf 1335331) (lf 56630151012419) (lf 0xf007683a81980ac) (lf 10201636888)) (node (lf 0x7582ec15e0ab) (lf 15906611405) (lf 2072701) (lf 15435874321)))) (node (node (node (node (lf 1335431) (lf 0x7802600e0018) (lf 1335431) (lf 1335431)) (lf 12684992677) (lf 1712209) (lf 0x8083fc1de0df)) (node (node (lf 1812127763) (lf 0x7c03c00f0070) (lf 1812127763) (lf 1812127763)) (lf 31339772715033) (lf 2072797) (lf 3457321)) (node (lf 2214830107) (lf 69823216705567) (lf 0x7c83a41ce0a9) (lf 3359083)) (node (lf 30239321546787) (lf 44535120437257) (lf 0x5b80fc06f035019809c02e) (lf 16912449541))) (node (node (node (lf 581639) (lf 0x6402d8090036) (lf 581639) (lf 581639)) (lf 16040452267) (lf 1802388) (lf 17249050873)) (node (lf 47830433718291) (lf 0x7c82e4152099) (lf 17114587355) (lf 3522871)) (node (lf 1302559) (lf 0x14001f00f0070020) (lf 0x7683ac1960ab) (lf 3506547)) (node (lf 0x7382dc15e0a7) (lf 58829979607107) (lf 0x1e00ef075039819c0ae) (lf 14362001415))) (node (node (node (lf 630829) (lf 0x7e02e80f803a) (lf 630829) (lf 630829)) (lf 0xf005882b8158090) (lf 8120885321) (lf 3547567)) (node (lf 0x16c09e04c025c124086) (lf 0xbe05e02ec15409a) (lf 17248805073) (lf 3342661)) (node (lf 14966579355) (lf 1613893) (lf 68727060930605) (lf 3473789)) (node (lf 58827831877675) (lf 6241787981) (lf 0x1e20ee07603a01a00b0) (lf 10201735192))) (node (node (node (lf 1302663) (lf 0x7f03580fc056) (lf 1302663) (lf 1302663)) (lf 1499191) (lf 0x6e036c19409a) (lf 3490073)) (node (lf 50031738724379) (lf 0x7e82f417609d) (lf 23891312676) (lf 3490139)) (node (lf 2886000675) (lf 0x5180cc04e024011c084006) (lf 62129856929895) (lf 12214902838)) (node (lf 3288703019) (lf 6376005711) (lf 0xbe01f40b803c) (lf 16107044881)))) (node (node (node (node (lf 1597603) (lf 0x5b02a006c028) (lf 1597603) (lf 1597603)) (lf 1433647) (lf 0x78834419e0c9) (lf 0x8003fc1dc0de)) (node (node (lf 10403111059) (lf 0x7f03e00fc078) (lf 10403111059) (lf 10403111059)) (lf 8120639529) (lf 16980353229) (lf 3309867)) (node (lf 6241394717) (lf 0x5f82ec16e09f) (lf 0x7883a41920a9) (lf 3309935)) (node (lf 56628540153895) (lf 0x74832418e089) (lf 0x7883bc1d60af) (lf 1187847))) (node (node (node (lf 1630343) (lf 0x7502d80d4036) (lf 1630343) (lf 1630343)) (lf 0x1dc0be05802bc1540a6) (lf 1761367) (lf 3162371)) (node (lf 47830836371475) (lf 34638576115739) (lf 14967038111) (lf 3522875)) (node (lf 6375612447) (lf 4765294659) (lf 0xee07603ac1940aa) (lf 3408249)) (node (lf 0x25003801800a404c024) (lf 0x6d83341960c3) (lf 0x17003881b80d8030) (lf 15436144742))) (node (node (node (lf 1679505) (lf 0x7303200cc048) (lf 1679505) (lf 1679505)) (lf 3691405331) (lf 1794139) (lf 3244301)) (node (lf 1253401) (lf 4094124077) (lf 0x8003781b80a0) (lf 3162443)) (node (lf 1318945) (lf 0x28804c0240114084004) (lf 0x7883b41d60cd) (lf 3408255)) (node (lf 0x25406a01700b0056022) (lf 13758980293) (lf 679987) (lf 12215001142))) (node (node (node (lf 1695903) (lf 0x7c03680f005a) (lf 1695903) (lf 1695903)) (lf 0x26c03e01c00dc064016) (lf 68725718605853) (lf 3490079)) (node (lf 0x23403a00f0070036012) (lf 1564735) (lf 0xb301b80ce046) (lf 3514795)) (node (lf 1351843) (lf 0x73833c1920c7) (lf 69826572574823) (lf 13422862408)) (node (lf 3288703013) (lf 6375989319) (lf 0x8083f41ba0bd) (lf 16912449553)))) (node (node (node (node (lf 565253) (lf 0x6d02a00b4028) (lf 565253) (lf 565253)) (lf 3154468903) (lf 16174948553) (lf 0x7f83b81bc0be)) (node (lf 10268876947) (lf 12416639129) (lf 69825364451415) (lf 3309873)) (node (lf 12684861595) (lf 0x7f82fc16e0af) (lf 0xf007483981900a8) (lf 3441009)) (node (lf 0x4980cc036017009c044006) (lf 0xd00648318188088) (lf 0x7f83c41de0cf) (lf 11274616839))) (node (node (node (lf 0x190098048022410c084) (lf 0x7f02d80fc036) (lf 0x190098048022410c084) (lf 0x190098048022410c084)) (lf 3288703017) (lf 47834326425623) (lf 3227907)) (node (lf 0x6b826412e093) (lf 0x27403c01d80c805401a) (lf 0x6f836c1ae09f) (lf 3408193)) (node (lf 6375858207) (lf 5570617411) (lf 62129722712109) (lf 3506553)) (node (lf 0x25003801800a4048008) (lf 0x75836c1960c3) (lf 0x17003881b00a0030) (lf 16107233392))) (node (node (node (lf 0xcc0560270120084) (lf 0x7e03200f8048) (lf 0xcc0560270120084) (lf 0xcc0560270120084)) (lf 12685090965) (lf 52232909905947) (lf 3162383)) (node (lf 88520954912905) (lf 68723570860061) (lf 1925351) (lf 3178833)) (node (lf 0x24002100f0070030010) (lf 0xcc0640314184084) (lf 0x7e83c41da0cd) (lf 3539327)) (node (lf 0x5d82b41560a3) (lf 14832771277) (lf 0x8083e41d20b9) (lf 13422960712))) (node (node (node (lf 139273) (lf 0x7803980e0066) (lf 139273) (lf 139273)) (lf 0x5f02e016e0a6) (lf 16980353243) (lf 3178789)) (node (lf 0x5d827c136093) (lf 8523341883) (lf 16040911047) (lf 3457381)) (node (lf 2751766563) (lf 0x73835c19e0c7) (lf 69826572574767) (lf 15435874309)) (node (lf 7315365933) (lf 14027448519) (lf 0x10007e83b01b80bc) (lf 92369177608216))))) (node (node (node (node (node (lf 548899) (lf 0x6d02600b4018) (lf 548899) (lf 548899)) (lf 11879686309) (lf 14966972615) (lf 0xbf01fc0bc03e)) (node (node (lf 1319057) (lf 0x7c03a80f006a) (lf 1319057) (lf 1319057)) (lf 3825655849) (lf 0x7e83741b60cd) (lf 3375401)) (node (lf 0xda04f0270136092) (lf 8523341855) (lf 0x7883a41ce0c9) (lf 3457383)) (node (lf 11611218085) (lf 44535120453701) (lf 69826438291535) (lf 16107217008))) (node (node (node (lf 73735) (lf 0x7e02a00f8028) (lf 73735) (lf 73735)) (lf 12819243183) (lf 14832672917) (lf 17249067257)) (node (lf 1253525) (lf 12416524441) (lf 0x2bc05f02d015809c01e) (lf 3408183)) (node (lf 12684861589) (lf 4094042145) (lf 0x16a03601ac09402a) (lf 3391859)) (node (lf 0x7382dc1520a7) (lf 58829979623499) (lf 0x7f83bc1ce0af) (lf 12483354682))) (node (node (node (lf 368645) (lf 0x7502e80d403a) (lf 368645) (lf 368645)) (lf 0x7882c415e0a9) (lf 14430027926) (lf 3416479)) (node (lf 0x6b827c12e093) (lf 0xbe05e02ec15409a) (lf 0x1fc0df06d035819c09e) (lf 3490115)) (node (lf 14966595743) (lf 13624729795) (lf 7584194637) (lf 3391869)) (node (lf 0x1d00b805802a414c088) (lf 6241755211) (lf 0x8083c41d20d1) (lf 17046683655))) (node (node (node (lf 0x21c04e0170078020006) (lf 0x7803580e0056) (lf 0x21c04e0170078020006) (lf 0x21c04e0170078020006)) (lf 12349374612) (lf 0x6f03701b60ca) (lf 3326223)) (node (lf 0xb80500264128088) (lf 12685107357) (lf 0x7503981840a2) (lf 3490135)) (node (lf 2617548835) (lf 56630687883331) (lf 0xfc07683a81980ac) (lf 11274616837)) (node (lf 0x7582ec1560a3) (lf 0x1d80dc06803341940c4) (lf 68726792364093) (lf 15436226662)))) (node (node (node (node (lf 1597575) (lf 0x7c02600f0018) (lf 1597575) (lf 1597575)) (lf 15906218149) (lf 62127843418185) (lf 0x8083fc1de0bf)) (node (node (lf 3422773267) (lf 0x7e03c00f8070) (lf 3422773267) (lf 3422773267)) (lf 66524279136297) (lf 1810589) (lf 3522857)) (node (lf 4093878299) (lf 69823216672815) (lf 0x74839c1920a9) (lf 3391851)) (node (lf 56627600613411) (lf 0x74832418e0c5) (lf 0x7883bc1d60e7) (lf 16912523388))) (node (node (node (lf 1122439) (lf 0x6b02d80ac036) (lf 1122439) (lf 1122439)) (lf 12819226791) (lf 1605780) (lf 17249050865)) (node (lf 30238650343447) (lf 0xf805c82d8150098) (lf 14967070879) (lf 3359035)) (node (lf 2214846491) (lf 0x14001f00e0060020) (lf 16040943819) (lf 3539315)) (node (lf 0x1cc0ae054029c144086) (lf 0x29405a0270130096042) (lf 0x1fc0f007783a819c0ae) (lf 14362402902))) (node (node (node (lf 0x21804c0160070020004) (lf 0x7f02e80fc03a) (lf 0x21804c0160070020004) (lf 0x21804c0160070020004)) (lf 0xf005882b8150090) (lf 5839069209) (lf 3383707)) (node (lf 0x1ac09e04c025c124086) (lf 0x5e02ec15409a) (lf 17248788641) (lf 3211591)) (node (lf 12819095703) (lf 4899512387) (lf 8389501005) (lf 3539325)) (node (lf 58827831894059) (lf 7315529805) (lf 0x2000f107703b01a00b0) (lf 11274616849))) (node (node (node (lf 1433735) (lf 0x7303680cc05a) (lf 1433735) (lf 1433735)) (lf 30239992635415) (lf 0x6f036c19409a) (lf 3162395)) (node (lf 50029859659795) (lf 16980091053) (lf 0xb201b0088024) (lf 3277149)) (node (lf 3422871587) (lf 0x6b832418e0c3) (lf 69826572574827) (lf 12482723845)) (node (lf 3020251173) (lf 7449747535) (lf 0x17c03e81b00b803c) (lf 16107315312)))) (node (node (node (node (lf 0xc2051024810c084) (lf 0x5d02a0074028) (lf 0xc2051024810c084) (lf 0xc2051024810c084)) (lf 3288719399) (lf 16174948559) (lf 0x8003fc1dc0be)) (node (node (lf 84672462880915) (lf 0x7f03f00fc07c) (lf 84672462880915) (lf 84672462880915)) (lf 8120639513) (lf 16980353181) (lf 3457325)) (node (lf 6241624093) (lf 0x7f82fc1760b7) (lf 0x7c83a41920a9) (lf 3342703)) (node (lf 56628540137507) (lf 0x7483441920c5) (lf 0x7f83c41de0e7) (lf 1187975))) (node (node (node (lf 40134926082057) (lf 0x7802d80e0036) (lf 40134926082057) (lf 40134926082057)) (lf 1450033) (lf 6376054855) (lf 3187075)) (node (lf 47832446984211) (lf 0x27403e01e00ec06402a) (lf 17114587343) (lf 3277117)) (node (lf 2080595991) (lf 5033730115) (lf 1941613) (lf 3424633)) (node (lf 0x2500300148098048008) (lf 0x7583341960c3) (lf 0x2e007103701b00a0030) (lf 15704342535))) (node (node (node (lf 1417373) (lf 0x7503200d4048) (lf 1417373) (lf 1417373)) (lf 3959840803) (lf 52233044189211) (lf 3260685)) (node (lf 2214797321) (lf 4094124061) (lf 0x10006f03701a00a0) (lf 3195211)) (node (lf 2214846493) (lf 13490495683) (lf 0x7883b41d60ad) (lf 3441023)) (node (lf 96218878664867) (lf 14832738507) (lf 24830951474) (lf 12482723857))) (node (node (node (lf 1695919) (lf 0x7e03680f805a) (lf 1695919) (lf 1695919)) (lf 0x26c03801b80c804c016) (lf 0x15c02e816809801c) (lf 3522847)) (node (lf 0x23405a00f0070036012) (lf 4228341815) (lf 0xb301b80ce026) (lf 3375461)) (node (lf 1368227) (lf 0x73835c1920c7) (lf 62129856897103) (lf 14362001413)) (node (lf 4094042157) (lf 7449731143) (lf 0x8003f41d80dc) (lf 16912621692)))) (node (node (node (node (lf 1122437) (lf 0x7302a00cc028) (lf 1122437) (lf 1122437)) (lf 4228243499) (lf 0x1e00d10670330190090) (lf 0x8083fc1fa0f9)) (node (lf 10537312403) (lf 16711622839) (lf 52232909938719) (lf 3162419)) (node (lf 14832345243) (lf 0x7f82fc16e09f) (lf 0xf807483981900a8) (lf 3457393)) (node (lf 96218610196643) (lf 0xe80648318188088) (lf 0x7f83c41de0af) (lf 11275395112))) (node (node (node (lf 0x1900a8048022410c084) (lf 0x6402e809003a) (lf 0x1900a8048022410c084) (lf 0x1900a8048022410c084)) (lf 7583703085) (lf 0x2ac05e02b814808c016) (lf 3260675)) (node (lf 0x5b827c132097) (lf 0x27403e01d80c805401a) (lf 0x7f837c1b60cf) (lf 3440961)) (node (lf 0x4780bc03e010007c034016) (lf 0x2840520250118088043) (lf 8389501035) (lf 3539321)) (node (lf 0x7482a414a089) (lf 0xda06703301960c2) (lf 0x8083c41de0e9) (lf 16643981319))) (node (node (node (lf 253969) (lf 0x7f03200fc048) (lf 253969) (lf 253969)) (lf 12416491669) (lf 0x2b405e02e016c0a404a) (lf 3211535)) (node (lf 0x5c8284132095) (lf 8389107757) (lf 1892547) (lf 3211601)) (node (lf 10805829785) (lf 1630279) (lf 0x7e83c41da0ad) (lf 1105925)) (node (lf 0x7582b41560a3) (lf 15906513101) (lf 17181909224) (lf 14362001425))) (node (node (node (lf 270353) (lf 0x7c03980f0066) (lf 270353) (lf 270353)) (lf 0x5f02e016e096) (lf 14832853149) (lf 3227941)) (node (lf 0x6d827c136093) (lf 4228309039) (lf 16040911015) (lf 3506533)) (node (lf 3020234789) (lf 0x1ac0ce064031c184086) (lf 69826438324327) (lf 15436128358)) (node (lf 0x4b00d803c01800b4054024) (lf 14966989007) (lf 0x7e83b01b80bc) (lf 0x5b026006c018))))) (node (node (node (node (node (lf 0x204042011004800c004) (lf 0x7302600cc018) (lf 0x204042011004800c004) (lf 0x204042011004800c004)) (lf 12685025453) (lf 16040714439) (lf 0x17e03f81b80bc03e)) (node (node (lf 1450129) (lf 0x7e03a80f806a) (lf 1450129) (lf 1450129)) (lf 3825655833) (lf 0x7e83741b609d) (lf 3408169)) (node (lf 0xda05d027813809b) (lf 69823216705591) (lf 0x7883a41ce0a9) (lf 3506535)) (node (lf 0xac0540294144084) (lf 5436416071) (lf 69826438291503) (lf 16643981317))) (node (node (node (lf 188423) (lf 0x7f02a00fc028) (lf 188423) (lf 188423)) (lf 11745452199) (lf 1802436) (lf 17249067249)) (node (lf 1286293) (lf 16711622825) (lf 14967070935) (lf 3424567)) (node (lf 14832345237) (lf 0x28003e01e00e0060020) (lf 0x16a03701ac09402a) (lf 3424627)) (node (lf 0x5b82bc14e0a3) (lf 50033081278531) (lf 0x1fc0f007783a81cc0ce) (lf 13422362631))) (node (node (node (lf 368669) (lf 0x7802e80e003a) (lf 368669) (lf 368669)) (lf 0x7882c415a0a9) (lf 0x6f035c18c096) (lf 3449251)) (node (lf 0x6b82dc12e093) (lf 0x5f02f01760aa) (lf 14967087313) (lf 3195205)) (node (lf 10671579287) (lf 1630403) (lf 7584194605) (lf 3416479)) (node (lf 0x1d00b805802a4148088) (lf 7315497035) (lf 0x8083c41d20b1) (lf 17046757502))) (node (node (node (lf 1302673) (lf 0x7c03580f0056) (lf 1302673) (lf 1302673)) (lf 12617810068) (lf 0x6f03701b609a) (lf 3408153)) (node (lf 1269787) (lf 16980091067) (lf 23891640388) (lf 3359067)) (node (lf 2885984291) (lf 56630687948871) (lf 0xfc07803b41980ac) (lf 11275378728)) (node (lf 0xea05702b01560a2) (lf 5436465227) (lf 0xbe01f40d805c) (lf 15704342545)))) (node (node (node (node (lf 1335443) (lf 0x7e02600f8018) (lf 1335443) (lf 1335443)) (lf 15906349229) (lf 0x2a00510270130090010) (lf 0x8083fc1be0bf)) (node (node (lf 10134659219) (lf 0x7f03c00fc070) (lf 10134659219) (lf 10134659219)) (lf 66524279136281) (lf 16980353229) (lf 3162411)) (node (lf 6241361947) (lf 69823216672799) (lf 0x7c83c41d20c9) (lf 3457387)) (node (lf 30239724216359) (lf 0x7483441920c7) (lf 0x7f83c41de0eb) (lf 17046683653))) (node (node (node (lf 1237127) (lf 0x6d02d80b4036) (lf 1237127) (lf 1237127)) (lf 16040452263) (lf 14765555860) (lf 17249018097)) (node (lf 47830836387863) (lf 1531963) (lf 14967038159) (lf 3391803)) (node (lf 2214846487) (lf 0x14001e00e0060020) (lf 16040943787) (lf 3252619)) (node (lf 1384489) (lf 0x29406a0270130096042) (lf 1974385) (lf 14630469639))) (node (node (node (lf 1286289) (lf 0x6b03200ac048) (lf 1286289) (lf 1286289)) (lf 3959873587) (lf 8120885273) (lf 3178765)) (node (lf 0x1ac0b604f026012e086) (lf 0x5f02ec15409a) (lf 0x8003781b80d0) (lf 3227975)) (node (lf 14966579351) (lf 5167947843) (lf 8389500973) (lf 3359103)) (node (lf 58827831861283) (lf 6241755205) (lf 0x2000f107703a01a00b0) (lf 11275477032))) (node (node (node (lf 1695879) (lf 0x7503680d405a) (lf 1695879) (lf 1695879)) (lf 34638307581975) (lf 1810525) (lf 3195163)) (node (lf 50031738740763) (lf 16980091037) (lf 0xb201b0088024) (lf 3318163)) (node (lf 11208532131) (lf 0x73832418e0c3) (lf 62129856929871) (lf 12483338298)) (node (lf 4094009387) (lf 5302214727) (lf 0x17c03e81b00b803c) (lf 16643981329)))) (node (node (node (node (lf 1089541) (lf 0x6402a0090028) (lf 1089541) (lf 1089541)) (lf 4228259887) (lf 14027432137) (lf 0x8003fc1bc0be)) (node (lf 1220629) (lf 66524279021593) (lf 1826911) (lf 3178801)) (node (lf 10805813403) (lf 0x7f82fc1760af) (lf 0xf807803a41cc0c8) (lf 3375473)) (node (lf 56628540203047) (lf 0x74832418a089) (lf 0x7883bc1ce0cf) (lf 10200743943))) (node (node (node (lf 0x6482a4132089) (lf 0x7c02d80f0036) (lf 0x6482a4132089) (lf 0x6482a4132089)) (lf 3288719401) (lf 5839052823) (lf 3195139)) (node (lf 47832447049751) (lf 0x27403e01e00ec06401a) (lf 17114587295) (lf 3350935)) (node (lf 4228112411) (lf 5570601027) (lf 7584194667) (lf 3449251)) (node (lf 0x2500380148098048008) (lf 0x75836c19a0cb) (lf 0x2e007103701b00a0030) (lf 15704580202))) (node (node (node (lf 1679517) (lf 0x7803200e0048) (lf 1679517) (lf 1679517)) (lf 3959840787) (lf 51133398278219) (lf 3293453)) (node (lf 0x46007002000c8058028008) (lf 8389107771) (lf 0x8003781a00a0) (lf 3293515)) (node (lf 2214846489) (lf 13758931139) (lf 0x7e83b41d60cd) (lf 3473791)) (node (lf 0x5d82bc15a0ab) (lf 15906480331) (lf 2039929) (lf 12483436602))) (node (node (node (lf 0xce0570278120086) (lf 0x7f03680fc05a) (lf 0xce0570278120086) (lf 0xce0570278120086)) (lf 0x26c03e01c00dc04c016) (lf 1810651) (lf 3211553)) (node (lf 0x5d8274136093) (lf 4228341807) (lf 0xb3019c08c026) (lf 3391845)) (node (lf 1400995) (lf 0x6b833c18e0c3) (lf 62129856897071) (lf 14362386518)) (node (lf 7315267629) (lf 7449862223) (lf 0x8003f41d80bc) (lf 17046683665)))) (node (node (node (node (lf 1220741) (lf 0x7502a00d4028) (lf 1220741) (lf 1220741)) (lf 4228243495) (lf 6107619411) (lf 0x8083fc1fa0f1)) (node (lf 1220755) (lf 0x5c82dc152099) (lf 69825364451407) (lf 3195187)) (node (lf 10805813397) (lf 0xbf05d02d815c09e) (lf 1925227) (lf 3482023)) (node (lf 0x5b82a414e0a3) (lf 0xe8068032418c088) (lf 0x7f83bc1d60cf) (lf 12214255623))) (node (node (node (lf 237585) (lf 0x6b02e80ac03a) (lf 237585) (lf 237585)) (lf 7583703081) (lf 0x6f835c18e097) (lf 3293443)) (node (lf 0x6b827c132097) (lf 0x5f82f41760ab) (lf 0x7f837c1b609f) (lf 3473729)) (node (lf 10805829787) (lf 13356277955) (lf 7315742797) (lf 3187075)) (node (lf 0x1700b00548298148088) (lf 0xea06703301960c2) (lf 0x7883bc1d20d1) (lf 16644104312))) (node (node (node (lf 385041) (lf 0x6d03580b4056) (lf 385041) (lf 385041)) (lf 12684927125) (lf 0x2b405e02e016c0a401a) (lf 3244303)) (node (lf 0xb8050026412c094) (lf 8389107741) (lf 1892515) (lf 3342673)) (node (lf 10805813401) (lf 56630151028807) (lf 0xfc07803b41d40cc) (lf 1187845)) (node (lf 0x7582ec15a0ab) (lf 14832738501) (lf 17181909176) (lf 14362484822))) (node (node (node (lf 401425) (lf 0x7e03980f8066) (lf 401425) (lf 401425)) (lf 0x5c02dc14c096) (lf 14832853197) (lf 3309861)) (node (lf 0x6d82ec13e09b) (lf 4228309023) (lf 0x77839c18e0a7) (lf 3359079)) (node (lf 0x24802c0140094044004) (lf 0x1cc0ce064031c184086) (lf 61030076833871) (lf 15704342533)) (node (lf 11611234469) (lf 13893198023) (lf 2089087) (lf 0x5d0260074018))))) (node (node (node (node (node (lf 1204359) (lf 0x7502600d4018) (lf 1204359) (lf 1204359)) (lf 15906250925) (lf 16040845519) (lf 0x17e03f81b80bc03e)) (node (node (lf 1712273) (lf 0x7f03a80fc06a) (lf 1712273) (lf 1712273)) (lf 8120639543) (lf 1810637) (lf 3424553)) (node (lf 1286173) (lf 69823216705583) (lf 0x7c83a41ce0c9) (lf 3539303)) (node (lf 1368103) (lf 5436416069) (lf 0x5b80fc07003781a809c02e) (lf 16644087928))) (node (node (node (lf 319495) (lf 0x5d02d8074036) (lf 319495) (lf 319495)) (lf 12819226795) (lf 14765555860) (lf 0x8083f41f20f1)) (node (lf 1237015) (lf 16711622809) (lf 14967070927) (lf 3473719)) (node (lf 14832607389) (lf 0x14001f00f0070030) (lf 0x7783b41d60ab) (lf 3473779)) (node (lf 0x7382dc14e0a3) (lf 58829979639883) (lf 0x1fc0f007783a81cc0ae) (lf 13422878792))) (node (node (node (lf 630813) (lf 0x7c02e80f003a) (lf 630813) (lf 630813)) (lf 0xb105702b0150090) (lf 0x6f035c18c096) (lf 3482023)) (node (lf 0x6b82dc13e097) (lf 0x5f02f017609a) (lf 17248805085) (lf 3293509)) (node (lf 12819095707) (lf 1663171) (lf 68727060930637) (lf 3441021)) (node (lf 1400875) (lf 5436448837) (lf 0x2000f107703b01d00d0) (lf 10200743953))) (node (node (node (lf 1695889) (lf 0x7e03580f8056) (lf 1695889) (lf 1695889)) (lf 0x5e02e0148094) (lf 0xde06e036c19409a) (lf 3424537)) (node (lf 32437673631771) (lf 0x7e82f41760ad) (lf 23891640356) (lf 3391835)) (node (lf 3422855203) (lf 0x5180ac04e024011c084006) (lf 1957999) (lf 12214255621)) (node (lf 1417261) (lf 5436465223) (lf 0xbe01f40d803c) (lf 15704662122)))) (node (node (node (node (lf 1597587) (lf 0x7f02600fc018) (lf 1597587) (lf 1597587)) (lf 0x1d80bc05802b41540a4) (lf 14027448521) (lf 0x7f83bc1be0bf)) (node (node (lf 10403094675) (lf 0x7e03e00f8078) (lf 10403094675) (lf 10403094675)) (lf 3825541145) (lf 16980353181) (lf 3195179)) (node (lf 4093911069) (lf 0x5f82ec16e0af) (lf 0x7c83c41d20a9) (lf 3285391)) (node (lf 56628003282983) (lf 0x68832418e089) (lf 0x7883bc1d60cf) (lf 17046741118))) (node (node (node (lf 1368199) (lf 0x7302d80cc036) (lf 1368199) (lf 1368199)) (lf 16040583343) (lf 14765555860) (lf 0x10107f03f01f00f0)) (node (lf 47832447000599) (lf 34638710399027) (lf 17114587351) (lf 3440955)) (node (lf 4228128799) (lf 1597507) (lf 15772246187) (lf 3375481)) (node (lf 26940786663461) (lf 0x6d833c19a0cb) (lf 0x17003881b80d8050) (lf 15435874311))) (node (node (node (lf 1417361) (lf 0x6d03200b4048) (lf 1417361) (lf 1417361)) (lf 3691405347) (lf 8120770585) (lf 3195149)) (node (lf 0x1ac0b604f025c124086) (lf 1548349) (lf 0x6f03701a00a0) (lf 3342663)) (node (lf 14966841503) (lf 5167980613) (lf 0x7e83c41da0eb) (lf 3383707)) (node (lf 0x25403a01700b0056022) (lf 7315628109) (lf 0x2000f107603a01a00b0) (lf 12214255633))) (node (node (node (lf 1433759) (lf 0x7803680e005a) (lf 1433759) (lf 1433759)) (lf 0x26c03e01c00dc064026) (lf 68725718605901) (lf 3277083)) (node (lf 50031738707987) (lf 0xfc05e82e815809c) (lf 1892455) (lf 3342687)) (node (lf 11476967587) (lf 0x6b833c1920c7) (lf 62129856929839) (lf 13422362629)) (node (lf 7315234859) (lf 6375989323) (lf 0x8083f41da0bd) (lf 16644186232)))) (node (node (node (node (lf 303109) (lf 0x6b02a00ac028) (lf 303109) (lf 303109)) (lf 7449485359) (lf 16174948557) (lf 0x10007f83b81bc0be)) (node (lf 10268876947) (lf 12416639145) (lf 52232909938767) (lf 3211569)) (node (lf 10537361557) (lf 0x7f82fc17609f) (lf 0xf807803a41cc0a8) (lf 3408241)) (node (lf 0x49806c02e014009c044006) (lf 0xe8068032418c0c4) (lf 0x7883bc1ce0af) (lf 10201653272))) (node (node (node (lf 0x150098048022410c084) (lf 0x7e02d80f8036) (lf 0x150098048022410c084) (lf 0x150098048022410c084)) (lf 7583703087) (lf 52232641470535) (lf 3219847)) (node (lf 0x5b826412e093) (lf 0x27403e01e00ec05401a) (lf 0x6f836c1ae0cf) (lf 3375425)) (node (lf 6375596055) (lf 5033746499) (lf 68727060930667) (lf 3473785)) (node (lf 0x25003801800a404c008) (lf 0x75836c19e0cb) (lf 0x17003881b80a0030) (lf 16107044871))) (node (node (node (lf 1679533) (lf 0x7c03200f0048) (lf 1679533) (lf 1679533)) (lf 0x26403a01b00cc044012) (lf 51133398278171) (lf 3326221)) (node (lf 0x5c826412e095) (lf 68723570860077) (lf 0x8003701a00a0) (lf 3342667)) (node (lf 2214830105) (lf 13758963909) (lf 0x7e83b41d60ad) (lf 3506559)) (node (lf 0x7582bc15a0ab) (lf 14027432133) (lf 25233924152) (lf 13422362641))) (node (node (node (lf 1187857) (lf 0x7503980d4066) (lf 1187857) (lf 1187857)) (lf 0x5f82e416e097) (lf 14832853197) (lf 3277089)) (node (lf 0x6d82ec13a09b) (lf 4228341791) (lf 15638257863) (lf 3424613)) (node (lf 1351717) (lf 0x73835c18e0c3) (lf 69826572574799) (lf 14630469637)) (node (lf 4094009381) (lf 14027448523) (lf 0x8003f41b80bc) (lf 17046839422)))) (node (node (node (node (lf 1351813) (lf 0x7802a00e0028) (lf 1351813) (lf 1351813)) (lf 7449468967) (lf 6107586627) (lf 17249067261)) (node (lf 10537345173) (lf 0x7c82e416e0a9) (lf 69825364451359) (lf 3277107)) (node (lf 12684894365) (lf 0xfe05f82e815c09e) (lf 0x16a03701b00d604a) (lf 3539313)) (node (lf 0x5b82bc1520a7) (lf 0xe80680324188088) (lf 0x7f83bc1d60af) (lf 12214919222))) (node (node (node (lf 368657) (lf 0x6d02e80b403a) (lf 368657) (lf 368657)) (lf 0x4c00e003101700b0050010) (lf 14899929286) (lf 3326211)) (node (lf 0x6b82dc132097) (lf 0x5f82f417609b) (lf 0x7f837c1ae0cf) (lf 3522881)) (node (lf 10805829783) (lf 13624713411) (lf 7315742765) (lf 3219847)) (node (lf 0x1d00b805802a414c0a4) (lf 1679437) (lf 0x8083c41da0e9) (lf 16912449543))) (node (node (node (lf 647185) (lf 0x7303580cc056) (lf 647185) (lf 647185)) (lf 12617973924) (lf 0x2b405e02d814809401a) (lf 3260687)) (node (lf 0xb804c8258128088) (lf 0x27807c01e80e805801c) (lf 1925315) (lf 3359063)) (node (lf 0xa104f0270130090) (lf 56630687899719) (lf 0xfc07803b41d40ac) (lf 1187973)) (node (lf 0x5d82bc1560a3) (lf 15906480325) (lf 16712007864) (lf 14630920282))) (node (node (node (lf 663569) (lf 0x7f03980fc066) (lf 663569) (lf 663569)) (lf 0x5f02dc14c096) (lf 16980353243) (lf 3227943)) (node (lf 0x6d82ec136093) (lf 8523341879) (lf 0xee074039c18c0a6) (lf 3408231)) (node (lf 11342749859) (lf 0x1cc0d6067031c184086) (lf 69826438324303) (lf 15704563818)) (node (lf 12684992683) (lf 14966972619) (lf 0xbf01fc0dc05e) (lf 0x640260090018))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x225641484491055 0x10aa44bc2911021 0x5fc13148998146 0x227604e842a9137) (w 0x1cba44fc0bf0885 0x174c2eb87210e9e 0x228e32287469143 0x196c03148a58bca)) (q (w 0x18d439f865a914f 0x654454c00500c6 0xdcc21f48ab8326 0x22be1828600915b) (w 0x22c61db84bb08c5 0x15562ab855500b1 0x1a82459c17709cd 0x22de39788b58e9e))) (q (q (w 0x1cf432648b984de 0x22ee002804b0c62 0x13ca318c6310009 0x18dc32748bd8ad2) (w 0x193e32d86378096 0x16232dc2e90aa9 0x64413744838906 0x23060578270917f)) (q (w 0x119237cc6470df1 0x130430c48c381fe 0x1c7438148c5862e 0x22aa464c6a7118f) (w 0x1cc2059c0b50166 0x1842465c6f50e8a 0x17ca466c5990c3a 0x137400948cf87aa)))) (q (q (q (w 0x234e310861091a3 0x1c2246ac22f00e9 0x147a384c7410e9e 0x5dc13248d78a76) (w 0x236e29a852091b3 0x233a46ac40511a9 0x27421448cf87a6 0x237e31185dc91bb)) (q (w 0x13c2470c74f0df9 0x176a471c3650afa 0xa6c13e48e58c5a 0x1b3639686cc91cf) (w 0x1d4a474c4b109a9 0xdcc22148eb8e6a 0x1aae32586aa91db 0x1cda33fc72d0cfd))) (q (q (w 0xd7427848ef8e3a 0x1ccc39a871891e3 0x23d6470872e91e7 0x1cbc47bc74f0e99) (w 0x177a47dc60111f3 0x18a42ee48fd854a 0x240614b827c91ff 0x1a22481c47508c9)) (q (w 0x12bc22048ef91de 0x241e2588440920b 0x1cc4484c7450e85 0x24361bb84469217) (w 0x1092487c5930c25 0x191c344491186aa 0x1a2616a85e88c8f 0xb1a489c29b04f5))))) (q (q (q (q (w 0x1d34301491585ca 0x23e430149178c96 0x24662a084e691f3 0x1802336c73f0cd9) (w 0x23f248dc60307ea 0x1ccc2eb491d8a26 0x248635d891f8c8a 0x248e39987350d75)) (q (w 0x192c492c72f0bad 0x24a630089278e9a 0x180a335c73d0cd5 0x1914399492b924e) (w 0x1a843a786b6925b 0x24be1ab84248d43 0x1802498c50d0bb5 0x15c447d48eb91d6))) (q (q (w 0x1bc433448fb8bae 0x156e2ad80588cd3 0x1102499c7450de9 0x249c2ff4935894a) (w 0x24e61f585fe926f 0x181a49dc29b0bb9 0x176a49ec49d0afe 0x8ac03a493f8a02)) (q (w 0x12fc2d086109283 0x251649986849287 0x13ca4a3c313058d 0x15c427849498ae2) (w 0x156e2ac855a9297 0x253600c801709d1 0x1bca4a7c4af0c29 0x1cd4343495191ee)))) (q (q (q (w 0x254e2c185fe8d0f 0x13d2345c6490d15 0x2496492864b0dfa 0xdf24aac5410bc9) (w 0x25442ff4957867a 0x18c320866292b3 0x24e2331c6ef0c83 0x15042f346ef87d2)) (q (w 0x13c24adc2d51273 0xa9c47f495d86be 0x257e47086f291ff 0x17724b0c2a70bbd) (w 0x1cd43704963854e 0x259617f86028dc3 0x37a469c58d11a5 0x23dc3a049678146))) (q (q (w 0x25ae14085de92d3 0x175a4b6c9690bc9 0xbfc300496f8e62 0x25ce29d877c92e3) (w 0x25d6256836f0889 0x25924bbc19d04f9 0x12142414979892a 0x21c2b185ce8907)) (q (w 0x1352027c04f00a2 0x17324bdc083010e 0x68c0e1497d8b2e 0x17d4249855a92ff) (w 0x1cf436849818bee 0x139445286f68da3 0x261629d85e49307 0x261e39886430e86)))))) (q (q (q (q (q (w 0x1cca318c6330c61 0x19340254633914a 0x26262bd8970914b 0x149429083c50755) (w 0x193e3278062878b 0x139231ac73f0c69 0x23ac352498b8a6a 0x14ec2f3498d84de)) (q (w 0x26460c884f4931f 0x9c24c9c3490859 0x13924cac0af05e6 0x15ec2794997869e) (w 0x266e14d825e9333 0x16c2451c8a30ded 0x934138499d835e 0x2686451898e933f))) (q (q (w 0x268e32286f709cd 0x139a4d2c57b09e1 0x192435f49a78de6 0x1afe3ac83290c93) (w 0x1cc432186f509cd 0x26a62b585fe8deb 0x17224d5c56709e1 0x8f42d849ad8ace)) (q (w 0x33c14c80e2935f 0x20403287930196 0xd6c1cc49b18106 0x8f40db49b38692) (w 0x26de17f8274936b 0xa0414980e10f91 0x23424dcc0830102 0x23463c9875f09b6)))) (q (q (q (w 0x26ee006800f09c5 0x192c390c7210ba5 0x26fe0c984f2937b 0x27063e480bf01c1) (w 0x270e3f184d90fcd 0x1d4c4e2c7350e01 0x1a9639a86a4938f 0x64427949c98ea6)) (q (w 0x273628987cd1397 0xe724e7c5d70fdd 0x2044e8c3730a0e 0x14cc27249d3810e) (w 0x19143a985fe93ab 0xb1c3ea49d78e02 0x14b629682cc93b3 0xaaa4edc3490855))) (q (q (w 0x28c3e449dd8146 0xa4c4e087d093bf 0x20c0408281050e 0x26ae1ad89aa9383) (w 0x3c04683590855 0x1e4c028875f0192 0x15a427849e180ca 0x279626c87e293c7)) (q (w 0x279e14d84c70bb9 0x1cc44f4c9c10bad 0x25564aa87430c86 0x17a448fc91f0e8d) (w 0x1fbc236895493d7 0x255624487f313ce 0x172a4f6c6330bad 0x17942b38533098e))))) (q (q (q (q (w 0x190c3a687430bfe 0x21439787310c96 0x1fdc24a846d010e 0x1fac25784890fe6) (w 0x25a42ff495592aa 0x273a4f8c5e513df 0x1fbc4e0895513ce 0x28c071495593ce)) (q (w 0xa344f3c7c9139f 0x27ce04180810502 0x1d344fac74f0e29 0x27e6470874093ef) (w 0x15042b885e5139a 0x14344e987eb0fc6 0x27344b189e0939b 0x1f8a4e6c5db0fa2))) (q (q (w 0x143c28087cd1322 0x1c042f285410fd6 0x1d4c32586450e82 0x110c1ad89650e9a) (w 0x27363e885db139a 0x27862eb85410c65 0x17942b385330b95 0x190c3a687430bfe)) (q (w 0x175c39787310c96 0x1faa4fdc087010a 0x1fbc4fdc9fb13c2 0x12542368281139a) (w 0x12bc24487f30fee 0x27ea4e6c4c712aa 0x1fdc24a846d13e6 0x1f4425784890fe6)))) (q (q (q (w 0x1fba4aac4c712aa 0x131c4e689550bba 0x19423a84c292ab 0x1792033c95500ce) (w 0x1f22321c6430e86 0x14443e649cd889a 0x112414589f38fb2 0x1d042f249fb8bae)) (q (w 0x27fe37e89fd8c96 0x1f640c8835f09ea 0x143429987e30f9a 0x17342e585010a1e) (w 0x28063f98087010a 0x13cc37e853b13f9 0x143c2ed49fd8322 0x1f9c4fe87cd1407))) (q (q (w 0x159c2c9858d0fc6 0x13a4fec7f31402 0x261c4fd4a01810a 0x1fcc2c687e71402) (w 0x27ec29986329403 0x1fbc50085cd0b96 0x1fcc043808513fa 0x25543ee80670912)) (q (w 0xa444f949fb88da 0x18cc4f9c5d70892 0x2142e685cb0a66 0x261c4f94633810e) (w 0x18cc2c687e7009e 0x1fba027c7f3010a 0x1f4402786339276 0x25543ee846d13f6))))))) (q (q (q (q (q (q (w 0x13e263848900ce 0x1f2405b80a31361 0xa1c14989b90fa2 0x1fac23689e100cf) (w 0x12243f98955009e 0x10ec4d984e4930f 0x192c32286df0dee 0x10742f287410e8e)) (q (w 0x1f6423a87df0a82 0x21c04080af0896 0x12243f9849508da 0x25543ee804f0fd6) (w 0x13c4b187c8809f 0x273a027c9870fde 0x19160418081054e 0x18ca027c4c7009d))) (q (q (w 0x131c02787d1130e 0x18ce2a084e4809f 0x2642325c7090a41 0x5dc27446df86b6) (w 0x1c0c27847098692 0x197403147038e3a 0x9c4059826e8cbb 0x1f6617c86008167)) (q (w 0x1c6a4aac62b09a9 0xac44ec471b8e3a 0x117430180e505e2 0x24422042b18e42) (w 0xbe43ea82c70206 0x1361788065009a 0x1d3c37387530561 0x1ccc39787450e6a)))) (q (q (q (w 0xac624c841d0e62 0x2792390c2f104f1 0xfd424f80630b0a 0x13432c86010c06) (w 0x12c3f3864d0e7a 0x152c29d82cf05ba 0x1fdc2f285e90a9a 0x1cd431287430ea6)) (q (w 0x1cc439987eb0e8a 0x1dc3ae85d713c2 0x20c26a87df0f22 0x13c3f9846d010e) (w 0x10ac04688d0809b 0x1444e9837706b2 0x1c044a587e30ebe 0xd6c2f287470e6a))) (q (q (w 0x1fac3fb843f0a82 0x1fbc31686230882 0x13543f9846d009a 0x13602780870106) (w 0x17fc4d485711385 0x17943a0874f0e9a 0x1fac3fb85410932 0x1de3f9862d0c46)) (q (w 0x1fdc2f482cf0561 0x1fac3a286250e86 0x1fbc2eb89e10e62 0x11b402687dd00ee) (w 0x20c26a87df0fe6 0x19a026c04f010e 0x19e31687ef1382 0xa04040844d13cd))))) (q (q (q (q (w 0x1f72158c083009a 0xac602682b11382 0x1f3414786450f91 0xd6c4a587e30a12) (w 0x1fdc3ee843f0bbe 0xac43f7862300ee 0x17943a387350e02 0xa0403387eb0a82)) (q (w 0x11b43f984d5009a 0x1f7c02780870106 0x1f34289839c809b 0xac61ad843e80ef) (w 0x1802026c4890099 0x252c3f1464585e2 0x11e4026464d91a2 0x13623a804c8e67))) (q (q (w 0x16ba3a6c52f0599 0x1b04354475d8a82 0x1e4604e82608d53 0x1f562a089ff1295) (w 0x1d523efc52f08d5 0x1cd433347038e06 0x1bde39a86f68ccf 0x190e2d786430e2d)) (q (w 0x14cc4c3c23d0b71 0x26ce189827e9363 0x26e600e80210859 0x2706278895f09c9) (w 0x19621dec33f0779 0x52c22346598e7a 0xc6c26086149387 0x2766257861093a7)))) (q (q (q (w 0x7600e80210855 0x2796121859b0b99 0x279e2cd83150c25 0x24fa4a0c02f1281) (w 0x1c8c2e949f38c42 0x934179826e8e47 0x210a4fec28313f7 0x18842ed49ff85aa)) (q (w 0x28160a7831e9403 0x281e246848f00b1 0x180a380c8eb0e01 0x53c22048eb8942) (w 0x162505c14b1413 0x118c1068119119e 0x11fc2fb8a0d88ca 0x1540298560941f))) (q (q (w 0x284e0d3827e9423 0x285612683050569 0x157a50bc1a304f1 0x1c5a2aec55d00ae) (w 0x157e2d885e71212 0x157a37ec9f50df9 0x71c46d49f58a82 0x286e1b5843e9433)) (q (w 0x17fa50ec1e30589 0x10542674a1f8af6 0x288e2b386189443 0x1b12512c1fd0589) (w 0xd6c22246c58e7e 0x1bb43634a27814e 0x18d631a80048d8f 0x24e2514c5370bcd)))))) (q (q (q (q (q (w 0x1d0e39887450e86 0x195602586ed0ca9 0x18a49cc20103c9 0x154c02c46598cb2) (w 0x7541184a2b8aa2 0x1c2e3a2870a945b 0x1c32517c495099d 0xd41ce470d8e3a)) (q (w 0xe0e1c185ae9463 0x139a519c9f70c01 0xef251ac24f02fa 0x7c0c243bd87a2) (w 0x860108358803f 0x9220c2c02f0355 0xb406741ab810a 0x33601680cc819f))) (q (q (w 0x322065c02d0195 0xc446a40c9805a 0xe601580388493 0x57a01bc02b006d) (w 0x214125415f8106 0x91e04282468497 0xea1acc0870835 0xc41be403b8056)) (q (w 0xdee018837a86fb 0x255a1bfc03106fd 0x1fc206441b8062 0xd4600c8350881b) (w 0xd9a1b4c02906d1 0x9c0cc43678052 0x65e01381968333 0x5620bec01702f9)))) (q (q (q (w 0x1f411f415980f6 0x23562b4895c847f 0x12455c0271155 0x18ec00246398c72) (w 0x18f631e80048c77 0x12a002c63f0009 0x1944025463f8ca6 0x12e32b804a8ca3)) (q (w 0x18a329c65f00c5 0x19c409d40638cc2 0x4ee339813a8caf 0x95a0fdc69303f5) (w 0x1a7412b465f8d36 0x95e34f82568cc3 0x174a19dc6c30675 0x1c942e946718e4e))) (q (q (w 0x1a4e39485d28ce7 0x7ea2e9c72b0ba5 0x1bc437141fb8e3a 0x1a7637886e88d37) (w 0xcea32bc6f10cad 0x1b04358433b8de2 0x4ee360813a8d3f 0x1ab2358c74f0dc9)) (q (w 0x1d1437346ad8e8a 0x1b0e3a287228d83 0x1a32339c7350ce5 0x1cf432f468d8e7a) (w 0x1a3e39f868e8cbf 0x1982369c73f0da5 0x1cb433d46618e7e 0x18e639686388cf7))))) (q (q (q (q (w 0x18fa31dc70f0c75 0x1c3c329463f8e1e 0x1b5637686d48ca7 0x18a31ec6ed0c79) (w 0x1ad400240638dda 0x12e35a804a800b 0x4a016c02d0025 0x1d6c009406d80da)) (q (w 0xae01580128d6b 0x4a017c02f0025 0x1a400940318062 0x1ae035801280d3) (w 0x4a371c7930025 0x1e6c00946e58f46 0x1ba63d880128dcf 0x4a376c7970025))) (q (q (w 0x1ed400946f18f4e 0x1c763e280128e1f 0x4a391c7bd0025 0x1e7c00947258f82) (w 0x1ca63d580128e4f 0x1d2009c7b90025 0x2403a4007800e 0x2e00580748013)) (q (w 0xda01cc01b0071 0x6c01d40378036 0x5600a86b48077 0x1b8a00dc01b0055) (w 0x1db4372402b8ebe 0x1ad63b286e680eb 0x1bb2371c77b0dd1 0x1dc437846e58ec2)))) (q (q (q (w 0x1ba63bf870e8dcf 0x1c8a376c78f0e39 0x1e2c39246f18f0e 0x1c763b487268e1f) (w 0x4a391c7750e51 0x5ec27340138f06 0x9bc35083268e4b 0x93417982830322)) (q (w 0xbcc14183268d43 0x1ca628385de8e4f 0x98c1308209003d 0x9ca396c09d0e57) (w 0x1b0c27a84398872 0x3439647358322 0x1cf6062827a8e5b 0x1cfe14782830ff5))) (q (q (w 0x1cfc40882850ff1 0xee040803a8e8b 0xe623a7c17104bd 0xd5c1cc475b86a6) (w 0x21fc4c888388ebf 0xc143014761904a 0x150429d88808ecb 0x1db64b288268ed3)) (q (w 0x4023b8c53b09c9 0x14ec44347758292 0x180a3bfc4e50ef7 0x1db63b6878385f2) (w 0x110a066c14d0199 0x20c23c3c031005a 0xa2c3fc478b8a76 0xa543fd478f851a)))))))) (q (q (q (q (q (q (q (w 0xc9a3c7c78f1022 0x110a3c9c2f305aa 0x2a3cbc787068a 0x14c23cdc4bf0982) (w 0x93413741d783ae 0x1e8e33688a68f3f 0xfb41b480050d9d 0x1b0c3a840058052)) (q (w 0x1c92367c76506d3 0x14fc0fd47a78a7e 0x1e8e3d180f083f7 0x176a350c23d0d41) (w 0x3bc45d47ab8a0e 0x1ed615085dc8f63 0xb4411c81c903f5 0xc1c32741fb82f6))) (q (q (w 0xc1413842d18612 0x1b4636888a48f73 0x108420f80ed1151 0x1f060c889988f7b) (w 0x6e40db81630331 0x1f1605f827a8333 0x24da4abc23d064d 0x62c4544a378af6)) (q (w 0x107c3614a39831e 0x28f605f84409477 0x193a51fc9db09d1 0x180a520c7e10f5e) (w 0xa444954a438612 0x18e2523c2f9148b 0x29c2204a498842 0x22ba526c4951497)))) (q (q (q (w 0x11fc21448af8ad6 0x11a40478774949f 0x293c0918059119e 0x17cc10689b9141e) (w 0xef23bac47f0bee 0x15542fa48cf87fe 0x17dc50685f29373 0x14f629e8520941b)) (q (w 0x283e0058007005d 0x6e2528c0af0ff1 0x283a529c07900fa 0x269a52ac1a706f2) (w 0xbcc41c49a7937a 0x9c4526860294af 0x21ea52cc6a30ea2 0x228c2f34a5b8af6))) (q (q (w 0x1a8c35682b494bb 0x298600486f094bf 0x1baa531c0090d69 0x3ca532c4730c7e) (w 0x175a099c1330112 0x179a45cc1911172 0x3ca533c2d70a9a 0x3ce15982b704aa)) (q (w 0x1c923dcc24d0f71 0x4cc50a4a698a9a 0x179c0f782b294d7 0x22dc3cf41ef85ae) (w 0x19da536c1910bae 0x5242344a6f8ca6 0x11741e1845e94e3 0x29d618288c094e7))))) (q (q (q (q (w 0x82538ca7108c5 0x10a253bc33d0716 0x242452c4a7988da 0xd74381895294f7) (w 0x2424351435d8b06 0x29f61e884688e07 0x18da537ca6f02b1 0xf440104a7f8e4a)) (q (w 0x2a0e2128a81867e 0x1e7a542c18b09e5 0x95415a4a878322 0x15044ce84e69513) (w 0x15242f3499d9292 0x177a16bc2d70a93 0x22b44334a8b8a02 0x103402586dc951b))) (q (q (w 0x2a462b58600951f 0x10a2549c4890bed 0x13c26b4a958912 0x13e4bd8083010e) (w 0x25ee18385790c01 0x2a5e03f807d0b6d 0x26a254cc6f90ce1 0x283a54dc98b12a2)) (q (w 0x103254ec4b1095a 0x15c443b4a9f8db2 0x82550c5ff1352 0x198c2514aa3890e) (w 0x198e23a84288947 0x10a4215848714ed 0x176c1c98358954b 0x135c26883fb07ae)))) (q (q (q (w 0xfee3148489085e 0x116a553c69f0e95 0x21ca554c7410d62 0x17da555c48908ea) (w 0x113c42c4aad8c56 0x2ac61a48424955f 0x2ace227844b10c9 0x110c201c4030835)) (q (w 0x2ade24e8952956b 0x2ae6004800b0059 0x2aee1f88139114d 0x2af626d84dd0dd1) (w 0x16c255fc1450191 0x87410a89490dfa 0x1092560c5710a82 0x13942f2834908da))) (q (q (w 0x1c5c37b8ac39212 0x2b162a08a970e32 0x2b04563c6371575 0x18040fb834f0226) (w 0x13944a685e50bce 0x1bdc48488f709ce 0x150438c87170e2a 0x16ba564c0290ae2)) (q (w 0x15045648385870a 0x2b162b88ac50ae2 0x1bdc38d838309c9 0x2b142ff87530eaa) (w 0x5f21c1c5710a82 0x44c562c6550cfa 0x2a5c0fb8163079a 0x25244ce85e50bce)))))) (q (q (q (q (q (w 0x1c6c27384e5129a 0x1d5437b89c51212 0x15c42a087530ea2 0x2b261e3840c933b) (w 0xf242064acb87e2 0x139437c87490bca 0x16bc32c86d91596 0x2b0409c8541152e)) (q (w 0xfc41c180290c02 0x2b062b8899d0bfe 0x9e2563c029158d 0x1b141a84acb8536) (w 0x10cc1b346c5879a 0x179419886c50d96 0x1c5c37b890909ca 0xe0c1f88ac10e32))) (q (q (w 0x15c44ce85ff0a82 0x1b741c3840c8663 0x44c0fb804b0dde 0x139c2f38a970b5e) (w 0xf3449989090e32 0x1f5437f89c50032 0x267419884f11382 0x1c82198c5410ae2)) (q (w 0x2a642724383830e 0x1b2e1e083508d8b 0xfea377c3130589 0x57a1fdc11f0246) (w 0x1c8626684d70286 0xfec02c87d587b6 0x12242f985f7041a 0xb6c1e48a8e87f7)))) (q (q (q (w 0x26762f385e505ba 0x117c07880890875 0x1c6438b86e10d82 0x22944d7841d0cd6) (w 0xf9c1f583e914ca 0x26741e4806107ca 0xb6c16e82d50bca 0xcb2030c5410bce)) (q (w 0x1b6a044c2dd02ae 0x1c5a078c40d14fe 0x15ac27289af1266 0x1c6c03085b887cb) (w 0x8f43a887551212 0x2ac427240618a82 0xb2c113893887d3 0x5a40e7466b858e))) (q (q (w 0x4f426742198432 0x29fe47985d69273 0xb543504a8f8b5e 0xb1c0ff82cc8d43) (w 0x2b0636186a29533 0x1392566c41d0ce5 0x2b463a38acf8dee 0xe72569c33d06fd)) (q (w 0xf7c02c4ad58832 0x17dc2f982e705d2 0x9c23bac77508fe 0x16256bc2f31582) (w 0x22a256cc2eb05da 0x98256dc36306ca 0x2b7e1538add8146 0x17b62a682db0bd9))))) (q (q (q (q (w 0x1d02570c3ff08d1 0x15040094ae3937a 0x2b9e28985de95cb 0x1c9a574c49912c9) (w 0x8f40d84aeb847a 0x2bbe15485dc95db 0x2332578c44d0dc9 0x1bd42eb48cd8966)) (q (w 0x2bce20c839e8deb 0x185257ac2ff04dd 0x187c3084af78952 0xcac087832695f3) (w 0x2bee14081bc821f 0xeaa57ec6a904e5 0x18fc3594aff8666 0x2c061e685e48d67))) (q (q (w 0xc3413881370c05 0xc362bf8658826f 0x236a581c46d0bd1 0x246c2514b058ad6) (w 0x14242ef4b078c06 0x78418a82cc9613 0x2c3611783209617 0xb32587c3f109e1)) (q (w 0x7c41934b1183c2 0x2c56316893e9627 0x184258bc2e504c9 0x15a42d84b198966) (w 0x2c760c3827e9637 0x179c58fc9090d71 0x8ac0c24b21864e 0x18642dd86149647)))) (q (q (q (w 0x2c9611181aa8b77 0x4be09781310c05 0x2c9e2ce84bb0c31 0x68c50b8b250379) (w 0x2cae30e86149653 0x184a596c4990c05 0x8cc2e44b2f8626 0x2cce2bd86009663)) (q (w 0x9fa59ac3310025 0x127c3014b37818e 0xb7423885e89673 0x3b417b813a9677) (w 0x2cf624c89a881db 0x179a59fc1450195 0x184a5a0c54d05b6 0x143c4724b438c3a))) (q (q (w 0x2d1e063827a968b 0x22ee0bd81791175 0x7a5a4c61f0be5 0x2d2e1308265054a) (w 0x40a5a6c61f0bed 0x18ac2f94b4f8236 0x6aa5a9c48916a3 0xf441dd4b55840a)) (q (w 0x2d6624c85fe96af 0x825adc4490dcd 0x46c1644b5d87be 0x7432d411b824e) (w 0x155600e85548593 0x120a02cc01d00b1 0x742ad4483803a 0x196e00e89808ab7))))))) (q (q (q (q (q (q (w 0x281a4c0c01d1455 0x743cb4a07803a 0xc600e80308f2f 0xba3c3c01d0f0d) (w 0x74036402f803a 0xb600e802c80db 0x1aa034c01d00d1 0x74507406b803a)) (q (w 0x28ae00e8a54941f 0xfea506c01d1419 0x744dc43fb803a 0x295600e8ab89373) (w 0x2b6254ec01d1539 0x743ba4ab9803a 0x1dd6167832c803b 0x20f256cc23b0c9d))) (q (q (w 0x2012543c85f150e 0x9bc1388191015e 0x1c372426f950e 0x2d7e3e480090016) (w 0x40a570cae108c9 0x262a5b0c09d014a 0x13b25b1c5d71196 0x229a5b2c019002e)) (q (w 0x180448d812f042e 0x1c005871c96cf 0x265a3e8c7d10012 0x106426649978a96) (w 0x155417685f696d3 0x17cc174855a96d7 0x4343d14b6d8bee 0x43622f845b026a)))) (q (q (q (w 0x281c2ad82e70be9 0xba09acb6d091e 0x13fc26d80b909ba 0x29223d1c37311da) (w 0x49c02c4a49883e 0x23cc2d84b6f87c2 0x1d5a5b8c23d0bae 0xa9c01b4b738d3a)) (q (w 0x142447e4b75854a 0x1c4e320871296ef 0x1625bcc20d00b1 0x97c5bdc2e105c6) (w 0x97c0918b7896fb 0x2c8c13d4b7984c6 0x174421c4b2384fa 0x2dfe29a851e8873))) (q (q (w 0x209a5c0c2e50589 0x28c4e64b8385aa 0x2b4c1cf49cd8852 0x1344e64ad3873a) (w 0x2e160518428939b 0x28be0438083145d 0x38c070808d019d 0x95e31d8256819f)) (q (w 0x20c0408065019d 0x10741b48b2c80cb 0x1b0c35188c0819f 0x18ee1a08b5c86d3) (w 0x11a25aec3410041 0x2c7c1944b8781fe 0x2e2e316804e9713 0x19344d7835b00ed))))) (q (q (q (q (w 0x1d4c3aa89c50e36 0x21c0408a2f1352 0x13421283410042 0x1fac2b4853500a2) (w 0x24743e640779716 0x1dc44998717135e 0x1dc3fb861b0fe6 0x1f9c4dd85350ad2)) (q (w 0xd040108349009e 0x1f8c028804d084a 0xaa03bcb8b0fd6 0x1dc326c4e1013a) (w 0x13421283410852 0x1dc04e88d080ef 0x9e203bc04d0852 0x13c015860d02e6))) (q (q (w 0x10a43e480650132 0x1cdc2eb844d0502 0xd242a084e50df2 0x1dc3f787dd0682) (w 0x1fac312804e80cb 0x15044c1406580ca 0x109425780648f93 0x137c46e802a80cb)) (q (w 0x232c1f4498389c2 0x2a6c3f580670bae 0x13c21283490a76 0x1fbc03287f7092a) (w 0x13e4c187e700ee 0x133a032c53b09cd 0x13e0438083009e 0x13a033c0ff0595)))) (q (q (q (w 0x554194404d809a 0x1fcc3998424809f 0x27343f74083809a 0x2bec5b1498380ee) (w 0x21404087eb0a2e 0x2d424ddc0770fde 0x1fcc39984e50a66 0x27360418349009a)) (q (w 0x1cdc2eb829513bd 0x14443e689cd0df2 0xac0b881731376 0xe2c221808d11a2) (w 0xd041a480770fde 0x10a4028808316ba 0x1f9c02687f30e66 0x1732015c9830fba))) (q (q (w 0x13c43fb85670c3a 0x1fcc0438085134a 0x1cdc4f44085809a 0x1f8c1ad8085118e) (w 0x21c040839d06e6 0x1fbc028808316ba 0x14d44e0407780ee 0x1f8c03b87eb0ad2)) (q (w 0xac1ce835b06e6 0x21c04089830fba 0x1440418b5d0692 0xd04214864d0fce) (w 0x1343f987330106 0x1360fa83268057 0xdf2028c34506fd 0xee42314077868a)))))) (q (q (q (q (q (w 0x20e17f88c08103 0x179a042c2db064d 0xc0c09d408785aa 0xc042c286008277) (w 0xd1625784ce83eb 0x15221bfc23715b1 0xa1c13a438b85b6 0x193615085de8a93)) (q (w 0x24a2399c1110651 0x17ca3e6c2ff050e 0xd0c1be47dd8a9e 0x15ac51989ae8687) (w 0x1f9e38084f28fc7 0x1fbe17f87eb8322 0x7a3f9c2910bad 0x234613c87f782da))) (q (q (w 0x139c167817704bd 0x180a494c53b131e 0x7cc11f49838606 0x1cc449984e483e7) (w 0x180410e84f29377 0x15044c3421d8b0a 0x16263898588939b 0x10920b1c16309cd)) (q (w 0xa942ee471386a6 0xcb410a823e93bf 0xbcc4cf42158652 0x27a60ce8278933f) (w 0xb7a517c0a304c9 0xb942fd42df8d66 0x28ce0b7801e8d67 0x98a54dcafd0e0d)))) (q (q (q (w 0x2bee0518ad98546 0x9f2575c2d515d5 0x9e257ec0bf0532 0xc143cf4b518626) (w 0x283e0048a0e9717 0x2cfa4a0c02b1281 0x2c3714b3f8122 0x2e360158009000e)) (q (w 0x2e3e1cd83f9073d 0x2afa55ec4d91579 0xff41a14abf8122 0x1b2e19986ca8687) (w 0x1255dc0291575 0x1de45204005866e 0x28e60138a389483 0x22ea56dc02915b5))) (q (q (w 0x1fc07848bb802e 0x169403985a681e3 0xac08b80588b4b 0x20e14280828b4f) (w 0x9fa1f2c53507c9 0x1c3e8802f005a 0xac260879b0012 0x283e0158a0e9723)) (q (w 0x283a5c9c0c70881 0x52c124422d845a 0x2c003870e972b 0x16a25cbc02b0012) (w 0x167c3094b99845e 0x2e762ce86109737 0xc645cd4b9f897e 0x2e860cf82789737))))) (q (q (q (q (w 0x29525d1c0bd0881 0x18425d2c02b000e 0x2e560158615172a 0x21125d3c0910201) (w 0x52c18e4ba98a82 0x2eb657185e49757 0x1e0a5d7c57b0fdd 0x2ece0438bb192d2)) (q (w 0x235a4e0c57b1381 0x27bc4c24bb58742 0x2ede1ad89a493df 0x2ee63ec8969010d) (w 0x18525ddc1c70a41 0xd642664bbd8c46 0x30e0618068977f 0x18422e7c5110b9d))) (q (q (w 0x2f0e2598bc18b32 0xc9a5e2c2870bad 0x256a5e3c2db0476 0x247c0434bc99212) (w 0x2f2e20c84ce923f 0x12b45e6c36f087d 0x2f4607b82ca979f 0x1bac453849f08e5)) (q (w 0x44c0fb863f0c6e 0x26142c084e7132e 0x57a239c98f0a76 0x5145d346eb823a) (w 0x2f4e2d18618974f 0xdec5eac00f0195 0x2f66062827e97af 0x2dae0158b6b0be5)))) (q (q (q (w 0x2ce17982870165 0x181630289c709e5 0xac243848b00b1 0xb14114861897b7) (w 0x2340644bdd862a 0x298a5f0c44117bf 0x21a531c02b0016 0x82c1334b1f963e)) (q (w 0x49c1774be3841a 0xac5bd4be58412 0x2f9e316893096f7 0x504222838d09a9) (w 0x1844117831d1756 0xd621c6c4af129e 0xf6626884d507b2 0x2232066c43d0199))) (q (q (w 0xf842164bab85fe 0x8b413f4be987be 0x2c530422d8c26 0x82c1324a618056) (w 0xac55c85f517d7 0x2fbe312894e97db 0x8a416681190205 0x10fc2028ba517ba)) (q (w 0x12bc06280c70c32 0x47c56e4405920a 0x120423e805897bb 0xc427f44818056) (w 0x283c003800b0012 0x2cb44494bf18056 0xdc427f4bf390e6 0x2fde281859517eb))))))))) (q (q (q (q (q (q (q (q (w 0xb2c1628147169d 0xb2601582c8969f 0x1622aac02b0aa9 0xac12440598056) (w 0xe601580388493 0x120a01bc02b006d 0xac2ad44838056 0x196e015865a8ab7)) (q (w 0x281a4c0c02b1301 0xac3cd4a078056 0x2e015800a8f37 0x22003c02b000d) (w 0xac51540098056 0x28360158a0c9457 0x26e21fdc02b07f5 0xac52a49b98056))) (q (q (w 0x2a760158a9c94ab 0x7255cc02b1571 0xac5b6401d8056 0x4d6015813496db) (w 0x2de25bec02b16f9 0xac5ba4b798056 0xae0158b6e96eb 0x2bd25b7c1d90589)) (q (w 0x626141824f0312 0x132589c1f71625 0x14ec325404d83f2 0x18ac09a41f9931e) (w 0x97c4ee8264826b 0x277617f882a8c97 0x40a5fcc3a30c9d 0x13425fdc2cb028e)))) (q (q (q (w 0x168c30945c38b86 0x604175826497fb 0x124c55c8aac97ff 0x2d4c249c5590ab6) (w 0x30062448b48955b 0x17cc601c5591571 0x5fc12f4c058bee 0x30264848688980f)) (q (w 0x302e2bd89d71331 0x17d42f984911571 0x28062868a00981b 0x196e32d8c031819) (w 0x1fea601c293100d 0x2de2607c293050e 0xa7c2ef4b79852e 0x187c4a74c118a26))) (q (q (w 0x2d362448b4c929f 0x118c07b83b500b1 0x16fc1074c1388ca 0x157410745c58b8a) (w 0x40c1db85c50496 0x92e039807100b2 0x2e9260ac1a304f9 0x305e4f386130b32)) (q (w 0x1862186c5810619 0x1e6c2234c198626 0x16842d18ba48f37 0x242e48586889837) (w 0xb260ecbdb0851 0x2e8260fc4dd09b6 0x80c0d54c21852e 0xe720d5c1c30382))))) (q (q (q (q (w 0x13dc2234c23806e 0xa5c60a4bf197e2 0x1c0048722984b 0x47c0af4c278016) (w 0xde400380309853 0x8f42af4c2b86ee 0x30be0aa864e985b 0x91a618c297142d)) (q (w 0x17362e685c7040e 0x6e2619c0c5088d 0x2261acb130472 0x30de203814f045e) (w 0x30e6003800b0dd9 0x30ee0a78407045e 0x307a61ec2230b95 0x31064768c3f818a))) (q (q (w 0x2cda61bcc371875 0x2f6460f4b378636 0x31c60d4c3b84fe 0x310e1bb80309837) (w 0x2be25fac5a117e9 0x131c2124c458966 0x31260cf827e988f 0x2d0a625c3410849)) (q (w 0x2a9c15a4b438b36 0x306c1248444954f 0x92630a86110636 0x1b25f8ca5517e1) (w 0x182c26e8bf109b6 0x9fa5f8c3190636 0x284c621879b005e 0x2fc430c8bd31836)))) (q (q (q (w 0x186427e8bd88f37 0xc6c61544fd9866 0x3461984fd0632 0x13f43cd824889fb) (w 0x168c3078b908493 0x1e5a27ec249097e 0x184c18c84dd14aa 0x92425f84c109fa)) (q (w 0x1c18c822c89fb 0x12fc26084fd018a 0x6a461d44fd8492 0x13f43068b910f2f) (w 0x1862124c249097e 0x196a27ec31b096a 0x140c3d1461d8c3a 0x1e6e08c81048cb7))) (q (q (w 0x1ec23d1c29112ad 0x2f45d247b181d2 0x284e0c1826692af 0x10a41ee8a071572) (w 0x20aa52ac8990146 0xef42344b91887e 0x2461c4bd395c2 0x13cc47a85d697b3)) (q (w 0x52c0a282cc97e3 0x2f465bd8bd09837 0x110c615c4490e45 0x1b45308031005a) (w 0x92a619c06b00d2 0x17ec317851302e2 0x119416082bf01ee 0x2d8a61cc3af001a)))))) (q (q (q (q (q (w 0x28c3754c3b850e 0x1c41fb8663099e 0x310e25d84630976 0x118a626c3930999) (w 0x25442724c4f894e 0x1332629c60318a3 0x11841fb80211872 0x445708c4f075e)) (q (w 0x112c4074c399886 0x215262ac85b1887 0x21a262bc87906be 0x315c4e04c5598aa) (w 0x223443c888110c6 0xa9412f49c18ed2 0x31661528c0698af 0x220a62dc6250999))) (q (q (w 0x232c3bf4a5b94b6 0x2ccc4a8877098bb 0x2546441887b111e 0x144426681810495) (w 0xebc1fb802100b2 0xb04008800d08c6 0x2b8415f85fb01ee 0x1dc4447424b9872)) (q (w 0x129c12543f79106 0x222c4c588848497 0x1540808ae09873 0x92c008800d0042) (w 0x45c0804c5f80e2 0x318e198884498c3 0x40408a84a7099d 0xe4c038800d15c2)))) (q (q (q (w 0x2242125c24b18be 0x23dc39b86030bae 0x224262fc6f30df2 0xb544fa495192a2) (w 0x2092632c23d0ad2 0x224c62e8c678fe6 0x223461d883898bb 0x303c2eb4c3b910e)) (q (w 0x221429a888a98d3 0xc5c0044c6b8ed2 0x12a42314c6d862a 0x192638c3bd18df) (w 0x11244344c738dee 0x2f4c630842898eb 0x31de270806f001a 0x31e60a7814708c9))) (q (q (w 0x215c432844b1015 0x20c4632881098f7 0x112c4064c65904e 0x216463fc86718fb) (w 0x31e463b80089903 0x23e46344c778496 0x216422488669907 0x1cbc48b877e990b)) (q (w 0x245e6078c6918be 0x245e48b8c831125 0x249a641c92d1789 0x2e1448b4c87850e) (w 0xbc41a484dd12a2 0x31e4004830f062a 0x92c1de8463092a 0x31dc5e982bf0bf6))))) (q (q (q (q (w 0x32262ec874e922f 0x14342e583d70041 0x32360c0820e9917 0x316428c835700b2) (w 0x13740088c891916 0x88c113822f122e 0x245e982bf01ee 0x138463b824b18f2)) (q (w 0x15402b82ee8497 0x1dfe3bf8892922f 0x179a63bc3311111 0x23c6304c898ed2) (w 0x221c4c5888c9917 0x24b42eb83f69317 0x317c3bf86030ea6 0x1bcc47088d487ef))) (q (q (w 0x1dfc434887f10b6 0x22f262fc887111a 0x1c0094c8f8322 0x324e64584289923) (w 0x211264acbd3028e 0x325e421884716c6 0x221464cc57b10f9 0x327604880ca9937)) (q (w 0xc21bdc33d06f5 0x10fc5d280c506ea 0x314a650c441193f 0x314e5cb86e90a76) (w 0x2242651ca8108c5 0x3296434885b0892 0x329e1de833f00d9 0x129c5ec800b18a5)))) (q (q (q (w 0xbc41a4830f0626 0xd040354c53892a 0x31e46298c6f0642 0x329c23182bf0bf6) (w 0x32541258bd301fe 0x3256039831c98a7 0x20f4654c44d0ff9 0x221c29b888c9957)) (q (w 0x32be4e389a4995b 0x2a1e4158a87102d 0x20dc43e87c11045 0xffc5c34cb1910a) (w 0x329c2314cb3800e 0x271c5994ca79186 0x223c63b887a996b 0x23740354c779122))) (q (q (w 0x32e61258341196f 0x12a465dcc9308c9 0x32e463c831f18f2 0x14c41608468997b) (w 0x5dc2e28012997f 0x17161f484e90a82 0x1cdc5e286230de1 0x14ac30885c50df2)) (q (w 0x118c1a483130fa2 0x17ec5cb8c1303ba 0x1b463c8465057e 0x32f4461808100d6) (w 0x2bc2295c24b18a6 0x14342e2ca61170a 0x13645c683310026 0x1114391852b0dda))))))) (q (q (q (q (q (q (w 0xafc54085fb172e 0x1ac036802d0062 0x204461846508c6 0x31e465e8c530496) (w 0x309a578c4a90a57 0x27144ae8cc18f0e 0x13645c686070ea6 0x101c61b800b0dce)) (q (w 0xbc45408cbf0ace 0x181e63c8cb3092a 0x171261bccb30f0d 0xcc45c645c580da) (w 0x171428685070026 0x1bb43878c370e46 0x92c303835300da 0x14ac65c8cb318a6))) (q (q (w 0x92e5788c79197a 0xba415f8a7d00b1 0x32f412585fb05ce 0x14ae5bd82648497) (w 0x208a2e2c22f1879 0x20dc43e888f14da 0x138403446079092 0x51c04980688e1f)) (q (w 0xa641314a6d8296 0x20f405787fc94fb 0x30de14b826295e3 0x2e9245cc28b1171) (w 0x12dc5d24c3d8296 0x82629c8ad11da 0x257c3e04cb38a22 0x89c111820e8f83)))) (q (q (q (w 0x92e23a824a92bf 0x32e643c857b1101 0x32e42b8856b10ed 0x17a44c289fe9973) (w 0x841ee8c6e997b 0x1c41de4c6f9502 0x181a65fc4631976 0x208c41b828b05e6)) (q (w 0x1332303c849111e 0x330e254862508ea 0x330a080c0070201 0x16ea637cc6f0726) (w 0x2542661c24b0952 0x25464238835060a 0x2122662c2f91085 0xf742314cc785f2))) (q (q (w 0x32fa664ca810042 0x1e2c2724ccb88ea 0x333e3b88842999b 0x224c3bf88a31309) (w 0xc146674cd1910e 0xc1441b4ccf999a 0xa2c40e4cd39092 0x9fa666cccd0ee2)) (q (w 0x11a45d381010352 0x2e9c624810099ab 0x12ac66a851b08d2 0x333a080c4a7077a) (w 0x175c66987311266 0x2e143c74c4987ee 0x31443b2478f9892 0x220c44788350a76))))) (q (q (q (q (w 0x1254652878f108e 0x11243ff478f894a 0xa1c44a4c519002 0x141465289511892) (w 0x8402a81010f1e 0x11d424a824b0692 0x4066618ccb094a 0x17fa3c7cc5d1121)) (q (w 0x24cc47b87711932 0x175c66287310e5e 0x32c13d43f787ee 0xfdc140872d170a) (w 0x12943c784950692 0xfde1a484750956 0x21ec3b8857b12b1 0x12541fb8883111e))) (q (q (w 0x13d21fbc3490f1e 0x1b1447088b50872 0x93437981910516 0x1dec43f88251072) (w 0x224443488930efe 0x1bdc666428b9096 0x31243b686070ea6 0x1f043b844398516)) (q (w 0x2084447883510f6 0xfdc14584391106 0x129408085030a22 0x92c1a48ccb092a) (w 0x52464541019986 0xfde5e98a4f0517 0x40421cc47f197e 0x32ec047870e8203)))) (q (q (q (w 0xa2c23446c588ca 0x1384016477f88c6 0x1f06221878f818a 0x1ad403a8a470de1) (w 0x125404e84e10dda 0x40463784291976 0x1d425586c480eb 0x2fc203ac1010852)) (q (w 0x3ec38741018322 0x1b163bf842881f7 0x11d403a8cb307a2 0x254617f882680eb) (w 0x10a24acc4010779 0x11d465f8bd30516 0x293e1988832948f 0x3272624c18304bd))) (q (q (w 0x67c13c827f053a 0x24319801298bb 0x2f62319c007172e 0x2e5c5c68009166a) (w 0x4f465d4b35800e 0x31be2328393099e 0x326623a84a91992 0x291a64ec4751975)) (q (w 0x138465b4ca589b2 0x32742538ca5166a 0x1d45238c9908ea 0x11941c9893880eb) (w 0x11d403a84ab1992 0x24e6155872a80eb 0xb221cc43900e9 0xed455c408d811a)))))) (q (q (q (q (q (w 0x10e42fd86630efe 0x1b0a03ac07508fe 0x93441a4439849a 0x32661798832948f) (w 0x2a1a64ec1a504fd 0x2a1e41e882b05e6 0x742652c58d0c2d 0x32ce15c82b50436)) (q (w 0x1192627c3b7189d 0x97a65bc4ab01f6 0xbe44204cbb852e 0x295e52b884a997f) (w 0x32fa048c0910059 0x330e3018cc50af6 0x20ea662c1110659 0x11344264ccb85f2))) (q (q (w 0x118a628cc511566 0x6444fe4ccd894a 0x333e2b887d893fb 0x25a634489690fb1) (w 0x1a225dbcbb7087d 0x188c57b4bb19762 0x3356179882e95ef 0xa6c13181710e55)) (q (w 0x92c57b807499af 0x2094350883899b3 0x336e425887f111a 0xef466ec0711915) (w 0x2cd25e9c77f17a6 0x32dc62784e100d6 0x27423a8cd917a6 0x2a043bf4bd38cc6)))) (q (q (q (w 0x11d45e9850d0eff 0x1dfa5e9c0750cc6 0x11d43318bd30a0e 0x336c4494bd380ea) (w 0x33662b887ee989f 0x21f44458823106e 0x1b40348b3499b7 0x18a42f94cdf80d6)) (q (w 0x1d603a8bd308fe 0x217a5e9c4a918b5 0x20d262dc8510892 0x2ebc4154ce185fe) (w 0x2ebe42f881710c2 0x2072671c21d0c9d 0x1dc2672c8830fe6 0x5dc27649a19342))) (q (q (w 0x33a64848c8899cf 0x329a675c569135d 0x7740ec8cdf0952 0xd5c5bd8059058a) (w 0x33b604e80a50a2a 0x1bb424a8295146d 0x329c37286e30d6a 0x7740ec86f10dd2)) (q (w 0x2f4c5bd8059058a 0x2e141c983570a22 0x10a4676809d014a 0xb1412c81bc8dc7) (w 0x240ef819b0486 0x30ac373419b82fe 0x3334253819b0de2 0x146c01c8cc914e2))))) (q (q (q (q (w 0x2e1467686e31502 0x1c8a371c429013a 0x314c37886e5089a 0xb1c0ea81d901fa) (w 0xd5c5bd8059058a 0x10a404e80a5170a 0x30cc37341d58dc6 0x10a404e81d509ba)) (q (w 0x92c03a86b30dc6 0x1645b78cde83ab 0x1b8e1ab850d16f6 0x8cc62f8cb90abd) (w 0x31ac0b981bd1382 0x1c8431685191902 0xb14167825d04b2 0x1acc270800903be))) (q (q (w 0x18b439041df8072 0xf5c25381df19be 0x846648a71199a 0x1acc1a486e31502) (w 0x92c57b8b8500ea 0x754331809d014a 0x4c1f286ec83bf 0x142426e86b5157a)) (q (w 0x2bdc04e81df0a02 0x75412583490cc6 0x2dec512852a83ab 0xf74211848103bf) (w 0x1d603a824b03aa 0x14820eac1e30599 0xbfc417424b8e16 0x1ad65d588328abf)))) (q (q (q (w 0x1b8e445856b1125 0x20c2372cc4310d1 0x3dc02c46e985fe 0x1c8e231846507a2) (w 0x20724e0ccb90bfd 0x17e2512c81b0af6 0x11843a64a378c56 0x1d3631089e688c3)) (q (w 0x225a538c9651061 0x26a435a4897850e 0x17fa55ec60314e2 0xd0403a4af79986) (w 0x17a41e785e680eb 0x2eae29d884296df 0x29c22e1c5c3099d 0x208a5e9c5ff0af6))) (q (q (w 0x23244fe4c2b935e 0x9061208a2c9867 0x9e2516c2f914ad 0x3f42354c538532) (w 0x26944414c5f8016 0x89c0f24cc390f6 0x1202676c2c70596 0x11d42124cef9532)) (q (w 0x1c5ad8c2699e3 0x29825adc0090016 0x33bc4614a61800e 0xec402c4cef81fe) (w 0x33ce232846301ee 0x180267ac4810859 0xc3c004496d92da 0xb9c2414cf78622)))))))) (q (q (q (q (q (q (q (w 0x21641af886685cf 0x33e624084648907 0x1802670cce11121 0x15c42af4cfb9972) (w 0x33f630185ff0d6a 0x119e23385290595 0x14a6165852908d1 0x193a67fc4751709)) (q (w 0x29467a4d0182ae 0x11ac23d8ba699eb 0x10fc220834308c6 0x2dc0164343894a) (w 0x2e9e16a8c2c816f 0x10b2616c70d0ea9 0xa4c3fc4d03813a 0x245c65d4d058522))) (q (q (w 0xe144f14d0796f2 0x1d1c3a489c50e36 0x2ed423143858ad2 0x109a5dac98508da) (w 0x1d40af839901b2 0x170c2df813d022a 0x240c20c847516d2 0x1c2c4848bb4884f)) (q (w 0x2ed623a8b688b87 0x147c292853f0431 0xeae33080010756 0x16fc29fc0750849) (w 0x34263158b688cc3 0x342e09e811502bd 0xeae369868f0755 0xab4157898f198d)))) (q (q (q (w 0x10dc19c8366855f 0x73c29e433987e2 0xabc1b3c3ab0092 0x1a3c36683390d86) (w 0x24240138abb0cba 0xabe09c83f10e16 0x114415785c30fe1 0x6440c78937092a)) (q (w 0x1cc42bd8bf10316 0x2ccc39b88c7134a 0xabe2eb872f11ee 0x1f6419c83670d85) (w 0x2aec32e868f0d9a 0x6440c780270af6 0x4e41f8870b0316 0x4d43e943679666))) (q (q (w 0x269415783670fb2 0x1cdc39788c711ee 0x175c5f889370e62 0x24a2157c57b08a2) (w 0xaba1b3c9331212 0x2b1a157c3810522 0x2ccc0fb83cd0226 0x26144c789a5043a)) (q (w 0x231c47b80650ee2 0x1cdc39789331212 0x10fc40b43ab8e62 0x1bfc4d2835b0866) (w 0xeac2eb828106ce 0x12543e587631046 0xce40b586c28757 0x197434086cd032e))))) (q (q (q (q (w 0xfc4180813900c6 0x23dc4d28b331312 0x1cc439b872f118e 0x5ae2bd85d717e2) (w 0xa4c3fc847f1709 0x1e641d5816b0673 0x1b4457f416b8f96 0xf340fb811307da)) (q (w 0x1943b8898f11ae 0x24243a986f713de 0xeae2ff87510e16 0x26941d583391045) (w 0x17fc49b8753138a 0xabc3b187cb02d6 0x146c1c084510af6 0xabe1f78afe82d7))) (q (q (w 0x148c2c082d5039d 0x1a4436b82af11ae 0xf3408986550096 0x26144c781f702f2) (w 0x242438580650ee2 0x14ec3bc87e11266 0xa5467f88048673 0x11fc35943ed8bae)) (q (w 0x32fc48a80f70ab6 0x18ac60243f185e2 0xce443e843788f2 0xce622883ed0e62) (w 0x17fc30183030619 0x2264402430d914a 0x1d4c49685d7052a 0xd241e68113061a)))) (q (q (q (w 0x1dc44c2898f02f6 0x1f84499890900ca 0x1fca0bdc7790f5e 0xfc452242958e62) (w 0xce414a817b10fa 0x28ca0b5c16b1036 0x275403a417b83fa 0xc3667882958692)) (q (w 0x339419cc7311266 0x8e4042416b82d6 0x8e61da83e2810b 0xfb6014802709e9) (w 0x24cc2a58b0109c9 0x1ccc2f443f19212 0x1924398890905ba 0x77402c453d8e76))) (q (q (w 0x1b461e784e48d9b 0x1b5e0c7858509e5 0xb1c16280f70d99 0x2ae42fd46cd96f6) (w 0x1dc61f384f08e67 0x318248ac00714c5 0x204681842d01f6 0x1f419540fb88ca)) (q (w 0x1d4678492980f6 0x135c08e866293ab 0x120405284289467 0x26042408a3294c7) (w 0x27542a985bf0b82 0x32320b5c16b1467 0x12046094ac783b6 0x29a44518b409603)))))) (q (q (q (q (q (w 0x160c1b284f09147 0x32361ad8cc298c3 0x1d444cc83831665 0x271c66143838dfe) (w 0x1fb43c283ab0bfe 0x271e43d88830af6 0x1bfc661835b084d 0x220c43d857b0b86)) (q (w 0x109e22889c7092a 0x109a294cb7b0a51 0x5ac447851b1466 0x109e24a8bb482d7) (w 0x83a0b5c43702d5 0xb8412281dd0306 0x28ce5e880588a37 0x125423a851b1825))) (q (q (w 0x47c2694bd182d6 0x260407b848108ce 0x2f442df85c10aa6 0x1a2442040f7892a) (w 0x20465b8c92823f 0x3dc24a84751206 0x1ebc239885081ef 0x2d942bd857f0fc2)) (q (w 0x24cc24a853b0b86 0xb8462444679212 0x1794236846288e7 0x2a0429986f90e92) (w 0x14446788075052a 0x2032269c49502d6 0x134c42c844f19fe 0x146a269c16b0a22)))) (q (q (q (w 0x32ec670451b8aa6 0x66a2e1c2e10306 0x22642d38039075e 0x118c21680fd0de2) (w 0x120467c8cf30e46 0x18041788cef0b86 0x223c24a84670ea2 0x211a0cdc87b0af6)) (q (w 0x223c29d819b1772 0x3dc441887b0af6 0x3de0b5851109a6 0xb0467a852900e9) (w 0x12043668a3300b2 0x66c2a8853e8337 0x66e0b5851b0902 0x180a1d7c6f70619))) (q (q (w 0x1d4a233c5111996 0x66c23384d3875e 0x20f2233c0f702d6 0x144422483430f06) (w 0x33345408cf08687 0xd0c0b5452988ea 0x134c0cd80f708ce 0x211c26987828687)) (q (w 0x66e1a180f70336 0xd0e0b585110a51 0x15ec2ff83ab195d 0x1dbc3eb88530757) (w 0x1dcc3ed83aa88cf 0x44410a43ab90c2 0x119c22483aa8a53 0x66c1a18c8518b6))))) (q (q (q (q (w 0x11440b5851101ee 0xd0c4e3888e8687 0x3de22880f70336 0x3dc23c854f0a7d) (w 0xd0e54184628337 0xeae23f866116d9 0x11fc0b585110685 0xfdc212416b81ee)) (q (w 0x66c23f816b0756 0x16440eb40f781ee 0x24cc14a416b9302 0x89e11382c68337) (w 0x137c27080670dd9 0x33c21d5c48103ba 0x212a1fbccd10692 0x11b41fb86890756))) (q (q (w 0x170426643ab9126 0x1d1c1d5853f0b7e 0x224a1d5c0f7075e 0x138437643f79606) (w 0x221c26f83f71186 0xfde44982cf131e 0x3ea233c18717e1 0x179c236853300ea)) (q (w 0x263c44383f70bd2 0xebc3a383ab059e 0x3ee21b80f71126 0x319a1d5cbe300e9) (w 0xce607b88910672 0x3ec44884a518e9 0x3dc19c851110b6 0x218c198886681ef)))) (q (q (q (w 0x222c667884881f7 0x2941c987208673 0x11d467f8663084a 0x3dc3178515075f) (w 0x22641d5848087ef 0x12021d5cb850146 0x105411c443797c6 0x11e45b58ab90bde)) (q (w 0x11e42aa80750bf6 0x1be439b8c688473 0x15840c182951976 0x1d41ab82390bde) (w 0xebc3318cf1014a 0x3dc28a851719fe 0x32341cc429587ee 0x1bcc20a83df11c2))) (q (q (w 0x5dc0c184e700b2 0x8e40298a62875f 0x8e607b83f70a2a 0x145428b81bb075d) (w 0x284444488830a6a 0x6ee07b83f70bf6 0x5f457f86d50cf9 0x16bc1e38b1307ce)) (q (w 0x139c66189bf0a3e 0x1c2c38d864909ca 0x1d543ac86f7138a 0xa1459987530ea2) (w 0x21ec2b8883519c2 0x32ea1d7c8830a6a 0x6ee07b85170376 0xb9442384d30fb1))))))) (q (q (q (q (q (q (w 0x11e443d85710376 0x202c11c83af07ee 0x6b414a888919fe 0x6ee07b851708a2) (w 0x209a14ac5550bf5 0x6f21d7c7d912e2 0x175a269c209040a 0xb242fb453f8526)) (q (w 0x2cca164c555090a 0x4b40ac44858d7e 0x203c1498b62825b 0x22446788b850692) (w 0x8e44438479111a 0x3de0dd80f707ee 0x15d427982130b61 0x2f120ddc8c70e36))) (q (q (w 0x2e401642139216 0xfde45a82748473 0x19a2a8c4a90c21 0x1aa033c0ff0fbe) (w 0xc6430945bf89c2 0x166418e86168b83 0x26f22e1c07100e6 0x16ea135c4f504d6)) (q (w 0x2d456d45bb8626 0xc4c60b822c816b 0x19864fe88348bdf 0x1a235fc3df0849) (w 0x264236ac31719de 0xd7c376c9fd1192 0x1986330887a8de3 0x1862391cba90bc9)))) (q (q (q (w 0x24572476f828e 0x255c22047df800e 0x17a416a8ba88fc3 0x52c07048c98bca) (w 0x2f143e848e18282 0x2ce12680b29217 0x20f24abc9f909e5 0x16a24dfc83b0892)) (q (w 0x1b424e3c07100de 0xd944f146d1879a 0x278e18c861886cb 0x19e24fcc0711929) (w 0x27f440f46798d1a 0x298e43c8a339066 0x2b9642289af1025 0x2bfe11b857513e9))) (q (q (w 0xb5404382f3154d 0x11fc5064aa7849a 0x208c3788836941b 0x216a378c84910b2) (w 0x322581c8530af6 0x2db60a58b13801e 0x335c59184df0119 0x9d25e8c29b09c2)) (q (w 0x318c4254c139392 0x26bc37e89ca982f 0x30ce61989ca98b7 0x318e101820504c9) (w 0x324263ac08d0e55 0x15a44434c8d8012 0x15c44494c919972 0x188c5ca4c939116))))) (q (q (q (q (w 0x33c264ac441087e 0xf62637c47518de 0x31bc6514caf8282 0x1f8a637c47519e2) (w 0x14d44d747e38a6a 0x32de63785da9947 0x177a661c2a90bbd 0x2b044fe4ccb8536)) (q (w 0x4fc0af4ccd849a 0x9341428994827f 0x333e31485da932b 0x27a40ce83190355) (w 0x1ec03e832c8357 0xae106802a99a3 0x314219fc33f16ad 0xf041574b578baa))) (q (q (w 0xf062528c94855f 0x28aa516c2ad1459 0x13bc6484a2b8352 0x5ae029816a98a3) (w 0x77a202c3130809 0x2c3ef41df80ae 0x2fb602b8bec8fbf 0x317259ac00b1669)) (q (w 0x2d9451a4c5d80de 0x2d9e03e8b66946b 0x18ca55ec5fd1579 0x1fc4ce46338016) (w 0x3c65b280f0933b 0x2952628c5ad18a1 0xc643cb4a558546 0xfee31483fa8f2f)))) (q (q (q (w 0x28c25b8c29116e1 0x1c343384a318832 0x2c00486e68ce3 0x305c42446e7800e) (w 0x32562a0888c9923 0x219a677c1871595 0x93436746f18de2 0x293e52788368d9f)) (q (w 0x317a679c4df0b7d 0x144c6614c5f8772 0x12f462f86d499eb 0x75607e81d500de) (w 0x1b5667980ff1615 0xb9e2f982e70be9 0xcaa11bc2370b61 0xc5c30a4c5f8c92))) (q (q (w 0x13c225ec4bd19e7 0x2a640f24cf986c6 0x2e944d987d09533 0x7545c649b3941e) (w 0x26ba0eac6d5164e 0x32b46288c8f0dfa 0x22344438839104a 0xed45bd46fd9126)) (q (w 0x19e07f806708d6 0x222a235c6fd10fd 0x94431c46fd9856 0x208c2b48c5a9857) (w 0x1d42656c885106e 0xb241734d0386ce 0xb9e05f89768593 0x25de43b87ef1039)))))) (q (q (q (q (q (w 0x2e8265accb51349 0x25044894ba1861e 0xbfc138491391ce 0x204c3f788269a1b) (w 0x298e53188449a1f 0x2f4e5e9855f0c05 0x2c0c40a87ef1051 0x89c165481590a2)) (q (w 0x1c0498259044f 0x3fc03384b9019a 0x330a033c4e10062 0x27f441b40cd8a1e) (w 0x70a581c8491046 0x193a688c243033e 0x193e3be87b30fca 0x20ba656ccad1115))) (q (q (w 0x25c2689c839149e 0x4bc19449719972 0x201419888089a2b 0x3ee07d885e9a2f) (w 0x1ba2648cc911081 0x1f8c4424d198a76 0x346e449888b1046 0x347619887ef103d)) (q (w 0x134268bcd171019 0xa9c46f4d1f9a16 0x4c2a08c5a9a43 0x2e345cb8d23922a) (w 0x31b44d9800b000e 0x329a636c317062a 0x10fa653c0110102 0x30b43004d2586f2)))) (q (q (q (w 0x15ac29a8d278a3e 0x34ae0ec82ca9a53 0x214a68dc2ff1a35 0x20da696c8550ad6) (w 0x209268dc8931a36 0xb32697c88d135e 0xbfc41b4a999532 0x34ce15387289a63)) (q (w 0x1ac27f84d90b55 0x26422d5c031005e 0x64414480af1536 0x144c2ed4a9b86be) (w 0x34de00e8cf09a6b 0x31c623a8c7119e1 0x11ca378c6f110f9 0x11d42314d39854a))) (q (q (w 0x31c425d86110802 0x100425488d28803 0x31c62548cb691a7 0x15442b3859d18d9) (w 0x2e5c0038d228aa3 0x2c9c0ea85671366 0x234c26f85510c26 0x138436a82c9097a)) (q (w 0x2c020eac40118e2 0x10040ea84a91a72 0x112c41541d598e2 0x226403a85de8593) (w 0x28c1538437054e 0x2642154401970a 0x217c22588508133 0xbc45114437900a))))) (q (q (q (q (w 0xfa42368984897b 0x7522a8c9331212 0x136c66441d58c46 0xb840fe82ca8dab) (w 0x68427f48d38a56 0x11f623e8b5c8343 0x182426d802f09fd 0x742ae402f8bb6)) (q (w 0xba00ec5d900ea 0x12ec1bd847d170e 0x740ea84dd1502 0x75436a88df19e2) (w 0x760ea89f319e2 0x74540847d0d89 0x13640ea401d99e2 0x176a00ec3c1003a))) (q (q (w 0x754283802f8c46 0x14ec447401d803a 0x187c50641d59106 0x11d4254834286f7) (w 0x9140c181c48687 0x11f64e3876e8783 0x218225dc29904f5 0x36433146098a46)) (q (w 0x133c1ce811502be 0x1d4038840f07fa 0x118c2ae8cf1077a 0x11d4254890306f6) (w 0x13c443e40d98686 0x1b560158bea822b 0x242a3b7c03515a5 0x1b3418986331196)))) (q (q (q (w 0x16fe2df8a611916 0x16fa319c9bb18d1 0x33c421483490e1e 0xdec48180811162) (w 0x11d423183b5003a 0x198a00ec0d90952 0x12a4481801d011e 0x36618c8c9c803b)) (q (w 0x2fd21bdc1e50ddd 0x18945da45bf8346 0x761a1801d0952 0x13ca0d0c50b0341) (w 0xbcc41843438aea 0x2ec25d44a99086 0x8ec29c85b08977 0x7f60fe81e48477))) (q (q (w 0x922279c4dd0e55 0x166c2e0424984d2 0x231c1b2899c8a73 0x1cc439b8a8f1212) (w 0x13c447a8bc486cb 0x175c67487308b83 0x1c3e4ce89868d9b 0x29ba458c409130d)) (q (w 0x278a095c12b0212 0x2c64648f58b3e 0x26ce142880a9217 0x2dfa4ddc18709fd) (w 0x2e5421f49e38ad6 0x3032506c90513e7 0x112c4344a6f8c52 0xa9c5ee80e295a7)))))))))) (q (q (q (q (q (q (w 0x6740e040e3814a 0x3ec4344b0182fe 0x3de00e80f6964f 0xc9c19482351a01) (w 0x2e561ab842e970f 0x28c2f88bb59572 0xe4401d4bdd95be 0x7c40d78ac48723)) (q (w 0x7c627385b102c6 0x11022d8cacd10e9 0x5345ef4ab5956a 0x1db45268d0c959b) (w 0x1adc47b86bb0d4a 0x303631489de97eb 0x31c65bd83571131 0x2ad420d807117bd))) (q (q (w 0x327617f882c991b 0x32de439853b10d9 0x9d23bdc77b1125 0x20da578c79f15e2) (w 0x28b44a8478b8f16 0x51c586495194ae 0x20da516c2cb058a 0x189c6024a579706)) (q (w 0x2e0e5fb8ba48c4f 0x10a2602c4d914e1 0x15f428f4cc987ba 0x4840af457d874e) (w 0x1e4a674c4cd09aa 0xbc46774b1f963e 0x34360528a9499df 0x32a510c4871441)))) (q (q (q (w 0xe7246ec14d11ba 0x13a2691c4190a06 0x1cc4167893311b2 0x37c14085d713d6) (w 0x11b42448423172e 0x2c003801b174a 0x23665c283490012 0x23645af844d1981)) (q (w 0x2366004800b000e 0x2d6a1ccc4190731 0x6c46c83990f0e 0x2400580070062) (w 0x259c5af48d994c2 0x6c5d282810526 0x2d6e004800b000e 0x11b424489e1172d))) (q (q (w 0x309c2268b5f170a 0x1c00588d90026 0x1e1c5308b5b0012 0x4e00480070016) (w 0x2d2220ac4150ebd 0x1d7e5a68489041a 0x4a46cc50d15a9 0x33645ec4a6191be)) (q (w 0x177c289891514c2 0x144e0098729171a 0x283c28988e70e39 0x240038013174a) (w 0x36c1fd45138016 0x12242688c4d085e 0x2e9401884430986 0x2c00480070bb6))))) (q (q (q (q (w 0x4c69b85ad0a26 0x105455c8b4c81b7 0x1c018801b01b6 0x4a06dc0090016) (w 0x1c762898415854e 0x1a9c484871b0e1d 0xbc413a8a0f8d46 0x316c2b385730c26)) (q (w 0x244c3e88191015e 0x24541408381002a 0x110c6138b8d1a6a 0x337c3ef8ba50062) (w 0x2c00480070f56 0x2e5c2d685130026 0x5638e8b5f01b6 0x333c31185ab1669))) (q (q (w 0x1c28980150bb2 0x16b400980090016 0x112c20a8b5e802b 0x240038787184e) (w 0x36e00a86e70016 0x259a20ac2a716bd 0x24003801b174a 0x112c289cb5f0016)) (q (w 0x309c00a86e701b6 0x1c004800b0f0e 0x112c46c86e6802b 0x1e1c61380310036) (w 0x1c004800b0026 0x144c003c0151216 0x2400384148013 0x2fec5c040078026)))) (q (q (q (w 0x1a4003400985ca 0xb1a005c06d00d6 0x5608182270642 0x17dc5a78201140d) (w 0x2d2a00dc2e50bea 0x2fb2018c053024a 0x26e402c866b011e 0x17dc1f0800d0062)) (q (w 0x6a018c2e50bea 0xb942fb803108fe 0x10a41ef85a68037 0x1cc1dd4031884a) (w 0x6e314801a80d3 0x1ae11e828f0361 0xc82036ca070851 0x101c30a40db80e6))) (q (q (w 0xeea092c9f90c26 0x14c42e583470826 0x17dc24789b8882b 0x123e18d800688ff) (w 0x144e24c8b3d1809 0x169e00384b31739 0x16ae2ff82210c05 0x1b9e26084bf000d)) (q (w 0xc6418d85bf000d 0x11cc50386b28b7f 0x28c54a471d852e 0x18e41d4810c8f0f) (w 0x185a086c24f04a2 0x1894257843f1356 0x189425786168fa3 0x236605280588fbf)))))) (q (q (q (q (w 0x20aa485c2990f89 0x207a48ac83d049a 0x40643c88330202 0x13041b981a1000d) (w 0x265440244c1897e 0x261a4b3c841105e 0xfc431b43c98792 0x126443949ab914e)) (q (w 0x165c2ca80069373 0x29862b588888b2f 0x20224e1c14f1385 0x7a146c833051a) (w 0xf6c2b04b358416 0x281c2668b6b0be6 0x2d2629a8a8e8be7 0x2d3e407856b100d))) (q (q (w 0x2d6e052848b0851 0xb0a5abcb5718f5 0xb0e02b81d916f6 0x2276010889d0015) (w 0x2d7e404844d10c5 0x223c4488969108d 0xdb41a9839692d3 0x2e5e3128bc2971b)) (q (w 0xc1e2c283070c01 0x984395818105dd 0x27f44254b9d94fa 0x2e9643f8839104a) (w 0x20604088c30015 0x1a04dc09b0015 0x2d62461c317062a 0xaa45844bc38ae2)))) (q (q (q (w 0xb140a3832097b3 0xcc44284bed8596 0x7c2428c85510b2 0x1cc18f41f18a8a) (w 0x49c2144bfb80e2 0xc3c58840a18142 0x10a41ee842a824f 0x2bb2588cb7b04b2)) (q (w 0x1a576c919128a 0x2f445f04c05829e 0x23c08b8103096e 0x313625f8440984f) (w 0x2fb40a38abf000e 0xc82660c2c50596 0x1a190c071189a 0x23c16383211412))) (q (q (w 0x99426f800b011a 0xa6c660817b03c6 0x51c613800683c7 0x9840bd82c50596) (w 0x520f1c1e304be 0x1bc0478117126a 0xb141878abf062a 0x75a00ac22703c2)) (q (w 0x137c03380570776 0x1384221801f166a 0x54132826100e6 0xb14187822f157e) (w 0x78a00ac1e1044e 0x1e7a00ac01509b2 0x18da033c24d1582 0xebc635069a)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,0x1980960480238088024004),(3,13825851550),(4,0x1fa0da05d82a8138092),(5,13020446866),(9,0x7c033815c09e),(10,0x3e41d60d705e02ec150098),(13,16980582587),(14,2089179),(15,94569275629730),(16,0x66032018a0c2),(21,15906611389),(22,0x61028812e092),(23,17114800360),(24,0x76837015809b),(27,11275534473),(28,13423018121),(29,13423149193),(37,0x33204c0160070020004),(38,0x14003680f807002d),(39,0x28003e01e00e003e019),(40,0x73035819c0c7),(44,13691617436),(48,0xbf81f40e205702400a4020004),(49,0x32a04e0170078020006),(50,0xb201f40d6024),(51,0xa403e01d80e006e026),(52,0xda066032c1840af),(53,0x2500710148098048019),(54,16979951764),(58,0x7603a41b60c5),(59,0x7303381900c7),(64,0x1d60de06e036c1760a2),(65,0x26c07f02b80dc064019),(66,0x28007d01f00e005a029),(67,0xbe01f40d803b),(68,0x28007d01c00c003a019),(70,0x61028812e095),(72,0x610288136097),(76,13154590867),(77,0x61028813a095),(80,12684861593),(89,0x4d80f206702b813808403b01b804000c004),(90,0xce05702380dc05c02200b8048020004),(91,0xc205b8288132097),(97,0xd7061028813e097),(100,0xb604f026012e092),(101,0xd604f026012e092),(102,0x7c83c4152099),(103,0x7f02d815c07c032),(108,0xff05b82bc146096),(109,0xfe06782fc16c09e),(113,0x7c8274132088),(118,0x6c40bc05b01d808003e016),(120,0xb201b00a204e026012005201c),(121,0x13a08d016807c03c01d80a803c01c),(123,0x7c03a41cc0db),(125,0x1f80f007303580fe056),(128,0x78039816c0a803c81c00dc038),(134,0x6342b406b02f016c0a404e01f80e806e033017004000c004),(135,0x14001f00e006001d),(138,0x2cc0fc07301f00dc046),(141,0xdd05f02ec15409d),(143,0x2f80e605d01f40cc05c),(146,0x10007f833c1740b6),(147,0xeb05d82dc15e09a),(149,0x13805c02100d8060020006),(150,0x1200108070030017),(151,0xbf01fc04201f),(153,0x11a02d0070036017),(154,16980517051),(155,0x5f826c07f01c00dc06401f),(157,0x6c40fe05e010007c034016),(159,88521156264087),(172,0x1200108078038018),(175,88521290514584),(177,0xb201b004e023),(181,0xf1075832815e0ad),(189,11476992165),(190,0x12401600a004a022),(194,0xe605702a014e0a2),(196,0x13603f80dc052023),(203,0x24c03601700a004e022),(204,0x128093019807003601800b8052008),(205,0xd083a41b60c5),(208,0x1dc0e7064831815e0a9),(213,0x7f83c01d00b805b82a4146088),(221,0x1a903881b00ce02f),(234,0xfc07c03a80f006d),(235,0x18902280b004401c009004000c004),(239,0x5f02ec15a094),(247,0x5f027407d01f00ec06402d),(248,0x2e016403881b809802d0138070020004),(249,0x26007001e80c405c028),(250,0xbf01fc0ce02f),(252,0x7d03701ac07802a),(253,0x1a903580ec05a029),(254,0xea05702ac14a0a2),(265,0x7d03c8170076037),(266,0xa004c00e003c01c00b0050020),(268,0x12a01d00b0056027),(270,0x17e0b301fc0ce02f),(275,0x5e02ec15e09a),(278,0x4001fe0ce05f02dc13c096),(283,0x17003881b80d802f),(284,0xd70610288132097),(285,0x17003881b80d602d),(287,0x26007001880b8058028),(288,0x3c41dc0be05d82bc15a0a6),(291,97318457409704),(292,0x7f839c1ae0b7),(293,0x1a103701b00d602a),(299,0x2100e806c033011004800c004),(309,0x6742cc067029011806e017),(311,0x26c0e606b02e813003e01c00dc064029),(325,0x6f82e8136095),(326,0x1e00b604c01e40e0039),(330,0xfd075837017809c),(343,0x14a02f8168096045),(344,14899929159),(353,0xbe05d82b414609a),(356,0xd605b012406c019),(360,0xfe04e02600fc07602c00e004000c004),(363,0x17c03e81c407602d),(367,0x3e013007a03a0160070020004),(371,0x1ae0b805b82a4146099),(387,0x17e03f819c07602f),(390,23892664539),(408,69827377897575),(412,0x5f81f80f005d01fc0f8067),(413,0x35a0520250118088043),(415,0x6d03381960c5),(417,0x166038819c05e026),(418,0xff06e035c1a00a0),(424,0x144026012008a042),(428,0xf006883381980c8),(430,0x7f033817809e049),(434,0xbc81f40f207103701b00d606702b8120070004),(435,0xd082e00fa06b),(436,0x15c0a403e01c00dc064019),(445,0x7f83a81780bb05b82b81580a2),(446,0xe6067032018e0c2),(447,0x71027013006201e00e004000c004),(449,0x3400b805b81fc0d6067),(450,0x2fa07103601ac0ce049),(453,0xbe01f40e202d),(454,0x4001fe0e906b83241740b6),(456,0x74831c150089),(460,0xf10648318188088),(469,0x74836c170099),(471,0x17e05d02d80fe06e),(478,0x7503381960c5),(480,0x1e20e805c02b4152088),(482,0xb505280dc06b02d013808402a),(484,0x2e0071036017409a029),(492,0x2000f006f03381900a0),(498,0x7f03881ac088029),(500,23892557932),(502,24025817095),(504,27985420365),(507,0x33a03e01c00dc04c016),(509,0x7e83e41e0098),(512,16711901337),(513,0xe606f832018e0c5),(514,0xff06d035c1760b7),(518,0x1500288138098048),(522,0x10007883b81d80eb06d03301600aa),(525,0xe6067032018e0c5),(531,0x100078836c19205f),(539,0xe606b0320130066),(540,0xd08148076037),(560,0x1d60df06d832c17c0bb),(563,0xa703c81b80ce038),(565,0x7f03f01e00ea07302d815007e),(569,0x5d82e015a0a9),(574,0x3fc1e00ea073037813e09b),(575,0x8003f41d60bc),(576,14832853164),(577,0x1f80d606401f00ce047),(578,0x1fc0d606701f00f0070020),(583,0xff06702fc16e0ae),(585,16980517101),(593,0x2f81680ac04e0170078020006),(596,0xea05d02d80d403f),(605,0x5f02dc13e099),(606,0x7f83780de03f),(608,0x3fc1dc0e706f835c1920a9),(617,0x17a0b805682a414c088),(633,0x7382e0150094),(638,0x7f83b816e09f),(649,0x5f81ce0b603f81c40b6057),(653,0xf107582ec15a0a9),(660,0x14009801c00ba03c01c00b005001d),(661,0x6602ec148094),(662,0xef07582f817609a),(668,0x10007f83c416e0af),(670,0x17903e80f807001d),(671,25233924121),(676,0x26c07901f00dc04c016),(680,0xd081f40d806b),(682,0x7e83b41d609c),(685,0x7e83c41da09c),(686,0x7e03c01da0ea),(687,0xe605b01fc0cc03f),(702,0x2d406c035819c0b604f),(708,0x7e03781a80cc04e0170078020006),(715,0x7883bc1ce09e),(722,0xfe07803bc1d40e6),(723,0x10007f83ac15c09e),(725,0xbf01fc0bc02f),(728,0x34a0fe06d01f80ae032),(733,0x1fe0f107483781760b7),(735,0x3fc1d00e706482fc16e0a9),(736,0x79037019c08c037),(737,0x4001fe0f106f033c1740b6),(738,0x2000f1076034017e0af),(742,0x4001e20ee074034015c0a8),(743,0x4001e20ec06803241600a9),(745,28991701042),(758,0xbe01f40b802d),(759,0x4001fe0f106702ec16e09e),(761,0x10007e83c01bc0ac),(770,0xfe06e033817807c026),(771,0x3f01f00e605d02d815007c),(772,0x5a81d40d6036015809402a),(782,17114833137),(787,0x7e83e41e20dc),(792,0x30a042011004800c004),(793,0xb604c01e40d8044),(795,0x31204c0160070020004),(796,0x31a042011004800c004),(797,15906439365),(798,0x32a042011004800c004),(799,0x32204c0160070020004),(800,0x33204e0170078020006),(801,0xfa07103701b00b8050),(802,0xbf02fc0fe06e),(803,3481897),(804,3547457),(805,0xf805e02d81500a4),(806,0x7c83a016e099),(807,0x7501a809c04c01700b003c01c),(808,0x31804c0160070020004),(809,0x32204e0170078020006),(810,0x32a04c0160070020004),(811,0x6b40bc03e010007c034016),(812,0x30a04e0170078020006),(813,0x1e20ee073835c192099),(814,0x31804e0170078020006),(815,0x30a03a01b00cc044012),(816,0x4d81f00e605b01e0076029),(817,1794196),(819,3449113),(820,3514649),(821,0x1da0ea05e02ec14409a),(822,3219739),(824,24361189426),(825,28253503538),(828,2449701),(829,3252517),(831,3252519),(835,3449129),(836,0xbe01f40b803b),(837,3547433),(838,3186987),(839,3219755),(841,28723265586),(845,3514711),(846,3514715),(847,3547451),(848,0xfa07103380ec06e029),(850,3449143),(852,3547447),(853,3383611),(854,3416379),(856,3383643),(857,0x7e83b01b80bb),(858,0xfe07802d80e003f),(863,15906603213),(864,3416411),(865,27985068082),(866,0x6e036c1940ba),(867,3318085),(869,0xa2012c090045),(870,0x1e00ea03e81e4078038),(871,0x7f02f0148076037),(872,23891517517),(873,3219787),(874,0x76837415a094),(875,0x16603f819c05e029),(879,0x166063819c06e029),(880,3449175),(881,0x1fc0fc07801f00de06b),(882,0xfe06b02600fc049),(883,0x7f837c1ae0ae),(884,0xea05b01fc0d403f),(885,88521290481813),(886,0x6702300ec06e029),(887,0xff05e02ec16e0aa),(888,0x7e03981ac0c805d02d815007c),(890,66527701696548),(891,3449189),(892,3481957),(894,0x5c01f80f005401f00dc06c),(896,0xb381fc0dc03e),(897,3121463),(900,23892369573),(901,3416427),(902,3481963),(903,0x17c0b801f40e206c0270120052004),(905,14765596867),(909,3481969),(910,0xfd07602ec16e0a9),(912,0x10006e0340138098),(913,0x2f80f005d01f40b803a),(914,0xb201b005a029),(915,0x28003c01d80dc060029),(916,0x7c839c1920b8),(917,0x5c02a0144094),(918,12349407379),(921,0x7e83b01b80cc),(922,0x1a10b304d80ce05701c00dc064029),(926,0xd705f02e016e093),(927,0x5b0260072029),(929,0xbc81f40e203c),(930,0x5b02a0130039),(934,0xff07c83c41760af),(935,12617973923),(941,0xd00648318186088),(942,0x17003e81c40dc050),(943,17114833069),(944,0x5981fc0e605b02a00fc046),(946,0x17e03f8178076037),(948,0x7803a80fa06d),(950,0x17e05d02d80fe05e),(951,0x7403981ac0d00670324152099),(952,0x166037019c0a204f),(954,0x14005e80e0060020),(957,0xfe07e03a80fc06d),(959,0x1b80db0640314174095),(961,0xbf01fc0bc03b),(963,2072729),(965,0xfc07502d80da036),(967,0xeb06b830816e097),(968,12617973907),(969,0x28007d01d80e006e030),(971,0xff073835c16e0af),(973,0xda05e82e813c09b),(975,0x26c03e01d80e006e026),(977,0x28007903880f8078029),(979,0xb201ac05a029),(981,0x8003e41ce0c9),(984,0xb604c02100ec05802200d804000c004),(986,0x8003e416e099),(988,0x26c07f01d80e006e016),(990,0xb605302700ec05c02200d804000c004),(992,0xeb06b83181840b7),(994,0xd705f02e016e099),(996,68727060791364),(998,69827109437495),(1000,0x2cc0ff078835c17c067),(1002,0x2000ed06e0334138098),(1004,0xbf01fc0dc03b),(1006,0x10007e83c41d60dc),(1007,0xff07883b81ae0be),(1008,0xde06b833815c099),(1009,0x7f03881ac07c029),(1011,0x7f037019c07c026),(1013,0xfe06e03380f806e029),(1015,0x7f037019c06e029),(1017,25233924137),(1019,94569275646117),(1034,0x7f03a81cc0c805b02a00fe048),(1064,0x1f80f007303200fe048),(1098,0xd606402d80f2036),(1099,0x5b02a00f2039),(1100,1605785),(1101,0x5c02a4146094),(1102,0x6603201840a2),(1103,0x6b831816e099),(1104,66525956866098),(1105,8388976681),(1106,0x30804c0160070020004),(1107,0x31004e0170078020006),(1108,0x4e02100b804401e009004000c004),(1109,0x67027010806e02700f0048020004),(1110,0x7383781ae0c9),(1111,0x2fc07f03881ac076037),(1112,0x17006881c40d8029),(1113,23892107372),(1114,3383607),(1115,3088695),(1116,0xf206701f00dc064029),(1117,0x26010805202500e0048020006),(1118,0x16603881ac0ce026),(1119,0x4d80ce03e01c00dc064029),(1120,0x4d80ae03e01c00dc064019),(1121,0x7f833817e0bb),(1122,0xff077035c17609f),(1123,3481959),(1124,0x17c07802e80fa05c),(1125,3088741),(1126,0x7f83f41e20cf),(1127,0x75037c1960c5),(1128,0x17c0b805b82b01500a5),(1129,0xcc05d82b4134094),(1130,0x2cc071035819c0ae049),(1131,0x16a03e81b80d604a),(1132,13691617429),(1133,0x16a03881b80d602a),(1134,0xdf06e0358130097),(1135,17114800312),(1136,0xbf05c027c132088),(1137,0x166035819c0ae04f),(1138,16712081640),(1139,0x7c82dc14c096),(1140,0x10006b834014009f),(1141,0x17e03f815c07c01f),(1142,0x73835c192096),(1143,3088681),(1144,0x166037019c09e049),(1145,3088753),(1146,0xff075837816e0af),(1147,3383679),(1148,0xbc81fc0bc03e),(1149,0xfe079038819c07c038),(1150,16712007849),(1151,16980582553),(1152,0x5b82a414c096),(1153,14899962010),(1154,17114521750),(1155,14429708438),(1156,3416445),(1157,0x6b82f816e099),(1158,0xe706f035c186096),(1159,0x10007f83c41ce0be),(1160,14765629635),(1161,0xf906702dc13c096),(1162,0xd605d02d80ac033),(1163,0x7e033417a0ba),(1164,0xb201f40e2024),(1165,0xbf01fc09e03e),(1166,16711753897),(1167,0x7d03c81b0076038),(1168,21542936632),(1169,3088705),(1170,0x790338118070026),(1171,25703686200),(1172,0xa000f8070011),(1173,0x7f03c817807c038),(1174,3449209),(1175,14765629641),(1176,0x8003e41e20c9),(1177,3416421),(1179,0x7f03c81b80bc038),(1180,0x1f00b60540288130094),(1181,17181909175),(1182,0x2fc07f035816c09e03e),(1183,0x8003e41e20e7),(1184,0x6702fc14e09e),(1185,0x10007f839c1ae0cf),(1186,2924841),(1187,0xff05e02ec16e09a),(1188,0x16603f81c40ce026),(1189,0x16603f81c40ce046),(1190,2916357),(1191,0x7f83f41ae0be),(1192,0x7f02e816c03f),(1193,0x17e03f819c0bc04f),(1194,0xfd07883781a00a0),(1195,0xbe81b80ce026),(1196,0x7783a81960c5),(1197,0xbe01f40e203b),(1198,0x166037019c0ae049),(1199,0x1d80bf05e02bc15a0a4),(1200,16712007833),(1201,17181909145),(1202,0xbf01fc0bc037),(1203,0x4d81cc0ba05b02600cc057),(1204,0x3f81f80f805d01e00dc05c),(1205,16712007737),(1206,0xfe07d03701b00b803e),(1207,27918278712),(1208,0x2fc0f007503980fe037),(1209,0x7501f40da005),(1210,0x6b833c192096),(1211,0x3a81cc0a803f81b80d4037),(1212,0xbf037c0fe037),(1213,0x17e03f81c407602f),(1214,0x4001e20e807383401600af),(1215,0x3a01ce0b805b82c0152088),(1216,0x7883b41d609c),(1217,0xbf01fc0bc01f),(1218,0xbe01f40d605c),(1219,0x17003881b00a0029),(1220,0x17e03f81ac0ce037),(1221,0x2c80fe07803a80fc044),(1222,0x1fc0dc03e01c00dc064026),(1223,0xbe01f40d603c),(1224,0x166033811806e029),(1225,14765162565),(1226,0x13602b80ec06e019),(1227,0xb201f409a049),(1228,0x16603f81ac0ce026),(1229,0x7c82f016e0a4),(1230,0x5f00fa06c0288138090004),(1231,0x13601d80e006e016),(1232,68726657941564),(1233,28253716516),(1234,0x16603f81ac0ce046),(1235,59379131236388),(1236,0x17e03f81c40d605e),(1237,0x34207d02700b805801e00e004000c004),(1238,0x1e20ec074034016006f),(1239,0x17003881b80d8029),(1240,0x17007681c40a0029),(1241,0xf804c01e0072037),(1242,0x25007101c00a404c008),(1243,0x26c07f01c00dc04c016),(1244,0x1f80da03f81f00be057),(1245,0xee074039c18c027),(1246,27716632626),(1247,0xd606402e80f203a),(1248,0x2fc0f007503980fe05e),(1249,0x6b831817e09f),(1250,3449191),(1251,0xf007783a81cc09f),(1252,3137847),(1253,0x166037019c06e029),(1254,0x17003e81c40a0029),(1255,0x5c0280132088),(1256,0x1f20e706b8340192088),(1257,0x10007f835c16e09f),(1258,15839600859),(1259,0xb381fc0dc05e),(1260,0x8003fc1dc0d7),(1261,1212485),(1262,0xd605b01fc0ac03f),(1263,17181909161),(1264,0x7d03c81c40b8038),(1265,0x16a03f81c40d604a),(1266,0x4001fe0f1074034015e0a9),(1267,0x10007f83c41760af),(1268,0xbe05c02dc1520a3),(1269,0x7d03c8170078038),(1270,0x7d03c81b00b8038),(1271,0xfe07d03701ac0bc05c),(1272,0xfe07d03701b00bc05c),(1273,0x10007f83781ae097),(1274,0x7d03881b8078030),(1275,3137905),(1276,0x6782fc1740b6),(1277,0x13601d80e006e026),(1278,0x13603380ec06e029),(1279,0xea05d01f40d403d),(1280,0x7f83e41e20c9),(1281,0x8003e41e20a9),(1282,0xfe06f82fc1740ae),(1283,16980353196),(1285,14429970591),(1286,0x8003fc1bc0d7),(1287,0x9b81f40e206c0270120052004),(1288,0x7803b41d409d),(1289,0xbc05c02b4152094),(1290,0x27407f01e00ec06e01a),(1291,0xe705f02e016e0a9),(1292,0x16a05581c40dc06b),(1293,0x6f035c1920c3),(1294,0xeb05f02f01760a3),(1295,0x17e03f81ac0ce05e),(1296,0x6f03341920a0),(1297,0x7f837817c06f),(1298,0x1d40e605401fc0de028),(1299,0x6f035c08e017),(1300,0x17c03e81c40d603c),(1301,0x1ce0d706382dc14e09e),(1302,0x1fc0ef05e02ec16c0aa),(1303,12617810073),(1304,0x1e20e80648318152099),(1305,0x4d81e00b605401c00ce03b),(1306,0x59024806c01b80cc058028),(1307,0xfd07883b01b80bc),(1308,0x67027010805202700f0048020004),(1309,0xd0816c086032),(1310,0x6f035c16e099),(1311,23891968036),(1312,0x73019809c04c01700b003c01c),(1313,0x17e03f817807601f),(1314,0x7f03c817807c029),(1315,0xf805b01e0076033),(1316,0x31a05b029808800c004),(1317,14899929111),(1318,14429184023),(1319,0x1f80f005b01fc0ce036),(1320,0x15009802b80dc050017),(1321,0x12801c00a4048011),(1322,16979927193),(1323,0xfc05d02d807a036),(1324,0x6801ae07f01f00e006e032),(1325,0x1f00ea07301fc0f006f),(1326,0xb281f40d803c),(1327,0x26e03e01e00ec06401a),(1328,0x1f00f003f81e00de06b),(1329,0x4d81e00e605d02d8150070),(1330,0x1740b404c0160070020004),(1331,0xbe01f407602d),(1332,0xb201f405a029),(1333,0x13a08d01fc0b403c01d80dc038017),(1334,0xc205f828813e094),(1335,16980582636),(1336,0x2fc0ea05b01fc0d405e),(1337,0x2b405e02d814809a01a),(1338,0x9b01fc0ae03b01c00dc064019),(1339,0x74833018e0c5),(1340,1212509),(1341,0x5f41ae07f01f00e006e032),(1342,0x5b8290132094),(1343,24764162104),(1344,13624737989),(1345,14765613256),(1346,0x166037019c052023),(1347,0x9b03981ac0ba05b02a00ac038),(1348,0x27403e01e00ec034013),(1349,0x7c83c41ce0b8),(1350,0x1f80e706f03240f8056),(1351,0xf207103701b00a0038),(1352,0x17e03f81c40d603e),(1353,17181941948),(1354,2072724),(1355,0xb801c40dc011),(1356,0x1d40be05d82b814409a),(1357,0x19c0ae04901b80c8052019),(1358,0xdf06b82b814e0a2),(1359,0x1840288138098048),(1360,0x2fc0ea07301fc0e205e),(1361,0x6e832018a0c2),(1362,15637995668),(1363,0x7d03600ec06e01a),(1364,0x2fa05e02e016c0a404a),(1365,14832074842),(1366,2072817),(1367,0xfc06401f00f2019),(1368,1802309),(1369,0x7c0358092019),(1370,0xe606b832018a096),(1371,0x17e03f819c0b604f),(1372,16980213949),(1373,0x31005f02380fc05c010),(1374,0x2fc0f007502d80fe05e),(1375,0x5b026c130097),(1376,20871528498),(1377,0xd085900fa06c),(1378,0x2600b00500250110070020004),(1379,0x1d80eb05e02c015a0a3),(1380,0x1500288138090045),(1381,0x7c82f816e0a6),(1382,0xdf05b026012e095),(1383,28253716548),(1384,25569361988),(1385,0xfe06b01f8092019),(1386,0xf1074032418c088),(1387,0xa403b01c00dc064016),(1388,92919739654292),(1389,0x6702b811c05c02200f0048020004),(1390,12617973913),(1391,16711647385),(1392,0x6e036c19e09a),(1393,25569148978),(1394,0x5c01e00ba05401b80d803a),(1395,0x7c83241700a9),(1396,0x17e03f816c0ae037),(1397,0x28007d03880ec06e029),(1398,0xfa07101c00a404c024),(1399,0x8003e4152099),(1400,0x9b035817409801f00e006e026),(1401,0xf10740324188088),(1402,0x26c07f01c00dc064026),(1403,0x2fc0ea07302e80fe05e),(1404,0x7f83f41dc0de),(1405,11342741657),(1406,0x6b82dc14c099),(1407,0x7d038819c07802f),(1408,0x1d00b805b82a4146088),(1409,0x4d81f80ba05b02a00f8067),(1410,0x16a03f81c40d602a),(1411,0x17e03f81680ac03e0170078020006),(1412,0x7c839c1700a9),(1413,0xff07582ec15e09a),(1414,0xfe07782fc16c09e),(1415,0x166037019c0be04f),(1416,12685107385),(1417,0xc305b0278130097),(1418,16712081639),(1419,0x7e82ec148094),(1420,0x8003fc1dc0cf),(1421,0x2e007103601ac0ce030),(1422,0x5f02dc12c027),(1423,0xfa06c01d80e006e030),(1424,0xfa06c01f00f0070030),(1425,0x1cc0b805b82a0144096),(1426,0x7802fc1620ac),(1427,0x1fc0fc07803981ac056),(1428,0x78039c1700b705602a4148088),(1429,0xff07e83c41bc0be),(1430,0x17e03f816c0ae03e),(1431,0x10007f83b81760b7),(1432,0x1e20ee07603a01a0031),(1433,0x17e03f81ac0ce03e),(1435,0xff06b82dc14c09f),(1436,0x17e03f816c07c01f),(1437,0xbe01f40b601d),(1438,0x2fc07f03881ac0b6057),(1439,0x6b026c130097),(1440,25502392365),(1441,0xff07e83c417c0af),(1442,16712081577),(1443,0xd705f02e016e09f),(1444,0xf207103701ac0a0038),(1445,0xf905e02b0144094),(1446,17114833084),(1447,0x1fc0ea04c01c40de018),(1448,0xff05d82e016e0a6),(1449,16980517100),(1450,0x7802f41620ae),(1451,0x7c0358190098),(1452,0x17e03f81b80b6057),(1453,157),(1454,13691846853),(1455,0xf006b02600f2070),(1456,0x6d0278136095),(1457,0x7903881ac088038),(1458,23891640325),(1459,0x6202fc07f01f00c4042006),(1460,0x10007883781b80c9),(1461,0x8003f41d60dc),(1462,0xc305f82d8130097),(1463,0xbe01f409a03c),(1464,0x7903881b80d8029),(1465,3137883),(1466,16711622793),(1467,16711999657),(1468,0xed06602dc1520a4),(1469,13691756731),(1470,0x6602ec1700a4),(1471,0x16a03881b80d604a),(1472,0x7e82f81760aa),(1473,0x3c41ce0c9057029813c097),(1474,1802393),(1475,0x140027013007c03c01c00b005201e00c804000c004),(1476,0x17d01f00f0070020),(1477,0x26c07f01d80e006e026),(1478,0xe807383401920c3),(1479,0xe80678324188088),(1480,0xde06302d80ac036),(1481,0x6f035c16e09f),(1482,0x6e0334192094),(1483,17114734799),(1484,0x1e00ef075039819c0bf),(1485,0x10007f83ac16e0af),(1486,0x7e02e81700b70540270132094),(1487,0x10007f83ac1ae0cf),(1488,0xbb05c02dc15e0a9),(1489,0x6f035c13e099),(1490,0x4d81fc0e605d02d815007e),(1491,0xfa07103701b0076029),(1492,0xf005d01f40da03a),(1493,0xea05d01f40da03a),(1494,0x7d03601700a4032),(1495,0x3a81cc0d605b02a00fe056),(1496,0x7f03e81780b803b),(1497,0x7f03e81b00bc03b),(1498,0xfd06e032417a094),(1499,0x2cc0de06b81fc0d6067),(1500,0x7f03e81b80d803b),(1501,0x16a05581b80d806b),(1502,0x7f83e41bc0be),(1503,0x4001e00de06e03381980c8),(1504,0x10007f83c41bc0cf),(1505,0x2fc07f038819c0b6057),(1506,25233924151),(1507,0x28007d03880f807002d),(1508,0xd081f40e203b),(1509,0xf106f03701920a0),(1510,0x6f035c19e0c9),(1511,14430101705),(1512,0xf9075839816e0a8),(1513,0x2fc0ea07302d80fe05e),(1514,0xd60618278130097),(1515,0x35819c0c80638278130097),(1516,0x7c839c152099),(1517,1810604),(1518,0x10107e83e4192099),(1519,0xb604f026012e095),(1520,0x1bc0d705b0278130095),(1521,0x7682e015a094),(1522,0xfc06e82f41740a5),(1523,16712081609),(1524,15906480276),(1525,0x7682f015a094),(1526,0x1fc0bc05d82d815c0aa),(1527,0x7f83c41ae0be),(1528,0x79037019c070026),(1529,0x5f81fc0fc06d01f00ae03e),(1530,0xa0835c1740b603f80e006e032),(1531,0xf1073833c1920a6),(1532,0x1ac0b604e02580b805801e00e004000c004),(1533,0x7f033c17e0ba),(1534,0x10007f839c17c0af),(1535,0x7e82b4146094),(1536,17114833132),(1537,0xea04c01e40d4039),(1538,0x6f833817e0ae),(1539,0x5e02e01520a3),(1540,0xd081f40b803b),(1541,0x7f035819c0bc026),(1542,16980582569),(1543,0x5b02600f2039),(1544,0x7c832416e0a9),(1545,0x2fe03e01c00dc04c016),(1546,0xe705c02dc152096),(1547,0x1fc0f005d01f40ce03a),(1548,0xff07703781760b7),(1549,0x5d82a813e097),(1550,1409172),(1551,15503384722),(1552,0x5f02dc15e0a9),(1553,0x1d00d00648318150098),(1554,0x7382dc152096),(1556,0x5e828413c098),(1557,0x634084037019808800c004),(1558,3137899),(1559,0x9c04c01700b004201c00c804000c004),(1560,0x7382f816e0a9),(1561,0x6e03380ec06e029),(1562,0x50025003e01c00b4052008),(1563,0x5b82a4148094),(1564,0x2c80fc07803a80f8044),(1565,0x3f81e00ea05b01f80f2044),(1566,0x6702fc15c097),(1567,0x73835c16e097),(1568,0x73835c1920b7),(1569,0xfe04c01f80ae049),(1570,0x7f83f41dc0cf),(1571,17248805060),(1572,0x5e02e015a0a9),(1573,1802435),(1575,0x7f03f01e00e605d02d815007e),(1576,0xfe07501c40de067),(1577,0x5f02dc14c099),(1578,0xfe06b032013007e),(1579,0x7c82f01520a4),(1580,0x7c82f01520a3),(1581,0xe206e036019c06e029),(1582,0x1ac0be05b82bc15209b),(1583,0x1b101f00e0060020),(1584,0x16603f819c0ae04f),(1585,11879686292),(1586,0x7502e816c0a803e81c40ce036),(1587,0x17807f02a00fc079),(1588,0xbc02d8130079),(1589,0x7e03c01d406d),(1590,0xff07e03c01cc0ce05f82ec15006e),(1591,0x7483781b60ba),(1592,0x6482f4176099),(1593,0xd281f40d6024),(1594,0xc205c02a0144097),(1595,0x1fc0fc07c03c01cc078),(1596,0x6e036c17e09f),(1597,0xf806b0320130078),(1598,0xfc04c01f00ae049),(1599,0xfc06b02600f8049),(1600,0xfc06b032013007c),(1601,28253823031),(1602,0xfc06b03200f8079),(1603,25703686199),(1604,0x17c07803a80fa03c),(1605,0x5d0278136095),(1606,0x73035c1900c706282d8130095),(1607,0x2cc071035819c06e029),(1608,0x1fc0fc078039817403a),(1609,0x1fc0fc07801f00de067),(1610,0xfe07801f80fa06d),(1611,0x3e01e00ea05d0110074038),(1612,0xf005b01c007e03b),(1613,0x1f80ea07301fc0f806f),(1614,0xda05b01fc0b403f),(1615,0x3781ae0b7057028813c097),(1616,0x1bc0d705b82b814409e),(1617,0x17003881b80d6029),(1618,0x2000ff07883ac1bc0be),(1619,0x1bc0dc06d83141860bb),(1620,0xba04c01e40ae03a),(1621,0xd605d02600f203a),(1622,0x7e03c01d40b605401f00d8067),(1623,0x4001e00de067032017e09f),(1624,0xb303f01d40e605b02a00fe07c),(1625,0x13a09501a807803b01900b004401a),(1626,0x7f035819c08c03e),(1627,0xfc07503680da05a),(1628,0xf007503980fe06f),(1629,0x5e02dc1520a4),(1630,0x17c07502e80fa05c),(1631,0xe605d01fc0cc03f),(1633,0x7c83a0152099),(1634,0x28005d01e00e006001d),(1635,0xfc05d01fc0f803f),(1636,13758931092),(1637,16712007863),(1638,0x6702900ec06e029),(1639,16980582632),(1640,0xa000f0070011),(1641,0x1f80ba05b01fc0f803f),(1642,0xe605b019807e03b),(1643,0x7c82dc150094),(1645,0x3f01e00e605b02a00fe07c),(1646,0x6782e8136095),(1648,0xfe07c02d80f003f),(1649,0xbf05980fe067027013005801e00e004000c004),(1650,0x17807c03a815006a),(1651,0xb202940d8044),(1652,0x10006f034013c098),(1653,0x2e007103601ac0ce029),(1654,0x1d40bc05d82b014409a),(1655,0x7c82dc07e027),(1656,1794244),(1657,0x10007f837817609f),(1658,0x7c8324152099),(1659,0xce05f82ec16e0a3),(1660,0x166037019c0ae043),(1661,0x2fc0f007503980fe03e),(1662,0x5f81fc0f007302d80fe05e),(1663,1794201),(1664,0x9c04c01700b004201e00c804000c004),(1665,0xbf82e00fa06b),(1666,92369178271801),(1667,0x1f80ed05d02dc1520a4),(1668,0xfd07883781b80c9),(1669,10805797016),(1670,2072733),(1671,0x2e816c0a803f81b80ce03a),(1672,0x3c41d00b805b82bc152088),(1673,0x1fc0fc078039816c036),(1674,0x5f828007f01f00f007001f),(1675,0x1f80f007302600fe018),(1676,0x1d40b603f81f40da03f),(1677,0x3f81f80f007502d815007c),(1678,0x3c015007f03e81b80ce037),(1679,0x10006f0370136098),(1680,17114800281),(1681,0xf1073832418c088),(1682,0x7383781ae0cf),(1683,0xfe06e03601ac09403e),(1684,0x7f03881ac09403e),(1685,0xbc05d82b414609a),(1686,0x1e00ea06401fc0de048),(1687,0x5c01fc0f005401f80dc06c),(1688,0xfc05b01fc0f803f),(1689,0x7c839c192099),(1690,0x8003e41920a9),(1691,17181941979),(1692,0x7c82ec15a0a9)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2476096,get4 s2476096 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2476096 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x261a06dc07101b5 0x16b4697882507d6 0x15cc3b885ae83c7 0xd3655485e48643) (w 0x1a2d7c6290f69 0x8522c7c58f0b22 0x1a10ac6590d2a 0x9822c8c4b3096a)) (q (w 0x1a04fc09f0532 0x18d65cf8b9b13a6 0x2dac23f802b14dd 0x1a562448a368057) (w 0x20723b8c3311035 0x4845df49358a76 0x1c62090c3d900aa 0x45c00449a39346))) (q (q (w 0xb9458b82cb011e 0x217c24c886a8013 0x274e1528260822f 0x26ea016c0c10059) (w 0x164459540c186b6 0x24c00549bb9686 0x282617c883e8127 0x23344dd8539091d)) (q (w 0x7fc1028414919b 0x20b454d886a83ff 0x107442788191006 0x122431342058ba2) (w 0x189e225883c882b 0x1fea51bc2f300cd 0xfea54dc82b0896 0xe9c5fc43fb882a)))) (q (q (q (w 0x16742cf80069553 0x2cae25f8bc0962f 0xdf41fc807119d1 0xf64090815e966b) (w 0xf6668b880e8243 0x21f2090ccaf0241 0x18a457743398672 0x2d0e3148d3695df)) (q (w 0x1cca44dc2a51135 0x2a508c0551422 0x2c225b5c4db09ba 0x1e445b54b09853e) (w 0x297652e84ec8f23 0x287c4d284950561 0x2e1426589ce973f 0x2e460f44cb854e))) (q (q (w 0x1cb45b540b991da 0x2f644e7c2a70e5b 0x23fe47f888a96d7 0x1aec15a812b0651) (w 0x1a942c185850d5a 0xa0c0c8898d0d46 0x1edc4198a63049a 0xbe440f88790fd2)) (q (w 0xe444704bbf908a 0x6945028913088a 0x2bf413d89751646 0x3444b08bbf017e) (w 0xa9c2fe82d516d6 0x38a1c8c8ff108a 0x28c5ce842f072a 0xa9c24c8bb108da))))) (q (q (q (q (w 0x2114665839110c6 0x21ba1c8c8ff0bc2 0xa9c66583910756 0xb545b580d1177e) (w 0x22321c8c8ff108a 0x29f21c8c3911a42 0x2d427a43ab8146 0x94435289c504ea)) (q (w 0x2cb40678753049e 0xa9c6388adc816b 0x258a1c8ccf50722 0x227201dc03b0996) (w 0x3c04c8b8507ba 0x28402c4099801a 0x226c0c1800b06aa 0x28c1538afb15ba))) (q (q (w 0x38e07180588143 0xe4401d80990141 0x237a04cc0a30856 0x5cc59140a18552) (w 0x29cc1d6439184fa 0x27a400543ad88be 0x272419c44458e7a 0x277219cc87d1606)) (q (w 0x167c2c8445f8932 0x132e31186150c26 0x217c41e86a1102d 0x8f458f46a190ce) (w 0x218c350882a8e7b 0x2e6c18d85a68d43 0x169e67980068637 0x34c4449489b8dce)))) (q (q (q (w 0x238604c8808913b 0x288a47fc44b10cd 0x4a4e4cc93095e 0x20324eec59f0b3a) (w 0x340654a73955e 0x32600680c88197 0x40a006c00d0205 0x23c005400f801e)) (q (w 0x3fe07f800a811f 0x2a04bc0970015 0x3e400540c5818a 0x3d607a800a81f3) (w 0x1012005c09d0015 0x1224684409d803a 0x10161268a748207 0x33f223ec14908f9))) (q (q (w 0x17f440a4a758bfa 0x2abe1348bf4902b 0x2e1a024c04903e1 0x186c30941f1851e) (w 0xfe4256843e8c37 0x13dc03b435986b2 0x136c26e808c80ef 0x2c7e2c8861487f3)) (q (w 0x2c8e30f831b1736 0x2e1e2bc83010c01 0x338a475c30311d5 0x109c41f4b9d87e2) (w 0xdcc264843e884f 0xdc264c7ab13a2 0x113c3fe49d1923a 0x28f40cf8a9c977f)))))) (q (q (q (q (q (w 0x7fc23f4bc195fa 0x16343ee8a07091a 0x25520ffc01d0a9e 0x14444f2448d8282) (w 0x1f761678b4c8a9f 0x305a4aac6231a69 0x2bbc42440cd819a 0x28642080a1019a)) (q (w 0x204c62d829b104d 0x33642185690a6a 0x21042d780a11a1d 0x2104422857107f6) (w 0x2bbe3ad87c08143 0x305c42480a11095 0xa0c60940a19082 0x64442589510eda))) (q (q (w 0x1db25fac841104e 0xd6c27a88c70eaa 0x212c5fa80a70886 0x2fe642088270322) (w 0xa04354895104e9 0x18b427a85dd0e0e 0x10fc220835b014e 0x21040c88bf9092a)) (q (w 0x2d1440988270142 0x18b449d4bf98142 0x2fe60508bf9182f 0x2fd260fcc170141) (w 0x271427a8433086a 0x10ce42088270322 0x25443b68b2d084d 0x307c5fc883d1096)))) (q (q (q (w 0x1ff2213c0a10c5a 0x109c41d844b0076 0x2fe441e84330ea6 0x18b45018813183e) (w 0x109e69080a18142 0x15cc1788a0f15e1 0xe041c68c5b0996 0x211428c8ba9019a)) (q (w 0xa0401786230ed6 0x109c1fd884911be 0x204c41381910142 0x12bc50640cd9082) (w 0x20ea21ac6230867 0x332500ca010896 0x280405086231276 0x1ff40508435107a))) (q (q (w 0x28431189df084e 0x33618d84ca8143 0x1c841acc3d706b1 0x189c213c42516b6) (w 0x20ec284803b0ffa 0x2c5423687ab0bb6 0x138400546278142 0x210a501c6631403)) (q (w 0x21143f18a0f89b2 0x204c311884b12a2 0x2845bb8b150c4e 0xd241f28a0e8c4f) (w 0x2c54422846d084a 0x188c4258b091026 0xf96313893b0142 0x2a065c14b0195))))) (q (q (q (q (w 0x10ac313c4dd09b6 0x82578c0a1141f 0x2ddc00f80111992 0x98c13082090e52) (w 0x189c0508af10536 0x102c617401f8142 0x30d44c3832b021e 0x1d2c343871b0c92)) (q (w 0x15dc2bc87470e92 0x21245d4896d0e46 0x204c314823d0066 0x177442589510e8a) (w 0x1f4c3d088df16ee 0x1ff400f83e50ed6 0x1ca441d8a8b108a 0x554195440b8142))) (q (q (w 0x20ea46fc2fd0e47 0x188c3d584e5070e 0x1f22545c0a112a2 0x26d2578c3e5078e) (w 0x18dc01988a7031a 0x2a2c0428af101e2 0x261c04483eb11be 0x1a1c38d864915ca)) (q (w 0x1d1c3a4874b0dee 0x1f4c3d08ba91192 0x1ff441383e50ed6 0x21244098845047a) (w 0x102c1528281003e 0x2dac1fd80a1162a 0x18a43d5401f8142 0x28658a80a0831b)))) (q (q (q (w 0x260a1f2c2a10e51 0x160c478440b893e 0x254c2c18b0e91e3 0x173e12285ce9307) (w 0x2a2e0488145001d 0x51654581450019 0x2a2e28184110b8d 0x201a572c5910c2d)) (q (w 0xa3c4064af18a76 0xa3c5784b0f9046 0x258a587cb0f126a 0x2fd66358b6b8c5a) (w 0x7523dac62d0f69 0x24d4587829117ea 0xa445b581d497eb 0x2c3c6358bf51046))) (q (q (w 0x2fd629d8852961f 0x21da5fcc53b10c1 0x14ec2a687e5173a 0x309e5ed842e983f) (w 0x193a617c44917f1 0x1b0a61ac53b0a9a 0x13740624c4d849e 0x136c0624c7186ee)) (q (w 0x3306257843e995f 0x1722664c53b10ed 0x88c68881a1071e 0x30540a580070b2e) (w 0x68c5fb8503142e 0x90c20c85c8871f 0x2fdc28180070b2e 0x113457842438346))))))) (q (q (q (q (q (q (w 0xe3c14f81d5053a 0xa7e3b485e10a66 0x31c1b989c304fd 0x68c121829f17f2) (w 0xe72121c7690a66 0x2dc00380370822 0x165c27f84db0352 0x1da428184dd0486)) (q (w 0xdc6918768853f 0xa7e121829f0176 0x7521cec4dd016d 0x2bc44e1c44d162a) (w 0x1da414f836d073a 0xa7e6208bf90bc2 0x31045fc85e11385 0xdb65fa876915e2))) (q (q (w 0x25040ad809701b9 0xa7c13d827d034e 0x3765fa836d0532 0xa7e2cb894109fd) (w 0x2e321b6c2990e55 0x3743b485030832 0xf9461140dd97ea 0x10441b882430a06)) (q (w 0xdc63b480dd17ea 0x80c22683ab15e1 0x17241b881d5048e 0x37403985950822) (w 0x140c1218c4117f2 0x1da429985e117ea 0x3762f081d50892 0x3720ccc0330331)))) (q (q (q (w 0x1da206ec769162a 0x113c0ea4243962a 0x13746578442848f 0x12b4258800686e3) (w 0x2c5449581d4873b 0x125421e827d0502 0x1dec0d482f10ed2 0xf961b885e10632)) (q (w 0xdc41f28c710881 0x1c0a78b9287cb 0xf961b8837907ca 0x2bc2208c0c7120d) (w 0x31c413f4247848e 0xf941b884111456 0xdc406e8bf886e3 0xdc658785d681bb))) (q (q (w 0x2fe457884b11745 0x2fe21f2c449089e 0xf9422480131a4a 0x33fc65b40138baa) (w 0x11345968af107cb 0x4c5fa88ad17f2 0x1e2c4b284950422 0x4e06e8d190bc2)) (q (w 0x2fd42278cff15e1 0x127c5fc8cb7115a 0x152c0098c3511d6 0x1e2c4b284951236) (w 0x4e06e8d190bc2 0x4a108c23f0655 0x3742f0878b190e 0x241e29e8bc48027))))) (q (q (q (q (w 0x1e2c1438d190026 0x241a009c5e101ba 0x16443084907850e 0x2fe24e1c62513ce) (w 0x29c09680af120a 0x32f42f1899f0652 0x1cc43978909116a 0x13431b86750bae)) (q (w 0xa1c4b9854b1252 0x1da448389c31756 0x19d464186ba8ceb 0x1dec2c980dd0f16) (w 0xbcc3b485e10026 0x1dec2c989c31756 0x3743c587690026 0x90c0ea40138bc2))) (q (q (w 0x3324009c5e10026 0x90e5ed8b6881bb 0x3741f68973183d 0x18b43b446758026) (w 0x112c4b18af0920f 0x176a515c7690c5a 0x14cc4838cf100ea 0x241e60b876880eb)) (q (w 0x2cd25c9c62d0bb9 0x1c825d1c43f067a 0x2eae02a841707ba 0x1da2201c403113d) (w 0x2cac44d489f96d6 0x19a310c6210e9a 0x2592033c0a10952 0x193c24f80ab1826)))) (q (q (q (w 0x1fbc68c85850b06 0x153403386210ef6 0x2fe42a587690a76 0xa1403a8cb71456) (w 0x24d40c8889f15e2 0x1784483878b01ba 0x304e45d81b48953 0x1a9c3d987e50c8e)) (q (w 0x6442a58af50a76 0x17843c580dd126a 0x1bb41ad8cc0983f 0x307c3bd86210142) (w 0x1da42e8841f0842 0x32dc5158bf901ba 0x241c3c5828500ea 0x2bc449a80330bc2))) (q (q (w 0x2b3421f4c1f913e 0x10a42128c8d156a 0x308e009846d159b 0x34645c4cb890bd1) (w 0x55c03386210ef6 0x1da4254853b05ba 0x24d40c88af1050a 0x227c611878b01ba)) (q (w 0x28ac5fc85e1120e 0x29ec2f440678702 0x12a62f0878b1a32 0x27f417980e914bd) (w 0x12a43bd86210142 0x19c2e88c1f05ba 0x1da45a289351846 0x28ac5fc838101ba)))))) (q (q (q (q (q (w 0x2bc41428075196e 0x1784483878b113e 0x1d62f0824700cf 0x2bc451e84031131) (w 0x7541c080130526 0x2b72123c5e100ce 0x18944f942858532 0x752201c905095e)) (q (w 0x12a62f08067185e 0x13c229dc3031a29 0x2d7210fc4f5043e 0x189450643dd87ba) (w 0x75461784af0ed2 0x1d244fc5e100ce 0x128c2528bd3147a 0xb742f48471196e))) (q (q (w 0x10c42a58c35007a 0xfb439889090952 0x4c39b88c711e2 0x1dec39788f703ea) (w 0x1d606e85e1113e 0xc0c301849f07c9 0x1dec397807511ee 0x7542278af1113e)) (q (w 0x1e2a03ac5e100ce 0x1d42eb8bc5048e 0x178403381d50952 0xf045ed8b8480cf) (w 0xa4c2888af1006a 0x17842eb8281161e 0x1d60338bf50ed2 0xcf404b80b701bd)))) (q (q (q (w 0x2c0420c8a31073e 0xa1c3c580df806a 0x2fd43b485e10502 0x37c68c424780ce) (w 0xa8c0338bf50ed2 0x1a5c097821081bf 0x14f40268637186a 0x152c3b485ad1252)) (q (w 0x7d439d864912e6 0x37403a872f11ee 0xb740ab82148423 0x30d45788045007a) (w 0x260c108830301be 0x152c3b485ad07da 0x1cec3248737118e 0x1d439788f703ea))) (q (q (w 0x2bc206fc1ad01ba 0x37e06f8293048e 0xd6c2318959072d 0x159c49b84f1092a) (w 0x32dc19682330b92 0x17a423684710222 0x242406e853305ba 0x192439b88c70e62)) (q (w 0x1da420c80750e76 0x1784587806717ea 0x159c59841f581be 0xc0c09786010656) (w 0x2c3c0fa89830cea 0x37429985e101be 0x23dc39b88c70e62 0x1d439d86490e5e))))) (q (q (q (q (w 0x19c5fa87690832 0x102c59d867481bf 0x37c07b8983196e 0x1cbc48488c711ee) (w 0x178403a87310e6e 0x1d62ea80dd0026 0x173c06fc5910485 0x14cc20c862513ca)) (q (w 0x14442f080750ef6 0x3de3b4806717ea 0x7d63738bcd0fc1 0x172a108c28713d5) (w 0x6442b381b10466 0xa140bb878b1396 0x14cc4f582cf04ca 0x191c587893501ba))) (q (q (w 0x3dc1b88737118e 0x18940338bf50832 0x178403a877b0ed2 0x171430940dd8146) (w 0x11b426685910b36 0x2fd420c853301ba 0x1dec3b4862500ce 0x37657885e100ea)) (q (w 0x1da4226840317f1 0x3742f080750ef6 0x19c4988bf481bb 0x178406e81d50ed2) (w 0x7543b4862d00cf 0x20a206ec5e101ba 0x24cc56140f78896 0x8d40db8685042b)))) (q (q (q (w 0x15f4680418f831e 0x1c340fd812901aa 0x1d24589834f012a 0x21c1be89a10856) (w 0x295c053843f1746 0x12bc41680a10b86 0x20e400e8621120a 0x199437f8751173e)) (q (w 0xcc164818f042a 0x1784472850d1052 0x1fec3ce87670f9e 0x2c54417862d0502) (w 0x3745c98b451022 0x2cca0c7c83116d6 0x1bfc3a8899919de 0x27dc5ac41fb86ce))) (q (q (w 0x2fb2123c9af046b 0x2ff458f434f859e 0x188c3a68b1e86e3 0xe5e0c88a3686fb) (w 0x23021f2c4391051 0x155c2d44439849a 0x184409085f3031a 0x29bc20a8d210b22)) (q (w 0x6c311893b024a 0x184418a8590824b 0xfec433418d8c26 0x15f622588048953) (w 0x8f440884390ff1 0x1a943248a63064e 0x10e616a87470e96 0x207c43c841d072d)))))))) (q (q (q (q (q (q (q (w 0x10e44ad886f1066 0x319221cc5e10d42 0x335464c84cb05e6 0x7400f843905e2) (w 0x188c0c6838c8873 0x323c1fd8884871b 0x93413786a7118e 0x10741b445a9803e)) (q (w 0x20643fc88170ccb 0x93400e85a90ceb 0x7433a4697803e 0x177415282811a42) (w 0xe4c21246a18c46 0x28041324393898a 0xb3c1c9875b098b 0x26d40bb80d3064a))) (q (q (w 0xac406823d00d6 0x231c35d84f506b6 0x9bc35386a50c8e 0x2dd434b86a10322) (w 0xa0421c861105e2 0x24c42838d21071a 0x24ec01785dd054a 0x188c0c6801f049a)) (q (w 0x2384332886280d7 0xe3400e806b10de 0xbc2ee82811262 0x7c12682f11276) (w 0x2b02035c623031a 0x21ac42f8967083a 0x7c00e824d00d6 0xbc2838d21071a)))) (q (q (q (w 0x1ae311818d1276 0x10e403583fb106d 0x141c690838d0502 0xbc2ee82a51262) (w 0x1ae311818d1276 0x222c41b82f30b51 0x132c30d887d1046 0x141c1c6843900d6)) (q (w 0x34840c6801f1262 0xa94140802f1276 0x304a035c6230bba 0x107c210803301d2) (w 0x1ea44008997056a 0x191c42e884d0fb6 0x1a9c10289330d5a 0x64413783970d46))) (q (q (w 0xb5417984ef049a 0x105417986f10cea 0x7c12684ef0a32 0xbcc12683688067) (w 0x1b0c35c8aea81a7 0x93406987f911c2 0x205c39e886281a7 0x21bc39e8818840b)) (q (w 0x4c10280d3083a 0x10dc58a84d9003e 0xa9400e82810066 0x1ac690802f0bba) (w 0x4e311818d1276 0x1ac1fd8c7d10b1 0x4c2548d210026 0x1ac07b40139a42))))) (q (q (q (q (w 0x4c4158d210ff6 0x188c4ec86231276 0x1ae1178c3c8027 0x34e5cc893b13f1) (w 0x20dc43e8c331045 0x3dc4b1843881ef 0x159c00f80d3019a 0x24c40098bbd086a)) (q (w 0x177414089550f56 0x258c67440cd8c46 0x3346368317081e 0x24c45de80130ace) (w 0x4944aa86230f56 0x3360098bbd045e 0xb8c5ed83930e41 0xbc69082c505c2))) (q (q (w 0x1644114860f0c46 0x3da069c013019a 0x348449d843907f6 0x168c2cd84350ace) (w 0x255400980cd0b22 0x7c31185dd0502 0xcc21b40cd81a6 0x5041be86f1031e)) (q (w 0x16f42c8800709aa 0x10542cd85990b1a 0x10d4009801d0a32 0xbc49d8d21019a) (w 0x188c2ee82a50502 0x16440908614805f 0xbc58a85a30b42 0x188c00980cd1a42)))) (q (q (q (w 0xbe22588068027 0x10fa019c2e71781 0x2264263848714ee 0x3364b18961170a) (w 0x2d6c220813f099d 0x34c256807681a7 0x33453b848707ae 0x2f84038807681a7)) (q (w 0x67c0ce8ca080ef 0x146207bcc4909a6 0x1dc20880f70c4e 0x311c215842517b6) (w 0x33401c85d901a6 0x34e26e800a80ef 0x136c24380210856 0x3dc069842881ef))) (q (q (w 0x10a207bc4db01a7 0x2962090c425191a 0x313c19c824d1812 0x496689801f12a2) (w 0x25c409fc2150ea1 0x31ac68d846b040b 0x332c3148d1311fa 0x2dec00a42e78026)) (q (w 0x11b4243812505ce 0x23f414080f70242 0x4c03b8ccb0bbe 0x31203bc629019a) (w 0x60c0bf805906aa 0x67c6108223037a 0x4841fc85188243 0x10a45ef829b1996)))))) (q (q (q (q (q (w 0x12c42638c47000e 0x1dc21f8443095a 0x1de5ad80cd0072 0x2f7c58980210855) (w 0x48621f84430962 0xa94243851909ee 0x176c2ee84271276 0x221203bc0cd00ee)) (q (w 0x31a2092c88b160a 0x1fca173c753125a 0x169a18bc6a90e76 0x29c48243258b22) (w 0x329c0474339933e 0x11d4678890309ba 0x127449b437d8cc6 0x126c32e438d8aee))) (q (q (w 0x112c4314393892e 0x142c4bf442780ee 0x1c63c8460886b 0x3fc093846915c2) (w 0x21f2040c4e10102 0xee400544379926 0x10e633184e10d8a 0x10e2040c4df0101)) (q (w 0xb84165443988ea 0x137c24080ff03ba 0x10e627084390102 0x335a0fdc29b03f5) (w 0x27542ef44438c4e 0x11ae2ae89d488c3 0x2212240cad310b5 0x12a643e888b0ad2)))) (q (q (q (w 0x15a4265c01310fd 0x221a27bc5071972 0x141c65c84f70026 0x169e009888c89ef) (w 0x13de2838cb909ee 0x31422d3ccb90b4d 0x32e426545a98026 0x21fa265c5a70b52)) (q (w 0xe1c4c345a798a2 0x1d2437b871b09ca 0xe1c42945a98e8e 0x183e205864e8b7b) (w 0x1c6c4c385bd09c9 0x22043a387490dee 0xa3c0aa8c5e8b7b 0x2b7c4758b4f0eb2))) (q (q (w 0x1dc32788610606 0x2d04238846f059e 0x15e42de85e50bce 0x21b4443823d0aee) (w 0x31ac4408885103a 0x1dc37245bd8026 0x216c4c782cf15be 0x16a442d46158026)) (q (w 0x15ac41286150026 0x13dc28485bd18d6 0x23822d4c4cb0026 0x185642a8427884e) (w 0x16f437184f70b52 0x132c28484f70026 0xec62144f788d6 0x216c284807710d2))))) (q (q (q (q (w 0x169e44685a70a0e 0x169a076c0ad01d9 0x15ac43645a78026 0x101441845a990de) (w 0xa9c49d86a5100e 0x6c00f87830ea6 0x177443082810932 0x16a4283862900ee)) (q (w 0x169c65c84f71686 0x13dc2b5842689ef 0x169c65c85071a5a 0x198a27bcccf084f) (w 0x11bc43685a78c4e 0x2f1c04488df0c9e 0x21b41be89fe8b7b 0xdf62a3846f0bce))) (q (q (w 0x1f943be860f14c9 0x186e16e8c888c1f 0xdf430d838b0c1d 0x242447b8a71092a) (w 0x8f42de86b90d6e 0xa9441886e9103a 0x22142bb85790536 0xa042fe8b4f09ee)) (q (w 0x109c65c856b0bbe 0x2c4ed87c886fb 0x13dc44284db09ba 0xdf61be8cb90ad6) (w 0xdf61be842712c1 0x10ea1c5c5a71971 0x1a9437082750182 0x107424c8b2d0ea6)))) (q (q (q (w 0x159c057838b0b52 0x32e42ef828111c2 0x109c66586b51066 0x1da060c37d0bfa) (w 0x32e4060886313a2 0x22b204cc37d0132 0x131c21440c18982 0x23b445683f906fb)) (q (w 0x132c21385db00ee 0x1306551842a8717 0x30c227bc00b04c1 0x333c449456b8b7e) (w 0x15de04c8013084e 0x26441c84271995 0x198c2d845798026 0x21a426e84db0016))) (q (q (w 0x29e44c245b18026 0x16f626e84db0016 0x221c2bb85b10e8e 0x26400984cb0716) (w 0x1d1c0bb8c728717 0x2c442de800b04ca 0x93400f84dd09b6 0x15dc2bc85df0716)) (q (w 0x4c21384cb110e 0x2a445440998132 0x258c1fd40a9815a 0x94433940ad8c52) (w 0xea422a88390c62 0xa6c0bc88a514ca 0xd9c03286d111ae 0x1c6438b86f70e16))))))) (q (q (q (q (q (q (w 0x1f0c04c88251a5e 0x179408987f50f1a 0x221c51482db0a6a 0xe2e0568893111a) (w 0x21fc43486ff12b9 0x2ddc42d807706ce 0x2641c5891d054a 0x2b60568893110e)) (q (w 0x21fc46a891d10b5 0x1d1c4e28b7710d2 0xe2e44380ad111a 0xa941c58ae700ed) (w 0x109e4d7888c8717 0x2641c588250a6a 0x1d2438d8887111a 0x1422d40ad815a))) (q (q (w 0xc4418780068717 0x8d42db44cb858a 0x2f9c26c80ac846b 0x2c4400582648af3) (w 0x16f626f85b189c2 0x5dc62780ad0bba 0x644446828315da 0x209443f893b1072)) (q (w 0x121c39045bf9126 0xac2bc85be8c1f 0x16fe2ed850d015a 0x74417b80e7056d) (w 0x1b6c34686590c6e 0x5e41e3840d0db2 0x246453484e50b72 0x15cc37b871b0d56)))) (q (q (q (w 0x2bfc3a387490e82 0x7c16a8087174e 0x203a073c23d0a82 0xa0414782630146) (w 0x18dc0a982dd065a 0x103436c86db0cb2 0x16e40f18575078e 0x1d2c38d8649084e)) (q (w 0x1fd43c687c30e92 0x8f4449854110fe 0x1420a9c825111a 0x2dd45c7839b002a) (w 0xb3c12f85d9054e 0x5dc1a481530bce 0x150448c8a6909ca 0x2234056851d01ce))) (q (q (w 0x1fd441283811126 0x18b431487c30f1a 0x1462bc887f0b7e 0x1d2438b81e30e1d) (w 0x1e3402886f91266 0x224c2a088250702 0x16fc316888d0c52 0x14401d8c5480a3)) (q (w 0x39e02885ad00ee 0x183a0a9c6290055 0x37410a41e3882e 0x96437f80a1002a) (w 0xd6c55287610dda 0x17745ad81e30242 0xec4078ad30bb6 0x2c5443f893b1072))))) (q (q (q (q (w 0x223420a862d1126 0x2094028885b01ce 0x28606b8ab480a3 0x327200acb110029) (w 0x265443140d788be 0x21ca073c8091066 0x2c9c08b84990662 0x16141808700865b)) (q (w 0x35c300439b8dae 0x48c02c44278bfe 0x15bc0e741238412 0x18e41998b7f0a46) (w 0x73e32a86510d22 0x16e2199c2531379 0x534064445f91e6 0x27aa064c8ad11da))) (q (q (w 0x137c005414d85aa 0x15d623689ec8a47 0x1b0a2bcc47113d5 0x11243eb4335866a) (w 0x16fe19887f48b73 0x22a22ecc0130fe9 0x111a307c7bb0f0a 0xaa4621461b8122)) (q (w 0xb3c62b42a980a2 0x1d0427385e702ee 0x2d1402846238de6 0x1dc15488688ceb) (w 0xaa633a885b0bba 0x120633a80770901 0x316426f800b13a5 0x2b402885e7059e)))) (q (q (q (w 0x2b633a888d0a82 0x2464051817715b1 0x1d1c24086f7101e 0x19d44468051015a) (w 0x247415486291126 0x2f6c497405180a2 0x152c32a40ad80b2 0xaa62f485e505ba)) (q (w 0xaa4238846f0ca9 0x12060ee82ca8553 0x45233ac00b0851 0x1f1a34bc8931936) (w 0x1ad622686a18146 0x1ade2eb892319a1 0x11fa362c265059e 0x23bc529447f8c52))) (q (q (w 0x113c35046d78bae 0x1ce433480d48db7 0x1f1c47687f3014e 0x254051807900f6) (w 0x1b6c3eb86b50fb6 0x16d2334c2910d8a 0x1f403f85b58a6a 0x16c32785ad0132)) (q (w 0x17c020805d007a 0x9b40db46c5807e 0x24a4167899b0f9e 0x1ec14780d519a2) (w 0x1a1c333807d00f2 0x1b1438f86490e32 0x1f1c26c8b150fd2 0x19a43f680950146)))))) (q (q (q (q (q (w 0x2c5436287e884db 0xb3c66886bd0e36 0x9b413182650502 0x9b626c86690fda) (w 0x26429a89a30b65 0x1fc4b585010fd2 0x193c136817700fa 0x17401e805b09b2)) (q (w 0x140601f805f0082 0x10543f480990b69 0x24cc38c80650fe2 0x1fc52986850d0e) (w 0xf402d864f00fa 0xfc02f804100ba 0x136413681770a02 0x5dc14886d68a03))) (q (q (w 0x9b628087ed04da 0x29c04a80d50d41 0x1f3c14d88e704c6 0x6dc0bb81870322) (w 0x1f403c807b14a6 0xf4020826d1482 0x16c02e803f00be 0x140635d86870cce)) (q (w 0x61403982250995 0x16ce4cd8acb02da 0x16cc3e782ff0bb1 0xb3c16a82f10fa6) (w 0x6b42808cd11252 0x1ed43e7450184da 0x140414782830f8e 0x290400985be8a03)))) (q (q (q (w 0x17c01e804104da 0x1fa402d805d007e 0x191456545018a02 0x25244e581870f9e) (w 0x1c5447b8719138a 0x10543f48571152e 0x9b452085010fe2 0xfc02f803d0082)) (q (w 0x14062ec805b00ba 0xb3c38d89b10be9 0xa443f986b70e6e 0x14043f6807f0c3e) (w 0x1c6c4e645b38fea 0x1fc14885d70e6e 0x14043f685b30fe2 0xa645f78b3e8b67))) (q (q (w 0x1f4c13c827f128e 0xcac16782d505e2 0x61c0c887cf19a2 0x1f403c807b036e) (w 0xf4020826d1482 0x16c02e803f00be 0x191c2d987e90fea 0x16d639d86490e6e)) (q (w 0x16d22dfc1770755 0x1fcc28087ed0522 0x1fc22dac5010fda 0x16cc3f485b5155a) (w 0x15c453f8a968b67 0x290428087ed0fd2 0x17c01e804104da 0x16cc02d805d007e))))) (q (q (q (q (w 0x10fc1ad84f08b6b 0x1cdc49b8495118e 0x14043f685b30bae 0xf4020826d1482) (w 0x16c02e803f00be 0x14043f6844d0fb6 0x1f1c1788c528bb3 0x1cbc47b86010bb2)) (q (w 0x6dc0c887cf030e 0x16cc2eb87370c8e 0x1f403c85010fda 0xf4020826d1482) (w 0x16c02e803f00be 0x9fc26f80908bb3 0xbc43e982c709c2 0x334419582cf05aa))) (q (q (w 0x1f3c2ec857b0fca 0x19240db81870322 0x175c39b873b0c8e 0x1ec2da8aad0fe2) (w 0x14043f6807d00f2 0xf4020826d1482 0x16c02e803f00be 0x14043f682910b66)) (q (w 0x2bec0c18c1c8123 0x9b63ed86b5036f 0xa1c3e387cf0066 0xa0404887cb0526) (w 0x6de05181b68a03 0xca2d9c5370c9d 0x9b404887cb052e 0x982136c0910f96)))) (q (q (q (w 0x10a454a826317ca 0x1aec33380d5012a 0xbc448080a71252 0x1c5d08c21033e) (w 0x1f5c3ed8411179e 0x9b43e3844f089a 0xa5c280807900f6 0x117a03cc0910f96)) (q (w 0x328204ac5d70a82 0x24a206ac19f153a 0x1f3c2808bc51246 0x159c0c6426d80f2) (w 0x1fd438d861f0b6e 0xbcc17f87370fa6 0x1f403f826d0bae 0x63603c87cf0a02))) (q (q (w 0x1fa40c680950fe1 0x256280807d00fe 0x1fd431289e7163d 0x1e4c17882ff0fa6) (w 0x140403e807b0656 0xc9203dc0790f9e 0x18944e189e70b32 0x1404490807a80fb)) (q (w 0xc742c8848c80f7 0x1e44dd89e500fa 0x106403d87f10c56 0x25404887cb0a22) (w 0x1fd417f826c80f7 0x1ee03c87cf00f6 0x1f43e940958b72 0x63617f82f30fea))))))))) (q (q (q (q (q (q (q (q (w 0x159c4ee85b3151d 0x253c30c80bd0fe2 0xbfc3fa84af120a 0x10401e807f007e) (w 0x175402f805d00b6 0x6343f482f10a02 0x2543ed80790f9e 0x1ec3eb844f0f8e)) (q (w 0x1ee209800680f3 0x184a03cc07904d9 0x2ddc3f6407f8c3e 0x25604887cb00f2) (w 0x2f63f483310fe1 0x63603c85dd0fd9 0x18a431680bd0fe9 0x10404a8a410026))) (q (q (w 0x17401f805f007a 0x63403c87ed00b6 0x1f2c03c87ed054a 0x2474428403d8122) (w 0x26e4433403f80a2 0x21bc20a88708083 0x1c42658bec80b7 0xfe4130405d80de)) (q (w 0x243a02fc297184a 0x1e6281897d0446 0x1e62048c24f1855 0x231c39b81b70fe6) (w 0xa4226879509ea 0x4c0284095804e 0x9420e843b0932 0x9c27a87050d36)))) (q (q (q (w 0x25604a87bb0052 0x24cc04a830d0f59 0x9c01484f50dfe 0x2d0c19887be817b) (w 0x1f0c05e88e50f6e 0x2e143ca40bd803a 0x11d405e87bb089a 0x2f404a87ac817b)) (q (w 0xcc431487be812b 0x4c3e1862d0f6e 0x1e64019879c817b 0xa4c14882870f2a) (w 0x1e52019c7bb0502 0xcc492418d889e 0x2543d480270052 0xce05e80298f76))) (q (q (w 0xbfc3db86210f85 0x9d4126801f136a 0x8c012828904e6 0x1e54354868b004e) (w 0x2543d4802912c6 0x24ec3ce40958066 0x1c1c0198799012a 0xcc4ef802907da)) (q (w 0xfdc34140298052 0x1cfc3ce89b505fe 0x8c01289611996 0x2ddc3d74033804e) (w 0x141c03b40958052 0x1edc04a87990066 0x1ebc009862d0f86 0x24fc03b40338052))))) (q (q (q (q (w 0xa43d780330f56 0x1ebc58a87b68067 0x26d43cc40958052 0x26a426c87b2817b) (w 0x4c3e180290f5e 0x1eb2136c8f7012a 0x1f0c13684990802 0x1ea422587950026)) (q (w 0xeac3ce426d8066 0x26d40d9828302ee 0x1e6411e826d0d06 0x254225879517b2) (w 0xa43d780270046 0x332a019c0330f52 0x1ebc01987a50a0e 0x2f43db40958052))) (q (q (w 0x34cc58a891d0e8a 0xcc3d280270046 0x25434180290f5e 0x332c4db879c812b) (w 0x4c3e187290502 0x1e942838027004a 0x22d401487af0066 0x12bc4564033812a)) (q (w 0xa462087ae812b 0x6ce2268794817b 0x9b601987bb016e 0x9b460a829d0365) (w 0xcc3dd84dd09b6 0x2f43d480290f5e 0x2fc22487a88367 0x1e940c680330f76)))) (q (q (q (w 0x63601987bb0366 0x30920d9c44f0f49 0x63601487af031a 0x1cdc32385bf0369) (w 0x1eec01380230bae 0x11343ca81b58066 0x1eec0c687990522 0x6d43cc426d8066)) (q (w 0x1e5405e81b2836b 0xa4413687a9036a 0xcc3dd818d0f32 0x1aa439d8c68817b) (w 0xcc3dd80bd031b 0x137407c8b608367 0x2dec29582c709b6 0x15244cf82f10f42))) (q (q (w 0x121c5ed81830366 0xa43d78027004a 0x2f43ce8287036e 0x6ce22880330f76) (w 0x1edc005899316c5 0x1f43d984db09ba 0xbfc3d087c309b2 0x9c0128549133e)) (q (w 0x1e7414380290f5e 0x63401987bb017a 0x1eec05e81b70366 0x1e920c6c7990066) (w 0x125422787a9115a 0x1a943a98965089a 0x743e182ff0a92 0x9c012818d0f5a)))))) (q (q (q (q (q (w 0x2f43ce80290f5e 0x6dc3ca80330f76 0xb945a640298f32 0x9c01189b4831b) (w 0x1eec05e879d050e 0x175c47780290066 0x1eec05e879d050e 0x1f43e140238066)) (q (w 0x15244cf82ff0f42 0x1e741438027004a 0x1edc01987bb017a 0xcc3dd83170046) (w 0xe8429840238052 0x42c09940258a66 0x20d2013c2b30576 0xa644888470d9e))) (q (q (w 0x20d2019ca47108d 0x2f64238821199a 0x82085c44b11c1 0x8667f8cf11756) (w 0x16345cd831b15c9 0x2f6c46c84288267 0x9f406582788367 0x2f605e887a8197)) (q (w 0x5320dac59b0fbd 0x8c12b426d912e 0x206c198881e84af 0xa9601e88aa84e7) (w 0x2292163c03d1471 0xf431b430d807a 0xc6e01e8650862f 0x1952025c03d0095)))) (q (q (q (w 0xf431f431d807a 0x8c01e8062864b 0x8c01e865280c7 0x8c01e864087db) (w 0xf4011865887ef 0x8c01e865c8827 0x8c01e88a688bf 0x14060118630891b)) (q (w 0x1ef22ccc0230c71 0x18f22d9c023007a 0xf453245b58046 0xf401182d08b73) (w 0x18601e806085a3 0x2aea2ecc03d15b5 0xf445d45f5807a 0x8c5b346318046))) (q (q (w 0x18e60118a488c6f 0x1ec216fc03d05bd 0x128a31ec023007a 0x2ca251c03d0046) (w 0xdfa059c03d0046 0x2b121bfc023007a 0xf4095463f807a 0xf40f8412b8046)) (q (w 0x8c2c441f18046 0xf44d54589807a 0x8c0eb46418046 0x8c08641d7807a) (w 0xf4024410d807a 0x2d601e80b48093 0x191601e80231739 0x193e01e80231551))))) (q (q (q (q (w 0x1946011803d160d 0x2a6011803d0151 0xe4e011803d0725 0x73e01e8023039d) (w 0xaa2307c03d0c1d 0x8c048403d807a 0x120c4eb81148047 0x24643e8041086e)) (q (w 0x2c9c24c832d10dd 0xbfc1cd80b4822b 0x24cc4a6844b1006 0x1d141af89910dfe) (w 0x140418640b58322 0x194e01989bc8553 0x179232aca611105 0x44c2dc465981ba))) (q (q (w 0x1972333c1f70cbb 0x2dec1134669879a 0x1de42bd877c8d07 0x26432a46858f1a) (w 0x1a1e5c0883e8cab 0x1a2e22788991019 0xe4a095c12b0651 0xc6424745998b32)) (q (w 0x18c34c823e891f 0x1a6e369848c847f 0x284a350c2971891 0x5fc61b46b58546) (w 0x12fe25f8bcc8d6f 0x1ad2362c571048d 0x17c60518a070be2 0x38a35acbdd12c5)))) (q (q (q (w 0xa9c2ef8357072a 0x72c0e4864e81c7 0x124e2498694872b 0x1c840af83450c5d) (w 0x117c33f8196868b 0x20b464e87ea8cff 0x21ac2b888190d2b 0xcc45bb886a8d9f)) (q (w 0x18b4314886f10e6 0x1b5e009805113be 0x20642bd81fb0d29 0x1b4432e41fb8dae) (w 0x1bdc48485e50d2b 0x27d438c871705b6 0x21bc04c823d135e 0x1ddc0fd886b162a))) (q (q (w 0x21cc02886d71032 0x7ee436801b196e 0xcc436dc4d910d5 0x1442ee862d10de) (w 0x1b960fd801b10e6 0x14443784d90d9d 0x1b9436b81fb0536 0x21ac05a884e8d9f)) (q (w 0x1b5c40c8b1517ce 0x2d642e8051105a 0x1b5c0fd80150d9e 0x7ee372829b054e) (w 0x1b3e2a0823d1641 0x1b3c14780a31005 0x20641318c1710de 0x21cc0fd8a090dae))))))) (q (q (q (q (q (q (w 0x2e9a372c29b00a2 0x15942a085310132 0x21cc36b881910de 0x239c1dd806b182e) (w 0x82439587f70022 0xa6c372817b04ba 0xb3c00f86d7122e 0x328a008c1fb17f6)) (q (w 0x1c6c015886d0aee 0x200c14783270d7a 0x105431485af047a 0x20642ea85e100b6) (w 0x7ec0288a090dae 0x2b2c10487f68057 0x1b5c01580110dca 0x25e421f4011859e))) (q (q (w 0x1bb4352835b0ea6 0x258c43580b5117e 0x1b3c437862d162a 0x14450482cf10e6) (w 0xa0c0fd801f049a 0x1b5c40c8011105a 0x1f8c0a9886c8023 0x1754504801100b6)) (q (w 0x7ec02886d71032 0x21cc16a86ce8023 0xcc44e7886a8057 0x1f8c436847f10e6) (w 0x14436b88191412 0xaa02dc01103f6 0xa3c3f1886d08fe 0x14436b88191412)))) (q (q (q (w 0x200c00881fb003e 0x121c090401180b6 0x2d43768acd06b6 0x2c544358c17105a) (w 0x7ec00f881912c6 0x444378be70c5a 0xae00980118dae 0x140c2c980790b99)) (q (w 0x70410181c280b7 0x2d618e869880d7 0x54e2eb88cb09d9 0x113440341c382ee) (w 0x1e1c5af8b6310c2 0x7ee1a48a930c56 0x10940fd8b5b0aa9 0x2d8c44641fb8912))) (q (q (w 0x12242fd4203910e 0x116433941fb83f6 0xc760438aa70e8e 0x51223fc46d0cb1) (w 0x5b40c244ed8232 0xec2868cda8aef 0x273c4b080131126 0x1934283803a8b5f)) (q (w 0x38c61345078b5e 0x1d4c370843b0906 0x29c178841d17e6 0x239c56588670082) (w 0x1cac0c0816d15fa 0x100405183ab0022 0x4c2d782a11126 0x33c2020c50710fa))))) (q (q (q (q (w 0x1bfa0b6c4610c76 0x2444ae8cf10336 0x216444980cd10ce 0x330c287843719ea) (w 0x1045ec887d0026 0xe0403b88fe8083 0x3360208091901a 0x214467883531405)) (q (w 0x66e0098893019a 0x1574230829b19b5 0x334428891d0336 0x3202066c0131126) (w 0xfa0cdc04100ee 0x4c0cd803f8702 0x31ac2048aee8337 0x1d5438d89af0b6e))) (q (q (w 0xd6c21f84950bfe 0x8f466d8037086e 0x1040cd88231116 0xa86009889310a2) (w 0x16dc2098543153d 0x1c6455b840b135e 0x10dc46389c50eaa 0x21f41cd888b047a)) (q (w 0x55409d44019126 0x1b64209850101d6 0x1d641e580a9081a 0x8d43628c6119f2) (w 0xa84433832d1786 0x1e2420084f1150a 0x4421b8041101a 0x3341cd888b047a)))) (q (q (q (w 0x208c009889310fa 0x4602080910336 0x112c42c409196ee 0x4426c8d1a8153) (w 0x2a2048c0910026 0x2034048829b0e52 0x24643380110082 0x1da054c3ed0ced)) (q (w 0x10401b80cd8992 0xdf209dc0910022 0x32445688ed011a 0x2c242ed84db00ee) (w 0x44048813b0a12 0x23658a80118082 0x31fa048cc170021 0x231c36f413b8082))) (q (q (w 0x2bd424386a70242 0x4ec56680131126 0x104406828910b2 0x20dc046887d0322) (w 0x292c13a419b8122 0x1c1c30286a9092a 0x212400a89911936 0xa240c8819b049a)) (q (w 0x20dc40688931046 0x18b42ee889d10fa 0x2b34243812106b6 0x4c0488011011a) (w 0x143c42c813b0082 0x42020c01111ca 0x562008c04117ce 0xfec00840418152)))))) (q (q (q (q (q (w 0x236008862912c6 0x2461bc8c3f088d 0x382054c7970dcd 0x33a205dc15b0176) (w 0x1b3a070c007095a 0x20ac40b82d50506 0x136c04b84f28243 0x2adc209413b89ba)) (q (w 0xc0c24241598816 0x8cc3ba415b82aa 0x5742ad85cb0bf2 0x106431584d702a2) (w 0x8d62a383c88337 0x1522144c2dd1989 0xa440c885d7116e 0x2cac4f3889a8543))) (q (q (w 0x17ac0e38024865b 0x1a743a382b308b6 0x174c34986730d3e 0xd243e48836804b) (w 0x2e14215846d0be2 0x258c4b0850f1066 0x4c68941c78146 0x273c01d850d0d6a)) (q (w 0x344a0e3c961038e 0x2340098b450bc2 0x169c015437996ee 0x20ac030851306fb) (w 0x20443b383810992 0x20cc0e38379006e 0x18604680131072 0x18441481c71535)))) (q (q (q (w 0x18658a806100ee 0xb221e4ca010851 0x1fec5d8801f002a 0x24c441485dd031e) (w 0x178452781c70c5a 0x561bc8061105e 0x125424c8b351721 0x24c4010882d002a)) (q (w 0x178452781c70c5a 0x63c26f8061105e 0x18441785e1149e 0x11b456682c8802b) (w 0x20a40e387fb002a 0x1784527862d1262 0x560468061105e 0x5600a80131071))) (q (q (w 0x10a41ab809b00b1 0xa242dc4021884a 0x1c6c32482d7046a 0x1cc439b873b1212) (w 0x8f414889eb0bae 0xb5401588710eee 0x26e0db880280c3 0x1cc40c7c5d70526)) (q (w 0x7401588711792 0xac0c78870838f 0x8d627682c4831f 0xb1416682e90289) (w 0x1ddc34a89e08513 0x175c398893303ee 0x1d0c273802b10e2 0x1cc449982870a82))))) (q (q (q (q (w 0xb260158871178a 0x1cdc3f9818f1031 0xcb216bc02b10e2 0x213a174c8750c4a) (w 0x260c322432d8892 0xf2e04d881886f3 0xac43882910526 0x100612e842887f7)) (q (w 0x19da204c9110ce9 0x175c4384325864a 0x12c45ef440d8056 0x111e45688ed0852) (w 0x11860fb86d10b71 0x1943688667131d 0x24cc3bb886d0cb2 0xfec2eb87311212))) (q (q (w 0xc5a241c02b10e2 0x113c40144858a96 0x141e224885c8963 0x19644c7866700c9) (w 0x265c484877710da 0xfec2eb87311266 0x1942284c02b10e2 0xfec206450f8892)) (q (w 0x151e4c184a28a27 0x24da117c22f1809 0x1254015887107f6 0x2f1443845498ace) (w 0x169e3a9892d0056 0xf9c1b188b50165 0x2f142e08b490e5e 0x1ddc610882d050e)))) (q (q (q (w 0x21c429a8b711032 0x21bc42e86870056 0x11241b285d68167 0x2cc43983fb0a6e) (w 0x167c437886b10da 0x21742cd85a30452 0x152443a84af0b22 0x159c01588710eee)) (q (w 0x63a059c407045e 0x63e43a849511f2 0x21d40c78a451031 0x125401588710b22) (w 0x14fc401418f85e2 0x1e0c3a98afd125a 0x21c4115830f107e 0x24ac438422f8056))) (q (q (w 0x20b414383658056 0x21d4178822f845e 0x1254261802b10e2 0xf9e0c78073029e) (w 0x21c41f384af0a0d 0x22e443544078056 0x10642a780791032 0x20fc1268407109e)) (q (w 0x183418c8315105a 0xbc4015887107ce 0x1f743d143e7831e 0x21cc2eb873b0c92) (w 0x21c4437828700c2 0x265404d44078056 0x21742eb872f116a 0xac438883f050e)))))))) (q (q (q (q (q (q (w 0x20b441f84071032 0xbc42578319062a 0x180a18ac3e7031e 0x8bc26143e78b4e) (w 0x63c039831510ea 0xac43882f1029e 0x12541f3414f892a 0x63e257887505fe)) (q (w 0x24da117c2251701 0xa0414481e10b52 0x20b4117827904fe 0xe740a78495031e) (w 0xac43884af10ea 0x30843f98818831f 0x20b20f0c02b10e2 0x24b40f0822f978a))) (q (q (w 0x63c41f87830ea6 0x21d41ce814f092a 0x2ab40158871095e 0x3104284884e831f) (w 0x786436857b10d6 0x10f40f084df0f81 0x125449b8365193a 0x21c40c7887307f6)) (q (w 0x63e25788750056 0x9ec1128b110995 0x12b40c781e184fe 0x12541b28c9d1412) (w 0xe74257887507f6 0x13b4166418f829e 0x15c436d42898996 0x23dc4d485ff10da)))) (q (q (q (w 0x175c43784950e5e 0xc56015887107f6 0x21d40a780b300fd 0xb24439407f862a) (w 0x20b4437807f06cb 0x71c030881880ff 0xa1410488d080c3 0x30840518a7d0532)) (q (w 0x164403f844d1006 0xac438831510ea 0x1fe0c7885d029e 0x24240a7c0dd010d) (w 0xac43885d70e62 0x4cc439883f07f6 0x12d425988cd0bde 0x20fa0e3c07f0c4a))) (q (q (w 0x71c117431580fa 0xc52117c02b10e2 0x8bc39788b513f6 0x1e440c886b0322) (w 0x18942c884190a9e 0xac438828700fe 0x21c419681c7105a 0x1e60c7885d0056)) (q (w 0x1d6432483fb0335 0x4d4555883f0f06 0x1124226884f1006 0x63c42e80b3092a) (w 0x21c403c887500fe 0x217203fc8730056 0xac438818f065a 0x4d638986748167))))) (q (q (q (q (w 0xb742f4819b88da 0x2cc3bb8b410c82 0x21b427087311212 0x217447585ab143e) (w 0x144c39788f712a6 0x1fc03c8875031e 0x1d42a840b3892a 0xac43884d910da)) (q (w 0x2cc43581c78e62 0x1e603c887500fe 0x1e422687f30795 0xac438818f10ba) (w 0x1fe226809a80f3 0x16e20c862500b5 0x11b404dc4dd0269 0x21cc1fd89e10167))) (q (q (w 0x63e015887110de 0x63e0c784890135 0x19644c7866909c9 0x21c43bb886d00ea) (w 0x71c43a40758056 0xac438805b0bae 0x1e4081887307f6 0x2d0403a418f831e)) (q (w 0x175c39889331212 0x1d61fd802b10e2 0x22b442e807f031d 0x63e03c802b10e2) (w 0x1c8a0e3c3530b61 0x260c0d786410606 0xd6c43a84f5043e 0x71c1cf83990b76)))) (q (q (q (w 0x97c65d8819006e 0x1cc420c877702ee 0x1cbc47b8737118e 0xfec2eb873b0c92) (w 0x21c403c810310e6 0x71e14288030056 0x4001865f0669 0x1b240e384e906a2)) (q (w 0x27b42a5830d0096 0xb7416d883f0d2a 0xe043bb82cf05aa 0x175c398893304d2) (w 0x63c435848307f6 0x1e4081887310e2 0x138409a40018056 0x44f5846d0097))) (q (q (w 0xfec01588710906 0x603c810310e6 0x21d403086ef107d 0x8be1fd88fa838f) (w 0x1d7c43a80091412 0xac43882010416 0x2449785608013 0x26437855d0912)) (q (w 0x82105c0a50d6d 0x2dc440c40218e26 0x21d42b880210416 0xac43885551646) (w 0xb32010cbdb0a66 0xc4c58b8527027a 0x21d4030883f1832 0x21cc2b283311442)))))) (q (q (q (q (w 0x2443780790042 0x21cc19881c68043 0x842ab820d0402 0x2fc2004c86f0012) (w 0x159c2ce8289163a 0x20fc60c831303ba 0xfec198887500c2 0x86015887100f2)) (q (w 0x844398aab0e65 0xbe4117402180ae 0x20fa09ec02b10e2 0x300443a813d0d66) (w 0x240108bdb027b 0x19fa010c86b10de 0x2dc45f8812902c6 0x20fc60c8567162e))) (q (q (w 0x6ec43a832100c2 0xcc437c871b118e 0x21cc1fd854105ae 0x21bc13480790042) (w 0x86015887110d6 0x4f2094c48310e5 0x2401081290912 0x63c435800110de)) (q (w 0xa1c64e88fa8003 0x260158871105a 0x206403f843f10b9 0x1e42e089cb06b6) (w 0xa1c2eb8737118e 0xd9203fc02b10e2 0x1fc2b3807915f2 0x26416800910ea)))) (q (q (q (w 0x28c63186d50b95 0x135430b814119d2 0x27b203fc0790c4a 0x11b403f858d00ce) (w 0x21c43128b690486 0x40c439802b0832 0x137c034406780f2 0x20fc0ee8bed0a62)) (q (w 0x17a43448553059e 0x12c236848717b6 0x2624300886d0ace 0x1cc4397890911ee) (w 0x19c43a8c9d0a26 0x24437810310e6 0x21ac000882d050e 0x1e40158871031e))) (w 0x3 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14631379034),(2,0x1980960480238088024004),(3,13825851550),(5,13020446869),(6,0xda051827813809b),(7,0xda061827813809b),(8,16913473660),(9,2089209),(10,16711598134),(13,16980582587),(14,2089179),(15,16711630906),(16,0x3c01d60e606d032416e05a),(17,0x18d02100dc066004),(18,0x3b81d607d02f01700b605201f00f0076032),(19,0x9d04680b403e01d80c8054017),(20,0x3f81f00ba05b01e00bc052),(21,16711893082),(22,0xc205b828813e097),(23,0xea04c01a80ae049),(24,0x76837015809b),(25,0xf805d02d80f0033),(27,11275534473),(28,13423018121),(29,0x7c8320150099),(30,0x32a17c03e816c058004),(31,0x3f81f80f907803981920a9),(32,0x9c02e0108078038018),(36,0xb805900e206e016809c038004),(37,15772385481),(38,0x14003680f807002d),(39,0x28003e01e00e003e019),(40,17047691390),(44,13691617436),(45,0xff078839c1920a8),(46,0xfe05e02ec15409f),(47,0x7382f016e0a9),(48,0x1fe0da03e81c40b403b),(49,0xca813805c01e),(50,0xb201f40d6024),(53,0x1d00b805682a414c088),(54,16979951764),(58,0xea06d01fc0fa05a),(59,0x7c83c01ae0c8),(60,14967062618),(61,0x78834415c09e),(62,17114734779),(64,0xeb06e036c1760b7),(65,0x26c07f02b80dc064019),(66,0x28007d01f00e005a029),(67,0xbe01f40d803b),(68,0x28007d01c00c003a019),(70,2039932),(71,0x610288136095),(72,0xe706f035c19e0b7),(73,0xc2051026812c094),(74,0x7f839c1ae0c9),(75,0x610288132095),(76,0x7c83c01d406f),(77,15503950025),(78,0x7f835c1760b7),(79,0x5e02dc13a099),(80,0x3981ae0c806282e4132095),(84,0xff073837c1ae0b7),(86,13490290844),(89,15503794269),(90,0x13102600b0038004),(91,0xc205b8288132097),(92,0x73835c192099),(93,0xb805b827c132088),(94,0x3e01cc0ba05b02a00f0052),(96,0x1fe0ee073835c1920a9),(97,0xd7061028813e097),(98,0xd706102dc144097),(100,0x1ce0d706482d8146098),(101,0x1ac0b805b8298146098),(102,0xf9078039c1ae088),(103,0x7f02d815c07c032),(105,15503786178),(106,0x1ae0b7054829c14409e),(107,0x1b40d605b01fc0be03f),(108,0xff05b82bc146096),(109,0x7f033c17e0b6),(110,15704498285),(111,0x2000ff078832415c0ac),(112,0x2000d706802b813c098),(113,0xf90648314158099),(115,0x4d81e00d605b02600e003b),(118,0xd881780b605701d808003e019),(120,0xb201b00a204e026012005201c),(121,0x13a08d016807c03c01d80a803c01c),(122,0xc205d828813a09b),(123,1892552),(124,0xc205d828813e09b),(125,0x1f80f007303580fe056),(127,0xdb06102ec14409b),(128,0x78039816c0a803c81c00dc038),(133,0xf907801c00ae049),(134,0x18d0ad01ac0bc05b029013807e03a01b80cc05c004),(135,0x14001f00e006001d),(138,0x7f03f01e00e606d03580fe05f),(139,0x1cc0da06b01fc0cc05f),(141,0xdd05f02ec15409d),(143,0x2f80e605d01f40cc05c),(144,0x6b02d815007d038815807c03b),(145,0x6602f414a095),(146,0x5a81f80f007501fc0f802a),(147,0xeb05d82dc15e09a),(149,0xa0013807c03c01c00b8036018),(150,0x1200108070030017),(151,0xbf01fc04201f),(153,0x10007f83c41d60b7),(154,14765596834),(155,0x5f826c07f01c00dc06401f),(157,0x7382e0150099),(159,25703719020),(162,0x6d0270136097),(166,0x7d03c8170076038),(167,0xbe03a80fa03b),(169,0x790360110070024),(172,0x30a17e03f819c0b602e),(173,0x1fc0d606701e00e003e019),(175,88521290514584),(181,0xf1075832815e0ad),(182,0x7c836c1900b8),(189,11476992165),(190,0x12401600a004a022),(194,0xe605702a014e0a2),(196,0x13603f80dc052023),(198,17114833083),(203,0x24c03601700a004e022),(204,0x250126033012407003601800b8052019),(205,13490208861),(208,0x1dc0e7064831815e0a9),(213,0x7f83c01d00b805b82a4146088),(217,1671340),(218,0xff078835c17c0af),(219,1384601),(221,0x1a903881b00ce02f),(225,0xa503c81b0088038),(231,0xb501c40d806b026011407402c0110070024004),(234,0xfc07c03a80f006d),(235,0x62408a02c0110070024004),(239,0x5f02ec15a094),(240,0x19c0be05d82dc15e096),(241,0x1000788334138098),(247,0x5f027407d01f00ec06402d),(248,0x28004e02600f807802c0148078032004),(249,0x26007001e80c405c028),(250,0xff06b832415c099),(252,0x7d03701ac07802a),(253,0xfd06b02f00f2038),(254,0xea05702ac14a0a2),(255,0x10007f83f41e20eb),(257,0x3f81e00ea03f01e4088038),(258,0x3c01d40e603f81f40d8037),(264,0x7d03c8170078037),(265,0x7d03c8170076037),(266,27985420396),(268,0x12a01d00b0056027),(270,0x17e0b301fc0ce02f),(271,0xb3019c08c02f),(275,0x5e02ec15e09a),(278,0x4001fe0ce05f02dc13c096),(282,0x1b40be05d82a8136097),(283,0x17003881b80d802f),(284,0xd70610288132097),(285,0x17003881b80d602d),(287,0x1c009c03101700b005001e),(288,0x3c41dc0be05d82bc15a0a6),(291,0x1fc0e206e036016c0ae029),(292,0x7f839c1ae0b7),(293,0x1a103701b00d602a),(299,0x1080740360198088024004),(309,0x6742cc067029011806e017),(310,0x16c0a803e81e40b803b),(311,0x26c0e606b02e813003e01c00dc064029),(313,0x1e00e605401fc0fa028),(322,12617965721),(324,0x36819c0be05d82dc154097),(325,0x6f82e8136095),(326,0x1e00b604c01e40e0039),(330,0xfd075837017809c),(335,0x3c41d00e7067031817e09e),(336,0xf206701f00dc052016),(338,0x3381380840370138078024004),(340,0x13008402c0110070024004),(343,0x14a02f8168096045),(344,14899929159),(353,0xbe05d82b414609a),(355,0x3381380840290138078024004),(356,0xda03e81c40b4037),(360,0x3f813809803f01d80b0038004),(367,0x1f009803d01d00b0038004),(371,0xbf82d8130079),(372,0x1e20da06b82ec0fc05a),(387,0x17e03f819c07602f),(390,0x18402600b0038004),(395,0x18902600b0038004),(397,0x18c02600b0038004),(398,0x1f40d805f02d80ec06e032),(400,0x2e016603881b00ce04f),(402,0x12102600b0038004),(408,69827377897575),(409,0xce8148076023),(412,0x26c0ff06b80ec070037),(413,0x35a0520250118088043),(415,0x6d03381960c5),(417,0x166038819c05e026),(418,0xfc07c03c01b80d70680278138098),(422,0x1f40d805e02e016c0a404a),(423,0x1fc0bb05b02b815403d),(428,0xf006b83441900c5),(430,0x7f033817809e049),(435,0xd082e00fa06b),(436,0x15c0a403e01c00dc064019),(438,0xb70540288132094),(440,0x8003fc1ce0be),(444,0x34217e0b301fc0fa0670160078038004),(445,0x7f83a81780bb05b82b81580a2),(446,16711999578),(447,0x1c409c04c0188078038004),(449,0x3400b805b81fc0d6067),(450,0x2fa07103601ac0ce049),(453,0x5680cc05e02e016c0a40480238088024004),(454,0xfe079038816c09e038),(455,0x3c41d80e706482e016e0a9),(456,0xe605c02dc150096),(457,0x18c02f816c0ae02e),(458,0x35816c09603b0158078038004),(459,0xce05201d80e006e029),(461,69825900961833),(462,14967038126),(469,12282265753),(470,0x15a0a501a80bc05b029013808401a),(471,0x17e05d02d80fe06e),(478,0x7503381960c5),(480,0x1e20e805c02b4152088),(482,0xb505280dc06b02d013808402a),(484,15772385474),(492,0x1fc0fc0780398130018),(494,14832697541),(498,0x3420c805b014809003b),(500,23892557932),(502,0xc8813805c01e),(504,27985420365),(507,0xcc813805c01e),(508,15503384725),(509,14630469689),(512,14765498533),(513,17114734807),(514,0x4d80fe05701d80e006e019),(516,14765629602),(517,0xbf01fc0b601f),(518,0xbc03680b4038),(520,14429905055),(521,0xc2813805c01e),(522,16980582641),(525,0xe6067032018e0c5),(531,0x2fc0da06b02d80fe06e),(537,17181958359),(538,0x39c1920b805b82c0152088),(539,0x1fc0fc07803980f806f),(540,15772377271),(545,0x7c839c16e0a8),(546,0x1ae0c205f02e016e0a9),(547,0x1ce0dc06b832416c098),(559,0xc6013805c01e),(560,0x5900ba05a01e8094038004),(563,0xa703c81b80ce038),(565,0xfc07803a81d20db),(569,0x5d82e015a0a9),(574,0x1fe0f0075039813e09b),(575,0xbe03a81ba07d),(576,0xeb05e02ec15a09a),(578,0x31207d03680b0038004),(582,0xc4013805c01e),(583,0x7f833817e0b7),(585,16980517052),(593,0xbe05a02b013805c01e),(596,0x1f80f007503980f806f),(600,0xda04c01e40b4049),(605,0x5f02dc13e099),(606,0x7f83780de03f),(607,0x7f835c19e0c9),(608,0x6e8320184094),(610,0x7583081780a4),(612,0xf9073835c192088),(613,0xce05e02ec16e0aa),(617,0x17a0b805682a414c088),(633,0x7382e0150094),(635,0x6102f01700a2),(638,0x7f83b816e09f),(640,0x1850210088024004),(643,0xda06b01e40b4049),(647,0xbf01fc0f205a02480f805c01e),(653,0xf107582ec15a0a9),(657,15771910293),(660,0x14009801c00ba03c01c00b005001d),(661,0x6602ec148094),(662,0xef07582f817609a),(668,0x10007f83c416e0af),(669,0x2fc14003f80f007001f),(670,0x17903e80f807001d),(671,25233924121),(675,0x17e0b301fc0ce05f02d015805c01e),(679,0x4001fe0f1068032415e0a9),(682,0x7e83b41d609c),(685,0x7e83c41da09c),(686,0x7e03c01da0ea),(687,0xe605b01fc0cc03f),(693,0x1fe0e8073832416e0a9),(698,0xdd03e81e40d8038),(699,0xe605702a014e0a5),(700,0xfa07902d80f007001d),(702,0xe604c01980ae049),(708,0x1f80de06a033013805c01e),(711,0x7883bc1d609e),(712,17114587310),(715,0x7883bc1ce09e),(716,0x2f816c0ae0420170088024004),(722,0xfe07803bc1d40e6),(729,0x2d814c09c03b0170088036004),(730,0x1950210088024004),(732,0xba05a02600b0038004),(734,0x7582ec1720a4),(735,12282175525),(737,0x4001fe0f106f033c1740b6),(738,0x2000f1076034017e0af),(743,0x4001e20ec068032415a0a9),(745,28991701042),(748,0x33815c08e02e0110078024004),(758,0xbe01f40b802d),(761,0x10007e83c01bc0ac),(762,0x18802f811c07e02e),(771,0x3f01f00e605d02d815007c),(772,0x5a81d40d6036015809402a),(775,0x7c01e009c042017008803c012),(778,0x7c83c0190070),(781,0x1bc0d7063030814409b),(782,17114833137),(784,0xff07c83c41ae0bb),(785,0x19c07c82a40fa06c),(787,1892501),(792,0x980420148094038012),(793,0xb604c01e40d8044),(794,0x10007f83ac1ae0b7),(795,0x31017e03f80f8062021),(796,0x18d02d814c044004),(797,15906439365),(798,0x2d813008403b0160088036004),(799,0x1300580280128088038004),(801,0xfa07103701b00b8050),(802,0x6842fc16603f81f40ce04e0160078038004),(803,3481897),(804,3547457),(805,0xf805e02d81500a4),(807,0x35816c09602e0160078038004),(808,0x5f80fe05a02b00f805c01e),(809,0x33a0f805d02d80f0052),(810,0xf007501fc0f006f),(811,0x6b40bc03e010007c034016),(812,0xbe03a80fa05c),(813,0x1e20ee073835c192099),(814,0xba05a02600f4058004),(816,0x4d81f00e605b01e0076029),(817,1794196),(818,0x16c0ae03e01c00dc064019),(821,0x1da0ea05e02ec14409a),(822,3219739),(824,24361189426),(825,28253503538),(826,14765539490),(828,2449701),(829,3252517),(833,0x6602ec15e09a),(834,0xfe07503980de005),(836,0xbe01f40b803b),(837,0xfc06201f00f2049),(838,3186987),(839,3219755),(842,0x2c805d02d00f4058004),(843,0x5981fc0fc07503980f8046),(845,0xa5813805c01e),(847,3547451),(848,0x5e02dc15a0a9),(850,3449143),(853,3383611),(854,3416379),(856,3383643),(857,0x7e83b01b80bb),(859,0x5b82a4146094),(863,15906603213),(864,3416411),(865,27985068082),(867,3318085),(869,0xa2012c090045),(870,0x1e00ea03e81e4078038),(871,0xfa07101f00f0070029),(872,23891517517),(873,3219787),(874,0x76837415a094),(880,3449175),(881,0x1fc0fc07801f00de06b),(883,0x7f837c1ae0ae),(884,0xea05b01fc0d403f),(885,88521290481813),(890,66527701696548),(891,3449189),(892,3481957),(894,0x5c01f80f005401f00dc06c),(897,3121463),(900,23892369573),(901,3416427),(902,3481963),(903,0x17c0b801f40e206c0270120052004),(909,3481969),(910,0xfd07602ec16e0a9),(912,0x10006e0340138098),(914,0xb201b005a029),(915,0x28003c01d80dc060029),(916,0x7c839c1920b8),(917,0x5c02a0144094),(918,15503655080),(921,0x7e83b01b80cc),(922,0x1a10b304d80ce05701c00dc064029),(930,0x5b02a0130039),(935,12617973923),(942,0x17003e81c40dc050),(943,17114833069),(946,0x17e03f8178076037),(950,0x17e05d02d80fe05e),(951,0x7403981ac0d00670324152099),(952,0x1cc0a803f81f40e2028),(959,0x1b80db0640314174095),(961,0xbf01fc0bc03b),(963,2072729),(967,0xeb06b830816e097),(968,15503687864),(973,0xda05e82e813c09b),(975,0x26c03e01d80e006e026),(977,0x28007903880f8078029),(979,0xb201ac05a029),(988,0x26c07f01d80e006e016),(992,0xeb06b83181840b7),(994,0xd705f02e016e099),(996,68727060791364),(998,69827109437495),(1000,0x2cc0ff078835c17c067),(1002,0x2000ed06e0334138098),(1004,0xbf01fc0dc03b),(1007,0xff07883b81ae0be),(1009,0x7f03881ac07c029),(1011,0x7f037019c07c026),(1015,0x7f037019c06e029),(1034,0x3a81cc0c805b02a00fe048),(1064,0x1f80f007303200fe048),(1098,0xd606402d80f2036),(1099,0x5b02a00f2039),(1100,1605785),(1102,0xfe07e02d80f803f),(1104,66525956866098),(1105,8388976681),(1110,0x7383781ae0c9),(1111,0x2fc07f03881ac076037),(1112,0x17006881c40d8029),(1113,23892107372),(1114,3383607),(1116,0xf206701f00dc064029),(1118,0x16603881ac0ce026),(1121,0x7f833817e0bb),(1122,0xff077035c17609f),(1123,3481959),(1124,0x17c07802e80fa05c),(1127,0x75037c1960c5),(1129,0xcc05d82b4134094),(1131,0x16a03e81b80d604a),(1133,0x16a03881b80d602a),(1134,0xdf06e0358130097),(1136,0x7c83c00e0018),(1137,0x166035819c0ae04f),(1140,0x10006b834014009f),(1141,0xbf01fc0ae01f),(1142,0x73835c192096),(1146,0xff075837816e0af),(1147,3383679),(1149,0xfe079038819c07c038),(1154,17114521750),(1156,3416445),(1157,0x6b82f816e099),(1158,0xe706f035c186096),(1159,0x10007f83c41ce0be),(1161,0xf906702dc13c096),(1162,0xd605d02d80ac033),(1163,0x7e033417a0ba),(1164,0xb201f40e2024),(1165,0xbf01fc09e03e),(1166,16711753897),(1167,0x7d03c81b0076038),(1170,0x790338118070026),(1171,25703686200),(1174,3449209),(1175,14765629641),(1176,0x8003e41e20c9),(1177,3416421),(1179,0x7f03c81b80bc038),(1180,0x1f00b60540288130094),(1182,0x2fc07f035816c09e03e),(1184,0x6702fc14e09e),(1185,0x10007f839c1ae0cf),(1186,2924841),(1187,0xff05e02ec16e09a),(1188,0x16603f81c40ce026),(1189,0x16603f81c40ce046),(1190,2916357),(1192,0x7f02e816c03f),(1195,0xbe81b80ce026),(1197,0xbe01f40e203b),(1198,0x166037019c0ae049),(1199,0x1d80bf05e02bc15a0a4),(1201,17181909145),(1202,0xbf01fc0bc037),(1204,0x3f81f80f805d01e00dc05c),(1206,0xfe07d03701b00b803e),(1207,27918278712),(1208,0x2fc0f007503980fe037),(1210,0x6b833c192096),(1211,0x3a81cc0a803f81b80d4037),(1213,0x17e03f81c407602f),(1216,0x7883b41d609c),(1217,0x17e0b301fc0ce04f),(1218,0xbe01f40d605c),(1219,0x17003881b00a0029),(1221,0x2c80fe07803a80fc044),(1222,0x1fc0dc03e01c00dc064026),(1223,0xbe01f40d603c),(1226,0x13602b80ec06e019),(1227,0xb201f409a049),(1230,0x5f00fa06c0288138090004),(1231,0x13601d80e006e016),(1234,0x16603f81ac0ce046),(1235,59379131236388),(1236,0x17e03f81c40d605e),(1238,0x1e20ec074034016006f),(1239,0x17003881b80d8029),(1241,0xf804c01e0072037),(1246,27716632626),(1247,0xd606402e80f203a),(1248,0x2fc0f007503980fe05e),(1250,3449191),(1251,0xf007783a81cc09f),(1252,0x3f01e00d705f01f00de067),(1253,0x166037019c06e029),(1255,0x7c839c150099),(1256,0xf9073835c192098),(1260,0x8003fc1dc0d7),(1264,0x7d03c81c40b8038),(1265,0x16a03f81c40d604a),(1268,0xbe05c02dc1520a3),(1269,0x7d03c8170078038),(1270,0x7d03c81b00b8038),(1271,0xfe07d03701ac0bc05c),(1272,0xfe07d03701b00bc05c),(1274,0x7d03881b8078030),(1280,15772172437),(1282,0xfe06f82fc1740ae),(1283,16980353196),(1285,14429970591),(1287,1892548),(1288,0xfd07803a81b809d),(1290,0x27407f01e00ec06e01a),(1291,0xe705f02e016e0a9),(1292,0x16a05581c40dc06b),(1293,0x6f035c1920c3),(1294,0xeb05f02f01760a3),(1295,0x17e03f81ac0ce05e),(1297,0x7f837817c06f),(1298,0x1d40e605401fc0de028),(1299,0x6f035c08e017),(1302,0x1fc0ef05e02ec16c0aa),(1303,12617810073),(1305,0x4d81e00b605401c00ce03b),(1306,0x59024806c01b80cc058028),(1309,0xd0816c086032),(1310,0x6f035c16e099),(1311,23891968036),(1313,0x17e03f817807601f),(1318,14429184023),(1320,0x15009802b80dc050017),(1322,16979927193),(1323,0xfc05d02d807a036),(1324,0x6801ae07f01f00e006e032),(1325,0x1f00ea07301fc0f006f),(1326,0x7d0360110078024),(1331,0xbe01f407602d),(1332,0xb201f405a029),(1333,0x13a08d01fc0b403c01d80dc038017),(1334,0xc205f828813e094),(1336,0x2fc0ea05b01fc0d405e),(1337,0xfc06402600f8079),(1338,0x2fc0f007302d80fe05e),(1342,0x5b8290132094),(1344,13624737989),(1345,14765613256),(1346,0x166037019c052023),(1347,0x9b03981ac0ba05b02a00ac038),(1348,0x27403e01e00ec034013),(1349,0x4001e20ee076039c19e0c9),(1350,0x1f80e706f03240f8056),(1352,0x17e03f81c40d603e),(1354,2072724),(1356,0x1d40be05d82b814409a),(1360,0x2fc0ea07301fc0e205e),(1361,0x6e832018a0c2),(1363,0x7d03600ec06e01a),(1365,14832074842),(1366,2072817),(1367,0x5041ae0ba03f80e006e032),(1368,1802309),(1369,0x7c0358092019),(1372,16980213949),(1374,0x2fc0f007502d80fe05e),(1375,0x5b026c130097),(1379,0x1d80eb05e02c015a0a3),(1380,0x1500288138090045),(1381,0x7c82f816e0a6),(1382,0x1cc0dc06b832016c098),(1383,28253716548),(1384,25569361988),(1386,0xf1074032418c088),(1387,0xa403b01c00dc064016),(1393,25569148978),(1396,0x17e03f816c0ae037),(1397,0x28007d03880ec06e029),(1401,0xf10740324188088),(1403,0x2fc0ea07302e80fe05e),(1406,0x6b82dc14c099),(1407,0x7d038819c07802f),(1408,0x1d00b805b82a4146088),(1409,0x4d81f80ba05b02a00f8067),(1412,0x7c839c16e0a9),(1413,0xff07582ec15e09a),(1414,0xfe07782fc16c09e),(1417,0xc305b0278130097),(1418,16712081639),(1419,0x7f83bc1d609e),(1420,0x8003fc1dc0cf),(1421,0x2e007103601ac0ce030),(1423,0x8003fc17c0ae),(1426,0x7802fc1620ac),(1427,0x1fc0fc07803981ac056),(1428,0x78039c1700b705602a4148088),(1429,0x10007f83c41ae0cf),(1430,0x17e03f816c0ae03e),(1431,0x10007f83b81760b7),(1433,0x17e03f81ac0ce03e),(1434,0x4001cc0de064031c184098),(1435,0xff06b82dc14c09f),(1436,0x17e03f816c07c01f),(1438,0x2fc07f03881ac0b6057),(1440,25502392365),(1441,16980582619),(1442,16712081577),(1443,0xd705f02e016e09f),(1445,0xf905e02b0144094),(1446,17114833084),(1448,0xff05d82e016e0a6),(1449,16980517100),(1450,0x7802f41620ae),(1451,0x7c0358190098),(1452,0x17e03f81b80b6057),(1453,157),(1454,13691846853),(1455,0xf006b02600f2070),(1457,0x7903881ac088038),(1458,23891640325),(1460,0x10007883781b80c9),(1462,0xc305f82d8130097),(1463,0xbe01f409a03c),(1465,3137883),(1466,16711622793),(1467,16711999657),(1468,0xed06602dc1520a4),(1469,13691756731),(1470,0x6602ec1700a4),(1471,0x16a03881b80d604a),(1472,0x7e82f81760aa),(1473,0x3c41ce0c9057029813c097),(1474,1802393),(1475,0xbf01fc0e202f),(1476,0xfa05c01f00f0070020),(1477,0x26c07f01d80e006e026),(1478,0xe807383401920c3),(1482,0x6e0334192094),(1483,17114734799),(1488,0xbb05c02dc15e0a9),(1490,0x4d81fc0e605d02d815007e),(1491,0xfa07103701b0076029),(1492,0xf005d01f40da03a),(1494,0x7d03601700a4032),(1495,0x3a81cc0d605b02a00fe056),(1496,0x7f03e81780b803b),(1497,0x7f03e81b00bc03b),(1498,0xfd06e032417a094),(1499,0x2cc0de06b81fc0d6067),(1500,0x7f03e81b80d803b),(1501,0x16a05581b80d806b),(1503,0xba04c01e409203a),(1506,25233924151),(1509,0xf106f03701920a0),(1511,14430101705),(1512,0xf9075839816e0a8),(1513,0x2fc0ea07302d80fe05e),(1514,0xd60618278130097),(1515,0x35819c0c80638278130097),(1517,1810604),(1520,0x1bc0d705b0278130095),(1521,0x7682e015a094),(1522,0xfc06e82f41740a5),(1523,16712081609),(1524,15906480276),(1525,0x7682f015a094),(1526,0x1fc0bc05d82d815c0aa),(1527,0x7f83c41ae0be),(1528,0x79037019c070026),(1531,0xf1073833c1920a6),(1533,0x7f033c17e0ba),(1535,0x7e82b4146094),(1536,17114833132),(1537,0xea04c01e40d4039),(1539,0x5e02e01520a3),(1541,0x7f035819c0bc026),(1542,16980582569),(1543,0x5b02600f2039),(1544,0x7c832416e0a9),(1546,0xe705c02dc152096),(1547,16712081591),(1548,0xff07703781760b7),(1549,0x5d82a813e097),(1550,1409172),(1552,0x5f02dc15e0a9),(1554,0x7382dc152096),(1555,13154746516),(1556,0x5e828413c098),(1558,3137899),(1560,0x7382f816e0a9),(1563,0x5b82a4148094),(1564,0x2c80fc07803a80f8044),(1565,0x3f81e00ea05b01f80f2044),(1568,0x73835c1920b7),(1570,0x7f83f41dc0cf),(1571,17248805060),(1572,0x5e02e015a0a9),(1573,1802435),(1574,0xd0814806e023),(1581,0xe206e036019c06e029),(1582,0x1ac0be05b82bc15209b),(1584,0x16603f819c0ae04f),(1585,11879686292),(1587,0x17807f02a00fc079),(1588,0xbc02d8130079),(1589,0x7e03c01d406d),(1591,0x7483781b60ba),(1594,0xc205c02a0144097),(1595,0x1fc0fc07c03c01cc078),(1597,0xf806b0320130078),(1602,0xfc06b03200f8079),(1604,0x17c07803a80fa03c),(1605,0x5d0278136095),(1606,0x73035c1900c706282d8130095),(1608,0x1fc0fc078039817403a),(1610,0xfe07801f80fa06d),(1611,0x3e01e00ea05d0110074038),(1613,0x1f80ea07301fc0f806f),(1615,0x3781ae0b7057028813c097),(1616,0x1bc0d705b82b814409e),(1617,0x17003881b80d6029),(1618,0x2000ff07883ac1bc0be),(1620,0xba04c01e40ae03a),(1621,0xd605d02600f203a),(1622,0x7e03c01d40b605401f00d8067),(1624,0xb303f01d40e605b02a00fe07c),(1625,0x13a09501a807803b01900b004401a),(1626,0x7f035819c08c03e),(1627,0xfc07503680da05a),(1629,0x5e02dc1520a4),(1631,0xe605d01fc0cc03f),(1635,0xfc05d01fc0f803f),(1638,0x6702900ec06e029),(1641,0x1f80ba05b01fc0f803f),(1646,0x6782e8136095),(1648,0xfe07c02d80f003f),(1650,0x17807c03a815006a),(1651,0xb202940d8044),(1652,0x10006f034013c098),(1653,0x2e007103601ac0ce029),(1654,0x1d40bc05d82b014409a),(1656,1794244),(1659,0xce05f82ec16e0a3),(1660,0x166037019c0ae043),(1661,0x2fc0f007503980fe03e),(1665,0xbf82e00fa06b),(1666,92369178271801),(1667,0x1f80ed05d02dc1520a4),(1669,10805797016),(1670,2072733),(1672,0x3c41d00b805b82bc152088),(1678,0x3c015007f03e81b80ce037),(1679,0x10006f0370136098),(1682,0x7383781ae0cf),(1683,0xfe06e03601ac09403e),(1684,0x7f03881ac09403e),(1685,0xbc05d82b414609a),(1692,0x7c82ec15a0a9)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2476096 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeec039834f13d5 0x15c0ee853109be 0x53441f40098aa6 0x19e0158871050e) (w 0x1a6015821110e1 0x1d400481dd1459 0x17f40338069059e 0xac438828704d2)) (q (w 0x1cc449989968013 0x213c3bb865d0bae 0xac43882870002 0x16e2033c00903ce) (w 0x1cc429e890916de 0xa1c3bb85d700ff 0x79c015887105fe 0x179a004c0670012))) (q (q (w 0x1fc4848649009a 0x1a4033c7310e76 0x21c417f82870eee 0x339c13240698056) (w 0xefc1e68059014a 0xb3c3bb85e30cba 0xd041f1407f85b6 0x138420b800b0766)) (q (w 0x10a45ed80a500b2 0x1fc2f2853300ea 0x1cc4484893300d2 0x21bc0048bdb081a) (w 0x260158871050e 0x21bc0048aad10e5 0xb2468688728013 0x4241bf40698012)))) (q (q (q (w 0x2854126891b026e 0x20fc1df8329064e 0xa543598733059e 0x2a4443680690aaa) (w 0x1ab447b88b50c92 0x1cbc39d88731556 0x242eb82c90e62 0x21c43bb828705fe)) (q (w 0x85c28740098056 0x192419483270262 0x23dc3c187d90e76 0x1a617c85d70e5e) (w 0xb3c03fc2850961 0x2441683fb00d2 0x4427802b10e2 0x21c4172807e80d3))) (q (q (w 0x20b4000884f0056 0x1a441f88730012 0xac03f88708207 0x44278009105a) (w 0x1fe20480588013 0xfc42dc810708da 0x1cc448485e91682 0x175c3bb8009059e)) (q (w 0xac438810307f6 0x20fc00482e109c2 0x26081807500d2 0x213c00482e90a0d) (w 0x601588710002 0x19c65b82f11949 0x20fc16a8689010e 0x175c39889090002))))) (q (q (q (q (w 0x21d431280790eee 0x21c443983fb0012 0x1a52000caad0056 0x15044f085e705b6) (w 0x21d43bb818d10e6 0x24cc01588710012 0x21bc20687311212 0x17ca015c3fb0002)) (q (w 0x184439875f0c3e 0x4437802b107e 0x6004887500f2 0x4b2004c41919d1) (w 0x464006402b864a 0xff430d82ca80c3 0x138426f852f07fe 0x1a650d823880cf))) (q (q (w 0x27c4a3814504f5 0x3ca03ac2990626 0xc8c336831703d2 0xf1203cc2f90c6e) (w 0xe0cb81690006 0xaa204fc56f046d 0x2242079c3a90746 0x7c423410380a2)) (q (w 0x244c11282888213 0x2f3c003830f1596 0x4a660b841100ee 0x1dc41238bd10ca9) (w 0x42ea844310be 0x14419885ad0252 0x137c1e4412d8a82 0x2a8447b86228263)))) (q (q (q (w 0x45c69c8bdb0262 0xcc42a0812d1612 0x3ea08bc12900a2 0x2c245a288550216) (w 0x270207dc0511822 0x4545e888811a06 0x3ec028829b182e 0x110c09485e1022e)) (q (w 0x1784094811701f6 0x42e15f809281f7 0x23208bc4df0f1d 0xdea07dc01301f6) (w 0x32ea094c0530232 0x5b407d412d9166 0x177c286846a827b 0xa6c07d8b43027a))) (q (q (w 0x4f423a8080827b 0xf44216408181f6 0x14bc1658b7b07a6 0x4f658b8b0c81f7) (w 0xb2c2988be916f5 0x77415e8b4a82c7 0x52c07d813d02c6 0x2042708a010126)) (q (w 0xf4c21640fb89be 0x1620b1c3bb067e 0x58c2988be917d6 0x3d40a3813d057e) (w 0x137c27080ff011e 0x3d604080fb0582 0x20407a801301b5 0x3d40ef805881eb)))))) (q (q (q (q (q (w 0x3ee07a84290236 0x3ec1f083d30a61 0x23c16640fb8852 0x3d427080fb09be) (w 0x46e047842881f7 0x19d407d81dd17b5 0x1afa07dc4e109be 0x14b407d416387c2)) (q (w 0x137c08d40fb81ea 0x2f6a08dc4e101f6 0x137c047811b03be 0x3d607a84e101f6) (w 0x1da07dc1d70919 0x334213411b962a 0x2645bb89cf006e 0x4c0288b1501ea))) (q (q (w 0x26bc43140cd8102 0x2645bb811b102e 0x218a08dcb1501ea 0x35c43088170fc6) (w 0x1d5438d811b13a2 0x273c07a8499019a 0x14458a808116ee 0x10a2066c4510026)) (q (w 0x46e23680d78c4e 0x2c5404c80cd13e2 0x14407a801b0022 0x4406e837d0026) (w 0x1da00dc0f50036 0x30340098b45007e 0x374102403f8036 0x54009808d00a2)))) (q (q (q (w 0x26600d80f50102 0x1442af813f0c01 0x37400d80810c42 0x26420a801101ea) (w 0x44c0b2863e819b 0x179c5a0852109d6 0x1bdc484870b0692 0x1d4c3a883c3084a)) (q (w 0x1804693876308da 0xbfc3f7897712da 0x1884028803f002a 0x3d406e801b0102) (w 0x33404c84150022 0x9d45268a70819b 0x85414186a30ea2 0x542bd81910dd2))) (q (q (w 0x105400880dd0102 0x14400d80cd144a 0xfc07a80990c42 0x43c09780fa827f) (w 0x139c27281af0656 0x282c161805881f7 0x2f8455f8357026a 0x10945c280a5191a)) (q (w 0x1d242f2846d0852 0x29c13a80fb0df2 0x94424a8441087e 0x29640c4808517a6) (w 0x85435186b90ea2 0x1054342801101ba 0x21dc2bf85810abe 0x20400a813f0506))))) (q (q (q (q (w 0x14400d80cd144a 0xfc07a80990c42 0x258c2be88148023 0x18b45a280511262) (w 0x217c07a80810026 0x206a01fc0110036 0xbfc47b87e30c46 0x4c046805112e2)) (q (w 0x21e429a8081002a 0x3d400d8877007e 0x23468e8050807f 0x258c01740cd8026) (w 0xbfc5d7835f196a 0x2d145f38051102a 0x20400a80130c5a 0xfc008801b01ea))) (q (q (w 0x5bc0fe40118132 0x10940508acc8037 0x1a2400f402f8852 0xbc484846d0022) (w 0x9a4126830514b2 0x7c046801300a2 0x17745f38b150022 0x1c0c4ad402f8c5a)) (q (w 0xfe36787f9080a 0x13245578aeb0ee1 0x2dd4046801300a2 0x7c14d8015049a) (w 0xfc09040818022 0x7c04680510102 0xa6c4a88015054e 0x1e201fc0130022)))) (q (q (q (w 0x23ac59683cf0222 0x21c46487270652 0x242435686bb0ea6 0x218c07386a30d4a) (w 0x4c028801512a2 0x7c04682d50f02 0xf3c0f840798022 0x55404388c90b06)) (q (w 0xca40428909019a 0x13245578a5910f2 0x1e0440f82d500f2 0xa9c046805111c2) (w 0x934009895116ea 0x4400f829b002a 0x1e416a803e80f3 0xfe008801f011a))) (q (q (w 0xb5417c86cf0ee1 0xadc1b0863c80f3 0x5842c181d109e2 0xf409a81f10d22) (w 0x841e7846d02aa 0x21c46483290872 0x1924519898f1912 0x1a944e289090d5a)) (q (w 0xbe43a987510eb2 0xe6c3c088e105aa 0x1e440f88791146 0xfc3948011003e) (w 0x86046801300a2 0x11041b584e118e9 0x12546378115087e 0xbe40108cfb0c06))))))) (q (q (q (q (q (q (w 0x14401f87290bbe 0x7c04685e10026 0xa3c40f40218022 0x38c217403f91c2) (w 0xa140518be50412 0xa3c00a83d90756 0x1ca401f87710506 0x14400880210502)) (q (w 0x8604685e10026 0x146401d84430e89 0xee01082810bbe 0x33c201fc0210c29) (w 0x8433184750efe 0x15045d940798022 0x1b3c40b40818932 0xb5403c80010102))) (q (q (w 0x234009805105f2 0x8403b8011003e 0xf62010c03f0076 0x2474428844b036e) (w 0x4c028802116ee 0x2c9a01dc08d0bc2 0x4c5bb891d00ee 0x8401d808d0bc2)) (q (w 0x1ee45288a868043 0x7c00a824d04de 0xb540f8403b8022 0x1dcc4268801132e) (w 0x126424f8a67102e 0x246c24a8c6f0002 0x242435d87530f06 0xec35186a51266)))) (q (q (q (w 0xa9c00a8951005e 0x17744988281182e 0x2c543168b450bb6 0x23400980510042) (w 0x256a008c011003e 0x102c020401395c6 0x1d4c087832b1236 0xe5428f40158d76)) (q (w 0x74000401f8a42 0xbe0088ab28043 0x9fa01dc24d15ad 0x78201fc17319ee) (w 0x24c07c8007061e 0x314155403f807e 0xd040b881830472 0x44215826104ca))) (q (q (w 0x223438d8cea80a3 0x221c633855b0e6e 0x14cc43f8893104a 0x1dc4938af680ef) (w 0x12540298a0512be 0x3bc07480f280ef 0x443c288471106 0x206149880e80f3)) (q (w 0x119a042c5910c31 0x223c13d827f0502 0xb32046c0110ace 0x18660d82c500c2) (w 0x2a640f280530289 0x13ec2c88c1880a7 0xc4c13f8173030a 0x236046887c8133))))) (q (q (q (q (w 0x11f42718129001d 0x68c0ce8a9900fa 0xc4c00e827f0132 0x2a6402982348133) (w 0x223c0fc888280a7 0x5d403040a18022 0xc4c04c801d00a6 0x8b4114828880a7)) (q (w 0x1cc189801d165e 0xa6446e406180de 0x184263822516a2 0xc4c14482291832) (w 0x12bc029801d00e6 0x7414482291832 0x18602980730626 0xb342718119001d))) (q (q (w 0x36411281a9058a 0x14c037806104fe 0x4ca029c313003a 0x189458c40618c4a) (w 0x445ab40738b1a 0x303c4d988348133 0x125430840cd8022 0x38e48a88a081b3)) (q (w 0x112441d83e512dd 0x2e1404c40e381c6 0xca40f7802a81df 0x3a4186402b85aa) (w 0x17ac15a84130a9a 0x125c24d821f132e 0x1bfc37987410d5e 0x1b0c4de8673004a)))) (q (q (q (w 0x223c20e835f05aa 0xcc4328857108e 0x219a074c0110f0a 0x1d0434440f58426) (w 0x93422489bd10b2 0xa1c07140f9883a 0x3e607c80f481c7 0x3e441e841d01c5)) (q (w 0x3bc23680e9112a 0x38e4ec801d0002 0x334074c5110edd 0x20dc52b89eb04da) (w 0x3a440640ef8832 0x5341cb83691046 0x93420c84ef050e 0x1712077c4ef01de))) (q (q (w 0x13340ae85911302 0x3e620c862509ae 0x1cc449988b304cd 0x171415585330bae) (w 0x30a42c8811d0a9e 0x135c26687210286 0x4406684190c4a 0x3bc07cc46d01f2)) (q (w 0x276400e8001083a 0x1cc46181ff01c6 0x1634030862505e2 0x2da42a7859081df) (w 0x3d445c846d102e 0x2764077882b122a 0x230c0ff80e30832 0x18431282f100e6)))))) (q (q (q (q (q (w 0x3e407140ef8b1a 0x163431281ff00c2 0x3d617880731186 0xd8c409826b0541) (w 0xc342e385010a22 0x17942f685330a96 0x231c127825101ea 0x1cdc39789090d86)) (q (w 0xa1c5e2853d0e62 0x212441e8827083a 0x7400080ef0ed6 0x7fc071841913b2) (w 0x189417880731186 0x202a077c58d00c2 0x2f4351899501d2 0x2194423841d0d86))) (q (q (w 0x106407788350066 0x1cc46181ff01c6 0x18400e800109de 0xbc42c6862513b2) (w 0x11bc01540738022 0x1ae434f874108e2 0x26f4012803b06d2 0x1de417886c30ba6)) (q (w 0x276442f841d049a 0x21f416a801d0002 0x21ec41782871082 0x1634312806109b2) (w 0x189406c801100e6 0x7fa012c07d0b1a 0x94309402b8c4a 0x962c686250056)))) (q (q (q (w 0x9ec13081470f35 0x137c0628a010126 0xae270801d052e 0x18600584c10ce9) (w 0x1452039c0110a2d 0x4443d40bd8022 0x38e008880a81b3 0x215a074c01110c9)) (q (w 0x4444740ef8022 0x3e6008888881eb 0x220a07dc0111069 0x443c241118022) (w 0x4760088820822b 0xaaa090c0110c5d 0x4432541298022 0x4fe0088ce48267))) (q (q (w 0x325a0a1c01118f5 0x4430341458022 0x5b60088c7682bb 0x19820b7c01119c1) (w 0x440ea41718022 0x5d6008896882e7 0x183a014c0110051 0x4401941858022)) (q (w 0x62600883448067 0x194a0c6c0111271 0x4452d418f8022 0x1ac5928a168023) (w 0x2e0a035c1a3086a 0x142c60a806b1a22 0x65e05f8c1480d7 0x2ec0d1803500d5))))) (q (q (q (q (w 0x300c088406b806a 0x71e248892e8177 0x2c020cbc29d032d 0x165454541d5852e) (w 0x796285856a83c3 0x234a0f4c39d1941 0x5c31f41ef80ae 0x75e00c81d6802f)) (q (w 0x1d20fcc68b01e9 0x30ec081401d803a 0x78e02a81e280eb 0x3e2076c49b01d9) (w 0x10c02441018202 0x1262e8810c8087 0x2086c3b50001 0x12dc00041fd8772))) (q (q (w 0x8061db800083ff 0x2102c4750001 0x11e4000420b88ee 0x84623d8000841b) (w 0x2109c4a50001 0x12ac0004215894e 0x89625c8000843f 0x2114c3b10001)) (q (w 0x3fc00040fd81fa 0x8b6232800081ff 0x2117c4630001 0x1144082400188d2) (w 0x8d622883ba820b 0x32007c451001d 0x12b4692400d88a2 0x3b60aa80ec846f)))) (q (q (q (w 0x10a121c4dd0b49 0x9340244043808a 0x91e102822e8093 0x8ae57e822b1215) (w 0x1642b182ed00bd 0xa5c26c838f17c6 0x9942ac891684cb 0x31d4130830f071e)) (q (w 0x52c26d83f9000e 0x137413e827917ee 0x3ec141811c84cb 0x31c64f4267912e) (w 0x1894635426b8dce 0x305409d426d89b2 0x137426d8299016e 0x3740f08c848277))) (q (q (w 0x250c299817318d6 0x243c63541e1891e 0x78626c826d03c2 0x3e2136c61f06e1) (w 0x782137c1110a6a 0x2a4048426d84da 0x16846224091891e 0x2a60f0826d091e)) (q (w 0x1c30c80c70119 0x2caa046c6e7091e 0x123c5f741e18c4a 0x13840f441e183c2) (w 0x31ac046807103d3 0x3002038c0a903c2 0x2fc443c408d8a66 0x61c140854101f2)))))))) (q (q (q (q (q (q (q (w 0x182c59b80c704f6 0x31ac31a8567162e 0x13f40f4426d811a 0x1c40468c6b04da) (w 0x1c60f080a9011a 0x300463584af11e9 0x1c60f0853300e2 0x10a2046c2e50509)) (q (w 0x337411641e1841a 0x20f4c8cf077a 0x1092136c22f0516 0x4120f4c26d03d2) (w 0x7fc00341058292 0xcdc4d24149844a 0x12343698525078a 0x1bc00d805c83ff))) (q (q (w 0x1be1d0822e8037 0x9ba034c0690881 0x5ce299817316a6 0x48e1048123184d) (w 0x133a112c20d0d65 0x112c077426f842a 0x84402c427981c6 0x6d2144c20b0507)) (q (w 0x123c58f41b5891e 0xa2e3128b970a72 0x8561008215045d 0xc2c2c281950fcd) (w 0x137c27080fe832b 0x138426f84f68537 0xaa6603800a854f 0x6f40df85110071)))) (q (q (q (w 0xb4c5448184837f 0x45400f83a700f2 0x5cc29081cb0a3e 0x8ba00fc1090222) (w 0x55c1bf40798402 0x8060d380ca8397 0xaae008895d01b1 0x1aca15ac7870199)) (q (w 0x9b400084730062 0xc610684251502 0xf541aa8c47045d 0x8942fb82a900b2) (w 0x29410682e508e6 0xa3c018811c844b 0xa040f080a301c6 0x4fc32a8ca28063))) (q (q (w 0x138407c892d0e36 0x1e0c55687530eaa 0x234395811d0212 0x126404c81b70146) (w 0xad414084310062 0x82403640318206 0x1b6140826304c2 0x6f40a58223063d)) (q (w 0x11140ce808d84fa 0x27a209fc3550812 0x1092046c19d011a 0xa0455c825d027e) (w 0x28c071828f023a 0x1fa09fc2b500da 0x4fc12f86a102fe 0xa3c08e80a50502))))) (q (q (q (q (w 0xad403680a301c6 0x6f617586a0827f 0xaa4335801b001d 0x1c743a7825f052a) (w 0x6f4503813f05ca 0x38c01c828f023a 0xa0403680a50146 0x312c154413f856a)) (q (w 0x2a0f0c28104c2 0x974136808d0452 0x9f40cf81488447 0x2a041aa80c5045e) (w 0x2ae4111842d0d6e 0x295401c81e105ca 0x78610682b50502 0xe4414780bf01c5))) (q (q (w 0x4fc0f0811d0e5a 0xad4140803101d2 0x10bc1ef8c008063 0xa141048ab9140e) (w 0xa3c07183ab0146 0x674065413f856a 0x2940d5807e8197 0x264124806d017a)) (q (w 0x281c30e82810072 0xc409f811d037a 0x4fc08e81b7056a 0x2ed413040318062) (w 0x1b405280ac80db 0xad401881bd140e 0x281c5ca406d8502 0x28c14282091572)))) (q (q (q (w 0x47414780e30756 0xc615a803100da 0x1b601c80bd0389 0x78a09fc17f0811) (w 0x60c68241ab8c56 0x98412f80a500b2 0xad41408ab9050a 0x4fc68241c58062)) (q (w 0xad4140828504be 0x4fe24481c50062 0x1b40e0819f16a9 0x2ab45948039017a) (w 0x34140568039027e 0x15c14082b50062 0x122420081c500aa 0x1ffa018c787027e))) (q (q (w 0x5fc04640578526 0x146313805080db 0x1bdc244817307d1 0x2ab407c8a910ea6) (w 0x4fe08880fb05fe 0x10ba028c05111d9 0xf7c1ed87210146 0x2d3430f8a111572)) (q (w 0x40c30e84891802 0x137c262413f827e 0x7062708408833f 0x2a5405282951572) (w 0x4fe09f81c58912 0x1d4c08e86f70259 0x6c0078224825b 0x5fc13082a919da)))))) (q (q (q (q (q (w 0x2d3414b81bd1976 0x1c2c50c8b808037 0x328c3f1871705e2 0x3e4508801b023a) (w 0x2d3408186550222 0x1f643f1812c8037 0x44400d810905f2 0x40c32a80f902e6)) (q (w 0x1f8c08e401b969a 0x3004081808d05f2 0x97412c840902c6 0x42455c80f9152a) (w 0x3002046c03905ca 0x442096c61f0faa 0x4fc556801b011a 0x6c17582ed015a))) (q (q (w 0x12245c2813f155a 0x24c08284408037 0x1f04062836f007e 0xa5201fc4df1402) (w 0x28c5ca408d96b6 0x6e0e2801a8127 0x4162fd863b0849 0x4fe0a289270f05)) (q (w 0x51626784950406 0x9ba082c4890209 0x132c685800d081e 0x58e0ec8d2b00ba) (w 0x6f600d803103f5 0x8bc55f89750779 0x84c0f481631a56 0x122421281c700b2)))) (q (q (q (w 0x34ac02e800c82c7 0xb9c67d400d83b2 0xd24101844712a2 0x6c0828489084a) (w 0x11020ecc4930062 0x81c118827700ee 0x6940e980510bf6 0x10443508bcf000e)) (q (w 0x90c0b1800d03b2 0x124c09a818104be 0x6c01885e10912 0x4140de81c700b2) (w 0x15842fd400d814a 0x10bc5ff8357155a 0x8b2028c489026a 0x14203bc001119e))) (q (q (w 0x142006c105001a 0x36082800d0146 0x116c210841f0b69 0x5f433e86c70d96) (w 0x32028c4e709ca 0x36244808d169a 0x2a52046c4910851 0x54419440a58c4e)) (q (w 0x12543ac84cf0c92 0xf5c03a813f19f6 0xc405284250692 0x2ae424882cf0036) (w 0x6ac00682e512a2 0x70203ac00d1572 0x3403a8ab90922 0x1244176812c80eb))))) (q (q (q (q (w 0x1d400680a59572 0xca40aa81ca80eb 0x57c0a24105864e 0x1094208834907ae) (w 0xb9400d8031038a 0x2ae4248807505da 0x2ae40d58099001a 0xbb417580ad001a)) (q (w 0x6e00680a5001a 0x2ae400d80a30119 0x1dc216400d801a 0x84c541822e8037) (w 0x43414d80008063 0xd841d2833a80eb 0x236011845e80ef 0xdcc0d0839d1159))) (q (q (w 0x22c36983ac814b 0xca2045c5d9091a 0x8b2096c32b03e6 0x8b209fc0fd043e) (w 0x5bc30041459a16 0x8643d3800282a3 0x7fc34786d30d02 0x2312001c5f500c6)) (q (w 0x2c6c0884163938e 0x19c429041a182e6 0x8b407e8006834b 0x2bf203cc14900f2) (w 0x128a07ec22b0aee 0x147a0a4c45f0c72 0x15fc1d3893d185a 0x1ae14e806a8357)))) (q (q (q (w 0x84c20c8145099d 0x44c23084e6828b 0x7161c480f0837b 0x30e47680c30b2d) (w 0x2920e3c50315e5 0x10645c684dd0186 0x125454640a58a0a 0x30e00689a9167a)) (q (w 0xfbc15781390d35 0x278c4d48a910436 0x16b44428c39024a 0x10cc43341cb801a) (w 0x15e20e9c00d0c4a 0x23dc0ac830d05ba 0x2ce20ecc5d70e5e 0x260c1f8864505a2))) (q (q (w 0x15e20f0c90914ce 0x231c39881e105b2 0x175c39788f70e6e 0x179c0fb84e683c3) (w 0x2efc41d41e98a9a 0x1a6429489ea83e7 0x8741bc806305ba 0x2d409641f79306)) (q (w 0x7dc09783030a7a 0x24240f4873b0c92 0x87439883f11266 0x1cbc47b8737118e) (w 0x317458540b58bae 0x82c03a412d8626 0x7de2a6848480eb 0x302c3a882190495))))))) (q (q (q (q (q (q (w 0x3442441fb943e 0x80e006882283ff 0xbba103c00d0ab9 0x34433420d801a) (w 0x87e00688588437 0x21f2111c00d1125 0x344454225801a 0x8be006880c8453)) (q (w 0x20da07ac00d01e9 0x344424231801a 0x48600681208487 0x245a124c00d0f11) (w 0x34663424b801a 0x9760068cd284b3 0x31aa0aec00d02b9 0x3461c4263801a))) (q (q (w 0x9be0068cb084db 0x326a0b6c00d02d9 0x346834277801a 0xa560068cac84fb) (w 0x1bf214ec00d1605 0x3459342a9801a 0x5d60068174855f 0x272215ac00d1139)) (q (w 0x341ec42b7801a 0xafe00684a8857b 0x1b8a160c00d086d 0x345f242c3801a) (w 0x49600681248593 0x622166c00d0d2d 0x340fc4189801a 0xb460068a7283f3)))) (q (q (q (w 0x3242050c00d0141 0x1ec070400d801a 0x38626f823480f7 0x179428f846d00dd) (w 0x2d1a037c9090e16 0x2cb410d42d38622 0x5045f742d784b2 0x2620c800911d2)) (q (w 0x1a0a0c4a11485 0x2ce210ac13f042a 0x112410d42d98612 0xb9e3468cb285cb) (w 0xba625784111941 0x11c4186863d05cd 0x16b405a42e788de 0x34420876b1096))) (q (q (w 0x3f607e83aa801b 0x84c2088c8b0459 0xbb606e84e485d7 0xc9c1fa82170945) (w 0x1e0c29d87d905f2 0x2a02177c43105aa 0x1504123888d028a 0x23dc32482ef09ca)) (q (w 0x1cc4397873b1266 0xd245c282130bae 0x6b40068205084a 0x360d6800c85df) (w 0x11bc02683170c6d 0xbe4193832908e2 0x13616a8689010e 0xccc0b284570571))))) (q (q (q (q (w 0xd24274801704a6 0x11b4238846f084a 0x1ab40f482d50d12 0x1cc439789331212) (w 0x3417781ad0bae 0xae623683e8801b 0x1fa177c9e10a82 0x1fe0c1817f17b6)) (q (w 0x23ec19381e7047d 0xb3c12c820d0a76 0x2d6c03f81ad1976 0x7fc183873b0c92) (w 0x231c39788f71306 0x5220bfc5d70e6e 0x2e2c09b86c30326 0x5fc118824d0eca))) (q (q (w 0x23dc45a83071306 0x1cc439b872f118e 0x7fc12484310bae 0x3600682250446) (w 0x52610282eb0851 0xfc410e8a6903b1 0x1cdc46388411026 0x24cc4a6872f11ee)) (q (w 0x2424026817f8e62 0x1cec324872f11ee 0x175c3988933129a 0x14c2026c149001a) (w 0xd5c5e781db046a 0x2c227885b015a 0x1b0c12a8631065e 0xd2427481790c72)))) (q (q (q (w 0x163c21484250636 0x11b4238846f0a66 0x22340a68087029e 0x209440782ef14d2) (w 0x3f40a4804d1096 0x25344848b5b0822 0x342eb87311266 0x91c0258a80809b)) (q (w 0x814212834905da 0x28520c1c76d092a 0x20bc08f82d508a6 0x1db40c1817f03c2) (w 0x1cbc47b86ad1212 0x175c3988933129a 0x1345d2804d001a 0x342eb872f116a))) (q (q (w 0x47e227821e809b 0x954163832f0f1d 0x13d40c586390d86 0x9dc21f844106b6) (w 0x117c3c187d9092a 0x23dc10e898305b2 0x1cc439b872f118e 0x89411182490bae)) (q (w 0x52610181ff0292 0x8c412e824d1171 0x7fc11182030292 0x36006804d044a) (w 0x32a2026c65d0bcd 0xb744f5846d170a 0x3441e88eb06f2 0x24cc48481e9129a)))))) (q (q (q (q (q (w 0x23dc39b88c70e62 0x19420a4c5d70e5e 0x5fe16a82f90a76 0xde40c1c2f90a79) (w 0x5240f0817f0282 0x7a44a6873b0c92 0x87439889331212 0x1cbc47b8737118e)) (q (w 0x152c2dc41418bae 0x23dc5338087165a 0x1cc439781831212 0x32fc42f85d7029a) (w 0x340a087791082 0x10bc3848a7c8283 0x203c0db80a3174a 0x14020a4c869089a))) (q (q (w 0x340a4417f84aa 0x53439788b508da 0x175c39889331096 0x7f41e441418282) (w 0x125413b8205048e 0x23dc3c187d905ae 0x7fc11185d70e5e 0x13a006c00d0282)) (q (w 0x15d45c2404f85ee 0x16442ba8b688283 0x52631284190a9e 0xdd458981b500f5) (w 0x10fc3e88b350296 0x1ee31284af120a 0x52403d8087137d 0x1cc439b8909118e)))) (q (q (q (w 0x3401280dd0282 0x1b542e2407b8bae 0x2e140fa8c1d0fa2 0x50620c80a30c4a) (w 0x263c0bb82cf0265 0x24cc06e884309ce 0x1ec06e80871212 0x242400680250516)) (q (w 0x170c20d407b8e62 0x18942578899087e 0x1ec2eb41498516 0x12bc312800880f7) (w 0x1ec48f88408013 0x1ee006802501ba 0x1e7c13880ab0549 0xf0406f40ab849a))) (q (q (w 0x106428880350a9e 0x86a01ac2a30c4a 0xd410f84490292 0x86a01ac07b001a) (w 0x53611780df889a 0xd40a6800905a1 0x52201ac07b001a 0x1074463821b0282)) (q (w 0x8c414e8ccd0d4e 0x340ff80210516 0x1ec11280350406 0x8bc00480de806b) (w 0xd4117800d023e 0x1c45af400980f6 0x5a01ac845010e 0xc8448c81e90e1e))))) (q (q (q (q (w 0x1ee4a688411752 0x1ea0a0c2970195 0x2e1401a807b92b6 0x24cc39b88c70e36) (w 0x34010847108de 0x11b409a81610702 0x175c39889091192 0x11b45c241498012)) (q (w 0x20ca0c1c8c9029b 0x39e42280e70672 0x5840a4818300f6 0x231c38d8381026a) (w 0x24cc39788b50e6e 0x2324238846f08da 0x242eb87311212 0x3203dc00d0042))) (q (q (w 0x175c3988909006a 0x256c0f940358012 0x23242368b85006a 0x242eb87311212) (w 0x2ac4319403580f6 0xd45c280e70a82 0x242445a88c908da 0x342eb87310e5e)) (q (w 0xd640c440098012 0x2414063842516b6 0x1ee0db815c806b 0x2e1421f833d1545) (w 0x48a063c4af1132 0x92c49984e90692 0xeac142873102ee 0x1ee004807b0bae)))) (q (q (q (w 0x267c511848f0461 0x1cbc46388b509e2 0x29c1ad853f0e6e 0x12bc48284bf087e) (w 0x8bc0ff8225001a 0x8bc08f800900f6 0xd0a006c00900f6 0x29e1b185d9058e)) (q (w 0x1ec117800d01bd 0xa6427940098012 0x4a4396400d8146 0x36035800c80f7) (w 0x1ae0d1829704c9 0x318c36a84f90b91 0x2b5404d8bdb0846 0x140c0068037038e))) (q (q (w 0x35a006c06b0832 0x2f6c04d40e7840a 0x2f6c04980588247 0x52626c80088127) (w 0x30dc02f82c90801 0x15045af405f8c4e 0x250404b8a6c82bb 0x25e4858afd034e)) (q (w 0xb9a0c1c54116c9 0x11c4237830d02fe 0x62626d806082ff 0x1cc449982b913d9) (w 0x3740d3c5d70317 0x39c00441498292 0x2e4064818c81cf 0x86a05cc627014a))))))))) (q (q (q (q (q (q (q (q (w 0x8c412680b9019e 0x9640ff8009001a 0x3607381490446 0x2e14064c44f045d) (w 0x52410f8149040a 0x10fc1bb80d2819f 0x125400480cf05ae 0x175c39788f70f06)) (q (w 0x5240ff8223001a 0x24cc26c81ca801b 0x1c2c111872f11ee 0x2411485d70e62) (w 0x90a067c149001a 0x23dc11180c309b2 0x3411485d70e5e 0x30e00480cf0292))) (q (q (w 0x136c01c806d0189 0x1b614b8c25032e 0x80c117823d0331 0x1e0c24a806d147a) (w 0xb64031868105ae 0x13bc13480cf071a 0x25ec39b86470012 0x87c2eb872f11ee)) (q (w 0x7fc00682290186 0x29aa061c1490446 0x5a40e881ed008a 0xaea013c24d004e) (w 0x1b0c22c863902d2 0x117c3378691004e 0x4dc48d83ed00c6 0x22bc3b28b8b0f72)))) (q (q (q (w 0x30c118825d049a 0x1ab447b88b512f6 0x9242eb87310e5e 0x34114822303fe) (w 0x79402d400d8292 0x1b745648b62804f 0xbdc17a83f70b12 0xa14117404587d6)) (q (w 0xc9c167821b089a 0xaa411e8987008a 0x192404a80270452 0x175c39b873b0e36) (w 0x13bc1c081e50406 0x322013c0a90bfa 0xb9410f80911216 0x1ea013c027043e))) (q (q (w 0x107410d865b0182 0x11645085930042 0x11410f844903a5 0x340138231049a) (w 0x1160a481ff0012 0x16e00480950019 0x16c10d841d0d85 0x9c118824d0042)) (q (w 0x175c39881ff0012 0x9b2006c00d0292 0x87c0fc834909b2 0x175c39889330012) (w 0x260a4800d008a 0x352006c2910405 0x83412281bf033a 0x10445ad807f04be))))) (q (q (q (q (w 0x9140df4027836e 0x4d4056807f033a 0x16e04c804596b6 0x6dc022407b836e) (w 0x2461498804808b 0x17a40c3856712ad 0x91416781bf0b92 0x2b4236825f04fa)) (q (w 0x1ec03f85110832 0x9c0db809916b6 0x6dc04880090502 0x6dc11740a98012) (w 0x2a600480a90526 0xa141d582091839 0x30e68280c18146 0x8c2054c0090152))) (q (q (w 0x6dc44b40c5850e 0x2405480c9819a 0x1b6035806c8153 0x281405f890d012d) (w 0x34143e2822b17f6 0x2a4004828100da 0xa7c09d8bd680db 0x30c46128bfb0296)) (q (w 0x1b4061850500d6 0x2406480090152 0x17c14982bc80db 0x240db80cd00da) (w 0xa141648b8480bf 0x25e44b806d8756 0x17e004805f1a0a 0x2a6006829104e5)))) (q (q (q (w 0x25e0db80970011 0x27a4610826b04f5 0x173a05fc4bf091e 0x78c03f80ad16f2) (w 0x17c5ad86250832 0x2404b80cd1a0a 0x30c01380988187 0x25c0668d050502)) (q (w 0xa4c11740c38012 0x142064c0970012 0x2eb419982550b32 0x1ac41498801083a) (w 0x6419786f70376 0x2c3a387490e82 0x30dc0f388c90f92 0x4d403f80ad08da))) (q (q (w 0x2d6c655815d16be 0x79405f80910196 0x17c0d680210702 0x341414080c90186) (w 0x660048097019a 0x97c26981a30121 0x1fc05d8bdb070a 0xd43fe880912b6)) (q (w 0x113c5ad80710056 0x6401c80570132 0xa0406480c300be 0x2404b80cd1a0a) (w 0x660c187808013 0x410a810d0d05 0x146c000c29b0512 0xd620b84ce8057)))))) (q (q (q (q (q (w 0x14ac0c080ff03dd 0x844105835300b2 0x17e0518b850856 0xb8c04940978012) (w 0x30e1d582850412 0x3c11a40c98012 0x17416580db02d6 0xb840ee82c517da)) (q (w 0x2f6c24584870cb2 0x1cc4484842908da 0x28c44b80090bae 0x1760db80c9012e) (w 0xd2427080dd14b9 0x8241678bdb085e 0xeac142872b02ee 0x6dc04bc2990146))) (q (q (w 0x32e1028b848193 0x2fb4030834702d5 0x1b5463181dd158e 0x11b45ed865905c2) (w 0x242400480a3170a 0x32444b85d70e62 0x1a202ec1b700ba 0x125405c826f09c2)) (q (w 0xad459686030436 0x88c004805f0186 0x1cbc47b8737118e 0x1740db800d0bae) (w 0x10a41ee889880bb 0x2202ec0a300ba 0x11fa02ec05d00fa 0x17e051842909b2)))) (q (q (q (w 0x8d2034c89713d9 0x4f41a9853100ce 0x7bc0ef8b5d028e 0xa140bd806904c6) (w 0x121c17086d50a56 0x10a42158c1d08da 0x2405181b70196 0xdb453a406780ba)) (q (w 0x28c39788f709c2 0x325424c80a90bae 0x1741318067055e 0xc6a054c0cb036e) (w 0x8c10b8221021e 0x13d41f983630b0e 0xf439a81910e22 0x218c080854d0a96))) (q (q (w 0x147440f88791066 0x24cc00c890904c6 0x231c45a86490a82 0x1cc439b872f0e76) (w 0x19c02e88970bae 0x2a42fe80cb036e 0x138426f80b68047 0x8c14c831304f6)) (q (w 0x17400482630152 0xb3c0e18a2e8047 0x1cc41a489090bce 0x225c23685d7085e) (w 0x8c04b806780d2 0x3a011c0a3036e 0x2dc093801d0232 0x12ec58b84e1010a))))) (q (q (q (q (w 0xa64029831304f6 0x17426c8262801f 0x6dc033401d8046 0x76064801d0146) (w 0x28c0db84e10e55 0x8e02e82630532 0x6dc0bb800d0de9 0x3600e80230756)) (q (w 0xab43d1810f05bd 0x8a411e82490012 0x272a011c01d00ba 0x23439a4067856e) (w 0x13d410d857306c6 0x8940c880671396 0xbc417d82fd09b2 0x98c2a185450046))) (q (q (w 0x1cc411882290492 0x1cbc45a8737118e 0x3142eb873b0c92 0x6dc101805d001a) (w 0x4bc2514067803a 0xad45c389650656 0x1a611880210446 0x88c15a8b870029)) (q (w 0x13941e38022802b 0x186417880238e4a 0x10c40348015095e 0x8a411e80c501a2) (w 0xcaa00ac01d00ba 0x2e1c475810f0082 0x29a020c223056a 0x13d40bc82fd04a2)))) (q (q (q (w 0x64427380230e6a 0x22d446382310492 0x159c1f580150436 0x1cdc38d89870552) (w 0x6dc10180670452 0x1cbc47b873b0c92 0x175c49687311266 0x74006805d018a)) (q (w 0x125402489bc8047 0xbf430c858908be 0x17f42b382f105f6 0xf1c0e240498042) (w 0x28bc0bb81530372 0x1e8c167810f0c8e 0x8420e80230092 0x159c00a821b0082))) (q (q (w 0x23dc11e892d1266 0xaa44c383eb01a2 0x1b0439b871b00ce 0x924118872f0e62) (w 0x3142eb873b0c92 0x8a40db8203001a 0x22006c05d003a 0x280408540158056)) (q (w 0x45c26f82a704f6 0x67a00ec29709c2 0x307403f825f04b6 0x702011c9eb059e) (w 0x15401180dd08da 0x2406e851b0366 0xae5ed80448047 0x34004801d0199))))))) (q (q (q (q (q (q (w 0x112401580568083 0x10406682931002 0x2428d80230502 0x2d2011c0dd001a) (w 0x6b4004801d051a 0x32545af8781001a 0x374006802310f2 0xae55f81ee8047)) (q (w 0x137c5008c1d120a 0x2400680710083 0x34011802516be 0x62a011c54101ba) (w 0x7402acc69019a 0x8c00ec00d0012 0x2441b3838280af 0x340d380810176))) (q (q (w 0x3402b8055052e 0x58c5f040578046 0x11b4257807d0852 0x2402980cd13da) (w 0x8c02b801d001a 0x15e5ed807a803b 0x17615e844d055d 0x2414b847300ad)) (q (w 0x3402a4057803a 0x19c02b805c80cf 0x15e00e8023001a 0x9ec042802d162d) (w 0x1384189812d09be 0x8c0048067052e 0x1822016c057003a 0x5944de841d08aa)))) (q (q (q (w 0x139c0f4801702ce 0x2424385847108de 0x27b4398872f1266 0x14c02ec0cd18d2) (w 0x6b40068009005a 0x15c010801d0046 0x1e40ee8282803b 0xa6c5bd82270596)) (q (w 0xb3c153402380ea 0x340948d0513d6 0x137c030402d803a 0x4c201fc4e1007e) (w 0x2d6c01f802d08da 0x67a011c0090046 0xa6c5bd82cb02f6 0x12c04c402d80ea))) (q (q (w 0x8c236800d00af 0x1a6006809880cf 0x16f40478177147d 0xb2c26f84e1054e) (w 0x1a40258bdb03ba 0x24cc03389eb059e 0x3468285d70e62 0x8e0048023003a)) (q (w 0x10a4268813f0dd5 0xc60a2803080cf 0x34034cd05034d 0x8c06e801d00e3) (w 0x2400a802c803b 0x8e26c801c802b 0x1ac06680b313d9 0x37400e80f7001a))))) (q (q (q (q (w 0x3fc00d40758046 0x6e26e862709b6 0x374006807500d1 0x82c5bd40698046) (w 0x1d614b801b0f22 0x2af424a8d1f0459 0x37406689ed08da 0x34634872f11ee)) (q (w 0xb6c1e685b880f3 0x24cc00c80791316 0x27b436687310226 0x1d409080cd18d2) (w 0x1a406e800d0012 0x15d200cc01d0046 0x74006801b1a0a 0x8c00c800901ba))) (q (q (w 0xb4c11b80068033 0x24034c2971742 0x3740068055003a 0xb8c03f40558046) (w 0x2f540058c3704c2 0x309461881410622 0x1740068009052e 0x7400681ad00aa)) (q (w 0x6600c802301ba 0x1c202ac11b13d9 0x6600c802301ba 0x14c00680cd00a9) (w 0x7400c84d901ba 0x2f6c09840198012 0x8e004801d8a36 0xa8424a8a271249)))) (q (q (q (w 0x8c415a89650322 0xa4c1118b5b007e 0x80c06f800d045e 0x175c39788f70046) (w 0x3411782250526 0x136400a8019004a 0x2ccc09c8002802b 0x23dc10e82cd1306)) (q (w 0x1cbc499870b118e 0x24dc5f887310e6e 0x9dc14987cd0bae 0x2415680210446) (w 0x54121800d045e 0xb32001c019044a 0x1264463821b0562 0x175c49b8737092a))) (q (q (w 0x8bc149822304ee 0xc03e800d0032 0xad2001c0150012 0x90200ac2f11862) (w 0x1c5ed81a9061e 0x2420880d70b2e 0x2e408f4007846e 0x341178003000e)) (q (w 0x6411780df0032 0x45c13f4003801a 0x241028066800f 0x1c10d8499001a) (w 0x12543478219024a 0xad42fa81870086 0x252c4a485ff05e2 0xb040908b8711f6)))))) (q (q (q (q (q (w 0x24cc00482ad0446 0x231c38d87310e16 0x175c39788f70e6e 0x8a4006822f0526) (w 0x2740204007844a 0x8bc06f8009001a 0x640018007001a 0x86433c817c8047)) (q (w 0x236c27382310326 0xafc029823b117a 0x6b4011824304c6 0x1c2c4998009055a) (w 0x1cdc463871b0e62 0x3411782930bae 0xc00382250452 0x14c14a40418032))) (q (q (w 0x1c020802304c6 0xc00c8009044a 0xaa2004c4d9000f 0x98c1618a91002a) (w 0x1c6c11180090486 0x175c39788f70e6e 0x8a4006822f0526 0xe00380190006)) (q (w 0xc06f809501ed 0x64006822f000e 0xa6c24080008007 0x3d2000c00105c2) (w 0xc08a40078006 0x44400889ee8013 0x3600180070206 0x40c0b980111771)))) (q (q (q (w 0xc200ac003000e 0x12c04c8019840a 0x540db8023840a 0x9a018c0030212) (w 0x28ec0bf4027852e 0x26343a881930d5a 0x17242b38175075e 0x144405681e7048a)) (q (w 0x42417c82d50832 0x1c01980fb0206 0x2aa020c0030012 0x1d4c210841f0d4a) (w 0xbe43b6802906ba 0x36407d81030212 0x2e22021c0030012 0x12340fb847102ae))) (q (q (w 0x10c18e849f093a 0x33402080ef032a 0x260401380fb0066 0xbe416a80d916b6) (w 0x6dc071851d0206 0x1c0188109002a 0x16a013c0030012 0x2ec4014846d052e)) (q (w 0x9c074841d0932 0x42408181b70062 0x2852013c0070006 0x160c35686bb0256) (w 0x5c43f786a30d4a 0xbe416a80fb04ce 0xc06c811d0736 0x40c06880c1000e))))) (q (q (q (q (w 0xa600180270212 0x7c431c807702fd 0x1924274804f02f2 0x1d5c3ac86f70d5a) (w 0xd240ac87530ea2 0x11bc212830d0636 0xbe416a846d08e2 0x1c147839b1146)) (q (w 0x6bc27a40318012 0x7dc1ad832709ce 0x123437b89c50c92 0x1d1c3a58157087e) (w 0x2e242c18495093e 0xc40ba8bb10d12 0x42417c82d50032 0xa3c081839b0a3a))) (q (q (w 0xc003800901c6 0x1c56880868033 0x42400c80148063 0xa406c8027023a) (w 0x8c00a40198006 0x5600180290212 0x3b418b8c610919 0x1d642a58471138a)) (q (w 0x2cb45d98bb10ea6 0x6407480150932 0x228c1cd802901c6 0x42417c8027023a) (w 0x1c00480d90206 0x1bc3a840158006 0x4440b980111666 0x1c06c82130002)))) (q (q (q (w 0x36c07040198006 0x4416280238a62 0x14ac3f7817b0ace 0x121c07d82e10daa) (w 0x28c5c280fd183a 0x47408180d90196 0x9e00a81b70006 0x1bfc3a88547143d)) (q (w 0x44181830100de 0x400c811102e6 0x5406c81030426 0x6600380030862) (w 0x57c5ed839d0069 0x10442398ba116fa 0xa65ad807f052e 0x31341288b4101e5))) (q (q (w 0x11c422a86731212 0x349c01ac7530ea2 0x5cc0088b3312da 0x3ec0b7801d0222) (w 0x5406c81030052 0x1c0048019004e 0x12740fd401d8006 0xc5c186848d0d1a)) (q (w 0x1c004847108de 0x12544e28bb68053 0x36432c800d0e8e 0xc00381110206) (w 0x127c34681fa8083 0x11c42378029061a 0x4440b980110082 0xab406c8103007e)))))))) (q (q (q (q (q (w 0xa600180070012 0x4427085230319 0x2d6c01480fb0fde 0x228c00c8027002a) (w 0x36400e811d0736 0x6600380030206 0x3bc4ae83670dfd 0xc0038297008a)) (q (w 0x24245a0804c803b 0x25b469387510786 0x4400e816f02a2 0x4102811102e6) (w 0x3a400a80d90206 0xc00380090032 0x271447180628003 0x287c0fd87530d22))) (q (q (w 0xaac5e580ee803b 0x1bc11686ff1a16 0x81400881730222 0x32013c0070006) (w 0x1d4c0ad86f7037a 0x9c24a8a1f003a 0xa3c08881730022 0x47401688a30736)) (q (w 0x40c06580e30002 0x6407482ad01b2 0x1c0018009002a 0x6dc5ed80568003) (w 0xa14011400d8a36 0xb8436a81dd03be 0x28c5c28bdb090e 0x11745b98b2c803b)))) (q (q (q (w 0xb2c16280e505e2 0x11b45ed82e103ba 0x10742b3801d00ae 0xc07481030932) (w 0x38c0aa8656803b 0x30c07580b10606 0x318407782570116 0x25745428cf909e2)) (q (w 0x3ec4e286730d82 0x1fbc3a987510eae 0x4741cd801d16b2 0x1074156851d001a) (w 0xc07481030932 0x1a440fd400d8012 0x1d444848b41007a 0x4440b98011143e))) (q (q (w 0x5415680d9001a 0x3a408180010932 0xc00380090032 0x363868bba8003) (w 0x2008c297017d 0x5342f540158806 0x63c084874105aa 0x940b9828b00fa)) (q (w 0x8400a80e9083a 0x6600180070002 0x200ec28b0001 0x2bc01d810900fa) (w 0x38c00e80fb019a 0x54074841d0032 0x600180010042 0xd243a38173159d))))) (q (q (q (q (w 0x444c805f09b2 0x3da00ac0070006 0x283a00cc001014a 0x13640b980310692) (w 0x7600180010212 0x84407f81ef00b1 0x6c31384db0416 0x400dc4d909ba)) (q (w 0x1b544d6401d803a 0x2f6c21189ef18c6 0x44424c809b08da 0x136401b80e9073e) (w 0x140c0358c410832 0x7408180150002 0x2011c003000e 0x622011c02301ee))) (q (q (w 0x9601180010172 0x11b4128824f0715 0x1b0409a80830876 0x26401786a50dc2) (w 0x2bc57487530ea2 0x940748499083a 0x54071800109de 0x8c07d801d0206)) (q (w 0x1bea012c0030012 0xd2c1ad84e50676 0x12540c2843f0752 0x102c2e882510b02) (w 0x1d4452c815112ca 0x4440b981ab06ce 0x6426c80ef0252 0x7408180010172)))) (q (q (q (w 0x5bc00a80cd01f6 0xc01281610046 0x235c0884019800e 0x1427f85670b16) (w 0x10ec128818706b6 0x1c2c281808304ea 0x26401786a50dc2 0x2bc57487530ea2)) (q (w 0x640748499083a 0x3340b7802502c2 0x40c00e802301f6 0x54071800109de) (w 0x1600480070006 0x2db403040198516 0x3a404a89050fbe 0x42401982f30cca))) (q (w 0x5407180cd00fa 0x1400085930042 0x1374001801901f6 0x2b8c0a740018002) (w 0xc00381090066 0xb 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,241),(1,121),(2,0x7502e816c052),(3,124),(4,5),(5,13020446869),(6,0x1a905581b80d806b),(7,0xff05d82dc13205b),(8,0xff06b832416e0a9),(9,0x7d0388148076032),(11,0x9802c014009404401c),(13,15503679578),(15,0xb504e81d40ba03c01b80b604201f00b004401e),(16,2089050),(21,0x1760b6056826012e094),(24,7248314427),(25,0x5d02d80f0033),(26,0xbf81f40d605d02d812c06e004),(27,11275534473),(28,13423018121),(30,0x32a17c03e816c058004),(36,0x33a15a07f81bc0cc05202700fc06e004),(40,0x5902b406c02f01700b604801600a0044004),(41,0x7f83a81760b7),(50,0xb201f40d6024),(52,0xe706b82ec16e0a9),(54,12483747993),(57,0x7803a41cc0a8),(63,11342749852),(68,0x28007d01c00c003a019),(73,0x6482b0138099),(74,0x7f839c1ae0c9),(76,14362935448),(78,0x7f835c1760b7),(79,0x17003881b00d602f),(80,0xea03c01b807802a),(86,13490290844),(89,15503794269),(94,0x7803a41cc0c8),(99,0x7f835c190099),(102,12215058489),(108,15436021862),(113,10201530392),(116,14362280022),(118,0x36205b02b80ec03e019),(119,13422755912),(120,0xb201b00a204e026012005201c),(121,0x35816c09602c0110070024004),(123,1892552),(124,16107110512),(125,12214796342),(129,17046683768),(130,0x140038813809803e01e00e0032004),(132,12483231802),(136,15704457322),(142,11275272232),(145,15503794348),(152,1925340),(153,0x5e02d81500a4),(154,14765596834),(157,15503646873),(160,0xd605b82a4146098),(161,0x6b0320130078),(168,0x2fc0fe05b01fc0f006e),(177,0x3fc1e00ea073035c17609f),(182,0x7f03c01cc078),(183,0x7f02d80f003f),(190,0x12401600a004a022),(194,0x1e009c042017008803c012),(205,13490208861),(207,15772123300),(208,0x2e00ea03c01c40ce030),(210,0xdc06c035814806402a),(219,1384601),(231,0xb501c40d806b026011407402c0110070024004),(234,0xe805b82a4146088),(235,0x3120450160088038012),(242,0xff073832416e0a9),(247,0x5d82b4134094),(256,0x1ce0d605c02dc146098),(259,16108069098),(284,0xd70610288132097),(285,0x17003881b80d602d),(307,12215189561),(316,0x6402600f0057),(372,0xff06b82dc15c0a2),(395,0x18902600b0038004),(400,0x2e016603881b00ce04f),(422,0x1f40d805e02e016c0a404a),(457,0x18c02f816c0ae02e),(469,12282265753),(569,0x5d82e015a0a9),(582,0xc4013805c01e),(606,0x7f83780de03f),(729,0x2d814c09c03b0170088036004),(735,12282175525),(801,0xfa07103701b00b8050),(804,3547457),(807,0x35816c09602e0160078038004),(810,0xf007501fc0f006f),(812,0xbe03a80fa05c),(825,28253503538),(829,3252517),(853,3383611),(856,3383643),(865,27985068082),(871,0xfa07101f00f0070029),(872,23891517517),(891,3449189),(901,3416427),(902,3481963),(909,3481969),(942,0x17003e81c40dc050),(979,0xb201ac05a029),(996,68727060791364),(1009,0x7f03881ac07c029),(1112,0x17006881c40d8029),(1154,17114521750),(1156,3416445),(1177,3416421),(1186,2924841),(1197,0xbe01f40e203b),(1206,0xfe07d03701b00b803e),(1218,0xbe01f40d605c),(1219,0x17003881b00a0029),(1230,0x5f00fa06c0288138090004),(1235,59379131236388),(1239,0x17003881b80d8029),(1250,3449191),(1274,0x7d03881b8078030),(1280,15772172437),(1294,0xeb05f02f01760a3),(1303,12617810073),(1306,0x59024806c01b80cc058028),(1363,0x7d03600ec06e01a),(1375,0x5b026c130097),(1407,0x7d038819c07802f),(1453,157),(1469,13691756731),(1471,0x16a03881b80d604a),(1474,1802393),(1491,0xfa07103701b0076029),(1494,0x7d03601700a4032),(1500,0x7f03e81b80d803b),(1517,1810604),(1520,0x1bc0d705b0278130095),(1550,1409172),(1552,0x5f02dc15e0a9),(1560,0x7382f816e0a9),(1563,0x5b82a4148094),(1572,0x5e02e015a0a9),(1581,0xe206e036019c06e029),(1617,0x17003881b80d6029),(1684,0x7f03881ac09403e)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2476096 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x56000800301f1 0x61200cc3191841 0xcbc4e2871b0642 0x9541298aff01da) (w 0x2c3a387490e96 0x17945d682cf0212 0x11b46248473186e 0x2d6c09a80ad00fe)) (q (w 0x107414b80d90a82 0x504071802101d2 0x540b68011036e 0x2e00080070006) (w 0xd2438d88b1073d 0x16fc27340118e92 0x4244ad87470dee 0x5b40108541001e))) (q (q (w 0x400380150006 0x256c0088030803b 0x4600380150a82 0xb3c2368a1d0269) (w 0x1c2a085e70bca 0xf1c0784023802a 0x139419089870112 0x1bdc4e2871b0c92)) (q (w 0x8c3a387490e96 0x4408480530626 0xe0406c854102da 0xa3c01b823d00e6) (w 0x2c08e801d01c6 0x40018015000e 0x75417480988017 0x2c05e81b70072)))) (q (q (q (w 0x4001816d0032 0xa3c25e86ce8023 0x42407182d5174e 0x1504257809d018e) (w 0x5b40058011023a 0x400380150006 0x84007806c8023 0x2c0088099001f)) (q (w 0x2e000800302da 0xc8415981650b65 0x271438d86ab09ce 0x1d243a08aff0dee) (w 0xbcc55380130e8e 0x424019895b05aa 0x150400580fb01b2 0x54004816d0042))) (q (q (w 0x460008003000e 0x2f6c50082390055 0x4c426f84e1120a 0x40b680110016) (w 0xb840cf40138006 0x445ad80ad00fe 0x6600981b70132 0x150427389450361)) (q (w 0x9e200ec007002a 0xb8c24380ad170a 0x5dc0998b7b05c2 0x99c11e8191003a) (w 0x4c0748019023a 0x4406c800b01f6 0x3072009c0150006 0x24145f08abf03de))))) (q (q (q (q (w 0x440b181b7095e 0x15a462d811d02da 0x3ec06c80130222 0xc00085410016) (w 0x1d2200cc007002a 0x8cc4ce820f001a 0x1c5c19081a10eba 0x4442b482070dfe)) (q (w 0xb842a080d90026 0x5400380090022 0x19f2006c0010006 0x24243618a35007a) (w 0x2b40f3800d1266 0x3a420e8b5b00fe 0x641c0816d0042 0x4442b48c5b023a))) (q (q (w 0x2c07d80d90026 0xc00380090a82 0x6dc0a18001002a 0x15a462d811d0032) (w 0x3ec06c80130222 0x5400385410016 0x36277800b8006 0x4600a8541000d)) (q (w 0x262009c4d90015 0xc0884019836e 0x19545dc401d8026 0xc00981090206) (w 0x8e00880070002 0x2a00dc00b0036 0x193c5bf402580d2 0xc0c16d82dd0e16)))) (q (q (q (w 0x1f8c4fa87170602 0x195408e823d1946 0x2400e80150206 0x4c0018001000e) (w 0x25b40cd8098804f 0x195409d80250402 0xbc414b80230206 0x1c00d80271862)) (q (w 0x4c00580030022 0xd469440238002 0x19540b7815112da 0x6c01180fb0206) (w 0x540038009003a 0x400980030022 0x2a00dc0210003 0x2612010c001012a))) (q (q (w 0x1c00e800b0166 0x2241e383168047 0x1e9c11e8987091a 0x38c08e828f01da) (w 0x42400283ab03ca 0x3a420e856f0ada 0x1d2c32487490e36 0x1bdc032817709ca)) (q (w 0x2401080230e8e 0x740088015000e 0x400580030036 0x126c1a640258026) (w 0x75c0e7848d0da2 0x10742b7856d01e6 0x1c008801b09ca 0x9e00a801d0012)))))) (q (q (q (q (q (w 0xa651782e10125 0xa407180cd0209 0x14c023810705ba 0x1c00180150012) (w 0x48a014c0010026 0x944014802703ce 0xab402980fb0092 0x1940bb8167004a)) (q (w 0x19cc38686b10c92 0x1d243a0874b0dee 0x3a420e80230e8e 0xc005856d0042) (w 0x4c004800d0002 0x5400d801d000e 0x3407b800a801b 0x2c01080f6801b))) (q (q (w 0x4740f280048043 0x10740068109174e 0x2c009802101d2 0x5400380030002) (w 0x1392011c01b0022 0x1bdc38582db039e 0x8f438c871713ea 0x93c156800d135e)) (q (w 0x11c402980fb04a2 0x5400e800908de 0xc00d80070022 0x2a012c0010026) (w 0x19ec1c940278166 0x8ec04f805102fa 0x1c6c35880651946 0x1d1c3a487410dee)))) (q (q (q (w 0x3412780270cb2 0x14c07d838101d2 0x4400d80210046 0x1c00e80150012) (w 0x2600080030026 0x5e0b28ca3002d 0x7ac38c847108de 0x6943398bad134e)) (q (w 0x3a420e800d0012 0x1c00e80150042 0x2600180110036 0x1aac07682f1003d) (w 0x30c40e481cd0e1a 0x1d243a0874b0696 0xc4071811d0142 0x3c5d382d512b6))) (q (q (w 0x8407780e9001a 0x6c00981090012 0x44005801d0006 0x140008015000e) (w 0x6c01080e9083a 0x472000c0130006 0x2401080250032 0x5a000c0030002)) (q (w 0x19cc4d381eb0e32 0x11c42378001034a 0x84074841d001a 0x1c008801d002a) (w 0x1f22000c0030036 0x3bc0008643070e 0x4400a800d0012 0x3000e))))) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

set_option maxRecDepth 65536 in
private def yy_s2476097 : Store4 := (node (node (node (node (node (lf 548883) (lf 3691405347) (lf 7181492323) (lf 3359067)) (node (lf 10537345173) (lf 68723570860077) (lf 0xf007683a81980ac) (lf 704517)) (node (lf 12819095707) (lf 56630687948871) (lf 17181909224) (lf 17046683665)) (node (lf 0x1d00b805802a4148088) (lf 16040714443) (lf 3260687) (lf 17046683738))) (node (node (lf 581639) (lf 34638307581975) (lf 0x77039c18c0a6) (lf 3457387)) (node (lf 18143619768329) (lf 4228341791) (lf 69826438291535) (lf 1187975)) (node (lf 2885984291) (lf 0x68832418a089) (lf 2089087) (lf 0x6402a0090028)) (node (lf 3288703019) (lf 14832672917) (lf 3326247) (lf 3288703019))) (node (node (lf 1286277) (lf 66524279136281) (lf 0x2d406e03601ac0c402a) (lf 3375481)) (node (lf 0x23405a00f0070036012) (lf 0x7f82fc17609f) (lf 0x7783ac1ce0af) (lf 15436144742)) (node (lf 1368103) (lf 5167996997) (lf 0x8083fc1fa0f1) (lf 0x7c02d80f0036)) (node (lf 15906218149) (lf 68725718605853) (lf 3424567) (lf 15906218149))) (node (node (lf 1433759) (lf 1531963) (lf 8389533805) (lf 3408255)) (node (lf 14832607389) (lf 5033730115) (lf 0x17003881b00a0030) (lf 12482723857)) (node (lf 0x7382dc14e0a3) (lf 15906611405) (lf 3326211) (lf 0x7803200e0048)) (node (lf 16040452267) (lf 69825364418591) (lf 3195205) (lf 16040452267)))) (node (node (node (lf 1335431) (lf 0x26403a01b00cc044012) (lf 0xb201b00c4044) (lf 3514795)) (node (lf 30238247673875) (lf 0x27807c01e80e805801c) (lf 62129856929895) (lf 15435874309)) (node (lf 14966841503) (lf 0x67032018e086) (lf 68726792364093) (lf 0x5d0260074018)) (node (lf 58827831861283) (lf 1712209) (lf 3162395) (lf 0x7e03980f8066))) (node (node (lf 1630343) (lf 0x26c03e01c00dc04c016) (lf 0x7c83a41ce0a9) (lf 3342703)) (node (lf 0x5c8284132095) (lf 8523341879) (lf 0x5b80fc06f035019809c02e) (lf 11275395112)) (node (lf 11476967587) (lf 0xe8068032418c088) (lf 0xbf01fc0bc03e) (lf 0x7502a00d4028)) (node (lf 4094042157) (lf 0x15602f015c08c016) (lf 3457321) (lf 4094042157))) (node (node (lf 0xcc0560270120084) (lf 66524279021593) (lf 0x7703b01d60aa) (lf 3473785)) (node (lf 6241361947) (lf 0xfe05f82e816c0ae) (lf 0x7f83bc1ce0af) (lf 16107233392)) (node (lf 56628003282983) (lf 7315529805) (lf 17249067249) (lf 12482953274)) (node (lf 3288719399) (lf 1810589) (lf 3391803) (lf 3288719399))) (node (node (lf 139273) (lf 0x27403e01e00ec05401a) (lf 68727060930605) (lf 3539327)) (node (lf 2214846487) (lf 1613893) (lf 0x7883b41d20d1) (lf 1187926)) (node (lf 0x1cc0b605702a014e086) (lf 5436465223) (lf 3482023) (lf 737366)) (node (lf 1450033) (lf 17248805085) (lf 3211591) (lf 1450033)))) (node (node (node (lf 565253) (lf 12617973924) (lf 1892455) (lf 3457381)) (node (lf 30238650327059) (lf 0x7e82f41760ad) (lf 69826572574823) (lf 16107044869)) (node (lf 2214830105) (lf 4899528773) (lf 0x17c03e81b00b803c) (lf 0x7302600cc018)) (node (lf 0x7582ec15a0ab) (lf 14027448521) (lf 3178785) (lf 0x7e03a80f806a))) (node (node (lf 0x1900a8048022410c084) (lf 0x5c02dc14c096) (lf 0x7883a41920a9) (lf 3457393)) (node (lf 0xb80500264128088) (lf 69823216705583) (lf 0x7883bc1d60af) (lf 12483354682)) (node (lf 2751766563) (lf 58829979639883) (lf 0x8083fc1be0bf) (lf 0x7f02a00fc028)) (node (lf 11879686315) (lf 8120770585) (lf 3309867) (lf 11879686315))) (node (node (lf 385055) (lf 0x5c82dc152099) (lf 1941613) (lf 3375485)) (node (lf 10805813403) (lf 4228358193) (lf 1974385) (lf 17046683655)) (node (lf 0x49806c02e014009c044006) (lf 14027432139) (lf 17249018097) (lf 0x7802e80e003a)) (node (lf 4228243499) (lf 16980353181) (lf 3350935) (lf 4228243499))) (node (node (lf 1187977) (lf 0x5f02f017609a) (lf 0x7883b41d60cd) (lf 10201636888)) (node (lf 6375596055) (lf 0x28804c0240114084004) (lf 0x2000f107703b01a00b0) (lf 15704342545)) (node (lf 0x2500300148098048008) (lf 6375989319) (lf 3195149) (lf 16643981398)) (node (lf 7583703085) (lf 0x6f03701a00a0) (lf 3342667) (lf 7583703085)))) (node (node (node (lf 1613957) (lf 0x5e02e0148094) (lf 0x7703a01ce0c6) (lf 3457383)) (node (lf 0x5b827c132097) (lf 0xfc05e82e815809c) (lf 69826572574767) (lf 16912449541)) (node (lf 10805813401) (lf 0x64831c18a089) (lf 0x8003f41d80dc) (lf 0x7e02600f8018)) (node (lf 0x7582ec1560a3) (lf 0x1e00d10670330190090) (lf 3227941) (lf 0x7f03c00fc070))) (node (node (lf 630813) (lf 3825655833) (lf 0xf807803a41900a8) (lf 3391859)) (node (lf 50029859659795) (lf 0x5f82ec16e0af) (lf 0x7f83c41de0cf) (lf 1106006)) (node (lf 11342749859) (lf 0x75833c19a0cb) (lf 0x8003fc1bc0be) (lf 12214550582)) (node (lf 11879686309) (lf 0x15a02e016c09401a) (lf 3277107) (lf 11879686309))) (node (node (lf 1695889) (lf 16711622825) (lf 8389501035) (lf 3473789)) (node (lf 10805813397) (lf 0x14001f00f0070020) (lf 0x17003881b80d8030) (lf 11274616849)) (node (lf 0x5b82bc1520a7) (lf 14027432133) (lf 3195139) (lf 13422477384)) (node (lf 11879702699) (lf 52232909938719) (lf 3473729) (lf 11879702699))) (node (node (lf 1812127763) (lf 1548349) (lf 0x7e83c41da0cd) (lf 12214902838)) (node (lf 10805829783) (lf 47833655337027) (lf 24831082546) (lf 16643981329)) (node (lf 0x1700b00548298148088) (lf 14966989007) (lf 3326221) (lf 15704342618)) (node (lf 0x7882c415a0a9) (lf 843875) (lf 3359063) (lf 0x7882c415a0a9))))) (node (node (node (node (lf 548899) (lf 3691405331) (lf 6913024067) (lf 3391835)) (node (lf 1253525) (lf 68723570860061) (lf 0xfc07683a81980ac) (lf 1089622)) (node (lf 14966579355) (lf 0x5180ac04e024011c084006) (lf 17181909176) (lf 17046839422)) (node (lf 1400875) (lf 14966972615) (lf 3293455) (lf 0x7503980d4066))) (node (node (lf 1122439) (lf 0x26c03e01c00dc064026) (lf 0x7c83c41d20e7) (lf 3211631)) (node (lf 2214797335) (lf 8523341883) (lf 69826438291503) (lf 10200743943)) (node (lf 3422855203) (lf 0x74832418a089) (lf 69826438225983) (lf 11274993704)) (node (lf 3020251173) (lf 14765555860) (lf 3375401) (lf 3020251173))) (node (node (lf 1417373) (lf 3825541145) (lf 0x2d406c035818809402a) (lf 3408249)) (node (lf 10604478619) (lf 0x7f82fc16e0af) (lf 0x7f83bc1d60cf) (lf 15704342535)) (node (lf 30239321546787) (lf 6241755211) (lf 17249067261) (lf 0x7e02d80f8036)) (node (lf 15906349229) (lf 0x15c02e816809801c) (lf 3473719) (lf 15906349229))) (node (node (lf 1695903) (lf 34638576115739) (lf 7584194637) (lf 3441023)) (node (lf 0x1b80bc0500274134094) (lf 6644342851) (lf 0x8083c41de0ed) (lf 12483436602)) (node (lf 0x7382dc15e0a7) (lf 0x1d80dc06803341940c4) (lf 3350935) (lf 0x7c03200f0048)) (node (lf 12819226791) (lf 17114587343) (lf 3227973) (lf 12819226791)))) (node (node (node (lf 10872733828) (lf 12685090981) (lf 0xb201b00c4024) (lf 3375461)) (node (lf 47830433718291) (lf 12685107373) (lf 69826572574827) (lf 15436128358)) (node (lf 1318945) (lf 0x73033818e086) (lf 0xbe01f40d805c) (lf 0x640260090018)) (node (lf 0x25403a01700b0056022) (lf 62127843434569) (lf 3195163) (lf 0x7f03980fc066))) (node (node (lf 0x6482a4132089) (lf 0x5f82dc14e097) (lf 0x74839c1920a9) (lf 3375473)) (node (lf 0xa004c8258128088) (lf 8523341871) (lf 0x7883bc1d60e7) (lf 12214255623)) (node (lf 11476983971) (lf 0xe80680324188088) (lf 0x17e03f81b80bc03e) (lf 0x7802a00e0028)) (node (lf 7315267629) (lf 8120885321) (lf 3162411) (lf 7315267629))) (node (node (lf 253969) (lf 12416639145) (lf 0xee07603ac1940aa) (lf 3539321)) (node (lf 4093911069) (lf 0xfe05f82e816c09e) (lf 0x1e00ef075039819c0ae) (lf 16643981319)) (node (lf 56628540153895) (lf 6241755205) (lf 0x8083f41f20f1) (lf 12482986042)) (node (lf 4228259887) (lf 16980353229) (lf 3440955) (lf 4228259887))) (node (node (lf 270353) (lf 0x27403c01d80c805401a) (lf 8389501005) (lf 1105925)) (node (lf 4228128799) (lf 4899512387) (lf 0x8083c41da0d1) (lf 1187930)) (node (lf 1384489) (lf 6376005711) (lf 3547567) (lf 15435874390)) (node (lf 3288719401) (lf 14832771233) (lf 3342663) (lf 3288719401)))) (node (node (node (lf 1122437) (lf 12617973908) (lf 0x166037019c0c4046) (lf 3359079)) (node (lf 47830836371475) (lf 0x7e82f417609d) (lf 62129856897103) (lf 16107217008)) (node (lf 0x24002100f0070030010) (lf 5436416071) (lf 0x17c03e81b00b803c) (lf 0x7502600d4018)) (node (lf 0x5d82bc1560a3) (lf 0x78834419e0c9) (lf 3211553) (lf 0x7f03a80fc06a))) (node (node (lf 237585) (lf 0x5f02dc14c096) (lf 0x7c83a41920a9) (lf 3482023)) (node (lf 1269787) (lf 69823216705567) (lf 0x7f83c41de0e7) (lf 13422362631)) (node (lf 3020202019) (lf 58829979607107) (lf 0x7f83bc1be0bf) (lf 0x5d02d8074036)) (node (lf 11611234469) (lf 52233044189259) (lf 3309873) (lf 11611234469))) (node (node (lf 647199) (lf 0x7c82e416e0a9) (lf 7584194667) (lf 3391869)) (node (lf 10537361557) (lf 4094042145) (lf 62129856946257) (lf 17046757502)) (node (lf 0x4980cc02e014009c044006) (lf 13758980293) (lf 0x10107f03f01f00f0) (lf 0x7c02e80f003a)) (node (lf 4228243495) (lf 1826911) (lf 3375425) (lf 4228243495))) (node (node (lf 1319057) (lf 0xbe05e02ec15409a) (lf 0x7883b41d60ad) (lf 11274616837)) (node (lf 6375858207) (lf 13758963909) (lf 0x2000f107703a01a00b0) (lf 15704662122)) (node (lf 0x2500380148098048008) (lf 7449731143) (lf 3244301) (lf 16912449622)) (node (lf 7583703081) (lf 0x8003781b80a0) (lf 3178833) (lf 7583703081)))) (node (node (node (lf 73735) (lf 1499191) (lf 0x7703a01ce0a6) (lf 3506535)) (node (lf 86871620378758) (lf 1564735) (lf 69826438324327) (lf 16912523388)) (node (lf 0xa104f0270130090) (lf 0x7483441920c7) (lf 0x8003f41d80bc) (lf 0x7f02600fc018)) (node (lf 0xba05702b01560a2) (lf 1810629) (lf 3309861) (lf 0x7e03e00f8078))) (node (node (lf 0x21804c0160070020004) (lf 8120639543) (lf 1925227) (lf 3424627)) (node (lf 50031738740763) (lf 0x5f82ec16e09f) (lf 0x7f83c41de0af) (lf 737287)) (node (lf 11611185315) (lf 13826097355) (lf 0x10007f83b81bc0be) (lf 0x7302d80cc036)) (node (lf 12685025453) (lf 0x15a02f016c09401a) (lf 3309875) (lf 12685025453))) (node (node (lf 1302663) (lf 16711622809) (lf 7315742765) (lf 3539325)) (node (lf 12684894365) (lf 0x14001f00e0060020) (lf 0x2e007103701b00a0030) (lf 11275477032)) (node (lf 0x7382dc1520a7) (lf 14832771277) (lf 3219847) (lf 13422510152)) (node (lf 12819243183) (lf 69825364451407) (lf 3522881) (lf 12819243183))) (node (node (lf 3422773267) (lf 4094124077) (lf 0x7e83c41da0ad) (lf 12482723845)) (node (lf 12819112095) (lf 56630687899719) (lf 2039929) (lf 16644186232)) (node (lf 0x1d00b00548298148088) (lf 16040730831) (lf 3162383) (lf 16107044954)) (node (lf 0xb105702b0150090) (lf 876643) (lf 3408215) (lf 0xb105702b0150090))))) (node (node (node (node (lf 0x204042011004800c004) (lf 3959840803) (lf 6913024035) (lf 3277149)) (node (lf 1286293) (lf 8389107757) (lf 0xfc07803b41980ac) (lf 737285)) (node (lf 12819095703) (lf 0x5180cc04e024011c084006) (lf 16712007864) (lf 92369177608216)) (node (lf 58827831877675) (lf 16040714439) (lf 3326223) (lf 0x7803980e0066))) (node (node (lf 1237127) (lf 0x26c03e01c00dc064016) (lf 0x7883a41ce0c9) (lf 3285391)) (node (lf 0x46007002000c8058028008) (lf 4228309039) (lf 0x5b80e006f035019809c02e) (lf 10201653272)) (node (lf 2886000675) (lf 0xd00648318188088) (lf 0xbf01fc0dc05e) (lf 11275026472)) (node (lf 4094009387) (lf 6376054855) (lf 3408169) (lf 4094009387))) (node (node (lf 1679517) (lf 8120639529) (lf 0x7783b41d60ab) (lf 3424633)) (node (lf 1286173) (lf 0x7f82fc16e09f) (lf 0x7f83bc1d60af) (lf 15704580202)) (node (lf 56627600613411) (lf 5436448837) (lf 0x8083fc1f20f1) (lf 0x7f02d80fc036)) (node (lf 1433647) (lf 1810637) (lf 3522871) (lf 1433647))) (node (node (lf 1695919) (lf 0x27403e01e00ec06402a) (lf 7584194605) (lf 3473791)) (node (lf 1302559) (lf 5033746499) (lf 0x8083c41de0e9) (lf 13422960712)) (node (lf 0x16c0ae054029c144086) (lf 1695823) (lf 3416479) (lf 0x7e03200f8048)) (node (lf 16040452263) (lf 17114587295) (lf 3293509) (lf 16040452263)))) (node (node (node (lf 1089541) (lf 12685090965) (lf 0xb20188088024) (lf 3391845)) (node (lf 47830836387863) (lf 12685107357) (lf 62129856929871) (lf 15704342533)) (node (lf 2214846493) (lf 1646665) (lf 0xbe01f40d803c) (lf 10201251864)) (node (lf 0x25406a01700b0056022) (lf 62127843418185) (lf 3490079) (lf 0x7803a80e006a))) (node (node (lf 0x150098048022410c084) (lf 0x5f02e016e0a6) (lf 0x7c83c41d20c9) (lf 3408241)) (node (lf 0xb804c8258128088) (lf 8523341855) (lf 0x7f83c41de0eb) (lf 12214919222)) (node (lf 93469629776035) (lf 1663051) (lf 0x17e03f81b80bc03e) (lf 0x7c02a00f0028)) (node (lf 4094009381) (lf 5839069209) (lf 3195179) (lf 4094009381))) (node (node (lf 385041) (lf 12416639129) (lf 0x7603ac1940aa) (lf 3187075)) (node (lf 6241394717) (lf 0xfe05f82e815c09e) (lf 0x1fc0f007783a819c0ae) (lf 16644104312)) (node (lf 56628540137507) (lf 7315497029) (lf 17249050873) (lf 0x7302e80cc03a)) (node (lf 7449485359) (lf 16980353181) (lf 3522875) (lf 7449485359))) (node (node (lf 401425) (lf 0x5f82ec15609b) (lf 8389500973) (lf 1106053)) (node (lf 6375612447) (lf 5167947843) (lf 0x2000f107703b01d00d0) (lf 15435874321)) (node (lf 26940786663461) (lf 7449747535) (lf 3383707) (lf 15704342614)) (node (lf 7583703087) (lf 17248788641) (lf 3162443) (lf 7583703087)))) (node (node (node (lf 1220741) (lf 12349374612) (lf 0x166037019c0c4026) (lf 3408231)) (node (lf 47832446984211) (lf 16980091053) (lf 62129856897071) (lf 16643981317)) (node (lf 10805829789) (lf 5436416069) (lf 0x8083f41da0bd) (lf 0x7802600e0018)) (node (lf 0x7582bc1560a3) (lf 14027432137) (lf 3244321) (lf 0x7c03c00f0070))) (node (node (lf 368657) (lf 1515577) (lf 0xf807803a41cc0a8) (lf 3539313)) (node (lf 50029725442067) (lf 69823216672815) (lf 0x7883bc1ce0cf) (lf 13422878792)) (node (lf 3020234789) (lf 0x29405a0270130096042) (lf 0x8003fc1dc0de) (lf 0x6402d8090036)) (node (lf 12684992683) (lf 0x15a02f01700b604a) (lf 3162419) (lf 12684992683))) (node (node (lf 0x21c04e0170078020006) (lf 0x7c82e416e099) (lf 68727060930667) (lf 3416479)) (node (lf 12684861595) (lf 0x28003e01e00e0060020) (lf 62129856946225) (lf 10200743953)) (node (lf 0x5b82a414e0a3) (lf 14832738507) (lf 3162371) (lf 0x7e02e80f803a)) (node (lf 7449468967) (lf 52232909938767) (lf 3408193) (lf 7449468967))) (node (node (lf 1450129) (lf 0x5e02ec15409a) (lf 0x7e83b41d60cd) (lf 11275378728)) (node (lf 0x4780bc03e010007c034016) (lf 0x66032018a084) (lf 0x2000f107603a01a00b0) (lf 16107044881)) (node (lf 0x25003801800a404c008) (lf 7449862223) (lf 3260685) (lf 17046683734)) (node (lf 0x4c00e003101700b0050010) (lf 0x8003781a00a0) (lf 3211601) (lf 0x4c00e003101700b0050010)))) (node (node (node (lf 188423) (lf 31339772698647) (lf 0x74039c18c0a6) (lf 3359083)) (node (lf 0x5b027812e086) (lf 4228341815) (lf 69826438324303) (lf 17046683653)) (node (lf 1335331) (lf 0x68832418e089) (lf 0x8003f41b80bc) (lf 0x5b02a006c028)) (node (lf 0xea05702b01560a2) (lf 1810581) (lf 3211559) (lf 0x7f03e00fc078))) (node (node (lf 1417361) (lf 31339772715033) (lf 61030076801099) (lf 3473779)) (node (lf 50031738707987) (lf 0x7f82fc1760b7) (lf 0x7f83bc1d60e7) (lf 1106010)) (node (lf 11611218085) (lf 15705161931) (lf 0x7f83b81bc0be) (lf 0x7502d80d4036)) (node (lf 15906250925) (lf 1810525) (lf 3359031) (lf 15906250925))) (node (node (lf 1433735) (lf 0x7c82e4152099) (lf 68726792478797) (lf 3359103)) (node (lf 14832378013) (lf 0x14001e00e0060020) (lf 0x2e007103701b00a0030) (lf 12214255633)) (node (lf 0x5b82bc14e0a3) (lf 15906513101) (lf 3227907) (lf 0x7303200cc048)) (node (lf 11745452199) (lf 69825364451359) (lf 3547567) (lf 11745452199))) (node (node (lf 1220629) (lf 4094124061) (lf 0xfc07803b41d40cc) (lf 12483338298)) (node (lf 14966595743) (lf 56630151012419) (lf 25233924152) (lf 16912449553)) (node (lf 0x1d00b80548298148088) (lf 13893198023) (lf 3211535) (lf 16643981402)) (node (lf 0xf005882b8158090) (lf 811075) (lf 3424599) (lf 0xf005882b8158090))))) (node (node (node (node (lf 1335429) (lf 3959840787) (lf 7181459491) (lf 3318163)) (node (lf 1237015) (lf 8389107741) (lf 1957999) (lf 1089626)) (node (lf 14966579351) (lf 0x73833c1920c7) (lf 2072701) (lf 0x5b026006c018)) (node (lf 58827831894059) (lf 16040845519) (lf 3424537) (lf 0x7c03980f0066))) (node (node (lf 1368199) (lf 0x26c03801b80c804c016) (lf 0x7c83a41ce0c9) (lf 3309935)) (node (lf 88520954929301) (lf 4228309023) (lf 0x5b80fc07003781a809c02e) (lf 11274616839)) (node (lf 11208532131) (lf 0xe80648318188088) (lf 0xbf01fc0dc03e) (lf 0x7302a00cc028)) (node (lf 7315234859) (lf 5839052823) (lf 3424553) (lf 7315234859))) (node (node (lf 1679533) (lf 8120639513) (lf 0x7703b01d60ca) (lf 3449251)) (node (lf 2214830107) (lf 0xbf05d02d815c09e) (lf 0x7f83bc1ce0cf) (lf 16107044871)) (node (lf 30239724216359) (lf 6241787981) (lf 17249067257) (lf 0x6402e809003a)) (node (lf 3288719403) (lf 2072797) (lf 3359035) (lf 3288719403))) (node (node (lf 0xce0570278120086) (lf 0x27403e01e00ec06401a) (lf 68727060930637) (lf 3506559)) (node (lf 2214846491) (lf 0x2840620250118088043) (lf 0x7883bc1d20d1) (lf 704529)) (node (lf 0x1cc0ae054029c144086) (lf 5436465227) (lf 3449251) (lf 0x7f03200fc048)) (node (lf 16040583343) (lf 0x7f037c19c09e) (lf 3342661) (lf 16040583343)))) (node (node (node (lf 303109) (lf 12684927125) (lf 0xb201b0088024) (lf 3424613)) (node (lf 47832447000599) (lf 16980091067) (lf 62129856929839) (lf 15704563818)) (node (lf 2214846489) (lf 44535120453701) (lf 0xbe01f40b803c) (lf 10201284632)) (node (lf 0x5d82b41560a3) (lf 0x2a00510270130090010) (lf 3522847) (lf 0x7c03a80f006a))) (node (node (lf 0x190098048022410c084) (lf 0x5f02e016e096) (lf 0x7c83c41d20a9) (lf 3441009)) (node (lf 0xb8050026412c088) (lf 69823216705591) (lf 0x7883bc1d60cf) (lf 12482723847)) (node (lf 1351717) (lf 58829979623499) (lf 0x8083fc1de0df) (lf 0x7e02a00f8028)) (node (lf 7315365933) (lf 8120885273) (lf 3244331) (lf 7315365933))) (node (node (lf 647185) (lf 16711622839) (lf 0x7703ac1940aa) (lf 3219847)) (node (lf 6241624093) (lf 0xfe05f82d815c09e) (lf 0x1fc0f0077839819c0ae) (lf 16912539772)) (node (lf 56628540203047) (lf 7315628109) (lf 17249050865) (lf 0x7502e80d403a)) (node (lf 3154468903) (lf 16980353229) (lf 3277117) (lf 3154468903))) (node (node (lf 663569) (lf 0x5f02f01760aa) (lf 0x7e83c41da0eb) (lf 1187973)) (node (lf 4228112411) (lf 5167980613) (lf 0x1e20ee07603a01a00b0) (lf 15436226662)) (node (lf 0x25003801800a404c024) (lf 5302214727) (lf 3178765) (lf 16107044950)) (node (lf 62125695672361) (lf 0x8003781b80d0) (lf 3195211) (lf 62125695672361)))) (node (node (node (lf 1351813) (lf 12617810068) (lf 0x166033818808c026) (lf 3424615)) (node (lf 47832447049751) (lf 16980091037) (lf 69826572574799) (lf 16644087928)) (node (lf 10805829785) (lf 44535120437257) (lf 0x8083f41ba0bd) (lf 0x7c02600f0018)) (node (lf 0x7582ec15e0ab) (lf 16174948553) (lf 3277089) (lf 0x7e03c00f8070))) (node (node (lf 630801) (lf 3825655849) (lf 0xf007483981900a8) (lf 3359091)) (node (lf 50031738724379) (lf 69823216672799) (lf 0x7883bc1ce0af) (lf 704519)) (node (lf 0x24802c0140094044004) (lf 0x29406a0270130096042) (lf 0x8003fc1dc0be) (lf 12214517814)) (node (lf 15906218155) (lf 0x15a02f01700b601a) (lf 3227955) (lf 15906218155))) (node (node (lf 1302673) (lf 12416524441) (lf 62129722712109) (lf 3441021)) (node (lf 14832345243) (lf 0x14001f00f0070030) (lf 0x17003881b80d8050) (lf 10201735192)) (node (lf 0x7382a414e0a3) (lf 15906480331) (lf 3187075) (lf 0x7f02e80fc03a)) (node (lf 7449600047) (lf 69825364451415) (lf 3440961) (lf 7449600047))) (node (node (lf 1712273) (lf 0x5f02ec15409a) (lf 0x7e83b41d60ad) (lf 12214255621)) (node (lf 10805829787) (lf 1630279) (lf 811059) (lf 16107315312)) (node (lf 0x25003801800a4048008) (lf 14027448519) (lf 3293453) (lf 15435874394)) (node (lf 0x7882c415e0a9) (lf 0x8003701a00a0) (lf 3342673) (lf 0x7882c415e0a9)))) (node (node (node (lf 319495) (lf 30239992635415) (lf 0xee074039c18c0a6) (lf 3391851)) (node (lf 1253401) (lf 4228341807) (lf 69826438324271) (lf 17046741118)) (node (lf 2617548835) (lf 0x7483441920c5) (lf 0x7e83b01b80bc) (lf 0x5d02a0074028)) (node (lf 0xea05d02b81580ab) (lf 1613973) (lf 3227943) (lf 0x7f03f00fc07c))) (node (node (lf 1679505) (lf 66524279136297) (lf 0x2d406e03601ac0c404a) (lf 3252619)) (node (lf 0x23403a00f0070036012) (lf 0x7f82fc1760af) (lf 0x7783ac1ce0cf) (lf 15435874311)) (node (lf 0xac0540294144084) (lf 1679437) (lf 0x8083fc1fa0f9) (lf 0x7802d80e0036)) (node (lf 12684992677) (lf 68725718605901) (lf 3408183) (lf 12684992677))) (node (node (lf 1695879) (lf 0xf805c82d8150098) (lf 68726792478765) (lf 3383707)) (node (lf 12684861589) (lf 4765294659) (lf 0x17003881b80a0030) (lf 12215001142)) (node (lf 0x7382bc14e0a3) (lf 15906480325) (lf 3260675) (lf 0x7503200d4048)) (node (lf 12819226795) (lf 69825364418639) (lf 3424579) (lf 12819226795))) (node (node (lf 10537345173) (lf 8389107771) (lf 0xfc07803b41d40ac) (lf 13422862408)) (node (lf 10671579287) (lf 56630687883331) (lf 0x8083e41d20b9) (lf 16912621692)) (node (lf 0x1d00b805802a414c088) (lf 14966972619) (lf 3244303) (lf 16912449626)) (node (lf 3959873587) (lf 811043) (lf 3490135) (lf 3959873587))))))
set_option maxRecDepth 65536 in
private def yy_prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e8639a83ab0e6d 0x8523d1c2450e39 0x197c32047a58272 0x1e9e27c84fd0c6e) (w 0x142c3d4c5670cad 0x1eb62be80548f57 0x1542ac864f0af9 0x5340a787af800a)) (q (w 0x1ece15785268f63 0x1ed623b84750091 0x16f23dbc12f0815 0x1eee32087b98cbe) (w 0x19342b747bd8446 0x1efe002803b0aaa 0x10522aac5550009 0x156c2b847c18912))) (q (q (w 0x15f62be85718076 0x113c0e183570091 0xa4c3da47c38892 0x1f1e04782248f8b) (w 0x1862308c5690c21 0x1f262e186198c66 0x1ec604b80950f61 0x1f2e30686550c85)) (q (w 0x1f3625c85410a69 0x19a3e7c5450a69 0x197c30e47d183ce 0x116421f461d8ca2) (w 0x114c22047d387f6 0x66422747d587f6 0x1f461c287d08faf 0x123ecc1c70315)))) (q (q (q (w 0x156e2ad855907fa 0x102a3edc5470a05 0x197c30947dd87f2 0x1f862a885008fbf) (w 0x198a3f1c24f0461 0x15b42e347e58c8e 0x167e31f859e8b8f 0x10323f3c6330c91)) (q (w 0x191c31747e987f2 0x1f7c32047eb8c8a 0x1fbe32f865c8fdb 0x1fce29387f18c82) (w 0x140a3fac2590a09 0x121c20d47f78a9a 0x1f9e3f385a88ff3 0x194a3fdc39707e9))) (q (q (w 0x1ffe32187fd8caa 0x16a2400c4b30a6d 0x9fc28745698ad2 0x200e127822e8b53) (w 0x20162b6865d0a51 0x14a2403c4970a49 0x11843ee47f18fe2 0x162e327858a9013)) (q (w 0x202e29483750a4d 0x1fd2406c109059d 0x191427e480f8866 0x191c2eb48118ace) (w 0x190427e48138c8a 0x162240ac65d0ada 0x205429445898c9a 0x20662b38644902f))))) (q (q (q (q (w 0x16f62de865f0ba5 0x149a40dc42d0a01 0x12443f947e58fca 0x11ec02447f389fa) (w 0x207632a860c88f7 0x149240fc8150a49 0x93c281482186da 0x209621185009047)) (q (w 0x14d2413c1e300cd 0x20742d24829898e 0xfe424884149057 0x20be1fc8416905b) (w 0x1244418c3f90825 0x11ee23c847a9067 0x20d6008800f0fd1 0x14922d3c6470b4d))) (q (q (w 0x20d434448378942 0x1542b185849073 0x16161b588208ac7 0x9fc410c4610a19) (w 0x20f617d84129077 0x96c3fb483f8802 0x210e3ef860a9083 0x140a422c25b0a09)) (q (w 0x197c2fc484784b6 0x17f632385fc9093 0x1f3a425c2a90a51 0x20c05647cf895a) (w 0x213e3f78650909b 0x142a428c2350a09 0x190c27e4853909e 0x215e0a0841a90ab)))) (q (q (q (w 0x1a3242cc2a90a4d 0xfac1d1485b88b2 0x2176183841887d7 0xfc03b848309e9) (w 0x1dc1fa485f807a 0x12dc279486180e6 0x1241e6848290c7 0x57c20d486586c2)) (q (w 0x56c0bf4867896e 0x146c1e8847a90d3 0x19342f6486b8a3a 0x160c30386268bdb) (w 0x183a436c055094a 0x142a437c4090f56 0x1594329887188b2 0x155c2aa48738c86))) (q (q (w 0x155e3d586448aab 0x10622b7c56f0075 0x11443ee47ab8856 0x126c42c4875825e) (w 0x15f62be805490ef 0x10222acc64f0ab1 0x170243cc3fb08a6 0x143243dc2230fca)) (q (w 0x52c20b487d88b2 0x23c14e822490ff 0x220e17784089103 0x1052442c1610259) (w 0x93c10848878936 0x1ea63d4860e9113 0x892445c16d09b1 0x183c205488d83fe)))))) (q (q (q (q (q (w 0x126c209488f8ace 0x224e305840a9123 0xb642b5c56b0bb5 0x183420545db8cd2) (w 0x1072306c6430aca 0x584210489582c2 0x22661298230912f 0x13ba44dc48b0a49)) (q (w 0x7cc26c489d890e 0x27412680b0913f 0x1c402b86a10136 0xbdc19246a180e6) (w 0x7cc0ba48a185d2 0x91c05786d69147 0x22960398071046a 0x229e2b6863709f1))) (q (q (w 0x22a61fc814d0829 0x22ae24384470de5 0x13e4292832d087a 0x180431b865d076a) (w 0x18de3238616887b 0x191c2e048ad8cc6 0x1052457c6630b83 0x198c29248b18296)) (q (w 0x1b8a459c6170ace 0x20c12f46e384e2 0x13642438536916b 0x100420948b78536) (w 0x204432b48b98912 0x13f245dc50f1023 0x213c29248bd8aae 0x2c2460c50b117f)))) (q (q (q (w 0x231636b88c38106 0x1974463c65f0c55 0x21fa465c4d71193 0x11842ab48cd87f2) (w 0x15c1f348cf89fa 0x194c28548d180b2 0x100437945658aca 0x234e25984ad0dde)) (q (w 0x235637284310db5 0x235e27e83ab047e 0x23662b686510a15 0xbec20b88db8c26) (w 0x1b6c372814b07f2 0x10bc21684510dde 0x1d427984f10846 0x236246ec6ff00ee))) (q (q (w 0x52c20a861308b2 0x237e217850091b3 0x1bbc37988d90db6 0x121c25984ad11a6) (w 0x217a36dc6ff11ba 0x21cc46b48d380ea 0x1bfc25686f311a6 0x235c228855691a7)) (q (w 0x1bec46984f309e2 0x1bfc03b80750db6 0xef437488d1078e 0xeac12288d48db7) (w 0x11442ab88d389fa 0x1dc03a84f309e2 0x217c43988d28aaf 0x1d42ab84ad0de6))))) (q (q (q (q (w 0x208c37d45578dfe 0x1b6c36f855710bf 0xf1c46886e9077a 0x20c350455787d2) (w 0x1a8612388a50dae 0x155c37b83bd119e 0x102236dc3c70dfe 0x17e430783a91142)) (q (w 0x194432b856d0ace 0x1bbc23083f90a16 0x23c1d686e5084e 0xf4c1de807700e2) (w 0x155c37b83c70dfe 0x155e37486db0df6 0x14042ab88470dad 0x155e1f486db0df6))) (q (q (w 0x155c36f86db10bd 0x118420443e987d2 0x159e30e84408aaf 0x10322b6c4550a15) (w 0x1522fcc2e9025e 0x1ec4111457f8afe 0xbec418461d844a 0x1bbe15185268db7)) (q (w 0x1b8a318c6330c61 0x14a4059829b04c6 0x180c331843d076e 0x190432a86470cbe) (w 0x98e1eb86430c8a 0x22aa21ec1570835 0xed4292889b065a 0x194432f86010cba)))) (q (q (q (w 0x1c0c23083d70a16 0x15442a386f7090a 0xf637f803d007e 0x143c228827904c5) (w 0x152432987030a16 0x233c32186f70caa 0x1ba401e86fb09fa 0xfd437586ff077a)) (q (w 0x98e1f4807700e6 0x8d403883af1189 0x98e374807304c6 0x98c37d803d0dd1) (w 0x1dc03983bd07ea 0xf61e386eb07d2 0x135a131c29b0a4d 0x17742e2464588c2))) (q (q (w 0x118446d88328b8b 0x161e32385868cbb 0x18b2307c6470c1d 0x14d22b2c4d70aca) (w 0xfe42ab46e3897a 0x1bfe0f984e08aaf 0x8ca3d8c12f0fb9 0x210c2044833857a)) (q (w 0x19342bd48438826 0xfe41fd87828af7 0x7dc25d84f290bf 0x12ec15f853690e7) (w 0x209e01388269143 0x88a31cc63909f1 0x8dc452c1ff053a 0x231613f874e9157))))))) (q (q (q (q (q (q (w 0xb32469c5450a01 0xf3402448d58212 0xaec06143cb8796 0x185a46bc26f04ea) (w 0xf8429447e58fca 0xb2246cc2b707c3 0x1202164c2cb00c2 0x8ca165c0450086)) (q (w 0xabc13348db82c2 0x185c20a48dd83fe 0x56c11646178c8e 0x103c1fe82f091c3) (w 0x11c23f48e38816 0x3543e1447d88fa 0x18b223fc27704de 0x239626c850d0ffa))) (q (q (w 0x184a473c3f90829 0x11844724613918e 0x23a613c850c918f 0x9ba475c1830fa9) (w 0x126c29248ed8332 0x23c61ca83f091df 0x9ba479c84f0a19 0x193c2f048f58256)) (q (w 0x23de13c826e8bc3 0x178a47cc19704dd 0x181c2f245e38c7e 0x15662ac80048bcb) (w 0x208247dc4550a19 0x194e32186550ca6 0x15de01d86070aed 0x20860eb81d50445)))) (q (q (q (w 0x1222bdc57b00a9 0x187a47ec47108e6 0x18cc310461f8caa 0xc3e18784d68c43) (w 0x7f2319c8c90a4d 0x5c09f48ff8362 0xbd600c82f4827f 0x7f20b3c02702cd)) (q (w 0x9404e41fd80ea 0x5960138164813b 0x26a0b4c02702d1 0xa43e8409b804a) (w 0x1f660d087d88fa3 0xb2017c023005d 0x1cc08d402d8046 0x7ee03a81fa8237))) (q (q (w 0xc21ccc0770731 0xa418440318046 0xc2e014830a8613 0xe3a03ac07511fd) (w 0x44178438f80de 0xc16010830485e3 0x542181c0210605 0x7c0a94151803e)) (q (w 0x4de007813682a7 0x7d2089c06b0225 0x122441f41f580da 0x210e1fc8842907f) (w 0x122aec55d0009 0x1584002455f8abe 0x15862ba803a800b 0xea2b9c5730075))))) (q (q (q (q (w 0x160402a403b8af2 0x1562c180548aeb 0x3d22bcc58d01e9 0x16ec10440f58b1e) (w 0x160e2db82088b03 0x8222c6c5b50411 0x177c17342098b72 0x163e31e84f885cf)) (q (w 0x17fa27cc63b09f1 0x18242bc45b58c12 0x16de2ee85cc8af3 0x180207ac5dd01e9) (w 0x19542e445b98cbe 0x172632a86028b77 0xb9a2e6c6550c71 0x191c27c42e78c8e))) (q (q (w 0x16ae32685aa89f3 0x16b22c6c64d0b19 0x193c2f745ad8c9e 0x166631f85988bbb) (w 0x160a2aec63f0ab9 0x18942af45838c7e 0x158631285608abf 0x1522bac6250ae9)) (q (w 0x17442d040558c0e 0x162e880048b43 0x2a01dc5d10075 0x17c0054025804a) (w 0x1746335800a80bf 0x2a011c0230015 0xa40054027804e 0x16e02d800a8053)))) (q (q (q (w 0x2a02ec05d0015 0x1ac400545df8d7a 0x17fe354800a8bdf 0x2a300c6c10015) (w 0x1ad400546038d4a 0x1826362800a8c0f 0x2a312c6d30015 0x1b3c00546398d9a)) (q (w 0x18f6356800a8c77 0x2a31fc6b90015 0x24033400b8d92 0x19e33680668013) (w 0xb2017c013005d 0x4c018402d8026 0x1d60ec80748063 0x8a006c00d0ba1))) (q (q (w 0x19bc03340238026 0x76634385de80cf 0x17fa2e8c67d0bdd 0x1a2c30045df8cea) (w 0x17fe33886028bdf 0x1822300c67f0c0d 0x1a7c31246038d1e 0x182634b86388c0f)) (q (w 0x18f2312c69b0c75 0x1a0c31f46398cf2 0x2e349800a8c77 0xb5a31ec1350fb9) (w 0x8dc0a582230b7a 0x113a2dec1ff053a 0xb5a31fc447036e 0x1412323c29d046e)))))) (q (q (q (q (q (w 0x6fc09f464d884e 0x1212327c2150426 0x173232ac4470c7e 0x9c210465f87f2) (w 0x8dc383466b8052 0x8e4382466d8486 0xc2336c66d0e3a 0xbcc192403180e2)) (q (w 0x19d6083809a8cdf 0x19f600b80150429 0x1cc43c588cd0e89 0x1a1e15785288cff) (w 0x1a3e23084590f19 0x1cca34dc3fb0811 0x1a6c3c946a59096 0x1cfc44d873c8d53))) (q (q (w 0x11643c946ad8d0e 0x14a2354c6a90d63 0x1a9635286b58546 0x106235cc401110d) (w 0x23f422446bd884a 0x57c21046c18332 0x7840f2812c82bf 0x1b2608180c28d8b)) (q (w 0x1c12366c4590e79 0x1c1a120c241047e 0x906120871d0492 0x1dbc3b584890881) (w 0x66423f42498eda 0xa7413f82d68d9f 0x221e0ff82228da7 0x17aa466c58b0f59)))) (q (q (q (w 0x841b78305000a 0xc162e68660800b 0x233405f436f8d0e 0x1ddc25e87788bd7) (w 0x16f2466c3f907f6 0x240ec45bd83e6 0x109c28041d98dd6 0x23fe03c83ba8dd7)) (q (w 0x140a480c0bd0f7d 0xac42be490384aa 0xe1418449058566 0x24261578224920f) (w 0xb5a485c1f309bd 0x5143d7490d83e6 0x1afc2be490f8292 0x91440b46ed8dda))) (q (q (w 0x146a488c2a3102f 0x23c38249138f6a 0x245e1fd876c922b 0x5ba171c2e30b99) (w 0x1e3a48cc1cd03aa 0x1b40bb491b87f6 0x229c449491d80d2 0x247e14e87449127)) (q (w 0x156a490c12b0335 0x126c3c3455b87fe 0x24963d4850c9247 0x177a493c0090c11) (w 0x158430249298012 0x1ef427e492b8786 0x11b428647bd8296 0x81c060492d8502))))) (q (q (q (q (w 0x2422060c26504d2 0x11b431e490983fe 0x14340d38264925f 0x60c22441a78502) (w 0x13f43dd88869263 0x57411649338296 0x24de0b18420926b 0xeea49cc5750b2d)) (q (w 0x1f1a1a1c3b70686 0x16ac0c6493b855e 0x24fe2fe83a8927b 0x44a4a0c7fd0b7d) (w 0x4d447149399272 0xbd2471c5e10ae2 0x51420a494386a6 0x52c4434145880a))) (q (q (w 0x81e1038266880b 0x25160e681d502e9 0x20b4230888b0fb9 0x11a6234850c9117) (w 0xec2fb42818502 0x10042e64947871e 0x252e24585269293 0x229a4a6c3c70a39)) (q (w 0xfa41fb494f87f6 0xfa6430807300ee 0xac615884990a4d 0x2186037806d09bd) (w 0xe3a4a8c6110b1d 0x12443c149538be6 0xc224aac5251136 0xc7c1cc495786fa)))) (q (q (q (w 0xfcc1bc83590a02 0x15341e383a307ee 0xde60f682d686b3 0xed24acc5b70cb5) (w 0x24124adc6510b72 0x1382482c3bf0782 0x68c0c6495d88c2 0xf1c3bf495f8242)) (q (w 0x258e2a7851c92c3 0x1dc24b2c3db0a49 0xe8a4b3c3b1075a 0x106a00cc0150032) (w 0xf6c41b49698956 0x25b6004802492d7 0x89a3e0c4010f81 0x1eb24b7c22503a6))) (q (q (w 0x14f24b8c37101e6 0x184c26c4973898e 0x11840e981cb105a 0x15c44b849758922) (w 0x6b417780cf12ea 0x20d4285850d0a4e 0x1ff43f787dd0812 0x18bc316862b0c1e)) (q (w 0x8424883f908c2 0xbbc18984d685df 0xbec373849108c2 0x18c4187840885df) (w 0x149433186650c1e 0x12441fc846105de 0x15dc2cd813685df 0x47c1a580cf061f)))))))) (q (q (q (q (q (q (q (w 0x142c2868861035a 0x102441a882d1116 0x18dc3fe86310fba 0x198c33086650c1e) (w 0xc4e24883f908c2 0xdc4445c345071d 0x142c1a3838e92e3 0x25c420486110cb2)) (q (w 0x218426b857b0be6 0x25d407983f908c2 0xdc417780210a4e 0x25c624883130a4a) (w 0xbc24bac24f0459 0xc0a2f0c34b0bc2 0xb7c2f085e9074a 0x183c3fe84090a16))) (q (q (w 0xdc44b8862f0c5a 0x14941fc846105de 0xe3a16fc4910626 0xec2c285f7062a) (w 0x218426b80cf035a 0x1ff431787dd0a1a 0x18dc008834b103a 0x104c421865d0c2a)) (q (w 0xfe4248831305be 0x254420442df88c2 0xc0e1a082f085df 0xd62189c2bd04dd) (w 0x46a1acc0db01be 0x17861f783f701fa 0xd6402485e986ba 0xf1c28c851d0386)))) (q (q (q (w 0xa141a3894686b3 0x1976286850b050e 0xeec05f80790751 0x18bc31685fd0b92) (w 0x24ac2b7889f0b12 0xd9c1b4836d06d6 0x142c32e834700a6 0x1434142828704fe)) (q (w 0xa9c2bd405388c2 0xb7203cc22512de 0x17d205fc2870222 0x13821b3c38f11c6) (w 0x19943fe863100a6 0x14e23081f30cc2 0xdae0e781250315 0x162626b87eb09f9))) (q (q (w 0x9da421c27f0b79 0x16fa471c271036a 0x183c20449478b9a 0xe5c19449518cae) (w 0x1241af851892df 0x251c11249718796 0xa4c4b84977853a 0xa5c02449718522)) (q (w 0xc043d74979852a 0xddc185497b85fe 0x114021848286ef 0x25fe041821292fb) (w 0xa14289498184b6 0x229c328451388da 0x2616230800a9307 0x191a4c3c3d71095))))) (q (q (q (q (w 0x42c1f8498983e6 0x26360f9816e9317 0x1f324c7c25d0a05 0x40c13947cd87c6) (w 0x183630684fc84e7 0x18224c8c3970655 0xaa4111499389fa 0x28c0558670932b)) (q (w 0x42c04380150026 0x28e0cb84488027 0x19c615a88210a4d 0x20860f6882109b1) (w 0x14d24cbc5430a71 0x32c16b49998a86 0x4c16c40cb85b6 0xcd617083348027))) (q (q (w 0x173a00cc3bd0031 0xd2c28545cf8ac2 0x89407885289337 0x12742bd40f1856e) (w 0x267624587d4856f 0x1b2403381e104ed 0x1b26214850480cf 0x19a04ec0f90139)) (q (w 0x14dc2e883e307ca 0x1c14d829d0a72 0xb3a020c6790082 0x167c0a9406783ce) (w 0x26860ee8448933f 0x15fa1b8c3710825 0x154441249a3933e 0x7cc3458693134b)))) (q (q (q (w 0x9e42ef82d70296 0x5c10a821704b2 0x1a2e33c8015000e 0x5c10b82790025) (w 0x269e33c8225002a 0x96c2ff808f0c75 0x540038017042a 0x20644c98679044a)) (q (w 0x264e00389a70bae 0xbec280842d0c01 0x1c41285ef0d06 0x20942f783f9082e) (w 0x7cc349868b0aa2 0x96413c85df05ae 0x13f434b8215042e 0x171430c85d70c96))) (q (q (w 0x5c4c985c30b82 0x19f22efc015000e 0x177e2ef8683846a 0xaa434f85470081) (w 0x10434f46938cf2 0x1062ef86790552 0x5400b88e9042d 0x1a0c27e86430ffa)) (q (w 0x118400386930c12 0x150c2a486250016 0xaa434f80070082 0x8a2020c6790bbe) (w 0x85c34582790026 0x15ac27e86970d26 0x195c32d85c11032 0x1a0c33c8015002e)))))) (q (q (q (q (q (w 0x143c13c82168027 0x4e00a80170026 0x85a2efc08f0451 0x5400b8683851e) (w 0x189400c8012802b 0x1040ff85d1002a 0x14d2009c0070cf2 0x72416b401587c6)) (q (w 0x504119401783a6 0x1063fe85d48033 0x59a33cc2d70a1a 0x139429c468b83c6) (w 0x76c0fe46938a7a 0x3ac076852883fb 0x23840fe817881d7 0x150429c40ed82b6))) (q (q (w 0x1a5e1eb852882f3 0x1a7e17583fd0819 0x26824c9c49b0a4d 0x2a4d0c16703ca) (w 0xf0428749a785be 0xa8407a49a9850e 0xf5c44d49ab8176 0x26be07f809a935b)) (q (w 0x26c623682850a19 0x28a4d9c5410a6d 0x10bc3f040a38982 0x17fc1d7863a936b) (w 0x19f4127824d0c12 0x1052003c013000e 0x1462009c1491232 0x19ac2f746098a86)))) (q (q (q (w 0x147233ec4870922 0x35c06149b78a86 0x19f6003867c81af 0x14620cdc1b30335) (w 0x26ee1e389b98a9e 0x18024dec3d70a49 0xd7c17a49bf8756 0x1f1600387c49383)) (q (w 0x1f0a3dac0070f69 0x1c02447c3800e 0x11ee003847a8093 0x21aa432c00710c9) (w 0x1c47e486b800e 0x11fe003847e91fb 0x19aa1e5c0070795 0x1c014466b800e))) (q (q (w 0x9e00380268053 0x9202fc00700bd 0x1c02d4025800e 0x176003805c80b7) (w 0x1b02367c0070d9d 0x1c1ac46c1800e 0x244e003891286b3 0x25e24b6c00712d9)) (q (w 0x1c4b84979800e 0x25c60f8857c800f 0x10163b584050e91 0x8940a5808f0e21) (w 0x8ca4e1c4050446 0xc9a4e2c5390cea 0x26a193c32b06ee 0x8b41188377820a))))) (q (q (q (q (w 0x1b5c00485fe938f 0x272604280c28bff 0x272e27e87cb10f1 0x2736008800f081d) (w 0x202c07581cd0f59 0x2431c49cf8a4e 0x11ac44146df8dbe 0x27461cb83ee9107)) (q (w 0x274e3da82970a39 0x147428c829308f5 0x3bc06485ea93ab 0x146a077c3bb076a) (w 0xf341e5847b0522 0x34406145eb93aa 0xd84070804893ab 0x13f43f584d886c3))) (q (q (w 0x96c01647eb83e6 0xa0c2b749d784b2 0xa0e285850f08ce 0x18a24ecc4290fe9) (w 0x70c02449db8ac6 0xa2c146804893bb 0x27724f0c21113bf 0x277610a821101be)) (q (w 0x8ba4f1c1990899 0x10fa345c2310d16 0xa3c13749e588a6 0x27a613f873293cf) (w 0xfc2185c30b0651 0x1cc02b805907ce 0x27ae01e852100ee 0x1a5a104c55f0411)))) (q (q (q (w 0x16fc3e34305860a 0x1184437455f8b9a 0x27b61df850a90df 0xb624f7c4590815) (w 0x9e416b49f1821e 0x135622884d50a3e 0x1c0a0d5c1ab05ad 0x22dc16b49f393d6)) (q (w 0x27d615187f0916f 0x27ca4fbc2a90f8d 0x1bba4f9c3e90a86 0x9fc28649f98916) (w 0x27f615680f493f7 0xad624c82b50a4d 0x11a24b8c1ed12e1 0x8ec1144469850a))) (q (q (w 0x280612a850493ff 0x280e1e083bf0ae1 0x151c37d83ab0dd1 0x1c0e1f489eb0e06) (w 0x1bca4f5c0cd05b1 0xba419d86551396 0x1c402c803f064a 0x1b941f8852f13e6)) (q (w 0x1cc01e80770e06 0xfa435085490dee 0x1b5c04180aa807f 0x21241d483af010e) (w 0xfc17b84fd0c82 0xf4c03886e90d42 0x1cc01e807707e2 0xfc402b805907ce))))))) (q (q (q (q (q (q (w 0xfe039803d00ee 0xfc37d854711a1 0xf403b83f107d2 0x11bc28c403d80e6) (w 0x122c319889e807f 0x52c3f2841480af 0x13f202cc2a907f2 0x49c09f4071848a)) (q (w 0x84203bc22d00e7 0x21f42058279025e 0x14a21f4c45907f6 0x6a40fa446f855a) (w 0x18ce17a83a28a5f 0x128c29381d311cd 0x12a2350c57b03a7 0x47c20546d793b6))) (q (q (w 0x964281411f87fe 0xb740e581f48dcb 0xa7444641f585b2 0x1bce0aa822c8dd3) (w 0x85a37bc3fd0f7d 0x66422446fb8106 0xa262e782888e07 0x4fa2e7c28f0a3d)) (q (w 0x1044c447bf8252 0x1fe2446c27f13f6 0x95c10a48d18282 0x26224f9c08313b7) (w 0xaf41164a0584fe 0x9e414d82d6940f 0x9a504c213045a 0xf44134a0b8012)))) (q (q (q (w 0xf4004866a904f 0x17ba42ec85d141b 0x66a2f7c03d0012 0x774490419b8252) (w 0xc0e17083029243 0x2242507c4bd0841 0xb9400248918802 0xb961fd89e4800b)) (q (w 0x243a376c6890dd9 0x844bd490f803e 0xd9e037836692f7 0x1dba4f2c23913ed) (w 0x1164230876d095a 0x282e01e8a0a93ef 0x4143e84a1183ca 0xf400486249427))) (q (q (w 0x28560f384ca8c4b 0x14d250bc4c50a6d 0xb0c50b4a198986 0x286e0ac822c942f) (w 0xc6618c831d06c5 0x25b218ec3f90811 0x11843a8496d807a 0x287e4c1850a943b)) (q (w 0x1ad2510c49b00b1 0x28964fd8a23909e 0x14b2513c8bf10e1 0x27ea296c5cd0cc2) (w 0x28ae3778a29909e 0x212a0d8c1b103f5 0x14e2427c50b109e 0xe641f74a2d8a8e))))) (q (q (q (q (w 0x13d621884f4945f 0x28c61f184b90a69 0x24f2519c5490a69 0x11542b78017024a) (w 0x99c132834f0192 0x16a44fd8281110e 0x16ec3fe827f03fe 0x15ac32087b90c86)) (q (w 0x8ec27e40178c96 0xa140f882d68193 0x24f63fe883a824b 0x1a5a51ac81113f5) (w 0xf741e14a378fde 0x15842b886050f5a 0x102c44180cf035a 0x21f422c8871093e))) (q (q (w 0x13ac1f843c387f6 0xdf419d44eb87e6 0xf44e985188c0b 0xa7411d861c93a7) (w 0x14ac45688e68c3b 0xf141e480488a57 0x284c20d4a39807a 0x284e01e8231083a)) (q (w 0x268a494c03d1251 0xabc0ff888701e2 0x1244158868706ea 0x1044fd43758f66) (w 0x38607082988083 0x25fc10a8687837e 0x268e01e89de8f67 0x13f24efc5511035)))) (q (q (q (w 0xd6c1cc4017802e 0x5a1adc3f307ea 0xaa43cc40178476 0x14dc50882328733) (w 0x249e01e89269477 0x27ba51ec1c1042d 0x20c3d949ef87f6 0x36c4bf47b3849a)) (q (w 0x85409c8024947f 0x1dfc34b879e9483 0x2916183841e9487 0x35a523c425096a) (w 0x35e13a826f0202 0x1ed23e2c03d0f89 0xf43e147b5807a 0x12601e80488f87))) (q (q (w 0xba3e8c03d0fa1 0xf4016402f807a 0x11ee01e847a805b 0x21aa432c03d10c9) (w 0xf447e486b807a 0x11fe01e847e91fb 0x221e5c03d0795 0xf43674009807a)) (q (w 0x1b0601e86c08d9f 0x244a1acc03d06b1 0xf44bc4913807a 0x1e01e800692f3) (w 0x27822f5c03d0bd5 0xf44ee49e1807a 0x275e01e89d693bb 0x265201ec03d06c1)))))) (q (q (q (q (q (w 0xd8611b82010286 0x21b20d5c1af0355 0x1c8a0d7c5271016 0x29260aa886d848a) (w 0x271c0418a4110d9 0x8d431d8a490462 0x292411d87369493 0x25ce1f189729493)) (q (w 0x159a525ca4909f9 0x159e1fd887d08b2 0x1dcc2f5c54f0bd5 0x11043b78459149b) (w 0x1db41fd81830faa 0x85a527c63b0332 0x14a414d82711392 0x1a0443e83c304f2))) (q (q (w 0x127409486e70d6e 0x109418480630eb2 0x1084245876f0836 0x6643b6849b0ed6) (w 0x2934243863b0256 0x2074527848b0ede 0x1fbc321861f0ffa 0x6643b68a4b0c82)) (q (w 0x22d410b43c38c76 0xa3c4db449d8422 0x63c1e583c30eea 0x24403c48b58c76) (w 0x25cc15e87370406 0x15ec2aa80e50012 0x123c20581ad0ade 0x1adc340876f0492)))) (q (q (q (w 0x187c40e811d0dce 0xfec32087b90c86 0x22048c76d08b2 0x14dc29a82c107c6) (w 0xcc419980910a92 0x110c1e083bf090e 0x21f422c88710882 0xf0c3ba88b50ee6)) (q (w 0x64c0cc876d07f6 0x292431d87690306 0x292c321861f0ffa 0x152400a80088123) (w 0x9d41378101057e 0x28ca124c87d04f2 0x11c43eb833b06fe 0x926124876d0892))) (q (q (w 0x2428682c111ed 0x92425c84bb13ee 0xf0e17483a28493 0x34c10b812f081e) (w 0x9d413781010186 0x14342858279077a 0x18ec124876f08c2 0x292c32187fd103a)) (q (w 0x35c4db42498122 0x2441248773051e 0x22d614883ca8493 0x1dac07983db0d41) (w 0x121c25585270a4a 0x11ac1e084490ade 0x143c3b6845108da 0x1adc340887d0a1a))))) (q (q (q (q (w 0x13ac22440f38dce 0x110c0d2856e89d7 0x127c1df83b30af6 0x1db41fd845910e2) (w 0x121c1e983dd09d6 0x149c4058529018a 0x40414d80c313aa 0x9e406b827504de)) (q (w 0x1a042f5877301e6 0x187c3fe86e70d6e 0x1fbc32486190c86 0x1da40488a4b0c82) (w 0xb3a079c2490eea 0x1814210815f02c2 0x12443b6876b0fae 0x149c02284870916))) (q (q (w 0x9bc080829b0186 0x1dbc3ba863b04ea 0x70c1ab8484834b 0xece3eb84490f8a) (w 0x71c3d685ad0fb1 0x11041ee83db09b2 0xfec229889b0916 0x13ae1548736838f)) (q (w 0x18407f84cf11b6 0x9dc06a80c300c6 0xecc24385270536 0x1dbc0d281c70eda) (w 0x244124877501e6 0x4743b486e70d6e 0x190c30f82610c76 0x19043f786490c62)))) (q (q (q (w 0xcbc2be40919496 0xa4c148804881e7 0x71e0428216834b 0x9d4124c1010185) (w 0x67c44284ca8523 0x14dc29c86c5070e 0xa8c14e87750e6e 0x14da0cfc7490536)) (q (w 0x20c38642938992 0xece11a8247042a 0x16b609d8295042d 0x258a2f5c5cb04c9) (w 0x11e423d83d112f2 0xd1420743d19376 0x135413d856f09c2 0x149c16b80cb0af6))) (q (q (w 0x18c43f7856b0562 0x192c1ee83db103a 0x244432186490c82 0x9140f982a309fa) (w 0x2624504873684f7 0x7cc13c820b041e 0x1dd4325856b136e 0x1a04122827b09fa)) (q (w 0x1d243b486e70d6e 0x4bc1e8876f0122 0x1c8c09d83cb024e 0x2712107c63b0272) (w 0x1cdc116824d0a86 0x271a13dc29b053a 0x1c8c12582150106 0xb5c0ff81f30e6e))))))))) (q (q (q (q (q (q (q (q (w 0x4b40c1827b04ca 0xe744db427b8c76 0x9ec13c847b842e 0x83c23d427b8e92) (w 0x1cdc0aa872288f7 0x67c45b888703e6 0x150c30489d308a2 0xf2c0a0876f0e92)) (q (w 0x9ec23d8279052a 0x16ec31887b90ad6 0x190c32486410c96 0x1dbc107863b09fa) (w 0x83c1d9809107a2 0x1ed4106851e833f 0x9ee0418085138e 0x92c16b81f30e45))) (q (q (w 0x9ec10b821504f2 0x44a13dc63b02c2 0x156c16d80cb0112 0xdd411285cd03e6) (w 0x164413d873703fe 0x1eb41e3876d0ed6 0xf7424584910af6 0x1ad437782b11016)) (q (w 0x192c3f787b90ad6 0xecc27e86430c82 0x47437386b70d02 0xf443b787690c76) (w 0x67c3ba82a3041e 0x4b2044c0910e92 0xf1c304419f8306 0xf940ca8008841f)))) (q (q (q (w 0x89629a844907c6 0xa6c16280170e6d 0x243b783e50a72 0x89426284ad0986) (w 0xfca112c6e70d02 0xdec1f7427b81f6 0x14d40f3827b0012 0x4e439143758a72)) (q (w 0x77c39b812d1312 0xece00488270586 0x1b1409c886d09f9 0xf9400483b30a6e) (w 0x20642b5837507c6 0x9fc47d86570cb6 0x190c4a4876a86eb 0x7fc18484fd02be))) (q (q (w 0x13c439b83970476 0x12ec29b81db0586 0x57e1f183e50012 0x79c25c827b0011) (w 0x1dbc0af85390a6a 0x57e112876d06ea 0x9ee39b81ff129d 0xdec1fa87b30235)) (q (w 0x14d40f382c50012 0x194413d83c90a72 0x57c13f83bd0a1e 0x1dcc31d82250eda) (w 0x9ee04887490112 0xcc419981c50f5d 0xed400480bb017a 0xf4c1f183e5076e))))) (q (q (q (q (w 0x143c32885b904f6 0x8943b6815f077a 0x47437386b70d02 0x1d2413f87690c76) (w 0x57e04487730122 0x11440e2c8110a19 0x2443a4827f02be 0x57e52480890ee6)) (q (w 0x1dcc048883b0e91 0x57c2a4876f0112 0x5e14e801682bf 0x57e524881102bd) (w 0xf741df83c10af9 0xac429482810a1e 0x16ec2db86610cb6 0x1eb45018282844b))) (q (q (w 0x14a440583dd0af6 0xac432187fd0502 0xa0a13dc6410fde 0xacc14089050af6) (w 0xa0c24b89648507 0x1ff43f782b104f6 0x273a13dc6430c82 0xefc1e081ab0ae2)) (q (w 0x16a44fd82d905ae 0x1adc340827f0546 0x2443a487690dce 0x57c3ba80890ee6) (w 0x19043f786430ffa 0x2924525864b0ad6 0x106c483841c8113 0x57e23c89788123)))) (q (q (q (w 0xd64141c51d0a32 0x1dc42a683c704b6 0x4e410842b38112 0x2243fb877086eb) (w 0x2f437b42b38566 0x1a0413384f9034e 0x1ff433186e70d6e 0xf041df86610b76)) (q (w 0x11843b741a78ed2 0x7fc39b88230aa2 0x1ff4514850f034e 0x1dc431d811d0cc2) (w 0xacc3b9827f0112 0x19344ab8420834f 0x1db43b5844702c2 0x15443b7848b0922))) (q (q (w 0x7fc39b824f1046 0x121c04487710c76 0x1db449882648767 0x1adc340848b044a) (w 0x17aa1dbc4870dce 0xfe422484f90306 0x20943b589930eda 0x202c1db876f0aa2)) (q (w 0x1dc41d98527090e 0xacc3b9827f0112 0xece3b481a70a4e 0x99c27c80bd0ab5) (w 0x1eb428682250cae 0x1b9c35b86810562 0x1da429483dd1016 0xf2447e422588a2)))))) (q (q (q (q (q (w 0x13a44c983ef0eda 0x154441285010ed6 0xe8a158c0890ee2 0x20c4e081c3007a) (w 0x93c4e3864d1302 0x1dac0ff873702c2 0xac43b78491044a 0x149c29483d30766)) (q (w 0xacc3b9827f034e 0x69e04487710c76 0x89624d88b30d71 0x25e20d3c2a3034d) (w 0x146c28c82b1879e 0xece21688d28567 0x57e435815f0565 0xede123823b0e0d))) (q (q (w 0x24821e4c3c7136d 0x8c223cc44f0c7e 0x12e44b6447b82b6 0xada26ac8a10a6e) (w 0xaf429e42b7893e 0x13a6161822c893f 0x1ffc2d445b782c6 0x18fe1258a1a8bd7)) (q (w 0x18ea350c24b08f5 0x36c08d463b8012 0x1bde0f988e48d8b 0x7ea3fbc24b11c1) (w 0x1ffe27984ed037a 0x130626084bf12d9 0xe1c08481e70011 0x20960ed84f09023)))) (q (q (q (w 0x2662435c4c71489 0x12ec4d9486d87c6 0x22de4ac8266910b 0x234e16283e50a79) (w 0x24320afc54102bd 0x2dc4804541848a 0x240625e853c91ef 0x13f2303c0090c0d)) (q (w 0x9da482c8e70fda 0xfba483c10501fe 0xeb438d431f863e 0x24463ba8767121b) (w 0xdd2498c2590421 0x248c3c7494984b2 0x253e16f87509247 0x256616282c30011))) (q (q (w 0x7cc244827f118d 0x79c0ef844892c7 0x25ce038873092cb 0x1e5a4c4c3b709f9) (w 0x26ce347879108a6 0x26de15f82c10011 0x1dd24e2c1930259 0x1c5a4fbc7670756)) (q (w 0x280e3b18771075a 0x1ccc39e89630e39 0x28261d6871892c7 0x28a63b28a1b8ee6) (w 0x28ce3b283ab0ee5 0x2052522c8190191 0x11c14c4a498476 0xb7c3ca4a4b808a))))) (q (q (q (q (w 0x293e347850c949b 0x21e63c988790f31 0xb1a528c14b0f81 0xebc3844a5380ca) (w 0x11543cc4a558e92 0x10143914a578f26 0x22b44c944058e6e 0x1e6c5268786915b)) (q (w 0xebc38d4a4d8f3a 0x268c10b4a598eea 0x20960f3882494b7 0x1e243cd89330e5d) (w 0x852499c7550e86 0x23c3844a5d849a 0x92c10a4a5f8e92 0x1ef611f87bc94c3))) (q (q (w 0x1e32531c10512d9 0x1e0a532c7850936 0x299653284910916 0x299e28788711189) (w 0x1d0c11f829d1265 0x8fe3aa879b0e5e 0x1d52499c2a30e9d 0x2740564a698546)) (q (w 0xeac385409d8162 0x93433a470b8e1a 0x29b6119822d14d7 0x2412537c29d0e85) (w 0xaa43994a718296 0x29d616f873e94e7 0x2a53bc061099d 0x18942f780090aae)))) (q (q (q (w 0x244d386068aaf 0x11324d3c6250bde 0x173253cc44703c2 0x7fc3a04a7b83fe) (w 0x29fe14e873e94fb 0x10120aec15d0465 0x10163a48737053a 0x9ac13381d10319)) (q (w 0x9ae125821083a3 0x27ea540c89b0ea1 0x295e3ab879f14ae 0x1d5a541c2a30e99) (w 0x2a043a7491f923e 0x33416e46ad8d5a 0x259c1d787589503 0x2644b6470b8e16))) (q (q (w 0x22ae0a588aa950b 0x1cea511ca230b51 0x11844464a87853a 0x1cc44218744911b) (w 0x2a263ab878b0f32 0x1e6439885bd0e89 0x8b22dec7570f16 0x2a243cf416382c6)) (q (w 0x2a2e24880589513 0x1e243cb872f0e86 0x17c02d89a6951b 0x1e843a04a8f80ba) (w 0x111c53c84ce8f43 0x1d741d5876a9523 0x27164e280089527 0x1cda54ac2a90e81))))))) (q (q (q (q (q (q (w 0x1dac391876d1442 0x2a5e0e9857c9443 0x2a663c780710e51 0x293a54dc12f081d) (w 0x66413b4a9d8ffa 0x2a8630f8440953f 0x1cfa551c2a90e75 0x122c3cf43998732)) (q (w 0x24343ba4aa58f2e 0x63e0c7812c954f 0x1492554c2a90e79 0x15144504aab94ca) (w 0x2ab6425873c8a8b 0xe623d1c23b0f45 0x2abe2948aad1136 0x1e42558c4590e9d))) (q (q (w 0x126c5564ab387f6 0x227c3974ab58a4a 0x1d744558734956f 0x22aa55cc7470e42) (w 0x29bc3aa47c98f92 0x2aee151891e94df 0x23e255ec24d0459 0x26fc31d48f992ca)) (q (w 0x214c29349bf8012 0xaec15c800890a7 0x1d9417d8772957f 0x2a5654a879c9583) (w 0x14941cc84911545 0x4442be4ac38a52 0x100e2018412958b 0x199237bc27f0ded)))) (q (q (q (w 0x91c3824ac78c42 0x153c4e84ac9848a 0x20743fe83e89597 0x1efe0d987be87d3) (w 0x2b36010801f082d 0x2074235899b0639 0x27ac287499b8ffa 0x15ac32187fd050e)) (q (w 0x64402449eb8c96 0x2b461a78408959f 0x5260a484a311cd 0x104a569c9790a3d) (w 0x1b416d4ad586d2 0x1ea44d84ad780d6 0xc0420947a9925e 0x3340fa4ad98942))) (q (q (w 0x2b760ef827095b7 0x1dca56fc1411209 0x84a570c76f05be 0x4b2571c0d901b6) (w 0xebc3b54ae58332 0x2040714ae78e22 0x2ba63da851e81c7 0x2bae37788590e65)) (q (w 0x1dd2074c0e90225 0x72426c4aed875e 0x1864318849511ce 0x17ae2f580c88393) (w 0x229a577c2c30a6d 0x1a4a10fc417043e 0x25c4bd4693857a 0xaf426a8a3a95e3))))) (q (q (q (q (w 0x1e1c455874089ab 0x2bce4fd87509477 0x261257ac1010a79 0x9fc50e49858012) (w 0xa6257bc50b0a1e 0x187257cc7c3036a 0xeac3a4461d83fe 0x1842654afb8e8e)) (q (w 0xd2c5684afd80c6 0xc0618088b895a3 0x1caa45cc06314a5 0x1e14529c73f1156) (w 0x27ec14e88b695ff 0x89a45bc1ff04fe 0x1d9a11ec08f047a 0x8a2580c75f0936))) (q (q (w 0x96c04e4b03915e 0x2594166409d8106 0x253c3ab4b05820a 0x227c30988b0929f) (w 0x1f263e488b08c27 0x6ee0dc81bb042d 0x1e4a583c0090015 0x29da584ca650912)) (q (w 0x12443cf4a7780c6 0xe244c54b0b8f2e 0x2c3607d835a9317 0x227a02bc45300ad) (w 0x9742824b0f88a6 0x2c4e12785049623 0x2c560ff89471155 0x22060ff82391101)))) (q (q (q (w 0x66e53c819b0899 0x140253cc85f0b99 0x124c3d64b178a9a 0x1ac03682dc9633) (w 0xf60e1803c9637 0xcd24eac0f713a9 0x13ec38543358682 0x1c2e1308aba8683)) (q (w 0x273a55dc4111611 0x148455749cf80da 0x1976037865c955f 0x18121b3c9cd06cd) (w 0x77c227896506ae 0x4244138421141a 0x151c29a83e30a6e 0x134455d4605897a))) (q (q (w 0xd662a68358941b 0x163a3f5c2450fd5 0x25640ae458f8c42 0x243004abb8012) (w 0x2c2623087988c03 0xdba58ec14112e9 0x1d0a1b7c3f903fe 0x121c3674a7594ea)) (q (w 0x14a4292829b163f 0x2c8e2198b109643 0xb6a0f6c1ed09b1 0xb0429c4b258ad6) (w 0x100e17f8402964f 0x1b7a471c8e30339 0x20ce505896d1066 0x157255bcab70f2d)))))) (q (q (q (q (q (w 0xfa43304b298406 0x9401382309657 0x22464568890965b 0x22b63f188271005) (w 0x2cbe38f80590e65 0x14a257fcaff0ea1 0x1cd2551cab51546 0x1d74580872100b2)) (q (w 0x2ad656e82748e43 0x5fa56ec42f1621 0x15f20acc1f702b2 0x7de34686c30de2) (w 0x15f602280430909 0x2c063a28a750e75 0x1c5242cca6510b1 0x1daa598c71105be))) (q (q (w 0x10dc2804ae195c2 0x11645544b33931e 0x26be4d78276966b 0x21ea479c8f30a51) (w 0xfc259bc14b0922 0x15c3c84b398722 0x2cee3cf87970e5e 0x1caa59ec4010881)) (q (w 0x1c6259fc2df00b2 0x96c3ed4b319662 0xfe423086129683 0x17bc31289290016) (w 0xb0415f89b71066 0x106c1c2841c9067 0xe041be84189687 0x10745088418968b)))) (q (q (q (w 0x9c014841c968f 0x10fc5638526804f 0x122c22983fb158f 0x209c3e8841a9693) (w 0xdf444b47d1968e 0x122c563437d8702 0xaa459d482787f6 0x1d84245875e958f)) (q (w 0x1e7c5638742968f 0x6442398448958f 0x1e6444f873088e7 0x7740f0841a9697) (w 0x238e4718276969b 0x2d3e1c183870831 0x225a8c2a90e85 0x96c3264b5390ce))) (q (q (w 0x2d5e219850096ab 0x1cda5acc943089d 0xeb43b04b5b875a 0x2d7e1d6875e96bb) (w 0x1c443b583ad0eb9 0xa2c0d9827496c3 0x151c2804b6394b6 0x1e3c22c879a96cb)) (q (w 0x1e003851c96cf 0x240c989b704dd 0x7e409e81808327 0x26de57e8af48303) (w 0x1e2257ac24d045d 0xf451e4afd9062 0x2da6015830a947b 0x21aa0aec2c302b9))))) (q (q (q (q (w 0xa142b7486b82b6 0x12544734b6b8af6 0x2dbe0ab8b4296db 0x2bd25b8c18b0885) (w 0x115c26c4af58132 0x6cc0ce41f183e2 0x115e09581648367 0x1972577c4bb15dd)) (q (w 0x16243fe86190602 0x322180c6430c92 0x190a3f6c4130fda 0x1bfa54ec4fd153a) (w 0x24301465d8cba 0x2dce1c486fe8c07 0x31e07380c71271 0x107a073c2390e2d))) (q (q (w 0x70402442398282 0x24e610989e1010a 0x1dd2159c54d0565 0x28fc05849e1875a) (w 0xfda51fc08504b6 0x1dd25bac51906ba 0x1f043c74b7795c2 0x2b123e0c7950f0e)) (q (w 0x7ae16b82d903d6 0x25e4562c2f30745 0x2de64c080830a2e 0x1462203c4070b99) (w 0xf2a45ac51b116a 0x1ce25bdc51d08ee 0x11643bc4b7d8552 0x1ac43cf4b7f8efe)))) (q (q (q (w 0x221c52f82288d63 0x1b36366874294bf 0x1c2e48f870b14e5 0x9d4137810100cd) (w 0x27a64f48742923f 0xa0a539c4510a19 0x291c4b642838a96 0x121c367866a8a97)) (q (w 0x14943528aad0536 0x51c187466b8a52 0x1e415282010452 0x37408d40798ade) (w 0x1b4a0a3c3ef07ea 0xa6c58e40418082 0x23c61e288f08da7 0x26fc1cb84250651))) (q (q (w 0x291e00480290046 0x24014802312dd 0x174258ec927137e 0x9345b186df1156) (w 0x13f400486410f72 0x275411a89290092 0x2b421882f30232 0x25b41cf89bf0156)) (q (w 0x17462f780090046 0x17442ff83af0c75 0x27561cb83248ba3 0xa401185d1137e) (w 0x291c58e89270012 0xe5433745d1924e 0x155c3da86088cdf 0x190c301881d141e)))))))) (q (q (q (q (q (q (q (w 0x2b411a84fd1396 0x282c174839b073e 0x2c014802312da 0x70c30445578012) (w 0x2aa301c3c9078e 0x155c192808307d6 0x8c01489bf12da 0x174431d83af0bfe)) (q (w 0x2aa192c9270012 0x2132055c0810232 0x198c40c84fd046a 0x181c1eb867d0a4a) (w 0x17fc0ec80ab064a 0x8c4b6863b075e 0x242e8800b124e 0x766216896e8157))) (q (q (w 0x181a192c7db0155 0x10cc49483251516 0x2ac32685ef0a0a 0xc943f18638864b) (w 0x24055896d1416 0xe8c0548358864b 0xf9c1e383f3063e 0x2ac26883250a02)) (q (w 0x19bc4bc83c88153 0x2401480230152 0xc7e12d80aa8153 0x18c432e43eb864a) (w 0x10ce2df85c30ffa 0x124c29b829b0452 0x52c0478613090e 0xc3400688ad0dbe)))) (q (q (q (w 0xfe45ab8929046a 0x26144b6863b0bde 0x2ac00486eb151e 0x2a431284d1064a) (w 0x269a006c3eb0bfe 0x13fc58b8547004e 0x2ac0048325001a 0xc7c2ff400d89a2)) (q (w 0x34300863b075a 0x2a612d85fe804f 0x24011896d1099 0x9c1d6831f8bfe) (w 0x3631d800d0c02 0x8c1d681d90c01 0x24055863b0052 0xc7c004c00d160e))) (q (q (w 0x8e1e3803e801b 0x2ac00680090151 0x22d43e28b7a8013 0xa3c14889e6801b) (w 0x17402d8008804f 0x1b243df402980be 0x35c0db83ca80bb 0x1534147851b0a3a)) (q (w 0x7cc121816e80bf 0x2ae03282ce8153 0x22e429b83870a71 0x14741e6891281af) (w 0xa46162800883b3 0xc7e1eb89ad0cd5 0xc9600483e31431 0xfae29281d70a51))))) (q (q (q (q (w 0xb0c162886b0011 0x59609381648a37 0x80c2ae833301dd 0x22bc34b40ef8402) (w 0x1d240ff87368a3b 0x1cfc538872a8aaf 0x220438845d18f0a 0x1c422f7c74d0e76)) (q (w 0xfec1fc87130c0a 0x18061a386fe8bff 0x11ac4cd84a50a16 0x1eb42b185710c52) (w 0xc1c35e44a58ffa 0x18961d787188c0f 0x2231cc3d70efd 0x1dca25bc4b7096a))) (q (q (w 0x1ff43f7850b1486 0x21e231dc6430c82 0x190440e87ef0d5a 0x122c3ca466b8c86) (w 0x106c5a184cc8cdf 0x28c19c8008899b 0x120219cc4c1088e 0xfbc4e9851906ba)) (q (w 0x114c2c444c18796 0x1c6c24587128a33 0x1ab607c83f08cfb 0x1dba36fc3411405) (w 0x28c2435c715075e 0x66413a48798a92 0x193c09d8298915b 0x1d5a457ca5d0426)))) (q (q (q (w 0x1e2c3a287311156 0x2aac5908b2c9157 0xafc00448b58aa2 0x12444de49138582) (w 0x24a612e86c8924f 0x9d41378101059d 0x1d9416f875c92db 0x194166475d8ec2)) (q (w 0x96c426496f80c6 0xc5c0a088a2909b 0x13841df841b06ce 0x1a6c4388487091a) (w 0x261622a81f3113e 0x20ae404882b1319 0xcea4d3c1090011 0x26fe224844f06ae))) (q (q (w 0x280e22483810899 0x221e0ff8947110d 0xbb62ac82ed0ae1 0x1bfa055c0630155) (w 0x13445a5873106da 0xfe41ff81528ab3 0x124c56a84d6928f 0x256e4ad850a89af)) (q (w 0x3e607d80f90465 0x22505c54d1205 0xfba257c4af0962 0x139c27283f701fa) (w 0xe0c08380088963 0xf8c1f280088707 0x1fc126821289cb 0x76401e82b280ff)))))) (q (q (q (q (q (w 0x121c3e14a1993a6 0x291e1eb86b49463 0x1ca2538c2df0e4d 0x3745174a8b88b2) (w 0x18ba06ec35b008a 0x34c013488f911e 0x9e147868304ea 0x1a0e3b583d70eed)) (q (w 0x5e211cc2f70471 0x1d2a0bcc88509ca 0x2bbc14848858546 0x1f0a0bcc7cd02f2) (w 0xf1c14141b5836a 0x1f361d687488507 0x1c1a517c29d110d 0xd62547c737075a))) (q (q (w 0xc2449b43598506 0x3ce19880f2926f 0x2b5626184c50011 0x3761ad80dd0235) (w 0x3721adcb310e35 0x15344c740dd961a 0x5a60f18168931f 0x2b4a3d2c2590f49)) (q (w 0x1b22583c0450596 0x2494207425384a6 0x1f4608487d08d93 0x270419c89b30d91) (w 0xe8c319827905d2 0x22bc1f6812f1302 0x28fc4618a5d0132 0x96c041809d109a)))) (q (q (q (w 0x141c4948b550062 0x15343cb4339908e 0x24d2492c8470672 0x280c22484cf157e) (w 0x1e5a267c0290332 0x31c16c48419082 0x128c2dd85d704ce 0x21ec2df85c10942)) (q (w 0x2bfc0ff82370296 0x1e1437a86c70e7e 0x21ee3a882a30e56 0x22bc1d18323147d) (w 0xf5c51183bd0106 0x1d44589876f04b6 0x21ec3bd88410a0e 0x1d4413f8925013e))) (q (q (w 0x2d043cc487b9082 0x20c52e487b90f6 0x8c43458127115f 0x21d4096493584aa) (w 0xfa43c68199099e 0x1e1433186610c1e 0x8ac58f88e6899f 0x18dc3c284cf0282)) (q (w 0x19841f4878d0cc6 0x1e641eb88b50016 0x1dec42389351682 0x210443d876f04aa) (w 0x2bc4417422b924a 0x80c2e086370452 0x1a5c18286630402 0x1dec57084cf87f2))))) (q (q (q (q (w 0x1bd434880590946 0x1e1439f814b046e 0x141c3cc872b124a 0x2d0411583991082) (w 0x2704223422b9646 0x24fc33148419286 0xa6c44c8697010e 0xf5c00586f302aa)) (q (w 0x1e143bd876f05f6 0x2ccc2a387990ec2 0x2494500843704aa 0xc404e400b8456) (w 0x20c3d28028813b 0x1e9651f80488de7 0x8ac00586f30139 0x8ae12e87da8017))) (q (q (w 0xd0e1dd8343066d 0xeee00484bf10b9 0x1392275c3d709d5 0x151c29c8537098a) (w 0x1d24421872290bb 0x102421c7730ed6 0x210c39b404183e6 0xb1419248438ede)) (q (w 0x2c9c00442c5942e 0x21d65a8879e864b 0x21ee3928b370eed 0x22b244cc00b0e29) (w 0xb6a068c0db01a2 0x12f422348b59316 0x24d61e38aca924b 0x26da49dc1ff1275)))) (q (q (q (w 0xfe4309493f8206 0x135e1fc84d68c27 0x1c824c5c5211585 0x90c0f547218a42) (w 0x26de0b0802883d7 0x14e2561c53f0a6d 0xb1450b8acb89ca 0xaac2934ae18a86)) (q (w 0xab41f04af18932 0x2a5e4cd8a9687c3 0x7621d8c3b10e11 0xfc1e683cb036a) (w 0x10c4439403f895a 0xf3613c83c8836b 0x253a586c54716ad 0x263c3aa4add95ba))) (q (q (w 0x8ae3a6822b15ba 0x1cca158c2b113a5 0x114c38f8613049e 0x2cba4c7c74f0912) (w 0xd643a68a0b0456 0x1d5c3a687510922 0x8ae3a6894f0eaa 0x1c2c35282371605)) (q (w 0x1d34399814b0eae 0x253e2a888228d4b 0xe9c35249d38456 0x52c31b882f074a) (w 0x1d2a1d2c74d0e66 0x1d243ab870b0d2e 0x27438443a793a6 0xe9a352c747075a))))))) (q (q (q (q (q (q (w 0x274c3a483a50cc6 0x8ac2a888df0e3e 0xac615881d88457 0x297a1d2cb410455) (w 0x2174249829b0866 0x28744c7830d0c26 0x2d9433d8751086e 0xd643aa87db046a)) (q (w 0x1ccc0a5822b074a 0x1d1a1d3c74d0e3e 0xe9a1d9c3b3075a 0xecc11585471046) (w 0xe94384822b0e92 0x8ae11585470dca 0x201a1d2c2c510b9 0x1f3438443a787be))) (q (q (w 0x14043a38429013a 0x1a921d9c22b0dd6 0xf7e3a4822b13b2 0xc34029831f0e95) (w 0x19ec370874907be 0x15343aa89a50ea2 0x1c7c1d985470eae 0xddc3f143b393b2)) (q (w 0x93c4db8377845a 0x145c09d80e087bf 0xa41ce8213042a 0xe761ef822a81c3) (w 0xdde127816106ed 0x240c04180e10745 0x292a070c24f073a 0x6fc51f80490a9a)))) (q (q (q (w 0x240c45789810062 0xe76127864d1252 0x6fc4ec8377027d 0xe7412782150426) (w 0x386070839f0456 0xa9c09fc10f05b5 0x10ce5aa809c86ef 0x38611580e10765)) (q (w 0x11ba115c54d0dd5 0x284c11643b387ba 0x8e2a7802288df 0xdc641b84a106e1) (w 0x30a0fcc1f909e9 0xe4c27640ff81fe 0x139429d44f5884a 0x1f3622c87128d4b))) (q (q (w 0x1f6e39782430e31 0x1f6c54582430f99 0x201e2a888468fb7 0x154448148379366) (w 0x91441b8b6691bf 0x2d9a41bca8b0fb6 0x20dc3978245100e 0x1d7a3edc7db1366)) (q (w 0x11643b6483788b2 0x1bc454b8782931f 0xe8a4e9c45908da 0xeac4c74a5f9472) (w 0x101e100840695bb 0xca2581c4590f05 0x225401243938726 0x9244ac68f084a))))) (q (q (q (q (w 0x2d9a58ec09916a6 0x1f3458fc3af134a 0x109444a8307163a 0x22564c785070d1e) (w 0x1f344c78507163d 0x26dc1184b1d8d1e 0x20dc58e824d112a 0x2c76126864e912b)) (q (w 0x141c5b383ab1129 0x1a3a44ac68f134a 0x22544c74b1f934a 0x2c9e3ed84fc912b) (w 0x141c4c7869716fd 0x1b345248895166a 0x322524c8950a0e 0x14d2596c23b13d6))) (q (q (w 0x2cbe2a488a109ca 0xb64074808f131d 0x1ee453385090dd2 0x13f432186410ffa) (w 0x2b5c0d585710b26 0x2ac411d885b08d6 0x3a63478b2d165e 0x1b340748a450bad)) (q (w 0x292435884b3112a 0x2ac414e868f0a0e 0x292435884b3165e 0x141c44a86cd0d1e) (w 0x3a458f8b6681d3 0x6ae58180e98a0e 0x274a2c9ca3913a1 0x217c0d58acd10b6)))) (q (q (q (w 0x211c3e6485b81d2 0x263c3478551075a 0x25fe126897e912b 0x141c44a8add16cd) (w 0x105c0ea8412912b 0x2b652080ac83ab 0x91c3e6802b0106 0x141c27e82350fb6)) (q (w 0x216a4e9c895106e 0xdc45bf83b31352 0x19043fe86190fde 0x141c4e986430c92) (w 0x216e0d580e910be 0x7e44d4c4e50b25 0x11441cb854910e6 0x10c4283885b0d62))) (q (q (w 0x7e63478895106e 0x121c0b781e909e1 0x4bc36688b10296 0x22ec13c821712fe) (w 0x2a2c0d5885f08a2 0x192430c85690fb6 0xe5c07481f9164e 0x1a3c2a48895106e)) (q (w 0x20c283885b0d62 0x12ec412853682df 0x5bc1de83ef09ca 0x225441b839708a2) (w 0x216c358868f0a92 0x263a0b7c7cd0a0e 0x20da0b7c16f075e 0x2d9c34788951036)))))) (q (q (q (q (q (w 0x15440d5c50702de 0x141c0b78b670d1e 0x7e61d6873482df 0x1f842168b5b0e69) (w 0x264a347c8070e0e 0x185433086b90da6 0x23244de46b187d2 0x2b2a366c89f0d73)) (q (w 0x151456542938526 0x52c51745458a8e 0x1f3653d87348da7 0x132a3e3c1ff0f8d) (w 0x374260822b08ee 0xa0c5a084e50a6a 0x151c41180d70566 0xfec5af40d780be))) (q (q (w 0x14d415f84e48457 0xd643b942b38a6e 0x132e1d687108983 0x7cc38e87c70e09) (w 0x17042b58aff05ae 0x1c4613f86570cb6 0x1e143e3c3f90da5 0x1c4441d873f0e56)) (q (w 0x258a388c5071086 0x2a1c53f885d053a 0x1c4607087110536 0x186452883590f21) (w 0x3840ff89c30b86 0x1c142af87228fb7 0x3840ff87db0fc3 0x8d45a087e0900f)))) (q (q (q (w 0x20de2a3850304b2 0x4bc421c12d0051 0x15a450c87190152 0x20dc0a589c30b86) (w 0x77c0b4829b100e 0x8d4388853509ca 0x96440d84271682 0x7fc4118b650a06)) (q (w 0xfe42a382b301c2 0x22642af876e8153 0x8d440d83f90152 0x3840ff829b0a06) (w 0x29e2054c5470566 0x17bc3c485bf1432 0x3840ff80a90ed6 0x109c5a082350e22))) (q (q (w 0x2d9428182591036 0x2a62a382b31046 0x1c4405483590e85 0x206c2138b41046a) (w 0x208c5b2850304b2 0x1f6a054c5470566 0x1cbc3cb8743053a 0x2a442e8ac30f12)) (q (w 0x38440d84270e22 0x2d944118b410566 0x151c2818259046a 0xa743e387e08153) (w 0x17be07081ff07f2 0xa740ff822b0abd 0x17342ea8a048457 0x8ac2ff87051132))))) (q (q (q (q (w 0x1043b7422b83fe 0x384074822b0e46 0x17bc5b089a50c0a 0x2d042818259046a) (w 0x1062a382b30152 0x2a41ac8a090ec9 0x1042608b410082 0x2a40fc40419682)) (q (w 0x10439b8b410e0e 0x298a020c5471046 0x208c45c40a983ce 0xfe43e440e9942a) (w 0x7e63a187890e5e 0xe940fc88470e21 0x28b424380e101d2 0x2c34375881b0082))) (q (q (w 0x3a62a38503046a 0xb041c88847028d 0x10424380e91066 0x151c375881b145a) (w 0x28b40f380d7161a 0x82c42140d78082 0x14cc2a3850304de 0x35c27281e103ca)) (q (w 0xd640fc40e98082 0x121c5a088230e22 0x35c27284c90976 0x140c11a8b0d0082) (w 0x35e07480e10a8e 0x151434785ef16c1 0x139400483f501f6 0x10dc25d84b909ce)))) (q (q (q (w 0x208c5a080d70082 0x140c12c823516ca 0x37429c40e98a8e 0x269426484c709ca) (w 0x10406b8b4101d2 0x125458c40418a8e 0x3a61d6871281af 0x1e7c3a2888d0e61)) (q (w 0x1c20fcc79903cb 0xc92115c5c50c96 0x6c427742b389ca 0x4bc3f441b1969a) (w 0x125c1ed881e864b 0xf541ec857e874b 0xf6e1d6876e87ab 0x21a2260c16f0d35))) (q (q (w 0x2c2c3c444e78856 0x151612786b08a67 0x1e2a2a3c9e10ecd 0x299424485ef8082) (w 0x1043c945ff884e 0x17fe2138a650bfe 0x17fc302c0410f31 0x18122ffc42714ca)) (q (w 0x10450646b194ca 0x1bac53285ee8dd7 0x28343c545ef8d62 0x102418a86fe8d63) (w 0x195c32c860f0c62 0xc543af46eb87f6 0xcdc05a83b88e0f 0x158c3d685f10ab6)))))))))) (q (q (q (q (q (w 0x1a3436183b303ee 0x7da05ac3fd0de2 0x2d41e083b98766 0x1c1c204840f026a) (w 0x1fbc2dc86ff071a 0x1964328860f0c62 0x1043c9875f0cae 0x43c59240b58f1a)) (q (w 0xf8433e86690486 0x7dc3b682ad1302 0x26c41e083bf04f2 0x126405a850b0a1a) (w 0x1de43c981f3092e 0x26cc3c687910e52 0x260455340b58082 0x1043b3887d04f2))) (q (q (w 0x1043758766871b 0x26cc2458731071a 0x1042ff8429016a 0xf6c44c438d8bde) (w 0xe342f8c76107b7 0x10405a8aa50bfe 0x2d62f784290bfe 0xe363ba809d1219)) (q (w 0x1ac421387670852 0x282c1ac45ff8f32 0x26aa2ffc0b50bfe 0x1042ff46b1811a) (w 0x1dec24587788bff 0x1c4c49d873c8d87 0x198c12d88230b82 0xf5c02f80e10d6a)))) (q (q (q (w 0x1534281876d046a 0x2d62ff80b50d86 0x2d1c05a848b07b5 0x2d62ff8a65084e) (w 0xefc3bc43db962e 0x2fc1bb81f70bff 0xee44954125824a 0x293a1dcc6f10d1a)) (q (w 0x11a41dc468d850e 0x1ff43f785ff0d1a 0x7cc09285d50ba6 0x96439e8aa90e52) (w 0x1e4424b8499049e 0x8d4290867d07b6 0x49605a848b0a0a 0x228c11480a105b5))) (q (q (w 0x196c2d385c10ad6 0x5044d9850b0cae 0xf6c3c884870836 0x49411a85210cfa) (w 0x7cc127873d1552 0x122c28282590e52 0x2112092c0b514ca 0xea2092c125016a)) (q (w 0x17042fe82290472 0x1b0c1eb86970cc6 0x8d444c8487011e 0xe6439f8a650a0a) (w 0x49429080b51626 0x1814092c1250ede 0x1dd411e87448473 0xe6628d87f6847b))))) (q (q (q (q (w 0x195c1bb8b6b0a19 0x2c5c3cf43b98bae 0xf6e0928041016a 0x4943a280b51625) (w 0x215c11e44698082 0x1c6c3fa87310b82 0x122e020850504b6 0x261228dc0410f01)) (q (w 0x16fc2e1881d0ad2 0x146c20d8141047a 0x175c3178657017e 0x7cc11a821b0916) (w 0x96c38d87f50e62 0x1e4c1ed84690a0a 0x121c05a82390bde 0xea211ec1250082))) (q (q (w 0x15c42fe87ad07b2 0xf041df82850772 0x23c22a856d0a1a 0xbb40d1898c8773) (w 0x157419982e70886 0xddc05f83d50f5a 0x17f4310856b0752 0x195c32c865b0b4e)) (q (w 0x106c17b81410772 0x1c0434e86d10832 0x1cc40f9823508aa 0x96c38d808f0fea) (w 0x80c27b87750a0a 0x11a411e851b0402 0x1e4c247848d07b6 0x121c05a82390082)))) (w 0x5ac1250bde 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def yy_delta0 : List (Nat × Nat) := [(2,0x1980960480238088024004),(3,0x10007e837018a0bb),(4,13825851550),(5,0x7c83c0132070),(6,0x8003f41d60bb),(9,0xb304a00ce06201c00bc052024),(10,0x8003fc1dc0cf),(11,0x1f40f207101d80dc020004),(12,0x5f02dc12c027),(17,16980517099),(18,1327255),(19,0x7e82ec1540a4),(20,162),(22,11275534473),(23,13423018121),(24,13423149193),(29,0x33204c0160070020004),(30,15906611389),(31,0x10007f83f41e20eb),(32,2089209),(36,13691617436),(41,0xbf81f40e205702400a4020004),(42,0x32a04e0170078020006),(43,0x7f03881ac07c029),(44,0x7f037019c06e029),(45,1327263),(46,0xf907382e01560a5),(47,16980582587),(51,0xfe07782fc16c09e),(56,25233924137),(57,94569275646117),(58,16107577515),(59,0x17c0b805b82b01500a5),(60,0x136027013007003701780b004a01c00b004000c004),(63,0x5e02dc13a099),(68,991318),(72,0x74039c1900a6),(77,10604445847),(78,0xf906402d8150099),(81,0xec075839c1760af),(84,0x77833817e097),(85,0x7f033c17e0b6),(86,0xb80548264128088),(90,0x7c83c01d406f),(95,0x28007d01c00c003a019),(96,0x13a08d016807c03c01d80a803c01c),(99,0x13805c02100d8060020006),(100,25233924151),(101,0x14001f00e006001d),(104,0xeb05d828c14209d),(107,0x6200e206f0338078020006),(110,0x4001e00de067032017e098),(112,16711630906),(113,0x1b80bc0500274134099),(115,0xf804c01e0072037),(116,0xea04c01a80ae049),(117,0xbf01fc04201f),(118,0x78039c1700b705602a4148088),(119,0x31a15a03581780b604e01f80e806e033017004000c004),(120,0x5f826c07f01c00dc06401f),(121,0xd605b02580b805801e00e004000c004),(122,0x6c40bc03e010007c034016),(124,0x5b829814209f),(127,10470252695),(137,0x1200108078038018),(141,88521290514584),(143,0xb201b004e023),(155,0x12401600a004a022),(159,0x28003e01c00c003e019),(162,0x166037019c052023),(163,0x10006f034013c098),(164,0x16603f819c05e029),(168,0x24c03601700a004e022),(169,0x24c06601700a004e022),(172,0x3c41d00b805b82bc152088),(174,0xff05b82bc146096),(175,17114833137),(177,0xe705f02e016e0af),(178,0xb605702a014e0a5),(179,0xe605702a014e0a2),(180,0xe605f82d81500a7),(183,15704498285),(188,0x10007f83f41e20b7),(192,0x1e20e805c02b4152088),(199,0xbb05682981480a3),(201,0x1fe0ce05e02ec14609e),(205,0xec07583281740a5),(207,91270472294443),(210,0x7e833017a0bb),(211,8523530299),(213,0x8003a80fa06d),(215,0x2fc07f03801a80cc03e0170078020006),(216,0x7883b81d80e807383401560a8),(217,0xea05702ac14a0a2),(218,0x4001fe0f1068032415e0a9),(221,11879686292),(226,0x7d03c81b0078038),(227,12617810077),(228,0x1a903881b00ce02f),(232,0x13a09501a807803b01900b004401a),(233,0x17e0b301fc0ce02f),(234,0x166033818808c02f),(236,0x8003f41d60bc),(242,0x3f81f80b605401f80e203b),(245,0xa0013809803e01e00b005201e00c804000c004),(246,0x17003881b80d802f),(248,0x17003881b80d602d),(250,0xa004c00e003c01c00b0050020),(251,0x7501a809c04c01700b003c01c),(252,0x3f81f80f005b02a00fc03b),(253,97318457409704),(254,0x7802fc1620ac),(259,0x27403e01e00ec034013),(260,0x2100e806c033011004800c004),(263,17114833132),(271,0x6742cc067031011806e017),(274,0x7f035819c0bc026),(277,20871847977),(287,0x3f01f00e605d02d815007c),(288,0xb605402600f2039),(292,12819071131),(297,0x7c839c16e0a9),(305,0xbf02fc0fe06e),(309,0x5e02dc1520a4),(313,0x1be0be05e02ec15409f),(317,0x17903f81f40e205b01d804000c004),(320,0x17c03e81c407602d),(321,16980582641),(324,0x3e013007a03a0160070020004),(328,0xff06702fc16e0ae),(329,0x8003fc1ce0be),(344,17181941995),(345,0x10007f83381760ae),(346,0x17e03f81c406e02f),(347,0x6140fe06f0358078020006),(354,0x10007f83ac17e0b7),(356,0x7f02fc1740b6),(357,0x7803b41d409d),(367,69827377897575),(369,0xd08114086032),(370,0x16a03881b80d604a),(374,0x18902280b004401c009004000c004),(375,59380205125682),(376,0x144026012008a042),(378,13691846853),(384,0xbc81f40f207103701b00d606702b8120070004),(385,0xa2012c090045),(386,0xfe06202d815c07c032),(388,13826064583),(389,0x1d00e60680338192088),(391,0x2600b00500250110070020004),(393,0xff05e02ec16e0aa),(396,0x3b01b80cd065032418e089),(398,0xb201b00ce044),(399,0x5f81ce0b603f81c40b6057),(402,0xb202940ce044),(403,0xe80730324188088),(410,0x14a02d0138096045),(412,0xf9078039c13207d),(416,13423018105),(417,0xad05280d405e02d813808401a),(428,16980582552),(429,0x1fc0fc0780398130018),(432,0x13603f80dc052023),(435,0xb201b00a204e026012005201c),(437,0x12a01d00b0056027),(439,0x7f0338178076037),(440,0x2fc16603f819c0c404f),(442,0x5e02e01520a3),(444,0x28007101f00f007002f),(446,0xe7067832c16e0a3),(449,0x6f831c15c097),(454,0x3f81f20c805b02a00fc049),(455,0x1500288138098048),(457,0x1e20e8067832418c088),(460,0x1fe0e8073832416e0a9),(462,0xf907382e816e099),(466,0xfe079038816c09e038),(467,0x17e03f81c40ae04f),(472,0xba04c01e409203a),(473,0xbf01fc0b601f),(475,0x5b02600f2039),(477,0x1d60e8073832415c09e),(481,14765162565),(484,17114833084),(485,16980353196),(486,17114832957),(488,2072817),(490,0x6300be05b02b80b8020006),(493,0xf907803a80f806f),(495,0x7c839c16e098),(496,0xbf01fc0ae01f),(500,0xd082e00fa06b),(501,0xbf01fc0bc02f),(513,0x166037019c0ae043),(514,0x4d81cc0ba05b02a00ac038),(515,0xd081ac06e023),(537,0xf907382d8150099),(542,0xee074039c1520a3),(555,0xb605702ac1500a7),(567,0xe807382e016e0a6),(569,0xf107703ac1760ad),(572,0xee07583281740a7),(573,0xe705c02dc152096),(574,0x7e03c01da0ea),(575,0xee07582f81760aa),(590,0xf805e02d81500a4),(591,0xff07703781760b7),(594,0x34217003e81bc0d404e01700b005201e00e004000c004),(599,0x7883bc1d609e),(600,0xf107783a41b809f),(603,0x7883bc1ce09e),(608,0x16407501f40d6044),(613,0xe604c01980ae049),(614,0x3f81e00ea074039c15c0a6),(615,0x1fc0ce05b02b80f80700370170098020004),(618,0x4001fe0f106702ec16e09e),(619,0x2e016603881b00ce04f),(626,17114587310),(627,0x39c1920b805b82c0152088),(628,0xff05c02dc15e0a6),(629,0xb603f817c0b603f),(634,0x4001e20ee076039c19e0c9),(636,28253634610),(649,0xbe01f40b802d),(652,0xf207103701ac0a0038),(654,0x13703f816c0ae03e),(661,0xfe06e033817807c026),(662,0xfe06e031017807c032),(663,0x26007001e80c405c028),(665,0x1fc0fc07803980f806f),(672,0x28007903880f8078029),(674,0x1f20b703f81f40d6067),(675,0x7f03200fc019),(677,0x3c41ce0c9057029813c097),(682,0x30a042011004800c004),(683,0x5d02d80ac033),(684,0x5c01fc0a803f01c40d804f),(685,0x189031804800c004),(686,0x31a042011004800c004),(687,0x1880ae03e01c00dc064019),(688,0x32204c0160070020004),(689,0x33204e0170078020006),(690,0xfa07103701b00b8050),(691,0x7d03701ac07802a),(692,3481897),(693,3547457),(694,0x17c03e81c40d605c),(695,0x30804c0160070020004),(696,0x31204c0160070020004),(697,0x31804c0160070020004),(698,0x32204e0170078020006),(699,0x32a04c0160070020004),(700,0x6b40bc03e010007c034016),(701,0x30a04e0170078020006),(702,0x7e03c01da09d),(703,0x31804e0170078020006),(704,0x32803a01b00cc044012),(705,0x31a03a01b00cc044012),(706,0xbf01fc0a204f),(707,3449113),(708,0xf207103701b00a0038),(709,3219739),(710,0x30a03a01b00cc044012),(711,24361320498),(713,0x10007883781920ac),(716,3252517),(719,3252519),(720,3350823),(723,3449129),(724,0xbe01f40b803b),(725,3186987),(726,0x7e82b4146094),(730,3514711),(731,0xff07382e016e0af),(732,3383643),(733,3416379),(734,0x7f03c01cc0ba05b02a00fc03c),(736,3449143),(738,3547447),(739,3383611),(740,3416411),(742,27985199154),(743,0x7e83b01b80bb),(744,0x78039816c0a803c81c00dc038),(749,0x17f01f00f0070020),(750,3219787),(751,0x4d80ae03e01c00dc04c019),(752,0x10006e0340138098),(753,3252549),(754,3318085),(756,0x2000ed06e0334138098),(757,0x7d03c8170076037),(758,3187019),(760,0x7c83c0190070),(764,0xb2031414a062),(766,3449175),(768,0x2e0071036017409a029),(769,17114833069),(771,0xf1077039c19e0c9),(772,0x7f83f41d80dc),(774,0x790360188070024),(775,3449189),(776,3481957),(777,0xe206e036019c06e029),(779,0x1a5037019c0c4026),(780,3481959),(782,0x4d80f206702b813808403b01b804000c004),(783,3416427),(784,3481963),(786,0xfc04c01f00f2057),(792,3481969),(793,0x6e0330190094),(795,3449191),(796,0xfc03f81f00be057),(797,0x2f20fe07e01b00b803e),(798,0x164036019c05a029),(799,0x5f02dc15e0a9),(802,0x17003e81c40dc050),(803,0x28003c01d80dc060029),(806,0x7c839c1920b8),(807,0x5c02a0144094),(809,0xbc81f40e203c),(810,0x1f80f007703ac1980ca),(814,0x17c0b801f40e206c0270120052004),(815,27985240114),(821,0xbc83f81e00ea05d02d80bc044),(822,0x5b02a0130039),(823,0x1f00f003f81e00de06b),(824,0x5f826c07f01c00dc06402f),(826,14966522007),(828,0xfa06c01f00f0070030),(830,0x1fc0ea04c01c40de018),(831,0x5981fc0e605b02a00fc046),(833,0x7301fc0cc05f),(835,0xfc06e82f41740a5),(837,0x1cc0b805b82a0144096),(839,0x7c83c416c036),(841,0x1fe0f107483781760b7),(843,0x17e03f816c0ae03e),(845,0xb201b00d6044),(847,0xb20124086024),(848,0x7382dc152096),(850,0x10007f83b817c0ae),(852,0x2c80fe07501f80fa044),(854,0xde06e034013e097),(856,0xd881780b605701d808003e019),(858,0xbf01fc0bc03b),(860,0x17103f81b80b6057),(862,0xf1077039c1920c6),(864,0x1e20ee07582ec14609c),(865,0xf007501fc0de05a),(866,0x5e828413c098),(868,0x7d0360110078024),(870,0x1fc0e206e036016c0ae029),(871,0xee07582f81760a3),(873,0xce06201d80e006e029),(875,0x7e03781a80cc04e0170078020006),(877,0x166037019c0ae049),(879,16644636824),(881,0x10007f83ac1ce0de),(882,17181909161),(884,0x13601d80e006e016),(886,0x73019809c04c01700b003c01c),(887,0xbf01fc0dc03b),(889,16711491737),(891,0xfa07103701b0076029),(893,12617810073),(895,0x17003881b00a0029),(897,0xee07603ac1760a3),(901,0x7f02e816c03f),(912,0x3a81cc0c805b02a00fe048),(942,0x1f80f007303200fe048),(976,0x7c032016c036),(977,0x5b02a00f2039),(978,0xf906602b0132088),(979,66527030607922),(980,68726389317673),(981,0xee073832418c0a9),(982,0x31004e0170078020006),(983,0x4e02100b804401e009004000c004),(984,0xb202940d8067),(985,0xfc06e82e816e099),(986,0x7e83b41d609c),(987,0xb202940d8062),(988,3383607),(989,3088695),(990,0xf206701f00dc064029),(991,11476992165),(992,0x5981f00f007503980f0026),(993,0xee07582f415409c),(994,0xfd07683ac17a0bb),(997,3088741),(998,0x3420c805b018809003b),(999,0xff07c83c41d60de),(1000,0xe8073837c19c0bf),(1001,0x16a03e81b80d604a),(1002,0x16a03881b80d602a),(1003,0xee07583281760a3),(1004,0x12a01d00c4056022),(1006,0xb201b00ce024),(1007,3383655),(1009,0x7c82dc14c096),(1010,0xb381fc0dc03e),(1011,3088681),(1012,0xb2019c088024),(1013,0x7903881b80d8029),(1014,0xf206e033818808c037),(1015,3383679),(1016,0xbc81fc0bc03e),(1017,0xfe079038819c07c038),(1018,16712007849),(1019,0x7382f816e0a9),(1020,0x74039c14c06f),(1021,0x10007883781920a0),(1022,3416445),(1023,0x4001e20ee074034015c0a8),(1024,0x10007f83c41ce0be),(1025,0x7c82f816e096),(1026,0xce81fc0bc03e),(1028,0x16403e81c40ce024),(1029,0xbf01fc09e03e),(1030,0xfe06f82fc16c0ae),(1031,16711753897),(1032,0x77837c17e0a3),(1033,3088705),(1034,25703686200),(1035,0x7f03c817807c029),(1036,3449209),(1037,0x8003e41e20c9),(1038,3416421),(1039,0x7f03c81b80bc038),(1040,0xb804d80e206c01c00dc06402f),(1041,17181909175),(1042,0x2000f1076034017e0af),(1043,0xfe07103601ac09403e),(1044,0x10007f839c1bc0cf),(1045,0x1f40e206701c00a404c024),(1046,0x16603f81c40ce026),(1047,0xb3019c08c026),(1048,0xb301b80ce046),(1050,23891599365),(1052,23892639749),(1053,0xbe01f40e203b),(1054,0x2cc06e03381880ae049),(1055,0x2cc071035819c0ae049),(1056,0x7703ac1900c5),(1058,16712007833),(1059,17181909145),(1060,3383639),(1061,0xbf01fc0bc037),(1062,0x7c826412c088),(1063,0xfe07d03601780b8037),(1064,16712007737),(1065,0xfe07d03701b00b803e),(1066,27918278712),(1068,0x2fc0f007503980fe037),(1069,0xea03f81f40f206d),(1071,15705358435),(1072,0xb801c40dc011),(1073,0x4001e20e807383401600af),(1074,0x7683a81ba0ac),(1075,0xf1074039c15e0a3),(1077,0x7802600f2070),(1078,0x7f83f41dc0cf),(1079,0x7d03881880b8044),(1080,0xbe01f40d605c),(1082,0xfe07e02d80f803f),(1083,0x17e03f81ac0ce037),(1084,17114734799),(1085,0xe605401fc0e205a01f00e006e032),(1086,0xbe01f40d603c),(1087,0x2cc067031011806e029),(1088,0x13602b80ec06e019),(1089,0x16403e818809a049),(1090,0x5d01fc0b403f),(1091,0xc403e01d80e006e026),(1092,0x7c82f016e0a4),(1093,0x1500288138090045),(1095,0xb881b00c4024),(1096,0x7f035819c08c03e),(1097,59380204978212),(1099,0xee073831816e0a3),(1100,0x7c83c00e0018),(1101,0x17e03f81c40d605e),(1102,0x1e20ec074034016006f),(1103,0x17003881b80d8029),(1104,0x10007f83c41760af),(1105,0x25007101c00a404c008),(1106,0x13601d80e006e026),(1107,27716763698),(1108,0x166037019c06e023),(1109,0x4d81fc0e605d02d815007e),(1110,0xeb05e02ec14609a),(1111,12282265753),(1112,0x2cc06e033818806e029),(1113,0xb381fc0dc05e),(1114,0x5001bc0dc02880f8070030),(1115,0x7d03600ec06e01a),(1116,0x6782fc1740b6),(1117,0x7d03c8170078038),(1118,0x7d03c81b00b8038),(1119,0xbe81fc0dc05e),(1120,0xfe07d03701b00bc05c),(1121,0x5c0280132088),(1122,0xea05d01f40d403d),(1123,0x7d03881b8078030),(1125,0x17f03881b80d8050),(1126,0x7f83bc0c605a),(1127,0x7d03c81c40b8038),(1128,0x74039c0de027),(1129,0x7f83b816e09f),(1130,0xfe06f82fc1740ae),(1131,0xbc05d82dc15409c),(1132,0x17e03f815c06e01f),(1133,0xe705f02dc146096),(1134,0x27407f01e00ec06e01a),(1135,0x7c83c416e099),(1136,0xe705f02e016e0a9),(1137,0x1d40be05d82b814409a),(1138,0xfa07103701b0078030),(1139,0xb301b80ce026),(1140,0xbe02f40fa06c),(1141,0x16a05581c40dc06b),(1142,0xeb05f02f01760a3),(1143,0x17e03f81ac0ce05e),(1144,0x6f03341920a0),(1145,0xfe07d036017807c03c),(1146,0xbe05e02ec14e0a3),(1147,0xb604c02100ec05802200d804000c004),(1148,0xec07582f01760af),(1149,0x17c03e81c40d603c),(1150,0x7883b41d609c),(1151,0x2b405e02d812802e013),(1152,0xff075839c1bc0be),(1153,0x8003e416e099),(1154,0x79037019c070026),(1155,0x5d82a813e097),(1156,0x26c07f01d80e006e016),(1157,0x17003881b80a0029),(1158,0xfe04c01f80ae049),(1159,0x67027010805202700f0048020004),(1160,0x7f032013007e),(1161,0x7f833817e0bb),(1162,0x15009802b80dc050017),(1163,15704285270),(1164,0x25006f01c00bc052024),(1165,0x7c03a80f0063),(1166,0x12801c00a4048011),(1167,0x1fc0ef05e02ec16c0aa),(1168,0x5d02b01560a7),(1169,0x1f00ea07301fc0f006f),(1170,0xff07603ac1ce0ca),(1171,0x2fc07f038819c0b6057),(1172,0x7c839c152099),(1173,0x1740b404c0160070020004),(1174,0xbe01f407602d),(1175,0x16403e819c05a029),(1176,0x7c82f01520a4),(1177,0xea05d01fc0d403f),(1178,0x7e83c41bc0c9),(1179,0x1dc0e7067032016e0af),(1180,0xed06602f01760b8),(1181,0x4d80fe05701d80e006e019),(1182,0xd081f40e203b),(1183,0x1fe0f0075039813e09b),(1184,3121463),(1185,13624737989),(1186,0x25006f01c00bc052008),(1187,0x12603180b8050027),(1188,0x7c82f01520a3),(1189,0x17e03f81c40d603e),(1190,17181941948),(1191,16712081591),(1192,0xbe81b00c4044),(1193,0x1840288138098048),(1194,0x2fc0ea07301fc0e205e),(1195,13624737991),(1196,0xff06702fc16e0a3),(1197,0xfa06c02f01700b604a),(1198,0x17003e81c40a0030),(1199,0x12a03500b8056025),(1200,14832074842),(1202,0x7603ac17e0af),(1203,16643596313),(1204,0xf107583a01ce0a6),(1205,0x17e03f819c0b604f),(1206,0x1fc0bc05d82d815c0aa),(1207,0x7f033c17e0ba),(1208,0x71027013006201e00e004000c004),(1209,0x17807f02a00fc079),(1210,0x7c82f816e0a6),(1211,0xc403b01c00dc064016),(1212,16980213949),(1213,0x6702b811c05c02200f0048020004),(1214,0x7e03b41d409d),(1215,12617965721),(1217,25569280050),(1219,0x17e03f816c0ae037),(1220,0xbc02d8130079),(1221,0x2fc0f007302d80fe05e),(1224,0xf10740324188088),(1226,0x26c07f01c00dc064026),(1227,0x7f83f41bc0be),(1228,0x7f83f41dc0de),(1229,0xd081f40ce04d),(1230,0x16a03f81c40d602a),(1231,0x31a06601700a004e022),(1232,0x1d80eb07302a014e0a2),(1233,13691756731),(1234,16712081639),(1235,0x6f833817e0ae),(1236,0x2000ff078832415c0ac),(1238,0x2fc07f03881ac0b6057),(1239,0xbe05d82a8130097),(1240,25502392365),(1241,0x7e03c01d406d),(1242,16712081577),(1243,15503646887),(1244,0x7e83c41d80dc),(1245,16980517100),(1246,0x17e03f81b80b6057),(1247,0x7703ac19c0aa),(1248,15906439365),(1249,0x13607302e813003e01c00dc064029),(1250,0x19c0bb053029014609e),(1251,0x5c02dc14c098),(1252,10604470421),(1253,0x7903881ac088038),(1254,23891640325),(1255,0x6202fc07f01f00c4042006),(1256,0x10007883781b80c9),(1258,0xf10648318188088),(1259,16711622793),(1260,16711999657),(1261,92919739654292),(1262,0x7683301700a4),(1263,16712081609),(1265,0xec07583281760a3),(1266,0x26c07f02b80dc064019),(1267,0x7e82f81760aa),(1268,0xfc05d02d807a036),(1269,0x17903e80f807001d),(1270,0x17c03e81b00b604d),(1271,0xb201f40d6024),(1272,0x28003e01e00e003e019),(1273,11342741657),(1274,0xbc81fc0bc03b),(1275,0x7f03200fc079),(1276,0x17e03f81c40d603b),(1277,0xbe01f40d803b),(1278,0x6c40fe05e010007c034016),(1279,0x26c07901f00dc04c016),(1280,0x7c83a016e099),(1281,0x7603ac19e0aa),(1282,0x28007d03880ec06e029),(1283,0xff05d82e016e0a6),(1285,0x7e83e416e099),(1287,0xff075839c18c0a6),(1288,0x77833814e09e),(1289,0x1d00e705f82e016e0a6),(1291,0x10007f83ac16e0af),(1292,0x8003f41f20eb),(1293,0x7e02600f8049),(1294,0xf005d01f40da03a),(1295,0x7d03601880b8032),(1296,0x1d40e605b02a00fe056),(1297,0x7f03e81780b803b),(1298,0x7f03e81b00bc03b),(1299,0xfe07d03701ac0bc05c),(1300,0x7e032013007c),(1301,0x7f03e81b80d803b),(1304,0xeb05e82a813806f),(1305,0x7e03200f8079),(1306,0x7d03c81b0076038),(1307,0x19d03f816c0ae03e),(1308,1810604),(1309,0x4d81f00e605b01e0076029),(1310,0x76837415a094),(1311,0x7c8274132088),(1313,0x2fc0fe07e01f00ae03e),(1315,0x17e03f816c0ae03b),(1317,0x7e033417a0ba),(1318,0x1fc0fc07c03c01cc078),(1319,0x17c07803a80fa03c),(1321,0x4d81e00b605401c00ce03b),(1322,0x5d02600f203a),(1323,0x5f01fc0fc07803a817407e),(1324,0x7f02600fc079),(1325,0x6602ec148094),(1326,0x5b8290132094),(1327,13154746516),(1328,0x5b82a4148094),(1332,0xfc05d01fc0f803f),(1333,0x6f82e416e097),(1334,0x6f82f816e0a6),(1335,0xfc05d02d80f803f),(1336,0x1cc0a803f81f40e2028),(1337,0xbe03b40fa03c),(1338,0x1f80f005b01fc0ce036),(1339,0xfe07803bc1cc09f),(1342,0xf805b01e0076033),(1343,0xf005b01c007e03b),(1344,0x28005d01e00e006001d),(1345,0xe605d01fc0cc03f),(1346,0xce05b82b8132097),(1348,0x7f03f01e00e605d02d815007e),(1350,0x3f01e00e605b02a00fe07c),(1351,0x5b0260092036),(1352,0x3f81e00ec075839819c0ca),(1353,0x7303200f2066),(1354,0xfe07c02d80f003f),(1355,0x1a10bf05980fe07d033813805801e00e004000c004),(1356,0x17807c03a815006a),(1357,0xb202940d8044),(1358,0x1e00ea03e81e4078038),(1359,0xeb05f02ec14609a),(1360,0x34206e03601ac0c402a),(1361,0x2fc0ea07302d80fe05e),(1365,0x2fc0f007503980fe05e),(1366,0x2fc0ea05b01fc0d405e),(1367,0x2fc0f007502d80fe05e),(1369,0x7e03a80f8063),(1370,0x5e02ec15e09a),(1371,0x5c01f80f005401f00dc06c),(1372,0x4d81cc0c805d02d8150048),(1373,0x1fe0ce05b828c13c096),(1374,0x5f02dc14c099),(1375,0xce05f82ec16e0a3),(1376,0xfc06401f00ce047),(1378,0x6e0334192094),(1379,0x3f81f80f007502d815007c),(1380,92369178271801),(1381,0x8003fc17c0ae),(1383,0xeb06602ec15609c),(1384,0xb201880ba04d),(1385,0x7e83b01b80cc),(1386,0x7f83bc1d609e),(1387,0xa000f8070011),(1388,0x2cc07f03381880ae04f),(1389,0x14009801c00ba03c01c00b005001d),(1391,0xa703c81b80ce038),(1392,0x7f83f41d60b7),(1393,12349350045),(1394,0xeb05d82981480a3),(1395,0x7302600f2066),(1396,0xfd075837017809c),(1397,0x17e05d02d80fe06e),(1398,0x7f01f80f2019),(1399,0x10007f83c416e0af),(1400,0xbf01fc0e202f),(1401,0x2f80f005d01f40e006c),(1402,0x5f02dc13e099),(1403,0x17c07802e80fa05c),(1404,0x1f80ee07582f417409c),(1405,0x6402e80f203a),(1406,0x2cc0fc07301f00dc046),(1407,0x4d81e00e605d02d8150070),(1408,0x1fc0fc078039816c036),(1410,0x1fc0ec07582fc174097),(1411,0xfd07803a81b809d),(1412,0xfe07801f80fa06d),(1415,0x17003881b80d6029),(1416,0x7c83a0152099),(1417,16712007863),(1418,0x6703100ec06e029),(1419,16980582632),(1421,0xa000f0070011),(1422,0xb70540288132094),(1424,0x2fc0eb05d828c0fe05e),(1425,0x7c8324152099),(1428,0x634084037019808800c004),(1429,0xbf82e00fa06b),(1431,0x7f83c41dc0bb),(1436,0xde06e033c1920a0),(1437,0x3f81f80f007502a00f803e),(1438,0x2d406e03601ac0ce02a),(1439,0x3c015007f03e81b80ce037),(1441,0x74039c19e0a6),(1442,0x74039c19e0cb),(1444,0x7f03881ac09403e),(1445,0x5c01fc0f005401f80dc06c),(1447,0x74039c1be0cf),(1449,0x1e20e8073833814609e),(1450,0x7c839c192099),(1452,0xee075832018a0aa),(1454,0xf006401c00ae019),(1459,0xfc07c03a80f006d),(1460,0x3a01cc0d00670324152099),(1462,0x166038819c05e026),(1463,0xe8073833c1520a3),(1464,0x2d412a03601ac0c404a01d00b8058022),(1465,0x17006881c40d8029),(1466,0x10007e837019a0a0),(1467,0xfe07e03c01cc056),(1468,0x10107e83e4192099),(1470,0x5b01fc0b403f),(1471,0x7e03a80da05a)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready0 : fits4 (runProg 6 (evenMask 217) (yy_s2476097,get4 yy_s2476097 0) yy_prog0).1 yy_delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def yy_bank0 : Store4 := carry4 6 yy_s2476097 yy_delta0
set_option maxRecDepth 65536 in
private def yy_prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22e046808b0f5d 0x4962a6884706b1 0x1d142aa820309f1 0x4c42b7892b0666) (w 0x27bc56887d3049e 0x18b4307861f07d2 0x2d43988b4b0c5e 0xfec380869d0da2)) (q (w 0xa14229850b019e 0x1e7c3cc879311f6 0x185441e4239824a 0x1d9c1f4878b0eea) (w 0x8e4407825913b2 0x1e7c3c983fb016a 0x203c3b34125824a 0x27643ba878b107e))) (q (q (w 0x4943cc86570c6e 0x227c3cc42398f26 0x8e43988453047b 0x18c43c98799016a) (w 0xf9a092c1250cb2 0x2211cc06500c2 0xae613782bb0572 0x247c4b681e30835)) (q (w 0x1ae426f41e384de 0x11341c0833a85cf 0x28c446343778892 0x6640f18279051a) (w 0x7940f980e10052 0x2c5c3cf81251626 0x277c3cc8731084e 0x6643e188ac83cb)))) (q (q (q (w 0x1b3c12483b98052 0x5a409643e98052 0x49401481990d9e 0x118430984871512) (w 0x1e6411b882b025e 0x1e2c41187450296 0x28640f2879f0e62 0x5a6280842d024a)) (q (w 0x90c10a80830e35 0x43414382dd046a 0x17cc2fa857b0ae2 0x156424a8345071e) (w 0x18c42b5823d09c2 0x1a7436886590cb6 0x1e7c230878b0e02 0x436398879903e6))) (q (q (w 0x84427f89d7064d 0xba4086850d04f2 0x20244978409025e 0x1e7c3cc846107f2) (w 0x15442a68731061a 0x4360f2878b02d2 0x196431685590cb9 0x1a740868611103a)) (q (w 0x1e7c2308731061a 0x5a42a887990a9a 0x5a60cc8028821b 0x231c13c82b9123d) (w 0x1cc4014819903e6 0x12fc24384d1024a 0x2c4c04e891083cb 0x4342688437021a))))) (q (q (q (q (w 0x6642428376847b 0xfa401480450086 0x8f40f281250a0e 0xf7a0f2c4d1024a) (w 0x7e45898437073a 0x38408684d10a0e 0x153450c41e583ca 0x4940f2879f03f3)) (q (w 0x1654089412589a2 0x1544411838c83cb 0x4343b381250f32 0x4960d88448821b) (w 0x1dba0d8c4eb16f9 0x8f638a873f1102 0x1a0c1eb82df0efd 0xaac3f242dd96ee))) (q (q (w 0x149a0a4c1490946 0x1220d8c5250362 0x8ba1c6c1bf01be 0x62a0b1c163150a) (w 0xb841728443091e 0x15dc2b985b10aba 0x81445342e187f6 0x9fc45d420587fe)) (q (w 0x11a61de88bc87d3 0x1442245c3c11175 0x1c021a6c34d0696 0x104380449585be) (w 0x14065a787d089d7 0x144636586950f5d 0x976086825d1219 0x143409782791261)))) (q (q (q (w 0x146e30586510816 0x1dd2292c9b50219 0x9763b3850304ba 0x143413c89490051) (w 0x14943cc8461021a 0x20c09789da8ab3 0x151c307871b1012 0x10a43c585590cae)) (q (w 0x1e7c2928799021a 0x4343fa825d0a9a 0x15da086c10d101e 0x143c285828708d6) (w 0xf041df857684bb 0x20c36a425d84ba 0x143e37383af0853 0x9e427e88131635))) (q (q (w 0x4bc287c50f042e 0x13f43248569123a 0x7662a681d88a4b 0x9e415488890db9) (w 0x247428682db025e 0x18d42d387fd0ad6 0x434270862f0c5a 0x7e437e84610082)) (q (w 0x149437c84230dea 0x1496036806b00de 0x222403f805d11ad 0x27ec36a86dd0dc2) (w 0x9e411a8243046e 0x138431687fd0a1a 0x1bc21186f508c2 0x1be202ec52500da)))))) (q (q (q (q (q (w 0x1bf4292805d048a 0x1fe122852480bb 0x1fc292c1f90df1 0x5044b4405d80ba) (w 0x13f4324856902ea 0x174036806900ff 0x151e14186f9048a 0x156643088d102e9)) (q (w 0x13f432486310ad2 0x1740368069048a 0x15622a3c5470dea 0x175c2ec85a70c62) (w 0x156602e806d00d2 0x2472292c5470a49 0xa22a3c4fd0fce 0xa6c370859591da))) (q (q (w 0x2c6c56b827904fe 0x1bd429286fd0ab2 0x156602e8851134a 0x914034805d00fd) (w 0x17603685590df2 0x18c402e895d0de9 0x1b403780710c92 0x156437c85250dfa)) (q (w 0x1fe122850e80bb 0x1bc287c45309b9 0x7dc26880b500da 0xdc02680330096) (w 0x5d2292c035009e 0x9e444486dd0442 0x90c0528b1b15ae 0x161c036806900d6)))) (q (q (q (w 0x18d42b5862f0b4e 0x1744d286f50a4a 0x1be403e80830daa 0x149437a422180fe) (w 0x2c6c2ec8631134a 0x85410b823504f2 0x17403f86f90442 0x114c44784da80ff)) (q (w 0x214421186f5016a 0x1fc097806d00de 0x12c02e81f707f6 0x13c01b804d0066) (w 0x2d42874221806a 0x27bc37e82830dea 0x16942d3881d0c5e 0x7dc036806f123a))) (q (q (w 0xdc02680330096 0x4bc1108035009e 0x151a02ec05d00fe 0x1be403f812f048a) (w 0x294214405d80ba 0x1f8c10a808700fa 0x5040a586dd049e 0x1ac48e8175025e)) (q (w 0x174376806d00d2 0xd40278033006e 0x169c2c3804b009a 0x77415c406f8bae) (w 0x25d4093816700ca 0xaa4275407d9112 0xa6c370807d0dba 0x2c6c56b827904fe))))) (q (q (q (q (w 0x1be02e816b00de 0x8dc36a88df0db9 0x1252037c06f0486 0xdc02e86ed0082) (w 0x13401a804f0066 0x1be03786f50096 0x50436e826312e9 0x18dc1fc882d1162)) (q (w 0x218431587ef0c5e 0x1bf414186f50922 0xdc02e86ed00de 0x13401a804f0066) (w 0x22ba037c4eb0096 0xebc373407d825e 0x50414d8abc80ff 0x15a40ba814b0dba))) (q (q (w 0x1bc37c84fd0c92 0x174376806d00d2 0xd40278033006e 0x1ac16d804b009a) (w 0x1be427e864b0ad6 0x1b5202ec06d00de 0x1bc37c805d075e 0x1bc37c82450dce)) (q (w 0x1a609c802880bb 0x17436c806b93e6 0x1b403f86d480db 0x228425c82b280db) (w 0x14da037c549165e 0x276437c407f8a86 0x29602e86d900da 0x5d637a82df0df9)))) (q (q (q (w 0x7de03685030df1 0x15342a881750e01 0xdc05286ed0082 0x13401a804f0066) (w 0x7dc03686f90096 0x1b6403686f904b2 0x203c3ae403380ba 0x18e43b94035821a)) (q (w 0x1dec141877c806f 0x18c15c896c8097 0x92c509404d80c2 0x24da027c15b0fee) (w 0x1764b782cd03ce 0x109443181db1001 0x1b61008b2880c3 0x192403580710d4d))) (q (q (w 0xebc351882f0c32 0x432052c01f0042 0x741d483d70082 0x7c417861b0b6a) (w 0x1aec05286cb0042 0x1f0c0cc8af8814b 0x29605286b682eb 0x29435f89a50d8d)) (q (w 0x7de45186a683b7 0x1adc00e80210751 0xf5c35d40219092 0x1adc02086d10042) (w 0x4bc45786aa8043 0x168c4518171046e 0x24a435381f30042 0x6c0ed83ad0d46))))))) (q (q (q (q (q (q (w 0x1adc05286bf003e 0x1acc2138b1282e3 0x76e05286bf02e2 0x203c33681f70d8d) (w 0x7c00d8b55134a 0x29435f81710d66 0x8601081db0b46 0x1afc215815b0839)) (q (w 0xebc3654171814a 0x58a0edc6b70042 0x76c35182511426 0x56c2158171060e) (w 0x1ada052c0a50d7e 0x1acc01086cb0756 0x1f40b940a5814a 0x6c27e86490ad2))) (q (q (w 0x1a8c01086cb003e 0x2943538245075e 0x29635b80210d96 0x58e2e2864b0191) (w 0x1a9c03581db0d45 0x7c00d88a282e3 0x1b2c05286ab0476 0x13f43f381710042)) (q (w 0x1b2c05286ab0476 0x1bc368401b8042 0x27fc37482a90d5e 0x1aac11d801f003a) (w 0x1b1c01086cb014a 0x84365822b0036 0xdfc4df401b82e2 0xdbc3a0401d889e)))) (q (q (q (w 0x7e3ce87530f0e 0x1d4a010c9590459 0x2c543a040a594fa 0x1a920b8c7530e5a) (w 0x5ce2568a17058a 0xfe40b8c1710f0d 0xd541bb41db8f0e 0x1e8c1f441f793c6)) (q (w 0x82600d82088443 0x8ae33186370db5 0x96639382df0e55 0x243a131c1c113b9) (w 0xcc2b742b38066 0xb360198570858b 0xea1aac0330ae5 0xcc2bb403b8066))) (q (q (w 0x10a6019856086df 0x15600d803300a9 0x125600d80330ae9 0x12e600d80330ac5) (w 0x136e019801b0af5 0x13ae00d80330afd 0x143e00d80330f59 0x1572292c01b0aa9)) (q (w 0xcc49545478036 0x156600d855a8aab 0x25ea029c03300a5 0x6c4e7455b8066) (w 0xa2601982888abb 0x9ee019801b04f5 0xada00bc033002d 0x23da15bc01b0066))))) (q (q (q (q (w 0x6ba2b0c01b0066 0x18720d7c0330036 0x25c22b1c0330036 0xc3a2b7c01b0066) (w 0xcc063430f8066 0xcc0f540c78036 0xcc03c41eb8036 0x6c36b40798036)) (q (w 0xcc25245718066 0x6c17644a58036 0x6c07742ed8066 0xcc26740ef8066) (w 0xcc00d8a96899f 0xcc00d80f28ae7 0x6c01980d681e7 0x6c019808a81af))) (q (q (w 0x6c01983d48117 0xcc00d82e087ab 0x1446019851085c3 0x1b2019c03304b9) (w 0x22cc57e401b8036 0x1e2401b85331582 0xf5c16e877a80db 0x13dc30b425d96ee)) (q (w 0x52426745758cc6 0x20d41d6870f0552 0xbec43f8615103a 0x133e1fc814b0cda) (w 0xb122bbc4db0589 0x1174162457b8a4a 0x94345445d88be 0x117e09d813d049a)))) (q (q (q (w 0x142a2bfc66f0f1d 0x33c2aa458782de 0x168a2d2c1ad0b47 0x2d42bf45a78696) (w 0x16d64f3874a8aff 0xa42063c0c705b1 0x58404842918586 0xac05645c38052)) (q (w 0x99a056c08304ae 0x6dc24045c58ac2 0x2a6a2f7c1e30332 0x12fc22745f588a2) (w 0x17fe09c8a60897f 0x211a302c4910d99 0xc8c3d2461796f2 0xc8e12d850505e6))) (q (q (w 0x3ca30dc9af1005 0x54230ec187030a 0x149a0a8c4eb0b3e 0x2df40a5887b0aea) (w 0x1ddc24887250e72 0xb7c4ec87768aeb 0x15442a6877b0efe 0x18ae020810d0dca)) (q (w 0x27231ac4970a1d 0x16439c439d873a 0x18ac392849b0a8a 0x151656885a28937) (w 0xa1430787fd0a16 0x227c463862f0c5a 0x26943bd80b503e6 0x1c94342849b0eee)))))) (q (q (q (q (q (w 0x2dfc3bf810d0c56 0x126e3bc83fb00be 0x9e41468a3111c9 0x9d402689c88c73) (w 0x7cc0b486390426 0x140c2a8877b08c2 0x126c02f877f0e4a 0x8e406e404d8c56)) (q (w 0x9bc27f842700ca 0x15d40b481e312da 0x93c11a810d0ef6 0x134315849b04b6) (w 0x1ddc267875a81bb 0x18ac39289a513be 0x133e3b4810d0e72 0x11840f981690c71))) (q (q (w 0x1c94267877b01ba 0x18ac24d805f0efe 0x136026824f04b6 0x37623081f30cf1) (w 0x37412180830e1d 0x1c9410a894f0ef6 0x1dfc02688850c56 0x1bda10ac24f021a)) (q (w 0x1214230844b016a 0x1dfc31587250ef6 0x1f8c19d80a9129e 0x8543df81bf00e6) (w 0x9e4070862b1496 0x2c3a054c04d12de 0x18c450c877907b6 0x1c3c12182d70bb2)))) (q (q (q (w 0xa0c2a68a0b03e6 0x1c9427d85070096 0x13408688850c56 0x25d40df80728507) (w 0x18ac14180a9042a 0x211c26740a984f2 0x1dfc06e877b0aa2 0x134086888504f2)) (q (w 0x1c940548739046e 0x7e43bc40a98c56 0x2214054804b00ae 0x434315872509f6) (w 0x9fc06e404b809a 0x2d541ce40a98efe 0x7643bf82df0eee 0x1c9444280570ef2))) (q (q (w 0x12c026810d0c56 0x1de40ec80a883f3 0x1c94442824300ae 0x134070810d0c56) (w 0x12e0fc870f0096 0x1544423894f099d 0x104025c04b0ef6 0x12cc03087fe809b)) (q (w 0x6e40bf40a9884a 0xc1c1c9417d82fa 0x6e61b785b282ff 0x76627e87cb081d) (w 0xebc38941f9825e 0xa0e33584fc842b 0x13f41eb89f50e11 0x34c387871b115a))))) (q (q (q (q (w 0xebc1e487b50102 0x19f41eb881e8103 0xebc435870f0e36 0x22401480810106) (w 0x2061e4894d0a9e 0xdbe3c989cb0f31 0x20604083c70a3d 0xfbc07e80830d89)) (q (w 0x70c0248b7506ba 0x37e28a83c701be 0x27ea1c9c2910a71 0x35407f43db9306) (w 0x126e15e86ce8897 0x26f222bc1dd08ad 0x10b454644cf8fde 0x2114020879f013a))) (q (q (w 0x280c59d44ff8866 0xe8c14d8abf1382 0x1efc07f83ed04ee 0x213451f88c30c9e) (w 0xc41ce8083115e 0x280402084270846 0xfb627f890304aa 0xea4560832314bd)) (q (w 0xa6c52186630bfa 0x25d43b98037010e 0x193c09d81270fc6 0x9543cf8083115e) (w 0xfb43c4804109fe 0x2c8c036879e810f 0x24a40208b11085e 0x21e514806d810e)))) (q (q (q (w 0x104043830d0069 0x136c231895284ab 0x25ac1d9889f09be 0x186431b86650c5e) (w 0x5243cb81f30a66 0x27f21f6c79f0f12 0x136c29280b9021e 0xd24045838f0be6)) (q (w 0x181456c84030cd2 0x1dcc16e892705ce 0x1c6434c83ed028a 0x12c1fc853300da) (w 0x1e240a4879703e6 0x95439780410f3e 0x2764025c06d1436 0x17043318a428117))) (q (q (w 0x1b438c80e11102 0x95602088750e86 0x201413c85d305ad 0x9540b4803703c6) (w 0x1cbc12187730f3e 0x10443a806d0e32 0x9561d68764806f 0x1c645638037084e)) (q (w 0x1043b9804b00da 0x22c397879703e6 0x93c3268254806f 0x12c0368719006e) (w 0x12542cb40378ee6 0x21c4ef80368097 0x12e0258112806f 0x143a036c15515c9)))))))) (q (q (q (q (q (q (q (w 0xda043c3b307d6 0xdc2a6884706b2 0x956199801a8117 0xb7605a88bf0b0d) (w 0x2ba173c8ef0e25 0x37204cc1170132 0x1cdc391827f046e 0xc265a28308815f)) (q (w 0xd261d9896b09b5 0x104086825d1555 0xe3e5908aa286b3 0x143426d82850589) (w 0x18021f5c4d306da 0xa1c54043ed88ce 0x13f43dd89fe8847 0x1df2217c2450296))) (q (q (w 0x716230804d038a 0x10b430b80411601 0x21143798433013a 0x26d42838b00813b) (w 0x10b64ec808b0082 0x1cdc029831f0099 0x10b438e8677061a 0x22c02087450e7e)) (q (w 0x1cd404e8a8e863f 0x29d204ec9a5063e 0x27439d85070d1e 0x1043a2409d8116) (w 0x5a4224409d813a 0x1ab2216c4ab063f 0xe045084107820e 0x1256226844914ee)))) (q (q (q (w 0xa041f684230aa9 0x192c3fe86310ad6 0x22ec27e86430c92 0x1df434281f3048a) (w 0x1c3a140c27f009a 0x13f412384d380d6 0x1df449e864309bf 0x137c3be44ff809a)) (q (w 0x112c13744df809a 0x13dc2a288ce8a67 0x190c40e81ad0d0a 0x14e6026877d09fa) (w 0x88c1f6811f02a5 0x18a415382cd0b42 0x208425485710c46 0x5ac24e43ed88c2))) (q (q (w 0x2b44254c30f025e 0xfb427b82010816 0x190c40e821b08c2 0x19043dc86490c62) (w 0x194c142828704f2 0x8ec467823b0192 0x110c090818a87db 0xb142d585ed066a)) (q (w 0x1a6c1fd848f0696 0x62e230856d13de 0xcd608f82010445 0x3c4252899f09d5) (w 0x102a221c23b0446 0x110c27b85398a72 0xfb45788b7d066a 0x194c14382850316))))) (q (q (q (q (w 0x5c11d821b08c2 0x187c3fe881d0d0a 0x1fbc32486310c86 0x1df406486410f72) (w 0x14e4286418b809a 0x207411d846109ee 0x1df406486430ffa 0xdb40c543ed809a)) (q (w 0x18c4230889f0dfe 0x1343be80c90c92 0x13641f584e08887 0x54c11182d1054e) (w 0x167425487dd0886 0x208440e821b059a 0x18c432087b907da 0x8ec46780cf0c92))) (q (q (w 0x1184286828504f2 0x1df406486430ffa 0xcea0a9c685009a 0x1de40c5865506ca) (w 0xfe41fd88cd0b12 0x54c19f8ad1068e 0x118428384d1119e 0x324321881d0476)) (q (w 0xcfe026877d0f02 0x65e23f819709c9 0x62e0c58497067d 0x62c1b2c11d0051) (w 0x12f40cb89008317 0x1e0443e8779032f 0xcd44ca829b05a2 0x207411d811f0402)))) (q (q (q (w 0x19043dc86430ffa 0xcd6026877d0192 0x8ec467834702a5 0x62c26c83350c8a) (w 0x1ddc06486490c62 0x118434280170e96 0xcfa0a9c04d0efa 0x1c920c5c15305be)) (q (w 0x1df4324807109be 0xd142704335809a 0x71414382d1059a 0x4cc11182a701ae) (w 0xc743ee88a90f72 0x18640a682010c82 0x62c27e86110c62 0x1a14230833502a6))) (q (q (w 0x35e026877d0476 0x15ca099c3ab0eb5 0x1c920c5c3f906e2 0x91412381c589a6) (w 0x1c92168c04d0efa 0x13f43be433f8272 0x169443e4347809a 0x1de42c389ef15a2)) (q (w 0x190c3fe881d0d0a 0x1343be82d109fa 0xfb61d5876887d7 0xdda1a3c2d1068d) (w 0x79c4d34443959e 0x1df4168881e83cf 0x11fe24383d3009a 0xda417f87b90ac5)))))) (q (q (q (q (q (w 0x3243f685190c82 0x1a1431f87390476 0x114c3f587250802 0x1da42da804d0efa) (w 0xc0427e43698ef6 0x1dfc16884550756 0x1dec3bb877906d2 0x12ec26481e1098a)) (q (w 0x11fc3c084e50ed2 0x121c026877d0d0a 0x137a0f3c38703ce 0xc063c083d30fe2) (w 0x1e0418088170e49 0xf4c026877d09ca 0x4241f343018536 0x1df21b4c30100ca))) (q (q (w 0x1dda1f6c04d07da 0x6d403087250f7a 0x7fc1f6875b072e 0xb0c15f87390e96) (w 0x1343be83690a62 0x15021b4c3010536 0x13f4325856b079a 0x1dec11d82810efe)) (q (w 0x134a1f6c04d0efa 0x13f432087b91102 0x1df43a5823b0ed2 0xfb43928455809a) (w 0xb0c15f87390e96 0xf9c1b483010536 0x426084830100ca 0x9da15fc0c90e71)))) (q (q (q (w 0xc0615c82c38896 0x1de41b4c6cf0051 0x1ad444d874b07db 0x79c1e986410fde) (w 0xb4427e877b0212 0x1fa225c04d0efa 0x112c3c0810903ce 0x11fe06b877e80ff)) (q (w 0x1fe39c877b00fe 0xa0627f82810e49 0x9344bf81bf00ed 0x1c3c31f808314ba) (w 0x1e04272807f075e 0x424026877d0896 0x5bc4fd40778ed2 0x13f432187fd00ff))) (q (q (w 0x1d2c168804d0efa 0x5e426a81730efe 0x1dc2a483e507c6 0xf8e037874a82f3) (w 0x1343be8179057d 0x1ee445283e2857f 0x1ddc0a582bf0c82 0xe5c0da80610e4a)) (q (w 0x8ec03b854909ca 0x5e439c804d0efa 0x1da4026877d0266 0x4ce099876882f3) (w 0xfb215fc04d0efa 0x1d2c0f3810911de 0xd1c32087ef0d6a 0xf8e1e981790f02))))) (q (q (q (q (w 0xe0c1f2c8db0051 0x1fbc42587390d7a 0x1ddc11c81090c82 0x5e43c082bf07c6) (w 0x1de1e981e700ee 0x1dc1d780710389 0x1c6026877d0ed2 0x1da403bc3af09a5)) (q (w 0x5e6026877d0213 0x147c1f8845116e5 0x150416d82790216 0x1ce411d807116fa) (w 0x7cc026877d078e 0x7144cb8780838b 0x192432586310ad6 0x1c449a877b09fa))) (q (q (w 0x1343be87390476 0xe5c2a480a883cf 0xd2c54d849c8153 0x18ec28685a304f2) (w 0x1ff44d88b7d103a 0x13f434287810c86 0x1df439c823b0efe 0x28403c42bf809a)) (q (w 0x24644a282db0226 0x10a40d781e90b2e 0x1144235845909de 0x27ac4058487057e) (w 0x2df446c85271362 0x1ee42b580a90f02 0xe5c3fe85690fde 0x190c32486410c96)))) (q (q (q (w 0x1dfc06b84fd0ef6 0x1a140bc872503ce 0x1ce411d87690822 0x5ba03cc04d0efa) (w 0xb2415f8451085a 0x1c449a877f0152 0xe8a050c07902f2 0x150c06f8455000e)) (q (w 0x25843bf87810792 0xa2003c41102a6 0x1de43e284750bde 0x1c290894b0592) (w 0x10440a9877f0536 0x1dec27e86410fde 0x1343be87390476 0xb3c07d88f0800f))) (q (q (w 0x1de428f80a3034a 0x18243c082c91296 0x1dfc4b0829b00e2 0x19043f7841102a6) (w 0x1df439c823b09fa 0xf343c040d7809a 0x1c940bcc1c50a82 0x18c42b580d7000e)) (q (w 0x13f43bf86490c96 0xa6c050877b02a6 0x1ce411d841100f2 0x5e2003c04d0efa) (w 0x79c318856b0536 0x13f43bf86490c96 0x10ac3bd872502a6 0x1ce411d8007084a))))))) (q (q (q (q (q (q (w 0x1e208804d0efa 0x1e62a188290725 0x121c44f87f70e49 0x1d2c318849f057a) (w 0x1dfc1408461066a 0x1e6038878100f2 0x197407c833f1389 0xe9c0b083910e96)) (q (w 0xa41f983ef1076 0x19041de87fd0fde 0x13f446786310c86 0x154c1688461066a) (w 0x1da418686850efe 0x1343be877b00e2 0x10ac02740a18a42 0x28c07c83ba809f))) (q (q (w 0xe243a5877907e2 0x242c377845108a6 0x18c403887f9113e 0x13f432087ef0c92) (w 0x1343be877b048a 0x10841838abe81af 0x136424386c306d2 0xa43bd85cf08a2)) (q (w 0x108418d83f082a7 0x1bbc16d84870216 0x35c0a9874b110a 0x18c43f7856b136e) (w 0x7cc32486410c96 0x13c392824509fa 0x1dec03c80a1078e 0x1c038804d0efa)))) (q (q (q (w 0x21f42d3869a80f3 0x1a143bc885b0b0e 0x25a2050c04d0efa 0x26c405080d7936e) (w 0x1e04321881d0ffa 0x1c3be80a909fa 0x1dfc1688425009a 0x1dc03c8071126a)) (q (w 0x1e026877d0ed2 0x4fa03bc2f30885 0xdc40b684a5055a 0x1e04418841703aa) (w 0xcac4ea869305ee 0x1c94016808500ee 0x1a14097826b042e 0x18c432183f9072e))) (q (q (w 0x19043f786490c32 0xb4427e864b0ad6 0x1df403889350efe 0x25fc387843b009a) (w 0xc2c682e280ef 0x1dc20682f10002 0x11ac162803b0bce 0x1d2c2a288bd08a2)) (q (w 0x9e413f8287050a 0x207410d830d0d0a 0xfac16884fd0c86 0x1df4003877707f2) (w 0x13403889350efe 0xc2c082e28077 0x207420682f10002 0xa42918b208007))))) (q (q (q (q (w 0x7d4001816d11ce 0x13ac02a85e30b66 0xdc415688850546 0x108c2a481cb0f02) (w 0x15544e889eb019a 0x22ec236846b077a 0x15ac1f5803b0a1a 0x192c3fe86190fde)) (q (w 0x13f432186490c82 0x1ddc186868507f2 0x1df4268821b000e 0x24d43bf82d1009a) (w 0xc4c3a5400380e2 0x1fca01dc7810502 0x9c442807785a2 0x6dc0e086030f02))) (q (q (w 0x8c2013c04d0efa 0x3e408d8251014e 0x1fac014872502aa 0x120447882f30746) (w 0xb2c24483c7004e 0x1dec038877908fa 0x9e228804d0efa 0x1c9203cc0850bfd)) (q (w 0x124401480790fd6 0x1df43da8ae10f02 0x9da03cc451009a 0xaf456a844501ee) (w 0x1e04140874b093e 0x1dfc24282df11e2 0x9c3bd807100f2 0x1dfc16f803a80f3)))) (q (q (q (w 0x1e423b81c3036e 0x2412013c77b004e 0x121c26183010032 0x1d2c24f82bd0322) (w 0xb4416f87810502 0x66026877d00e2 0x643bf896115a5 0xa8c03b4019808e)) (q (w 0x1d2a01dc04d0efa 0x83c3c0803b0b9e 0x9c00c8a390077 0x54200cc7770ef6) (w 0x1fac48280e5023e 0x1d2c24f848715aa 0x7243c084d70502 0xb7c30886310c32))) (q (q (w 0x1dfc1688461066a 0x1dec10d80710032 0x66026877d0eee 0xea03bc3eb0efd) (w 0x9c00c8077078e 0x1ddc001877b07f2 0x2df43f94003800e 0x1343be87390476)) (q (w 0x22c40848724804f 0x8ec27e86490c32 0xee1fc804d0efa 0x121c038899908fd) (w 0x1ce401387810076 0x6ec51e84f0804f 0x14ec07d81470106 0xee038854907ea)))))) (q (q (q (q (q (w 0xec25681ab1179 0x15244e88593077a 0x1dfc02683970efa 0x1b0201dc071126a) (w 0xb6413f874b01a2 0xe5c01483f10216 0x1de03889350efe 0x28e42d484730e95)) (q (w 0x1de42438077077a 0x1fbc2b588770a4e 0x190c320864b0ffa 0xec3c08b7d068e) (w 0x9c3bd89350efe 0x1ddc00187390476 0x1c4026877d000e 0xe026877d0266))) (q (q (w 0x2b7a003c37d097d 0x3540614027890e 0x23b454f81030077 0x1ed428a81c680e3) (w 0xb340d080c080ef 0xa8c2ae82d30b16 0x28624781ec80f3 0x11244b683810571)) (q (w 0x15ea053c8f9089a 0x1e72060c333065e 0x3843a940d1821a 0x1f6400d85ae8213) (w 0x102c19981210a5a 0x47e1fd88270faa 0x4bc3648a390785 0x22bc04182790516)))) (q (q (q (w 0x4ce23083df12fe 0xa418680531641 0x1b342bf8b13086e 0x1dac53886830d12) (w 0x134400184fb0266 0x4ce230810d05be 0xa4036c13900d9 0x25543f7851a827f)) (q (w 0x94c341813f10be 0x43416f84610266 0x15f451882108267 0x1254093829b0a56) (w 0x5a44e3861b0282 0x4fe127810d0052 0x4fc3c68b2b1555 0x253c005878504ba))) (q (q (w 0x141c099810d049e 0x269419c83de8017 0x268c49c400b8016 0x2e005808a8267) (w 0x4fe09582c311e9 0x9aa005c0410015 0x2b5403341478f6e 0x546539803680cf)) (q (w 0x7dc4f1835107e1 0x149c33087fd02a2 0x19c07d82c1021a 0xa341dc84871022) (w 0x5a445682791346 0x17c14d800b0052 0x3629f800c82a3 0xf60cc803d03ed))))) (q (q (q (q (w 0x2ac3e7800d0af9 0x2c03389bf003a 0x92402283770202 0xfc2006c15104da) (w 0x278a00ec38706f6 0xfc44d1835d06a2 0x30c07b803d00e2 0xa454f88ed01aa)) (q (w 0x2d40d8400d801a 0x10408689a5001a 0x227c3b7403d8016 0x3405a89d90e46) (w 0x19943188067934a 0x10408683d7007a 0x1c645a84dc807b 0x267401985b10fb1))) (q (q (w 0x1c40f986730e52 0x18c430f80b504c2 0x474334856b0cca 0xaa416e83bd0052) (w 0x10cc336850d050a 0x2abc33087fd13b2 0x434005809d007a 0xdc00689a50082)) (q (w 0x9543e940d580be 0x1dbc44c835513ca 0xa1406a878d0d22 0x187c33185c1016a) (w 0x2abc33087fd0a1a 0xf416e83c1077e 0x274020810d001a 0x17c01b89a50016)))) (q (q (q (w 0x2422b827281ab 0x8e42808b4f099a 0x109c286827901aa 0x19843fe89d9006e) (w 0x434005803d155e 0x3402f89a50082 0x30c022863281ab 0x203413881031392)) (q (w 0x23a400580410472 0x2abc33087fd006e 0x2694020810d0016 0x1ca207bc00d00be) (w 0x19b4038889f023e 0x19a42b5861f0866 0x3544e683bd01ee 0x230415486630c1e))) (q (q (w 0x2abc33086650c62 0xdc4d280b5007a 0x98400689d900be 0x2c04e8041021a) (w 0x1c45ae889880e3 0x2abc332863100ce 0x104086800b007a 0x13406a800d134a)) (q (w 0x3402f803702de 0x211c2658720806f 0x15444da810d1036 0x1dac006800b0082) (w 0x146c393403d806e 0x216415487ef00ae 0x274020808b021a 0x1e14229885f0016))))))))) (q (q (q (q (q (q (q (q (w 0x3401b8783007a 0x22c59f810c807b 0xf4005809d0082 0xd2026c00d016a) (w 0x17c1ac8b770456 0x3405a804d0082 0x3a201ac03d006e 0x288417d8891108e)) (q (w 0x277c08687210552 0x2740208551136a 0xf401b800d0016 0x4a40d9400b806a) (w 0x24ec4a0883a801b 0x43405780dd0e0a 0x27412d80e10116 0x104005824f0e16))) (q (q (w 0xd3c0668078806b 0x191c16c83e10d2e 0x175c33189fb15ee 0x16fc2e087fd0b76) (w 0x274385876f047a 0x9fc3488041021a 0x1cac00580e10116 0xd201bc24f04b6)) (q (w 0x384045803704fe 0x37453840358016 0x158201bc27f0546 0x634209826905fa) (w 0x7ac2d8811d0942 0xd3c08780330052 0x27ec57b82d90032 0x15ac529887d149e)))) (q (q (q (w 0x170431b87fd0b76 0xa8c33186610cd2 0xfe4348889904fe 0x1cac3c287a90292) (w 0x193400580e1006e 0x22c020810d006a 0x6412e85288033 0x43401a864d0546)) (q (w 0x38404585070082 0x90c39540198016 0xc8c1d140359132 0x25fc0418687037e) (w 0x90c04e835b115e 0x193401a8a71046e 0x4340058019046a 0x6604585070082))) (q (q (w 0x2c1ce83df0cd9 0x6411a8505086e 0x6600c85f0806b 0xde1eb84611449) (w 0xc01b80dd0e45 0x10408682a304fe 0xd400580e10116 0x1ac1ad40198032)) (q (w 0x2764407875d075a 0x141c020810d0032 0x27645bb40358116 0xd404585070082) (w 0x245420240198032 0x2740ff89c31212 0x7aa01ac00b01c2 0x1d64386888304fe))))) (q (q (q (q (w 0x24b41fc87230d02 0xc34183d707ba 0x175c33186b51016 0x16fc2e0881d0ffa) (w 0x253c12d870b006a 0x26d4281881b046a 0x43400c89a50aa2 0x2c070808b0082)) (q (w 0xfe44c1883a8017 0x110430e843e8033 0xde0058966806b 0x30201ec1ff12ed) (w 0x1d4c3c780bd016e 0x2402020c00b0d2a 0xec13b404d89ca 0x17e483803b84de))) (q (q (w 0x238c0ce804301fd 0x19e15e83e48087 0xec13b806f127d 0x8cc03381670256) (w 0x554014403b857a 0xee15e82330076 0x10e47180430a65 0x2c3cd85670f1d)) (q (w 0xebc2b3871280cf 0x296a038c0890c4a 0x4a407f804501a6 0xaf401d804300be) (w 0x127c243807080f3 0x17c0c1824d0cea 0x281c03c827104f2 0xaf401d8043027e)))) (q (q (q (w 0x121c536849e80e3 0x60c09f807100ce 0x9e401d804300be 0xee15e807904e2) (w 0x127c0ee8a6b140d 0x19415e830103c2 0x57401440438076 0x1f0201dc03b0086)) (q (w 0x2c31b881909fa 0x17e2a481728087 0x5625685490029 0x1d02038c00b0dbd) (w 0x1e600583b701ce 0xea4045c3d30a69 0x17ec30a882f043a 0x1d8c17d83f90b9a))) (q (q (w 0x8ec00580a50ee2 0x1e8204ec00b0f42 0x155c3d340af8016 0x1d1c3e68854816b) (w 0x2d61fc80b50756 0x16ac292895f0d3d 0x44c0d082d4819b 0x2dc0668591058a)) (q (w 0x172c441826504ce 0x25c04a85d50c16 0x229c27c814f029a 0xfe4443803d0b9a) (w 0x1d8c3a9879b04fe 0x2d434a80a50ee2 0x1c404f809d015e 0x1dca04ec00b0006)))))) (q (q (q (q (q (w 0x10ec04e40af8bd6 0x2d62188b68813b 0x27a445d822100f2 0x1c6205bc3970e86) (w 0x1b4c2af872f016a 0x104411d83e907f2 0x104405b81ff072e 0x139447e8824816f)) (q (w 0x15241fb83ef0232 0x1ec410c40cd872e 0x114427e8643103a 0x3640da882504be) (w 0x178407e86c509ca 0xe5c2a483f707de 0xef4066800b00f2 0xfc04e80b701a7))) (q (q (w 0x152414d80151226 0x139205bc4ad00be 0xef439189d1036a 0x1cdc2ab80af0f7a) (w 0xfc04e8397016e 0x152414d80151226 0x272057c4ad00be 0x152401f805f01a6)) (q (w 0xa6c00a8913095a 0x1c7c10f842e816f 0x13b4292843105fe 0x144c228846b058a) (w 0x80410180b70a16 0x19043fe85cd0c32 0x3244f586430c92 0x1d24399823b07f2)))) (q (q (q (w 0xe5c057867b0eaa 0x54489803f013a 0x12b402f85490536 0x220405a8716815f) (w 0xfe42e681710b7e 0x1d0405287710ea6 0xfc04e8397015e 0x17c20880151226)) (q (w 0x2c14d84ad0a92 0x13940ef89be802b 0xef4066409d8dc6 0xcb44ad8ae71526) (w 0x1e244b2844f08a2 0xc00a84ad0f0e 0x22e404e800b03be 0x22c256854900be))) (q (q (w 0x2a4a045c4ad0a92 0x3ec00587870ff6 0x27404584e50012 0x12b42a4805f1172) (w 0xfa00ac06f002a 0x5429b403f8a92 0x562568549007e 0x76a01fc3090831)) (q (w 0x2c21a405f8016 0x27600584388117 0x1c5a057c00b0f0d 0x2c3b840b58016) (w 0x3260058762816f 0x1e52066c00b0f35 0x2c3a040d38016 0x366005878e81ab))))) (q (q (q (q (w 0x1cb2070c00b0d29 0x2c2a940e78016 0x3de005825e81d3 0x2a6207ec00b0939) (w 0x2c11f40ff8016 0x4360058a4c8203 0x28ea089c00b1529 0x2c5b3411f8016)) (q (w 0x4fe005891a8253 0x144200fc00b003d 0x2c052414d8016 0x2e0058922814b) (w 0x139c0be81fd11c1 0x5642a5414f82b6 0xac215847b029e 0x266015809902b6))) (q (q (w 0x181a0a7cae7015d 0x12d427a4151896a 0x566215839882a7 0x3420aec42502fd) (w 0x3c187416792e6 0x4600882ec801f 0x3420b4c3d90d61 0x1744069416d93ee)) (q (w 0x37e06f83c882e3 0x83a0b4c10f02d1 0x7fc07740df81be 0x5ce0b0846e81df) (w 0x221a0bcc42508dd 0x5f606a8109027e 0x1e8c06a823701cd 0x241be802882ff)))) (q (q (q (w 0x114425e892511a6 0x6340ca8028831b 0x63622884bd0892 0x6560c685491365) (w 0x26cc0b781531465 0x54e14884510252 0x6540a988011365 0x150c1494153831a)) (q (w 0x36422980d2831b 0x6360c68152832b 0x63414884c710d9 0x1524352415382a6) (w 0x676147897e831b 0x3613a8ab50019 0x114409489bb0329 0x6fc1c68a5e8253))) (q (q (w 0xca41c2830a832b 0x2bbc1488aca8343 0xe9a0d2c54910f2 0x6ae1c584971196) (w 0x6c604b80950299 0xa20d9c4990c69 0x81c0a641b786ea 0xd4198804104fa)) (q (w 0x11040c3843f01c2 0xd608480d90252 0x1b043eb80450675 0x116088856e8083) (w 0x2ba088c161138d 0x5fa0a6c00b0db6 0x2c3a0c3c07900d6 0x206431880ff0afe))))))) (q (q (q (q (q (q (w 0x198c332844d01a6 0x250c35a835f07a2 0x39c3df810912f2 0x20c0ce897f0746) (w 0x1c41e3806b115e 0x3440c3800307ae 0xd7c10740ff816e 0x6fc4bc83cb0746)) (q (w 0x2d4457808312fe 0x271a0e2c1870486 0x556014806b02aa 0x726073806b00e1) (w 0x61a07fc0ff038a 0x2b120e2c23502aa 0x25fc0df89790796 0x90c05a88af0106))) (q (q (w 0x61c07f81c501ce 0x12409e8ac881ff 0x25fc1098211010a 0x3fc0c3823512f2) (w 0x8440348ac8827b 0x3fc0c3823512fe 0x3fc0aa8ac880d3 0x182a0e2c235030e)) (q (w 0x217c206816d146e 0xa6c107809d0b86 0xd4c1af82f30336 0xe8c001822d05d2) (w 0x1ac09780730112 0xa3c0e288af0106 0x8d41e383d100d2 0x4f402380ff030e)))) (q (q (q (w 0x156c08780f4808f 0x3841d48037000a 0xa034c0b7011e 0x73c059806907ae) (w 0x804114828f04ea 0x279404780a50406 0x35415480b5016e 0x187c3ea806b0306)) (q (w 0x19a407385c10bfa 0x2d2402b86630cc2 0xf44069857f1296 0x36406a80470552) (w 0x3d604183a280d3 0x25e41af835d0bc2 0x83c1e48543160e 0x1a4068815f078e))) (q (q (w 0x3da07fc02300d3 0x4f610b82130272 0x27920afcae9010a 0x4240d380030a3a) (w 0xa40af828f014a 0x3441e380d5016a 0x1a415885430226 0x147c2fa86fa82bf)) (q (w 0x183c2b582d704f2 0x1a5c0f986630cd2 0xc07380b705d2 0x57c041806b0746) (w 0xf1c2a180d10226 0x1a415880ff01a6 0x183c0a34069808e 0x6da07fc66301ce))))) (q (q (q (q (w 0x23ac4f341478496 0x15c316829b0c3e 0x34c0a380e7161e 0xf24068857f01b2) (w 0x1bbc02b80fe828f 0x3640a381090546 0x3442bf80d30252 0x3b207fc13f0792)) (q (w 0x92c205814d025e 0x198c073860f0c6e 0x15fc15186ef00ae 0x34c09480d901a2) (w 0x17a410740ed816e 0xbc07681478a86 0xa5c14a89790192 0x3fc09f828f0212))) (q (q (w 0x1b32017c06907a2 0x55406880e70afe 0x2dc001820d01be 0x25e401782f30746) (w 0x1a41e880d301fe 0x83c076402f8252 0xd7c1e880c90062 0x25e409f83a3158a)) (q (w 0x25fc03581bf0212 0xbc4578083033a 0xcea017c3c700d2 0x121c057844f06fa) (w 0x1efc05b86cd0c0a 0x17fc001807701ce 0xa42288475010a 0x147c57480d301a2)))) (q (q (q (w 0x1a41e3802315c2 0x66a06fc02f0562 0x22bc04183a31286 0x20c56240ed80e2) (w 0x24840b0849481ff 0xa41d1820d138e 0xa3c28a82950046 0xac428b80ff05e6)) (q (w 0x14540768ae112f2 0xac406f828f0a2e 0x1d42011c069005e 0x27041d1402f847a) (w 0x147c03880698106 0x24cc4d6875081bf 0x3b61eb86970d6a 0x1db43b789f90e91))) (q (q (w 0xf1c06f40ed81da 0x8c023808081bf 0xf44240851e8103 0xa41d185ad05e6) (w 0x20606f8081078e 0x166c2f283030769 0x37e2058409026e 0x7e209ec13d0051)) (q (w 0x11c1d1807705d2 0x147c22882b10046 0xf1c0408ae9010a 0x18c08d88f080ef) (w 0x14541b1833d06fe 0xa5c17983950bc2 0x1dd2031c979079e 0x1c6c3a287571102)))))) (q (q (q (q (q (w 0x46e40a86968103 0x46c3a281630101 0x8c02380030112 0x20603b828f0e16) (w 0x25e41e78297028d 0x20604080770237 0x51e3cc86970edd 0x1c6a022c10f0089)) (q (w 0xb620a6c70d0d2e 0x1c6a022c2d7008a 0x57e3868709148e 0x271c0b0812b0929) (w 0xe8c1e88475041a 0x1c417980630052 0x20403b8979079e 0xa0a031c0770236))) (q (q (w 0x176a040c36f07ae 0x16f400e8aeb0216 0x121c49080911522 0x1c2c0408447089a) (w 0x176c076401d813a 0x8b41b7810b0536 0x934093819b0162 0xba44a1801d115e)) (q (w 0xe8c04489b90062 0x1ac00180690052 0xa541478279008e 0x8c03180ff0106) (w 0x7603b8979079e 0x3fc00e8069041d 0x1dc4bc83cf00c6 0x8e4ab87d6803b)))) (q (q (q (w 0x13aa018c29f06f1 0x15640d940478036 0x1a84082805c80c7 0x151c0f2405d8fee) (w 0x1ec2ee834280d3 0xb6203bc55b0a1e 0x6ba03dc2db0a5e 0x44c29340818ce2)) (q (w 0x116c09a840a8123 0x163c22040b187f6 0x42e1d58760820b 0xfba04cc2510131) (w 0x13b427281bd10ca 0x10941cb806109e6 0x46e2a484b3002a 0x143c0d985850c89))) (q (q (w 0xe5c21284ec8257 0xe5c212812482c7 0xc5c1b341258956 0x103c270817702db) (w 0x190c40e81ad03de 0x13f432485690c62 0x2bc41d984da830f 0xe941df8187058a)) (q (w 0x143406786410fde 0x118427e86430ffa 0xb340954187919e 0x3c4040419b8766) (w 0x6c4ca4081855e 0x110421f836b0666 0x89c29188fe833b 0x167c19b89470446))))) (q (q (q (q (w 0x4ac27585dd0ab2 0x136427b83fd01e2 0x6b40d489ef0c1a 0x190c2e4881d08c2) (w 0xad43dc86490c62 0xefc27e86410fde 0xe941df819b119e 0x1fbc15a86490c62)) (q (w 0x1ff428680cf0c82 0x233c23084fd0c86 0x3c62128990819f 0x4ae23383bf1179) (w 0x2dc20cdc01d0ee5 0x69e16280c10b56 0xd2416282870915 0x6a627e86410fde))) (q (q (w 0x11b428681ad0815 0x6be1d88746835b 0xa1c2d98adb1175 0xdc40e9818b00aa) (w 0x6e403d405587f2 0x15407582ad13d6 0x1ff40d6864b0ad6 0x190c4cd83f9103a)) (q (w 0x1fbc324861903a6 0x2a8202ac4fd0c82 0x23bc112866106d6 0x3ae00e875480f7) (w 0x11f20c5c01d0e5d 0x7424241b3803a 0x6e600e8482836f 0x1d920e2c01d0531)))) (q (q (q (w 0x743cf41cb803a 0x75600e8788839f 0x1c620edc01d0f2d 0x7406641dd803a) (w 0x77e00e8742819b 0x3a20f0c01d0f21 0x7434c40e9803a 0x79e00e897c83cb)) (q (w 0x29a20f4c01d1495 0x7452b41eb803a 0x40600e810083db 0x4320f7c01d1365) (w 0x743d9410d803a 0x7de00e8ab683eb 0x2dda0fec01d1565 0x744f44207803a))) (q (q (w 0x83e00e8874841b 0x1a1a108c01d06b5 0x740ba4219803a 0x87600e857c82eb) (w 0xea033c01d00cd 0x74537403b803a 0x11744f682c4803b 0x88634b819a843f)) (q (w 0x4ac2bb41eb83d6 0x42c3b7412b874a 0x88e1d5819a8217 0xb142b085ab03a1) (w 0x1d5a0e8c3bf0782 0x6a40014017802e 0x1ff40d688391336 0x18640e98643103a)))))))) (q (q (q (q (q (q (w 0x19043f783f90c92 0xa8c4f541a989fa 0x1a5c235855483a7 0x1ff43f7892d13f6) (w 0xfa4321864103a6 0x1d34541876b09fa 0x29720d4c1a90d12 0x20c45583a30bf2)) (q (w 0x1dd41d7871b00d6 0x1ee41de878b07f2 0x20743ab83e90c82 0x6a60d484fd0c86) (w 0x19043f781eb0005 0x6a40e9c1cf09fa 0x19dc13d873e8353 0x89615089f083d7))) (q (q (w 0x6d4272846913a1 0x2bea113c549072e 0x190c3fe822713f6 0x13f40d4801502de) (w 0x4bc13c80fc844f 0x5bc3a787dd10fa 0x5bc4fd87fd103a 0x6a400a81a5044e)) (q (w 0x89e27e86430ffa 0x5bc1138a350e99 0x26a2113c1a9002a 0x10c401581b50302) (w 0xae12b8549072e 0xac0c0c2230395 0x66a015c2270352 0xac0dac1dd075e)))) (q (q (q (w 0x2c540ef402b844e 0x78420080eb034a 0xac0c581a9002a 0x2a72015c22703aa) (w 0x9e40db80211406 0x117c12687bf024e 0x22bc4bf80ad01fe 0x197400741cb8052)) (q (w 0xfe426b8809035a 0x20ec41c874d143a 0x18c40e5886b03c3 0xefc40e86490c32) (w 0xc340d480030782 0x2bdc1de8029023a 0xac27e86430ffa 0x2b40f08afe8353))) (q (q (w 0x78401740ad861a 0xa408e81a9015a 0x192430c8631061a 0xefc40e86410f72) (w 0x190c3fe8af70782 0x2b6001802b09fa 0x25fc1d181e905e9 0xac43541a98106)) (q (w 0x6be41d81ae8397 0x2bdc1de81a90396 0xac27e86430ffa 0xeac55c41cb815a) (w 0xba0f0c08900d6 0x2b40e581e1035e 0x190c32087fd0f72 0x402015c02b09fa))))) (q (q (q (q (w 0xba40ca402f80d6 0x4bc0f4881d0fd2 0x13f4457897f0c86 0xbe01581d5005e) (w 0xbfc2ad82b316d9 0xac01781b4815b 0x9340b9864e8057 0xbe21280990106)) (q (w 0x5e204cc42501ad 0xf9a06bc15b0496 0x27442f083f7022a 0x140446d4101872e) (w 0x2d4c07c810707e2 0xe5c212802902c2 0x3c40ae839b01f3 0xbe06b802f005a))) (q (q (w 0x10f401441078056 0x56e21284ab022b 0x5ce3fe89fb14a9 0x2bac57641798cc2) (w 0x6be2128114832b 0x5e40a68195090e 0x1ac0ad816f0006 0x53601581070e16)) (q (w 0x25a40a8833b08f1 0x494255842508e2 0x7ec4338028824b 0x54604184250376) (w 0x23cc32b881902cd 0x38c0b3c2790a1a 0xfc402483d30206 0x38e08b8a3901fe)))) (q (q (q (w 0x4ec1e981670df5 0x38c234802907e2 0x54427784b7022e 0x57a071c397084a) (w 0x14341d786510fde 0x2241cf813d04f2 0x1c2c071802d01e2 0x534092800302de)) (q (w 0x122071c02b020e 0x1bea081ca3901fe 0x45e08181c10386 0x3c417982630371) (w 0x79c08b802d01ee 0xac0a6812501c6 0x21941f940e3820e 0x6340de82c701f6))) (q (q (w 0x58c279815909ca 0x12cc2a480a900c2 0x10941cb80e3002a 0x12f408a40618056) (w 0x2c1411840e38856 0x21aa07dc24d045a 0x114407d810788c2 0xac030802902c2)) (q (w 0xebc13d877481f7 0x25fc0af8a5510d6 0x3ec4e6850d04f2 0xc32087ef103a) (w 0x18427e86430ffa 0x3ec07681ec81f7 0x190c32087fd0fde 0x3b6030800309fa)))))) (q (q (w 0x143434b80170419 0x51c2308089139a 0x190440e87fd0fde 0x18400184fd0c86) (w 0x2aea00bc0ed0e16 0x25fc44b809b060e 0x9e446984bd0052 0x13f432187fd0a1a)) (w 0xac00b84bd02a6 0x137 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def yy_delta1 : List (Nat × Nat) := [(1,90),(2,0x1980960480238088024004),(3,0x1d60e706782dc1540a3),(4,13825851550),(5,0xea07301fc0f006f),(6,0xea05e02ec14a09a),(7,0x9802c014009404401c),(8,0x3120450160088038012),(9,0xb304a00ce06201c00bc052024),(10,17114734827),(11,0x1fc0c905d01f40f2038),(12,0x7d038819c076032),(13,0x18d02100dc066004),(14,0x5d02d80f803f),(15,0x1fc0e605d02d80f005e),(16,0x1fe0ce05c02dc14c0a3),(17,0x1dc0eb064031c1760a3),(18,1327255),(19,0xef05381e40ce038),(20,162),(21,0x7302e80f2038),(22,11275534473),(23,0x78839c1920b7),(24,0x28007101e00ec07002f),(25,0x32a17c03e816c058004),(26,0x16a09d03a817407803701880b604201f00b004401e),(27,598041),(29,0x7f83a81760b7),(30,0x6201d80e006e016),(31,0xee074039c1960c8),(32,0x1e20ee07583381760a3),(33,0x34a0f00750398070026),(34,0x140038813809803e01e00e0032004),(35,0x13808403701980b803c004),(36,13691617436),(37,0x9c02e0108078038018),(38,0xff075839c17c0ae),(39,0x73832416e0a9),(41,0x5fc0fa07102b8120052004),(42,0x3f81f40f207003380e0050004),(43,0x7f03881ac07c029),(44,0x7f037019c06e029),(45,1327263),(46,0x1fc0e706402e816e0a9),(47,0xe605d02d8150078),(48,0x1e20c905d01f40f2038),(49,0x1fc0e206f0318078024004),(51,0xea03c01b807802a),(52,0x21008804201e00e0060024004),(53,1384601),(54,0xeb05d82dc1520a3),(55,17114734779),(56,1638552),(57,94569275646117),(58,16107577515),(59,0x2b406a03381780b6057027011c084033017008803c004),(60,12215058489),(61,0x25407f03701b00d6067031017807402c),(62,12282175525),(63,0xbe03a80fa03b),(64,0x2fc13603f81c00d406601d80e006e032),(67,0x31017e03f81780b604e),(68,991318),(69,0x7803a41cc0a8),(72,0x2fc0fe05b01fc0f006e),(76,0xf1075839c1920b7),(77,0x3ac1920ba05b81f40f2038),(78,0x7803a41900a8),(80,0x17003881b00d602f),(81,0xec075839c1760af),(82,0x5d02d80f0033),(83,0x1fc0ec07582f01760aa),(84,0xff078839c1920a8),(85,0x7f033c17e0b6),(86,0x5980e206702b813808e0290110078024004),(87,15436021862),(88,0xb201ac05a029),(90,10201530392),(91,983126),(95,0x28007d01c00c003a019),(96,0x35816c09602c0110070024004),(99,0xa0013807c03c01c00b8036018),(100,13422755912),(101,0x14001f00e006001d),(102,1015928),(103,0x7f03e81e40e205b01c00dc050004),(104,17046683768),(105,16107110512),(106,12214796342),(107,0xf1073832416e0a9),(108,15704457322),(110,0xfa07101f00f0070029),(111,0x5902b406c03101780b805b02400b0050022),(112,983045),(113,0xff075839c1920a9),(115,11275272232),(116,17249059056),(117,12483264570),(119,0x6342b406b02f016c09c03f01b80cc05c004),(120,0xf10738324188088),(121,0x35816c09602e0160078038004),(122,14765555865),(123,0x5c82d8150098),(124,0x1e20e706e03381920b7),(126,0x5e02d81500a4),(127,0x6e0334192099),(128,0x4001fc0f106e0338192098),(129,0x6482b0138099),(130,0xdc06c035818806402a),(131,0xf004c01f40f206d),(132,12483231802),(133,0x7803200f2070),(134,0x7f03c01cc078),(136,0xe705c02dc146098),(137,0x7f02d80f003f),(141,0x7f83c41ce0c9),(143,0x26c0e605b01e0076029),(148,15704457325),(149,0x1fc0fa079038816c07002e0160078038004),(153,0x7683301760b8),(155,0x12401600a004a022),(159,15704457315),(162,0x166037019c052023),(164,69825900961833),(167,15436284006),(168,0x1e20e706482c4150099),(169,0x7f839c16e06d),(170,12349530281),(172,0xff073832416e0a9),(173,0xf1075839c1920a9),(174,0xf1073833c192088),(178,0xb605702a014e0a5),(180,0x36205b02b80ec03e019),(182,0x164036014409c04c02280a4038009),(183,15704498285),(184,0x3c01cc0b605401c00dc038),(185,0x3420ba04c01f40f206c),(186,0xee07582f414609c),(190,0x3a81740b603c00f8070026),(191,12215189561),(192,13422788729),(195,0x3f81f40f207102d80e0052004),(197,11275305000),(199,0xbb05682981480a3),(201,0x1fe0ce05e02ec14609e),(203,0xff075839c17c0bb),(205,1015894),(206,0x6342d413609501fc0dc06c03581880b603a01c00dc058004),(207,91270472294443),(208,0x1de0e80730340192088),(210,17114734775),(211,0x16a03601ac0c405b02600e805c02c0110070024004),(212,0xdc06402e816e099),(213,0xfe071036015c09e049),(214,0x17c0b201f40c402d),(215,0xf1077039c1920a9),(216,0x3c015c09c04201b80b8044017),(217,16108069098),(218,10201563257),(219,0x7803b41980ac),(221,11879686292),(226,0x5e82e815809c),(227,12617810077),(228,13422755880),(231,17046683772),(232,0x9d01f40d405d02d810807803b01900b0044004),(233,0xfe05d01f00f2038),(234,15436054630),(236,0x790360110070024),(237,16107143280),(238,10201563160),(239,12214829110),(241,0x3f81d00e705e02ec16c0aa),(242,1015813),(244,13758865594),(245,0xbc83c016c07f03e816c076036),(247,16108044397),(248,0x17003881b80d602d),(250,0x6e82e816e099),(251,0x2e00f005401f00dc06c),(252,0xa503c81b0088038),(254,15704490083),(258,27716444195),(259,0x7f03c01cc056),(260,0x1080740360198088024004),(263,0x7f02d80f803f),(264,0xfe0780398130018),(266,0xea04c01e40d4057),(268,0x6e82f41740a5),(270,16108069021),(271,0xc205f00fa06b02d80b0038004),(272,0x17e03f81f00b603e),(274,0x28003c01d80e003e019),(284,17047478447),(288,0xb605402600f2039),(300,0x1e00e605401fc0fa028),(317,0x5e40fe07d038816c076004),(324,0x1f009803d01d00b0038004),(347,0x18503f81bc0d601e),(348,0xce05e02ec16e0aa),(354,0x18402600b0038004),(358,0x18902600b0038004),(368,0xb501c40d806b026011407402c0110070024004),(370,0x16a03881b80d604a),(371,0x5f81d409803f819c0bc018),(375,59380205125682),(376,0x144026012008a042),(386,0xfe06202d815c07c032),(396,0x3b01b80cd065032418e089),(398,0xb201b00ce044),(399,0x7703b01d60bb),(402,0xb202940ce044),(403,0xe80730324188088),(416,13423018105),(422,0x17c03e813408a03c),(426,0x18c02600b0038004),(432,0x13603f80dc052023),(434,35),(435,0xb201b00a204e026012005201c),(455,0x5f81cc0bb05b028c0fe05e),(473,0xbf01fc0b601f),(476,0xee07582ec13809a),(490,0x18c02f816c0ae02e),(493,0x7d0360188076032),(496,0xbf01fc0ae01f),(500,0x7d03c8170076038),(513,0x166037019c0ae043),(515,0xd081ac06e023),(542,0xee074039c1520a3),(555,0x5b02ac1500a7),(569,0xf107703ac1760ad),(572,0xee07583281740a7),(589,0x1fe0ee07582ec16e0a3),(599,0x7883bc1d609e),(600,0xf107783a41b809f),(603,0x7883bc1ce09e),(604,0xcc813805c01e),(608,0x16407501f40d6044),(615,0x19d03f81b80b6057),(619,0x2e016603881b00ce04f),(621,0xc2813805c01e),(626,17114587310),(628,0xff05c02dc15e0a6),(629,0xc6013805c01e),(636,28253634610),(647,0xc4013805c01e),(672,0x28007903880f8078029),(687,0x1880ae03e01c00dc064019),(690,0xfa07103701b00b8050),(692,3481897),(693,3547457),(696,0x1f80de06a033013805c01e),(700,0x6b40bc03e010007c034016),(703,0xf007501fc0f006f),(705,0x31a03a01b00cc044012),(707,0xbe03a80fa05c),(714,0x7582f81780bb),(716,3252517),(731,0xff07382e016e0af),(732,3383643),(733,3416379),(736,3449143),(737,0x74039c1900b7),(738,0x4e80b604c02100f807803b01900b0044004),(739,3383611),(740,3416411),(742,27985199154),(751,0x4d80ae03e01c00dc04c019),(753,3252549),(766,3449175),(774,0x790360188070024),(775,3449189),(777,0xe206e036019c06e029),(780,3481959),(783,3416427),(784,3481963),(792,3481969),(795,3449191),(798,0x164036019c05a029),(807,0x5c02a0144094),(815,27985240114),(831,0x5981fc0e605b02a00fc046),(843,0x17e03f816c0ae03e),(845,0xb201b00d6044),(852,0x2c80fe07501f80fa044),(868,0x7d0360110078024),(870,0x1fc0e206e036016c0ae029),(871,0xee07582f81760a3),(884,0x13601d80e006e016),(891,0xfa07103701b0076029),(893,12617810073),(895,0x17003881b00a0029),(897,0xee07603ac1760a3),(901,0x7f02e816c03f),(977,0x5b02a00f2039),(979,66527030607922),(980,68726389317673),(981,0xee073832418c0a9),(987,0xb202940d8062),(988,3383607),(991,11476992165),(1001,0x16a03e81b80d604a),(1006,0xb201b00ce024),(1007,3383655),(1015,3383679),(1019,0x7382f816e0a9),(1022,3416445),(1038,3416421),(1039,0x7f03c81b80bc038),(1047,0xb3019c08c026),(1052,23892639749),(1053,0xbe01f40e203b),(1054,0x2cc06e03381880ae049),(1056,0x7703ac1900c5),(1060,3383639),(1063,0xfe07d03601780b8037),(1065,0xfe07d03701b00b803e),(1071,15705358435),(1077,0x7802600f2070),(1079,0x7d03881880b8044),(1080,0xbe01f40d605c),(1088,0x13602b80ec06e019),(1093,0x1500288138090045),(1097,59380204978212),(1099,0xee073831816e0a3),(1102,0x1e20ec074034016006f),(1103,0x17003881b80d8029),(1107,27716763698),(1110,0xeb05e02ec14609a),(1111,12282265753),(1112,0x2cc06e033818806e029),(1115,0x7d03600ec06e01a),(1117,0x7d03c8170078038),(1118,0x7d03c81b00b8038),(1121,0x5c0280132088),(1122,0xea05d01f40d403d),(1123,0x7d03881b8078030),(1129,0x7f83b816e09f),(1130,0xfe06f82fc1740ae),(1134,0x27407f01e00ec06e01a),(1141,0x16a05581c40dc06b),(1143,0x17e03f81ac0ce05e),(1145,0xfe07d036017807c03c),(1148,0xec07582f01760af),(1161,0x7f833817e0bb),(1163,15704285270),(1175,0x16403e819c05a029),(1185,13624737989),(1192,0xbe81b00c4044),(1197,0xfa06c02f01700b604a),(1206,0x1fc0bc05d82d815c0aa),(1215,12617965721),(1217,25569280050),(1219,0x17e03f816c0ae037),(1220,0xbc02d8130079),(1221,0x2fc0f007302d80fe05e),(1232,0x1d80eb07302a014e0a2),(1233,13691756731),(1240,25502392365),(1246,0x17e03f81b80b6057),(1248,15906439365),(1253,0x7903881ac088038),(1254,23891640325),(1265,0xec07583281760a3),(1266,0x26c07f02b80dc064019),(1271,0xb201f40d6024),(1275,0x7f03200fc079),(1277,0xbe01f40d803b),(1282,0x28007d03880ec06e029),(1283,0xff05d82e016e0a6),(1287,0xff075839c18c0a6),(1294,0xf005d01f40da03a),(1295,0x7d03601880b8032),(1297,0x7f03e81780b803b),(1298,0x7f03e81b00bc03b),(1299,0xfe07d03701ac0bc05c),(1301,0x7f03e81b80d803b),(1308,1810604),(1310,0x76837415a094),(1319,0x17c07803a80fa03c),(1324,0x7f02600fc079),(1325,0x6602ec148094),(1343,0xf005b01c007e03b),(1358,0x1e00ea03e81e4078038),(1366,0x2fc0ea05b01fc0d405e),(1380,92369178271801),(1384,0xb201880ba04d),(1386,0x7f83bc1d609e),(1388,0x2cc07f03381880ae04f),(1393,12349350045),(1394,0xeb05d82981480a3),(1400,0xbf01fc0e202f),(1401,0x2f80f005d01f40e006c),(1402,0x5f02dc13e099),(1403,0x17c07802e80fa05c),(1405,0x6402e80f203a),(1412,0xfe07801f80fa06d),(1415,0x17003881b80d6029),(1422,0xb70540288132094),(1424,0x2fc0eb05d828c0fe05e),(1436,0xde06e033c1920a0),(1438,0x2d406e03601ac0ce02a),(1441,0x74039c19e0a6),(1444,0x7f03881ac09403e),(1452,0xee075832018a0aa),(1463,0xe8073833c1520a3),(1465,0x17006881c40d8029)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready1 : fits4 (runProg 6 (evenMask 217) (yy_bank0,get4 yy_bank0 0) yy_prog1).1 yy_delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def yy_bank1 : Store4 := carry4 6 yy_s2476097 yy_delta1
set_option maxRecDepth 65536 in
private def yy_prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1cfc0c181ff04c9 0x1424230844914fe 0x6da076c451143a 0x4ec224844f06ae) (w 0x143413c80fd0f7e 0x16ec57b802901da 0x38c27e86430ffa 0x5c01584bd00c2)) (q (w 0x5cc32140178136 0x25fc00b816f09fa 0x5c0308a9d04f2 0x4b424388ea8137) (w 0xa40ab8139087a 0x187c5278af3118a 0x1ac4c486430ffa 0x5bc01580610856))) (q (q (w 0x3f207dc09b002e 0x231440e89ef025e 0x13f454e864304f2 0x26c00b806101f6) (w 0x1860ff8080802f 0x1cda040c83b0f31 0x33c399406180c2 0x1a5c340409b8cf6)) (q (w 0x26c0f5827b055e 0x26e27e86410fde 0x273207dc67b030d 0x1843a4411588c2) (w 0x10443f787b90d2e 0x6a403840618056 0x1c2c0304117877a 0x10ec57d83e9022e)))) (q (q (q (w 0xc27e864109a2 0x5c4fb8015002e 0x17404d4061802a 0x5c001810b02d6) (w 0x1c7a04dc02b00c2 0x45413d809b01f6 0x13f4321881d0216 0x26e00b80610006)) (q (w 0x1ff404d80810ead 0x20603084fd0c86 0x2bea04dc24b02a9 0x3b44fd40fb802e) (w 0x12f457b809b01f6 0x190c3fe85bb0102 0x3b6030802b09fa 0x27420d803f08f1))) (q (q (w 0x18400b80ed007f 0x5e040802b097a 0x190c3fe89fb01f5 0x5e00b816f09fa) (w 0x74a030c3b30255 0x5640544081802e 0x17dc44589ca8153 0xa8414f84b90ae2)) (q (w 0x25fc0ee40ed86da 0xb5c13c819b075e 0x7dc0f986ff01da 0x18c42b580a903b6) (w 0x62c27e86490c96 0x1484208830d02b2 0x1e9a054c18102a6 0x77c0ff801503fa))))) (q (q (q (q (w 0x3ac01580810152 0x1a416d40ed802e 0x7cc04b809504fa 0x62c00e86e90a82) (w 0x1ee40f283af01c6 0x1904102864b0ad6 0x66c2e681fd07fa 0xac05481df03fe)) (q (w 0x76c27e864301d6 0x604040801701da 0x9140c54017802e 0xae11a8154803b) (w 0x8e446a4069802e 0x4641cb822d07e2 0x86409380490352 0x22bc32781e9037e))) (q (q (w 0x2b24040c08312fe 0x1a600b823500d2 0x1e8a04ac23b03bd 0x5c034807900d6) (w 0x2a6123821080d3 0x1a4054804f00e1 0x2a600b806b00f2 0x230c1d1832107ed)) (q (w 0x20c03480e9046a 0x6fc0e280db0432 0x1e8c564897f115e 0x8640d480170152) (w 0x2b243d188af12fe 0x962034c0170152 0x1caa054c01d048a 0x139459c40db848a)))) (q (q (q (w 0x13a40108ae30352 0x4ec0398219038a 0x20c457897f0c9e 0x5c3d18069046a) (w 0xac564402180d6 0x5e00b802100f2 0x40a010c1150d21 0x22bc4bf81bf051a)) (q (w 0xe3a034c0170057 0x5c014808907ae 0x1e8c27e86410fde 0x296c3df81e280e7) (w 0x38e04180ff1346 0x13bc09d805b096d 0x28e41e28a3d14b6 0x5c212815101c6))) (q (q (w 0x20c0358069072e 0x296c174832480b7 0x38e04180ff0746 0x296c253812f0025) (w 0x38c1de83c510e2 0x19fc01983730c4e 0x18641fc892f1162 0x1e2c40e87fd0ad2)) (q (w 0x192434e87310e8a 0x16c27e80730c86 0xc26880170106 0x4e03580690f46) (w 0xd7c226816f0d91 0x28e41d182e91286 0x1efc0df82791346 0x20c457897f025e)))))) (q (q (q (q (q (w 0x4c035805b802e 0x278c2608aac80d3 0xba44a189c107ae 0x5c1d180890052) (w 0x29a039c0030106 0xa2c51e80a78322 0x38e1de8a390b0e 0x250c4e089e30d51)) (q (w 0xe8c039802905d2 0x207400b808301c6 0x19043f786430ffa 0x4c03487a309fa) (w 0x83c110401380d6 0x73c00b80030056 0x7427e86410fde 0x4c0c0801300d6))) (q (q (w 0x1a603780168027 0xaec57a40138026 0x38e3d188bc80e7 0x13f432087ef00c1) (w 0x1c0c58e898a80c3 0x207c32084870fde 0xf5c05484fd0106 0x114400b82071612)) (q (w 0xc035801303de 0x5c015805a8153 0x75c065835480b7 0xbfc253801b039a) (w 0x52c313841706e6 0x11ac019865f07f2 0x1cfc3b7817108da 0x7bc21d872b0f0a)))) (q (q (q (w 0x118440e80210ffa 0x192432586190ad6 0x4c3d184fd0c86 0x2a4290800300d6) (w 0x2b5438189a081d3 0x93450382bd15ea 0x7bc03580a901d2 0x2a62288013002e)) (q (w 0x143413c81f90df5 0xe8c32182e90ffa 0x38c3d183bd09fa 0x1ac054805b01c7) (w 0x126c01240a98106 0xaf41178af515aa 0x16a012c24d0076 0x12f418f405b80d6))) (q (q (w 0x261c3cc81ef01d3 0x19043f7805b0e7e 0x1dbc03580db09fa 0xc0548013002e) (w 0x38a054c46108a2 0x16c054808300d6 0x121c267819a80b7 0x193c27e81750c82)) (q (w 0x940e7806b003a 0x20c4bf828d0006 0x2a600b824d00b6 0x183206dc01303de) (w 0x1ac09781fd003a 0x16c06d88af0152 0x15040658288803b 0x7cc0f2801704c2))))) (q (q (q (q (w 0x2a602d801303b6 0x197a026c0a30099 0x66c24982ff008e 0xfe40a588b1105e) (w 0xa94153804d03aa 0x1194054829b041e 0x5c22881ef08c6 0x190c0ef81db03ca)) (q (w 0x192c2b586490c32 0x4c00e809509fa 0x11e02d806b0316 0x18f418e83450151) (w 0x32c02582da809b 0x73c1078af107c2 0xa9c10180ac8097 0x13432f882f0262))) (q (q (w 0x77c0f2814b0fba 0x7dc1b6819b0c32 0x76c32486310dfe 0x15ac035818b008e) (w 0x13f4321881d0c96 0x16c00e8013012a 0xfec07788a6809b 0x14f42b884eb07a6)) (q (w 0x121c14d82a5054e 0x5b2051c0030a42 0x4bc0ec8177068a 0x9e406585690df6) (w 0x12c02680a30a82 0x1fbc0f9881d0336 0x7dc37f836d013e 0x17243248631008e)))) (q (q (q (w 0x7940ef86410c86 0x25427e864b0ad6 0x76c035818b003a 0x53c009c01300b6) (w 0x7402a8a58803b 0x13f4321881d1072 0x1e2023c16b0026 0x4c023823502aa)) (q (w 0x11c00a886a808f 0x11e230816f0026 0x12e10883af040d 0x6b42058365001d) (w 0xc45e83c1077e 0x1341fc814e809b 0x190c40e80790ffa 0x5ac04d80131312))) (q (q (w 0x48c4534047808e 0xefc20581ad001e 0x1efc07e404d8782 0x114413c88f912da) (w 0x2b2400b88bd1176 0x2b9202ac0470026 0x11440978703004e 0x4178831d081a)) (q (w 0xd542f185cd0b06 0xa41fc811d035a 0x5c1308071061a 0xefc3fe881d0026) (w 0x12c40d040018782 0xe5c0148703095e 0x207441c8000804f 0x2b2427e801d0c86))))))) (q (q (q (q (q (q (w 0x86c02380030026 0x7600980708003 0x7401380a71471 0x22f445d845104f2) (w 0x4c564802d0002 0x4ca000c017008e 0x74013805b88e2 0x407b8055077a)) (q (w 0x5c0098047005a 0xb9a000c0130096 0x19041d783d70fde 0x1c6c00984fd0112) (w 0x2b24044814f075e 0xc00080470026 0x217c3db80fc8003 0x1ff42868279103a))) (q (q (w 0xec12084fd0c86 0x5bc0238013002e 0x41a000c001002a 0xba4193401d8026) (w 0x4c038814f063a 0x13f4321881d003a 0x22c009802d1592 0x1c2000c0470002)) (q (w 0x9e000801302b6 0x12ac014815d0081 0xa40118896808f 0x16c18f80168047) (w 0xb4023802301ee 0x42558013004e 0xe7c1b14027802e 0x63c27180850092)))) (q (q (q (w 0x9e4080833d042e 0x143425a813902ae 0xef43fe81af0052 0x1e44c488bd0c86) (w 0x4c00b80d7072e 0x5bc00080130682 0x7e407e4047804e 0x3c40ae82e901f2)) (q (w 0x22f41de802d0002 0x190c3fe850d04f2 0x4c0238ac909fa 0x4c038802702de) (w 0x18200ec01d004f 0xa1452c804795e2 0xf04010850d10d6 0x22f440e87fd0fde))) (q (q (w 0x262403c86430c82 0x9c009801d0136 0x33c38e401d8006 0x21ac0098241030e) (w 0x13f4321881d0042 0x12e01380130482 0x1c572820b0571 0xa40cc81610222)) (q (w 0x2962003c0170026 0xc00e80070096 0x21aa003c0010026 0x29643f78013008e) (w 0xf0440e8021050a 0x22f454e86430c82 0x9c0098ac909fa 0x74001800702de))))) (q (q (q (q (w 0x4e40ab8ae4800f 0x860348006803b 0xee4013c2c10185 0x12f4014821d0d9e) (w 0x85448b404781d2 0x1ff440e804d07f6 0xc4c486410c86 0xec0098079117a)) (q (w 0x1c010804702de 0x9ba025c0170002 0x1efc0068085004e 0x5ac07b80fd0426) (w 0x1e454e82790096 0x84023803b0026 0x6d400b80070002 0x1e06680018026))) (q (q (w 0x7a006c00101c1 0xc05b83d70136 0x2372009c00101a2 0x12842dd85d7018e) (w 0x47c02c85bf0b82 0xa8c13f80d502fe 0x405780e70292 0x9340404017800e)) (q (w 0x34404f8017003f 0x5e00080130212 0x86003895113f5 0x5a41668ad90a1d) (w 0x19a423583c10c6e 0x1a5c5128a230cc6 0x2d405b800307ae 0x39c3d48149002e)))) (q (q (q (w 0x34408482a30026 0x1c00680af07f2 0x26c406040138002 0x13e43fe84070406) (w 0x5e33186610782 0xa2013c451063d 0x15e413c80b3115a 0x43c046866711e6)) (q (w 0xf5c2878087055a 0x400380b5016e 0x13659080288097 0x2dc1eb86510fde) (w 0xb3402540558002 0x341e083bf004e 0x9c285404b800e 0x121c25084a30096))) (q (q (w 0x9e00380551362 0x1e408981410bbd 0x1b409c8ae501aa 0x26f433185c10052) (w 0x34403580b5004e 0x2aa02ac001016e 0x1b3c0208b590056 0x20c1d180290332)) (q (w 0x1042398a388083 0x34424380270083 0x43c2bc40278002 0x2e404982ad016a) (w 0x32410480770056 0x514201841315b2 0x18dc27c85c9107a 0x198c330866701aa)))))) (q (q (q (q (q (w 0x52401389bd00b2 0xfe421d805501ce 0x2dc06883d704c2 0x1ea013c00d0002) (w 0x1ff44d880330b62 0x4a400588ef0cc2 0x2bc1fc802701b2 0xc1eb801304c2)) (q (w 0x1c00680b701a2 0x1ac02f400b8002 0x400581a500de 0x9e0d2800a8027) (w 0xf4084806f0015 0x9c06a8079011e 0x3642008013016a 0x2c05b80af002a))) (q (q (w 0x1ac00f400b8002 0x11b42dd81d08027 0xfec1fe83ff0cc2 0xc144c38a23144a) (w 0x35405280b707ae 0x42413f82a30026 0x1c006800301a2 0xba436440138002)) (q (w 0xf1401183a30252 0x9e44d1812f096e 0xac4bf88af00e6 0x400380830016) (w 0x2c2558040803f 0x14415b40238026 0xd5416281a7033a 0xc141e083bf0406)))) (q (q (q (w 0x364094813f0b0e 0x26c401985b10046 0x17043fe861f06c2 0x2dc4c386630cc2) (w 0x7c06a811302fe 0x39c001801304c2 0x1c00680d100d6 0xbac2e240138002)) (q (w 0x4d42e58657069a 0x50c44984f905de 0x1ac073817f02fa 0x32406a80a5053a) (w 0x42413f811b034a 0x4fc09480030016 0x1c0068013002a 0x4e009806f0002))) (q (q (w 0x4c005802f00e1 0x6ec51e889c803f 0xef451c83a1144e 0xcac06c83d701f2) (w 0x26401680b702ba 0x2c21280d7072e 0x1c00180d10026 0x8e00980710002)) (q (w 0x121c25587d301b1 0x50417b8005083e 0x279411483a90406 0x17042fe861f084a) (w 0x198c3308071006e 0x2dc1eb808f130e 0x1e40898029023a 0x344001802301aa))))) (q (q (q (q (w 0x4c05a800b0822 0x1600680070002 0x29414e855f016d 0x2d403c806f0212) (w 0x1400a813f0026 0x16000801f01aa 0x424052898300fd 0x2e0008007027e)) (q (w 0x4e002800101a5 0xba43188b730655 0x1f43ee40158cb2 0x42441d86570c1e) (w 0x4340578461004a 0x1400380130002 0x20ec00a8020803f 0x56003801308c2))) (q (q (w 0x118428682790b29 0xd9a011c013000e 0x135c37f80bf068a 0x18dc318856b0812) (w 0x195c32c865b0c1e 0x42401d82bd0046 0xfe4230810d002a 0x7cc045830d015e)) (q (w 0x7c05a8243005a 0x4c003809b01ce 0x6a200ac0050002 0x1c400fc02503ea) (w 0x14000810d002a 0x4240528018802b 0x1c0098015015e 0x30c1dc40198002)))) (q (q (q (w 0x1b3c38182c1043a 0x8a012c0050052 0x105448986150ffa 0x50401284870986) (w 0x434014813915ca 0x400c80af07f2 0x121c0124023800a 0x35401180e70c26)) (q (w 0x2bc230810d002a 0x1c00980010032 0x1f7c2014019800a 0x102c449860b0036) (w 0xefc1428355001e 0xfe44388a4f0782 0x6406c84890c26 0x118400a80d5015e))) (q (q (w 0x1c0068003016e 0x8e0098001000a 0x18840a0819f1679 0x8c32b86590086) (w 0x1e4014811d0272 0x122430980e700d6 0x354057801901b2 0x4002801508c2)) (q (w 0x104400ac0070026 0x4c23080068033 0x54027805c8047 0x2f403183da804b) (w 0x3451588b70176 0x35405280070026 0xc0688023004a 0xa2012c0010212)))))))) (q (q (q (q (q (q (w 0x760128015003a 0x195c2e08881016d 0x35403580b51076 0x4c00380010136) (w 0x7402380010212 0x2da00ec005002a 0x20ec32887ef0d2e 0x42406880030546)) (q (w 0x9600980070002 0x2dc1eb80530099 0x94068801d01ce 0x1c0008003061a) (w 0x52013c00d0026 0x74013809d0b86 0x3d4025402b800a 0x12641de82851082))) (q (q (w 0x1b3442788f3090e 0x2dc1eb81ab0226 0x344230801d01ce 0xc01380c9004a) (w 0x4c003802b01aa 0x225c01440258002 0x9342db8009060e 0x2600a84bd11a6)) (q (w 0x90c11280310ae1 0xdb406a8009016a 0x18c42b586ff140a 0x9fc37b86590cb6) (w 0x74073843b1076 0x424012852108c2 0x1c00080130032 0x9425e801d007e)))) (q (q (q (w 0x65c004c005002a 0x30a013c015004a 0x115c2248275043a 0x37413c82c1097a) (w 0xa6c00482bd02fe 0x9400e80e7004e 0x4c00a8001000a 0xc1c04e402b800e)) (q (w 0x244c0158a0f1686 0x740128009004e 0x362004c015000a 0xb9200ec0090002) (w 0xa14143861f01e6 0x231c31682ab055a 0x39c0f98b0f00ae 0x7400980d10afe))) (q (q (w 0x40028007001a 0x44401440258012 0xc012824b00d6 0x5c5a44025802a) (w 0x4fc089809110a6 0x9406a80d10afe 0x1c006801d0006 0x2400080230026)) (q (w 0x59407e4017800a 0x19418387ab0842 0x87c26d80e50326 0x9e4142803b0052) (w 0x21c452781090782 0x123c24684871076 0xc00e8017002a 0x4004800d000e))))) (q (q (q (q (w 0xb32012c013000a 0x1bfc28780bf068a 0x90c0b480b103e6 0x22bc0ac80b501ce) (w 0x123c24681090016 0x15ac32c8631016e 0x27bc097869b0cb6 0x3401286570c1e)) (q (w 0x740118013000e 0x5c00a80010006 0xf644ad40278012 0x44170850f15a2) (w 0x123c246813f0182 0x1c01180030d36 0x4009801d001a 0xa2c08140118012))) (q (q (w 0x1e4022402b8df6 0x314143802b016a 0x4c006803b0072 0x5c00480070002) (w 0xa4215843c8057 0xac008813501ce 0xec06a80a30406 0x4bc091802704c2)) (q (w 0x18842dc856b13de 0x194432d860f09f2 0x2dc01286570cb2 0x542468487027e) (w 0x3400c80170002 0x4c00e80070012 0x4bc37d80708023 0x66003801d13de)))) (q (q (q (w 0x229c1d482f90035 0x25c00c860b1092 0xd5406a84db07b2 0x9e4142803b058a) (w 0x293c08483c1077e 0x123409f883b10e2 0x4405b80c9091e 0x5c0008003001a)) (q (w 0x7400280070012 0x22bc03840198026 0xea2012c0090016 0x6c0d883d50622) (w 0xbac012803b01aa 0x27bc34d812f0246 0x195c30785fd09f2 0x4406480b70032))) (q (q (w 0xc247848d027e 0x2400b800d0002 0x4c0038023003a 0x39c0ac800a8023) (w 0x2400881090dee 0x1c0008017002a 0x1a6a00cc0230026 0x183c30f828505c2)) (q (w 0x7cc317862d118e 0x8041308011113e 0xf0401d80d50406 0x4c00e800d077e) (w 0x400180070046 0x122006c0170012 0x5ec13c8319038e 0xcf40c1807500ce)))))) (q (q (q (q (w 0x2dbc096841d031e 0x39c21581570272 0x6cc1de8029001a 0x2400080190022) (w 0xf52002c015000a 0x28406f81370b32 0x16e44f78b0f03e2 0x1964328860f0c62)) (q (w 0x80400285870cae 0xc3405b8011027e 0xc00c803b01aa 0x1c00e80130046) (w 0x1600b80010012 0x3e0908b0f001d 0x68c31783c1077e 0x41427c8a1f1126))) (q (q (w 0x4c008813f000a 0x8c0018007003a 0xd2002c0090002 0x18842e381690536) (w 0xbac3fb81850312 0x19c32c86510cb6 0x20ec01080b501ce 0x4400f86f704fe)) (q (w 0x1409f80c9016e 0x400180090212 0x1c0118015003a 0x2400580170026) (w 0x1400681c88017 0x3a005c0010016 0x13e444981a30c5e 0xf041df800b020a)))) (q (w 0x740098011027e 0x400180070046 0xc5443740038012 0x1406480030aca) (w 0x8c009813f0022 0x48001000e 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  intro h32 h44 h50 h52 h58 h59 h61 h64 h89 h90 h96 h106 h112 h114 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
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
  have u26 := (R u90 Z1269 90)
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  let occ := fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
  by_cases h105 : occ 105
  · have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
    have u41 := (R u105 Z2064 105)
    have u113 := (R u121 (R u105 Z2942 105) 121)
    have u107 := (R u121 (R u106 (R u105 Z2093 105) 106) 121)
    have u109 := (R u121 (R u106 (R u105 Z2096 105) 106) 121)
    have u97 := (R u121 (R u106 (R u105 Z2098 105) 106) 121)
    have u73 := (R u121 (R u106 (R u105 Z2100 105) 106) 121)
    have good : Claims4 f yy_s2476097 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z1231 57),(R u57 Z2499 57),Z3733⟩,⟨(R u106 Z460 106),Z1490,(R Z2802 u114 114),(R Z3919 u107 107)⟩,⟨(R u71 Z726 71),Z1763,(R (R (R Z3099 u108 108) u122 122) u123 123),Z4013⟩,⟨Z1003,(R u71 Z2000 71),Z3386,(R Z4139 u109 109)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1339,(R (R Z2646 u113 113) u123 123),Z3806⟩,⟨Z532,(R u32 Z1537 32),Z2823,Z3942⟩,⟨(R u1 Z798 1),Z1838,Z3211,Z4036⟩,⟨(R u6 Z1060 6),(R u106 Z2161 106),Z3506,(R u6 Z1060 6)⟩⟩,⟨⟨(R u70 Z274 70),Z1385,(R Z2722 u61 61),Z3858⟩,⟨(R Z602 u5 5),Z1576,Z2845,Z3968⟩,⟨Z898,(R u6 Z1912 6),Z3292,Z4074⟩,⟨(R u70 Z1102 70),Z2339,Z3575,(R u70 Z1102 70)⟩⟩,⟨⟨(R u71 Z311 71),Z1428,(R u50 Z2764 50),Z3882⟩,⟨(R u70 Z679 70),(R u1 Z1647 1),(R (R Z2885 u52 52) u64 64),Z3987⟩,⟨Z939,(R u70 Z1951 70),Z3327,Z4109⟩,⟨(R u71 Z1152 71),Z2401,Z3633,(R u71 Z1152 71)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1237 u26 26),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3763⟩,⟨Z477,(R Z1506 u26 26),Z2807,Z3927⟩,⟨(R u71 Z732 71),(R (R Z1794 u97 97) u107 107),Z3178,Z4018⟩,⟨Z1022,Z2011,Z3441,Z4156⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1347 u59 59),Z2682,Z3825⟩,⟨Z565,(R u32 Z1541 32),Z2832,Z3946⟩,⟨(R u65 Z824 65),(R Z1850 u108 108),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4043⟩,⟨(R u6 Z1071 6),(R (R Z2196 u41 41) u59 59),Z3512,(R u6 Z1071 6)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1395,(R (R Z2748 u113 113) u125 125),Z3862⟩,⟨(R u6 Z642 6),(R Z1582 u96 96),Z2850,Z3972⟩,⟨Z905,(R u6 Z1921 6),(R u112 Z3298 112),(R Z4080 u107 107)⟩,⟨(R u7 Z1116 7),(R u112 (R u106 Z2368 106) 112),Z3591,(R u7 Z1116 7)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z1452 u61 61),Z2768,Z3886⟩,⟨(R u7 Z691 7),Z1693,Z2897,(R Z3996 u107 107)⟩,⟨Z949,(R u7 Z1965 7),Z3335,(R (R Z4123 u107 107) u109 109)⟩,⟨Z1163,(R u112 Z2464 112),Z3644,Z1163⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R u90 (R Z1317 u89 89) 90) u122 122),Z2594,Z3780⟩,⟨Z486,Z1516,Z2811,Z3931⟩,⟨(R u32 Z751 32),(R u44 Z1801 44),(R (R Z3183 u58 58) u61 61),Z4026⟩,⟨Z1039,(R u112 Z2042 112),Z3469,Z4160⟩⟩,⟨⟨Z190,(R (R Z1372 u89 89) u123 123),Z2692,Z3829⟩,⟨(R Z579 u108 108),Z1549,Z2836,Z3952⟩,⟨(R u50 Z849 50),Z1866,Z3247,Z4047⟩,⟨(R u70 Z1086 70),(R u44 Z2243 44),Z3524,(R u70 Z1086 70)⟩⟩,⟨⟨(R u7 Z295 7),Z1409,Z2753,Z3873⟩,⟨(R u70 Z661 70),(R u32 Z1589 32),Z2859,Z3977⟩,⟨Z919,(R u70 Z1935 70),(R u112 Z3307 112),Z4086⟩,⟨(R u7 Z1124 7),(R u106 Z2374 106),Z3613,(R u7 Z1124 7)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z1477 u89 89) u125 125),Z2782,Z3904⟩,⟨(R u7 Z704 7),(R Z1715 u42 42),Z2909,Z4005⟩,⟨(R Z974 u52 52),(R u7 Z1976 7),Z3373,(R Z4129 u107 107)⟩,⟨(R u32 Z1178 32),(R u112 (R Z2483 u108 108) 112),Z3670,(R u32 Z1178 32)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R u90 Z1321 90) u122 122),(R (R Z2641 u113 113) u123 123),Z3789⟩,⟨Z506,(R Z1531 u96 96),Z2815,Z3935⟩,⟨(R u112 Z778 112),Z1829,(R (R Z3205 u122 122) u125 125),Z4030⟩,⟨Z1048,Z2060,Z3491,Z4164⟩⟩,⟨⟨(R u6 Z262 6),(R u32 Z1381 32),(R Z2699 u114 114),Z3835⟩,⟨Z593,Z1571,Z2840,(R Z3960 u107 107)⟩,⟨(R u90 Z873 90),Z1881,(R (R Z3260 u123 123) u125 125),(R Z4068 u109 109)⟩,⟨(R u70 Z1095 70),(R (R Z2301 u41 41) u61 61),Z3559,(R u70 Z1095 70)⟩⟩,⟨⟨(R u71 Z303 71),(R u90 Z1416 90),(R u50 Z2758 50),Z3877⟩,⟨(R u70 Z670 70),(R (R u32 Z1610 32) u64 64),(R (R Z2881 u52 52) u64 64),Z3981⟩,⟨Z929,(R u70 Z1944 70),Z3319,(R Z4103 u107 107)⟩,⟨(R u71 Z1139 71),Z2395,Z3617,(R u71 Z1139 71)⟩⟩,⟨⟨(R u1 Z379 1),Z1481,Z2793,Z3910⟩,⟨(R u71 Z717 71),Z1748,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),Z4009⟩,⟨Z998,(R u71 Z1993 71),Z3380,(R Z4135 u109 109)⟩,⟨Z1202,(R u57 (R u50 Z2490 50) 57),Z3716,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z1232 57),(R u57 Z2502 57),Z3735⟩,⟨(R u106 (R u90 Z463 90) 106),Z1491,(R Z2804 u114 114),(R Z3920 u107 107)⟩,⟨(R u71 Z727 71),Z1768,(R (R (R Z3101 u108 108) u122 122) u123 123),Z4014⟩,⟨Z1004,(R u71 Z2002 71),Z3388,Z4153⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1344 u59 59),Z2678,Z3820⟩,⟨(R u44 Z534 44),(R u32 Z1538 32),Z2824,Z3943⟩,⟨(R u1 Z800 1),Z1841,Z3231,(R Z4038 u107 107)⟩,⟨(R u6 Z1063 6),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3508,(R u6 Z1063 6)⟩⟩,⟨⟨(R u70 Z277 70),(R u32 Z1392 32),(R Z2725 u61 61),Z3859⟩,⟨(R (R (R Z628 u69 69) u73 73) u109 109),Z1578,Z2846,Z3969⟩,⟨Z900,(R u6 Z1914 6),(R u112 Z3293 112),Z4075⟩,⟨(R u70 Z1103 70),(R (R Z2351 u42 42) u48 48),Z3577,(R u70 Z1103 70)⟩⟩,⟨⟨(R u71 Z312 71),Z1440,(R u50 Z2765 50),Z3883⟩,⟨Z682,(R u1 Z1650 1),Z2887,Z3988⟩,⟨Z942,Z1952,Z3328,Z4110⟩,⟨(R u71 Z1153 71),(R u112 Z2416 112),Z3635,(R u71 Z1153 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R u90 Z1306 90),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3775⟩,⟨Z478,(R u90 Z1512 90),Z2808,Z3928⟩,⟨Z739,(R (R Z1798 u97 97) u107 107),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4020⟩,⟨(R Z1025 u5 5),Z2017,Z3443,Z4157⟩⟩,⟨⟨Z187,Z1365,Z2683,Z3826⟩,⟨(R Z575 u108 108),(R u32 Z1543 32),Z2833,Z3949⟩,⟨(R u65 Z830 65),(R Z1851 u108 108),(R (R Z3236 u59 59) u64 64),Z4044⟩,⟨(R u6 Z1073 6),(R u44 Z2231 44),Z3517,(R u6 Z1073 6)⟩⟩,⟨⟨(R u7 Z285 7),(R u90 Z1403 90),(R Z2750 u125 125),Z3864⟩,⟨(R u6 Z647 6),(R Z1583 u96 96),Z2855,Z3973⟩,⟨Z907,(R u6 Z1923 6),Z3301,(R Z4081 u109 109)⟩,⟨(R u7 Z1118 7),(R u112 Z2369 112),Z3593,(R u7 Z1118 7)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z1453 u61 61),(R u50 Z2770 50),Z3896⟩,⟨(R u7 Z694 7),(R u50 Z1696 50),Z2899,(R Z3998 u109 109)⟩,⟨Z951,(R u7 Z1967 7),Z3339,(R Z4126 u107 107)⟩,⟨(R u32 Z1168 32),(R u112 Z2476 112),Z3651,(R u32 Z1168 32)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R u90 (R Z1318 u89 89) 90) u122 122),(R (R Z2615 u52 52) u59 59),Z3784⟩,⟨Z487,Z1517,Z2812,Z3932⟩,⟨(R Z761 u48 48),(R u44 Z1804 44),(R (R Z3184 u58 58) u64 64),Z4027⟩,⟨Z1041,Z2043,Z3470,Z4161⟩⟩,⟨⟨(R u6 Z255 6),(R (R Z1374 u89 89) u123 123),Z2693,Z3830⟩,⟨Z580,Z1550,Z2837,Z3955⟩,⟨(R u50 Z852 50),Z1869,Z3257,Z4063⟩,⟨(R u70 Z1089 70),Z2278,Z3550,(R u70 Z1089 70)⟩⟩,⟨⟨(R u7 Z296 7),Z1410,(R u50 Z2754 50),Z3874⟩,⟨(R u70 Z664 70),(R u32 Z1601 32),Z2862,Z3978⟩,⟨Z921,(R u70 Z1938 70),(R Z3312 u96 96),Z4087⟩,⟨(R u7 Z1127 7),Z2382,Z3614,(R u7 Z1127 7)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z1478 u125 125),Z2783,Z3905⟩,⟨(R u7 Z706 7),(R u106 Z1730 106),Z2910,Z4006⟩,⟨(R Z975 u52 52),(R u7 Z1977 7),Z3375,(R Z4130 u107 107)⟩,⟨(R u32 Z1181 32),(R u112 (R Z2484 u108 108) 112),Z3689,(R u32 Z1181 32)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1322,(R (R Z2642 u113 113) u123 123),Z3791⟩,⟨(R (R Z522 u73 73) u107 107),Z1534,Z2817,Z3936⟩,⟨(R Z786 u96 96),Z1831,(R (R Z3206 u122 122) u125 125),Z4031⟩,⟨(R Z1051 u69 69),(R u106 (R u105 Z2148 105) 106),Z3495,Z4165⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u32 Z1382 32),Z2700,Z3837⟩,⟨Z596,Z1572,Z2841,(R Z3961 u109 109)⟩,⟨(R u90 Z876 90),(R (R (R Z1900 u69 69) u97 97) u109 109),(R Z3262 u123 123),Z4071⟩,⟨(R u70 Z1097 70),(R (R Z2302 u41 41) u61 61),Z3560,(R u70 Z1097 70)⟩⟩,⟨⟨(R u71 Z308 71),(R u90 Z1417 90),(R u50 Z2760 50),Z3879⟩,⟨(R u70 Z673 70),(R (R u32 Z1612 32) u64 64),(R Z2882 u52 52),Z3982⟩,⟨Z933,(R u70 Z1946 70),Z3320,(R Z4104 u109 109)⟩,⟨(R u71 Z1144 71),Z2396,Z3619,(R u71 Z1144 71)⟩⟩,⟨⟨(R u1 Z385 1),(R u32 Z1483 32),Z2794,Z3911⟩,⟨(R u71 Z720 71),Z1754,Z3052,Z4010⟩,⟨Z1000,(R u71 Z1994 71),Z3382,(R Z4136 u109 109)⟩,⟨(R Z1210 u96 96),(R u57 (R u50 Z2493 50) 57),Z3718,(R Z1210 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z1234 57),(R u57 Z2503 57),Z3746⟩,⟨(R u106 (R u90 Z466 90) 106),(R u32 Z1496 32),(R Z2805 u114 114),(R Z3921 u109 109)⟩,⟨(R u71 Z729 71),Z1769,(R (R (R Z3102 u108 108) u122 122) u123 123),Z4015⟩,⟨Z1013,(R u71 Z2003 71),Z3390,Z4154⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1345 u59 59),Z2679,Z3823⟩,⟨Z548,(R u32 Z1539 32),Z2829,Z3944⟩,⟨(R u1 Z804 1),(R Z1847 u108 108),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z4039 u109 109)⟩,⟨(R u6 Z1065 6),(R u44 Z2175 44),Z3509,(R u6 Z1065 6)⟩⟩,⟨⟨(R u70 Z278 70),(R u32 Z1393 32),Z2730,Z3860⟩,⟨Z633,Z1579,Z2847,Z3970⟩,⟨Z902,(R u6 Z1918 6),Z3295,Z4076⟩,⟨Z1110,(R u112 (R u106 Z2366 106) 112),Z3579,Z1110⟩⟩,⟨⟨(R u71 Z313 71),(R Z1450 u61 61),(R u50 Z2766 50),Z3884⟩,⟨Z686,(R u1 Z1653 1),Z2890,Z3992⟩,⟨Z945,Z1958,Z3331,Z4111⟩,⟨(R u71 Z1155 71),(R u112 Z2418 112),Z3639,(R u71 Z1155 71)⟩⟩⟩,⟨⟨⟨Z35,(R u90 Z1307 90),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3776⟩,⟨Z481,(R u90 Z1513 90),Z2809,Z3929⟩,⟨(R u32 Z742 32),Z1799,(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z4022 u107 107)⟩,⟨(R Z1027 u5 5),Z2023,Z3465,Z4158⟩⟩,⟨⟨Z188,(R (R Z1370 u89 89) u123 123),Z2690,Z3827⟩,⟨(R Z577 u108 108),(R u32 Z1544 32),Z2834,Z3950⟩,⟨(R (R Z840 u89 89) u113 113),Z1852,(R (R Z3237 u59 59) u61 61),Z4045⟩,⟨(R u6 Z1074 6),(R u44 Z2232 44),Z3519,(R u6 Z1074 6)⟩⟩,⟨⟨(R u7 Z286 7),(R u90 Z1404 90),(R (R Z2751 u113 113) u125 125),Z3866⟩,⟨(R u6 Z648 6),(R Z1584 u96 96),Z2856,Z3974⟩,⟨Z913,(R u6 Z1924 6),(R u112 Z3302 112),Z4084⟩,⟨(R u7 Z1120 7),(R u112 Z2371 112),Z3596,(R u7 Z1120 7)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1468,(R u50 Z2771 50),Z3898⟩,⟨(R u7 Z695 7),(R u50 Z1699 50),Z2906,Z4003⟩,⟨Z952,(R u7 Z1968 7),Z3341,(R Z4127 u107 107)⟩,⟨(R u32 Z1172 32),(R u112 Z2477 112),Z3661,(R u32 Z1172 32)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R u90 (R Z1319 u89 89) 90) u122 122),(R (R Z2616 u52 52) u59 59),Z3786⟩,⟨Z490,(R u90 Z1525 90),Z2813,Z3933⟩,⟨(R u112 Z769 112),(R u44 Z1810 44),Z3199,Z4028⟩,⟨Z1043,(R u112 Z2048 112),Z3471,Z4162⟩⟩,⟨⟨(R u6 Z256 6),Z1375,(R Z2695 u114 114),Z3832⟩,⟨Z587,Z1552,Z2838,Z3956⟩,⟨(R u50 Z858 50),(R Z1874 u5 5),(R (R Z3258 u123 123) u125 125),Z4065⟩,⟨(R u70 Z1091 70),(R (R Z2297 u41 41) u61 61),Z3553,(R u70 Z1091 70)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1411,Z2755,Z3875⟩,⟨(R u70 Z667 70),(R u32 Z1608 32),Z2863,Z3979⟩,⟨Z926,(R u70 Z1940 70),Z3317,Z4088⟩,⟨(R u7 Z1129 7),Z2393,Z3615,(R u7 Z1129 7)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z1479 u89 89) u125 125),Z2787,Z3906⟩,⟨Z709,(R (R Z1742 u97 97) u114 114),Z2911,Z4007⟩,⟨(R Z976 u52 52),(R u7 Z1978 7),Z3376,(R Z4131 u107 107)⟩,⟨Z1186,(R u112 (R Z2486 u108 108) 112),Z3690,Z1186⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1330,(R (R Z2644 u113 113) u123 123),Z3801⟩,⟨(R (R Z526 u73 73) u107 107),(R u32 Z1535 32),Z2820,Z3937⟩,⟨Z792,Z1832,(R (R Z3207 u122 122) u125 125),Z4033⟩,⟨(R Z1053 u69 69),(R u106 (R u105 Z2150 105) 106),Z3500,Z4166⟩⟩,⟨⟨(R u70 Z272 70),Z1383,Z2712,Z3839⟩,⟨Z599,Z1573,Z2843,(R Z3962 u109 109)⟩,⟨(R u90 Z882 90),(R (R (R Z1904 u69 69) u97 97) u109 109),(R (R Z3263 u123 123) u125 125),Z4072⟩,⟨(R u70 Z1099 70),Z2329,Z3572,(R u70 Z1099 70)⟩⟩,⟨⟨(R u71 Z309 71),Z1421,Z2761,Z3880⟩,⟨(R u70 Z674 70),(R (R u32 Z1613 32) u64 64),(R Z2883 u64 64),Z3985⟩,⟨Z935,(R u70 Z1947 70),Z3321,Z4107⟩,⟨(R u71 Z1148 71),Z2398,Z3620,(R u71 Z1148 71)⟩⟩,⟨⟨Z421,(R u32 Z1484 32),(R Z2800 u114 114),Z3912⟩,⟨(R u71 Z721 71),Z1758,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4011⟩,⟨Z1001,(R u71 Z1997 71),Z3384,(R Z4137 u109 109)⟩,⟨(R Z1213 u96 96),(R u57 (R u50 Z2496 50) 57),Z3719,(R Z1213 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z1235 57),(R u57 Z2506 57),Z3756⟩,⟨Z474,(R u32 Z1497 32),Z2806,(R Z3922 u109 109)⟩,⟨(R u71 Z730 71),Z1778,Z3158,Z4017⟩,⟨Z1019,(R u71 Z2004 71),Z3434,Z4155⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1346 u59 59),Z2681,Z3824⟩,⟨Z554,(R u32 Z1540 32),Z2830,Z3945⟩,⟨(R u65 Z821 65),(R Z1849 u108 108),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4042⟩,⟨(R u6 Z1067 6),(R u44 Z2179 44),Z3510,(R u6 Z1067 6)⟩⟩,⟨⟨(R u70 Z279 70),(R u32 Z1394 32),(R (R Z2747 u113 113) u125 125),Z3861⟩,⟨(R u6 Z635 6),(R Z1581 u96 96),Z2849,Z3971⟩,⟨Z903,(R u6 Z1920 6),(R u112 Z3296 112),Z4078⟩,⟨(R u7 Z1113 7),(R u112 (R u106 Z2367 106) 112),Z3589,(R u7 Z1113 7)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z1451 u61 61),Z2767,Z3885⟩,⟨(R u7 Z688 7),(R Z1661 u41 41),Z2891,(R Z3995 u107 107)⟩,⟨Z947,(R u7 Z1962 7),Z3333,Z4112⟩,⟨(R u71 Z1156 71),(R (R Z2434 u107 107) u109 109),Z3641,(R u71 Z1156 71)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u90 Z1312 90),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3778⟩,⟨Z484,(R u90 Z1514 90),Z2810,Z3930⟩,⟨(R u32 Z745 32),Z1800,(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z4023 u109 109)⟩,⟨Z1035,(R Z2033 u48 48),Z3467,Z4159⟩⟩,⟨⟨Z189,(R (R Z1371 u89 89) u123 123),Z2691,Z3828⟩,⟨(R Z578 u108 108),Z1547,Z2835,Z3951⟩,⟨Z845,Z1860,Z3245,Z4046⟩,⟨(R u6 Z1077 6),(R u44 Z2233 44),Z3521,(R u6 Z1077 6)⟩⟩,⟨⟨(R u7 Z287 7),(R u90 Z1405 90),(R (R Z2752 u113 113) u125 125),Z3868⟩,⟨(R u6 Z653 6),(R Z1585 u96 96),Z2857,Z3976⟩,⟨Z916,(R u6 Z1925 6),(R u112 Z3304 112),Z4085⟩,⟨(R u7 Z1122 7),(R u106 Z2372 106),Z3602,(R u7 Z1122 7)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z1476 u89 89) u125 125),Z2781,Z3902⟩,⟨(R u7 Z700 7),(R u50 Z1705 50),Z2908,Z4004⟩,⟨(R Z973 u52 52),(R u7 Z1971 7),Z3372,(R Z4128 u107 107)⟩,⟨Z1176,(R u112 (R Z2482 u108 108) 112),Z3663,Z1176⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R u90 (R Z1320 u89 89) 90) u122 122),(R (R Z2618 u52 52) u59 59),Z3787⟩,⟨Z493,(R u90 Z1526 90),Z2814,Z3934⟩,⟨(R u112 Z772 112),Z1812,Z3200,Z4029⟩,⟨Z1045,(R u112 Z2054 112),Z3472,Z4163⟩⟩,⟨⟨(R u6 Z257 6),(R u32 Z1380 32),(R Z2696 u114 114),Z3833⟩,⟨Z590,Z1553,Z2839,(R Z3959 u107 107)⟩,⟨(R Z866 u26 26),(R Z1875 u5 5),(R (R Z3259 u123 123) u125 125),(R Z4067 u107 107)⟩,⟨(R u70 Z1093 70),(R (R Z2299 u41 41) u61 61),Z3557,(R u70 Z1093 70)⟩⟩,⟨⟨(R u71 Z301 71),(R u90 Z1415 90),Z2757,Z3876⟩,⟨(R u70 Z668 70),(R (R u32 Z1609 32) u64 64),(R (R Z2880 u52 52) u64 64),Z3980⟩,⟨Z928,(R u70 Z1941 70),Z3318,Z4089⟩,⟨(R u7 Z1130 7),Z2394,Z3616,(R u7 Z1130 7)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z1480 u89 89) u125 125),Z2788,Z3909⟩,⟨(R u71 Z714 71),Z1746,(R u57 Z2927 57),Z4008⟩,⟨(R Z977 u52 52),(R u71 Z1991 71),Z3378,(R Z4134 u109 109)⟩,⟨Z1196,(R u112 (R Z2487 u108 108) 112),Z3696,Z1196⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1336,(R Z2645 u123 123),Z3803⟩,⟨Z527,(R u32 Z1536 32),Z2821,Z3938⟩,⟨(R u1 Z795 1),Z1837,(R (R Z3209 u122 122) u125 125),Z4034⟩,⟨(R Z1054 u69 69),(R u106 (R u105 Z2152 105) 106),Z3501,Z4167⟩⟩,⟨⟨(R u70 Z273 70),Z1384,(R Z2721 u61 61),Z3854⟩,⟨(R Z601 u5 5),Z1575,Z2844,Z3967⟩,⟨(R Z894 u114 114),Z1905,Z3291,Z4073⟩,⟨(R u70 Z1100 70),Z2337,Z3574,(R u70 Z1100 70)⟩⟩,⟨⟨(R u71 Z310 71),(R Z1426 u96 96),Z2762,Z3881⟩,⟨(R u70 Z676 70),(R u1 Z1644 1),(R (R Z2884 u52 52) u64 64),Z3986⟩,⟨Z937,(R u70 Z1950 70),Z3323,Z4108⟩,⟨(R u71 Z1150 71),Z2399,Z3625,(R u71 Z1150 71)⟩⟩,⟨⟨(R u90 Z459 90),(R u32 Z1485 32),(R Z2801 u114 114),Z3916⟩,⟨(R u71 Z723 71),Z1760,Z3096,Z4012⟩,⟨Z1002,(R u71 Z1999 71),Z3385,(R Z4138 u109 109)⟩,⟨(R u57 Z1229 57),(R u57 (R u50 Z2497 50) 57),Z3722,(R u57 Z1229 57)⟩⟩⟩⟩⟩
    have baseGood := init4 good
    have checked0 : Good4 f yy_bank0 := spliceBase (depth:=6) (n:=217) (p:=yy_prog0) (a:=yy_delta0) baseGood baseGood yy_ready0
    have checked1 : Good4 f yy_bank1 := spliceBase (depth:=6) (n:=217) (p:=yy_prog1) (a:=yy_delta1) baseGood checked0 yy_ready1
    exact refute (finish_target 6 217 checked1 yy_prog2 yy_ready2)
  · have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
    have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
    have u49 := (R u113 Z2488 113)
    have good : Claims4 f s2476096 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4022,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1093 70),(R u71 Z2000 71),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4158,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1375,(R u106 Z2362 106),Z3505⟩,⟨(R Z627 u69 69),(R u32 Z1543 32),Z2678,Z3787⟩,⟨(R u90 Z876 90),Z1799,Z2821,Z3931⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4045,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1130 7),(R u57 Z2083 57),Z3295⟩,⟨(R u106 Z460 106),Z1411,Z2401,Z3572⟩,⟨(R u70 Z674 70),(R Z1585 u96 96),(R (R Z2722 u49 49) u61 61),Z3833⟩,⟨Z931,Z1852,Z2849,Z3951⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4084,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1193,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3328⟩,⟨Z512,Z1468,Z2427,Z3620⟩,⟨(R u71 Z720 71),(R u113 (R u65 Z1676 65) 113),(R u50 Z2764 50),Z3873⟩,⟨Z1001,(R u6 Z1912 6),Z2897,Z3976⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4127,(R u7 Z296 7),(R u7 Z296 7)⟩,(R (R u90 (R Z1318 u89 89) 90) u122 122),Z2317,Z3388⟩,⟨(R Z578 u108 108),(R u90 Z1512 90),(R u121 (R u113 Z2532 113) 121),Z3719⟩,⟨Z792,Z1758,(R Z2802 u114 114),Z3904⟩,⟨Z1045,(R u70 Z1951 70),Z3158,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4028,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1100 70),Z2011,Z3245⟩,⟨⟨(R u1 Z379 1),Z4162,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1383,(R u112 (R u106 Z2367 106) 112),Z3512⟩,⟨(R u6 Z635 6),Z1550,Z2682,Z3801⟩,⟨Z900,Z1812,Z2832,Z3935⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4065,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1152 71),(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),(R u112 Z3302 112)⟩,⟨Z478,Z1421,(R u112 Z2411 112),Z3579⟩,⟨Z686,(R (R u32 Z1610 32) u64 64),Z2736,Z3840⟩,⟨Z942,Z1869,Z2855,Z3959⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4088,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1213 u96 96),(R u44 Z2231 44),Z3339⟩,⟨Z521,(R Z1478 u125 125),(R u112 Z2469 112),Z3641⟩,⟨(R u71 Z727 71),Z1693,Z2768,Z3877⟩,⟨Z1013,(R u6 Z1920 6),Z2908,Z3980⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4131,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1322,(R (R Z2327 u105 105) u125 125),Z3437⟩,⟨Z590,Z1517,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3739⟩,⟨(R u1 Z804 1),Z1769,Z2807,Z3910⟩,⟨(R u6 Z1060 6),(R u7 Z1967 7),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4033,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1110,Z2043,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u65 Z405 65),Z4166,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u32 Z1393 32),(R u106 Z2372 106),Z3524⟩,⟨(R u6 Z648 6),Z1572,Z2692,Z3824⟩,⟨Z907,Z1835,Z2836,Z3940⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4072,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1158,Z2170,Z3317⟩,⟨Z487,Z1440,(R u112 Z2415 112),Z3596⟩,⟨(R u7 Z695 7),(R u1 Z1644 1),(R Z2750 u125 125),Z3859⟩,⟨(R Z973 u52 52),Z1883,(R (R Z2881 u52 52) u64 64),Z3968⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4107,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u57 Z1232 57),Z2276,Z3375⟩,⟨Z527,(R u32 Z1483 32),(R u112 (R Z2484 u108 108) 112),Z3661⟩,⟨Z739,(R Z1715 u42 42),Z2782,Z3882⟩,⟨(R Z1027 u5 5),(R u70 Z1938 70),(R u57 Z2928 57),Z3986⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4137,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1345 u59 59),Z2339,Z3465⟩,⟨(R Z601 u5 5),Z1534,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3763⟩,⟨(R u113 (R u65 Z828 65) 113),Z1778,Z2811,Z3916⟩,⟨(R u6 Z1069 6),(R u7 Z1976 7),Z3200,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4039,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1122 7),(R u112 Z2054 112),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u106 Z451 106),(R u90 Z1404 90),Z2394,Z3550⟩,⟨(R u70 Z667 70),Z1578,(R Z2696 u114 114),Z3828⟩,⟨Z924,(R Z1847 u108 108),Z2840,Z3945⟩⟩,⟨⟨⟨Z189,Z4076,Z189,Z189⟩,(R u32 Z1174 32),Z2185,Z3321⟩,⟨Z504,(R Z1453 u61 61),Z2421,Z3615⟩,⟨(R u7 Z706 7),(R u1 Z1655 1),Z2757,Z3863⟩,⟨(R Z977 u52 52),Z1895,(R (R Z2885 u52 52) u64 64),Z3972⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4111,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u90 Z1307 90),Z2289,Z3382⟩,⟨Z564,Z1491,(R u121 (R u113 Z2525 113) 121),Z3689⟩,⟨(R Z761 u48 48),(R Z1742 u114 114),Z2793,Z3886⟩,⟨Z1035,(R u70 Z1946 70),Z3096,Z3992⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4154,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1370 u89 89) u123 123),(R u112 Z2358 112),Z3488⟩,⟨Z618,(R u32 Z1538 32),(R u113 Z2632 113),Z3780⟩,⟨(R u50 Z849 50),Z1789,Z2815,Z3927⟩,⟨(R u6 Z1077 6),(R u71 Z1991 71),(R Z3208 u125 125),Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4023,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1095 70),(R u71 Z2002 71),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4159,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u32 Z1380 32),Z2363,Z3508⟩,⟨(R Z628 u69 69),(R u32 Z1544 32),Z2679,Z3789⟩,⟨(R u90 Z882 90),Z1800,Z2823,Z3932⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4046,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1144 71),(R u106 Z2161 106),(R u112 Z3296 112)⟩,⟨(R u106 (R u90 Z463 90) 106),(R u90 Z1415 90),(R Z2404 u48 48),Z3574⟩,⟨(R u70 Z676 70),(R u32 Z1601 32),(R (R Z2725 u49 49) u61 61),Z3835⟩,⟨Z933,Z1860,Z2850,Z3952⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4085,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1196,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3331⟩,⟨Z513,(R Z1475 u89 89),Z2434,Z3629⟩,⟨(R u71 Z721 71),(R u65 Z1679 65),(R u50 Z2765 50),Z3874⟩,⟨Z1002,(R u6 Z1914 6),Z2902,Z3977⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4128,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R (R Z2323 u105 105) u125 125),Z3390⟩,⟨(R Z579 u108 108),(R u90 Z1513 90),(R (R u113 Z2537 113) u114 114),Z3722⟩,⟨(R u1 Z795 1),Z1760,(R Z2804 u114 114),Z3905⟩,⟨Z1048,Z1952,Z3178,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4029,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1102 70),Z2023,Z3246⟩,⟨⟨(R u1 Z385 1),Z4163,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1384,(R u112 (R u106 Z2368 106) 112),Z3515⟩,⟨(R u6 Z641 6),Z1552,Z2683,Z3803⟩,⟨Z902,Z1828,Z2833,Z3936⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4067,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1153 71),(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),(R u112 Z3304 112)⟩,⟨Z480,(R Z1426 u96 96),(R u112 Z2412 112),Z3589⟩,⟨(R u7 Z688 7),(R (R u32 Z1612 32) u64 64),(R u113 Z2738 113),Z3841⟩,⟨Z947,(R Z1874 u5 5),Z2856,Z3960⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4089,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1214 u96 96),(R u44 Z2232 44),Z3341⟩,⟨Z522,(R (R Z1479 u89 89) u125 125),(R u112 Z2477 112),Z3644⟩,⟨(R u71 Z729 71),(R u50 Z1696 50),(R u50 Z2770 50),Z3879⟩,⟨Z1019,(R u6 Z1921 6),Z2909,Z3981⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4134,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1336,(R (R Z2328 u105 105) u125 125),Z3441⟩,⟨Z593,(R u90 Z1525 90),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3746⟩,⟨(R u1 Z806 1),Z1774,Z2808,Z3911⟩,⟨(R u6 Z1063 6),(R u7 Z1968 7),(R (R Z3183 u58 58) u61 61),Z4008⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4034,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1116 7),(R u112 Z2045 112),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4167,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u32 Z1394 32),(R u106 Z2374 106),Z3531⟩,⟨(R u6 Z653 6),Z1573,Z2693,Z3825⟩,⟨Z913,Z1837,Z2837,Z3942⟩⟩,⟨⟨⟨Z161,Z4073,Z161,Z161⟩,Z1163,(R u44 Z2175 44),Z3318⟩,⟨Z490,(R Z1450 u61 61),(R u112 Z2416 112),Z3602⟩,⟨(R u7 Z697 7),(R u1 Z1647 1),Z2753,Z3860⟩,⟨(R Z974 u52 52),Z1884,(R Z2882 u52 52),Z3969⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4108,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1234 57),Z2280,Z3376⟩,⟨(R u44 Z545 44),(R u32 Z1484 32),(R u112 Z2485 112),Z3663⟩,⟨(R u32 Z742 32),(R u106 Z1721 106),Z2783,Z3883⟩,⟨Z1031,(R u70 Z1940 70),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),Z3987⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4138,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1346 u59 59),(R (R Z2351 u42 42) u48 48),Z3467⟩,⟨(R Z602 u5 5),(R u32 Z1535 32),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3775⟩,⟨(R u113 (R u65 Z834 65) 113),Z1780,Z2812,Z3919⟩,⟨(R u6 Z1071 6),(R u7 Z1977 7),(R (R Z3205 u122 122) u125 125),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4042,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1124 7),Z2060,Z3291⟩,⟨(R u106 Z454 106),(R u90 Z1405 90),Z2395,Z3553⟩,⟨(R u70 Z668 70),Z1579,(R Z2697 u114 114),Z3829⟩,⟨Z925,(R Z1849 u108 108),Z2841,Z3946⟩⟩,⟨⟨⟨Z190,Z4078,Z190,Z190⟩,(R u32 Z1178 32),(R Z2196 u59 59),Z3323⟩,⟨Z506,(R Z1454 u61 61),Z2422,Z3616⟩,⟨Z709,(R Z1661 u49 49),(R u50 Z2758 50),Z3864⟩,⟨Z993,(R Z1900 u69 69),Z2890,Z3973⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4112,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u90 Z1309 90),(R Z2297 u61 61),Z3384⟩,⟨Z565,(R u32 Z1496 32),(R u121 (R u113 Z2528 113) 121),Z3690⟩,⟨(R u112 Z772 112),Z1746,Z2794,Z3896⟩,⟨Z1037,(R u70 Z1947 70),(R (R (R Z3099 u108 108) u122 122) u123 123),Z3995⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4155,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1371 u89 89) u123 123),(R u112 Z2359 112),Z3491⟩,⟨Z619,(R u32 Z1539 32),(R u113 Z2633 113),Z3782⟩,⟨(R u50 Z858 50),Z1794,Z2817,Z3928⟩,⟨Z1079,(R u71 Z1993 71),(R (R Z3209 u122 122) u125 125),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4026,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1097 70),(R u71 Z2003 71),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4160,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u32 Z1381 32),Z2365,Z3509⟩,⟨(R Z630 u69 69),Z1547,Z2680,Z3791⟩,⟨(R Z894 u114 114),(R u44 Z1804 44),Z2824,Z3933⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4047,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1148 71),(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),(R u112 Z3298 112)⟩,⟨(R u106 (R u90 Z466 90) 106),(R u90 Z1416 90),(R u112 Z2409 112),Z3575⟩,⟨(R u70 Z677 70),(R u32 Z1608 32),(R (R Z2726 u49 49) u61 61),Z3837⟩,⟨Z935,Z1863,Z2853,Z3955⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4086,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1202,(R (R Z2221 u108 108) u123 123),Z3333⟩,⟨Z516,(R (R Z1476 u89 89) u125 125),(R u112 Z2463 112),Z3633⟩,⟨(R u71 Z723 71),(R u113 (R u65 Z1682 65) 113),(R u50 Z2766 50),Z3875⟩,⟨Z1003,(R u6 Z1915 6),Z2903,Z3978⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4129,(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R (R Z2325 u105 105) u125 125),Z3433⟩,⟨Z580,(R u90 Z1514 90),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3733⟩,⟨(R u1 Z798 1),Z1763,(R Z2805 u114 114),Z3906⟩,⟨(R Z1053 u69 69),(R u7 Z1962 7),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4030,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1103 70),(R Z2033 u48 48),Z3247⟩,⟨⟨(R u65 Z396 65),Z4164,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1385,(R u112 Z2369 112),Z3517⟩,⟨(R u6 Z642 6),Z1553,Z2690,Z3806⟩,⟨Z903,Z1831,Z2834,Z3937⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4068,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1155 71),(R (R u106 (R Z2168 u105 105) 106) u122 122),(R u112 Z3307 112)⟩,⟨Z481,Z1428,(R u112 Z2413 112),Z3591⟩,⟨(R u7 Z691 7),(R (R u32 Z1613 32) u64 64),(R u113 Z2739 113),Z3854⟩,⟨Z951,(R Z1875 u5 5),Z2859,Z3961⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4103,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u57 Z1229 57),(R u44 Z2233 44),Z3372⟩,⟨Z525,(R (R Z1480 u89 89) u125 125),(R u112 (R Z2482 u108 108) 112),Z3645⟩,⟨(R u71 Z730 71),(R u50 Z1699 50),(R u50 Z2771 50),Z3880⟩,⟨Z1022,(R u6 Z1923 6),Z2910,Z3982⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4135,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1339,Z2329,Z3443⟩,⟨Z596,(R u90 Z1526 90),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3756⟩,⟨(R u65 Z821 65),Z1775,Z2809,Z3912⟩,⟨(R u6 Z1065 6),(R u7 Z1971 7),(R (R Z3184 u58 58) u64 64),Z4009⟩⟩⟩,⟨⟨⟨⟨Z35,Z4036,Z35,Z35⟩,(R u7 Z1118 7),(R u112 Z2048 112),(R (R Z3260 u123 123) u125 125)⟩,⟨Z421,Z1395,Z2382,Z3545⟩,⟨(R u70 Z661 70),Z1575,(R Z2694 u114 114),Z3826⟩,⟨Z916,Z1841,Z2838,Z3943⟩⟩,⟨⟨⟨Z187,Z4074,Z187,Z187⟩,(R u32 Z1168 32),(R u44 Z2179 44),Z3319⟩,⟨Z493,(R Z1451 u61 61),(R u112 Z2418 112),Z3613⟩,⟨(R u7 Z700 7),(R u1 Z1649 1),(R u50 Z2754 50),Z3861⟩,⟨(R Z975 u52 52),Z1886,(R Z2883 u64 64),Z3970⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4109,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1235 57),Z2281,Z3378⟩,⟨Z548,(R u32 Z1485 32),(R u112 (R Z2486 u108 108) 112),Z3668⟩,⟨(R u32 Z745 32),(R u106 Z1724 106),Z2787,Z3884⟩,⟨Z1032,(R u70 Z1941 70),Z3052,Z3988⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4139,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1347 u59 59),(R u112 (R u106 Z2356 106) 112),Z3470⟩,⟨Z612,(R u32 Z1536 32),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3776⟩,⟨(R u113 (R u65 Z837 65) 113),Z1783,Z2813,Z3920⟩,⟨(R u6 Z1073 6),(R u7 Z1978 7),(R (R Z3206 u122 122) u125 125),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4043,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1127 7),(R u57 Z2076 57),Z3292⟩,⟨(R u106 (R u90 Z457 90) 106),Z1409,Z2396,Z3555⟩,⟨(R u70 Z670 70),(R Z1581 u96 96),Z2700,Z3830⟩,⟨Z926,(R Z1850 u108 108),Z2846,Z3949⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4080,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u32 Z1181 32),Z2214,Z3325⟩,⟨Z507,Z1456,Z2424,Z3617⟩,⟨(R u71 Z714 71),(R u65 Z1670 65),(R u50 Z2759 50),Z3866⟩,⟨Z998,(R Z1901 u69 69),Z2891,Z3974⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4123,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u90 Z1312 90),(R Z2299 u61 61),Z3385⟩,⟨(R Z576 u108 108),(R u32 Z1497 32),(R u121 (R u113 Z2529 113) 121),Z3696⟩,⟨(R u112 Z778 112),Z1752,(R Z2800 u114 114),Z3900⟩,⟨Z1039,(R u70 Z1949 70),(R (R (R Z3101 u108 108) u122 122) u123 123),Z3996⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4156,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1372 u89 89) u123 123),(R u106 Z2360 106),Z3495⟩,⟨Z622,(R u32 Z1540 32),Z2639,Z3784⟩,⟨(R Z866 u26 26),Z1795,Z2818,Z3929⟩,⟨(R u70 Z1089 70),(R u71 Z1997 71),Z3211,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4027,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1099 70),(R u71 Z2004 71),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4161,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u32 Z1382 32),(R u112 (R u106 Z2366 106) 112),Z3510⟩,⟨Z633,Z1549,Z2681,Z3792⟩,⟨Z898,(R u44 Z1810 44),Z2830,Z3934⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4063,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1150 71),(R (R u106 (R Z2165 u105 105) 106) u108 108),Z3301⟩,⟨Z474,(R u90 Z1417 90),(R u112 Z2410 112),Z3577⟩,⟨(R u70 Z679 70),(R (R u32 Z1609 32) u64 64),Z2730,Z3839⟩,⟨Z939,Z1866,Z2854,Z3956⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4087,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1210 u96 96),(R (R Z2222 u105 105) u123 123),Z3335⟩,⟨Z519,(R (R Z1477 u89 89) u125 125),(R u112 Z2464 112),Z3639⟩,⟨(R u71 Z726 71),(R u113 (R u65 Z1685 65) 113),Z2767,Z3876⟩,⟨Z1004,(R u6 Z1918 6),Z2906,Z3979⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4130,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R u90 Z1321 90) u122 122),(R Z2326 u125 125),Z3434⟩,⟨Z583,Z1516,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3735⟩,⟨(R u1 Z800 1),Z1768,Z2806,Z3909⟩,⟨Z1057,(R u7 Z1965 7),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4031,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1105,(R u112 Z2042 112),Z3257⟩,⟨⟨(R u65 Z399 65),Z4165,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u32 Z1392 32),(R u112 Z2371 112),Z3519⟩,⟨(R u6 Z647 6),Z1571,Z2691,Z3823⟩,⟨Z905,Z1832,Z2835,Z3938⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4071,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1156 71),(R (R (R u106 Z2169 106) u108 108) u122 122),(R Z3312 u96 96)⟩,⟨Z484,Z1429,(R u112 Z2414 112),Z3593⟩,⟨(R u7 Z694 7),Z1640,(R u113 Z2745 113),Z3858⟩,⟨Z952,Z1880,(R (R Z2880 u52 52) u64 64),Z3967⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4104,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u57 Z1231 57),(R u44 Z2243 44),Z3373⟩,⟨Z526,Z1481,(R u112 (R Z2483 u108 108) 112),Z3651⟩,⟨(R u71 Z732 71),(R u50 Z1705 50),Z2781,Z3881⟩,⟨(R Z1025 u5 5),(R u6 Z1925 6),Z2911,Z3985⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4136,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1344 u59 59),Z2337,Z3446⟩,⟨Z599,(R Z1531 u96 96),Z2594,Z3757⟩,⟨(R u65 Z824 65),Z1777,Z2810,Z3915⟩,⟨(R u6 Z1067 6),(R u7 Z1973 7),Z3199,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4038,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1120 7),(R u112 Z2051 112),(R Z3262 u123 123)⟩,⟨(R u90 Z450 90),(R u90 Z1403 90),Z2393,Z3546⟩,⟨(R u70 Z664 70),Z1576,(R Z2695 u114 114),Z3827⟩,⟨Z919,(R Z1846 u108 108),Z2839,Z3944⟩⟩,⟨⟨⟨Z188,Z4075,Z188,Z188⟩,(R u32 Z1172 32),Z2181,Z3320⟩,⟨Z503,(R Z1452 u61 61),Z2419,Z3614⟩,⟨(R u7 Z704 7),(R u1 Z1653 1),Z2755,Z3862⟩,⟨(R Z976 u52 52),Z1892,(R (R Z2884 u52 52) u64 64),Z3971⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4110,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1237 u26 26),Z2283,Z3380⟩,⟨Z556,Z1490,(R u112 (R Z2487 u108 108) 112),Z3670⟩,⟨(R u32 Z751 32),(R u106 Z1730 106),Z2788,Z3885⟩,⟨Z1034,(R u70 Z1944 70),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3991⟩⟩,⟨⟨⟨Z315,Z4153,Z315,Z315⟩,Z1354,(R u112 Z2357 112),Z3472⟩,⟨Z616,(R u32 Z1537 32),(R u113 Z2623 113),Z3778⟩,⟨Z845,Z1786,Z2814,Z3921⟩,⟨(R u6 Z1074 6),(R u71 Z1988 71),(R (R Z3207 u122 122) u125 125),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4044,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1129 7),(R u57 Z2081 57),(R u112 Z3293 112)⟩,⟨(R u90 Z459 90),Z1410,Z2398,Z3559⟩,⟨(R u70 Z673 70),(R Z1584 u96 96),(R (R Z2721 u49 49) u61 61),Z3832⟩,⟨Z929,(R Z1851 u108 108),Z2847,Z3950⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4081,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1186,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3327⟩,⟨Z510,Z1457,Z2425,Z3619⟩,⟨(R u71 Z717 71),(R u65 Z1673 65),(R u50 Z2760 50),Z3868⟩,⟨Z999,Z1905,Z2896,Z3975⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4126,(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R Z2302 u61 61),Z3386⟩,⟨(R Z577 u108 108),(R Z1506 u26 26),(R u121 (R u113 Z2531 113) 121),Z3716⟩,⟨(R Z786 u96 96),Z1754,(R Z2801 u114 114),Z3902⟩,⟨Z1041,(R u70 Z1950 70),(R (R (R Z3102 u108 108) u122 122) u123 123),Z3998⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4157,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1374 u89 89) u123 123),(R u106 Z2361 106),Z3501⟩,⟨Z625,(R u32 Z1541 32),(R Z2645 u123 123),Z3786⟩,⟨(R u90 Z873 90),Z1798,Z2820,Z3930⟩,⟨(R u70 Z1091 70),(R u71 Z1999 71),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4020⟩⟩⟩⟩⟩
    have baseGood := init4 good
    have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
    have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
    have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
    exact refute (finish_target 6 217 checked2 prog3 ready3)
