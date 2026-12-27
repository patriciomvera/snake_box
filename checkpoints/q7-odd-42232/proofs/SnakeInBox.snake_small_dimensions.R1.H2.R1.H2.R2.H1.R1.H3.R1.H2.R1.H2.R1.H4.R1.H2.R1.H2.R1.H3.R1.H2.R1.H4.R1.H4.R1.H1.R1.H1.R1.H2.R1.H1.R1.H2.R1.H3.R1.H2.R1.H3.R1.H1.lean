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
private def s2438096 : Store4 := (node (node (node (node (node (lf 286739) (lf 3557187619) (lf 136903762026649) (lf 3342667)) (node (lf 10268893331) (lf 851282596235411612) (lf 123709890896033) (lf 131957099724906)) (node (lf 53328528777241) (lf 1035941177416278210) (lf 7315742765) (lf 53328528777241)) (node (lf 92919941079177) (lf 16040714439) (lf 770110) (lf 92919941079177))) (node (node (lf 368669) (lf 12617949348) (lf 14967070875) (lf 3219847)) (node (lf 972865490711134356) (lf 17248542909) (lf 7181459523) (lf 972865490711134356)) (node (lf 11208532131) (lf 8560226109437932765320) (lf 7449960527) (lf 11208532131)) (node (lf 1053937981860438178) (lf 123709085556937) (lf 3211529) (lf 1053937981860438178))) (node (node (lf 1812127763) (lf 104465886920854) (lf 121510733455517) (lf 102266661453876)) (node (lf 4093911069) (lf 13624713411) (lf 130857454854310) (lf 4093911069)) (node (lf 99517413531813) (lf 6241755211) (lf 62129789599792) (lf 99517413531813)) (node (lf 8707709976289488486564) (lf 50583239802900) (lf 3211543) (lf 8707709976289488486564))) (node (node (lf 10182981046451145187346) (lf 34638576115739) (lf 15101321375) (lf 131953878499386)) (node (lf 6375596059) (lf 112163609419970) (lf 1080992019110232232) (lf 6375596059)) (node (lf 127005338443943) (lf 1695823) (lf 811059) (lf 127005338443943)) (node (lf 16040452263) (lf 14899789974) (lf 3178801) (lf 16040452263)))) (node (node (node (lf 1597587) (lf 3691405331) (lf 9150593986187708924056) (lf 3244381)) (node (lf 100615985488019) (lf 4228341791) (lf 8302034753247350751392) (lf 100615985488019)) (node (lf 123705863954585) (lf 360328107062231048) (lf 132507057873101) (lf 123705863954585)) (node (lf 1044931881915957412) (lf 62128917192783) (lf 17248952545) (lf 1044931881915957412))) (node (node (lf 1679517) (lf 103366241058964) (lf 53332555817037) (lf 123155503644696)) (node (lf 50031738724379) (lf 140750240579760) (lf 7315431461) (lf 50031738724379)) (node (lf 1351717) (lf 58829979623499) (lf 110620845065368920025317422) (lf 1351717)) (node (lf 3288703013) (lf 1008921229322191048) (lf 3244301) (lf 3288703013))) (node (node (lf 10134659219) (lf 66524279136309) (lf 995415378645057692) (lf 131953475846196)) (node (lf 10805813403) (lf 46734412128323) (lf 136905372803303) (lf 10805813403)) (node (lf 56627600613411) (lf 7315529805) (lf 141303419363561) (lf 56627600613411)) (node (lf 4228243499) (lf 119311307415701) (lf 3277083) (lf 4228243499))) (node (node (lf 117108525703317) (lf 855787295844155546) (lf 1843297) (lf 119860995244116)) (node (lf 10805829787) (lf 1630279) (lf 61030211084363) (lf 10805829787)) (node (lf 127005875298467) (lf 7449747535) (lf 141303956185305) (lf 127005875298467)) (node (lf 1369121227842879528) (lf 14564368537) (lf 3277117) (lf 1369121227842879528)))) (node (node (node (lf 40134926082057) (lf 31339638579237) (lf 52232909905947) (lf 3342687)) (node (lf 819742003801809042) (lf 12819325111) (lf 9445746396616225063072) (lf 819742003801809042)) (node (lf 15100813465) (lf 128106595147973) (lf 130307833036972) (lf 15100813465)) (node (lf 58827831877675) (lf 62128917192777) (lf 3195139) (lf 58827831877675))) (node (node (lf 1433759) (lf 279253966913945638) (lf 53332555767885) (lf 100066832859176)) (node (lf 837756402579759250) (lf 140750106263712) (lf 7248314404) (lf 837756402579759250)) (node (lf 29140078370853) (lf 12175328513094859710530) (lf 132507192058063) (lf 29140078370853)) (node (lf 7315365933) (lf 5704933395) (lf 3162383) (lf 7315365933))) (node (node (lf 1220629) (lf 31339638497305) (lf 6510338079) (lf 116560447045686)) (node (lf 12684894365) (lf 5167980613) (lf 136904835915945) (lf 12684894365)) (node (lf 56628540203047) (lf 14027432139) (lf 141303419314353) (lf 56628540203047)) (node (lf 7449600047) (lf 120960776315028) (lf 3178789) (lf 7449600047))) (node (node (lf 954848893111279762) (lf 1423171021246398492) (lf 53332622835744) (lf 123159932829786)) (node (lf 10671579287) (lf 13490512067) (lf 495455339820105770) (lf 10671579287)) (node (lf 1035927981128999074) (lf 7449731143) (lf 16712007896) (lf 1035927981128999074)) (node (lf 132503030849705) (lf 16711885001) (lf 3350935) (lf 132503030849705)))) (node (node (node (lf 110512261243017) (lf 270246767524986900) (lf 414381199000682522) (lf 3309935)) (node (lf 252219172996694024) (lf 12819292319) (lf 811043) (lf 252219172996694024)) (node (lf 2886000675) (lf 128107668906181) (lf 7584211047) (lf 2886000675)) (node (lf 96218878664867) (lf 123709085573325) (lf 3293443) (lf 96218878664867))) (node (node (lf 1204243) (lf 105015642742935) (lf 123709890978005) (lf 123156577386536)) (node (lf 1946378261) (lf 6644342851) (lf 56631426072614) (lf 1946378261)) (node (lf 10773132750418941878306) (lf 129206375243971) (lf 1080995317913600174) (lf 10773132750418941878306)) (node (lf 15906250925) (lf 1744981) (lf 3293455) (lf 15906250925))) (node (node (lf 29139004497941) (lf 1531963) (lf 15101321435) (lf 136351656640566)) (node (lf 4228128799) (lf 112713432342723) (lf 132506789159081) (lf 4228128799)) (node (lf 96218610196643) (lf 14832771277) (lf 9445818464107209818288) (lf 96218610196643)) (node (lf 11745452199) (lf 14899937478) (lf 3309863) (lf 11745452199))) (node (node (lf 1252017190694215698) (lf 103916399665325) (lf 123710025212065) (lf 1835104)) (node (lf 14966579351) (lf 15503794375) (lf 1071986469458493610) (lf 14966579351)) (node (lf 252227970163589156) (lf 16040730831) (lf 15705260218) (lf 252227970163589156)) (node (lf 16174686377) (lf 136904298930389) (lf 3227975) (lf 16174686377))))) (node (node (node (node (lf 548899) (lf 3557187603) (lf 136904298930377) (lf 3178833)) (node (lf 100615985504407) (lf 1564735) (lf 141302345474209) (lf 1917034)) (node (lf 1297054836638056472) (lf 1646665) (lf 7584194637) (lf 1297054836638056472)) (node (lf 128104447402149) (lf 16040845519) (lf 141303956250849) (lf 128104447402149))) (node (node (lf 630813) (lf 12617949332) (lf 999920078253801626) (lf 92369177608216)) (node (lf 972861642219094152) (lf 17248542881) (lf 7181459491) (lf 972861642219094152)) (node (lf 11476967587) (lf 8560262138234951729288) (lf 7449960495) (lf 11476967587)) (node (lf 1417261) (lf 132505178579145) (lf 3227913) (lf 1417261))) (node (node (lf 5570224147) (lf 104465886920854) (lf 123709890928845) (lf 116560312827956)) (node (lf 4093878293) (lf 111063963566275) (lf 1071984270166769830) (lf 4093878293)) (node (lf 94569275629730) (lf 7315497035) (lf 62129655382064) (lf 94569275629730)) (node (lf 3288719399) (lf 46734747664404) (lf 3227927) (lf 3288719399))) (node (node (lf 99516071190675) (lf 279256166205636650) (lf 14967070927) (lf 136351925076026)) (node (lf 4228112407) (lf 116561655931074) (lf 1117020816129196200) (lf 4228112407)) (node (lf 127005875314855) (lf 5436465227) (lf 679987) (lf 127005875314855)) (node (lf 16040583343) (lf 15101272277) (lf 3211569) (lf 16040583343)))) (node (node (node (lf 1597603) (lf 3959840803) (lf 1794139) (lf 3277149)) (node (lf 10671546515) (lf 4228309039) (lf 9445746397716005191840) (lf 10671546515)) (node (lf 15100813471) (lf 40136872591368) (lf 132507057873069) (lf 15100813471)) (node (lf 1044928033423917192) (lf 53331750395977) (lf 141303889133792) (lf 1044928033423917192))) (node (node (lf 1679533) (lf 1499191) (lf 53332555816989) (lf 136349643374616)) (node (lf 50031738740763) (lf 140750240579744) (lf 7248560196) (lf 50031738740763)) (node (lf 29139809902627) (lf 58829979639883) (lf 132507192090855) (lf 29139809902627)) (node (lf 4094042157) (lf 1080987069898670284) (lf 3260685) (lf 4094042157))) (node (node (lf 10403094675) (lf 31339772715033) (lf 1826911) (lf 136351522422836)) (node (lf 10537361557) (lf 5167947843) (lf 132506789404873) (lf 10537361557)) (node (lf 56628003282983) (lf 6241755205) (lf 132507191877809) (lf 56628003282983)) (node (lf 7449468971) (lf 121510330671253) (lf 3178785) (lf 7449468971))) (node (node (lf 117110136316053) (lf 1548349) (lf 53332555735073) (lf 123159530176596)) (node (lf 10805829783) (lf 56629748359235) (lf 61030211084331) (lf 10805829783)) (node (lf 127005875364007) (lf 6375989323) (lf 140754200363224) (lf 127005875364007)) (node (lf 1369155862660497452) (lf 15101272265) (lf 3309885) (lf 1369155862660497452)))) (node (node (node (lf 145138219417609) (lf 29140480991253) (lf 423388948615282762) (lf 3244397)) (node (lf 1253401) (lf 12819325103) (lf 843875) (lf 1253401)) (node (lf 1008894837821505688) (lf 128106595147913) (lf 1957999) (lf 1008894837821505688)) (node (lf 58827831861283) (lf 12396716465226540220488) (lf 3219847) (lf 58827831861283))) (node (node (lf 1695903) (lf 279253966913945622) (lf 53332555767837) (lf 102265856147496)) (node (lf 981871590655615122) (lf 4765294659) (lf 1892455) (lf 981871590655615122)) (node (lf 3020234789) (lf 113813212455107) (lf 132507192058031) (lf 3020234789)) (node (lf 11879686315) (lf 6107586627) (lf 3211535) (lf 11879686315))) (node (node (lf 29138736029715) (lf 66524279119913) (lf 6376087631) (lf 126456051843126)) (node (lf 12684861589) (lf 5704851525) (lf 128108608430249) (lf 12684861589)) (node (lf 10846928735012546469922) (lf 13758980293) (lf 9445818464107210014928) (lf 10846928735012546469922)) (node (lf 11879702699) (lf 118761551593620) (lf 3227941) (lf 11879702699))) (node (node (lf 1237015) (lf 12685107381) (lf 53332488618016) (lf 136354072559706)) (node (lf 12819095707) (lf 127007083520195) (lf 486447590205374506) (lf 12819095707)) (node (lf 1035927981531652258) (lf 7449862223) (lf 1925339) (lf 1035927981531652258)) (node (lf 16174686383) (lf 14564270233) (lf 3342661) (lf 16174686383)))) (node (node (node (lf 11275534473) (lf 252230719546621972) (lf 423388398255423514) (lf 3342703)) (node (lf 252219172996677640) (lf 105015911309471) (lf 7181492323) (lf 252219172996677640)) (node (lf 3422871587) (lf 128106595131529) (lf 7584211023) (lf 3422871587)) (node (lf 102816082665643) (lf 132505178595533) (lf 3326211) (lf 102816082665643))) (node (node (lf 1543675923) (lf 12752183462) (lf 123709890977997) (lf 136350717116456)) (node (lf 4093878299) (lf 5033746499) (lf 128108608413863) (lf 4093878299)) (node (lf 95119098552483) (lf 1053955576194228418) (lf 1974385) (lf 95119098552483)) (node (lf 12684992677) (lf 46734814781461) (lf 3326223) (lf 12684992677))) (node (node (lf 46731190542357) (lf 34638710399019) (lf 123710025195727) (lf 1490998)) (node (lf 6375612447) (lf 117111478853827) (lf 136904835670185) (lf 6375612447)) (node (lf 100616656707747) (lf 14832738501) (lf 9445818464106941382832) (lf 100616656707747)) (node (lf 12819226795) (lf 14899937430) (lf 3195179) (lf 12819226795))) (node (node (lf 1252030385236402194) (lf 103916399665309) (lf 141302345490641) (lf 128658296356966)) (node (lf 14966841503) (lf 13893165251) (lf 1941613) (lf 14966841503)) (node (lf 252224121671548936) (lf 13893198023) (lf 7449862207) (lf 252224121671548936)) (node (lf 1080961229026328744) (lf 123709622493337) (lf 3342663) (lf 1080961229026328744))))) (node (node (node (node (lf 141841429446674) (lf 3959873587) (lf 123709622395033) (lf 3211601)) (node (lf 10671562903) (lf 4228341815) (lf 123709622460577) (lf 1966192)) (node (lf 1297089471455674396) (lf 44535120453641) (lf 7584194605) (lf 1297089471455674396)) (node (lf 128104984289445) (lf 8781650092566125297862) (lf 17249018097) (lf 128104984289445))) (node (node (lf 147339658756124) (lf 12148048020) (lf 1810525) (lf 100065759117336)) (node (lf 972865490711134344) (lf 17248526497) (lf 7315677221) (lf 972865490711134344)) (node (lf 11476983971) (lf 8560262142083443769480) (lf 7449927759) (lf 11476983971)) (node (lf 3020251173) (lf 132506252353741) (lf 3178765) (lf 3020251173))) (node (node (lf 3422773267) (lf 31339772813353) (lf 123709890928797) (lf 119858847760436)) (node (lf 6241361941) (lf 1613893) (lf 127558852591782) (lf 6241361941)) (node (lf 1368103) (lf 5436448837) (lf 141303419363565) (lf 1368103)) (node (lf 7449485359) (lf 50583239688212) (lf 3277079) (lf 7449485359))) (node (node (lf 117110136283283) (lf 279256166205636634) (lf 14967070879) (lf 1523770)) (node (lf 6375596055) (lf 116561924366530) (lf 1117024664621220008) (lf 6375596055)) (node (lf 100617059360931) (lf 5436465223) (lf 6577340466) (lf 100617059360931)) (node (lf 8781505959783715651750) (lf 14564368585) (lf 3244337) (lf 8781505959783715651750)))) (node (node (node (lf 13020446866) (lf 3959840787) (lf 52233044189211) (lf 3342685)) (node (lf 12282159251) (lf 4228309023) (lf 9445746397716005126304) (lf 12282159251)) (node (lf 10805813401) (lf 43985364631560) (lf 131957302051020) (lf 10805813401)) (node (lf 1044931881915957384) (lf 62127843418185) (lf 3162371) (lf 1044931881915957384))) (node (node (lf 13691617436) (lf 34638307680295) (lf 51133398294605) (lf 1245208)) (node (lf 10404224882845128286226) (lf 1153025970829394080) (lf 7248560164) (lf 10404224882845128286226)) (node (lf 2751766563) (lf 58829979607107) (lf 132507192090831) (lf 2751766563)) (node (lf 7315267629) (lf 6107603027) (lf 3293453) (lf 7315267629))) (node (node (lf 10403111059) (lf 66524279136297) (lf 6510338139) (lf 1474612)) (node (lf 12684861595) (lf 5704818755) (lf 132506789404841) (lf 12684861595)) (node (lf 56628540153895) (lf 7315497029) (lf 141303419347177) (lf 56628540153895)) (node (lf 4228243495) (lf 120960776315076) (lf 3211553) (lf 4228243495))) (node (node (lf 117110136348821) (lf 33539064504365) (lf 53332622934096) (lf 136353669906516)) (node (lf 12819112095) (lf 1468216364308684866) (lf 61030076801067) (lf 12819112095)) (node (lf 819750800968704162) (lf 7449731147) (lf 17181909224) (lf 819750800968704162)) (node (lf 11879702701) (lf 16711950553) (lf 3277119) (lf 11879702701)))) (node (node (node (lf 145140366901257) (lf 33538661720085) (lf 423388948615282714) (lf 3342701)) (node (lf 252219172996694036) (lf 12819325087) (lf 876643) (lf 252219172996694036)) (node (lf 2617548835) (lf 119311039013061) (lf 62129856929895) (lf 2617548835)) (node (lf 10994520702001000833058) (lf 12396716473473078771788) (lf 3227907) (lf 10994520702001000833058))) (node (node (lf 1695919) (lf 252231819058266134) (lf 12839366271999406604316) (lf 116559507521576)) (node (lf 981886983952629915) (lf 5033730115) (lf 60480052543558) (lf 981886983952629915)) (node (lf 3557105701) (lf 120410416455883) (lf 131407411994831) (lf 3557105701)) (node (lf 11611234469) (lf 6107586579) (lf 3244303) (lf 11611234469))) (node (node (lf 46730922074131) (lf 66524279119897) (lf 6376087583) (lf 128655075131446)) (node (lf 14832607389) (lf 5704884293) (lf 136905372803273) (lf 14832607389)) (node (lf 10847144907794660253730) (lf 15906480331) (lf 9445818464107210014896) (lf 10847144907794660253730)) (node (lf 11879702695) (lf 120960574849172) (lf 3211559) (lf 11879702695))) (node (node (lf 30238247673875) (lf 12685107373) (lf 123710025212113) (lf 1785946)) (node (lf 14966579355) (lf 13893181639) (lf 495454789460115498) (lf 14966579355)) (node (lf 1384489) (lf 14027448523) (lf 1925307) (lf 1384489)) (node (lf 11879686313) (lf 16711884953) (lf 3162439) (lf 11879686313)))) (node (node (node (lf 13423018121) (lf 270245118056103956) (lf 122610379350219) (lf 3252619)) (node (lf 88520954929301) (lf 860289795624386718) (lf 6913024067) (lf 88520954929301)) (node (lf 6644097059) (lf 8560262142083443769540) (lf 7584210991) (lf 6644097059)) (node (lf 102815948431523) (lf 132505178595529) (lf 3350935) (lf 102815948431523))) (node (node (lf 1812111379) (lf 12752183446) (lf 123709890977949) (lf 1376296)) (node (lf 6241361947) (lf 5570617411) (lf 131407143297191) (lf 6241361947)) (node (lf 99517145063587) (lf 1053962173398221003) (lf 62129856946257) (lf 99517145063587)) (node (lf 15906218149) (lf 51132995510293) (lf 3195157) (lf 15906218149))) (node (node (lf 46732801155093) (lf 34638710399003) (lf 123710025195679) (lf 126456320278586)) (node (lf 2080595991) (lf 117111747289283) (lf 1117024664621465800) (lf 2080595991)) (node (lf 127004935774371) (lf 15906480325) (lf 9445818463007429755056) (lf 127004935774371)) (node (lf 16040452267) (lf 14497136790) (lf 3244331) (lf 16040452267))) (node (node (lf 87421443301523) (lf 12685058221) (lf 123710025113761) (lf 131956831289446)) (node (lf 1318945) (lf 15503777987) (lf 7584194667) (lf 1318945)) (node (lf 252227970163589128) (lf 14966972619) (lf 901214) (lf 252227970163589128)) (node (lf 3691421747) (lf 136903762026697) (lf 3195211) (lf 3691421747))))) (node (node (node (node (lf 1335443) (lf 3691405347) (lf 136903761928345) (lf 3277139)) (node (lf 12282175639) (lf 4228341807) (lf 9445746397716005191888) (lf 2031736)) (node (lf 10805829785) (lf 43985364631620) (lf 13429734148749316948012) (lf 10805829785)) (node (lf 792726454291169416) (lf 1712209) (lf 17249018081) (lf 792726454291169416))) (node (node (lf 1417373) (lf 103366241058964) (lf 53332555817045) (lf 116558433779736)) (node (lf 972865490711117960) (lf 104466222547104) (lf 6644342821) (lf 972865490711117960)) (node (lf 93469629776035) (lf 8560262142083443753096) (lf 7449927727) (lf 93469629776035)) (node (lf 4094009387) (lf 132506252353737) (lf 3195149) (lf 4094009387))) (node (node (lf 5570256915) (lf 31339772813337) (lf 1008927827197264028) (lf 123157382692916)) (node (lf 6241624093) (lf 4899512387) (lf 130857387475110) (lf 6241624093)) (node (lf 30239321546787) (lf 6241787981) (lf 132507192107217) (lf 30239321546787)) (node (lf 3154468903) (lf 121510599237829) (lf 3195163) (lf 3154468903))) (node (node (lf 99516339658901) (lf 279255615845777434) (lf 1008928926708908190) (lf 1638472)) (node (lf 6375858207) (lf 116561924391109) (lf 1925227) (lf 6375858207)) (node (lf 127005338427555) (lf 6376005711) (lf 2039929) (lf 127005338427555)) (node (lf 1450033) (lf 16711885013) (lf 3309873) (lf 1450033)))) (node (node (node (lf 1122313) (lf 1482805) (lf 52232909905995) (lf 3318163)) (node (lf 12282224791) (lf 11732412989545260630046) (lf 9445746397715736690848) (lf 12282224791)) (node (lf 15100813469) (lf 43985364615176) (lf 131957302050988) (lf 15100813469)) (node (lf 1044931881915941000) (lf 62128917192781) (lf 3187075) (lf 1044931881915941000))) (node (node (lf 148439304618014) (lf 34638307581975) (lf 51133398294557) (lf 98967321215016)) (node (lf 10404368998033204142098) (lf 140750240481440) (lf 6577225764) (lf 10404368998033204142098)) (node (lf 3557072931) (lf 12175256455500821782594) (lf 132507192090799) (lf 3557072931)) (node (lf 7315234853) (lf 5704933443) (lf 3326221) (lf 7315234853))) (node (node (lf 84672462880915) (lf 66524279136281) (lf 6510338127) (lf 102266795671606)) (node (lf 10805813397) (lf 46734412161093) (lf 136904835915977) (lf 10805813397)) (node (lf 56628540137507) (lf 7315628109) (lf 141303419314385) (lf 56628540137507)) (node (lf 7449468967) (lf 990910679573102740) (lf 3277089) (lf 7449468967))) (node (node (lf 810733705035423890) (lf 33539064504349) (lf 53332622934048) (lf 1736788)) (node (lf 14966595743) (lf 1468229558850871362) (lf 495455339820105802) (lf 14966595743)) (node (lf 1035923583082487970) (lf 6375989319) (lf 17181909208) (lf 1035923583082487970)) (node (lf 11879702697) (lf 15101272217) (lf 3309887) (lf 11879702697)))) (node (node (node (lf 145140367032329) (lf 270246767524986916) (lf 423388948615217178) (lf 3285391)) (node (lf 252215324504653832) (lf 12819292335) (lf 811075) (lf 252215324504653832)) (node (lf 2885984291) (lf 128107132035269) (lf 7584211051) (lf 2885984291)) (node (lf 10994736874783114616866) (lf 114912858317001) (lf 3260675) (lf 10994736874783114616866))) (node (node (lf 13825851550) (lf 279253416822489110) (lf 12839366271999003951132) (lf 119858042454056)) (node (lf 2214830107) (lf 5570601027) (lf 60480052543526) (lf 2214830107)) (node (lf 3557138469) (lf 120410282221763) (lf 131407411994799) (lf 3557138469)) (node (lf 11879686309) (lf 12470404363979179180050) (lf 3260687) (lf 11879686309))) (node (node (lf 46732801122323) (lf 66524279021593) (lf 12913153249393756454942) (lf 131953610063926)) (node (lf 1302559) (lf 11953868503918762827842) (lf 136905372803241) (lf 1302559)) (node (lf 10847144912193109418018) (lf 14027432133) (lf 8892402629997261095088) (lf 10847144912193109418018)) (node (lf 12819243183) (lf 14966907031) (lf 3227943) (lf 12819243183))) (node (node (lf 30238650343447) (lf 12685107357) (lf 141302345490653) (lf 136354475212896)) (node (lf 12819095703) (lf 127007486189767) (lf 15906726059) (lf 12819095703)) (node (lf 2066251531580122365960) (lf 14966989007) (lf 1794235) (lf 2066251531580122365960)) (node (lf 16174686381) (lf 123709622493385) (lf 3211591) (lf 16174686381)))) (node (node (node (lf 13423149193) (lf 270246767524872212) (lf 14967087323) (lf 3187075)) (node (lf 84122774184073) (lf 12819341473) (lf 6913024035) (lf 84122774184073)) (node (lf 3615787041520735256611) (lf 7969930299079227113608) (lf 7449960551) (lf 3615787041520735256611)) (node (lf 837765199746654370) (lf 132506252353743) (lf 3178761) (lf 837765199746654370))) (node (node (lf 5570207763) (lf 12282282134) (lf 121510733455565) (lf 100067638165556)) (node (lf 2214830101) (lf 13356277955) (lf 130857454854342) (lf 2214830101)) (node (lf 99517413499043) (lf 5167996997) (lf 62129789829200) (lf 99517413499043)) (node (lf 15906349229) (lf 50583239802948) (lf 3227925) (lf 15906349229))) (node (node (lf 46732801187861) (lf 34638576115755) (lf 15101321423) (lf 128655343566906)) (node (lf 4228112411) (lf 117111747322053) (lf 1117024664621465768) (lf 4228112411)) (node (lf 100617059377319) (lf 15906611405) (lf 811091) (lf 100617059377319)) (node (lf 12819226791) (lf 122060287819926) (lf 3309867) (lf 12819226791))) (node (node (lf 100615582834835) (lf 12685058205) (lf 141302345490593) (lf 1884262)) (node (lf 53328528793625) (lf 15503843527) (lf 7315742797) (lf 53328528793625)) (node (lf 252227970163572744) (lf 14966972615) (lf 901182) (lf 252227970163572744)) (node (lf 3959857203) (lf 119311307448473) (lf 3293515) (lf 3959857203))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x892344c06b07a5 0x21c1ee468b827a 0x1a3e2d9802e8d1b 0xbc2c886210b65) (w 0x53c0a88691800a 0x1a5617c83d88d27 0x180a34bc2850afd 0x169234cc5b10c3e)) (q (w 0x1a6e012858d0c3e 0x1634002469d800a 0x169e2c985a68b1b 0x16ce2d9869f804a) (w 0x1a6a350c3f307b9 0x1234dc005026e 0x53411846a38b22 0x1a9e16284ae8d4b))) (q (q (w 0xda354c49509e9 0x14c401b46ab83c6 0x125427e84f08d5b 0xe061c086aa8d5f) (w 0x12355c3e707b5 0x1ac62c98591092e 0xb2359c3ad0ac9 0x124c256427d84fa)) (q (w 0x1ade16984ae8d6b 0x17e235cc3e507b9 0xbe426245f98c3a 0x1af62c2856c8d77) (w 0x1ae235fc55f095d 0x18742eb46c185f2 0x1b0e24984ae8baf 0xac2362c5190afd)))) (q (q (q (w 0x11941f046c783f2 0x1b2e0b1823e8d93 0x1602366c44b07b5 0xf9c2b746cf889a) (w 0x1b4e1f385708da3 0x1b561f685870ad5 0xf3236bc1230341 0x7e415746d985ba)) (q (w 0xcce19982c28db7 0x15fa2e3c6210b8d 0xf3236ec58106e6 0xbe41ef46df85be) (w 0x1b8e26a856a8dc3 0x15f2372c45907b5 0xda42be46e78896 0x1ba6227847106d3))) (q (q (w 0x12fa375c1df006d 0x58c26046ed85f2 0x1bc6148823c8ddf 0x1bce2498519096d) (w 0x12d237ac4930971 0x1be628c86f78926 0x15f237dc5250af9 0x7f410d46fd8a32)) (q (w 0xc2617483088dff 0xf0a380c2bf0601 0xe4423847038ac6 0xbc2ce85ba8e0b) (w 0xa9a2ddc6110b3b 0x9cc110461183f2 0xda61b383688e0f 0xa3c2db86170bd9))))) (q (q (q (q (w 0xfd42b745ed805e 0x1c2e0a284c08e13 0x1602386c145098d 0x14c425f470f8506) (w 0x1c4e17a83de8e23 0x144c2bf471588be 0x5640c54717898e 0x1c6e0fc82a88e33)) (q (w 0xf7238ec5130af9 0x14cc356471f85f2 0x1c8622f84868d5b 0x1ada391c3e907b9) (w 0x4404d47258abe 0xb92394c2510e4f 0xbfc388472b86b6 0x14cc0b384c08e23))) (q (q (w 0x1cbe0b1818c8e5b 0xb92398c1210449 0x1a82399c2c106a6 0x183c30c46a1810e) (w 0x186601785290b72 0x86239ac2d30955 0x163c2c6473780ba 0x163e02e83c08b1b)) (q (w 0x12fa2d2c5a50049 0x147c25b473989a6 0x1cf602c82188e77 0x13d42788343065d) (w 0x16ce2d9802e89eb 0x164e2c982cd0d45 0x1a8e1c885170a7d 0x12aa2c8c6210b21)))) (q (q (q (w 0x12aa39fc49509fa 0x1d0624a84ff05aa 0x1d0e1d783b10d39 0x15fa3a2c3910a7d) (w 0x147c25a47478506 0x1d2e24a84ac8e93 0x13123a6c5170af9 0x5a4263474f82d2)) (q (w 0x1d4e16983be8ea3 0x87a3aac1350435 0x53c25b4757826a 0x21c05247598926) (w 0x1d761c8846c8eb7 0x86a3afc14d096d 0xfc42b8476180ba 0x1d9627d84aa8ec7))) (q (q (w 0xf4a3b3c1350d69 0x21c3914769858a 0x1da602887688e47 0x29a3b5c2f909bd) (w 0xa142c0476d80d6 0x1dc628f857c8edf 0x1d2a2dac5b5005d 0xeb43a9477389fa)) (q (w 0x1dde141823a8eeb 0xc1a3bcc15d0981 0xb4c1e2430785a6 0x1df61f286948ef7) (w 0x12e23bfc5850add 0x14142564781828a 0x1e160ff82168f07 0x16c23c3c2c10675)))))) (q (q (q (q (q (w 0x125433d45b18c3e 0xf9c1e847898926 0x15b626b856c8f17 0x8f23c6c4930e69) (w 0x1c23c7c2990106 0x34e112822101a6 0x90a3c8c2a10475 0xa14132479382d2)) (q (w 0x58c11d4265840a 0x17d630f85f48f2b 0x1436286802b0a1d 0x514287c493096d) (w 0x16241d3855a8c3f 0x1e6626d87628f2f 0x1e6e07480c90225 0xfac3cec44b07b1))) (q (q (w 0x1e86226857c8f3f 0xe4e1c98699005d 0xbb234cc44d0ee1 0x12d42b287a3857a) (w 0x169c2f147a58926 0x122d3c1e9004a 0xbe439c45918b22 0xba43ce857c8f4f)) (q (w 0x1ea61f6856e8f3b 0x16b23d5c55f0955 0x16022d6c0250c1e 0x1ebe14687ad88a2) (w 0x1ec60e881cf0461 0x85a2d8c5b1005d 0xb23d9c1ab0352 0x29a3dac5090a16)))) (q (q (q (w 0xde42ae47b78032 0xddc2ad47b98aaa 0xbfc26347bb8706 0x1efe00c80a48f7b) (w 0x123c3c3530f0d 0x165c00245958b2a 0x16662cc80048b2f 0x92002c59b0009)) (q (w 0x16a4012459b8b56 0x962d780248b53 0xba2d5c5b7005d 0x181c1db402f8b72) (w 0x16be31085bc876f 0x17f22dbc6210bb5 0x18742d145b98c42 0x16f630e85be8b47))) (q (q (w 0x174a2dfc61d0b85 0x18742ca45c38c3a 0x165e30b85968b2b 0x16aa2cdc6170b35) (w 0x183c2ff45ab8c2e 0x166630785988ba7 0x12017c60f005d 0x17c401240058be2)) (q (w 0x176e2678570804b 0x6ec0a145f187fa 0x1940ddc2250446 0x17fe01480b08bfb) (w 0x8f22fec0070bf9 0xb6c18f4607811a 0x185e24a84aa8c1f 0x1dbc32b874d0ca9))))) (q (q (q (q (w 0x188624d873a8c3b 0x19561bf837d0585 0x198a39dc4cb097d 0x131a3e0c6590ede) (w 0x3bc08947c382ce 0x95c008817e8f8b 0x93c12686228f8f 0x18c412b86248c47)) (q (w 0x9fc11146238c46 0xc642ab462580da 0xe242d94315862a 0xdfc1924389871e) (w 0x81411847c986ee 0x18bc12486308f97 0x934129863e8c5f 0x10c42d9462f8c5e))) (q (q (w 0x1a4231fc46f0dd2 0x1264236803d06c6 0xf0420a8413092e 0xa1c1b1c4270aca) (w 0x1a3a3e6c5810512 0x2dc20a47cf8b8e 0xda42d585cf0206 0xeb4213846d08de)) (q (w 0x1f4602e8754816f 0x10c43e9c2d5077d 0x9b42c685a50fab 0x125c24c805f00ae) (w 0x7fc2b2821b0f0a 0x1f662df85b48faf 0x15923edc7cf0159 0x94c3eb47dd83fe)))) (q (q (q (w 0x1f5e31b8673026a 0x1822b5c4cf0ad5 0x8743c2803b04a2 0x10ac21485a504da) (w 0x10042b7421d83fe 0x1f8624a85648fbf 0x16ce14482870b65 0x148427f850104de)) (q (w 0x1a7a3f1c5810afa 0x1f96256868f09fe 0xf023f3c2850465 0x53431047e9884e) (w 0x5f408a81568fd7 0x4c410e47ed82fe 0x10ac235869f0132 0x4c410b421d8b5e))) (q (q (w 0x21c11e446b84da 0x10a41c5846c8b5f 0x52c0a486908fdf 0x1fce08184728fe3) (w 0x12843fac3b30ac9 0x1fde04383da8943 0x1da410d47f987d2 0x1f8c3c24769895e)) (q (w 0x4d424a8253095a 0x1fee36886868fc7 0x18523fec44d0ce9 0x10523ffc507004a) (w 0xf443b484250abe 0x872400c21b00a2 0x11bc34785b10716 0xab407e86e908e2))))))) (q (q (q (q (q (q (w 0x199c00887c703ce 0xee41f483e50c5a 0x94c0ff821704d6 0x1a3c1a6869e843b) (w 0x124c3b386fb095e 0x87440046e9826a 0xa24143825d0cea 0x7fc10b85810506)) (q (w 0x1fec3fe813504a6 0xed42ca421d8c7a 0x19e410e864c8ff7 0x200e04380a0843b) (w 0x18dc22683ad0f99 0x1d4a3e6c1ff0c6a 0x1632402c3ad084e 0x163a403c3af0762))) (q (q (w 0x18b2404c427075a 0x1a1c404880b8e12 0x2da406c66f0cea 0xa1c14488099012) (w 0xeec257480f8b02 0x204610d83bb8abe 0x159c0ff81350fae 0x19bc40787d784a6)) (q (w 0x7fc235480f8f9a 0x1a7a409c25308d7 0x19a240ac4330862 0x2034407844d0fae) (w 0x18a2334c21d0f9a 0x944314c56f07ea 0x86c02e86288f9b 0x18e409a87cd03fe)))) (q (q (q (w 0x1f3628b86968c53 0x87433486290cd5 0x1f5e29584be8c53 0x1694406c42d0fa5) (w 0x126402f80570b1a 0x1594409821b092e 0x94c1d681ff026a 0x18e433886290cee)) (q (w 0x18a610e86690cd6 0xd8a31cc2610829 0x1604055828704c2 0x109c1d6844d082a) (w 0x18a432186470c8a 0x1b4433740ab843a 0xd8e09a84b0843b 0x1f92314c1350f09))) (q (q (w 0x14fa321c4950a46 0x18a2322c503071e 0x15cc341464784d6 0x19ae34387e30cd3) (w 0x18f2338c011061d 0x1df433f466b8cd6 0x18b43e386670f4a 0x17ec3fc864503d6)) (q (w 0x16c42ce869f0bc2 0x1a5c143865b0d1e 0x190c33446778afe 0x4d4314826f0cee) (w 0x1a1c129881303fe 0x113c228844b0c7a 0x1e96008817c8cef 0x19ac33bc6770cdd))))) (q (q (q (q (w 0x1f8e07782ac8cd7 0x131c168838b0611 0x5ec34781450d3e 0x144c3e38011038a) (w 0x2ac10e866a8613 0x9bc02f8218843b 0x4d4256466b83fe 0x203e16984b08fcb)) (q (w 0x205440bc36908d9 0x17362e585cd0b62 0x8cc3d887d900f1 0xebc16483be8fb3) (w 0xec402b83c08593 0x205416485951033 0x16c42da868f0b4a 0xae615c85649037))) (q (q (w 0x7160e281cf02f1 0x1c961698725077d 0x46400a81eb02ed 0x11cc133838b071e) (w 0x171c40a8103015e 0x167c2e585e10b4a 0x71440d85b10d1e 0x15fc2c08451089e)) (q (w 0x17402b846b0cd6 0x18fa0e2c1ff0436 0xda081c5cd0206 0xfcc38f438b85fe) (w 0x11ce17486f6871f 0x47a2e6c087071d 0x21c40d8241028a 0x96c081865b089e)))) (q (q (q (w 0xa0c1448285050e 0x19ac04981ff038a 0x5231fc55f08d6 0x79c0bb83bf059e) (w 0x18fc2b282a9023a 0x206c14181ff04d6 0x20542d885a50b3e 0x19ac081844f0d1e)) (q (w 0x4d40e282870512 0x4d43c2846b0126 0x5de03986cc823b 0x18f231fc7090d0d) (w 0x18fa08ec40b023a 0x47631e811d04a6 0x86a092c125033d 0x4d4128805d03fe))) (q (q (w 0xebc1d88590833f 0x4740cf862c8c7f 0x19e4055821d0c7a 0x47624c86b08157) (w 0x1594257820b0b25 0xbe4263421d823a 0x169416485908b27 0xf02164c05b00aa)) (q (w 0x1a3c40a82c90c7e 0x124c35b42c98b62 0x1b3626586ec8d63 0x205a055c0ab0c99) (w 0xa0c2d7471f889e 0x18ae32c862b102f 0x65a32cc3f50fed 0x94c31444ed89da)))))) (q (q (q (q (q (w 0x400183b69037 0x207e0fb855c903b 0x2be06e8041015d 0x1f9a06ec44b0cb1) (w 0xdc418647e7840a 0xa1c347482186d2 0x2bc13248238512 0x209e2d7862c904b)) (q (w 0x172c3f948298506 0x1fce129866a8b97 0x71612981350389 0x1a1a2e5c5b10b95) (w 0x19bc414840b038a 0x204c3f981029053 0x1fce2c082870512 0xb22414c8290c79))) (q (q (w 0x7fc409821b0256 0x1d52415c05d04a2 0x9bc39e482d83fe 0x67c337473d83fe) (w 0x20aa418c63d105f 0xa1c14486870e3e 0x20a2415c66f0b02 0xa1432d48299062)) (q (w 0x102c34381c51063 0x8cc01d87549067 0x94c14286970fb2 0x7fc419866d0ca2) (w 0x99a01dc44f08a2 0x20bc01d466d832e 0x86c08a863e8077 0x1ec402e858f0d1e)))) (q (q (q (w 0x1a5c40c87d90f96 0x18d4318862f050a 0x1144227803b0c76 0x20ac3f9403b83fe) (w 0x1dbc3e086310ca2 0xee12c88290076 0x204c40a88230389 0x19bc343844f0816)) (q (w 0x204c08141c58c7a 0x18ac2c082870512 0x19bc2c0876f0866 0x163e23588148207) (w 0x71431e882f0205 0x2dc339403b8076 0x160414382890fe6 0x18d205bc82f0cde))) (q (q (w 0xa1c05b86371012 0xec3fe85810512 0x4d4321403b8cf2 0x40e0a687ca816f) (w 0x14fc2a081ad03d1 0x19dc33a41c58722 0x7a6226803b0772 0x18ae065804b00dd)) (q (w 0x131a0b2c1650475 0xd1c237462f82d6 0x148405b434788e2 0x19fa05bc5730d06) (w 0x2dc2be46318dd2 0x204c0f485810512 0x2de31e82530e7a 0xc2231ac0110615))))) (q (q (q (q (w 0xf9433380111042 0x4d4314825d1002 0x15f42c0828903fe 0x18c4129873d1026) (w 0x204c2c082870512 0x2dc33a82530e7a 0xee31e81e90076 0x1dbc32d88170b01)) (q (w 0x7a401d862d016f 0xd0420d403b8d0e 0x2a420a41e9882a 0x264029807a8153) (w 0x19e203dc0110e52 0x10ac054403b8076 0x1a143a686688153 0xdec19d43098b0a))) (q (q (w 0xafc21180290ae6 0x1e2c1e6862b00de 0xc44170433b87ce 0x1bc1e98341857e) (w 0x23419d843f0882 0xf9c35583d90ae2 0xc2422580930cb6 0x1964316433b850a)) (q (w 0xcec184844b0cb6 0xc2601d80ab050a 0x1a1219dc5170cd1 0xc242bf833b0b0a) (w 0x1a7a184c03b0156 0xcee128873d08d6 0x19fc2f886670fde 0x15f428d85191046)))) (q (q (q (w 0x1614342844d0b02 0x18b422680b686f7 0xc24055867506f6 0x163c3ae40b78076) (w 0x9442be851b1046 0xdee20385da8613 0x3401b80890479 0xbcc17b816902d6)) (q (w 0x22626784bf0982 0x2243338309104d 0x196c28985190cfe 0x16043b7857d0506) (w 0x172a044c5850d0a 0x19ac3478389102a 0x91434b851d08d6 0x67c31680dd0cb6))) (q (q (w 0x1a140448451089e 0x2ac05b866f0b0a 0xee33c863d0076 0x16a2044c33b0d1d) (w 0xd4c17040ab8b46 0x52425b40b78582 0xec32640dd893e 0x67e1f987f68077)) (q (w 0xc2626585130dd9 0x5f40bd81a903d5 0x6a623983d882fb 0x472203c51d0afd) (w 0x140c10d84ad00a6 0x7fc19d8473826a 0x191c153433b84a6 0x5408887ed03ce)))))))) (q (q (q (q (q (q (q (w 0x168c2eb833b0c5a 0x146428d88230b6a 0xc0c343868504a6 0xa1c14282890506) (w 0x1a520f3c5810afa 0x127e225833b87d6 0x11ce41184730b65 0x19fc239836f0df1)) (q (w 0x94c0ff873d093e 0x10143fb44739026 0xa1432d84730c5a 0x1f4433744738896) (w 0x94c22581ff0efa 0x21c3e5865a893f 0xbe426383df028a 0x19fc24f862d080a))) (q (q (w 0x11cc2bf85130a32 0x112c343868504a6 0x1ea0f3c03b03ce 0x1ee129873d020a) (w 0x11ce08883ef0eb5 0x173c03d849f8c5a 0x196c28d85ab0b8a 0x1dbc2be8289050e)) (q (w 0x1a1c00f84690b02 0x19c203dc6670d0a 0xe3429f858f869a 0xc3229fc57b0b66) (w 0x2221b4c36906de 0xc3404c838d01b6 0xf641ed82e900e6 0x226008844b07c6)))) (q (q (q (w 0x36c2d585cf0209 0x224337805d0e52 0xda429f857f0a3a 0x11ac23480110e7a) (w 0x104336408984a6 0x145c01787d90bbe 0x51c36e80e5039e 0xa1411987cb0d2e)) (q (w 0x4441f7875b0cb6 0x11ac03d80890c5a 0x1a1c342866704a6 0x1fda03dc01f03fe) (w 0x10b41df408987de 0x79c03d4105859e 0x140c1b1407b8076 0x70c0f5414785aa))) (q (q (w 0x15fa0e1c17f02f6 0x44415541e78a2e 0xda61438406859f 0xda1c6c3e307a1) (w 0x18f2203c46108be 0x100c2b7407b80f6 0xfe42b7442d8b0e 0x14fe2c387a888d7)) (q (w 0x15ba2bdc1350ee5 0x16ec22b45c58b0e 0x16ee21c83d088af 0x1ee03d853f0075) (w 0x200a2e5c1110915 0x161c38445cf8222 0x45c0d281968bb7 0x18c621c86748be3))))) (q (q (q (q (w 0x157c31bc6a7079d 0x55c0f581788c8f 0x12642ea85e302f3 0x18c43238565023a) (w 0x94c41646478a76 0x85437486468cb3 0x19bc32c805100a6 0xa1c142828903fe)) (q (w 0x191e136826f04a6 0x14410a86370cdd 0x105c2af84250cb2 0x15f412e836d0836) (w 0x13cc1a78416842b 0x47c3f885290652 0xed41d985910256 0x167430d81e90abe))) (q (q (w 0x191c10a88230b66 0xa1c144853b03fe 0x96c12e826d04de 0x173c316411f8afa) (w 0x4d410d80510cb6 0x47c129828503fe 0x18b42c482ce823f 0xec08f86288257)) (q (w 0x1da208fc25300f6 0x19d42298823023a 0x7fc10d80510b76 0x4d410d812b00a6) (w 0x94c14181ff04d6 0x47c33782530c52 0x1ba08fc07b0076 0x47c343406f8092)))) (q (q (q (w 0x4ae1d68414823f 0x178c24c849302f1 0xeec10e85650baa 0x7fc09a821b00ae) (w 0x14ec136817984a6 0x94c3148287050a 0x85608880a683d3 0x1a1a10ec3a50921)) (q (w 0x47e03d811f03d2 0x204c1f181790cdd 0xa1c142853b0d0e 0x7a6229857c82f3) (w 0x1ec01d8179023d 0xfb42c1856e823f 0x47e03d803b023e 0x13020bcc39f0e41))) (q (q (w 0x114c37d425b8a56 0x14c101821884bb 0x8cc0e68234859f 0xca6073868e846b) (w 0xf9c1ec43b586de 0x105615982ec8777 0x14a624c82010ac9 0x160e2bf81450eed)) (q (w 0x85a2ddc12f0d35 0x178e25685cf8ac2 0x71e0e381190329 0x186e01480270a21) (w 0x1d2a314c06b0445 0xb3434e4637826e 0x12642c6464785aa 0x14ac3664659892e)))))) (q (q (q (q (q (w 0xef61de821a8cd3 0x19b614587b10afd 0x19ce0af82970481 0x19de28d844f0af9) (w 0x1eb234ac2550e6d 0xad4197469b8512 0x9c42cd85e88d4f 0xa3403b82328bd3)) (q (w 0x8cc072858080ef 0x14842d840e5851a 0x1aae28b86ae8467 0x15c2371c5850dc5) (w 0x175c0aa46e989a2 0x1ca61b784b48e43 0xe523a5c3e907a5 0xec42b2436586ca))) (q (q (w 0x77c0b747778412 0x1f0604386f08f5b 0x36606c80db0b01 0x12ba06dc2eb0615) (w 0x15fa3e8c2c7092e 0x158435b47ed8a3e 0x162a3f9c1350eaa 0x200615582a70aa2)) (q (w 0x1602371c3f10dc5 0x4406d480388aa 0x1bbe26686ee81b7 0xc2a2a3c5470919) (w 0x2026008867106ca 0x161c23548178c0a 0x208602e87f288d7 0x86a201c4030ad5)))) (q (q (q (w 0x1e522b5c12f0402 0xb342dd48238522 0xd9c19445bb85aa 0x9240fe82168653) (w 0x209e06680b086cf 0x1c32414c35d05c1 0xa1434b82310a26 0xe9c2c484908e1b)) (q (w 0x20b621c838c9057 0x1f6a417c1610981 0x106c20980df017a 0x37c0e88392817b) (w 0x4ac2c0871f08da 0x1e841df82d505a6 0x82c2b240df889a 0x14c422f83848417))) (q (q (w 0x3a406480b0870b 0x1fea064c4230aee 0x35401640e98766 0x12942b240d586be) (w 0x2403843938426 0x8fc3d6823c894b 0x193c3f5865e8f5b 0x13be27e84ee8c9f)) (q (w 0x8823edc1f90aa9 0xa9c2ba81d30dae 0x88c06580cf04d2 0xf4236bc291004e) (w 0xe4c25747fb80d6 0x17438143938956 0x34a381c2550e6e 0x15fa39bc2250092))))) (q (q (q (q (w 0x1692419c51d0516 0x4840a148358a0a 0x1eae3d583be906f 0x12b241cc4930955) (w 0x20ee24a84fd0252 0x149c2bf81cd0a1d 0x126408a84ac907b 0x21060ad823a907f)) (q (w 0x50a421c0510451 0x1ac11248458246 0x212622786fa908f 0x212e02e82470431) (w 0x34c39b80070f59 0x2136043823e8e6f 0x8ea3e5c2850f95 0x76409247478e8e))) (q (q (w 0x1d2624d8748824b 0x1ea277c49509dd 0x5d408f484f841e 0x18de2808636823f) (w 0x47a03dc17500f5 0x814386411f841e 0x214604783da8e1b 0x63a429c1e1006d)) (q (w 0x3dc1c048558032 0xc941ab82e48703 0x57c11d48578646 0x216e04283da90b3) (w 0x21761ba83510755 0x18ca42fc04d0161 0x5ac11d4861826a 0x7441b6861890c7)))) (q (q (q (w 0x21962c0857d0826 0xf62433c37f0dd5 0x5740c5486987da 0x11602280ac90d7) (w 0x11f408787b50ab1 0xa14102823688fb 0x22e045800c846f 0x123a436c4d90ab9)) (q (w 0x16243ed486f8222 0x21ce17a83d890e3 0xe1243ac0130615 0x217a1c2c2ff073e) (w 0x146406f485f81e2 0x37e3d08427075a 0x1aea121c08d0485 0x111401646bb89a6))) (q (q (w 0x12404848778886 0x13141c084c090f3 0x15142a34381847e 0x151e03382228a8b) (w 0x21ee0df81bd0451 0xb243ec0d10c51 0x85a43fc441087e 0x220609b86b50362)) (q (w 0x220e1d783b10d25 0x18662bf86dd0c31 0xb2442c2910475 0x122a13ac27704ea) (w 0x146c0f442778a9e 0x153e09e822083d3 0x32443c4450f69 0xeb43f4488982b6))))))) (q (q (q (q (q (q (w 0x9f613f827c8fd3 0x222e2a8854d0381 0x16bc3c787150dd5 0x1c56202884d010e) (w 0x7ea119c5230465 0x21dc1e8488d83aa 0x440bd488f87f6 0x4404b489184ae)) (q (w 0x9c0a1489384ae 0xc3a44ac0d300e2 0xf821b2c30b06ca 0x16a244bc16b0716) (w 0x14d401b45c38b86 0x1ab426348998a6e 0xda44ec2391137 0x156244fc299052e))) (q (q (w 0xddc30748a183ae 0x1e52307c77d07ca 0x228e0b184cd0702 0x229614c82970715) (w 0x902453c2fd0019 0x58c35d48a98106 0x22b60f781869157 0x90a457c3ef07b5)) (q (w 0x18b2121c03702d6 0x5b2458c30b0022 0x1ac3a5416d83be 0x22ce2d080128e97) (w 0x1fea45ac1410451 0x8342b248b787d2 0x22ee1ad827c9173 0x151a435c13d10d5)))) (q (q (q (w 0xb0a2a3c02d04fa 0xb6419088bd86a2 0x7e4266818c8643 0x230614b82ae917f) (w 0x21ba10ec5890439 0xac140486f8b12 0x1e5432d48c38052 0x19942bf86970506)) (q (w 0x1a0c34285170aee 0x1cfc34148c58ae6 0x125425748c78d0a 0x232e3b986829193) (w 0x108a466c789095d 0x234605888cf88c6 0x234e18c831107b1 0x1d7a46ac27d0441))) (q (q (w 0x196c33f85150936 0x126e34286830c7a 0x234228ac129095d 0x1c170802906a6) (w 0xd4e01985770016 0x2c2468c03b0cc9 0x4fc01640cb8196 0xf6246bc8d500da)) (q (w 0xd4c18c831108c6 0x3ec079842286a7 0x236e225870e91b3 0x108a46ec5890ab1) (w 0x238605888df91b6 0x1ccc46c8029000e 0x192a46cc00b05ca 0x13f4342464b80f6))))) (q (q (q (q (w 0x15dc46c44fd8d06 0xb8401488e091b3 0x1e1c018800b000e 0x32c1e848e186a6) (w 0xd4c3c388db0846 0xc44708319000e 0x1e1a46cc57311b2 0x3ec07984230ae6)) (q (w 0x238446c803691c3 0x4fc0e0435386a6 0xd4e2bb835291b3 0x238e18882bf05c5) (w 0x239618b835705cd 0xb8c17380090bfd 0x239e18c83d88bff 0x237a025c04b0195))) (q (q (w 0x10841ec40cb8e66 0x32c07985ff0632 0xea2065c57711c6 0x1982210c31706ae) (w 0x19fa46fc65f0e7e 0x72474c6830a3e 0x2334094818707d2 0xa8411188d1099a)) (q (w 0xc6416284210ab2 0x33436384e28543 0x2415f80b1098e 0x16241ab848505c2) (w 0xd415083f911ba 0xc640eb81df03c6 0x32c018804b07a2 0x137446284e4819b)))) (q (q (q (w 0x12c1e8878b0632 0x108c06687870846 0x32c01a80310f0e 0xfe601988e0819b) (w 0x12161c5889d07c1 0xdc04682fb0019 0x19fa3c3c3db07b2 0x8e41f082e90972)) (q (w 0x23340948187028a 0x138c00e81f90f12 0x1fe424287870632 0x12161fc8297058a) (w 0x16142b783c90f15 0x118c44f4485890a 0x32c1a98485113b 0x3403288d0890b))) (q (q (w 0x13341e884c7057e 0x27c28a8186919b 0x1c0427183dd10f2 0x75c0ef8035058a) (w 0x12400645158f12 0xc4416d86b90e03 0x78c46683d10a2a 0xb6e1fc829d03be)) (q (w 0x161416d83c90541 0x77c0eb84210ab2 0x121414e803503c6 0x116406583f906a6) (w 0xfe4242829d019a 0x13940b187168543 0x1e1c3be838b07ce 0xb6e14b83f90506)))))) (q (q (q (q (q (w 0x1e1c18c83e709b9 0xb6e14b83f905b6 0xb6a210c8610c81 0x236c06642db913a) (w 0xd4c15082db053a 0x32e2bb80cb07f2 0x199431e807b0c99 0xa8642f8422819b)) (q (w 0xb6e331864b0c75 0xd4e32e864f0c65 0x196c33f87eb0c79 0x15cc06543f98d06) (w 0x13f43c484aa8197 0x238c47382e6890b 0x145646d80cb06b6 0xd0428a83c707b1))) (q (q (w 0x88a28ac0cb06b6 0x228231dc8d104fa 0x107c28a464183c6 0x13c00640cb8196) (w 0x3ce07b80f3009f 0xda28ac24d0d49 0x1364170464b81ee 0x76c0eb81c08c9f)) (q (w 0x19f428f86808383 0x146428b867a83b7 0x1c0a141db83b6 0x10e621c872a8cc7) (w 0x8f233dc1350c99 0xb84211802910be 0xf8c372467d816e 0x1a9646982e28d03)))) (q (q (q (w 0x235c372c0650019 0x1c5e16f83d111a2 0x1a9433e831909b2 0x1994386865a8cfb) (w 0x22c431e46238c46 0xf841f482e90cce 0x1a5a3f5c2c507b6 0x19fc341865b0a3e)) (q (w 0x1fac26688618cca 0xb84211802910be 0x234c33e86a5016e 0xc6418b84868cfb) (w 0xa442f86808d4b 0x2dc17082e30846 0x32c33e85890d4a 0x10e4327863a8cfb))) (q (q (w 0x19f41ad872b0796 0x1e4c1eb889a8873 0x1194121800d02d2 0x20c4332424388c6) (w 0x90c327c5810c77 0xda121c44b09c6 0x2184231846510b2 0x90e12184cd0cfb)) (q (w 0x1e2425781290e6d 0x107c38b82c511a2 0x132c26c88610d42 0x32c12183190622) (w 0x59400642438872 0x1194340c607006e 0x116412146a588c6 0x12c11342438872))))) (q (q (q (q (w 0x10e638083dc844f 0xec21086c30cb9 0xb446c800c8843 0x1c5e036806504fa) (w 0x90a3c9c10b1055 0x1cc400642438ae6 0xc440dd8007098e 0xda3f5c4df09ca)) (q (w 0x292418c04b119e 0xc6421180c910be 0x29244dc7330636 0x20c444d80f901de) (w 0xc6400680710f86 0xa4399872b0636 0x10e2077c31105ca 0x137c3f580ef000e))) (q (q (w 0x3be27283110632 0xc6e162803b11bd 0x44411e862305b5 0x137c211848910be) (w 0x139418b83110632 0x5ac32742db8e66 0x117422d8037062f 0x3bc18d82db0896)) (q (w 0x139418884df098e 0x3be17280290e56 0x144c37388d309c9 0x1c743e140ef81de) (w 0x107c01b83d10872 0x234c23284630896 0x1394188831909be 0x3be12180cb01de)))) (q (q (q (w 0xd6c17084d30909 0x34024822485b7 0x8f411d818302b6 0xf64352886085cb) (w 0x76e0ed857c8637 0x134c18c88e30635 0x231426e431b85c6 0x8ec02488888c47)) (q (w 0x664093464f847a 0x21e4034802d0276 0x10e401b81590d4a 0xf6435c846508c6) (w 0xc6418882df07a2 0x231a034c31b0c46 0x504110413b858a 0x3bc16d80688333))) (q (q (w 0x1a612180cb058a 0x3be32e876f0ca5 0x146432b876f0cc1 0x15cc03440ef81de) (w 0xf0c06283be80d3 0x14142e181388487 0xf0a16dc4af0956 0x1d34330431180ba)) (q (w 0x3be077857c8637 0x10e607c80f10845 0x1922026c04d0019 0x197a2e1c661109e) (w 0xf6a18dc61d0636 0xc041ee42a18542 0x1876232846310f2 0x187421146238542))))))))) (q (q (q (q (q (q (q (q (w 0x112c18d461d8c56 0xb142b984848c57 0x1a417184cf09aa 0x1216034846b05c7) (w 0x8840da81b70e2d 0xc641e8806d005a 0x192617182df04fa 0x21fc114813f0019)) (q (w 0x9f42fe86490796 0xb8c16f806909b6 0x121403484db11a2 0x1fec17286228797) (w 0x108a172c4e107a2 0x61415787c50f36 0xf242b48401044a 0xa41ad84e105ca))) (q (q (w 0xa9a0c2c0b705c2 0xc040f783dd013a 0xa842328463006e 0x13841e8864f0c3a) (w 0xd6c0c288c307ce 0xf2c05b82e10052 0x121403482e30196 0x6142c286d0830b)) (q (w 0xc6a0c2c06905c6 0x112c01b81670476 0xa842328463001a 0x59e1e880650ae6) (w 0x2c4157803103f5 0x15cc31584230192 0x8942fe88370476 0x13440b383c90ad2)))) (q (q (q (w 0xa41ad802b0992 0x59e26780b705c2 0x8f411d81690e01 0xb9431582a085cb) (w 0x44a150c3d10ae6 0xaa415581fb0062 0x230c15085690802 0xa4015835b02ce)) (q (w 0x132426880b705c2 0xb8c2428185099e 0x18a2034c0690196 0x15dc03440b784e6) (w 0x59e28b868480d3 0x131a0c2c67b0c79 0x1562150c37f0706 0xda171c3770706))) (q (q (w 0x116c15682e583e6 0x138a180c8010b12 0x131a1e4c5730cfa 0x119401b8533062e) (w 0x112c15f83c908c6 0xc5e03485770196 0x1a840dd80cf0f89 0x9f4232830110c2)) (q (w 0xb6415f800b0196 0x15cc26584d90842 0x1a422c8317058a 0xb142b988c70aee) (w 0x12c41685fe8603 0x1222025c4230aee 0x10e4364427784ee 0xb0415f804b062f))))) (q (q (q (q (w 0x9dc18c830100d2 0x2416083010192 0x209c113404b80d2 0xc5c4138610844f) (w 0x32621180c909c6 0x9c0a1822711a1 0x32426683170162 0x15dc2118009057e)) (q (w 0x12c46982c10016 0x12e03483010196 0x242058c4950d05 0x10e42ff83e90f2a) (w 0x137427283e107b2 0x108c2bb8009057e 0xc0402588d30582 0x1f12025c0690196))) (q (q (w 0xa446182ab07ea 0x3241fa80d28193 0xb9c2b7802b0286 0x135c26a85850da2) (w 0x2400584590aee 0x32602580cb00d2 0x19e2069c1f30559 0x89e34186670d46)) (q (w 0xda13bc3830a71 0xc6a180c46308ca 0x76a18cc4e110c6 0x1a1218cc31909a2) (w 0x76a113c4fd044e 0x32c1808319099e 0x32422585730096 0xafc1dd40c98aee)))) (q (q (q (w 0x234c18b85fe8197 0x32421185770196 0x1a416082bf0096 0xf62034c41f0097) (w 0xf1c034835b0682 0x1a446940c98096 0x324025835b05ce 0x16c42f081ea8097)) (q (w 0x32614980d280d3 0x1222065c3ef10dd 0xb0a069c487054a 0x1941ea41db85e2) (w 0x7ae44f823c80cb 0x32152c6970cb5 0x47c2f642bf85e2 0x17cc16b42c181ce))) (q (q (w 0xe9c1f5848685af 0x1fc415d86a885cf 0x1e8a106c20d04be 0x8342b2430186de) (w 0x17bc2fc828f0602 0x5340a5802f0b6a 0x1fb428f80e706de 0x1e2418186210e92)) (q (w 0x52e271863d0ee2 0x19fa106c36b0d4d 0x1cc1ef414b8296 0x52c341428f85d2) (w 0xc5e0da88448297 0xc6616287650095 0x52a18dc34f0955 0x227c340414b8ae6)))))) (q (q (q (q (q (w 0x1b1a1a0c2f505e2 0x4a442143bb8b12 0x66613c8198878f 0x71c28081a50959) (w 0x13d408c8153050a 0x16d42db85b90bae 0xdbc1da82eb01ce 0x18843a487ed039a)) (q (w 0x19fc341866711d2 0x52c26c81750816 0x1d0a0a5c5730f12 0x71e1e283bf00be) (w 0x7e42c4827d0551 0xf2610983c2876b 0x52c2b988e90af9 0x12bc1a685068297))) (q (q (w 0x2104303800c8797 0x108e0a081868843 0xab221cc8110ac9 0x11f2242c2750526) (w 0x1f8a23ec1f30a5e 0x4fc44544d181f6 0xba437a419d833a 0x201c45c858c89c7)) (q (w 0xb40a088d489fb 0xffe1ff87fa8a3f 0x182299c29710b1 0x3441114061807e) (w 0x15dc33240cf819e 0x10d229cc65b0d2e 0x1e7a012c0250c1a 0x1a1426e86f905d2)))) (q (q (q (w 0x56445644358296 0x8bc120865a82b3 0x8be141814500e6 0x52c21a86fd0d09) (w 0x22ec31442418cfe 0xffe3a583ff086b 0x1fdc34285190a71 0x14e633f83f30896)) (q (w 0x17e416d82cd05d9 0x54416485b50042 0xf32164c4930eb2 0x19bc1f2819910fe) (w 0x196c34b82c90cca 0x1be437981450e8e 0x113c22883190c8a 0x124c28c86790c5a))) (q (q (w 0x19fc107830302ea 0x19fa164c5390d0a 0xc6634282db8dfa 0xc042b242c98592) (w 0x5442da85f90df2 0x113c22881fd0a1e 0x193432d84930a32 0x112c3fb867f0cf2)) (q (w 0x1a1416d83f30606 0x137c26e82410592 0xacc1c941518296 0x5c1768301012e) (w 0x8bc2da85a30bf2 0x1be40ba857f039a 0x113c22882550a1e 0x146433c862d0c9a))))) (q (q (q (q (w 0xb6c181867f0926 0x137c0a882c90d0a 0x52c120868709ba 0x52e43d887e812f) (w 0x16bc23184650dd5 0x71a0a8c7f7109a 0x12a41e1422f8a06 0x16942b5821b100e)) (q (w 0x20400642418a06 0x67613c819c8593 0xa9a13cc8cb0d09 0xd2c18d42db83ea) (w 0xe4e39881ba8637 0x25a29cc0090121 0x92c08145698f52 0x4a435b4103850a))) (q (q (w 0x19bc384803b0e6e 0x40c40545ef8cce 0x199431e85ef0cb6 0x25c3c484d709aa) (w 0x25a26ac67f0ad2 0x25c2c284d50da2 0x1c040dd44d58ae6 0x13841f881a88ad3)) (q (w 0x13543428519012e 0xba443482268353 0x6a426d85730dee 0x135404b86850a32) (w 0x135628c86848353 0xa922f7c573044d 0x19fa152c66509aa 0x2343d641a98352)))) (q (q (q (w 0x18f4081862c8be7 0x6a435e41038cb6 0x15c41f885ee8bfb 0x20822fec5fd0352) (w 0x6a436a45ff84a2 0x6fc06a45fd8bfa 0x83619f820c81ab 0x108a19fc16b0715)) (q (w 0xbd4307442383ea 0x11f623f847c8c0f 0x190a03dc20f00f5 0x1414120447f8a42) (w 0x9ee13d86d68483 0x1ad22f9c0070be5 0xf02306c505026e 0x10cc1e0460f80be))) (q (q (w 0x424245461d80be 0x75c1554623880a 0x40423741d78562 0x54098817e8c57) (w 0x165200ac59f0b4a 0x34408941318412 0x5420bfc2af0552 0xd5c1d5415187e2)) (q (w 0x6321d5c3250646 0x23c01b464383e2 0x1926358867e8c8b 0x7c60f8815f0319) (w 0x1d822b6c5850ad9 0x193432d862d048e 0x91e326865b03fa 0x5fe0f9829702fd))))))) (q (q (q (q (q (q (w 0x40e33f81030cc9 0x1194231817f006d 0x161438485770bfa 0x15b438481030bde) (w 0x40e2bb85ef0b0a 0xbc418f885d0585 0xa5c00d8165001a 0x12c1fc81510be6)) (q (w 0xdc28687990ae2 0x15cc08183f10dc6 0x15dc2fe846508c6 0x5460fe884a8207) (w 0x17f20bfc1ed0909 0x40e08184590aee 0xfc62628853097d 0x7660ec81dd0981))) (q (q (w 0x7761bf8383097d 0x6ea1c1c72d006d 0x14dc4174485912a 0x15b6286804a8983) (w 0x1004344804b0ae1 0x10043fd806b0296 0x130e0b084c28297 0x17be32687e50c79)) (q (w 0x11b22e5c3fb0b95 0xe221a2c34b068a 0x1bdc33f40ff81fe 0x7c600c81f08697) (w 0xa021c4c4d30985 0x9d413e81bf01a2 0xf0a068c2a9055e 0x5a411d428185a6)))) (q (q (q (w 0x17ce38582308987 0x29a277c51709dd 0x17f6036840110fa 0x95410180530435) (w 0x4f40ad818a8c9f 0x9f445a802c82b7 0xc8c08683570317 0x194e00c87b7064a)) (q (w 0x7bc0c686eb054d 0x5ca018c0350062 0xc40c682a70472 0x5840f7818c8063) (w 0x9f416d802c831b 0xc94191835705b7 0x343db82f300ce 0xfcc03e80f7020e))) (q (q (w 0x1f6269801910d6 0xbdc19283790dd9 0x134c0c6807d006e 0xc203ec3f30032) (w 0xb6413e802d03ea 0xbd442b40318e02 0x2c09e8719006e 0xc41788322831b)) (q (w 0x19c04e818d0e02 0x1f41f9801900d6 0x4f404082be8063 0xfcc32981ef10aa) (w 0x7d617a8036831b 0xfcc0188653031a 0xeb433a4031810a 0x1440c6c66f0786))))) (q (q (q (q (w 0x1f404b83f30f6e 0xffc01882c509b6 0xc8e345800c85e7 0x5cc1bcc4230059) (w 0xd4191800b05b2 0x3409e8158806b 0xd401b818b05b2 0x64179809d021a)) (q (w 0x214043808100fa 0xc7c1cb88d4806b 0x4f40ac803705ea 0x27416d42f3801a) (w 0x4340c5432380ce 0x22f41f983230f6e 0xd417982f1063e 0x21404083f30032))) (q (q (w 0xd441ba833c806b 0x1eda191c8e50586 0x5ca19ec067021a 0xb40a084230382) (w 0xc8c18f82d904fa 0x25c00c800b05e2 0xffc03e803109b6 0x1f61f9833d010e)) (q (w 0x143403e813b05e5 0x21404084d90032 0xc601a83f30062 0x76a03ec5750539) (w 0xb400682d90672 0x77c0c38423027a 0x21c00c807d03de 0x21404083f3067a)))) (q (q (q (w 0xda018c0350062 0xf7201ac13d02b2 0x18c01a82bf0062 0x1efc08380190146) (w 0xb140c6407d8062 0x134c26d8097063e 0x1f43e4837f06ee 0x64051806b00a2)) (q (w 0xc4389407d8062 0xafc1ef409780fa 0x41c03e8097006a 0x6405187bf00c6) (w 0xe4a018c3f30062 0x128c2b2403580d6 0x25e0fe86b280fb 0x19d433c84270cdd))) (q (q (w 0x4ee215862a8147 0x15c20acc5031069 0xb4c333417389ae 0x12120edc3c3031b) (w 0x8ea024c1bb0092 0x19d20f7c1690702 0xb6633282bf8aee 0x111a179c4c90d79)) (q (w 0x52c3a587fb06b6 0x8620a5c4010bfa 0x1ab2191c56304aa 0xce61c786cd010a) (w 0xcf61eb80f907e1 0x21404083830019 0xdd617e83db0103 0xb0a1bbc3eb0dc1)))))) (q (q (q (q (q (w 0xc7a1c0c3cd083a 0x13643cb431f874e 0xd141df438383f2 0x30c0d885e8868b) (w 0xeaa1c7c21b042e 0xbe4267877d0f92 0xd741e6439387ce 0x15f40e88580872f)) (q (w 0x1fec21a874a83a3 0x5de0bb87e68757 0x8242ca832d0179 0xdd41ec441d840e) (w 0x6cc0fd43758e22 0xe261c4803683f7 0x1bd2211c2f70e75 0x133412d4435829a))) (q (q (w 0x31c120444782c6 0x496092825a8483 0x96e13a82950559 0xd442ba812509f1) (w 0x14ac01585090aae 0x9d6312851e824b 0x1e52156c8a70585 0xab40064351913e)) (q (w 0xab613a835d06aa 0xd5626681f90311 0x49c1aa84f70a19 0x194156815d027a) (w 0x19613a835d06be 0xf841ed82f90811 0xab614a8036824f 0xf421aec1dd07e1)))) (q (q (q (w 0xf62036c06d088a 0x117c1f8c3dd067a 0x121617e844587b2 0x15fa24ec49d0fe9) (w 0x44a143c527050e 0xa0c3ca40cf819e 0x128e29a87bc8227 0xb2e2c882cb0d3d)) (q (w 0x1326249849902a9 0x193c10f80c70c8d 0x17412a856b0952 0x1c0c2b182408953) (w 0x95428284a90786 0x14bc01b424180ba 0x3fc23644a98a5a 0x101424840ff88de))) (q (q (w 0x7cc46044db8222 0x140e446823a89ef 0x1e3c378807f0165 0x9c0d982690aee) (w 0x144203fc2a70a06 0x6ce1af81bd0f6a 0x140e08885890561 0x174c01784550419)) (q (w 0x14461b581950bbe 0x18f2038c66300e1 0xbf425f451f8bfe 0xbcc3cc82268a5b) (w 0x40c37483ed0206 0x15ae20086e88a5f 0x15c22e9c3e70dd1 0x15cc29745fd8802))))) (q (q (q (q (w 0x9fe13f82a68a5f 0x13141ae8239112d 0xfc2262c8a50532 0x120c3b643f185fa) (w 0x1c241fa87fb0296 0x1014244414b803e 0x13542bf43f58222 0x17fe3fe83188907)) (q (w 0x199a082c3ad0209 0x18ae316863d1126 0x194e31e88910ccd 0x2ca048c0070121) (w 0x240594007800e 0xe601c800c8013 0x32031c0630019 0xe44342400d811a))) (q (q (w 0x11e40bf408d8cf2 0x2ce221887708ee 0x22a0bfc0f91131 0xfac22243f187e2) (w 0x42c246444585f2 0x12ac09782ca88ef 0x552165c11d095a 0x158c21c41558bb2)) (q (w 0x15c10d44798abe 0x36423746578406 0x144027465f88a2 0x118404283768cc3) (w 0x2240af84068cc7 0xc6c3e9467b909a 0x4bc23c85288cfb 0x100e2c384028d03)))) (q (q (q (w 0xef20a5c37b0295 0x162436d437b894e 0x7f407243bd8222 0x17400946898492) (w 0xd3c1a483c5061e 0x4bc403859f0b4a 0x12bc39a8135026e 0x1ca22afc2d30abe)) (q (w 0xb82292c6fb0a4a 0x4dc25842e186b6 0xf62351c5a502b2 0x22352c3e305fe) (w 0x1a353c04d01e2 0xb2078c6a701e2 0xaa408786a783ee 0x1aa62c4827d0556))) (q (q (w 0x20aa358c89f0b5d 0x21c3654405880a 0xbf417f80808d67 0xf64042835c8103) (w 0x4f41aa435d87ba 0x1f6103807c86ab 0xcca35cc1f710ed 0x3401b82fb05ba)) (q (w 0x14cc11e8841011e 0xa6c11e433384ea 0x108e29884228537 0x8ea11cc239098d) (w 0xe7401b46bd867e 0xe9412d46c98aae 0x152e08585890a96 0x16240fc83a710d9)))))))) (q (q (q (q (q (q (q (w 0x8b611685648da3 0x41c3fb87c9006d 0xfcc00c81f10eb6 0x12e40e784b48033) (w 0x7c62308850839f 0xf320f1c1e30c95 0xb443b848706ae 0x1a1435586828c97)) (q (w 0x1b562ba86828d57 0x1c8c3fc837f0d61 0x1b5e26a867e86ff 0xea170c2e107a5) (w 0x75415343d38b0e 0x1b6e2ff867883ab 0x10b43b184cf0206 0x304061809a885b))) (q (q (w 0x6ac32c80148137 0x4d412985e90f06 0x8be11787aa899f 0x1122105c4990415) (w 0x1902013c02b004e 0x44428182af01aa 0xae2224c1f30b12 0x3542a242b7856e)) (q (w 0xe7c3dc855b0f76 0x20aa15cc1110a06 0x21dc36f454587ee 0x12a446e4641805a) (w 0xbb2240c10b0902 0x3740a486f506e2 0x526474834a81bb 0x131c1ec817f07b9)))) (q (q (q (w 0x23c44c417f85fa 0x211c0a0888e86e3 0x110c10e46df80d6 0x1b9e1cf80368dc3) (w 0x4c2055c0ab002d 0x11843114131840e 0xbe41f9835c8c47 0x117c35244d389a6)) (q (w 0x1346268848e8d4b 0x18f2202c1110809 0x112420346ed8062 0x75a37bc3a710de) (w 0x117c1d0803704fa 0x444245862309b6 0x136e38782aa83af 0x1bb4311c24d0cb5))) (q (q (w 0x99c05d80ae8ddb 0x9c2a340af84c6 0x2ee0e981fa804f 0x112c2bb876f0cc9) (w 0xfcc1ec41d38cb6 0xf7c04e822283f7 0x2741ee426387e6 0x99c0d384ec87bf)) (q (w 0x1042ef856504ca 0xdcc3ec802f0086 0xa143f3866d01ca 0x10610286970ede) (w 0x10d632e84350c65 0xdcc000c0010fb1 0x1dbc142804101ca 0xdce21a82050d2e))))) (q (q (q (q (w 0x13b618e843585d2 0x151e03182c90141 0xba417c857706e5 0x196c37680310126) (w 0x18cc0e983d88c67 0x162c26d41d387e6 0x154415344db8ace 0x136e26d870f0556)) (q (w 0x15461f983d90896 0xac40e0854d0b15 0xb40f6813f054e 0x29c0428067006e) (w 0xbd41898547014a 0xfcc2b3855105e2 0x66c0b881e48383 0xbd41b98037033a))) (q (q (w 0x5c62a484cb05d2 0x66e13480f107b9 0xd4a0cec3df0451 0x6d427c876f0336) (w 0x112c233837d033a 0xa8c2a4817104c6 0x196c01880930a9a 0x74c083810d07e6)) (q (w 0x5c60fb84cb0dda 0x98c0ce81bd05c5 0x10d20cdc3f305ea 0x119c01b82630526) (w 0x7dc0b882a90336 0x1bb401880930996 0x5c608381d30cb6 0xaa20cdc76b04c5)))) (q (q (q (w 0xbd4141819d036e 0x66c22584670b02 0xc42b381710b16 0xb408381d307e6) (w 0x162a0b8c1c1021a 0xaac15380670d4e 0xf5c08380fb0142 0x7cc2c5406788ce)) (q (w 0xdc14982ab054e 0x24c1b983db010a 0x4fc114419b8ace 0xb41ed809d0592) (w 0xbd4033819b021a 0x159c17482f905e2 0xfcc32d86ed0062 0x4360fd806783a6))) (q (q (w 0x119c3e4809f0445 0x74c0b883f3010a 0x19c1f983dd021a 0xdc149826880cf) (w 0xba417c82f506e6 0xf6c42d83d901e2 0x196c37680310126 0x19c01481d307e6)) (q (w 0x21405040f18246 0x21423340a1820e 0xfcc17c83dd0542 0x27c26d8856821b) (w 0x112c1f983dd013a 0xa5407a8268813b 0xba417a837308ce 0x3c4111810d013a)))))) (q (q (q (q (q (w 0x24c00581230242 0x74c32d86ed0062 0xac018814307fe 0x102005c22100ce) (w 0x19d433783ad0416 0x2c13980930cca 0xffc32d86ed03a6 0xd6c26f84ec8017)) (q (w 0x159c1f980310126 0x1bb432d800b0742 0x122422580ee80cf 0x4441f983a100ce) (w 0x9c1fa40678016 0x2c03380ef0896 0x11ec0eb402787fe 0x1f9a033c3f308ea))) (q (q (w 0x19c3328373051e 0x1bb40188093004e 0x9e00583f30cb6 0x4441f986f71055) (w 0x9c2ba849a80cf 0x9e00580670062 0x9c22c863307b1 0x7ea013c00b07e6)) (q (w 0x5b40ea406785f2 0x15f428984c70f86 0xbe4018800b0222 0x112c22f8037004e) (w 0x2c013866300ce 0xbe438686648017 0x196c376800b04e6 0x136418e400b804e)))) (q (q (q (w 0x19e2658444804f 0x19bc058818d095d 0x27e2cb85c8813b 0x16a2077c2c907b5) (w 0x106c20b80e90856 0x43609e870681e3 0x16a2091c3e30cf1 0x16e434741438b7a)) (q (w 0x5c637283d082db 0x219a0cdc16d0661 0x8fc11e83dd01f6 0x44186419d87b6) (w 0x132c298833c836b 0x6f6366877d0d82 0x7062da85d702a5 0x74e00985a30b69))) (q (q (w 0x11ca0eac51b0d1d 0x3a42b241d7803e 0xbdc1ce832483cb 0x7ee129875483db) (w 0x80c257800505ad 0x552002c5610402 0x17c34e41558b32 0x9440bd420b80ae)) (q (w 0x5ee31e864d030a 0x24604885390ad1 0x1992090c12102dd 0x1ff43ae416f8aea) (w 0x98e33c82518146 0x94633c810304a1 0x2c2147c5750199 0xf4c33287690aea))))) (q (q (q (q (w 0x9140c284010fbe 0x52c32681fd0c7a 0x1bcc342414b8cb6 0x19fc0a687df0b0a) (w 0x52e31e865b0296 0x18a40dd87310f21 0x1f7c3e088d100d6 0x17fa0a5c14b08d6)) (q (w 0x135c2ed86790a5e 0x52e0a585fd0ad6 0xf9c29784e10ae1 0x107c0d4414d8606) (w 0x15c40258577079a 0x534333850d07fa 0x12e23586db0ae6 0x1443c584250eb9))) (q (q (w 0x14fc33c821b0ffa 0xe4a0a6c6850cce 0xba40da41a98806 0x18b4125814c836b) (w 0x7f40c2863d0296 0x196c06685770c9a 0xf7407c8090829b 0x18b40a681b507b2)) (q (w 0x199c046863d07ce 0x52c00d81a90a7e 0x229435e40918096 0xb40db82a6829b) (w 0x195416e88d504fa 0x218c2618037001a 0x23c0a683d90c4a 0x14d413b41b587ce)))) (q (q (q (w 0x6de14b8239113e 0x33c0a683d9036a 0x14fc1f3819d011e 0xa840a2817a819f) (w 0x15b20a6c63d0022 0x119c0b5838102fe 0x130c006814d006e 0xf641ee80f9036e)) (q (w 0x6c0d486670a7e 0x33c36983e70c5a 0x33e0a5804b0122 0x33c45284bb0475) (w 0x174c02580910da6 0x8cc2d2404b8096 0xf9c3bf804a8123 0x1714046830e8097))) (q (q (w 0x19bc0c6863d0022 0x33e333877f0096 0x1ba42b7858704a1 0x1a1406780f98096) (w 0x33e31686670efe 0x15bc2b8858509c1 0x3e4342414b82ea 0x199c0a5863d02e6)) (q (w 0x102c2e2826281f3 0x12c17986850cce 0x176c113414b81f2 0xbcc0a586750ae6) (w 0x1dd2067c0f9019e 0x19bc33a80a38146 0x89a025c6670096 0x12c081857305e6))))))) (q (q (q (q (q (q (w 0x19ba025c0cf07da 0x10b402540a38146 0x180a025c04b0dc6 0x2e405640cf89fa) (w 0x8e41f040b9807a 0xe7c22f80ca81f3 0x20c0524103806e 0x227c35440838212)) (q (w 0x8d2052c3a5073e 0x341ee410983fa 0xbe4265874f090a 0xaac2c4807e8297) (w 0x53608882730522 0x52a0b5c2570f49 0x1bac1bc414b87d6 0x9f436380ed021e))) (q (q (w 0xe7c1d28589076a 0x5ce16384aa821f 0x124c37a81cf0381 0x1f6c07686ac82f7) (w 0x3b60fc82a90d8e 0x4960fc812504e9 0x5fe32f871f0bd9 0x67613481d90341)) (q (w 0xb3425381310ac9 0x68608a81c08263 0x6a641f82070461 0x140a0dac7210b69) (w 0x101c04441b783f2 0x7663cd86108113 0xaa444f839705c5 0x5c2113c27503f2)))) (q (q (q (w 0xa7c42082358db2 0x162410e8487044e 0x89e13a8443014a 0x1ac41f982f50d19) (w 0x1cd40d784ae848b 0x180c30286590d3e 0x94614982ac8497 0x19b2131c0e70bd9)) (q (w 0x1d4349427783fa 0x163a149c7e700ee 0x7342f6429f8692 0x90440a88b2839b) (w 0x4dc097822f061e 0xe4435b8839026a 0xf0a117c2d30926 0x71c10584330abe))) (q (q (w 0xc3c185834905d6 0x4bc09b873505a6 0x157a120c4930d6e 0x4c12a83110e7a) (w 0x1adc09a82d30482 0x128c1a842418926 0x80c2ca42a182c6 0xa9e16288388547)) (q (w 0x102156c197015d 0x636e82050002 0x54c08c800309e9 0xb5e1af83968593) (w 0x105a171c5730ce9 0xcca078c0f10852 0x16c32342eb8506 0xea202dc3bf0782))))) (q (q (q (q (w 0x1cfa179c357062a 0x1a0c342866f031a 0x1b94170817085ef 0x1064070804482e3) (w 0xa5c11e40458826 0xb8602584e481c3 0x1022185c04b09b9 0x12c343430d8096)) (q (w 0xc4e025858a8623 0x1bba025c04b024d 0x132c0f641278d5a 0x6626c801883db) (w 0x190218ac2570e4d 0xfa41d5431d87ee 0xcc63158310864b 0xae2199c6530621))) (q (q (w 0x102c05142b98b12 0x9de12482768147 0x1072001c00301b9 0xcd433a40dd8ac6) (w 0xcf62318674866b 0x19d21a8c43b0ce9 0x116433a4353887a 0xd7e22d867486af)) (q (w 0x19d21b9c45d0ce9 0xcdc33a437988ca 0xdf62208674866f 0x2d21c0c43f0ce9) (w 0x102c00440b58816 0x1e20580068013 0x15e21c9c40b08cd 0xeb40ed43978816)))) (q (q (q (w 0x1fe148807e83b7 0x3b21bdc56106f5 0x158c02240ed899a 0xe76273809c808b) (w 0x16ba06ec20501b9 0xda0efc84d03be 0xe861f5840710e6 0x18b21d4c2550c59)) (q (w 0xcf401b43338666 0x8cc2bf437986f2 0x9f41d280ca8757 0xe7c1af848c8197) (w 0x136004804c86bf 0x7860f981e10ab1 0xb20f9c10b0d59 0x18ba1a9c35106a6))) (q (q (w 0x8f21dac0370d5a 0x18f21e8c8630c8a 0xfbc242425384a6 0x2141f987be87a7) (w 0x196c124864c87af 0xeb417142498622 0xf9e35684be87bf 0x20cc3d781d50af9)) (q (w 0x101c1e980ee83ab 0xca42bf40ef87de 0x17a2194c8330afa 0xf5a1e9c4330862) (w 0x118445743d7820e 0x21c415c86ad03c6 0x78e26681f9077a 0xa2e14585270afd)))))) (q (q (q (q (q (w 0x16d411b85bf00f1 0x153c37242378d26 0x62426c801c8573 0x14841974187830e) (w 0xac2197c4f309e2 0x9f40fb850b0902 0x19e20fbc35106a6 0x1c15f42b18fd2)) (q (w 0x182a003c27304d2 0x158c31c43538b36 0x13c07980b487db 0xf5416e800d0842) (w 0xb2014c0290d16 0x4cc256402d846a 0x3400d8606809f 0x23c3a887390726))) (q (q (w 0x1b043be82f90b9a 0x3ce10082a2816b 0x17cc264817505c1 0x2032118c2310aca) (w 0x3cc10b42a3875a 0x15941e486b687e7 0xfd6203833a8793 0x20e208dc11b02a5)) (q (w 0x16c434f815905aa 0x18bc1fa41538d1e 0xdc41bb42d585f2 0x14dc203437185aa) (w 0xf6216ac2d506e2 0x39c0e6437186ae 0xdde3368618839b 0xfd61d6842f0c1d)))) (q (q (q (w 0x191a1fec6370b49 0x80c31b84af07ea 0xeb424a87e10402 0x19ac3a14201826a) (w 0x12a1ffc7410c6e 0x1f9c00080730126 0xff63a083fc8803 0x21c0a284e307c1)) (q (w 0x220c1164403909a 0xf0405c812a845b 0x1254280804e8173 0xf0c10988c8809f) (w 0x201c2b282030c8e 0x100c0ef83788427 0x125434082128783 0x2e2109c3fd0c6e))) (q (q (w 0x10c41a240b9875a 0x159431f868e868b 0xff624988490d02 0x74412e82b50335) (w 0x21941a283bf0826 0x66e22683ad0cbe 0xb34294809f0171 0x27e40c83ad077e)) (q (w 0x42212ec3f50425 0x1e62e0868f00f2 0x47435181310cad 0x159434785b10b6a) (w 0x9606380248213 0x7240d2825f0a21 0x1d3435787e1022e 0x1dcc39f84ef03ce))))) (q (q (q (q (w 0x1d402041318a2e 0x1f2c0aa80418fce 0x1a8c02b865880eb 0x112c20040578786) (w 0x5563b78697050a 0x1ebc0ea85c70171 0xeb408440b9884e 0x20cc22982a307ea)) (q (w 0x2e2084c68903fa 0xebc11b40b9889a 0x124c14385650eee 0x44c2c041d5840a) (w 0xf5c33981f48227 0x21320fac0870d42 0x115a090c1df0242 0xf420efc5b501d2))) (q (q (w 0x20740e04237913e 0x1ec43d985a68383 0xe440fe87450a86 0xc9e1fb8326856b) (w 0x1a7c02981370435 0x187402b4053823a 0x1cba02bc5650faa 0xaba1a2c6b3003a)) (q (w 0x1682157c10b0532 0x1a42120c2410c7e 0x197c03e803d065a 0x1fa40bf812b0826) (w 0x7443678427075a 0x1f6226857d0a42 0x4ae22785210af9 0x182109c61d0425)))) (q (q (q (w 0x86c168826f0286 0x125402784af0f0a 0xffc3ee4061826a 0x1cba0a1c4950d02) (w 0x49a10dc1f9099a 0xcb62c481f9055e 0x50c33281db057d 0x1a0c316825500ba)) (q (w 0x199a1dfc14b0723 0xefc223862d0a3e 0x52e326866f0296 0x5421dfc3570675) (w 0x1d0431b877b004a 0xeb41ab833b0cce 0x18b40fe805d0aca 0x11a432d86830162))) (q (q (w 0xb8a012c64d0296 0x19a4316805d03b6 0xc4433780250c9a 0x9241968252804b) (w 0x50c10082d88297 0xd5c1ed41438c7a 0x196c040809702a3 0x50c26686b306ba)) (q (w 0x52c1f786830162 0x82a04bc0250c9a 0x1f442e7834f0362 0x1fcc1b186b70e4a) (w 0x3ba0a1c63d030a 0x14ac26684c10ef2 0x634340814281df 0x25c07782018cce)))))))))) (q (q (q (w 0x19340a580250672 0x2372012c3110cde 0x61c254815f0dce 0x25e2c481f9055e) (w 0x1a0c174825d06e1 0x6c428340ef8292 0x73c08d87e50eae 0x17542fb84150dea)) (q (w 0xb3407985910c26 0x159433e83c30406 0x954340849300ba 0x3bc27383df0237) (w 0x8ac1f583030a4a 0x3be33f82550926 0xb9c248847d080d 0x18b20a5c3eb074e))) (q (q (w 0xf12077c53b01de 0x26c2d485bb0636 0x4dc2ca859f002e 0xebc1918807026a) (w 0x159421c86810eee 0x196c02e849303fa 0x924181862d0cfe 0x5e326802501de)) (q (w 0x6dc20280d50da1 0x1f0432d405d84a6 0x3560ff81fd0cca 0x67c32d868900f1) (w 0xeb41d8863f06ae 0x1a0429280d50aca 0x19fc249805d0126 0x5e012864d002e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,33549979156314267614167064),(1,1468230108203786275),(2,25390246441301877132255268),(3,57430876329223455153307804),(4,878288799226093659),(5,905323592807555193),(6,106664910143639),(10,7869763114865550529410070061744152),(11,72846082621488211075997781),(12,1085478023397187737),(18,1085494518890528948),(19,72845750562080487003160745),(20,4462657537224414333568916420460635),(22,66498890031610685111419036),(23,222656339492894),(24,110513066680473),(26,959366237707886745),(28,13020446739),(29,123157383282747),(32,265743168031703059),(34,85232664893609171287957532),(36,7822234731155253559447),(37,8523404690430362845334),(38,5977456734395329339483),(39,7181017129),(41,973050794596501688066184019993),(43,34155733455314626705530930),(45,27808430166948362624114706),(48,17780128371550068134953155033324396568),(49,873797844385079445),(50,1067480119575486633),(51,132506655137993),(52,4132421980222996709406),(54,1013428677709832349),(55,810733705035440277),(56,64079414876232159922946197),(58,252559717467209249977320931362),(59,252231819058208793),(61,131945355190313),(62,481938492550193210),(63,72542485994923212181602457),(64,8892375605648502759575),(65,8302007711304795758728),(68,123707340472473),(69,106663500832919),(70,131956428382281),(72,4095659111308043993116),(75,596758434229893680798989844632),(77,274750365541539848),(78,128657089167396),(79,28413151371727647390736414),(80,118757927362708),(81,123159530135625),(82,1085491219281666229),(84,3579091738697908314141),(85,2804229382568962916361),(87,85232590976020240381853719),(88,1917027),(89,8302039257396532437167),(90,71939609671755917717594203),(91,117110539198617),(92,4169401059855697395767),(93,131953275003048),(94,1906771832616264286537480967405586),(100,9445818436616130519200),(101,8892344075502637981849),(102,131953879056552),(103,12433546905177393946658),(104,1153051810426503344),(105,8302034753247350751421),(108,270367),(109,3800358079344857653273),(110,8052381560231234649366497159700526),(111,56631359135829),(112,12282355862),(114,30790016974879),(116,218259165700130),(118,9445818463007362482345),(120,29319919523408865856339994),(121,218257487732787),(124,8781690632658748956855),(127,279803768798023839199522947097),(129,1085491216932651161),(130,50033483948105),(132,299615645166757388103681761333),(134,102816485286051),(135,8892344068355275432072),(137,127005875314782),(141,164715276931865664466363100730172901859353),(142,26374594578),(143,34638576132137),(144,1035928530884796569),(145,14564368480),(146,72846451646458172703940777),(147,1085494516071604382),(149,7181443151),(152,7584178258),(157,436900847008587801),(161,445709192163436006079598075938),(163,508953492304863273),(164,15705358406),(165,9445818462457204277449),(166,8301877106917078532249),(168,123709554868314),(169,279805581854648817421729906716),(170,69823731178885417072517150),(172,213312839983132),(173,8560113508450185797768),(178,104465886994595),(179,16107036779),(181,4464440855001540378649),(182,181974409265182),(183,1925178),(184,7969952816527339593890),(185,59380205166659),(187,972829750274228279),(188,9445818456959310561487),(189,31132717862433863353253918),(190,91882494613611198869192712),(191,3579082716103880130606),(194,12080971813),(195,8892123369982295048344),(197,918833841128571028),(198,13422469189),(204,102816485318825),(205,4132548107403929542741),(206,4746658321255195987923600290365594),(208,23576045938032805247492126),(212,486422848375021603),(217,1085497817156591772),(218,30830486299436118354182174),(219,1085491217872265369),(221,99517077930132),(222,132506655039689),(224,66463225414109136984164693175081164830),(225,91882494613610099357548552),(226,91882531750321765860360232),(227,27808430139939960274649122),(230,3505232689414258737191),(232,770095),(233,2877899263073795112969),(234,31132976152882442091610136),(235,1013419879603437721),(236,72846045628913724291244184),(237,109957270380564),(238,127558852796623),(239,29017724925966758120275998),(240,9445818463005818871975),(241,8892393620048757203097),(242,1787982934243164194),(243,7584178238),(244,7584047183),(245,13825925270),(246,8892371093803075444872),(247,127558852468899),(248,123709555138719),(249,1085498917339799713),(250,110513200898201),(251,77380144844449417507807322),(253,544964695325745172),(256,7379508369781428781109),(261,25692477869176789232009237),(262,1486240109874995269),(265,3948040127672446550069),(266,1013428673683030152),(269,1085494516071604360),(270,8892344074404938490016),(275,72846082639509206857064617),(278,255045269911666702983866146846),(279,36574175471427284531486773),(280,400211945166682654925679585151531044192302),(281,213862461562910),(282,8117540287063461896354),(283,15503835319),(284,8781690619464139595927),(288,2454426607009532355620439941619746),(289,46734747664413),(290,13490380953),(291,819754098429173796),(292,12215287865),(293,101855136591338747010973714),(296,13825990843),(297,92367097372725),(301,9445651802879423676575),(302,481935193612419125),(305,3505232689414258737198),(306,32989308706842),(314,117111680049321),(315,66524144902191),(316,16108044324),(317,102816619602077),(318,13691756725),(319,855783446815178909),(320,46734747705364),(323,6912696367),(325,6912663599),(327,131957167390888),(329,2089281327771703564663349313855513),(333,102816619421846),(335,490934695480336409),(336,129208119910569),(337,6107603021),(338,131953879072871),(339,13221331047),(342,405663438806768332667537969678156092948503),(343,1153045211947335839),(344,123151409913876),(346,18777536180882470990585378895202418716),(347,4631060530),(348,7859186777094219964565),(351,1531994),(352,28714866191679408484761641),(356,449221575695813872622077860534568731607079),(357,14499627259835474739218),(359,270246767524782099),(362,1058472921126215863),(363,130306625151181),(364,737338),(365,7527127365519842476188),(368,131957033337000),(369,1925210),(370,132504977023134),(373,959367338091946047),(377,4888650045273640889186314660389040),(379,131957100544200),(384,1468225710895726663),(387,46734613487686),(388,132506654941295),(389,131957033582792),(390,1008925627771322520),(392,120),(393,17248944352),(394,4464440851152645595156),(395,11476992165),(396,16108011614),(397,6577430605),(398,1013427027637010588),(399,72846082639502610794053768),(400,8560212598639050645640),(402,14295670937),(403,70125999531862744760877192),(404,1765473183718842423),(407,817073070873525210441589473322),(408,900812294651559956),(409,900812294651691044),(410,113813212455002),(411,112713566543962),(414,14966972506),(415,1040440927611838622),(416,110514274754718),(418,8560329691678599676073),(419,53332622811168),(421,15435939910),(424,123709890863194),(425,191869879681052),(426,8892371074559071535267),(427,15101321306),(431,77380144799410671515336794),(433,59378191736873),(434,101553901350688712183808008),(435,544968543952085028),(436,7583785007),(440,123709555261530),(441,123710024704090),(442,8892375605650046779545),(443,277330609097560014254196015134),(444,14966702170),(445,3652874208093711826997),(446,121510330343514),(447,14295687321),(448,121510330736730),(449,1085498367181136041),(450,1085494518890488010),(452,71939609590684527153717406),(453,127006949097630),(454,123709823819924),(455,32946032750837417132834852),(456,8633977029992548835381),(457,1008928925903208539),(459,15704997979),(462,116561655193636),(464,123708548432030),(468,83571004350517),(469,213862192758814),(474,8892371088304913178782),(475,14757800629119163580434),(477,1085491217872265376),(478,1085491218006483097),(479,127008694149210),(480,100615582441562),(483,103366240018453),(484,3615944689500274851893),(485,110016382146554405914509348),(488,127007418990775),(489,3579087231798336765996),(499,1085495069048881310),(502,3468402267055121195059),(504,70126220906301326028431511),(505,14647012065089897799716),(506,50033483751453),(508,128658296979624),(510,255044967680112714636876693534),(513,122058072858727),(514,1085491220020011161),(515,15101321390),(522,1468216364308684869),(528,106665380077737),(529,132506654990537),(540,3615944675205281366052),(548,8892344074954157187225),(555,3542202753600092225566),(571,9445746397716005126303),(572,382851601817575460),(575,4095659093715321077788),(577,16106971198),(578,1044962122244227267),(590,56630956286002),(591,123707340161048),(592,58829979541554),(594,954870333856481429),(596,132507192090782),(608,1058473471284469929),(610,127558852534455),(615,164715442476816089934420933400246186344466),(616,633893310161398315570353668255),(617,127007083274393),(618,16107036775),(631,7584178250),(635,1153054008040349856),(647,7382818854),(648,235231277369251942769885536290),(650,4464575970687882510377),(658,6913015887),(662,130857454854339),(665,12282355881),(674,8892344074404737130656),(677,8892407127548030836895),(687,382851602958426140),(701,62129588052009),(705,12281823271),(710,213859441066002),(712,216058464321554),(713,130857387499686),(714,218257487577106),(717,220457182003228),(718,224855362748446),(722,213310356422684),(723,2804125800877313556508),(724,217708402933788),(725,220457316237342),(726,222656205258780),(727,12752183449),(728,213860246470686),(729,2878034383708946268188),(730,217708537167902),(731,3219755),(732,3219787),(737,1080966177231274096),(741,9445746397716005167257),(742,127007083389081),(743,445889352217042980),(747,3252519),(753,486421748863377444),(758,2877975834164675854366),(759,98967321673826),(760,1342130966160039973),(762,3187015),(764,3252551),(774,62129319616557),(776,1085471976418779296),(779,7248633924),(780,4132548110150694977566),(781,15906717853),(782,436895898602479645),(783,11208081511),(784,7181492262),(785,100063678767145),(786,14295670941),(792,123709890928730),(794,328801260268757017),(795,7181082669),(797,12483739711),(799,216059739791394),(801,8892375574860164022408),(802,113261980008599),(803,3136257265096450080786),(804,126449542045732),(805,77379554490087315307069596),(807,544964694386090003),(811,382836758209134611),(812,26106159122),(815,6510313503),(816,873787398487719957),(820,132506923622601),(821,382838407678042141),(822,30790016974895),(824,360328106927792153),(827,7584096335),(829,123707340431513),(832,46733002711075),(836,66524144902175),(839,215509513912350),(842,4464494904794943995929),(843,7382458423),(844,58830785093723),(845,6510043167),(847,216059135492124),(849,14315182349742510612508),(850,127008694247631),(852,1085491218946179253),(853,16108044330),(854,132507192058014),(857,127005875314841),(858,7248601124),(859,53881774612516),(860,1085491220087218353),(861,127007083274406),(863,5570592804),(864,127007888842902),(865,6912770084),(866,7584145470),(868,596759038729728511354462388382),(869,127005875314838),(871,6510305342),(872,1085497267669508265),(874,1532010),(875,16108011631),(878,647230),(879,1013427026294808729),(880,8892344072205713907872),(882,959373385405841557),(888,12550856854),(889,7584145446),(890,6912786470),(892,7584145478),(895,252231819259576340),(898,508960090515644448),(899,12550840484),(904,132506722296015),(906,123708548505753),(909,1153054008510218409),(911,6510313551),(913,117111277412505),(922,59380205264969),(923,69521056871586679282237592),(926,265743167897444377),(928,7181344845),(933,117111143178393),(934,7584178270),(936,1071983718196240547),(937,50583239802953),(939,270246767524913172),(942,508960090515800137),(943,495452590436704297),(944,3136198723250170396697),(947,59380540547113),(951,6308716599),(952,7181492318),(956,1071984270166532259),(958,127008492921033),(960,91816133935174),(961,62128984006692),(963,8191327246863545155742),(966,59380540809289),(967,12282224793),(969,8892344074404938457247),(970,127006345191593),(971,8892402627797768020144),(974,14496415815),(976,7382769755),(979,130857387499689),(983,6510010399),(992,12550856857),(995,4464440855001540362265),(997,32439351566374),(998,62129588101175),(999,155586130198558),(1000,4899495972),(1002,53332018872397),(1003,1085496718383702214),(1006,53881573171253),(1008,7181320242),(1011,32439351566358),(1014,7181492286),(1015,436900847008981065),(1021,990910679572979865),(1023,4132561623149539852316),(1025,6107414559),(1026,53332421550153),(1027,213860716535842),(1028,831929559864841930209755471897),(1031,59379332751396),(1033,544967994061987881),(1035,970578844264804520998457384985),(1037,544968544220520489),(1038,1801489334609272867),(1039,9445818463007429755053),(1041,127006143865001),(1042,85232590967013041462542359),(1044,130305551278274),(1049,7583752239),(1052,7248601156),(1053,11073888363),(1054,843823),(1055,7248076835),(1059,117110136406169),(1060,6913007695),(1062,12282282137),(1063,131952670105653),(1074,277330609097704149235897352222),(1080,8892402629997261234345),(1082,9740209672178912002072),(1083,123709890928812),(1088,463901551501918253),(1090,12550856870),(1091,8892398125847408255189),(1099,8523395661787611512982),(1100,131407411994782),(1103,13825990839),(1105,132506654793897),(1106,127006949236919),(1108,855784545655709849),(1109,127007083389097),(1115,120960574726297),(1119,1085494515132055688),(1123,16108044356),(1128,123157786034344),(1130,13691691172),(1140,15705358447)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2438096,get4 s2438096 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2438096 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xd9406386950025 0x8c2cf8603038e 0xf242b1855f100e 0x1adc09a812f026e) (w 0x199c0c6867f0926 0x193400b84690a76 0x4e188866f004a 0x3401b829702c9)) (q (w 0xdc40a882f105ea 0x22200bc3eb03e2 0x962c4811109ee 0x158c33c82130d05) (w 0x1e6326866900bb 0x22633288230cb5 0x82a03cc01300f1 0x1f5432c80150356))) (q (q (w 0x11e432b805f092e 0x7ec10b84390ec2 0x19e431e81850d02 0x4c3268303002b) (w 0x1a3c1e9871e81ab 0x4bc09b863f02aa 0x159434a827700ee 0x2c4316865b048e)) (q (w 0x19e433484d31156 0x1e406a80130c9a 0x1f0408d862c80ef 0x174332865b09ce) (w 0x21242b181ff03fa 0x10cc2d240798cf2 0x36432f8807068e 0xff42b2888108a2)))) (q (q (q (w 0x124c340883d00f2 0x1e629d867f0cf2 0x4c326830300ee 0x6431640778cde) (w 0x924326825304aa 0x13341a2401980ee 0x55416c407783f2 0x80403b865b0f5e)) (q (w 0x19343338679100a 0x197a03bc0130032 0x158c2af83fd0866 0x19e4249883d0792) (w 0x1dc03c82d30cfe 0x22a203bc0130c9a 0x1e60b181270532 0x84433282410ac9))) (q (q (w 0x19e432487c1025e 0x124c33382550c5a 0x94c31680790cfe 0x64124864d04aa) (w 0xc4433780770026 0xb5412e86828027 0xdec3514019877e 0x1dbc04f85b10aca)) (q (w 0x7a413b868903fa 0xeb4342865b0212 0x6403bc3f50546 0x663268013077e) (w 0x7ec32b805f099d 0x61442785cf028e 0x7f426985650c7a 0xc0c342865b0c5a))))) (q (q (q (q (w 0x924455825280bf 0x50a00cc64d0032 0xbdc333818d0542 0xb8a03cc0130d02) (w 0x193403c82f700ee 0xe4203bc0130032 0x92412982a10d66 0x6600c864d00ee)) (q (w 0x54c116866b0bd9 0x183441e80e706de 0x15fc1a5857d0926 0x1b5c342867f0a1e) (w 0x9540fa862c80ef 0x1dc326824904a6 0x95433d862c813f 0x4c03b824904a6))) (q (q (w 0x6633780190c9a 0x54066857500b9 0x193403c83031156 0x17a00ac0130032) (w 0x15c2b2818d00a6 0x1a3c31f87d50c3a 0x196c0fe87af1066 0x19e43428677002a)) (q (w 0x4c00c864d0d02 0x954359862c802b 0x193400a824904a6 0x27c33340158cde) (w 0x19e4342867f045e 0x4c00c864d002a 0x154a009c3110cde 0x1e5a00ac3a70996)))) (q (q (q (w 0x6c35681ed05ca 0x132c1fb84050f26 0xd7c04180368033 0x162408883fb09ee) (w 0xa14072837680a7 0x15140f9838280af 0x17e1a9843680bb 0x1de06280c7043d)) (q (w 0x17c30481b107e5 0x6433387d1086e 0xd3c21283b908d2 0x13a405e405f80ee) (w 0x74436a844d0256 0x1e8436785630406 0x19e4332838f089a 0x1a141a7805f0076))) (q (q (w 0xe9c193405f830a 0x1842b240778996 0x1f4400880f3071e 0xb1400780770cce) (w 0x12542f384af0386 0xee43ff85ad0b52 0x19c424f400f8d0a 0x14ac00a8667003e)) (q (w 0x13fc1a683490d06 0x562c4863d09f6 0x641d3881f10ed 0x852030c5890996) (w 0x14402c862d07f6 0x30418a849e80b3 0x127a03bc059043e 0x1dc00781ad0f8e)))))) (q (q (q (q (q (w 0x540308667003e 0x5631e868509f6 0x113436781d102fd 0x17c00a803b0cf2) (w 0x1934009822b030a 0x18642ba863a802b 0x12cc00784ff0d06 0x6c434482770c7a)) (q (w 0x196c37f83670186 0xd3c35f886480bf 0xe3c22684ff069a 0x1a2402f803b0cf2) (w 0x12cc0c2865b03fa 0x563268013002a 0x99c2bf81cb032d 0x1634138803d023e))) (q (q (w 0x16b42d285df0bd6 0x9b40b7403d8186 0xb44334866680bf 0x18f402f803c80ef) (w 0x125c0fd85e300ee 0x158405884950932 0x18f40c285ef0962 0x5600a864d0d0a)) (q (w 0x1ab42a586970cc9 0x1624438855d0a26 0x4a01ec1f9099a 0x2443ff405f837a) (w 0x11b41c7842b026e 0xe1c02f86670fde 0x144c2ab86890ede 0x7f40fc84cd0f42)))) (q (q (q (w 0x196c01e8679089a 0x193434284fb1146 0x20a41e64077802a 0x133402e8123090a) (w 0x13ca03cc68508d2 0x17742da81950656 0x128409780e900ea 0x2c434184ad0aca)) (q (w 0x1e443b81a30a16 0x1a140ba84b3007a 0x1d613b868903fa 0x3c202fc05f0d09) (w 0xdb405684ad025e 0x169434785c90cb2 0x1b5203cc2cb0b36 0x2fc10c40838c6e))) (q (q (w 0x1e4215846f0182 0x17c33387ef0106 0x144c29687790072 0x1b3c3d0876f0c76) (w 0x4c03a8679089a 0x1a240fe8077099a 0x228c32d864d04ee 0xf6a00ac685002a)) (q (w 0x1de41c584070116 0x121429587d70982 0x4404d4039899a 0x14c02c862d0eae) (w 0x30c37f40598c62 0x16602c865b06ce 0x1f1c0d6829f001d 0x9ac0648664801f))))) (q (q (q (q (w 0xdcc1b3876f006e 0x172c1af865b0896 0x1624318811100a6 0xb440d585a880a7) (w 0x20fc1b185e30b2a 0xccc3e3864f001e 0x1f4402c80530c5a 0x7c31e81850cce)) (q (w 0x3e00986310032 0x14e00a82bf0b85 0x14a02cc06f079d 0x3e00a864d001e) (w 0x443e381ad0385 0x196c2f287c10c5a 0xb62029c1fd01e6 0x3e007803b002a))) (q (q (w 0xf6c30d882900b1 0xf8c01c848506ea 0x17432d803d06ae 0x18c434284cd1146) (w 0x1cf42d240398026 0x42d8863709fe 0x1a5c14286dd0c32 0x1ebc25982d904ee)) (q (w 0x1a14451865b0cf2 0x54007864d0072 0x1b740d481b4807b 0xcba02cc2850f96) (w 0x1a3c2db85b9032a 0x4ac09782c705a2 0x1a0c25684ab0c6e 0x12cc02c82e30162)))) (q (q (q (w 0x6f433382770f5e 0x19e4451865b007a 0xe40ba80130d0a 0x3e3268015001e) (w 0x563a6844b0ef9 0x18f4066857b0da9 0xe6007853b0c9a 0x13bc3a6840f0261)) (q (w 0x5dc2c0403d8d06 0x196c0b78059850a 0x11a400981230542 0xe6007803d0072) (w 0x196a02ec53b051d 0x16c40ac8113056a 0x1c14215842901b2 0x5d43d386670eba))) (q (q (w 0x59c28e868300ba 0x1e840f4844d0a26 0x3c29d864d0cf2 0x39c0b640398072) (w 0x79c0e4836b041a 0x231c35584ef0e9a 0x176171853b0d06 0x206a007c00f0072)) (q (w 0x42c268403984de 0x6fc0dc855b0d5a 0xe9c00c806110ee 0xb0200cc3f70996) (w 0x23a42be857f0ebe 0x19fc2498525107a 0xe440987fe80bf 0xd34326853b02de))))))) (q (q (q (q (q (q (w 0x19fc31e81850d86 0x98c2be403989ce 0x1ec36b86c50ebe 0x149402f80390d0a) (w 0x18f432685ef107a 0xe6007867f0926 0x52415980530009 0x19fc3b384ff0d86)) (q (w 0xe7c17240058d06 0x162425485530aaa 0x112c09183d880a7 0x23a40a4857d05d2) (w 0x186440850680bf 0x16240a588870da1 0x15940b980f280df 0x16d430a80e90a0e))) (q (q (w 0x4bc33f84930b3a 0x14240684075826e 0x160433d80970506 0x162434484550cb6) (w 0xd0c255407783f2 0xc6c2b287dd008a 0x1724074802305a2 0x1dc2d585b500ea)) (q (w 0x19fc2498129025e 0x182011c53b09ce 0x16742da861501e6 0xa244428664808b) (w 0x14c32d85810306 0x35c344845500ee 0x1f4427d834d008a 0x20f401186b5095e)))) (q (q (q (w 0x139c33f84930a4a 0x1bc33382e30a76 0x1b5c3ce86f88047 0xf8c01180458d0a) (w 0x4c234867f00be 0x8e007864d0072 0x1b4401384fb054d 0xf2c35a4039874e)) (q (w 0x159444080e9025e 0x16742da861501e6 0x15d400240538926 0x2344361834d071e) (w 0x18f40c285ef0076 0x193429d80130772 0x3c33f80230926 0x143c2ba88e8800b))) (q (q (w 0x7f432d8885028a 0x124c3ee85650cca 0xb24310403b8cfe 0x180434188e90d32) (w 0x14942da85d70b3a 0xecc029405f8cfe 0x3f4141861080a7 0xb3c04a826704d6)) (q (w 0x18b401f80470086 0xba415e8723076e 0x14c40e817b032e 0xee4115805f09ce) (w 0x158c44081750a76 0xbc2ef85ab0076 0x149441e86790d36 0xab201fc67f0926))))) (q (q (q (q (w 0x1f9c3f686cf029e 0xfc32d863b0f96 0x16ac01785c90bbe 0x149433c86650d36) (w 0x158c440883d0926 0x2aa01fc67f0076 0xd1c23886f5060a 0x18b40a280990276)) (q (w 0x38c32d87c1110a 0x1b3c02980d90f5e 0x149433c8699089a 0x22040ba883d0926) (w 0xec01f82bf0ac6 0x4c326867f000a 0x1629d8023001e 0x5d401d82850381))) (q (q (w 0x12dc2bf88d10cca 0x15f422885ab0f42 0x4c1dc864d09aa 0x124c292883d0cf2) (w 0xee011800f000a 0x1d7c2b281c50601 0xec12c85ed03fa 0x16c42ce85e10bf6)) (q (w 0x15f42bf834b08a2 0x193433c84d50d0a 0x3c41e84930a4a 0x3c33f8023000a) (w 0x73431040058622 0x190a007c7ed0ee2 0xfac247402382c2 0x42c2c483a708c2)))) (q (q (q (w 0x122c35c825a8077 0x42c2c483e30dc2 0x23c14d403f88c2 0x141bf82488087) (w 0x11c1d48004808f 0x1082002c64d0026 0x4e17882f5113e 0x1502002c0050621)) (q (w 0x11e34f85a70652 0x12029c2891005 0x4844234061841e 0xbac367406f800a) (w 0x17c002807585c6 0x199434d822b02ea 0x1e62c1850e80ef 0xaec0d7826101e1))) (q (q (w 0xbb441c84af093a 0x1bd400884150006 0xa0c11d814502fa 0x1464171844d0d9e) (w 0x16d42fc807911d2 0x124c292802f0bce 0x19fc41e86790d36 0x1dc037862d0c7a)) (q (w 0x199433c8493107a 0xe040c540038cfe 0x1403588b706fa 0x2bc2f884ae80df) (w 0xa4c2ef85c9056e 0x1f9c01785ab0002 0x1b743f6869b0f96 0x81414586cf0afe)))))) (q (q (q (q (q (w 0x19e432d863b0926 0xc000c67f0cca 0xbec06982b88007 0x110c01483d90732) (w 0x14cc13a8407006e 0xa600283e303e2 0x50409e88770059 0x174342402d800a)) (q (w 0xf8c113802900bb 0x53c0ef4029800a 0x1dbc3e580e50aca 0x1494014865b040a) (w 0x124c3328469050e 0x101a014c0030cfe 0xac16b864b03c2 0xf8c036823b0d52))) (q (q (w 0x235203bc005014a 0x1e1c3258443027e 0x227c14b845f02f2 0xf8c03681f100ee) (w 0x19fa036c589000a 0x1161f1806d008a 0x196c31d82050a29 0x19fc332863d008a)) (q (w 0x1b22001c0030052 0xc3404784d90952 0xf041bc83d907c2 0x199c08a86488053) (w 0xba400984b902f6 0x5d433f84930456 0x10543c08188808b 0x20e439a84d90252)))) (q (q (q (w 0xf6427d830d095a 0x7e41bc80450052 0xf04249866f0a66 0xb8c47440298cfe) (w 0x19e433780df00f2 0x187a022c0030cfe 0x7e404b818711d2 0x33c1ca40778cfe)) (q (w 0x19c406d812d0692 0x4a427d80770c7a 0x199c0c686490e6a 0x19fc249852508d2) (w 0x1a7a03bc62d0a76 0x12bc41c8243035e 0x1a3c00d831f058a 0xeb402982a30072))) (q (q (w 0xfac01d80170682 0x1494143802500ee 0x1e200bc67f0926 0x11433f80170dae) (w 0x5e001866f0cca 0x19b436e80e508ad 0x6e14282050ede 0x11a41028565075a)) (q (w 0x4337865b0926 0x5c001867f0cca 0x1c5433d81d68003 0x5e01a80048007) (w 0x1b4201ac1bd0001 0x66002801900ca 0xe61c181f30775 0xb5404788990169))))) (q (q (q (q (w 0x81402b403b8d82 0x142668124808b 0x3429a852c80af 0x7bc262823d07a2) (w 0x2840ee8392801b 0xfa40f1806b06ea 0x1ae00284cd00ca 0xe1203bc8a501f1)) (q (w 0x1dc1e886a9066a 0x294246810b0d5a 0x1de00283570b12 0xcfa03cc2750009) (w 0x8fc11e83e10532 0xf42024c04900f7 0x62041c711098a 0xde403d40198b12))) (q (q (w 0x16cc1d5407b81c2 0x40404c40918b4a 0x1ec31680730022 0x2440028679064a) (w 0x140409588a30c7a 0x4171868309fe 0xd433386790d36 0x1f3c05740918cca)) (q (w 0x1f9c36e866d09d6 0x18ec1028697008a 0x19e434d80910cb6 0x14ec33280010966) (w 0x6e00d865a8123 0x1994048846900da 0x6ec02883308123 0x8f40b48073002e)))) (q (q (q (w 0xa0c31d87950476 0x16432d4017800a 0x1b3c33c812300da 0x5ac020815680b3) (w 0x64c03481390b22 0x1804316832f0322 0x1674347874b0bb2 0xb4416385d1005e)) (q (w 0x8cc29184ad058a 0xb8c34180b10c2e 0x14ec25986790d36 0x1403086dd0afe) (w 0xb1409183cc8083 0x18c417186830c2e 0x164048804108d2 0x401a8667002e))) (q (q (w 0x132c04140178cca 0x1060aa865a806b 0xefc33c869b006a 0x12541f68564806b) (w 0x1134213819b0d9e 0xd403383ad0cf2 0x19bc29d86650002 0xcf41ec4035802e)) (q (w 0x18f431a82e9076a 0x18b400e830d0436 0x199c03d8087011e 0x63433c869b0082) (w 0x9f41e340418cde 0x10941a8809d078a 0x142c4807703ee 0x63402084690036)))))))) (q (q (q (q (q (q (q (w 0x92c404401b8cde 0x7402a821b0c7a 0x634333853b0c5a 0x76c40281050006) (w 0x199c0c683ad0486 0x8143f080448083 0x28c1d680410cb6 0x19bc01a86670036)) (q (w 0x199400084b3002e 0x6e02e80178a76 0x1a1400a803b0d05 0x56000801b002e) (w 0x3fc08e81330f05 0x113421380a900aa 0x173433c82b10c5a 0x159201ac3ad05aa))) (q (q (w 0x2c435581e704be 0x1a3a01dc6850d06 0xda40f48053006a 0xec455863d0cde) (w 0x400a866f075a 0x6c00b86850cca 0x144c0a28592802b 0x5432d86970f96)) (q (w 0xb8200ac6650002 0xf4000800d0542 0x5c34280150036 0x69c0108824801b) (w 0x8140578119032e 0x3a408c82668037 0x177c00d82310822 0xbc2da85c90bb2)))) (q (q (q (w 0x39436e85130b56 0x1dbc34b87cb0fce 0x196c31d82050f9a 0x19940008369001a) (w 0x600b8685002a 0x9d41d182df004d 0x7aa006c00507ca 0xd6c3a540158c8a)) (q (w 0x141f482750ff6 0x6e19b82c2802f 0x8600280cb036d 0x9f41d284490439) (w 0x6dc01080fb053a 0x141f78111077a 0x194412786268043 0xa0c36783c0804f))) (q (q (w 0xc33c867f0b5e 0x1bc0ea866e805f 0x2124367858108a2 0x18f401080930cf2) (w 0xbc32d863b049a 0xbe332867f0002 0x95c31e80130019 0xbc316824f0cb6)) (q (w 0x37c014400d8002 0x17c2fd800d0cde 0x20f4424869b0b3a 0x93c32d86650cf2) (w 0x18b412b863d0926 0x3633f8001005e 0x162415785330741 0x93c32d81f9001a))))) (q (q (q (q (w 0xbc31682570c7a 0x1d402f400d8002 0x124c41e86650d36 0x95c31e867f0cf2) (w 0xbc316824f0cb6 0xa2009c0050002 0x17c2fd80130146 0x212441e869b0b3a)) (q (w 0x93c32d86650cf2 0x18b412b863d0926 0x199c33f8001005e 0x13ec3c64013801a) (w 0xa62c484a90ab2 0x5140c381290c91 0x29401486830c42 0x19bc0fc8589055e))) (q (q (w 0x1433f866700da 0x18f432d800d0026 0xbc3168257049e 0x1b7c002400d8002) (w 0x18f412b862c8027 0x160422588968053 0x1e3c42680870506 0x445180290b5e)) (q (w 0x1d44024402f801a 0x8dc29882ff08be 0x14012806d1146 0xd6035806e804b) (w 0xee002815d06a9 0x8cc174859f10e9 0x114434183e10d2e 0x1b3c2c082e30896)))) (q (q (q (w 0x18ec3378667031a 0x5d433286790cb6 0xf600280310126 0xf4042808107cd) (w 0xbc0108035099a 0x1ab41c44021801a 0x112c184857c806b 0x196c127862c807b)) (q (w 0xf601e804a8083 0x129419081810449 0x3ac13f86bb05b6 0x108c01a80f70116) (w 0xec0fc84cd007a 0x340de800505f2 0xe6c2ab40358042 0xbcc1ea403d8a62))) (q (q (w 0x155c372817106b2 0x116002803d0a5a 0x12f41f0839706f1 0x7e42668275008a) (w 0x126002805700ca 0x22c16e83970035 0xf40228037097a 0x1940fc84cd04ea)) (q (w 0x6e024800500ae 0xe2c0ed80f50cc1 0x12c1ee837905fa 0x1c4401b83f1061a) (w 0x8c00d830d004e 0x133401a801d117e 0xbc010800d0076 0x6cc23b401b8002)))))) (q (q (q (q (q (w 0x101c29586ad0c36 0x8c0c7855b0aba 0x1624033801d021e 0x13340fc80210036) (w 0x18f2006c005001a 0xbc006801b8c46 0xa9433f400d8002 0x17422683188043)) (q (w 0x8e2011c00d0cf2 0xa0c2bf8513114a 0x8c013c7950d96 0x400580408047) (w 0xc3a017c0050046 0x1a6c36e836903a6 0x199c0c68685011a 0x199433c863b0cde))) (q (q (w 0x8c0ba8093002e 0x4020800d005e 0xf8c11a40178046 0xc74185801d02b6) (w 0x189413a802b0886 0x1400680170006 0x143c07381a08007 0xc643248483050e)) (q (w 0xe8433f86670dae 0x14cc00a803306c2 0xc337822b02ea 0xe00b800d0cca) (w 0x5c00080130081 0xc00680208027 0x4e0098003804e 0x169413381a704c9)))) (q (q (q (w 0x1d4c12185b1081a 0xb8c1d68053020a 0x160446388330dba 0x6343428667040a) (w 0x199432d863b0cde 0x3401880030026 0x40018041000a 0x14122800a8007)) (q (w 0x56201867e8027 0x144c00a88a5097d 0xa0c2c0857f0896 0x4c00182e10b5e) (w 0xc000801b001a 0x600180010052 0xa540814003857e 0x4442c480c90556))) (q (q (w 0x199c0518002801b 0x2dc1398013001a 0x2006c0050002 0xbbc18340138aea) (w 0x11c2fa851b0a7a 0x22428281591066 0x192440787d10966 0x90c02882290252)) (q (w 0xafc1d6810503b6 0x1a140ba827304b2 0xc4333818d001a 0x1400080b70cde) (w 0x88c0048062802b 0x2ec1348007057e 0x9ec03f82a9020e 0x196c00282730522))))) (q (q (q (q (w 0x96433c83130172 0x5405b866f0d0a 0x140018001001a 0x1441f780a68013) (w 0x2c00f86670502 0xeb40048111029a 0x2dc00a866f0006 0x12004c0050002)) (q (w 0x88c002400b84e6 0x561108004801b 0x1200bc6250009 0x1cdc002401b84f6) (w 0x7e0cc8004803b 0x12010c0650009 0x1c1c00240238d52 0xbe0868004804f))) (q (q (w 0x672002c0070009 0x3b4128858903b2 0x7c0fc8021007a 0x24266802f00f2) (w 0x132003c0010016 0x10c18b8269000a 0x6c00a82910de2 0x1e8433c40058016)) (q (w 0x5c091802c802b 0x5e2348001004e 0x5400b806d07f1 0x5e001801311d2) (w 0x11fc06e812d03c9 0x13c291828d0b6a 0x160028000803f 0x1b3c095813b003d)))) (q (q (q (w 0x18b433c8015089a 0x2cc1c640158012 0xc54039805107b6 0xdc06480fd0132) (w 0x2c1f1803f0d4a 0x199c00885890002 0x1432d80150032 0x18b4003863d0052)) (q (w 0x4c05886830012 0x1a0a002c003002e 0x42ba80271076 0x17b2002c0050d0a) (w 0xdbc379883d045a 0x1b5c24184b501ce 0x412c86850632 0x19fc24980050cde))) (q (q (w 0x3c228822c800f 0x149428787710fda 0x19bc00082590cf2 0x1b42007c493000a) (w 0x4a41ce86b509f6 0xfe40a281f9030e 0x3c00280090a1e 0x1c009868311d2)) (q (w 0x1c400e40118cfe 0x8c38d800d0056 0x162400882910036 0x4c34188e9001e) (w 0x14004867f000e 0xa003c0010016 0x412c867900fa 0x4c34180050cde))))))) (q (q (w 0x199c27d8734801b 0x4005803901da 0x1433785890162 0x1a7c40b86668017) (w 0x16c21780670c8e 0x2431682070412 0x19bc1d684690a76 0x9432d4009800a)) (q (w 0x1f843a0804f0012 0xc1d6800b0c7a 0x1c002866f001a 0x1442001c0130d06) (w 0x79c0e481a5022e 0x231c35584ef0e9a 0x1a0c001868504f2 0xc4400082590026)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h44 h50 h52 h58 h59 h61 h62 h63 h64 h92 h107 h114 h125 h126 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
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
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3935 u62 62) u126 126)
  have u66 := (R (R Z3936 u62 62) u126 126)
  have u3 := (R (R Z3975 u62 62) u126 126)
  have u67 := (R (R Z3976 u62 62) u126 126)
  have u8 := (R (R Z4011 u62 62) u126 126)
  have u72 := (R (R Z4012 u62 62) u126 126)
  have u96 := (R (R (R Z4100 u32 32) u62 62) u126 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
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
  have good : Claims4 f s2438096 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z1225 57),Z2265,Z3670⟩,⟨(R u107 Z504 107),(R Z1532 u126 126),Z2476,Z4158⟩,⟨Z752,(R Z1795 u67 67),(R u50 Z2760 50),Z752⟩,⟨Z980,(R u71 Z2003 71),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z980⟩⟩,⟨⟨(R u6 Z261 6),(R (R (R Z1317 u89 89) u92 92) u122 122),(R u125 Z2318 125),Z3868⟩,⟨(R Z576 u92 92),(R u96 Z1617 96),(R u57 Z2505 57),(R Z576 u92 92)⟩,⟨(R u65 Z821 65),Z1848,(R u63 Z2820 63),(R u65 Z821 65)⟩,⟨(R Z1053 u69 69),Z2048,Z3352,(R Z1053 u69 69)⟩⟩,⟨⟨(R u1 Z379 1),(R (R Z1373 u92 92) u123 123),Z2362,Z4049⟩,⟨(R u6 Z647 6),(R u65 Z1673 65),(R (R Z2642 u113 113) u123 123),(R u6 Z647 6)⟩,⟨Z882,(R u6 Z1914 6),(R (R (R Z2884 u52 52) u64 64) u184 184),Z882⟩,⟨Z1105,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3424,Z1105⟩⟩,⟨⟨(R Z443 u2 2),Z1440,(R u107 Z2415 107),Z4086⟩,⟨(R u7 Z701 7),(R (R Z1742 u66 66) u114 114),(R Z2696 u114 114),(R u7 Z701 7)⟩,⟨Z931,Z1958,(R u57 Z2927 57),Z931⟩,⟨(R u71 Z1155 71),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3545,(R u71 Z1155 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z1232 57),Z2275,Z3745⟩,⟨Z512,(R u63 Z1550 63),Z2483,Z512⟩,⟨Z772,(R (R Z1821 u44 44) u164 164),Z2782,Z772⟩,⟨(R Z999 u92 92),Z2019,(R u96 Z3310 96),(R Z999 u92 92)⟩⟩,⟨⟨(R u70 Z278 70),(R (R Z1321 u92 92) u122 122),Z2331,Z4024⟩,⟨Z590,(R u96 (R Z1635 u92 92) 96),(R u50 Z2560 50),Z590⟩,⟨Z845,Z1860,Z2829,Z845⟩,⟨(R u6 Z1069 6),(R Z2059 u72 72),Z3375,(R u6 Z1069 6)⟩⟩,⟨⟨(R u65 Z396 65),Z1379,(R Z2380 u126 126),Z4059⟩,⟨(R u70 Z661 70),Z1698,Z2678,(R u70 Z661 70)⟩,⟨Z902,(R u6 Z1921 6),Z2890,Z902⟩,⟨(R u7 Z1124 7),Z2158,Z3446,(R u7 Z1124 7)⟩⟩,⟨⟨Z460,(R Z1475 u89 89),Z2435,Z4114⟩,⟨(R u71 Z714 71),Z1746,Z2703,(R u71 Z714 71)⟩,⟨Z939,(R u7 Z1968 7),Z3095,Z939⟩,⟨(R (R Z1184 u8 8) u32 32),(R u107 Z2253 107),Z3602,(R (R Z1184 u8 8) u32 32)⟩⟩⟩,⟨⟨⟨Z161,Z1271,Z2289,Z3757⟩,⟨(R Z521 u67 67),(R u96 Z1561 96),Z2487,(R Z521 u67 67)⟩,⟨(R u96 Z784 96),Z1828,(R (R Z2804 u114 114) u126 126),(R u96 Z784 96)⟩,⟨Z1013,Z2028,Z3319,Z1013⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1344 u59 59) u155 155),Z2340,Z4033⟩,⟨(R Z627 u69 69),(R u96 (R Z1639 u92 92) 96),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),(R Z627 u69 69)⟩,⟨Z856,(R Z1875 u5 5),Z2838,Z856⟩,⟨(R u6 Z1077 6),(R u57 Z2074 57),Z3382,(R u6 Z1077 6)⟩⟩,⟨⟨Z421,Z1389,(R u63 Z2392 63),Z4066⟩,⟨(R u70 Z673 70),(R u50 Z1705 50),Z2682,(R u70 Z673 70)⟩,⟨Z916,(R u70 Z1935 70),Z2903,Z916⟩,⟨(R u7 Z1130 7),(R (R Z2166 u105 105) u122 122),Z3488,(R u7 Z1130 7)⟩⟩,⟨⟨(R Z469 u66 66),(R (R Z1505 u32 32) u62 62),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4132⟩,⟨(R u71 Z723 71),(R u107 Z1774 107),(R (R Z2722 u61 61) u181 181),(R u71 Z723 71)⟩,⟨(R Z948 u67 67),(R u7 Z1977 7),(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z948 u67 67)⟩,⟨Z1196,(R u107 Z2257 107),Z3613,Z1196⟩⟩⟩,⟨⟨⟨Z187,(R (R Z1292 u58 58) u154 154),(R (R Z2301 u61 61) u173 173),Z3824⟩,⟨(R (R Z552 u44 44) u140 140),(R u96 Z1566 96),(R u57 (R u50 Z2497 50) 57),(R (R Z552 u44 44) u140 140)⟩,⟨(R u1 Z804 1),Z1839,(R u63 Z2811 63),(R u1 Z804 1)⟩,⟨Z1031,Z2039,Z3325,Z1031⟩⟩,⟨⟨Z368,Z1365,Z2356,Z4040⟩,⟨(R u6 Z638 6),(R u1 Z1650 1),(R (R (R Z2618 u52 52) u59 59) u179 179),(R u6 Z638 6)⟩,⟨(R Z866 u2 2),Z1884,(R Z2856 u127 127),(R Z866 u2 2)⟩,⟨(R u70 Z1099 70),Z2117,Z3388,(R u70 Z1099 70)⟩⟩,⟨⟨Z433,Z1428,(R u107 Z2409 107),Z4074⟩,⟨(R u7 Z694 7),Z1720,Z2692,(R u7 Z694 7)⟩,⟨Z925,(R u70 Z1946 70),Z2909,Z925⟩,⟨(R u71 Z1148 71),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3505,(R u71 Z1148 71)⟩⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z1512,Z2465,(R (R Z4145 u62 62) u126 126)⟩,⟨(R u71 Z730 71),(R u107 Z1780 107),(R Z2749 u113 113),(R u71 Z730 71)⟩,⟨(R (R Z973 u52 52) u148 148),(R u71 Z1994 71),(R (R (R u125 Z3155 125) u126 126) u127 127),(R (R Z973 u52 52) u148 148)⟩,⟨(R u96 Z1207 96),Z2261,Z3645,(R u96 Z1207 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z1226 57),Z2266,Z3689⟩,⟨Z506,Z1534,Z2477,(R (R Z4160 u62 62) u126 126)⟩,⟨(R (R Z760 u8 8) u32 32),Z1799,(R u50 Z2765 50),(R (R Z760 u8 8) u32 32)⟩,⟨Z981,(R u71 Z2004 71),Z3307,Z981⟩⟩,⟨⟨(R u6 Z262 6),(R (R (R Z1318 u89 89) u92 92) u122 122),(R Z2324 u105 105),Z4015⟩,⟨(R Z577 u92 92),(R u96 Z1623 96),(R u57 Z2506 57),(R Z577 u92 92)⟩,⟨(R u65 Z824 65),Z1849,(R u63 Z2821 63),(R u65 Z824 65)⟩,⟨Z1057,Z2049,Z3353,Z1057⟩⟩,⟨⟨(R u1 Z383 1),(R (R Z1374 u89 89) u123 123),Z2366,Z4052⟩,⟨(R u6 Z650 6),(R (R Z1687 u105 105) u113 113),(R Z2643 u113 113),(R u6 Z650 6)⟩,⟨(R (R Z894 u66 66) u114 114),(R u6 Z1915 6),(R (R (R Z2885 u52 52) u64 64) u184 184),(R (R Z894 u66 66) u114 114)⟩,⟨(R u7 Z1116 7),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3425,(R u7 Z1116 7)⟩⟩,⟨⟨Z450,(R (R Z1450 u61 61) u157 157),(R u107 Z2419 107),Z4087⟩,⟨(R u7 Z703 7),(R (R Z1743 u66 66) u114 114),(R Z2697 u114 114),(R u7 Z703 7)⟩,⟨Z933,(R u7 Z1962 7),(R u57 Z2928 57),Z933⟩,⟨(R u71 Z1156 71),(R u107 Z2250 107),Z3546,(R u71 Z1156 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z1234 57),Z2276,Z3746⟩,⟨(R u107 Z513 107),(R u63 Z1552 63),Z2484,(R u107 Z513 107)⟩,⟨(R u96 Z775 96),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2783,(R u96 Z775 96)⟩,⟨(R Z1001 u92 92),Z2022,(R (R Z3311 u126 126) u127 127),(R Z1001 u92 92)⟩⟩,⟨⟨(R u70 Z279 70),Z1322,Z2333,Z4029⟩,⟨Z596,(R u96 (R Z1636 u92 92) 96),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z596⟩,⟨Z847,Z1866,Z2833,Z847⟩,⟨(R u6 Z1071 6),(R Z2061 u72 72),Z3376,(R u6 Z1071 6)⟩⟩,⟨⟨(R u65 Z399 65),Z1383,Z2382,Z4060⟩,⟨(R u70 Z664 70),(R u50 Z1699 50),Z2679,(R u70 Z664 70)⟩,⟨Z905,(R u6 Z1923 6),Z2895,Z905⟩,⟨(R u7 Z1126 7),Z2161,Z3469,(R u7 Z1126 7)⟩⟩,⟨⟨Z463,Z1481,Z2450,Z4115⟩,⟨(R u71 Z717 71),Z1749,Z2704,(R u71 Z717 71)⟩,⟨Z942,(R u7 Z1973 7),(R (R Z3099 u122 122) u123 123),Z942⟩,⟨(R (R Z1187 u8 8) u32 32),(R u107 Z2254 107),Z3603,(R (R Z1187 u8 8) u32 32)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z1277,(R (R Z2297 u61 61) u173 173),Z3813⟩,⟨Z527,(R u96 Z1562 96),(R u57 (R u50 Z2490 50) 57),Z527⟩,⟨(R Z787 u72 72),Z1835,Z2806,(R Z787 u72 72)⟩,⟨Z1022,(R Z2034 u8 8),Z3320,Z1022⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1345 u59 59) u155 155),Z2342,Z4034⟩,⟨(R Z628 u69 69),(R u1 Z1644 1),Z2594,(R Z628 u69 69)⟩,⟨(R u50 Z858 50),Z1879,Z2839,(R u50 Z858 50)⟩,⟨(R u70 Z1086 70),(R u57 Z2081 57),Z3384,(R u70 Z1086 70)⟩⟩,⟨⟨Z424,Z1390,(R u63 Z2396 63),Z4071⟩,⟨(R u70 Z676 70),(R u50 Z1707 50),Z2683,(R u70 Z676 70)⟩,⟨(R Z919 u3 3),(R u70 Z1938 70),Z2906,(R Z919 u3 3)⟩,⟨(R u71 Z1139 71),(R (R Z2167 u105 105) u122 122),Z3491,(R u71 Z1139 71)⟩⟩,⟨⟨Z474,(R u96 Z1508 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4137⟩,⟨(R u71 Z726 71),Z1775,(R (R Z2725 u61 61) u181 181),(R u71 Z726 71)⟩,⟨(R Z950 u67 67),(R u7 Z1978 7),(R u125 (R u121 Z3148 121) 125),(R Z950 u67 67)⟩,⟨(R u96 Z1198 96),(R u107 Z2258 107),Z3641,(R u96 Z1198 96)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z1293 u58 58) u154 154),(R (R Z2302 u61 61) u173 173),Z3825⟩,⟨(R (R Z553 u44 44) u140 140),Z1572,(R u57 Z2499 57),(R (R Z553 u44 44) u140 140)⟩,⟨(R u1 Z806 1),Z1841,(R u63 Z2814 63),(R u1 Z806 1)⟩,⟨Z1032,Z2040,Z3327,Z1032⟩⟩,⟨⟨(R u1 Z370 1),(R (R (R Z1370 u89 89) u92 92) u123 123),Z2357,Z4045⟩,⟨(R u6 Z641 6),(R u1 Z1653 1),Z2630,(R u6 Z641 6)⟩,⟨Z872,(R Z1901 u69 69),Z2859,Z872⟩,⟨(R u70 Z1100 70),Z2126,Z3390,(R u70 Z1100 70)⟩⟩,⟨⟨Z434,Z1430,Z2410,(R (R Z4075 u62 62) u126 126)⟩,⟨(R u7 Z695 7),Z1721,Z2693,(R u7 Z695 7)⟩,⟨Z926,(R u70 Z1949 70),Z2910,Z926⟩,⟨(R u71 Z1150 71),(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3519,(R u71 Z1150 71)⟩⟩,⟨⟨(R (R Z500 u3 3) u43 43),Z1513,Z2469,Z4153⟩,⟨(R u71 Z732 71),(R u107 Z1783 107),Z2753,(R u71 Z732 71)⟩,⟨(R (R Z975 u52 52) u148 148),(R u71 Z1997 71),(R u63 Z3231 63),(R (R Z975 u52 52) u148 148)⟩,⟨(R Z1212 u72 72),Z2262,Z3651,(R Z1212 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u57 Z1229 57),Z2267,Z3690⟩,⟨(R u107 Z507 107),(R u63 Z1547 63),Z2479,(R (R Z4163 u62 62) u126 126)⟩,⟨(R (R Z763 u8 8) u32 32),Z1806,(R u50 Z2766 50),(R (R Z763 u8 8) u32 32)⟩,⟨Z990,Z2005,(R u96 Z3308 96),Z990⟩⟩,⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R (R Z1319 u89 89) u92 92) u122 122),Z2329,Z4017⟩,⟨(R Z578 u92 92),(R u96 Z1629 96),(R u50 Z2548 50),(R Z578 u92 92)⟩,⟨(R u65 Z830 65),Z1850,(R u63 Z2823 63),(R u65 Z830 65)⟩,⟨(R u6 Z1063 6),Z2051,Z3372,(R u6 Z1063 6)⟩⟩,⟨⟨(R u1 Z385 1),Z1377,Z2368,Z4054⟩,⟨(R u6 Z651 6),Z1693,(R (R Z2644 u113 113) u123 123),(R u6 Z651 6)⟩,⟨Z898,(R u6 Z1918 6),Z2887,Z898⟩,⟨(R u7 Z1120 7),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3427,(R u7 Z1120 7)⟩⟩,⟨⟨Z457,(R (R Z1451 u61 61) u157 157),(R u107 Z2421 107),(R (R Z4088 u62 62) u126 126)⟩,⟨(R u7 Z704 7),(R (R Z1744 u66 66) u114 114),(R Z2699 u114 114),(R u7 Z704 7)⟩,⟨Z935,(R u7 Z1965 7),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z935⟩,⟨Z1158,(R u107 Z2251 107),Z3547,Z1158⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u57 Z1235 57),Z2280,Z3749⟩,⟨(R u107 Z516 107),(R u63 Z1553 63),Z2485,(R u107 Z516 107)⟩,⟨(R u96 Z777 96),(R (R (R Z1824 u44 44) u52 52) u164 164),(R (R Z2800 u114 114) u126 126),(R u96 Z777 96)⟩,⟨(R Z1002 u92 92),Z2023,Z3317,(R Z1002 u92 92)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1333,Z2334,(R (R Z4030 u62 62) u126 126)⟩,⟨(R Z601 u5 5),(R u96 Z1637 96),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),(R Z601 u5 5)⟩,⟨(R u50 Z849 50),Z1869,Z2835,(R u50 Z849 50)⟩,⟨(R u6 Z1073 6),(R u57 Z2070 57),Z3378,(R u6 Z1073 6)⟩⟩,⟨⟨(R u65 Z405 65),Z1384,(R u63 Z2385 63),(R (R Z4061 u62 62) u126 126)⟩,⟨(R u70 Z667 70),(R u50 Z1701 50),Z2680,(R u70 Z667 70)⟩,⟨Z907,(R u6 Z1924 6),Z2896,Z907⟩,⟨(R u7 Z1127 7),(R (R Z2164 u105 105) u122 122),Z3470,(R u7 Z1127 7)⟩⟩,⟨⟨Z466,Z1486,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4120⟩,⟨(R u71 Z720 71),(R (R Z1768 u3 3) u43 43),Z2713,(R u71 Z720 71)⟩,⟨(R Z945 u67 67),(R u7 Z1974 7),(R (R (R Z3100 u92 92) u122 122) u123 123),(R Z945 u67 67)⟩,⟨(R u96 Z1191 96),(R u107 Z2255 107),Z3610,(R u96 Z1191 96)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z1286,(R (R Z2299 u61 61) u173 173),Z3817⟩,⟨(R (R Z550 u44 44) u140 140),(R u96 Z1563 96),(R u57 (R u50 Z2493 50) 57),(R (R Z550 u44 44) u140 140)⟩,⟨(R u1 Z795 1),Z1836,Z2807,(R u1 Z795 1)⟩,⟨(R Z1025 u5 5),(R Z2035 u8 8),Z3321,(R Z1025 u5 5)⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1346 u59 59) u155 155),(R Z2353 u62 62),Z4037⟩,⟨(R Z630 u69 69),(R u1 Z1647 1),(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z630 u69 69)⟩,⟨(R u50 Z860 50),Z1880,Z2844,(R u50 Z860 50)⟩,⟨(R u70 Z1089 70),(R u57 Z2083 57),Z3385,(R u70 Z1089 70)⟩⟩,⟨⟨Z425,Z1391,(R u63 Z2398 63),Z4072⟩,⟨(R u70 Z679 70),(R u50 Z1710 50),Z2690,(R u70 Z679 70)⟩,⟨(R Z921 u3 3),(R u70 Z1941 70),Z2907,(R Z921 u3 3)⟩,⟨(R u71 Z1142 71),(R (R Z2168 u105 105) u122 122),Z3500,(R u71 Z1142 71)⟩⟩,⟨⟨Z477,(R u96 Z1509 96),Z2463,(R (R Z4138 u62 62) u126 126)⟩,⟨(R u71 Z727 71),(R u107 Z1777 107),(R (R Z2726 u61 61) u181 181),(R u71 Z727 71)⟩,⟨Z951,(R u71 Z1988 71),(R u125 (R u121 Z3149 121) 125),Z951⟩,⟨(R u96 Z1200 96),(R u107 Z2259 107),Z3642,(R u96 Z1200 96)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R Z1294 u58 58) u154 154),Z2304,Z3854⟩,⟨Z554,(R Z1586 u127 127),(R u57 Z2502 57),Z554⟩,⟨(R u1 Z808 1),Z1846,(R u63 Z2815 63),(R u1 Z808 1)⟩,⟨Z1035,Z2043,Z3328,Z1035⟩⟩,⟨⟨(R u1 Z373 1),(R (R (R Z1371 u89 89) u92 92) u123 123),Z2359,(R (R Z4046 u62 62) u126 126)⟩,⟨(R u6 Z642 6),(R u1 Z1655 1),Z2639,(R u6 Z642 6)⟩,⟨Z873,(R Z1902 u69 69),Z2862,Z873⟩,⟨(R u70 Z1102 70),Z2135,Z3413,(R u70 Z1102 70)⟩⟩,⟨⟨Z437,Z1431,Z2412,Z4084⟩,⟨(R u7 Z697 7),Z1724,(R Z2694 u114 114),(R u7 Z697 7)⟩,⟨Z928,(R u70 Z1950 70),Z2911,Z928⟩,⟨(R u71 Z1152 71),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3521,(R u71 Z1152 71)⟩⟩,⟨⟨Z501,(R u96 Z1518 96),Z2470,Z4154⟩,⟨Z739,(R u107 Z1786 107),(R u50 Z2754 50),Z739⟩,⟨(R (R Z976 u52 52) u148 148),(R u71 Z1999 71),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R (R Z976 u52 52) u148 148)⟩,⟨(R u57 Z1220 57),Z2263,Z3663,(R u57 Z1220 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z1231 57),Z2269,Z3703⟩,⟨(R u107 Z510 107),(R u63 Z1549 63),Z2482,(R (R Z4165 u62 62) u126 126)⟩,⟨(R u96 Z771 96),(R (R (R Z1820 u44 44) u52 52) u164 164),(R Z2777 u62 62),(R u96 Z771 96)⟩,⟨(R Z998 u92 92),Z2011,(R u96 Z3309 96),(R Z998 u92 92)⟩⟩,⟨⟨(R u70 Z277 70),(R (R Z1320 u89 89) u122 122),Z2330,Z4021⟩,⟨(R Z579 u92 92),(R u96 (R Z1634 u92 92) 96),(R u50 Z2551 50),(R Z579 u92 92)⟩,⟨(R (R Z840 u89 89) u113 113),Z1851,(R u63 Z2824 63),(R (R Z840 u89 89) u113 113)⟩,⟨(R u6 Z1065 6),Z2054,Z3373,(R u6 Z1065 6)⟩⟩,⟨⟨(R u1 Z386 1),Z1378,(R Z2379 u126 126),Z4055⟩,⟨(R u6 Z653 6),(R u50 Z1696 50),(R (R Z2646 u113 113) u123 123),(R u6 Z653 6)⟩,⟨Z900,(R u6 Z1920 6),Z2888,Z900⟩,⟨(R u7 Z1122 7),Z2154,Z3443,(R u7 Z1122 7)⟩⟩,⟨⟨Z459,(R (R Z1454 u61 61) u157 157),(R Z2432 u127 127),(R (R Z4111 u62 62) u126 126)⟩,⟨(R u7 Z706 7),(R (R Z1745 u66 66) u114 114),Z2700,(R u7 Z706 7)⟩,⟨Z937,(R u7 Z1967 7),Z3052,Z937⟩,⟨Z1163,(R u107 Z2252 107),Z3550,Z1163⟩⟩⟩,⟨⟨⟨Z141,Z1269,Z2287,Z3756⟩,⟨(R u107 Z519 107),(R Z1555 u32 32),Z2486,(R u107 Z519 107)⟩,⟨(R u96 Z781 96),(R (R (R Z1825 u44 44) u52 52) u164 164),(R (R Z2801 u114 114) u126 126),(R u96 Z781 96)⟩,⟨(R Z1003 u92 92),Z2025,Z3318,(R Z1003 u92 92)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1339,Z2336,Z4032⟩,⟨(R Z602 u5 5),(R u96 (R Z1638 u92 92) 96),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),(R Z602 u5 5)⟩,⟨(R u50 Z854 50),(R Z1874 u5 5),Z2836,(R u50 Z854 50)⟩,⟨(R u6 Z1076 6),(R u57 Z2072 57),Z3380,(R u6 Z1076 6)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1385,(R u63 Z2390 63),Z4063⟩,⟨(R u70 Z670 70),Z1704,Z2681,(R u70 Z670 70)⟩,⟨Z913,(R u6 Z1925 6),Z2902,Z913⟩,⟨(R u7 Z1129 7),(R Z2165 u105 105),Z3472,(R u7 Z1129 7)⟩⟩,⟨⟨(R Z468 u66 66),Z1487,(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R Z4121 u62 62) u126 126)⟩,⟨(R u71 Z721 71),(R (R Z1772 u3 3) u43 43),(R (R Z2721 u61 61) u181 181),(R u71 Z721 71)⟩,⟨(R Z947 u67 67),(R u7 Z1976 7),(R (R (R Z3101 u92 92) u122 122) u123 123),(R Z947 u67 67)⟩,⟨(R u96 Z1194 96),(R u107 Z2256 107),Z3611,(R u96 Z1194 96)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R (R Z1291 u58 58) u154 154),(R (R Z2300 u61 61) u173 173),Z3823⟩,⟨(R (R Z551 u44 44) u140 140),(R u96 Z1565 96),(R u57 (R u50 Z2496 50) 57),(R (R Z551 u44 44) u140 140)⟩,⟨(R u1 Z798 1),Z1837,(R u63 Z2808 63),(R u1 Z798 1)⟩,⟨(R Z1027 u5 5),Z2038,Z3323,(R Z1027 u5 5)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z1348 u59 59) u155 155),(R Z2355 u62 62),Z4039⟩,⟨(R u6 Z635 6),(R u1 Z1649 1),(R (R (R Z2616 u52 52) u59 59) u179 179),(R u6 Z635 6)⟩,⟨(R u50 Z863 50),Z1883,Z2845,(R u50 Z863 50)⟩,⟨(R u70 Z1095 70),(R Z2086 u43 43),Z3386,(R u70 Z1095 70)⟩⟩,⟨⟨Z431,Z1395,(R Z2404 u43 43),Z4073⟩,⟨Z686,(R Z1715 u2 2),Z2691,Z686⟩,⟨(R Z924 u3 3),(R u70 Z1944 70),Z2908,(R Z924 u3 3)⟩,⟨(R u71 Z1144 71),(R u107 Z2214 107),Z3501,(R u71 Z1144 71)⟩⟩,⟨⟨Z480,(R u96 Z1510 96),Z2464,Z4144⟩,⟨(R u71 Z729 71),Z1778,(R u125 Z2735 125),(R u71 Z729 71)⟩,⟨(R Z972 u148 148),(R u71 Z1993 71),(R u125 (R u121 Z3150 121) 125),(R Z972 u148 148)⟩,⟨(R u96 Z1204 96),Z2260,Z3644,(R u96 Z1204 96)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z1295 u58 58) u154 154),(R u125 Z2305 125),Z3866⟩,⟨Z555,(R u96 Z1616 96),(R u57 Z2503 57),Z555⟩,⟨(R Z814 u145 145),Z1847,(R u63 Z2817 63),(R Z814 u145 145)⟩,⟨(R Z1051 u69 69),Z2045,Z3351,(R Z1051 u69 69)⟩⟩,⟨⟨(R u1 Z377 1),(R (R (R Z1372 u89 89) u92 92) u123 123),Z2360,Z4048⟩,⟨(R u6 Z644 6),(R u65 Z1670 65),(R (R Z2641 u113 113) u123 123),(R u6 Z644 6)⟩,⟨Z876,(R u6 Z1912 6),(R (R (R Z2880 u52 52) u64 64) u184 184),Z876⟩,⟨(R u70 Z1103 70),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3415,(R u70 Z1103 70)⟩⟩,⟨⟨Z440,Z1439,(R u107 Z2413 107),Z4085⟩,⟨(R u7 Z700 7),Z1730,(R Z2695 u114 114),(R u7 Z700 7)⟩,⟨Z929,(R u70 Z1951 70),(R u57 Z2926 57),Z929⟩,⟨(R u71 Z1153 71),(R (R u107 Z2221 107) u123 123),Z3524,(R u71 Z1153 71)⟩⟩,⟨⟨Z503,(R u96 Z1519 96),Z2471,(R (R Z4156 u62 62) u126 126)⟩,⟨Z746,(R u107 Z1789 107),(R u50 Z2759 50),Z746⟩,⟨(R (R Z977 u52 52) u148 148),(R u71 Z2002 71),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R (R Z977 u52 52) u148 148)⟩,⟨(R u57 Z1223 57),Z2264,Z3668,(R u57 Z1223 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
