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
private def s2474658 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1441185969377509408) (lf 140203907735783) (lf 16107044881)) (node (lf 47832446984211) (lf 15906513101) (lf 1157564759124410608) (lf 126458467762266)) (node (lf 2886000675) (lf 1810525) (lf 3178833) (lf 2886000675)) (node (lf 3288703017) (lf 130857387475110) (lf 11275378728) (lf 3288703017))) (node (node (lf 1630343) (lf 918844288368394372) (lf 1657386792661942320) (lf 131951596797976)) (node (lf 32437673631771) (lf 14966972619) (lf 3326221) (lf 138554572243056)) (node (lf 1384489) (lf 16980353181) (lf 3359079) (lf 1384489)) (node (lf 3825655833) (lf 1925227) (lf 16644087928) (lf 3825655833))) (node (node (lf 918828892453732484) (lf 1646665) (lf 17181909176) (lf 14362001462)) (node (lf 12684861595) (lf 1802436) (lf 3375401) (lf 12684861595)) (node (lf 7315234859) (lf 17114587343) (lf 3359091) (lf 7315234859)) (node (lf 11584834534455803985946) (lf 68727060930605) (lf 14362001415) (lf 11584834534455803985946))) (node (node (lf 270353) (lf 129207314784459) (lf 210015244632126) (lf 17046683706)) (node (lf 10805829783) (lf 122060220711062) (lf 3440955) (lf 10805829783)) (node (lf 7449485359) (lf 811043) (lf 3391869) (lf 7449485359)) (node (lf 8523341883) (lf 62129856929895) (lf 10201735192) (lf 8523341883)))) (node (node (node (lf 303109) (lf 5570617411) (lf 140203773485287) (lf 16912449553)) (node (lf 117658348609670) (lf 8707854109071898132676) (lf 3227907) (lf 138553095848026)) (node (lf 10773096719422698307588) (lf 1810651) (lf 3424599) (lf 10773096719422698307588)) (node (lf 132503030849705) (lf 136904835915977) (lf 1089594) (lf 132503030849705))) (node (node (lf 7379382255801213173892) (lf 56630151012419) (lf 141303419314385) (lf 11274731560)) (node (lf 50031738707987) (lf 16040845519) (lf 3260687) (lf 139654889193596)) (node (lf 10920724719606218129416) (lf 52232909938719) (lf 3539303) (lf 10920724719606218129416)) (node (lf 66524279136281) (lf 130857723322570) (lf 17046741118) (lf 66524279136281))) (node (node (lf 647199) (lf 128106595147973) (lf 208915598770268) (lf 16107044918)) (node (lf 12684861589) (lf 14765555860) (lf 3162411) (lf 12684861589)) (node (lf 4094009381) (lf 17248805085) (lf 3506547) (lf 4094009381)) (node (lf 4094124077) (lf 132507057873101) (lf 15435874311) (lf 4094124077))) (node (node (lf 1319057) (lf 1053955576194228418) (lf 140754603065534) (lf 128656283091016)) (node (lf 12819095707) (lf 8120770585) (lf 3408193) (lf 12819095707)) (node (lf 7449600047) (lf 195720318304292) (lf 3539325) (lf 7449600047)) (node (lf 8523341871) (lf 62129856897071) (lf 1187894) (lf 8523341871)))) (node (node (node (lf 1613957) (lf 13624729795) (lf 140203773452495) (lf 92369177608216)) (node (lf 84626873552489231146975240) (lf 7449747535) (lf 3482023) (lf 136354877866086)) (node (lf 30239724216359) (lf 16980353243) (lf 3277149) (lf 30239724216359)) (node (lf 1548437) (lf 136905372803241) (lf 14630469637) (lf 1548437))) (node (node (lf 630801) (lf 118210990497987) (lf 9445818464106941382832) (lf 126455112319016)) (node (lf 2214830107) (lf 14027448521) (lf 3162395) (lf 2214830107)) (node (lf 1400875) (lf 12913148743045081579550) (lf 3309935) (lf 1400875)) (node (lf 66524279021593) (lf 130857655943338) (lf 11274616839) (lf 66524279021593))) (node (node (lf 1302663) (lf 936859236700815496) (lf 141304224653501) (lf 13422362682)) (node (lf 2214846487) (lf 6376054807) (lf 3309873) (lf 2214846487)) (node (lf 12684992683) (lf 140752388325584) (lf 3408249) (lf 12684992683)) (node (lf 68723570860061) (lf 139104396091597) (lf 16107233392) (lf 68723570860061))) (node (node (lf 1220629) (lf 6241755205) (lf 17249067261) (lf 139651399532616)) (node (lf 14966841503) (lf 52232909905947) (lf 3547567) (lf 14966841503)) (node (lf 12819226795) (lf 1612349146651181126) (lf 3441023) (lf 12819226795)) (node (lf 69823216705567) (lf 61030076833871) (lf 13422960712) (lf 69823216705567)))) (node (node (node (lf 581639) (lf 11953832472922519257092) (lf 1974385) (lf 117657945423896)) (node (lf 720660063086346376) (lf 7449862223) (lf 3195149) (lf 136355146301546)) (node (lf 56628540203047) (lf 1810589) (lf 3375461) (lf 56628540203047)) (node (lf 1396146674501730326) (lf 1117024664621465768) (lf 15704342533) (lf 1396146674501730326))) (node (node (lf 1679505) (lf 127008023109831) (lf 2039929) (lf 138549740404776)) (node (lf 6241394717) (lf 6107619411) (lf 3244321) (lf 6241394717)) (node (lf 11678351531) (lf 14967070879) (lf 3441009) (lf 11678351531)) (node (lf 136901614182553) (lf 8389501035) (lf 475143) (lf 136901614182553))) (node (node (lf 1695903) (lf 50033081278531) (lf 140754468700348) (lf 15704342586)) (node (lf 6375596055) (lf 122609976533143) (lf 3473719) (lf 6375596055)) (node (lf 15906349229) (lf 140752254009504) (lf 3539321) (lf 15906349229)) (node (lf 16980091037) (lf 1080994218401956012) (lf 16912539772) (lf 16980091037))) (node (node (lf 30238247673875) (lf 14832738507) (lf 141304224751857) (lf 131955757547606)) (node (lf 10805813401) (lf 122060556427466) (lf 3227975) (lf 10805813401)) (node (lf 16040583343) (lf 130857454854310) (lf 1105925) (lf 16040583343)) (node (lf 139650795946142) (lf 110620845065368920025317422) (lf 15435874321) (lf 139650795946142))))) (node (node (node (node (lf 1597575) (lf 1441184869865881632) (lf 132507192058031) (lf 16107315312)) (node (lf 47832447049751) (lf 14832738501) (lf 3162371) (lf 128657491050586)) (node (lf 1351717) (lf 68725718605901) (lf 3211601) (lf 1351717)) (node (lf 7583703085) (lf 136905372803303) (lf 442373) (lf 7583703085))) (node (node (lf 40134926082057) (lf 1630279) (lf 1657386792527724592) (lf 136349643374616)) (node (lf 50029725442067) (lf 16040714443) (lf 3162383) (lf 139654083887216)) (node (lf 26940786663461) (lf 1826911) (lf 3408231) (lf 26940786663461)) (node (lf 8120639543) (lf 61030076801099) (lf 16912449541) (lf 8120639543))) (node (node (lf 253969) (lf 44535120453701) (lf 16712007864) (lf 14630469686)) (node (lf 10805813397) (lf 14765555860) (lf 3408169) (lf 10805813397)) (node (lf 3288703013) (lf 17114587295) (lf 3391859) (lf 3288703013)) (node (lf 1414163272302936090) (lf 8389501005) (lf 14362402902) (lf 1414163272302936090))) (node (node (lf 401425) (lf 129207314800843) (lf 210015244501054) (lf 117661166649416)) (node (lf 12819112095) (lf 8120885321) (lf 3522875) (lf 12819112095)) (node (lf 4228243499) (lf 7181492323) (lf 3416479) (lf 4228243499)) (node (lf 4228309039) (lf 69826572574827) (lf 11274616849) (lf 4228309039)))) (node (node (node (lf 565253) (lf 97322144410151951708749891) (lf 131407411994831) (lf 16912621692)) (node (lf 1253401) (lf 5436465227) (lf 3350935) (lf 139652607492186)) (node (lf 11611218085) (lf 16980353243) (lf 3359067) (lf 11611218085)) (node (lf 132503030833321) (lf 136904835915945) (lf 13422862408) (lf 132503030833321))) (node (node (lf 7379454313395251101828) (lf 56630687883331) (lf 9445818464107210014928) (lf 11274764328)) (node (lf 10404224882845128286226) (lf 1712209) (lf 3293455) (lf 10404224882845128286226)) (node (lf 128104447385737) (lf 69825364451407) (lf 3391851) (lf 128104447385737)) (node (lf 3825541145) (lf 130857723322538) (lf 1187975) (lf 3825541145))) (node (node (lf 9961593105864873607174) (lf 128107132035271) (lf 208915598770236) (lf 16643981366)) (node (lf 14832607389) (lf 14765555860) (lf 3309867) (lf 14832607389)) (node (lf 7315365933) (lf 14967087265) (lf 3539315) (lf 7315365933)) (node (lf 4094124061) (lf 132507057873069) (lf 15436144742) (lf 4094124061))) (node (node (lf 1450129) (lf 1679437) (lf 140754602934462) (lf 131954818023496)) (node (lf 14966579355) (lf 1794139) (lf 3440961) (lf 14966579355)) (node (lf 11879702699) (lf 195719646969892) (lf 3359103) (lf 11879702699)) (node (lf 8523341855) (lf 69826572574799) (lf 475153) (lf 8523341855)))) (node (node (node (lf 73735) (lf 1613893) (lf 140203773452463) (lf 10200989720)) (node (lf 101715094462613) (lf 5302214727) (lf 3547567) (lf 138553901154406)) (node (lf 56628003282983) (lf 14832853149) (lf 3318163) (lf 56628003282983)) (node (lf 103366442385556) (lf 132506789159081) (lf 14630821978) (lf 103366442385556))) (node (node (lf 368669) (lf 127007083520195) (lf 9445818463007429755056) (lf 128654135607336)) (node (lf 4093878299) (lf 14027432137) (lf 3277083) (lf 4093878299)) (node (lf 58827831877675) (lf 14967070935) (lf 3342703) (lf 58827831877675)) (node (lf 12416524441) (lf 1941613) (lf 11275395112) (lf 12416524441))) (node (node (lf 1433735) (lf 1044949476249747592) (lf 141304224522429) (lf 14362001466)) (node (lf 4228128799) (lf 5839052823) (lf 3359031) (lf 4228128799)) (node (lf 15906218155) (lf 122060556337312) (lf 3424633) (lf 15906218155)) (node (lf 8389107757) (lf 139104396091565) (lf 16643981319) (lf 8389107757))) (node (node (lf 1253525) (lf 7315497029) (lf 141304358969585) (lf 119861129461846)) (node (lf 2214846489) (lf 12765570287955625001034) (lf 3490115) (lf 2214846489)) (node (lf 16040452267) (lf 1612349146651181094) (lf 3473791) (lf 16040452267)) (node (lf 69823216672815) (lf 69826438324271) (lf 14362001425) (lf 69823216672815)))) (node (node (node (lf 1122439) (lf 13490495683) (lf 1657386792662171728) (lf 119856968712216)) (node (lf 828746454143238280) (lf 14027448519) (lf 3244301) (lf 138554169589866)) (node (lf 88859811084653856798556166) (lf 16980353229) (lf 3391845) (lf 88859811084653856798556166)) (node (lf 11437260579666835849238) (lf 1080992019110232232) (lf 16107044869) (lf 11437260579666835849238))) (node (node (lf 1417373) (lf 7896134315035445444742) (lf 25233924152) (lf 139649252048936)) (node (lf 6241624093) (lf 6107586627) (lf 3277089) (lf 6241624093)) (node (lf 1417261) (lf 14967038159) (lf 3457393) (lf 1417261)) (node (lf 136351858360472) (lf 7315742765) (lf 1105978) (lf 136351858360472))) (node (node (lf 1695919) (lf 58829979639883) (lf 139104060407996) (lf 16107044922)) (node (lf 6375858207) (lf 14899929286) (lf 3522871) (lf 6375858207)) (node (lf 1433647) (lf 843875) (lf 3187075) (lf 1433647)) (node (lf 1564735) (lf 1135037413930401964) (lf 17046683655) (lf 1564735))) (node (node (lf 30238650343447) (lf 15906480331) (lf 17249050873) (lf 136353804124246)) (node (lf 725166411895472272) (lf 122060556427418) (lf 3162443) (lf 725166411895472272)) (node (lf 1450033) (lf 1071984270166769830) (lf 1187973) (lf 1450033)) (node (lf 4094042145) (lf 110621361574202983892762670) (lf 15436226662) (lf 4094042145))))) (node (node (node (node (lf 13020217476) (lf 4765294659) (lf 140203907735759) (lf 16643981329)) (node (lf 118208171548823) (lf 15906480325) (lf 3195139) (lf 131956025983066)) (node (lf 2751766563) (lf 68725718605853) (lf 3342673) (lf 2751766563)) (node (lf 7583703081) (lf 132506789404873) (lf 1089590) (lf 7583703081))) (node (node (lf 110512261243017) (lf 56630151028807) (lf 141303419347177) (lf 138548666662936)) (node (lf 50031738724379) (lf 14966972615) (lf 3211535) (lf 138555109113976)) (node (lf 10920724715757726105608) (lf 52232909938767) (lf 3424615) (lf 10920724715757726105608)) (node (lf 31339772715033) (lf 13355938164705535475786) (lf 16912523388) (lf 31339772715033))) (node (node (lf 385041) (lf 5436416071) (lf 2072701) (lf 15435874358)) (node (lf 12684894365) (lf 1802388) (lf 3424553) (lf 12684894365)) (node (lf 4094042157) (lf 9371950412022486253726) (lf 3424627) (lf 4094042157)) (node (lf 1414164371814563866) (lf 8389500973) (lf 14630469639) (lf 1414164371814563866))) (node (node (lf 663569) (lf 129207314768067) (lf 141304358756543) (lf 119860189937736)) (node (lf 14966595743) (lf 5839069209) (lf 3350935) (lf 14966595743)) (node (lf 4228243495) (lf 6913024067) (lf 3441021) (lf 4228243495)) (node (lf 4228309023) (lf 69826572574823) (lf 11275477032) (lf 4228309023)))) (node (node (node (lf 1122437) (lf 13356277955) (lf 131407411994799) (lf 17046683665)) (node (lf 18143619768329) (lf 5436465223) (lf 3416479) (lf 128658296356966)) (node (lf 1368103) (lf 14832853149) (lf 3391835) (lf 1368103)) (node (lf 1080961229026328720) (lf 128108608430249) (lf 14362001413) (lf 1080961229026328720))) (node (node (lf 237585) (lf 56630687948871) (lf 8892402629997261095088) (lf 117659019165736)) (node (lf 10404368998033204142098) (lf 62127843418185) (lf 3326223) (lf 10404368998033204142098)) (node (lf 6789194545579406164104) (lf 69825364451359) (lf 3457387) (lf 6789194545579406164104)) (node (lf 8120639529) (lf 1071986469458493610) (lf 10200743943) (lf 8120639529))) (node (node (lf 1302673) (lf 128107132035269) (lf 208915598639164) (lf 16912449590)) (node (lf 1302559) (lf 1761367) (lf 3457325) (lf 1302559)) (node (lf 90673421238059478307651620) (lf 17248805073) (lf 3252619) (lf 90673421238059478307651620)) (node (lf 8389107771) (lf 139104127639757) (lf 15704342535) (lf 8389107771))) (node (node (lf 1712273) (lf 5436448837) (lf 1153061708313116862) (lf 136352864600136)) (node (lf 12819095703) (lf 52233044189211) (lf 3473729) (lf 12819095703)) (node (lf 12819243183) (lf 195720318058532) (lf 3383707) (lf 12819243183)) (node (lf 69823216705591) (lf 69826572574767) (lf 1187898) (lf 69823216705591)))) (node (node (node (lf 188423) (lf 4899512387) (lf 8855513644349823500462) (lf 10201022488)) (node (lf 88520954912905) (lf 6375989323) (lf 3383707) (lf 139653412798566)) (node (lf 56628540153895) (lf 1810637) (lf 3342687) (lf 56628540153895)) (node (lf 1396149973103861798) (lf 136904835670185) (lf 15435874309) (lf 1396149973103861798))) (node (node (lf 9887797121271134814212) (lf 127008023060679) (lf 811091) (lf 131952670539816)) (node (lf 6241361947) (lf 16174948553) (lf 3522847) (lf 6241361947)) (node (lf 10994520702001000833058) (lf 14967070927) (lf 3375473) (lf 10994520702001000833058)) (node (lf 16711622825) (lf 7584194667) (lf 442375) (lf 16711622825))) (node (node (lf 1695879) (lf 1044949476249731208) (lf 140754468831452) (lf 14630469690)) (node (lf 6375612447) (lf 52232641470535) (lf 3408183) (lf 6375612447)) (node (lf 15906250925) (lf 140752388325536) (lf 3449251) (lf 15906250925)) (node (lf 8389107741) (lf 1135039063399416012) (lf 16644104312) (lf 8389107741))) (node (node (lf 1286293) (lf 7315628109) (lf 17249067257) (lf 126458199326806)) (node (lf 2214830105) (lf 12765561280206010400794) (lf 3195205) (lf 2214830105)) (node (lf 12819226791) (lf 1612345298024710182) (lf 3506559) (lf 12819226791)) (node (lf 69823216672799) (lf 69826438291535) (lf 14362484822) (lf 69823216672799)))) (node (node (node (lf 1237127) (lf 13758931139) (lf 1657386792662171696) (lf 126454038577176)) (node (lf 828750302635262088) (lf 14966989007) (lf 3260685) (lf 139653681234026)) (node (lf 95668787273862) (lf 16980353181) (lf 3424613) (lf 95668787273862)) (node (lf 1515577) (lf 1117020816129196200) (lf 16107217008) (lf 1515577))) (node (node (lf 1679517) (lf 8486430125394151096454) (lf 141303956185273) (lf 475190)) (node (lf 10805813403) (lf 6107586579) (lf 3309861) (lf 10805813403)) (node (lf 3288703019) (lf 17114587351) (lf 3482023) (lf 3288703019)) (node (lf 1414164371881812010) (lf 8389533805) (lf 13422362631) (lf 1414164371881812010))) (node (node (lf 927837191354318982) (lf 12175256455500821782594) (lf 2089087) (lf 16643981370)) (node (lf 86441664369572614550798358) (lf 14899929238) (lf 3359035) (lf 86441664369572614550798358)) (node (lf 3288719399) (lf 876643) (lf 3219847) (lf 3288719399)) (node (lf 4228341815) (lf 1135039063399170220) (lf 17046757502) (lf 4228341815))) (node (node (lf 47830836387863) (lf 14027432133) (lf 17249050865) (lf 138552827412566)) (node (lf 2617548835) (lf 120960977551514) (lf 3293515) (lf 2617548835)) (node (lf 3288719401) (lf 127558852591782) (lf 10201636888) (lf 3288719401)) (node (lf 1441185969646010416) (lf 132507192090855) (lf 15704342545) (lf 1441185969646010416))))) (node (node (node (node (lf 1089541) (lf 5033730115) (lf 140203907735727) (lf 16644186232)) (node (lf 86871620378758) (lf 15906611405) (lf 3219847) (lf 136354072559706)) (node (lf 3020234789) (lf 1567303803656044572) (lf 3359063) (lf 3020234789)) (node (lf 91882494582086001678942224) (lf 132506789404841) (lf 475141) (lf 91882494582086001678942224))) (node (node (lf 6198790635083801870468) (lf 56630687899719) (lf 132507057856721) (lf 139648178307096)) (node (lf 50031738740763) (lf 16040714439) (lf 3244303) (lf 139654620758136)) (node (lf 10920724719606218145800) (lf 69825364451415) (lf 3457383) (lf 10920724719606218145800)) (node (lf 66524279136297) (lf 13355929156955920744490) (lf 17046683653) (lf 66524279136297))) (node (node (lf 647185) (lf 5436416069) (lf 68726792364093) (lf 15704342582)) (node (lf 14832378013) (lf 1605780) (lf 3457321) (lf 14832378013)) (node (lf 7315267629) (lf 14967087313) (lf 3473779) (lf 7315267629)) (node (lf 1548349) (lf 139104396091627) (lf 14630838362) (lf 1548349))) (node (node (lf 1187977) (lf 981897982156300482) (lf 140754603065566) (lf 126457259802696)) (node (lf 10671579287) (lf 8120885273) (lf 3375425) (lf 10671579287)) (node (lf 7449468967) (lf 195720318304324) (lf 3473789) (lf 7449468967)) (node (lf 8523341879) (lf 62129856897103) (lf 442385) (lf 8523341879)))) (node (node (node (lf 1220741) (lf 13624713411) (lf 140203773485231) (lf 17046839422)) (node (lf 2214797335) (lf 6376005711) (lf 3449251) (lf 131956831289446)) (node (lf 30239321546787) (lf 14832853197) (lf 3490139) (lf 30239321546787)) (node (lf 1515669) (lf 136905372803273) (lf 14362386518) (lf 1515669))) (node (node (lf 368657) (lf 98530627489893313900199942) (lf 9445818464107209818288) (lf 119858042454056)) (node (lf 10604478619) (lf 12396576851988690042896) (lf 3408153) (lf 10604478619)) (node (lf 8560118009301034107016) (lf 69825364418591) (lf 3285391) (lf 8560118009301034107016)) (node (lf 8120639513) (lf 129758144315562) (lf 10201653272) (lf 8120639513))) (node (node (lf 1695889) (lf 1044949476249747652) (lf 1711436585126035516) (lf 17046683702)) (node (lf 2214846491) (lf 6376054855) (lf 3211569) (lf 2214846491)) (node (lf 11879686315) (lf 17248788641) (lf 3375481) (lf 11879686315)) (node (lf 68723570860077) (lf 139104127639725) (lf 16107044871) (lf 68723570860077))) (node (node (lf 1812127763) (lf 6241787981) (lf 141304359002361) (lf 138551887888456)) (node (lf 14966579351) (lf 51133398278171) (lf 3522881) (lf 14966579351)) (node (lf 11745452199) (lf 1892455) (lf 3408255) (lf 11745452199)) (node (lf 69823216705583) (lf 69826438324327) (lf 13422362641) (lf 69823216705583)))) (node (node (node (lf 319495) (lf 5167980613) (lf 9372026984762097385646) (lf 109961363914776)) (node (lf 101715631349909) (lf 6375989319) (lf 3178765) (lf 131957099724906)) (node (lf 56628540137507) (lf 2072797) (lf 3514795) (lf 56628540137507)) (node (lf 1396149973103861782) (lf 1117024664621465800) (lf 15436128358) (lf 1396149973103861782))) (node (node (lf 1417361) (lf 127008023044291) (lf 24831082578) (lf 136350717116456)) (node (lf 4093911069) (lf 8855378520966094717072) (lf 3211553) (lf 4093911069)) (node (lf 10994736874783114616866) (lf 17114587355) (lf 3408241) (lf 10994736874783114616866)) (node (lf 16711622809) (lf 68727060930667) (lf 1105974) (lf 16711622809))) (node (node (lf 1433759) (lf 1663051) (lf 140754468831420) (lf 15435874362)) (node (lf 2080595991) (lf 12617996332616565440534) (lf 3424567) (lf 2080595991)) (node (lf 15906218149) (lf 140752388227232) (lf 3473785) (lf 15906218149)) (node (lf 16980091053) (lf 1135039063399415980) (lf 16912449543) (lf 16980091053))) (node (node (lf 1237015) (lf 13758980293) (lf 17249067249) (lf 128657222615126)) (node (lf 10625473221738958618640) (lf 12765570287405265141786) (lf 3211591) (lf 10625473221738958618640)) (node (lf 16040452263) (lf 130857454854342) (lf 3539327) (lf 16040452263)) (node (lf 12819218590) (lf 69826438291503) (lf 14630920282) (lf 12819218590)))) (node (node (node (lf 1368199) (lf 13758963909) (lf 13577312605488510795824) (lf 128653061865496)) (node (lf 1269787) (lf 13893198023) (lf 3293453) (lf 136355548954736)) (node (lf 126455515504774) (lf 16980353229) (lf 3457381) (lf 126455515504774)) (node (lf 3825655849) (lf 1117024664621220008) (lf 16643981317) (lf 3825655849))) (node (node (lf 1679533) (lf 8486466157489704943750) (lf 17181909224) (lf 13422362678)) (node (lf 10537361557) (lf 14832672917) (lf 3309863) (lf 10537361557)) (node (lf 4094009387) (lf 14967038111) (lf 3539313) (lf 4094009387)) (node (lf 1414164371881811994) (lf 68727060930637) (lf 13422878792) (lf 1414164371881811994))) (node (node (lf 139273) (lf 12175328513094859710530) (lf 210015244632158) (lf 16912449594)) (node (lf 10805829787) (lf 14430027926) (lf 3391803) (lf 10805829787)) (node (lf 4228259887) (lf 811075) (lf 3375485) (lf 4228259887)) (node (lf 4228341791) (lf 1957999) (lf 10200743953) (lf 4228341791))) (node (node (lf 47832447000599) (lf 14832771277) (lf 17249018097) (lf 139652339056726)) (node (lf 2885984291) (lf 122060489179290) (lf 3342667) (lf 2885984291)) (node (lf 7583703087) (lf 1071984270166769830) (lf 11274616837) (lf 7583703087)) (node (lf 1441185969646010400) (lf 140203907735787) (lf 15704662122) (lf 1441185969646010400))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aae31f82e30c81 0x1042f081a10bd1 0x18a2356c07500e6 0x1cc16346af835a) (w 0x1ace10783a88d63 0x10ec2a0856d0a9d 0x123c2b246b5886e 0x12a35cc4490d6f)) (q (w 0x157425246bb894a 0x1af6000804b090a 0xb6a35fc1170232 0x7b423046c1846a) (w 0xf3c1e680408d87 0x1b162b684d2879b 0x125a363c1950a9e 0x401a84830ab6))) (q (q (w 0x1b261f083728907 0x126601a84870931 0x9ec02044a5894a 0x1b2e1d583b102b2) (w 0x65a366c1150329 0x124428f46cf80fe 0x1b4629e85268a3f 0x20435f46d389b2)) (q (w 0x158c2a846d58106 0x9ec22a46d78a36 0x1b6e0bc805c8db3 0x1b761ae83b90749) (w 0x1b6a36fc3fd0761 0xd7c00042a7854e 0x1b62242c487090a 0x11d4220427984f2)))) (q (q (q (w 0x1b661ad8368890f 0x10fa36dc56d0a41 0x153427c46e188fe 0x1b8e19f835689f3) (w 0xb7a372c5550ae1 0x125426e46e7846a 0x1ba61ad836a89bb 0x14e2375c22506e1)) (q (w 0x153a376c5530aaa 0x15b42b546ef8db6 0x1bce0da84428de3 0xbea37ac47b0881) (w 0xf7c1bc46f78612 0x1bee19e82dc8df3 0x158237ec2b506ad 0x1c062a886ff8ac6))) (q (q (w 0x131a381c40108d1 0x73422644918922 0x1c161de86d8898f 0x1c1e231829908c1) (w 0x10ea384c3950de5 0x13aa385c48f0aa6 0x10ea386c5530aaa 0x15ac24a870f8a9e)) (q (w 0x12c62ad84b08e23 0x154a389c71108c5 0x15b42734715891e 0x87c16044d389a6) (w 0x1c661c7843e8e2f 0x102372c6e508c1 0x158c28d43d387a6 0x1c6e388845e8a37))))) (q (q (q (q (w 0x10fa38ec29108bd 0x5d402e471f8706 0x1c8611a837682eb 0x1c8e1ad83e506e5) (w 0xdc2392c35b06e9 0x1ca61f2872786b6 0x1ba21e9c3d107a5 0x11aa395c00b0012)) (q (w 0x1554262472d867a 0x1cbe1fa845e898b 0x1c3c24a85210e49 0x1cc6106823c8e1f) (w 0x12b2399c72b0b29 0x1454245c04b0916 0x1456147871c895b 0x1c760e683bd0895))) (q (q (w 0x1cd61b1822706e1 0x146237ac1b70de9 0x6dc22146db8db6 0x1ce60db84408e6f) (w 0x118a284c5550a11 0x1cc04d473b83ce 0x1cfe378855e8e7b 0x11223a0c19d0885)) (q (w 0x4341bc47438e7e 0x1d1e0f384608e8b 0x1cea3a4c3b90b31 0xf6c219474b8646) (w 0x1d3601b803900da 0x1d3e034806d06ad 0xf6a201c4030861 0xf6e1438041063a)))) (q (q (q (w 0x14c227dc55b09f5 0x12c1fc84ab0a26 0xd9c35c851c87f3 0x1d461dc84488a63) (w 0x1d4e2a8848d0ac2 0xd22a9c6b90aa5 0xe341bb4497892e 0x1296252804a871b)) (q (w 0x1ae61ae83b506cd 0x1d560ca86e509ad 0xdd23abc3b90895 0x7740cb4759822a) (w 0xd9a3aec07f0eb7 0x1adc28e475f842e 0x1d86091841c8d6f 0xdc23b1c6b70ead))) (q (q (w 0x14641b4476587de 0x124e24984ee8ecf 0xdc2277c3e308bd 0x61420e476987be) (w 0x84c11182508ed7 0x1dbe0c281268edb 0x10da3b8c1e70335 0xdca3b9c4950a82)) (q (w 0x17fa3bac35b022e 0xe8c3bbc3df0752 0xbcc21b845f04ae 0xe8e28585410ad6) (w 0x15c42a0c5550a49 0x135e2aa84d68ef3 0x4541b9477b8ae2 0x8d41c482528efb)))))) (q (q (q (q (q (w 0x1e061d983668eff 0x1494247857108bd 0x1e160d185e88f07 0x21a3b4c2230ed1) (w 0x15923c3c04d0b56 0x1e2e22687898e16 0x117a3c6c5530875 0x1cfc226478f8e7e)) (q (w 0x1e4e039809c8f23 0x19c0ce81a90bc2 0xef430141a980d2 0x1e5e2b685348f2b) (w 0x1ce43c347998ad6 0x17ec1ad87588f0f 0x180c1c883830bca 0x157c2928449077a))) (q (q (w 0x15ac2b88495091e 0x1e1c16f82230e76 0x154a3c3c5e9087e 0x10ba3cdc43b077a) (w 0x117c22483df0766 0x1254246856b0ac2 0x1ac21d854f0aa2 0x1e6c301448d80da)) (q (w 0x1e1c303848d891a 0x183c1918301033a 0xd2419e83170c16 0xc040d4848c8f0f) (w 0xc5c305860f0646 0x6a61a485e9067a 0x1e1c0d484410c0d 0xc241a241a98692)))) (q (q (q (w 0x1360d4804f009a 0xffc2fd83630bfd 0xe4c2f2404f8802 0x10ec17181a70be2) (w 0x12542af8448891b 0xdd43cec5210f0f 0x17c408a835b044e 0xe3c1d985fb0bca)) (q (w 0x10c421783830722 0x1e7e305806d00d6 0xdcc29083b90f0d 0xe4421f4787822a) (w 0x17fc3c385e50f43 0x10041ff804f0bf6 0x13e305879f07be 0x12323a6c06b0e99))) (q (q (w 0xffc2ff874d0ea6 0xecc2a945ff8c16 0x17fc218842f091a 0x1b4035804f0c0e) (w 0x17d402683170c16 0xd242f483010352 0xc043c2879a809b 0xc5c305804d0c06)) (q (w 0xb5c3b68366809f 0x125424785070a3a 0xae4224855f0aca 0x17ec2fb83bd06b6) (w 0xb942f883890612 0xc04036806700fe 0x180c18b860b0646 0x17d40278607009a))))) (q (q (q (q (w 0x1ce42f0404d8352 0x13c303843f009a 0x19c0db8792809b 0xd24026404f80d2) (w 0x88c3ac404d8bd2 0x14f429383708353 0x123e253804a891b 0x12560cb86d50329)) (q (w 0x1182253c2270e4d 0x14f429d450783c2 0x153c2b683a28a4f 0x17b21d1c3270572) (w 0x15442b18561098e 0x14ee30583010876 0x1ca42fd82370009 0x11242b285550a4a))) (q (q (w 0x183c16d83bd0446 0x181c23f84750c06 0x15ec2d583010a76 0x1b403483570c16) (w 0x95c3bb453b809a 0x15ac179845f09de 0x11242af856d0a16 0xf7430783bd064e)) (q (w 0xe423f84750c06 0x13be15c860b006e 0x183c22483b30745 0x180c2b184770ac2) (w 0x181c21d879b0aa2 0xc0429d85f509de 0x1a41ab85f70c16 0x181a1d1c04d00da)))) (q (q (q (w 0xe8a29dc47f0f0a 0x13c2f045538f0a 0xe2c2f281ab009f 0x110c11187290bf6) (w 0x13bc30785f505b6 0x14942a9860708ea 0xef422485650aaa 0xe8c0ce853b0c06)) (q (w 0x1a4180860b06ae 0xe8e2fb804d00da 0xb6a277c52709d9 0xafc04c453b8446) (w 0xe8e18b83a28133 0xc241d145538616 0x136e27884da8747 0x15861de879d0e51))) (q (q (w 0x1472246c48d0ae5 0x1024233451d8aaa 0x15ee0c284228ad7 0xb22081c1030db1) (w 0xd9a2d5c00f0022 0x9a22f2c3710db6 0x156c2514269841e 0xd6c1ae868c8947)) (q (w 0x17d619e84668be3 0x17ee0078011058d 0x6260c484070861 0x10da0bac01f02e9) (w 0x7740ca45438a86 0x1962301c19f0bff 0x11cc21f46d5839a 0x1b6e07881f888e7))))))) (q (q (q (q (q (q (w 0xc6e18d831d0081 0x118a292c6e50a49 0x9e402046e5865e 0xbec17c81590182) (w 0x1ca618884590183 0x8623a6c1ed037d 0x1d4e1b4836d06be 0xfe1ea803f07ad)) (q (w 0x107422586ff0a6d 0xf5e1ad837287ab 0xf52290c7970a41 0x8c416d476d877a) (w 0x1dde1f7845e8463 0x127a27ac55d09e9 0x65224fc0350a26 0x12a0b4c16902ce))) (q (q (w 0xf2c02044a38946 0x158c29543c98792 0x1576012809c8a57 0x14b23c3c32306a5) (w 0x90c20d452d8a7a 0x1e5e3cc84608487 0x9a20a7c14f0319 0x44110426984ee)) (q (w 0x47e00f811e8023 0x2220c6c06b0319 0x7c08e4089803a 0x21e00e8086823b) (w 0xa2110c021054d 0x6c01340298036 0x3ee03480fa804f 0xaa153c06d056d)))) (q (q (q (w 0x8411e402b8036 0x8ee010823a847b 0x1cc211fc021047d 0x1ac0a742b78042) (w 0x53e03282ae80d7 0x8ba10cc00b0431 0x5c08d422f8032 0x42600481088237)) (q (w 0x61a07bc06101ed 0xf8439a418780c6 0x3e00786ac855f 0x1792356c0170d7d) (w 0x122400045e586b6 0x122624e80348003 0xd224dc49b0069 0x12a402540358942))) (q (q (w 0x12e255804a893b 0x53206ec4b501b9 0x13cc105414d899a 0x12862a384368417) (w 0x10da254c545086d 0x152c21b44ab8a92 0x53629e814c886f 0x82a25ac5170a1d)) (q (w 0x13c4271420b8a2e 0x37627880dc899b 0x137a271c56d0a15 0x158c28644df8ac6) (w 0x13ce2b1854289e3 0x1322254c5550951 0x153400044c98ab6 0x122629784888003))))) (q (q (q (q (w 0x13f224ec52f0939 0x144c02544fd8a26 0xd627280348097 0x1200ec01d0009) (w 0x15e4002405580aa 0x6e00d800489cb 0x1200fc01f0009 0x14400240218042)) (q (w 0x14e029800480a3 0x12285c5c70009 0x16cc002450d8b76 0x144e2e580048a1f) (w 0x1228bc5af0009 0x1774002452f8b7e 0x150e2ea80048a7b 0x122a2c5d90009))) (q (q (w 0x170c00245478b6e 0x162e880048a93 0xa2001c00300b9 0x340134029801a) (w 0xae006802a804f 0x139202ec16b00d5 0x3400d4007800e 0x6e2c9850a801b)) (q (w 0x143a035c5890a19 0x165c289416b8b02 0x142e2be851689cb 0x14f2286c58b0a5d) (w 0x16842a1450f8b52 0x145e2d285448a27 0x1522297c5850a8d 0x1674002453d8b1e)))) (q (q (q (w 0x150e08386d8800b 0x4540ca84d303f9 0xec2269c1dd033e 0x7f20a9c3a902a6) (w 0x110a2a2c1dd033e 0x54c1ee45478712 0x7c1c041538752 0x8740a943dd8042)) (q (w 0x67c3094153841e 0x684308421d8356 0xaa2a4c21d0c52 0x86c128402b80ce) (w 0x87e10f825080cf 0x1a5a2a5c1ed08c5 0xd9a2a6c3bd0772 0x1cec31e455586ba))) (q (q (w 0x17c41dc83668ab7 0x15b607580ae8ac7 0x118a2bcc3b90d39 0x156e2ad857d83c2) (w 0x1606010801d05bd 0x7f22c2c3b90c8d 0x15ba2c4c1dd039a 0x163e2a5858b89e6)) (q (w 0x134a0a6c3bb0299 0xc00d43bb830a 0xe2421f401b8bee 0x164e054848289a7) (w 0x7240c081330299 0x7bc2524133820e 0x7b40cb414d83e2 0x13ee27d84968393)))))) (q (q (q (q (q (w 0xaf415d80a70d79 0x16760c281fc8b2f 0x12922d0c2bb09e5 0x118a2d2c5f90b92) (w 0x6b438941f183e2 0x22d7c1e10b53 0x1dc16e45b3857a 0xf8c36145b78646)) (q (w 0x16fe1fe83768b77 0xbf22e1c3110589 0x32402082790ada 0x5642d587290b86) (w 0x9e6188845908aa 0x11522b6c3cd08ad 0x7a060c4590182 0x1fc30845ab8006))) (q (q (w 0x172e1ae86988b8f 0x193a2e8c7730ecd 0x16dc23145d583ba 0x176626a856f032e) (w 0x1c82242c3610909 0xfbc34845dd870a 0x135426f81be8bef 0xc1c24485108d7b)) (q (w 0x35c03780ac860f 0x454363843a815b 0x73c1e2844a81af 0x14461e285428913) (w 0x6f22a1c0ad0e99 0x5060e7844b0282 0xbf225dc49d0975 0x7b436746bf81d6)))) (q (q (q (w 0x1ca626481368d8f 0x4235fc6bf05f1 0x1cba398c20d0492 0x8961fa8225091a) (w 0x3da246c6ff09a9 0x41c3a944bb8976 0x4239ac4f50932 0xb043a9c20f04ee)) (q (w 0xef43b086d88ecf 0xf0422547618e46 0x110a0e7c1cf0783 0xd428247998706) (w 0xf8c230479d829e 0x1e8e18b82c48f3f 0x1a4036804d06b1 0x30c1ac404d8e9e))) (q (q (w 0x7bc1f684608e9f 0x19403184208f4b 0x128628f84a08843 0xcc23d3c3150021) (w 0xc241624331895a 0x10fc12682a6895b 0xd641aa829d04fa 0x1ea623d83170596)) (q (w 0xbca3d5c4cd0ad1 0x108a3d6c55f09c6 0xc2434447af877a 0x11f422c47b1862e) (w 0x1ed6174866e8f67 0x1ede17482e50cf5 0x1ee616f82a5056d 0x1cba3ddc3fd06f1))))) (q (q (q (q (w 0xc00e47bd8656 0x1b261b186c8803b 0x1efe14b80db0d75 0x57c39185210839) (w 0x10761f283bd02ca 0x112410983010581 0x14743e0c6ff06ce 0xef421085390a6e)) (q (w 0x12643df47c386b6 0x52410b80bb083a 0x1cac224844b08c2 0x1bfc37886d906ce) (w 0x14e429b85350a3a 0x641f2835b077a 0x14d4122841a8a6b 0xf943e183e5077a))) (q (q (w 0x149c1218366848b 0x117c2b885730a3a 0xf941ad83bd048a 0x127c25e81088487) (w 0x3f413880bb048b 0x112422584210292 0xd9c39587230ec2 0x150437f85270db2)) (q (w 0x15c42b785730a3a 0x3f61f2835b077a 0x14d614b826d029d 0x159c224826f029d) (w 0x140429a83670a3e 0xef4210841b0946 0x118420e80db06b6 0x117c14b82430032)))) (q (q (q (w 0x86220ec3e501fa 0x8ba10cc27109ea 0x81410c84f7059e 0x147437f83670892) (w 0xa5c20e85390a6e 0x117c1ad83bd0486 0x53a102c3e501fa 0xd428a8505048e)) (q (w 0x108420d80bb0292 0x1bfc29c86d90896 0x150400582710a36 0xdc42f285610a46) (w 0xd6c1f280fd040a 0x12841b340fd877a 0x31406487a8840b 0xd6407280fa8193))) (q (q (w 0x104140821986a2 0x115422c81590192 0x9bc3ce40c9862e 0x112c22481d503a6) (w 0x2ac03782d68487 0x14dc28484f105ee 0x1dac15c84b10a72 0xa441478307092e)) (q (w 0x9bc024828b051a 0x7540e684490486 0x1261de844b03a6 0x1be0ea80f50405) (w 0x2ae0a787350a05 0x1bfc29380490845 0xef40c2856f0ae6 0xa2e06f83528093)))))))) (q (q (q (q (q (q (q (w 0xa3e20d86ed0875 0x135217bc1cd0775 0xae425443bb89e6 0x8fe106823e883b) (w 0x65a250c2b504a5 0x102258c1dd0776 0xbf20ebc1d703b2 0x1dcc2af42a18542)) (q (w 0x13d61de800489e3 0x1cea27bc3950885 0x6142a24505864e 0x14d60dc84408a2b) (w 0x65229bc2e70a15 0x5a4230456183ce 0xcdc235416983e6 0x80405b81fc8bcb))) (q (q (w 0x1c8e26d8198816f 0x1122103c20704b9 0x364231425d84e2 0xcc206cc1f5032e) (w 0x110a0fac4630e0e 0x384044472b8716 0x38614b83708113 0x1c7a0a1c14303f9)) (q (w 0xd04233473588fe 0x5940ae81fc8ec3 0x1e7637f84e882bb 0x118a3d4c1fd0896) (w 0xea2069c0d301aa 0x118a3dfc2f90552 0x5ec21647c3864e 0x1f1e1f784608f8b)))) (q (q (q (w 0x118a3e4c0fd0009 0xc1422647cb865a 0x77c06e47cd83aa 0x74c22540dd814e) (w 0xe4437047cf878a 0x41c08284828fa3 0xdee1fe837a8907 0x11623e9c47108a9)) (q (w 0x11f422a47d588e2 0xb8c28647d7862e 0xa1614280108fb3 0x1b2a1e6c5fb0799) (w 0x17ec02046cb8bf6 0xf4e2fd83d28083 0xf221edc5fb07b5 0x17ec18d43c98bf6))) (q (q (w 0xf762fd83dc8637 0x1602010c5fb0041 0x17ec00f45818bf6 0x1562fd8054803f) (w 0x14a028c5fb00a1 0x17ec2d540538bf6 0x3062fd80c08b57 0x15b2064c5fb0191)) (q (w 0x17ec00e456d8bf6 0x75e2fd81d6803b 0x19d20c1c1830949 0x1fc30e45fb8d9a) (w 0x17ec0ca8197022a 0x1784001850a8fb7 0xa8615082fa8a17 0x178621d86d70d71))))) (q (q (q (q (w 0x2e005800906d9 0x1c1c06981610d75 0xc29746b988c2 0xf0c3af46d78bd2) (w 0x1f7615a83508ebf 0x7661e681d908b1 0x1022d9c2bb0b65 0x9a143c2870196)) (q (w 0x1bca3efc1b5036e 0x122c29947e18716 0x1f8e0e6863c8a67 0x8fe129823f04a9) (w 0x1f0a12ac0730589 0x1b3a2c5c2b90b16 0x7fa3f2c4f309aa 0xef429847e78f3a))) (q (q (w 0x1fa61dc83688a63 0x7f23f5c0f303fd 0x1cec2f44147828e 0x1e1421d854f0de2) (w 0x99417c47ed8c1e 0x1b43c387ec8fdf 0x181c23880690aa6 0x7f22a9c04d08f6)) (q (w 0x734225478783a6 0x7a41fb84608fdb 0x60e0bf81828fe3 0x3a0e9c1d30781) (w 0x7fa007c0370072 0x3c0278197011e 0x15c42bb84d70926 0x78416285e90a96)))) (q (q (q (w 0x11d41a9860f0646 0x1341d1806d00d2 0x154c30585ed039a 0x181c3c2870a801f) (w 0x11dc3ca400f801e 0x15c4225857d0c1e 0xd4c191800f0aca 0x1341d1806d00d2)) (q (w 0x154c30585ed039a 0xde05c81fe801f 0x8f201cc3c708a9 0x1e5c3b5404d8422) (w 0x14941b9404f87c6 0x1a60f3835b022a 0x118a036c1ad0875 0x5140c3408f83d6))) (q (q (w 0xd6c28d8366828b 0x5941eb43738aa2 0xfea0b2c3f708c2 0x86c16043a38a66) (w 0xfee0da84408783 0x7fc101815f030d 0x6cc039855c82bf 0x1fb43ce85148a67)) (q (w 0x1c8c2944553839a 0x17a608686f88abb 0x65228ac1cd0a29 0x3c0ba45ed83da) (w 0x3c00183dc82eb 0x3c00184e487bb 0x13614f804c89cb 0xe0209cc16f0271)))))) (q (q (q (q (q (w 0xd8c3b246078812 0x16962ca85a48c17 0x2aa241c0090905 0xe842b140ab80ca) (w 0x5dc00785aa8ac7 0x88607682208b57 0x145e00780030a2d 0xd9a042c08505b9)) (q (w 0x3c00e460f86b6 0x11ac1108466803b 0xef432d4221801e 0x1c2e07681f68df3) (w 0x15f2391c4f10891 0x1e163f687658e7e 0x1d423cac2570db9 0x1cfc3f6478f8f1e))) (q (q (w 0x11d423547978a0e 0x1fd615383508fe7 0x1ca2219c3930865 0xedc24b815d0202) (w 0x6fc0de8275016a 0x131c3f681cf032a 0x154426f86ff039a 0x1564249854f0d8a)) (q (w 0x1ca60d1843a82bb 0x3ea3c4c7890fd9 0x39c05747f78186 0xa7c108826681cf) (w 0x3c0ec84548ff3 0x7740d1849483b3 0x1fee3bc83d6892b 0x3c18a83190081)))) (q (q (q (w 0xddc0bb811c8ffb 0x21c16e417786fa 0x3c001816a8fff 0x1e763ce87ec9003) (w 0x55e0ac81570325 0xd5a401c47f0e31 0x1c2c07182e10496 0x1cb4233817903ee)) (q (w 0x57421d424b867a 0xd5c13f82a682bb 0x68c0ae427f86aa 0x1c2e0f386a282bb) (w 0x201600780030a25 0x1fa2396c4770e59 0x31c16247e986ba 0xc3c020480780e6))) (q (q (w 0x1aa2187c00f0626 0xf32189c6890f86 0x3c36543cd801e 0x10600780408d97) (w 0x9a014c00f0051 0x3c1e94027801e 0xf6e00783da87a7 0xc6a1e4c00f0791)) (q (w 0x3c001431b801e 0x30600780c08007 0x15b2064c00f0191 0x3c0eb456d801e) (w 0x9e6007827883af 0xa1a3efc00f0fbd 0x5240a1400f801e 0x51e0a581468287))))) (q (q (q (q (w 0x52e230870707f1 0x1eca143c42906a9 0xf441e9832103ae 0x7740ae43218fae) (w 0x11541e881d682bb 0x1bfc26343d188b2 0x115418f81d687a7 0xe3c239431f88ae)) (q (w 0x6bc0d1861287f3 0x115e18b87d48853 0xb12239c701098d 0xc29e47018ffa) (w 0x31606280fa8a7b 0xf523d9c2370041 0x3cc25243d5830a 0x1034205801c8fab))) (q (q (w 0x50c0c081288817 0x2026001850e8253 0xe02217c16d085d 0xd24160480b846e) (w 0x1eae3d581be901b 0x164a2cec1ad0b39 0x42c0c94593814a 0xa8413482fc901f)) (q (w 0xf5c377843a8543 0x204e12683509023 0x189a40ac33505f1 0x17dc34c481785ca) (w 0x2be05f80ae8bef 0x1db205fc0fd0cb5 0x20660c283e1039a 0x206e0bc81710755)))) (q (q (q (w 0x10ea40ec06d0c75 0xed4350481f8852 0xbe2410c54d0d36 0xb8c33f4823866e) (w 0xbea413c671104b 0x188a414c0f101d2 0x20ae336867b05ca 0x18f432388190c51)) (q (w 0x20b617286249033 0x1c54394482f8cfa 0x1c460d187109063 0x112a419c0fd0d3d) (w 0x45436448358a9a 0x20de05782c48d93 0x1a4a074c2a101d2 0x8ea41cc69b07de))) (q (q (w 0xbe211dc249041a 0x16c0fb42498ea6 0x20f617386149077 0x20fe34e83b70d45) (w 0x17ee32085fb0c59 0x1a9c35288330d21 0x5e435980529067 0x20dc17d40e981d2)) (q (w 0x7e441483370d67 0x14da074c0e91052 0x7e602a880504aa 0x1852217c179085d) (w 0x14de0cb865300fe 0x4206bc1a701ad 0xc2407441a78726 0x1a3c1f7869681d3))))))) (q (q (q (q (q (q (w 0xf941f1868c9053 0x1d4436a48299052 0xa0c4114841889a 0x9a2411c7530022) (w 0x210e17c86b300b2 0xcdc23b830906a1 0x197a411c823049a 0xa0c17c484583c2)) (q (w 0x26a423c7530022 0x212604e80898112 0x185e30c82e30c2d 0x170c075c0eb015d) (w 0xc4442185c38542 0x21360ee864c9097 0xbf2427c0510d65 0x144a17ec2f901d6))) (q (q (w 0x143c0b5806b0b5e 0x1ae41186b30646 0x1ae0358339109d 0x9dc0b5c2fd0589) (w 0x1ae184806b034e 0x9a20d3c1e70c79 0x3ac16242778546 0xc24075c8430542)) (q (w 0x143e07e86488547 0x145c27287c91011 0xd4c06f86b28a27 0x211c2d7c2fb049a) (w 0x1aca3e4c309066e 0x5bc1c046b38612 0x14f2411c40d0756 0x8ec184882303f2)))) (q (q (q (w 0xa8c3598333066a 0xea40b983ae83f3 0x8ee029851282e7 0x1f24359833503f2) (w 0x934145406b80d6 0x1ac19c884705f6 0x7e6425806b8612 0x12b417e826103ad)) (q (w 0x1ac18881f908b6 0x7e60ee864880d7 0x194c32081dd0bf5 0xa8e1ff846c8517) (w 0x70c0df8163026d 0xcd6131881482c7 0x1fb2131c2630f7d 0xce633086a9107e))) (q (q (w 0x19822fdc1e10cad 0x1fdc1aa45d58baa 0x1efe05c82028d67 0x198a3e4c1e10ca1) (w 0x185e30b87b705ce 0x180a3fbc33305f1 0x1cfc2834603822a 0x1d94263473f898e)) (q (w 0x179623a85e48ecb 0x131a40ac1dd0c89 0xef42a94823891a 0x3a42f2806a8aa7) (w 0x18ec17b864e81d3 0x179633086950d46 0xa841348059015d 0xcd411d40af85fa))))) (q (q (q (q (w 0xc2407480af00a2 0x1d4c17e40af895a 0xc24057838f01d3 0x1552057c06b095a) (w 0xe24074423b8a3a 0x1ac18484ad015e 0x3a62f286a8815f 0x1934150c3e500d1)) (q (w 0xbf634986a10c72 0x14c02a80510a25 0xc4423d8454866b 0x19d2035c06b015e) (w 0x192a057c66705c6 0x59425245e583ce 0x1a640368632907f 0x1d8e3b185629087))) (q (q (w 0x191a385c70b0c91 0x5cc001484783ce 0x191a0b9c6bf04c6 0x68c35742638e76) (w 0x83c0b980ea8d5f 0x9d4225406b80d6 0xee432c40eb889a 0xa1e143835282e7)) (q (w 0x98a35fc35d0d35 0x1aa131c45f07de 0x1b4c301406b8612 0xebe0a883ae9097) (w 0x1752426c84d0cbd 0x8ec2b2484f83c2 0x1a4430586988477 0x214e18482c090a3)))) (q (q (q (w 0x1f6600187d90a79 0x19f23a1c74308c1 0x1a9a42ac66f044e 0xf942fd45e58bca) (w 0x215e231845f0e16 0x129242cc30904a9 0xc34073485b81ea 0xb7402682f905fe)) (q (w 0xf52026c33305b6 0x1e5417c40e7839a 0xb0a17fc7510602 0x1ac07d8251012a) (w 0xa1c21280df017a 0x1bdc15a83090fba 0x14ac37f82fe850f 0xbfe18487dc8587))) (q (q (w 0x37e06f80bd01f5 0xa5c16a8209045d 0x82624784f909e6 0x36c14b8113002e) (w 0x141c2f5422f8f8e 0x1b44378860b045e 0x1c6c2a885570a9e 0x6b41f7843b1022)) (q (w 0x18b2117c5f10482 0x182c11182cf05b6 0xfbc31c82c30a46 0x36c10442d58646) (w 0x182c3e3829703d2 0x155c2a786d10de2 0x95206dc43b0aa2 0x8260d786110622)))))) (q (q (q (q (q (w 0x178c2d882d501b6 0xa4c27d820681b7 0x1b7413881490176 0x1e3c3f485630eae) (w 0x14ac37f85710a3a 0x18e2149c45f0ade 0x150430582930412 0x36c22f871b0ae2)) (q (w 0xfbc117857f0bc6 0x17c41ce824105d6 0x82614a820681b7 0xe9c1f981cd0269) (w 0x132c27f82090dba 0x9c405d849f006a 0x1d443ab8149020a 0x1bfc29587e90ac6))) (q (q (w 0xee42ca85f90a36 0x6c442c861c806b 0x11f41e840bb8876 0xd434981358616) (w 0x17c417580bb0aa2 0x2ee38a806c806b 0x18c401a85fb0b51 0x1e04035403581b6)) (q (w 0x6c642980db8426 0x210c104c5510a36 0x1e1a01ac5f1006a 0x98414441818302) (w 0x6400b8374845f 0xf0c12e860e84c3 0x113212ec6ff0a36 0x154437f81d5006e)))) (q (q (q (w 0xf5a01bc5590926 0x116a144c11307ee 0xa341b8429583ae 0x1840318200852f) (w 0xe9e035885285ab 0xf561ac80c30959 0xf5e18780750589 0x109c1e4830f07a9)) (q (w 0xf561d383cb084a 0x1adc3e74035806a 0x8b41b843f38a22 0x1de4428422d87ea) (w 0x18142cf829308be 0xa4e348869907de 0x148c4288223050d 0x1a6434883ef0586))) (q (q (w 0xf5417582930646 0xd601a86a5073a 0xd2143c32305fd 0x131c32b4035826a) (w 0x1fbc02888368527 0xe7618482c38dee 0xc0417c43d58646 0xecc28f85670892)) (q (w 0x214c03580db0ea6 0x17c419180350726 0x2164312445f87aa 0xe4c22f866f05d2) (w 0x1e5c32e445f806a 0x1a441f786a50772 0xf5622f83d50d32 0x118a1f7c51d0361))))) (q (q (q (q (w 0x15c222fc3930f92 0xd6c22f847d87de 0xf5401a83930cce 0x1342be865288bf) (w 0x214a026c39305c6 0x13e618487f70ea6 0xf5422f804d0069 0x2bc1ad81b0809b)) (q (w 0x1342b8851d09f2 0x15f2026c0350726 0x1a441ad865d08fa 0x57a026c04d07aa) (w 0x1ac160415f8172 0x13418583c70363 0xf563b382f8878f 0x13418880350726))) (q (q (w 0xd42e182c0806b 0xd602683c70622 0xfba026c51b01b5 0xf1e01a869506b6) (w 0x1aa418084c70cc1 0x1094213835087df 0xf1c2b283ef0362 0x207209ac135006a)) (q (w 0x1a541ad86a70412 0xccc41241b1806a 0xe4c33881350d4e 0x19f201ac0350362) (w 0x160209ac67901fa 0x93410c41b18462 0x216425682c100ea 0xd424083970612)))) (q (q (q (w 0x187417386748413 0x55e0ab830e8463 0x75c22882b3045d 0x1ac22d830b03b2) (w 0x207a117c30b079a 0x17c406d851f0aae 0x12b44298075045e 0x82401a839710b2)) (q (w 0x8bc01d83d681b7 0xee01a8209072e 0x42410384fd0979 0x106c1368143051a) (w 0xda44288775074a 0x14ac293849306ce 0x15cc2bb851d0a82 0x6843e385710ade))) (q (q (w 0xf941ad864b0bca 0xec34c83b50d22 0x36c34f88590c46 0xd41cc82eb0242) (w 0x4261e6845a81b7 0x50e28387470c79 0x3da103c1af0875 0x6bc2f040d181a2)) (q (w 0x214c12a82130c4e 0x1a7418586a30d4e 0x36c01a82090076 0xee2398728806b) (w 0x11b206dc6c50335 0x16402d840503ee 0x7de301864a80b7 0x82630186d30eb1))))))))) (q (q (q (q (q (q (q (q (w 0x7dc348422f844e 0xbae37c844883ef 0x112422681cd0df1 0x194417186528617) (w 0xe5e02c883a861f 0x18d21ccc1a30c8d 0x1a3c1e3c6490c06 0x196c3b5862a87af)) (q (w 0x5fc1f4876c87df 0x1fb40ee87aa82ff 0x6940cc43e9839a 0x302212c07f080b) (w 0x8bc32640c18622 0x8be32f866f0c72 0x66a076c0ed010d 0x6dc42443118ef6))) (q (q (w 0x2fc330442780e6 0x1dac290877c817f 0x117e425877c88a3 0x11ce41483e10d39) (w 0x11f635083e50d51 0x12f618485af10a5 0x92227cc0e304fd 0x9261848853097a)) (q (w 0x110a027c3b5009d 0xeec30144bd8372 0x13f60d0875c89f7 0x10fa28fc5f109e5) (w 0x18c101452188f6 0x564007452b80c2 0x158e21c8616801f 0x13d2239c36f08e5)))) (q (q (q (w 0xc28944f58006 0x15fe03186b88a27 0x2aa121c0650485 0x9ec3fc400b8016) (w 0xf740b883b11036 0x11a407881750702 0x11d423383370682 0x106423940ab8812)) (q (w 0x32623d80c887bb 0x197a239c0030a19 0x8bc33e450d817e 0x163e1ad858e845f) (w 0x12f2287c50f0c99 0x1e4442b45a9872a 0x170e0f381968b5f 0x178631580690c79))) (q (q (w 0x118a1ebc3d70cb5 0x12f2131c2630bf6 0x17f425245e58722 0x1912252c5990b9a) (w 0x7fa2fcc64f0a1e 0x3f4310461781a6 0x4d433a46b78c3a 0x14362868656826b)) (q (w 0x1a6a35cc3b9108d 0x1aa43508639009e 0x3f403486348da7 0x1ade35b86248dbb) (w 0xdda38ac1b7090d 0x5da2d5c37d0b56 0x8e416d47478466 0x7c010837c8473))))) (q (q (q (q (w 0xdf60f386d2803f 0x1b4e33583e30cd1 0xdf6354837d0c99 0xa9615282a906ed) (w 0xec23a8c1b70a8d 0x15743ac440d881a 0x89c08a81a500fe 0x1d5e1ca843e8abb)) (q (w 0xec2117c22f0d25 0xb9432047598ea6 0x1ac403584428ebb 0x1cc0db8157036e) (w 0xb94334415784aa 0x19d417286668edb 0x11d421f47758c3a 0x1a641dc86a48ef3))) (q (q (w 0x30623880c08ef7 0xf56184833707a9 0x4be0c5810b025d 0x2f407d80950959) (w 0xac414f835304a6 0x214c134806b00b2 0x1bdc06082f9007e 0x2561ea8309066e)) (q (w 0x8fa05ec7270d25 0xdcc40f40c1804a 0x25419b839c847f 0xcdc23b82fe812b) (w 0x191a04ac3d5012a 0x1ca2134c65903ba 0x65214fc3710dde 0x90c2bd42b18e8a)))) (q (q (q (w 0x33c05884ba8487 0xbfe18083d2819f 0x188a19bc0030009 0x4341bf43738342) (w 0x88611082da86ff 0x11ec18f439d8df6 0xf56172867e863f 0x1d40db88070139)) (q (w 0x4d609a867e813b 0x216a01ac0950069 0x12ee0fe81ff02fa 0x1a2a008c2370021) (w 0x1ee416e441d883a 0x1bde07780868ddf 0x1e0616f872785b6 0x135c2ad85b70b85))) (q (q (w 0x16de27386f109d6 0x1bbc15b8059010d 0x1e3e0f386428f0f 0x1e4634483b90d05) (w 0x19322bcc5790d51 0x15c40a145858b0a 0x213c0d3479589ae 0x1f8c32641a78baa)) (q (w 0xf4623c83d08bab 0xa0c10783af0081 0xe92065c00f0196 0x3ea107c25b07e2) (w 0x96e1a88357018e 0xb7a1abc79d0b11 0xa9615285ab01de 0xb6616c80ef0b55)))))) (q (q (q (q (q (w 0x94a1d2c0750f45 0x343ec82b5070a 0x1282129c0030042 0xebe0018021001a) (w 0x1f6204cc34b0131 0x8400e83af05be 0x15421a5c8050006 0xebe21d835b09e6)) (q (w 0xb840ce853d0572 0x7415f80990136 0x9540018021001a 0x14f200dc01b09ca) (w 0x6c28582e70b02 0xad4128401b8006 0x2642c087d88133 0xc010800d0036))) (q (q (w 0x6e1a58805006a 0x7400d82df04a5 0x6e40280030042 0x6740d7873d0a15) (w 0x266001800d003a 0xc0418b879b0a2d 0x14f4173850b04aa 0x264001801b000a)) (q (w 0x160018581100a 0x1f4a00dc2b3043d 0x26622b831702b2 0x1204dc38f0941) (w 0xa844044159890e 0x110c1ca880102b2 0x14bc002854709ca 0x25c06441598006)))) (q (q (q (w 0xc5c1aa88130596 0x7401082df068a 0x10640ac8003087e 0x115a04bc00504f2) (w 0x3404b801b03ae 0x1200dc0030042 0x75e0ac8097836e 0x136437f85270485)) (q (w 0x76c0cd821f89aa 0x11441ef83e708d2 0x1c36b811500fe 0x1d5c400819d0482) (w 0xb7c29e84e506b6 0xcd427a801d0042 0x564002800309a6 0x142c00d85170832))) (q (q (w 0x7c289400783ae 0x1c21e852108ea 0x1064002800302b2 0xb9404b850a800f) (w 0x11cc00185810a7a 0x6dc285401b800e 0x3400e873c803f 0xb9400ec50b0006)) (q (w 0x14f400384730036 0x11ca003c0030b02 0x8400682e50136 0xc00285810a7a) (w 0x74001c007066e 0x1c001801e800f 0xe1c1bd4003800a 0x360aa818c800f))))) (q (q (q (q (w 0x15402980510005 0x11a4154846a8037 0xc742b6401d872e 0xc9c2ad401f88b2) (w 0x14603987a28043 0x11b2029c74f0431 0x11dc19e82db0ed2 0x11dc19e846c80ab)) (q (w 0x191427e861c812f 0x2ac30e409b8cae 0x5661ae835b0c3e 0x1a220c6c26f0af5) (w 0xa041ec41d7864e 0xc6c1a881d908aa 0x9461da828e8487 0x94e31383e30c3d))) (q (q (w 0x9be03a83190589 0xb6a140c5631055 0xb6a147c2df05b2 0x1972150c237054a) (w 0xa9635286a70e7e 0xace119821b049d 0x118215fc3650b41 0x19820f7c3f703de)) (q (w 0x1a54327863b0c06 0xb660dc872a8597 0x19ac33780fd0ccd 0xec413d826685c3) (w 0xeec0ca42678756 0xd6c1b0811a84f7 0xf9c14b841a8237 0xc663d68448852f)))) (q (q (q (w 0xcd61a083430005 0x76400f800f063d 0x76607e8630801f 0x1fd219bc3b90c65) (w 0xf613f803d018e 0x8d436082a9051d 0xc9c34040c78712 0x88c1bf428f8cea)) (q (w 0x5460a886ca8553 0x186c321855d0d01 0x10d415c86650c5e 0xd0e18b83d08683) (w 0x9ea1a2c2e50ca5 0xb94309434b83ba 0xd0c06443558c82 0x5de3d981768193))) (q (q (w 0x8f414d805904b5 0x9fc01e80fa847b 0x3ee35b8626807b 0x14d201ec4f90079) (w 0x11ec13c427f88f6 0xd9611b837684f3 0x14ea063c0c70e41 0xdde3bb860b0646)) (q (w 0x6dc12a834f0f25 0x1ce43f0802b069f 0x31e1c480c686f7 0xac213437b86f6) (w 0xdee1bd82d90ea2 0x7fa1bfc6f50d41 0x137c27581bf019e 0x135426b83f507ee))))))) (q (q (q (q (q (q (w 0xf5c0cf81150eaa 0x1a3c30085cf0c92 0x22c32d81e10c6a 0xdfc32d81cd06f6) (w 0xdfc38a86a286ff 0xe561ad858a86ff 0xea21bfc5a906fd 0x54e3a98153050a)) (q (w 0xae015834f0e71 0x42c095809d0081 0x1a843b18696813b 0x64c0e384530196) (w 0x1bcc00d8283013a 0xdec109844104aa 0xdfc0158073036e 0x121a04ec073058e))) (q (q (w 0x103c19a412b8372 0xa0e23a846b08d2 0x19d432982f70c59 0x6141ab42f78cfa) (w 0x19e417b8640869f 0xdfe42286a885ef 0x19f21ddc09d0c41 0x1ed431243d185ca)) (q (w 0x83e1b1820e87b3 0xa5a1f8c35b08a1 0x11742d7429786b6 0x109e0d584ba8837) (w 0xb6a228c46f08d1 0xa6e153829b0676 0xbe2077c0ef0815 0x1b9219dc3330612)))) (q (q (q (w 0x97441f440b83d6 0xa1e143865488ab 0x1dfc11a834d05b5 0x1c24013834d89a6) (w 0xc6c0a8801e804f 0xe61ff8039063a 0x115a0a8c3930311 0x11d43ab431d838e)) (q (w 0x16414e86b288af 0x179405f429d854e 0xa9c13f865e854f 0x18f2095c6570256) (w 0xf841da862b07e2 0x4ac2f0427f8cb2 0x196c1f280c90cae 0x2fc32f86610cae))) (q (q (w 0x67c18840bf8cae 0x45433081a70ab6 0x156a095c6570c7a 0x88c39286d10ae6) (w 0x1984095807705be 0xa9e32b863d022a 0x67426d81a70335 0x11fc39284410a52)) (q (w 0xb6c16e822300ee 0x195c08a82a70646 0x1f44315863d017e 0xb4c09542a7817e) (w 0x4542a08725059e 0xa1a095c6570c7a 0x19840d3855b0f86 0x2fc23f82a70ca6))))) (q (q (q (q (w 0xb940158614850f 0x15c414382cf8ca2 0x18ac15386530256 0x2fe05f847f0f42) (w 0x87c0ca412b8e2a 0xfc414183e703b6 0xe6c37c827f0482 0x6743bc85870cb6)) (q (w 0x4ac064865f090e 0x18ac31e8115017e 0xcf41ce421f8cae 0x1942143c47504ff) (w 0x194c10f83f905ca 0x4ac30a80bf050e 0x2fe05f847507f6 0x9bc10c827d0535))) (q (q (w 0xac30a83450582 0x134c21f86510716 0x4ae05f87350602 0x194c05f87e1059d) (w 0xc8c1618654843f 0x12432c855b0042 0x194c10f8241009e 0x196c18085870bd6)) (q (w 0x69c23d865f0e6a 0x18ac09584750cc2 0x54a010c0bf0fc2 0xb0439a814307be) (w 0x120c03c85c28093 0x135c1b3836d06be 0xc0c02485710a3a 0xcec32c8655060a)))) (q (q (q (w 0x16e437c8753009e 0x11ec32f865b0bd6 0x67c23a8661034e 0x84c31e812b0c56) (w 0x95401386150582 0x1f8439a80210602 0xab43ea4021817e 0x4a42bd8201016e)) (q (w 0x15a426285270926 0xfac1f685650ace 0x197c37c874305d6 0x18ac23d81850046) (w 0x110433081a70a92 0x17ac2dc84870fc2 0x196c30a80210b0e 0x2fc2a386510f32))) (q (q (w 0x79407982008093 0x1554123865080f3 0x78c23a83a309a6 0x17ac2dc81a703ce) (w 0xa4431e80bf06de 0x19443bf8536816f 0x4a615580bf055a 0x8c35d81110edd)) (q (w 0x604094800b0932 0x1bc1488079016e 0x149c24983ef0af6 0x15a428e84c509ae) (w 0x1be418585650ace 0x842c385eb0b72 0x196c0c286150c7a 0x1f7c0ce865f0c56)))))) (q (q (q (q (q (w 0x2fc39a8049036a 0x1d44015400b8192 0x2fc1bd800a8093 0x1be23d84d28017) (w 0x23a03cc735017d 0xfd4375408f865a 0x1cbc1fa80e0816f 0x3860c58432817f)) (q (w 0x1892088c3b90c3d 0x442094c6390356 0x4a609483370356 0x2084095c47f0e71) (w 0xcdc09481ad0ef6 0x6b4095877a83c7 0x4a441081e30c72 0x78e1dc86688253))) (q (q (w 0x1a320f2c3b90ced 0xee41e285fd08aa 0xa4617181e4843f 0xa6e1dc83c50949) (w 0x1a32153c33d05b5 0x1cd42a642ab8772 0xb4e094843a859f 0x794088833f0109)) (q (w 0x792042c2e305d2 0x21417180050472 0x21643c840058872 0xb9c3e18111010b) (w 0x140f185dd03ca 0x1cec191854d02b6 0x11841ef84450b0a 0x216408840058d72)))) (q (q (q (w 0x1e442ee81e305d2 0xa6c205832d03ca 0x1c1c1e1854d000a 0xf7c22285850e76) (w 0x802002c6b908c2 0x1c44002415b830e 0x1ca2002c4450b0a 0x1ae40028187806e)) (q (w 0x1622285850346 0x7920c3c1a3030d 0x1dc068807f0df6 0x2104223875b03fe) (w 0x15442a786ff0d8a 0x51c24c84b70876 0x68c3a483c305aa 0x13aa068c18702e6))) (q (q (w 0x15e42c280d11062 0x5cc0ee8445000a 0x1dea002c4450b0a 0x162228005059e) (w 0x1ff43ee40d18556 0x9843a4821e82e7 0x61e00285f101a2 0x44210fc47f0a99)) (q (w 0x153423f82e50e72 0x214c035843e8473 0x1102035c3b3043e 0x83411e421f88fe) (w 0x4ac2a6423d85b6 0xee4134827a8557 0x4440d080050be2 0x34419b81150556))))) (q (q (q (q (w 0x492134c4450b0a 0x17f424881258906 0x15841dc84d90b9a 0x34419b81150786) (w 0xa9a167c4450b0a 0x15e403c82090446 0x153415d82bd059e 0x8e40f280d10be2)) (q (w 0x16140d0806b0f22 0xcdc0118005088a 0x1bba0f2c2ab0222 0x8e616087870e4e) (w 0x1af2153c7e70899 0x1e430181dd014a 0xcdc13481e503aa 0x1e44068854d0fa2))) (q (q (w 0x1ae222858500d6 0x1bec19e84770441 0x1ac148877a83cb 0x7ac30b4221888a) (w 0xdd40b3837084d3 0x153423b839c82cf 0x1ac3bd8291067a 0xcc41314291888a)) (q (w 0xb40ea844d060a 0x88416683c30536 0x2dc13085510dfe 0x142f885570da2) (w 0x15e42a786f10fe2 0x2de06884450522 0x7ac231832d0109 0x15e42a780b70de2)))) (q (q (q (w 0x1dec17481110522 0x1612042c44500d6 0x1ac3bd80850e52 0x1ff412a406b888a) (w 0xe4c0888025025e 0x10ec0ce8129035e 0x1ac0f1854d088a 0x11140d18584810b)) (q (w 0x133c069815a816f 0xdc0a384990536 0xf0c2a6841905aa 0x1fc42ac84930e92) (w 0x344042854f0de2 0x142f880bf0d72 0x153c37885570da2 0x2dc09080d1010a))) (q (q (w 0xbe413b824e816f 0x1c6c1b883230446 0x80c0bd842d07be 0xc0418280b90f22) (w 0x17c41d981d5089a 0x1b442a886ff01a2 0x2142ac84930aae 0x1ac0f1854d056a)) (q (w 0x1405b84450252 0x8041ef87c48223 0x61c0f580d308c2 0x2dc0948111017e) (w 0x142f883b3088a 0x155c368855101a2 0x1564249854f0de2 0x78c2a682b5010a)))))))) (q (q (q (q (q (q (q (w 0x1f340c340b780d6 0xd405f8791011e 0x1bfc36886f1016e 0x2142a885570a9e) (w 0x34400285f1088a 0xcd40b940358872 0x11dc0c480e1010b 0xd42bc83b3056a)) (q (w 0x1ac0f18393088a 0x1bfc42040b78a9a 0x111405b82d30aa2 0x101c2178468816f) (w 0x2dc1808351066a 0x1ac0f182b50766 0xd42bc854d08ee 0x1c640f14035888a))) (q (q (w 0xd43bd854d00d6 0x1dec2a6847f088a 0x18fa01ac445006a 0x1754225406b85ca) (w 0x49c26184450dfe 0x1f0205bc11302fa 0x83c42d40d18a36 0x14b409980cd0122)) (q (w 0x159c043821700e2 0x8f43f68763058e 0x190c03c85d500ee 0x193c04a86fb067a) (w 0x12bc291856f06ee 0x8c3ae80b701a2 0x1114370838f0c7e 0x184c2da85830bce)))) (q (q (q (w 0x191423f819d06ba 0x87c3e886290e6a 0x1c6323812b006a 0x1052043c1150695) (w 0xf4121806f079e 0xd0c38a833508ce 0x7623a801d063e 0x19f2037c35d0ed9)) (q (w 0x1b3c30840918192 0xf5c0fe81850c52 0x15942b484d70926 0xd6c04340b7839a) (w 0x192431a868f0572 0xbdc05b871d0d0a 0x77440c40b7888a 0x76c40a81f90506))) (q (q (w 0x2de04a800b016e 0x1a6a066c4750495 0x136436886c90192 0xae43f240d18fb6) (w 0x18bc308862d01c3 0x67438a80950223 0x44e23a8441036a 0x4a61a3824d0581)) (q (w 0x88c09480670035 0x1f6c26c86d10e4a 0x76c3ef8113022a 0x1c54066819d08ce) (w 0x11d43bc84410712 0x3c28f406786b6 0x26c34982b909aa 0x25403386810cea))))) (q (q (q (q (w 0x1c54066819d016e 0x11040da87190712 0x1932033c4750ef2 0x67405b80670192) (w 0x1c641c48715019a 0x11d43bc8441036a 0x19340ee80d080cf 0x114434986390d42)) (q (w 0x33405b80670506 0x1c5400587190712 0x11040da819d0ef2 0x294092406788ea) (w 0x6fc15d82bd0046 0x17cc2e086190ebe 0x137c24886730cc6 0x135426c83410a36))) (q (q (w 0xdbc08a87db010e 0x4440e681dd06b6 0xe6c1a181dd045e 0x8e005836f06b6) (w 0x1be0ee806f0fc9 0xeec27984e90a29 0x1be03781590c22 0x26e316834f0cf1)) (q (w 0xae4342834f0c5d 0x2c002809b00de 0x8c3ba87350156 0x11040da8095033a) (w 0x11d403387150ef2 0x324416866e800b 0x24438a800500ce 0x1aa002c715000a)))) (q (q (q (w 0x190438a861300ce 0x1623a85f5000a 0x1a4c31c835b08bd 0x1ce405b40678c9a) (w 0xa1c1ef800b00ce 0x115c2698719000a 0x7423a8441033a 0x7600287f302f2)) (q (w 0x1c5405b80c900cd 0x104c203828707be 0x115c002801d066a 0x2c23a8441033a) (w 0x1c40118774803b 0xd0c1ff85f1045e 0xa1c00280950736 0x6743bc8715003a))) (q (q (w 0x8e23a8441036a 0x104419a803d08d5 0x1c5401187350826 0x1623a8005003a) (w 0x7632785530c75 0x1cc416d40238d52 0x9543588349062a 0x6a01ec7390e6e)) (q (w 0x1e540e44067841a 0xd5a035c8290342 0x208403586a90342 0x1741d6406b8bf2) (w 0x5ec0358417001a 0x42c005811f025a 0x15c3d9839b01f6 0x10f401487ff00b2)))))) (q (q (q (q (q (w 0x1dc3fe847b000a 0x214c18a87f905ba 0xf4033880d0582 0xa601186a2801b) (w 0x3402bc2a10035 0x1763c382c080b3 0x3a417e83d30bb1 0xc042fc800b034e)) (q (w 0x1bcc0ce805900ba 0xf4002800d0886 0x3601e878108f6 0x6d41cd87b30f01) (w 0xf4006843f0882 0x1d6c03b86fa801b 0x34172867880b3 0x19e23e869280bb))) (q (q (w 0x1a5201fc03f074d 0x20a41f0806b800a 0x1434e406f8712 0x1be1c4882900de) (w 0x1bc038c0050d45 0x1c2037c3891052 0x141ee40919052 0x26c414806a8137)) (q (w 0xf7434a406b8122 0x26e12386688123 0x121412f80a305e9 0x129424586bb09fe) (w 0x17f42cc85cd011e 0x1292051c35f086a 0x28c18280ab811e 0x26c1b3836d020e)))) (q (q (q (w 0x1bc4271857b055a 0x159c2af851d0a4e 0x1434e86690aca 0x1c74010409b8d2e) (w 0xfac1f6809b0892 0x1a6c31986830d3a 0x8600288210d2e 0x841f180290cc1)) (q (w 0x1ac002806f0716 0xa602e83ba8043 0x1bc010805d8cd6 0xac40b4021807e) (w 0x19c41c5800d0cfe 0xfe35180910712 0xfa037c07d01b9 0xf8c341403f800a))) (q (q (w 0x1b1c323407d8d0a 0x15c40db84d70c3e 0x674193800b0afa 0x11ec00684410cee) (w 0x8413c807d0712 0xa2010c03f1052 0xe24369802107c6 0x1484010c03f1052)) (q (w 0xfe36a81fc8053 0x2461df86d50895 0x17f42cc80ab060d 0x28e0ea88348137) (w 0x24405181d30135 0x13a427386ff0de2 0x211c3198185007e 0x1a6c1f583ed036a))))) (q (q (q (q (w 0xf8c221819d0052 0x234100403f8042 0x135c249876f0336 0x11242b28569098a) (w 0xf7c1bc810d1042 0x117412980290d36 0x191c423803f033a 0x110c0da8633030a)) (q (w 0xa6010882907c6 0xa601480210e6d 0x84221818f0959 0x66c15482d6807f) (w 0x1f0c2b884d70a12 0xfc03e82b9064e 0x6741dd83df00fe 0x1c2c32488290886))) (q (q (w 0xfe014845d0042 0xfc33c80270019 0x9e014809d1052 0x1c84006402980e2) (w 0xfe035802107be 0x1c633f84250c9d 0x1401085210d51 0x9c327407d804e)) (q (w 0x1d14038408d800a 0x189c379863b09ae 0x1c60028443036e 0x1c427585150015) (w 0x1f404686f30c76 0x84014806b007e 0x86013800507be 0xce423d87390191)))) (q (q (q (w 0xabc3848670804f 0x15043f0867f0d2a 0x1a7401386a30aca 0xa427b800c8053) (w 0x1dac3514029836a 0x84014863b076a 0x159c293869d0d46 0x8c0054027804e)) (q (w 0x200c35183890a42 0x9c00780e90047 0x702014c43f071e 0x126409b81df0142) (w 0x140428184c90946 0x108c082826d029e 0x1374382851106ce 0x157c1f3851d0a4e))) (q (q (w 0x39c0bf85650ace 0xd6c00581cd0fda 0x9c1d08185077a 0x18ec12086a90d46) (w 0x11ec2ed85a70c1a 0x8c34a802908fe 0x7600e800a8047 0x1aa4007c47b001d)) (q (w 0x7620c8027003a 0x1e2013c4b901ed 0xd6c3c082230412 0x193c015862707aa) (w 0x7435187350d2a 0x7631d80230ce2 0x6a011c0930ddd 0x13f433c40298e8e))))))) (q (q (q (q (q (q (w 0x1a2201fc6210c92 0x4d4147832701fa 0xfdc0f4852480d7 0xd843b940718512) (w 0x1f6376842280f3 0x1e32046c1cd0f15 0xc143c540918602 0x9cc138844e8127)) (q (w 0x276002860c8137 0x214c184875302d5 0x740dc88168143 0x2ae3e8801c8147) (w 0x110400680a30cfd 0x1982051c0ab0ce2 0x2de05586a30e3a 0x19fc05b841d0ac9))) (q (q (w 0xe2c006869506b6 0x1aa405080ab003a 0x7437980a308f6 0x1c5a00ec01d0e12) (w 0x177a020c0410ffa 0x1b02051c2e700e6 0xba42f786e70dee 0x28c2f980730bbe)) (q (w 0xb6c07782de8147 0xb1a055c2370702 0xb8c2f780b78436 0x28c00d80ab0be6) (w 0x18c02f8127021a 0x28e21d85570922 0x179a00fc47b003d 0x14fc249820103ce)))) (q (q (q (w 0xef4002801d0846 0xe0c300800f0c12 0x18403280a30c0a 0x67c2f340a380c6) (w 0x1812051c0a30157 0x4343dd40cd801e 0x10ec2ab8491024e 0x28c031805f01a3)) (q (w 0x3761a18605035a 0x39e21085e9024d 0x10ec2ab85270922 0x28c031805f035a) (w 0x39a06ec0dd0c02 0x13ac27684c50a4e 0x39e051806300be 0x10ea066c0dd0199))) (q (q (w 0x7342f5407d80fa 0x182407380dd8a56 0x1d0439a8601019a 0x28c06840e78146) (w 0x39c30281ad00be 0x1ebc30040a380c6 0x1b42ab85270146 0x334304806300ca)) (q (w 0x1802036c0e70c0a 0xedc03e40a38e6a 0x1e0203ec06300ca 0x135c27e85f3046e) (w 0x179c2ef801b0a72 0xa42f740cd8bd6 0xed4066841e81a3 0x18c03284190042))))) (q (q (q (q (w 0xb4021806d094a 0xbc0238031008a 0x1edc2f740658146 0x17ba051c02902ee) (w 0x484051838505d2 0x28e03285df0c0a 0x34418b83c1073d 0x177c00d812105d2)) (q (w 0x33605180650c0a 0x1804066807d0c11 0x129403286050146 0x114016804300da) (w 0x2ac01780470062 0x80405d84ea80cb 0x2ac031806103ba 0x80203ec5e70bd6))) (q (q (w 0x1840ee842109de 0x1e64300802100c6 0x19403e8605036e 0x2ac03685eb0bce) (w 0x49c08a85e68043 0x842d2806300be 0xbc023802d0062 0x13ac2628043008a)) (q (w 0x179a02fc0ab01ba 0x14e42a0835b0efa 0xd0c30083e50842 0x842d2805f0c12) (w 0xbc023802d0062 0x8604e8043008a 0x86010807d0c09 0xb5202fc1a30bcd)))) (q (q (q (w 0x179c02f87290e1a 0x17c0ee85ea80bf 0x11c4234405f8bce 0x17c3f0860480c3) (w 0x1822031c0210bc6 0x1812032c60101fa 0x1832036c05f0882 0x1423d847f00ca)) (q (w 0xb401880630b4a 0x10c022802f008e 0x6d4036805f0c0a 0x842f1805f0c0a) (w 0xb60eb867c8043 0xbe34283430d0d 0xe14201816d0e05 0x940d980888063))) (q (q (w 0x175a021c0730a66 0x11fc2e780fd08f6 0x16d2022c0050bb6 0x6438785d30346) (w 0x11400cc5d3002e 0x5c00a8404808b 0x6439c85ad09b6 0x14a42d885b5008a)) (q (w 0x6402283fb04c2 0x36c260401986b6 0x8742da876f03ce 0x5c00980150e6e) (w 0x643f085c8808b 0x1141c4800c808f 0x176c2e780470b62 0x642e4800508fe)))))) (q (q (q (q (q (w 0x134c38f800c808b 0x11600c85c9008a 0x642e487350b9d 0x17e3b785b0808f) (w 0x142ed857d0015 0x55c2e240638de2 0x142ed8063064e 0x1142e082e50b5a)) (q (w 0x1dbc0cf85b480c7 0xb642d880630982 0x4c02382e50b5a 0x170400c85c9002e) (w 0x17c2e74045808a 0x1d4439a87090a92 0x1142de80170026 0x4e26080190b92))) (q (q (w 0x151c0ce87710b69 0x5c00a80050bb6 0x642e480450b7a 0x16e2009c0130d8a) (w 0x95418081991046 0x5c00a80510bae 0x4c2e985b50346 0x136c2ac881e8033)) (q (w 0x540cc80130ba6 0x16d40d18019002e 0xeb2009c0130ba6 0x2da00ac3b304ae) (w 0x2b200bc01b00e6 0x660de81c50166 0x1974348858f0c95 0x13ec32540458d4e)))) (q (q (q (w 0x11e348865d0c6e 0x1ab202fc6af0119 0x8424b40638042 0x1b6010849880cb) (w 0x127a03ec0210935 0x8402540898042 0x8424e404b8026 0x4c251409d8026)) (q (w 0x8424740a38042 0x8435d40ab8026 0x4c00040ad8026 0x4c01085968003) (w 0x2de01083068167 0x2ee01080130299 0x15fa066c0130909 0x4c2d940d18026))) (q (q (w 0x376010815c81b7 0x39e00980210b25 0x3a601080130295 0x3be01080130661) (w 0x3de01080130929 0x42e00980210305 0x33a088c0210489 0x109a067c0130042)) (q (w 0x1152089c0130042 0x7d208fc0210026 0x2f2009c0130042 0xb403388550f06) (w 0x1ac34240218d26 0xe52016c135064e 0x1ae172861b03ce 0x6fa05ec0cf03fd))))) (q (q (q (q (w 0x6cc40740cf81ce 0x1cc18d8453024b 0x4a63fd8460824f 0x1a2407e87e10d01) (w 0xfec23f847b0d0a 0x2b2095c005003a 0x1ac332412d87d6 0x190c39a88030d02)) (q (w 0x1ea2035c673003a 0xb6a099c3bd030a 0x135c11185710e96 0x1ac1ad86cd0412) (w 0x11fc39a87390d02 0x71c34481330d0a 0x67c005801d0f1e 0x52e095862f0c86))) (q (q (w 0xbc027800f0d05 0x18bc21c878f0296 0x4ca007c01d0256 0x1a02017c689039a) (w 0x7c34480fd0092 0x18bc3c7804f0d06 0x3f6007801d0256 0x13c341801f005d)) (q (w 0x4ac317878f0356 0x186c007800b003a 0x88c3c0400f81fa 0xd6c321806b0412) (w 0x18bc39c87350d02 0x3c342847f0016 0x1342007c0050256 0xbc4254401f8112)))) (q (q (q (w 0xbe3f683e90aca 0xbf2027c16f0239 0x14354802b071e 0x148a024c0490e6e) (w 0x842538853009a 0x19bc354803d0cfa 0x12f41c880670b52 0xb64349835b000a)) (q (w 0x341e840218092 0xf601086250482 0xf4170870905f9 0x1f8401ec0050d52) (w 0x1ec419182c28093 0x15c43e1855b0626 0x189400584fd09ae 0xdfc32686a90042))) (q (q (w 0x141be867d000a 0x31c00640498092 0x1cd401ec03d0092 0x136010882e8093) (w 0x13643c086d10351 0xd6c00286a90ac2 0x18940d2866f009a 0x12434981150042)) (w 0x1b841c886390c9a 0x21807a 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1787965338231652356),(1,13825851550),(2,2089209),(3,8892389116447317893286),(5,2039866),(6,136905305546952),(7,16711893082),(8,8523364148137306939589),(9,115457101651563058035015710),(10,1071985915339841611),(11,1646745),(12,94911081208764017685118999),(13,194),(14,17047691390),(15,1373639670742876164),(16,138555176845436),(17,69521167628621112438628501),(19,1783443596394070040),(20,127558852616360),(21,136902620807321),(22,628949711139082004442771349599),(23,37782916801082079364735031),(24,77380661380308376802107567),(26,15704498285),(27,1697925783156621341),(28,1153061709319905515),(29,563016480049291319),(30,138555177173116),(31,11438062307268436557883),(32,13490290844),(33,117661234438297),(34,9372063008603931131986),(35,9150620980841263415378),(37,222656339492894),(39,11476992167),(40,2072729),(41,1153042464845791381),(42,108208269780472623455330402),(43,15571149015),(44,11438129861806361346103),(45,1153061708514443471),(46,136905305423984),(47,756673464995905595),(48,140204713033918),(49,255039224581488759049782706180),(50,1747438439814627332),(52,572017632728244265),(54,1769956437951479812),(55,1072084487135599528868707557401),(56,69825900961833),(60,27716632611),(62,1783467236833591300),(66,9445881516148911358124),(67,31133455786242757116747817),(70,563016480049291320),(71,210015244476447),(72,995364245246672952),(73,4612231004014105788445),(74,2089179),(75,1148550412104294590),(76,17114833069),(77,1711436583045472316),(78,220457316237342),(80,1794248),(81,213860246470686),(85,217708537167902),(86,215509513912350),(87,1035945575462150246),(89,225330175238654026754770034692),(91,3431499763460834820100),(93,314460346836157933512206548996),(94,792305201483792373111385710616),(95,14094924830806597451855),(96,574473699359187614264108327065),(98,103914654646424),(100,16980582552),(101,1058467421688979645),(102,216060678782980),(103,52174044722018715848550963038092804100),(104,14463967798669093511201),(105,210015244001311),(107,544992183921860649),(108,14094708658021329199135),(109,1787979085415464964),(110,4612231016108666576900),(111,10805797016),(112,29622040279827086118936601),(115,225328059175747842285173432324),(116,945824577541351404649922805790),(117,208915598516284),(118,12819038359),(119,3505286745255513014302),(123,6287846589754574833312758975881220),(125,9372081028507381202968),(129,195724143591527),(132,1139539913106489500),(133,34155032438489284604035076),(136,22971214066320769101824004),(137,53170702047531346281834648604441255940),(141,1324112719359836199),(143,567654465922341199449848743887566182514692),(146,846771849044107412),(147,1157564207287574681),(148,572017632728301606),(150,14462819373070820950046),(151,8892375579808234807432),(153,4612194959274168221737),(154,9372081028507381710934),(156,11544125607),(160,14020939695025891532845),(161,25636626542),(162,11216124833512066236456),(163,1441211808303480877),(168,77380661380295731948413097),(169,9298240007917838860485),(175,6491123774565774360724352868352029),(177,777516413555760094552778883098),(178,1720571878760570927),(179,1612345298024710191),(180,14094708658021329199151),(186,113262516822174),(191,563012082740985903),(192,11806479191216153272361),(198,13577312604387992510505),(211,2080831),(216,14899929289),(228,11437553315291949621270),(231,1711436585461309485),(236,8486258948471169884200),(242,17114734807),(247,1720444883556589615),(248,1720444882952609823),(251,11438098344859400626217),(258,59380205240388),(259,25233924121),(261,129660910084843282132140099),(268,1153042464845824152),(274,4685936919366223913033),(278,13208440770560141221967),(280,1035945572240924774),(284,1035948875004313752),(285,209464213725252),(287,684613671062396996),(289,1153060608935706796),(292,15638184155),(296,4464621033075925188664),(298,1802393),(301,1153043564357468312),(302,229256563843149),(307,8781708644858772078762),(308,14094753694017871347743),(311,157),(317,3615931167705135505446),(319,17181958359),(320,136353804779672),(322,130305551278274),(325,11438017271273236381752),(327,8486484176281428344927),(329,1711494310627426396),(330,139104060408012),(331,13578415989046484197455),(334,633897843780800335416766169237),(335,4464607518428148318263),(336,127558852731075),(337,9445881516151193452734),(338,9372081032898045395036),(339,4612100383681993441312),(344,93700532715274958090469431),(345,1044962121103253699),(347,1035941177416278213),(351,229255087349827),(357,1396255537897996414),(368,9298240003517442941000),(383,229263006474299),(389,208923316428892),(391,117661166936122),(396,37782916783066031587999818),(398,17114832957),(400,2072817),(410,17114587310),(422,1121523315238314120),(426,117657945317430),(434,1071984270166909123),(441,1116976278525124663),(454,1071983718397690025),(459,1695935),(460,128650981490745),(466,2072733),(471,66527366365240),(477,136905304703000),(480,14765596867),(483,11438062281976984690747),(484,132507057873052),(486,139104127639708),(492,1135017067461705849),(493,130307833176236),(500,563009331009085466),(505,68726389317673),(517,210015244443679),(518,1058472919582498986),(525,72544035251177535337889852),(532,10201538617),(535,9445818463005819003055),(539,28991832146),(580,208915598368813),(582,3121463),(585,3547457),(596,28253634642),(597,28723396690),(600,3615931166055868063766),(602,3514715),(611,208915598639163),(612,3186987),(614,3547451),(619,3449143),(622,3383611),(623,3416379),(632,25569280082),(633,27985199186),(637,3800470677031586553897),(638,1396163717200535577),(642,1720444882751512631),(643,210015244632123),(646,1144052859925217338),(647,1135039056016367670),(648,1603350193733214249),(650,11806479219253901189161),(653,3416421),(654,3449189),(659,3481969),(664,563012082405703748),(672,3449191),(673,6369374852115496924540640952549399),(674,11806186455591039664169),(675,136904701452472),(676,11275534393),(677,1720444882952609847),(682,195720318378052),(685,25636626526),(693,1153061708111864030),(702,210015244501051),(709,572011034853433406),(718,11806461204855593074729),(731,1445773686409199671),(733,14093884491596361588791),(735,1085496718383702214),(739,6198790603742216781847),(741,136355146301539),(744,59380205240356),(746,16911933494),(748,15348659413069381173303),(750,1085498367583903945),(758,11437553315291949621286),(760,15705358435),(762,140754603065559),(763,9150639029325103300719),(764,1144052859925217334),(765,126452360855615),(767,1396148323836420134),(771,1148547113099509926),(775,195720318345284),(853,117661166936118),(855,11275280441),(856,1605785),(858,66527030820920),(863,138554169589859),(864,127008492937417),(865,1720444884026351671),(866,3383607),(867,93696436884974090198638617),(872,3481959),(874,128651249926205),(876,195720318345252),(877,139652943569070),(878,72541747854912396427321399),(879,1085496718316355754),(881,1153039716066787487),(884,195719982514212),(888,3383679),(893,17114521750),(894,1153054010657808544),(895,3416445),(896,1409172),(899,210015244378174),(900,16711753897),(905,572023679438274616),(908,140754200436937),(909,572023680512278584),(910,208915598811195),(913,563009333626634322),(916,25233924151),(917,136904701313193),(918,140203907539134),(921,23892639749),(922,16712081639),(923,16712007833),(924,17181909145),(927,572025879535517755),(934,11585127268431583174682),(937,13624737989),(938,4685968424769855873062),(940,1071985917353828522),(941,1396148323836420118),(942,117652643561497),(943,1603350193397932105),(944,140754603065551),(946,572025878461775931),(947,14765613256),(953,27716763730),(957,1135043461243666541),(960,14430027928),(962,572025879401316411),(964,563016481123033144),(965,563016480049299512),(966,563016481123303480),(967,119855290990655),(968,1135035763588440154),(971,572025879535648827),(975,1720444884228071486),(977,2072724),(978,1720444884227678255),(979,121509458256066),(984,14832074842),(985,15503909063),(990,1720444883556851791),(991,11806335074928565813277),(993,1720444882751512638),(997,1720444882751307807),(999,25502392365),(1000,16712081577),(1003,16980517100),(1005,767592345487454656394670039081),(1006,1153054010657964233),(1007,16711622793),(1008,16711999657),(1010,29621892683356498305671193),(1013,11806195463340117188633),(1014,208915598770235),(1025,16712081609),(1029,1071983719337189542),(1037,129758144225455),(1043,1144031966519083129),(1049,9372081032906099441784),(1052,9298212981914779746415),(1054,83571004596282),(1058,138546988941375),(1062,16912449599)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2474658,get4 s2474658 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2474658 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x8601088030079 0x8423d87390192 0x14c13e829c8043 0x7340cf8132807b) (w 0x28a024c6410c5a 0x632026c08f0f7a 0x7543df4053877e 0x113c098801480cf)) (q (w 0x12d42b281bd05e6 0x10dc25584a9099a 0x84c298864c802b 0x9541638301024e) (w 0x1cac324864506b6 0x1ce439b843d0722 0x5c015406b80e6 0x11142fc406b80d6))) (q (q (w 0x1f8401080050fa2 0x2241c480288113 0x18fc03583548053 0x1cd4014800d0052) (w 0x124c3af81128053 0x15942b480d50a3a 0x175426382a707ea 0x18f40d387650e7e)) (q (w 0x1ac309858307e6 0x1174044862906b6 0x1c6431f8441033a 0x1914222850f08fe) (w 0x8e43ae40898052 0x1ac30980890602 0x143c23f87190c7e 0x840148645088a)))) (q (q (q (w 0xa4002864e8053 0x14c03380b68053 0x1bfc2938493039e 0x10ec2a885570ab2) (w 0x16440c281ad0f16 0x14e0e6800f0d0e 0x1a1c2c880dd0c85 0x1952033c095001e)) (q (w 0x1644007868701ba 0x226171866480d7 0x23e1ad80bf023d 0x3c34381a30c85) (w 0x3c21d8686818f 0x3561e1806c8193 0x32207ec2e30ce5 0x31c38d40c9818e))) (q (q (w 0xf7c191800f0d0e 0x8ac36280f6823b 0xa7c128854f051a 0x164432181a30e52) (w 0x1954007868706c6 0x1a0434186850ce6 0xcd42038413081e 0xf7c08e868b067a)) (q (w 0x47619a86da81ef 0x49e00787130d0d 0x76c095c6430346 0xc8c00786870d16) (w 0x52c19e80fc8297 0x1a0207ec00f0d0e 0x544018862f01ae 0x190c07e8665056a))))) (q (q (q (q (w 0x3c343814b08ca 0x167207ec11d03b6 0x10ec2ac8493063a 0x1a140d180530d12) (w 0x186a029c00f0d0e 0x153c36284fd0086 0x19540d186730876 0x18bc044800f0d0e)) (q (w 0x19cc321865500a6 0x1a1c07e81db067a 0x4ac3454053801e 0x3c34381db00a6) (w 0x1e3c09340538646 0x1a2c07ec0c70646 0x15f432a411d867a 0x1a2c064854f0de2))) (q (q (w 0x14c07b8060824f 0x1a22029c0fd0d16 0x190c342805300d6 0x18601a87ec80a7) (w 0x153c36285ff0ca9 0x18bc34081150192 0xcd415a81510062 0x1a1c0d1805308ee)) (q (w 0x1a1c0448643001e 0x14e08e8673001e 0x49a044c3c10035 0x6a029c32300a6) (w 0x23432a40c98566 0x3de00786870346 0xdc37f80eb016d 0x137c0a040eb8aa2)))) (q (q (q (w 0x10ec2a880eb0dfe 0x164432a80f7039a 0x3c34381e70346 0x124c0a3844a81ef) (w 0x15442ac80eb0dfe 0x3dc190868881d7 0xe9434440f78d0a 0x42a07ec0f700d6)) (q (w 0x1d3438380d90162 0x195413581ff03fa 0xf340848295038e 0x124c3cf868301fa) (w 0x1ec426f86f10d8a 0x15442a785590d12 0x79c07b843b00d6 0x3c34385910346))) (q (q (w 0x76c151406b8c86 0x131c3f680eb0f22 0x154437f8655039a 0x11dc02985910876) (w 0x1a24063806b0d16 0x3e190800f0d0e 0x1a2404c84710485 0x3c342865500ce)) (q (w 0x3e035868b00a6 0xb6a029c2b504b5 0x4f40de40678f66 0x78406881fb00da) (w 0x26600e86a680d7 0x72058c00b0cb9 0x31e00280210dba 0xb1416080230471)))))) (q (q (q (q (q (w 0xc04263800a8047 0x7b42ec80230dfe 0x2c0108005003a 0x11fc22088030e6a) (w 0x1b1c246871c8047 0x762075c1330c22 0x741a685b70a2a 0xa43ef8021000a)) (q (w 0x3ac02440f78016 0x2c010801d01ee 0x140d38029036e 0x9d405c806a8093) (w 0x1fb4185854503fe 0x1bfc26f84eb0ae2 0x69c01f84d509ae 0x166c002801d0052))) (q (q (w 0x1ae0058021039a 0xc2c1fa82750225 0x1bfc06380f30fda 0x176434781ff0302) (w 0x734035834d0b6e 0x741dd859b0c6a 0x69c3ef81b70042 0x1ae0058029000a)) (q (w 0x8403581cd0091 0x4cc0ec40498016 0xf1a035c1cd03c2 0x1ac347857109ae) (w 0x7402485470016 0xb2035c021000a 0x118c19182490362 0x151c22181e100d6)))) (q (q (q (w 0x1114002801d0092 0x18d2024c00b0042 0xa2035c3bb0356 0x151c03581d9033e) (w 0x1400e8049033a 0xac2a440498042 0x12402e402b8092 0x1ae02480a080bb)) (q (w 0x2e619383bd0f09 0x3c05c81330c59 0x740f081cd00d6 0x340058021000a) (w 0xae02e802b0092 0x1cc16283010835 0xb3401682e501f6 0x1f840e6870905c2))) (q (q (w 0x1114002801d0056 0x1c24050800b0042 0x3409a402d8056 0x111400287e10e12) (w 0x36015802d0042 0x1f6c0e485c70515 0x44a015c00b0052 0x198c30c875f039a)) (q (w 0x12241ad862d0b1a 0x3c1478327065a 0x15f438383230492 0x146c37f84eb0ae2) (w 0x8c01584d509ae 0x6740db8029034e 0x1f4421f84410e32 0x74006873508fe))))) (q (q (q (q (w 0x160058021000a 0x2e1ad84f10e39 0xeb2006c095001d 0x120401e401d8ece) (w 0x11dc3b04021800a 0x14140402387fe 0x10a41b9864a8053 0xc8c233402b800a)) (q (w 0xf612a8028805b 0x28c1e280a500c9 0x59c3af844f037e 0x157c27083250652) (w 0x12a400a85230a32 0x7341ad84f30ee6 0x197435282b9044e 0x142cf867b0cda))) (q (q (w 0xee01d867c802b 0x1dcc337855f098d 0x12615c835b05c6 0xea02ec1a3075d) (w 0xae402e40498092 0x1aac024865300bb 0x3c01e8301002a 0x30200ac5f5012a)) (q (w 0x17c015803d8726 0xad432685d50f16 0x18e401e86248093 0x2341ad80870fca) (w 0x12415a836f0346 0xf24217404986de 0xd641a880f9066a 0x64a02fc2b508ee)))) (q (q (q (w 0x10ec2a8851b0206 0x54421781bb0766 0x39406283350186 0x11dc1ac83510432) (w 0x17c002802b056a 0x3c15c80490602 0xe400a85f5012a 0xffc23b81db0046)) (q (w 0x1f740a883348093 0xec06b83010c5a 0xad42fa80490c82 0x11dc0ed8039002a) (w 0x17431e403b87fe 0x254007803b0ca6 0xee1ff84770bea 0x135427e803d0c45))) (q (q (w 0xae41ad84f3008e 0xec325867b0cba 0x8c01c8015056a 0x17d404a800f06de) (w 0x140ed83ff08ee 0x10341088266802b 0xcd40ba81710c0e 0x8e04a856b01e2)) (q (w 0x8c4057830100bd 0xec41d982570632 0xae434886931036 0xffc23b85f50cea) (w 0x5c404a800f002a 0x11dc1cb8023000a 0xffc23b802d07fe 0x1a4437e80ae805b))))))) (q (q (q (q (q (q (w 0xcd400180e3000a 0x17d41cb8023005a 0xe00a83ff08ee 0x11a200ac4770071) (w 0xffc23b80150006 0x5615c87228007 0x1a42011c005073d 0x14311402d800a)) (q (w 0xee002867a8073 0x1a9201ec0050cd9 0x1434f4047800a 0x176002864a8093) (w 0x167a02fc0050d31 0x1431b406b800a 0x2560028832810f 0x1dea050c00503ed))) (q (q (w 0x1415240a3800a 0x2be00285ca814b 0x17da022c0050089 0xe6402f4005800a) (w 0x2600481108173 0x3a037c32900dd 0xc2400740c184ca 0x316186800e8187)) (q (w 0x3a063c333001d 0xbe400740e585f6 0x1be079806e801f 0x9ea075c0c3001d) (w 0xec02e80af0572 0x1740cf808681e3 0xed402440f38d5e 0xecc05187d700be)))) (q (q (q (w 0x5600a803a8147 0x4a207bc3ed0259 0x3e60f983f70232 0x155207dc0c10751) (w 0x1e0207ec2c10426 0xb0422d8285041a 0x144014410384aa 0x222028c3170206)) (q (w 0x1e8a028c051062e 0x19fa028c0510322 0x189c327866109fa 0x1d9c00741038ab6) (w 0x82a084c0c7001f 0x3da085c22904b2 0x48401140cd819a 0x65427982b10236))) (q (q (w 0x600080268047 0x9e100814503fd 0x39207bc2350701 0x5a407440df81be) (w 0x2ac06d80ee81d3 0x5541ed83508223 0xc4218842b066a 0x10040018385056a)) (q (w 0x37c1a9403188ee 0x3a206fc0c7056a 0x16fa074c1ed01b2 0x19f208ac3870f66) (w 0x466028847704fe 0x24a08dc33d0d81 0x1bc4026806503aa 0x1f2a08ec43b0a9e))))) (q (q (q (q (w 0x2fc12e811f0176 0x2ee37f848906b6 0x154405d81d10125 0x153c37885570da2) (w 0x5241b440938876 0x1e2a05dc3c50896 0x12c0ea84d102be 0xd6c05f8165011e)) (q (w 0xdc00f8026823f 0x124c08f80d303d6 0x146c37f80bb0ab2 0x5942a8825d06b6) (w 0x153c37885570da2 0xf1406a401f8876 0x34e028865e804f 0x19f206ac0510c71))) (q (q (w 0x144337411f80a2 0x4a602886a8824f 0x1a82095c0510d25 0x144312412d80a2) (w 0x11e02880468267 0x1a6a09ac0510c99 0x1442d1413d80a2 0x51602888448283)) (q (w 0x20e204ac0510129 0x14435f414980a2 0x29602880a48297 0x820a6c05102a5) (w 0x1441ec402180a2 0x54e028884c829f 0x49a028c0510a19 0x1f0c08f415585c6)))) (q (q (q (w 0x38c3964157828a 0x14e15a80530dc6 0x47a071c32f03e1 0x13240b1415985c6) (w 0xc0c182806501ce 0x193c06e866081cf 0x7a06ec6a30b4e 0x195c2c386610832)) (q (w 0x584077401f80a2 0x141c0f081fd0532 0xb340e6857d04d2 0x1a8c06f875280a3) (w 0x1a5430783bd01d6 0x146c378849300a2 0x10ec2a8854f0ab2 0xb041098255018e))) (q (q (w 0x146090801f0186 0x34200fc121003d 0xc14181814700da 0x1fb40f081fd03fe) (w 0x154437f81cd098e 0x1564249854f0de2 0x3fc17781c2818f 0x84c1b5800900f2)) (q (w 0xc0418283030582 0xd6c05d81cd098e 0x137c39980c70d2a 0x15442a7851b0dfe) (w 0x7c02881210876 0x13cc08b81108013 0x4d42a585ed01b2 0x1bc436281ef017e)))))) (q (q (q (q (q (w 0x15442ab854f0da2 0x34c0a082cd0876 0x24095812906b6 0x594288811c8013) (w 0x1b4432b862b04ba 0x1ccc2a786f10aae 0x1d4a00fc5510a36 0x30c16080eb0112)) (q (w 0x1d32028c55b0646 0x191414981cd05da 0x156c028801f0126 0x153c37884df0dfe) (w 0x10ec2a8851b0e66 0x153c36282cb0012 0x49a00fc0090876 0x51406b405185d2))) (q (q (w 0x4ac09480d5026a 0x20f2004c009003e 0x7543c5830104aa 0x24329840b011e) (w 0x146c37f80bb0e66 0xd6c2ab86d10aa2 0x7e21d854f0de2 0x7340f082690025)) (q (w 0xde0f080368027 0x24c00980e3011e 0x1ccc2ac8493003e 0x154428d86ff0176) (w 0xd6c2ab86d102ca 0x4e21d854f0de2 0x1fb43e183c3016d 0xdc37f86f10912)))) (q (q (q (w 0x10ec04685510a9e 0x165432b85fb0cea 0xb2a009c0090026 0xb9c33886270086) (w 0x1b14004867f05c6 0x4e009843b0a9e 0x7e07580c10035 0x141c0ab83230292)) (q (w 0x10ec2a786f10afa 0x2400980d30252 0x4e0ef87ea8013 0x1f7201bc09104a9) (w 0xad40a883350122 0x3b402a404388ee 0x1fb418740558df6 0x1bfc368804300aa))) (q (q (w 0x17c401b85510aae 0x10ec0048003006a 0xb6c02d82b6806f 0x10e23b833d0d62) (w 0x3414582b909e5 0x1b1400480030be2 0x9fc01b85510a9e 0xde21d800908ee)) (q (w 0x14e19e847700a5 0xd401b87890cad 0x18a01bc0090006 0x1560ca819700f6) (w 0x940a8812f0109 0x6cc23b82b50726 0xb8c021811e804b 0xdc0048025024e))))) (q (q (q (q (w 0x16e173811e804b 0x14c0a740638266 0xdc004802500c6 0x47c00b8042804b) (w 0x3409a84fb0572 0xc09e836301a6 0x4ac01280d50012 0x14c02d4025806e)) (q (w 0x4cc00480510266 0x1922012c037004a 0xde32d803f00b2 0x1bfc18583010111) (w 0xb0201fc43b0aa2 0x1c7432b823f0426 0xc0412a8037077a 0x153c37f86c50616))) (q (q (w 0x94004843b0aa2 0x2419e81b0804b 0xb6c10687a6806f 0xdc19e86b104aa) (w 0x5c0aa40378012 0x5e0128037023e 0x153c362875b0269 0x2437d8077040e)) (q (w 0x9400b813301a6 0x9400b813300b6 0x5e1c280c88013 0x9bc1e44025856a) (w 0xad400b8008806f 0xe34119801a802f 0x5c01f40438812 0xe1c02786de807f)))) (q (q (q (w 0x6c40583650182 0x3ec00d405187fa 0x4e4003405387fa 0xb241428759041a) (w 0xf241e58075018a 0x40a003c3fd00a6 0x30c00f82550646 0x1bc4004800d00a2)) (q (w 0x7e21d854f0d8a 0x3742ad8323001d 0x1bc41858301001a 0x10ec2a8854f0dfe) (w 0x202a007c03f003e 0xff41d5801b009e 0x7e01b8009022a 0x1f0c32980e90c81))) (q (q (w 0x241b786f10d8a 0x153c20c83a1034e 0xc007801f0876 0x7c001803f104e) (w 0xb1401082c0801f 0x1bfc185830104aa 0x3c01f843b0aa2 0xc040a682c0803f)) (q (w 0x10ec2a886ff0616 0x24204800f007e 0x30c12a400f803e 0x1e3418080fc803f) (w 0x1bfc22586d50a36 0x3c01a843b0aa2 0x9541748132801f 0x3c093800f0186)))))))) (q (q (q (q (q (q (w 0x8403381568043 0x1bc42be83230012 0x4a400b843b0a9e 0x47a00bc00f01a6) (w 0xf7c08680f705a2 0x152c36185ed0392 0x4a40698009026a 0x10ec2a786c50de2)) (q (w 0xcc2a14021801e 0x640808137027e 0x36c08081c48033 0x132c00c802305e2) (w 0x12c05584b3097e 0x36438383df013a 0x152c36185ed0392 0x1e9409a81450b76))) (q (q (w 0x153c26f86f10d8a 0x504004843b0aa2 0x4b4010812901a6 0x47a00bc00f002e) (w 0x100400682b90bba 0x66001814b0d6a 0x6409382e30231 0x660078009002e)) (q (w 0x86004811b002d 0x2040e580010401 0x1d6c2ce81850106 0xb9c02180d502a6) (w 0x156424986c50282 0x52c1af854f00f2 0x8408f82b909e6 0x34c0048135001a)))) (q (q (q (w 0x64096843b0aa2 0x19a000c017001e 0x2400b8019867a 0x3c000812702b2) (w 0x260d181348003 0x84c0e3823b089d 0xb1416381250602 0xd405c80730e02)) (q (w 0x492004c0010012 0xb14163801b0196 0x1cc004800f8e02 0x2435780008013) (w 0x422000c0010056 0x4023400981be 0x86000806a802f 0x26405180050f2d))) (q (q (w 0x952002c001002e 0x1cc00740238602 0x260618008801f 0xa606180890052) (w 0x40588005001e 0x137c15f80e68067 0x50c3aa856f022e 0x62c21683df014a)) (q (w 0xad41c980410276 0x26405881e1039a 0x4010801700ba 0xaec26b8054806b) (w 0x1141128571057a 0x2c40f0835b0ab6 0x84016805d0132 0x3d415340378002))))) (q (q (q (q (w 0xcac0568027060a 0x3e401b802f065a 0x1740158035007a 0xb41ad826f0792) (w 0xe8404c81e1039a 0x2c4002800f0072 0x401080170066 0x13ac05e874c8067)) (q (w 0x135426b83f509be 0x17407980a100d2 0x21c03881e1039a 0x22c00b8001005a) (w 0x401980b10132 0x36c08580e6806b 0x1ba400981050226 0x15dc28e84df0926))) (q (q (w 0x1342b8856f0aea 0xb04032807d0426 0xd6c18083050606 0x1c41f981e1039a) (w 0x4e01080170356 0x7f41b4812306e9 0x150424980270446 0x3d416d80ad0a3a)) (q (w 0xc8c19685650ad2 0x1d9426382a707ea 0xd6c0048013014a 0xe8405881e1039a) (w 0xe40d5809900e2 0x1400080170042 0xb401980870162 0xa2002c001006a)))) (q (q (q (w 0x8b40564009806a 0xc142a0806f00da 0x1d942b885770786 0x2419387c30f0a) (w 0xd401c80050076 0xcc04383f300e2 0xd6c04c80b103c2 0x400b8021005a)) (q (w 0x113a004c1e5000b 0x2c42af81cd0046 0x17c1b180a30ee6 0xec15c802d0006) (w 0x5c002800d0012 0x12c405840138002 0xe402e802b00fe 0xc02f83630026))) (q (q (w 0x2401d82b9005a 0x160008005001a 0x6c18082a10029 0x3c12a80a3015e) (w 0x5c0028387003e 0xbfc2ec40098002 0x4e00b81e104aa 0x15bc1e284df01cd)) (q (w 0x1e141ae835f06c2 0xc9c2c585050eca 0x17407980130076 0x26405881cd03c2) (w 0x5c010801f0012 0xc5400840138002 0xcf412a86b105b6 0x26c10a80ce8023)))))) (q (q (q (q (w 0x81408384e10aca 0xae408785d10952 0x3cc008803b01e2 0x1740ee8009010e) (w 0x2c40e68031007a 0x2bc051800d000a 0x5c01080130006 0xe1c02b40098002)) (q (w 0x940034011800a 0x1bfc2b880610f86 0xec27e84d509ae 0x140f0805d0022) (w 0x2c404c80090072 0x72003c001002e 0xecc1fe83010262 0x1fb403084c7037a))) (q (q (w 0x942ec86ff09be 0x1740f081cd000a 0x2da008c001002e 0x1d343e183c3016a) (w 0x15c43f687cf098e 0x135426b86ff09be 0x174008803b09fa 0x21c0e681e10356)) (q (w 0x2401c80b1000e 0x400b80210132 0x1bec0768096800f 0x2c40ee80e10076) (w 0x3400480390056 0xc05780050802 0xe000805d000e 0x1600180010091)))) (q (q (q (w 0xa5c0de80ff0165 0x150429384dd0db2 0x159c2af817f0a3a 0x7741f4800b0aca) (w 0xb4058871d039a 0x25400683bd00ba 0x400b80050042 0xef400b40038006)) (q (w 0x30c0724007800a 0x1e141f48323013e 0x402e80b1000e 0x260008099002e) (w 0x29c05480cd005d 0x843cb83e90f0a 0x1c02e8017000a 0x405880090132))) (q (q (w 0x13f400c803a800f 0xe438e856509ae 0xc003805d001e 0x2c400280170002) (w 0x145402e40098002 0x21c38e85690926 0x400280b10012 0x340034009802e)) (q (w 0x5c38e80b08017 0xae427880050002 0x6400140058076 0x2c0578005000e) (w 0x90002 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H4 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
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
  intro h32 h44 h50 h52 h58 h59 h61 h64 h89 h90 h96 h106 h112 h114 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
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
  have u25 := (R u89 Z1216 89)
  have u26 := (R u90 Z1269 90)
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u91 := (R u121 (R u90 (R u89 Z1246 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1249 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1251 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1252 89) 90) 121)
  have good : Claims4 f s2474658 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R u32 Z1612 32) u64 64),Z2837,Z4007⟩,⟨Z490,(R u70 Z1947 70),(R Z3312 u96 96),Z4134⟩,⟨(R u1 Z804 1),Z2329,Z3689,(R u1 Z804 1)⟩,⟨(R u32 Z1174 32),(R (R Z2646 u113 113) u123 123),Z3906,(R u32 Z1174 32)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1742 u114 114),(R (R Z2884 u52 52) u64 64),Z4028⟩,⟨Z583,(R u71 Z1999 71),Z3380,Z4163⟩,⟨Z951,(R u106 Z2374 106),Z3784,Z951⟩,⟨(R u32 Z1381 32),Z2700,Z3934,(R u32 Z1381 32)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1799,(R (R (R Z3101 u108 108) u122 122) u123 123),(R Z4067 u91 91)⟩,⟨(R u70 Z667 70),(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z3508,(R u70 Z667 70)⟩,⟨(R u6 Z1067 6),(R u112 Z2416 112),Z3833,(R u6 Z1067 6)⟩,⟨(R Z1452 u61 61),Z2768,Z3959,(R Z1452 u61 61)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1886,(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z4089 u93 93)⟩,⟨(R u71 Z717 71),(R (R Z2221 u108 108) u123 123),Z3593,(R u71 Z717 71)⟩,⟨(R u7 Z1120 7),(R u57 (R u50 Z2497 50) 57),Z3874,(R u7 Z1120 7)⟩,⟨(R u32 Z1538 32),Z2807,Z3980,(R u32 Z1538 32)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u1 Z1655 1),Z2843,Z4011⟩,⟨(R (R Z526 u73 73) u91 91),Z1952,Z3321,Z4138⟩,⟨(R Z866 u26 26),(R u112 (R u106 Z2356 106) 112),Z3719,(R Z866 u26 26)⟩,⟨Z1196,Z2681,(R Z3912 u93 93),Z1196⟩⟩,⟨⟨Z189,Z1758,Z2902,(R Z4033 u91 91)⟩,⟨Z599,(R u71 Z2004 71),Z3386,Z4167⟩,⟨(R Z977 u52 52),Z2395,Z3792,(R Z977 u52 52)⟩,⟨Z1385,(R (R Z2747 u113 113) u125 125),Z3938,Z1385⟩⟩,⟨⟨(R u7 Z296 7),Z1828,(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z4073 u91 91)⟩,⟨(R u70 Z676 70),(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3517,(R u70 Z676 70)⟩,⟨(R u6 Z1074 6),(R u112 Z2464 112),Z3840,(R u6 Z1074 6)⟩,⟨(R u32 Z1483 32),Z2782,Z3967,(R u32 Z1483 32)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z1901 u69 69),(R (R Z3259 u123 123) u125 125),Z4108⟩,⟨(R u71 Z726 71),(R u44 Z2243 44),Z3615,(R u71 Z726 71)⟩,⟨(R u7 Z1130 7),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3879,(R u7 Z1130 7)⟩,⟨(R u32 Z1543 32),Z2813,(R Z3986 u91 91),(R u32 Z1543 32)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u65 Z1679 65),Z2849,Z4015⟩,⟨Z548,(R u7 Z1968 7),Z3335,Z4155⟩,⟨Z903,(R u106 Z2361 106),Z3746,Z903⟩,⟨(R u90 (R u89 Z1301 89) 90),Z2691,Z3921,(R u90 (R u89 Z1301 89) 90)⟩⟩,⟨⟨(R u6 Z257 6),Z1774,Z2910,Z4042⟩,⟨(R u6 Z635 6),(R u112 Z2042 112),Z3441,(R u6 Z635 6)⟩,⟨Z1004,(R Z2404 u48 48),Z3824,Z1004⟩,⟨Z1395,(R (R Z2752 u113 113) u125 125),Z3945,Z1395⟩⟩,⟨⟨(R u71 Z308 71),(R Z1847 u108 108),Z3199,(R Z4078 u93 93)⟩,⟨(R u7 Z691 7),(R u44 Z2177 44),Z3550,(R u7 Z691 7)⟩,⟨(R u70 Z1091 70),(R u112 (R Z2482 u108 108) 112),Z3859,(R u70 Z1091 70)⟩,⟨Z1491,Z2793,Z3972,Z1491⟩⟩,⟨⟨Z421,(R u6 Z1923 6),(R u112 Z3293 112),Z4112⟩,⟨(R u71 Z732 71),Z2289,Z3620,(R u71 Z732 71)⟩,⟨(R u71 Z1150 71),(R (R Z2615 u52 52) u59 59),Z3883,(R u71 Z1150 71)⟩,⟨Z1550,Z2818,Z3992,Z1550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1715 u42 42),Z2859,Z4022⟩,⟨(R Z575 u108 108),(R u7 Z1978 7),Z3373,Z4159⟩,⟨Z916,(R u112 (R u106 Z2368 106) 112),Z3775,Z916⟩,⟨(R (R Z1346 u25 25) u59 59),(R Z2695 u114 114),Z3929,(R (R Z1346 u25 25) u59 59)⟩⟩,⟨⟨(R u70 Z273 70),Z1789,Z3052,Z4046⟩,⟨(R u6 Z648 6),(R u57 Z2076 57),Z3471,(R u6 Z648 6)⟩,⟨(R (R (R Z1051 u69 69) u81 81) u93 93),(R u112 Z2412 112),Z3828,(R (R (R Z1051 u69 69) u81 81) u93 93)⟩,⟨Z1421,(R u50 Z2758 50),(R Z3951 u93 93),Z1421⟩⟩,⟨⟨(R u71 Z312 71),Z1863,(R (R Z3207 u122 122) u125 125),(R Z4085 u93 93)⟩,⟨(R u7 Z704 7),Z2214,Z3577,(R u7 Z704 7)⟩,⟨(R u70 Z1103 70),(R u112 (R Z2487 u108 108) 112),Z3864,(R u70 Z1103 70)⟩,⟨(R u90 Z1526 90),(R Z2802 u114 114),Z3976,(R u90 Z1526 90)⟩⟩,⟨⟨Z477,(R u70 Z1940 70),Z3301,Z4128⟩,⟨(R u112 Z778 112),(R (R Z2323 u105 105) u125 125),Z3645,(R u112 Z778 112)⟩,⟨(R u71 Z1156 71),(R (R Z2642 u113 113) u123 123),Z3896,(R u71 Z1156 71)⟩,⟨(R (R Z1584 u93 93) u96 96),Z2829,Z4003,(R (R Z1584 u93 93) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R u32 Z1613 32) u64 64),Z2839,Z4008⟩,⟨Z493,(R u70 Z1949 70),Z3317,Z4135⟩,⟨Z845,Z2337,Z3690,Z845⟩,⟨(R u32 Z1178 32),Z2678,(R Z3909 u91 91),(R u32 Z1178 32)⟩⟩,⟨⟨Z161,Z1746,(R (R Z2885 u52 52) u64 64),Z4029⟩,⟨Z587,(R u71 Z2000 71),Z3382,Z4164⟩,⟨Z952,Z2382,Z3786,Z952⟩,⟨(R u32 Z1382 32),Z2712,Z3935,(R u32 Z1382 32)⟩⟩,⟨⟨(R u7 Z285 7),Z1800,(R (R (R Z3102 u108 108) u122 122) u123 123),(R Z4068 u91 91)⟩,⟨(R u70 Z670 70),(R (R u106 (R Z2165 u105 105) 106) u108 108),Z3509,(R u70 Z670 70)⟩,⟨(R u6 Z1069 6),(R u112 Z2418 112),Z3835,(R u6 Z1069 6)⟩,⟨(R (R Z1453 u25 25) u61 61),(R u50 Z2770 50),Z3960,(R (R Z1453 u25 25) u61 61)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1892,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4103⟩,⟨(R u71 Z720 71),(R u44 Z2231 44),Z3596,(R u71 Z720 71)⟩,⟨(R u7 Z1124 7),(R u57 Z2499 57),Z3875,(R u7 Z1124 7)⟩,⟨(R u32 Z1539 32),Z2808,Z3981,(R u32 Z1539 32)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1661,Z2844,Z4012⟩,⟨Z527,(R u7 Z1962 7),Z3328,Z4139⟩,⟨(R u90 Z882 90),(R u112 Z2358 112),Z3733,(R u90 Z882 90)⟩,⟨Z1202,Z2682,Z3916,Z1202⟩⟩,⟨⟨Z190,Z1760,Z2906,(R Z4034 u93 93)⟩,⟨(R Z601 u5 5),Z2011,Z3388,(R Z601 u5 5)⟩,⟨Z993,Z2396,Z3803,Z993⟩,⟨(R u32 Z1392 32),(R (R Z2748 u113 113) u125 125),Z3942,(R u32 Z1392 32)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1831,(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z4074 u91 91)⟩,⟨(R u70 Z679 70),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3524,(R u70 Z679 70)⟩,⟨(R u6 Z1077 6),(R u112 Z2465 112),Z3841,(R u6 Z1077 6)⟩,⟨(R u32 Z1484 32),Z2783,Z3968,(R u32 Z1484 32)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1905,(R (R Z3260 u123 123) u125 125),Z4109⟩,⟨(R u71 Z727 71),Z2276,Z3616,(R u71 Z727 71)⟩,⟨(R u71 Z1139 71),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3880,(R u71 Z1139 71)⟩,⟨(R u32 Z1544 32),Z2814,(R Z3987 u93 93),(R u32 Z1544 32)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1693,Z2850,(R Z4017 u91 91)⟩,⟨Z556,(R u7 Z1971 7),Z3339,Z4156⟩,⟨Z905,(R u106 Z2362 106),Z3756,Z905⟩,⟨(R (R u90 Z1321 90) u122 122),Z2692,Z3922,(R (R u90 Z1321 90) u122 122)⟩⟩,⟨⟨(R u6 Z261 6),Z1775,Z2911,Z4043⟩,⟨(R u6 Z641 6),(R u112 Z2048 112),Z3446,(R u6 Z641 6)⟩,⟨Z1013,(R u112 Z2409 112),Z3825,Z1013⟩,⟨(R u90 Z1415 90),Z2753,Z3946,(R u90 Z1415 90)⟩⟩,⟨⟨(R u71 Z309 71),(R Z1850 u108 108),Z3200,(R Z4080 u93 93)⟩,⟨(R u7 Z694 7),(R u44 Z2179 44),Z3572,(R u7 Z694 7)⟩,⟨(R u70 Z1093 70),(R u112 (R Z2483 u108 108) 112),Z3860,(R u70 Z1093 70)⟩,⟨(R u32 Z1496 32),Z2794,Z3973,(R u32 Z1496 32)⟩⟩,⟨⟨(R u106 (R u90 Z463 90) 106),(R u6 Z1924 6),Z3295,Z4123⟩,⟨(R u32 Z745 32),(R Z2297 u61 61),Z3629,(R u32 Z745 32)⟩,⟨(R u71 Z1152 71),(R (R Z2616 u52 52) u59 59),Z3884,(R u71 Z1152 71)⟩,⟨Z1552,Z2821,Z3995,Z1552⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u106 Z1721 106),(R (R Z2880 u52 52) u64 64),Z4023⟩,⟨(R Z577 u108 108),(R u71 Z1991 71),Z3375,Z4160⟩,⟨Z921,(R u112 Z2369 112),Z3776,Z921⟩,⟨(R Z1347 u59 59),(R Z2696 u114 114),Z3931,(R Z1347 u59 59)⟩⟩,⟨⟨(R u70 Z277 70),Z1794,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4047⟩,⟨(R u6 Z653 6),(R u57 Z2081 57),Z3472,(R u6 Z653 6)⟩,⟨Z1057,(R u112 Z2413 112),Z3829,Z1057⟩,⟨(R (R Z1426 u91 91) u96 96),(R u50 Z2760 50),(R Z3952 u93 93),(R (R Z1426 u91 91) u96 96)⟩⟩,⟨⟨(R u71 Z313 71),Z1866,(R (R Z3209 u122 122) u125 125),(R Z4086 u93 93)⟩,⟨(R u7 Z706 7),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3579,(R u7 Z706 7)⟩,⟨Z1110,(R u57 (R u50 Z2490 50) 57),Z3866,Z1110⟩,⟨Z1534,(R Z2804 u114 114),Z3977,Z1534⟩⟩,⟨⟨Z480,(R u70 Z1941 70),(R u112 Z3302 112),Z4129⟩,⟨(R Z786 u96 96),(R (R Z2325 u105 105) u125 125),Z3661,(R Z786 u96 96)⟩,⟨Z1163,(R Z2643 u113 113),Z3902,Z1163⟩,⟨(R u32 Z1601 32),Z2832,Z4004,(R u32 Z1601 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R u1 Z1644 1),Z2840,Z4009⟩,⟨Z507,(R u70 Z1950 70),Z3319,Z4136⟩,⟨(R u50 Z849 50),Z2339,Z3696,(R u50 Z849 50)⟩,⟨(R u32 Z1181 32),Z2679,(R Z3910 u91 91),(R u32 Z1181 32)⟩⟩,⟨⟨Z187,Z1752,Z2896,Z4030⟩,⟨Z590,(R u71 Z2002 71),Z3384,Z4165⟩,⟨(R Z975 u52 52),Z2393,Z3787,(R Z975 u52 52)⟩,⟨Z1383,(R Z2721 u61 61),Z3936,Z1383⟩⟩,⟨⟨(R u7 Z286 7),(R u44 Z1804 44),Z3158,(R Z4071 u91 91)⟩,⟨(R u70 Z673 70),(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z3510,(R u70 Z673 70)⟩,⟨(R u6 Z1071 6),Z2434,Z3837,(R u6 Z1071 6)⟩,⟨(R (R Z1454 u25 25) u61 61),(R u50 Z2771 50),Z3961,(R (R Z1454 u25 25) u61 61)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1895,Z3247,Z4104⟩,⟨(R u71 Z721 71),(R u44 Z2232 44),Z3613,(R u71 Z721 71)⟩,⟨(R u7 Z1127 7),(R u57 Z2502 57),Z3876,(R u7 Z1127 7)⟩,⟨(R u32 Z1540 32),Z2811,Z3982,(R u32 Z1540 32)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u65 Z1670 65),Z2845,Z4013⟩,⟨Z532,(R u7 Z1965 7),Z3331,Z4153⟩,⟨Z898,(R u112 Z2359 112),Z3735,Z898⟩,⟨(R Z1213 u96 96),Z2683,Z3919,(R Z1213 u96 96)⟩⟩,⟨⟨(R u6 Z255 6),Z1763,Z2908,Z4038⟩,⟨(R Z602 u5 5),Z2023,Z3390,(R Z602 u5 5)⟩,⟨Z998,Z2398,Z3806,Z998⟩,⟨(R u32 Z1393 32),(R Z2750 u125 125),Z3943,(R u32 Z1393 32)⟩⟩,⟨⟨(R u71 Z301 71),Z1837,(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z4075 u91 91)⟩,⟨Z686,Z2170,Z3531,Z686⟩,⟨Z1079,(R u112 Z2469 112),Z3854,Z1079⟩,⟨(R u32 Z1485 32),Z2787,Z3969,(R u32 Z1485 32)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u6 Z1918 6),(R Z3262 u123 123),Z4110⟩,⟨(R u71 Z729 71),Z2280,Z3617,(R u71 Z729 71)⟩,⟨(R u71 Z1144 71),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3881,(R u71 Z1144 71)⟩,⟨Z1547,Z2815,(R Z3988 u93 93),Z1547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u50 Z1696 50),Z2855,(R Z4018 u93 93)⟩,⟨Z564,(R u7 Z1973 7),Z3341,Z4157⟩,⟨Z907,(R u112 (R u106 Z2366 106) 112),Z3757,Z907⟩,⟨(R (R Z1344 u25 25) u59 59),Z2693,Z3927,(R (R Z1344 u25 25) u59 59)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1780,(R u57 Z2926 57),Z4044⟩,⟨(R u6 Z642 6),(R u112 Z2054 112),Z3467,(R u6 Z642 6)⟩,⟨(R Z1025 u5 5),(R u112 Z2410 112),Z3826,(R Z1025 u5 5)⟩,⟨(R u90 Z1416 90),(R u50 Z2754 50),(R Z3949 u91 91),(R u90 Z1416 90)⟩⟩,⟨⟨(R u71 Z310 71),(R Z1851 u108 108),(R (R Z3205 u122 122) u125 125),(R Z4081 u93 93)⟩,⟨(R u7 Z695 7),Z2181,Z3574,(R u7 Z695 7)⟩,⟨(R u70 Z1099 70),(R u112 (R Z2484 u108 108) 112),Z3861,(R u70 Z1099 70)⟩,⟨(R u32 Z1497 32),(R Z2800 u114 114),Z3974,(R u32 Z1497 32)⟩⟩,⟨⟨(R u106 (R u90 Z466 90) 106),(R u6 Z1925 6),(R u112 Z3296 112),Z4126⟩,⟨(R u32 Z751 32),(R Z2301 u61 61),Z3633,(R u32 Z751 32)⟩,⟨(R u71 Z1153 71),(R (R Z2618 u52 52) u59 59),Z3885,(R u71 Z1153 71)⟩,⟨Z1553,Z2823,Z3996,Z1553⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u106 Z1724 106),(R (R Z2881 u52 52) u64 64),Z4026⟩,⟨(R Z579 u108 108),(R u71 Z1993 71),Z3376,Z4161⟩,⟨(R (R Z945 u81 81) u91 91),(R u112 Z2371 112),Z3778,(R (R Z945 u81 81) u91 91)⟩,⟨Z1375,(R Z2697 u114 114),Z3932,Z1375⟩⟩,⟨⟨(R u70 Z278 70),Z1795,Z3096,(R (R Z4063 u91 91) u93 93)⟩,⟨(R u70 Z661 70),(R u57 Z2083 57),Z3495,(R u70 Z661 70)⟩,⟨(R u6 Z1060 6),(R u112 Z2414 112),Z3830,(R u6 Z1060 6)⟩,⟨(R (R Z1450 u25 25) u61 61),(R u50 Z2764 50),Z3955,(R (R Z1450 u25 25) u61 61)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z1874 u5 5),Z3211,(R Z4087 u93 93)⟩,⟨Z709,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3589,Z709⟩,⟨(R u7 Z1116 7),(R u57 (R u50 Z2493 50) 57),Z3868,(R u7 Z1116 7)⟩,⟨(R u32 Z1535 32),(R Z2805 u114 114),Z3978,(R u32 Z1535 32)⟩⟩,⟨⟨Z481,(R u70 Z1944 70),(R u112 Z3304 112),Z4130⟩,⟨(R u1 Z795 1),(R (R Z2327 u105 105) u125 125),Z3668,(R u1 Z795 1)⟩,⟨(R u32 Z1168 32),(R (R Z2644 u113 113) u123 123),Z3904,(R u32 Z1168 32)⟩,⟨(R (R u32 Z1609 32) u64 64),Z2833,Z4005,(R (R u32 Z1609 32) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R u1 Z1647 1),Z2841,Z4010⟩,⟨(R (R Z521 u73 73) u91 91),(R u70 Z1951 70),Z3320,Z4137⟩,⟨(R u50 Z858 50),(R (R Z2351 u42 42) u48 48),Z3716,(R u50 Z858 50)⟩,⟨Z1186,Z2680,(R Z3911 u93 93),Z1186⟩⟩,⟨⟨Z188,Z1754,Z2897,Z4031⟩,⟨Z596,(R u71 Z2003 71),Z3385,Z4166⟩,⟨(R Z976 u52 52),Z2394,Z3789,(R Z976 u52 52)⟩,⟨Z1384,(R Z2725 u61 61),Z3937,Z1384⟩⟩,⟨⟨(R u7 Z287 7),(R u44 Z1810 44),Z3178,(R Z4072 u91 91)⟩,⟨(R u70 Z674 70),(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z3512,(R u70 Z674 70)⟩,⟨(R u6 Z1073 6),(R u112 Z2463 112),Z3839,(R u6 Z1073 6)⟩,⟨Z1481,Z2781,Z3962,Z1481⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z1900 u69 69),(R (R Z3258 u123 123) u125 125),Z4107⟩,⟨(R u71 Z723 71),(R u44 Z2233 44),Z3614,(R u71 Z723 71)⟩,⟨(R u7 Z1129 7),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3877,(R u7 Z1129 7)⟩,⟨(R u32 Z1541 32),Z2812,(R Z3985 u91 91),(R u32 Z1541 32)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u65 Z1673 65),Z2847,Z4014⟩,⟨(R u44 Z534 44),(R u7 Z1967 7),Z3333,Z4154⟩,⟨Z900,(R u106 Z2360 106),Z3739,Z900⟩,⟨(R u90 (R u89 Z1298 89) 90),Z2690,Z3920,(R u90 (R u89 Z1298 89) 90)⟩⟩,⟨⟨(R u6 Z256 6),Z1768,Z2909,Z4039⟩,⟨(R (R (R Z627 u69 69) u73 73) u93 93),(R Z2033 u48 48),Z3433,(R (R (R Z627 u69 69) u73 73) u93 93)⟩,⟨Z1003,Z2401,Z3823,Z1003⟩,⟨(R u32 Z1394 32),(R (R Z2751 u113 113) u125 125),Z3944,(R u32 Z1394 32)⟩⟩,⟨⟨(R u71 Z303 71),(R Z1846 u108 108),(R (R Z3183 u58 58) u61 61),(R Z4076 u91 91)⟩,⟨(R u7 Z688 7),(R u44 Z2175 44),Z3546,(R u7 Z688 7)⟩,⟨(R u70 Z1086 70),(R u112 Z2477 112),Z3858,(R u70 Z1086 70)⟩,⟨Z1490,Z2788,Z3971,Z1490⟩⟩,⟨⟨(R u1 Z379 1),(R u6 Z1920 6),Z3291,Z4111⟩,⟨(R u71 Z730 71),Z2283,Z3619,(R u71 Z730 71)⟩,⟨(R u71 Z1148 71),Z2594,Z3882,(R u71 Z1148 71)⟩,⟨Z1549,Z2817,Z3991,Z1549⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u50 Z1705 50),Z2857,Z4020⟩,⟨Z565,(R u7 Z1976 7),Z3372,Z4158⟩,⟨Z913,(R u112 (R u106 Z2367 106) 112),Z3763,Z913⟩,⟨(R (R Z1345 u25 25) u59 59),(R Z2694 u114 114),Z3928,(R (R Z1345 u25 25) u59 59)⟩⟩,⟨⟨(R u70 Z272 70),Z1786,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61),Z4045⟩,⟨(R u6 Z647 6),Z2060,Z3470,(R u6 Z647 6)⟩,⟨(R Z1027 u5 5),(R u112 Z2411 112),Z3827,(R Z1027 u5 5)⟩,⟨(R u90 Z1417 90),Z2755,(R Z3950 u91 91),(R u90 Z1417 90)⟩⟩,⟨⟨(R u71 Z311 71),Z1852,(R (R Z3206 u122 122) u125 125),(R Z4084 u93 93)⟩,⟨(R u7 Z697 7),(R Z2196 u59 59),Z3575,(R u7 Z697 7)⟩,⟨(R u70 Z1102 70),(R u112 (R Z2486 u108 108) 112),Z3862,(R u70 Z1102 70)⟩,⟨(R u90 Z1525 90),(R Z2801 u114 114),Z3975,(R u90 Z1525 90)⟩⟩,⟨⟨Z474,(R u70 Z1938 70),(R u112 Z3298 112),Z4127⟩,⟨(R Z761 u48 48),(R Z2302 u61 61),Z3644,(R Z761 u48 48)⟩,⟨(R u71 Z1155 71),(R (R Z2641 u113 113) u123 123),Z3886,(R u71 Z1155 71)⟩,⟨(R (R (R Z1581 u91 91) u93 93) u96 96),Z2824,Z3998,(R (R (R Z1581 u91 91) u93 93) u96 96)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u106 Z1730 106),(R Z2882 u52 52),Z4027⟩,⟨Z580,(R u71 Z1997 71),Z3378,Z4162⟩,⟨(R (R Z950 u81 81) u91 91),(R u106 Z2372 106),Z3780,(R (R Z950 u81 81) u91 91)⟩,⟨(R u32 Z1380 32),(R Z2699 u114 114),Z3933,(R u32 Z1380 32)⟩⟩,⟨⟨(R u70 Z279 70),Z1798,(R (R (R Z3099 u108 108) u122 122) u123 123),(R Z4065 u91 91)⟩,⟨(R u70 Z664 70),(R u106 Z2161 106),Z3505,(R u70 Z664 70)⟩,⟨(R u6 Z1065 6),(R u112 Z2415 112),Z3832,(R u6 Z1065 6)⟩,⟨(R (R Z1451 u25 25) u61 61),Z2767,Z3956,(R (R Z1451 u25 25) u61 61)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z1875 u5 5),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z4088 u93 93)⟩,⟨(R u71 Z714 71),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3591,(R u71 Z714 71)⟩,⟨(R u7 Z1118 7),(R u57 (R u50 Z2496 50) 57),Z3873,(R u7 Z1118 7)⟩,⟨(R u32 Z1537 32),Z2806,Z3979,(R u32 Z1537 32)⟩⟩,⟨⟨Z484,(R u70 Z1946 70),(R u112 Z3307 112),Z4131⟩,⟨(R u1 Z798 1),(R (R Z2328 u105 105) u125 125),Z3670,(R u1 Z798 1)⟩,⟨(R u32 Z1172 32),(R Z2645 u123 123),Z3905,(R u32 Z1172 32)⟩,⟨(R (R u32 Z1610 32) u64 64),Z2834,Z4006,(R (R u32 Z1610 32) u64 64)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
