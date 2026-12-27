import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2108301 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 100066832859176) (lf 286739) (lf 286739)) (lf 1433647) (lf 14698586323) (lf 15906611389)) (node (node (lf 46732801187861) (lf 136354072559706) (lf 46732801187861) (lf 46732801187861)) (lf 101717107974313) (lf 6241869901) (lf 3326231)) (node (lf 4093878293) (lf 860289795624386718) (lf 1612349146650951718) (lf 3490133)) (node (lf 56628540153895) (lf 128107132035269) (lf 140203907735787) (lf 14227767301))) (node (node (node (lf 92369178460297) (lf 119858847760436) (lf 92369178460297) (lf 92369178460297)) (lf 16040583343) (lf 972894631594852500) (lf 140754603065534)) (node (lf 30238650327059) (lf 105016045559963) (lf 6376087639) (lf 3408169)) (node (lf 2214846487) (lf 1859781) (lf 136904835915977) (lf 3490145)) (node (lf 26940786663461) (lf 1053962173398221003) (lf 9372026984762366017710) (lf 14630469639))) (node (node (node (lf 385041) (lf 109963645616186) (lf 385041) (lf 385041)) (lf 1482805) (lf 119311441764553) (lf 3350935)) (node (lf 1253401) (lf 4094124061) (lf 140202699612367) (lf 3473719)) (node (lf 8191210140627843104918) (lf 116561924391109) (lf 131407546245291) (lf 3309933)) (node (lf 8560118009301034123428) (lf 15906611405) (lf 9445818464106941382832) (lf 13422362641))) (node (node (node (lf 401425) (lf 117661971955796) (lf 401425) (lf 401425)) (lf 1499191) (lf 12765570287955624935450) (lf 3326221)) (node (lf 7969714099905612644488) (lf 4228341791) (lf 1585318752055590944) (lf 3227975)) (node (lf 3020202019) (lf 15503909063) (lf 15906726093) (lf 3187075)) (node (lf 4094042157) (lf 14966972615) (lf 136904835801273) (lf 17046683665)))) (node (node (node (node (lf 303109) (lf 117659019165736) (lf 303109) (lf 303109)) (lf 4228243495) (lf 1794259) (lf 15839494332)) (node (node (lf 117108525703317) (lf 136354877866086) (lf 117108525703317) (lf 117108525703317)) (lf 136901614297257) (lf 6241820749) (lf 3490073)) (node (lf 10805813403) (lf 4228358193) (lf 131407277777095) (lf 3424599)) (node (lf 56628540203047) (lf 8560226109437932765320) (lf 132507192058063) (lf 1966085))) (node (node (node (lf 368657) (lf 136351522422836) (lf 368657) (lf 368657)) (lf 3288703017) (lf 52232641372183) (lf 17249067249)) (node (lf 84022336846697872777953286) (lf 105015911276715) (lf 6376054863) (lf 3178801)) (node (lf 6375596055) (lf 1728715) (lf 136905372803241) (lf 3424613)) (node (lf 1333091880732508196) (lf 7315529805) (lf 9372022478413690945710) (lf 16643981319))) (node (node (node (lf 647215) (lf 126456320278586) (lf 647215) (lf 647215)) (lf 169328347742228) (lf 119311441666201) (lf 3514795)) (node (lf 1261021641035644936) (lf 11658617006051033448476) (lf 1144036915530088654) (lf 3244351)) (node (lf 270367) (lf 56630687899719) (lf 1071986469458690250) (lf 3309935)) (node (lf 8560118009301034107016) (lf 5436465223) (lf 1728691) (lf 14362001425))) (node (node (node (lf 1450129) (lf 16107864148) (lf 1450129) (lf 1450129)) (lf 170427993604118) (lf 121510733439179) (lf 3260687)) (node (lf 1269787) (lf 8523341879) (lf 1892579) (lf 3424585)) (node (lf 3557105701) (lf 44535120453701) (lf 1080994218401956012) (lf 3416479)) (node (lf 7315365933) (lf 1712209) (lf 136904768684216) (lf 100065759117336)))) (node (node (node (node (lf 319495) (lf 16107503656) (lf 319495) (lf 319495)) (lf 11879702695) (lf 186923151433748) (lf 8523604031)) (node (node (lf 116558702772373) (lf 139653681234026) (lf 116558702772373) (lf 116558702772373)) (lf 136901614280857) (lf 14832853205) (lf 3490077)) (node (lf 10805813397) (lf 1441185969645944864) (lf 1071984270166999238) (lf 3391835)) (node (lf 100617059377319) (lf 1486246156383649867) (lf 140203773485287) (lf 10200743943))) (node (node (node (lf 1286289) (lf 116560447045686) (lf 1286289) (lf 1286289)) (lf 132503030849705) (lf 1540282755446259734) (lf 3162371)) (node (lf 118208171548823) (lf 855787295844221098) (lf 8523603999) (lf 3391797)) (node (lf 12819112095) (lf 5167980613) (lf 1117024664621465768) (lf 3359079)) (node (lf 92919941079177) (lf 14027432139) (lf 141303419347177) (lf 11274616849))) (node (node (node (lf 1695889) (lf 139650460008506) (lf 1695889) (lf 1695889)) (lf 103915996995733) (lf 136903762026649) (lf 3211529)) (node (lf 119307280507029) (lf 12685107373) (lf 1144036915261587614) (lf 3408193)) (node (lf 88521290514576) (lf 13893181639) (lf 1071985919098699946) (lf 3375481)) (node (lf 129204361732267) (lf 7449731143) (lf 3080313) (lf 15435874321))) (node (node (node (lf 1220629) (lf 126458199326806) (lf 1220629) (lf 1220629)) (lf 105015777091735) (lf 122610245001371) (lf 3178773)) (node (lf 120409073885339) (lf 96114251522628260181950494) (lf 23891640356) (lf 3178833)) (node (lf 11544101029) (lf 1477224663142154308) (lf 61030076833839) (lf 3506559)) (node (lf 15906218155) (lf 114912858317001) (lf 1040443) (lf 117657945423896)))) (node (node (node (node (lf 79790579942186610048679940) (lf 102266661453876) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12819226795) (lf 121510599237781) (lf 141304358887615)) (node (lf 47830433718291) (lf 1116994424628740248) (lf 14832804045) (lf 3162407)) (node (lf 14832345237) (lf 175925887369248) (lf 1071983720075411622) (lf 3318163)) (node (lf 100067236446375) (lf 14698537163) (lf 140203773485231) (lf 12482723847))) (node (node (node (lf 1679517) (lf 128655075131446) (lf 1679517) (lf 1679517)) (lf 12282405043) (lf 999917878962176198) (lf 3227907)) (node (lf 117658348617879) (lf 855786745484361882) (lf 105785658223678075989245982) (lf 3522869)) (node (lf 14966579355) (lf 13758963909) (lf 1925227) (lf 3506535)) (node (lf 128105521160357) (lf 14832771277) (lf 9445818464107210014928) (lf 12214255633))) (node (node (node (lf 113261375897744) (lf 126457259802696) (lf 113261375897744) (lf 113261375897744)) (lf 846777897163571348) (lf 1117012018962530456) (lf 3195149)) (node (lf 101715094446217) (lf 851282596235411612) (lf 6241787937) (lf 3178821)) (node (lf 1306066984232058915) (lf 127007486189767) (lf 1639370194860736556) (lf 3473785)) (node (lf 128654538801323) (lf 16040730831) (lf 3080313) (lf 1966097))) (node (node (node (lf 46732801122323) (lf 139652339056726) (lf 46732801122323) (lf 46732801122323)) (lf 855785096552530070) (lf 990912328639266970) (lf 3162391)) (node (lf 119859250954395) (lf 140200551866543) (lf 1892455) (lf 3375445)) (node (lf 30239321546787) (lf 119311039013063) (lf 69826438291503) (lf 12080021509)) (node (lf 12684992677) (lf 1080978823360118928) (lf 1702429935492874298) (lf 16107372568))))) (node (node (node (node (node (lf 1161947396767268868) (lf 102265856147496) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 3288719399) (lf 1745107) (lf 17181802716)) (node (node (lf 83417800140907063963435012) (lf 139652607492186) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 101717107974297) (lf 6241869853) (lf 3375385)) (node (lf 6241361941) (lf 1144019321196298414) (lf 196819494158374) (lf 3539285)) (node (lf 30239724199971) (lf 128107668906181) (lf 132507192090831) (lf 14630469637))) (node (node (node (lf 109961364504713) (lf 126455917625396) (lf 109961364504713) (lf 109961364504713)) (lf 8781505959783715651750) (lf 990909030104334484) (lf 140754602934462)) (node (lf 47830836371475) (lf 103916399648939) (lf 6376087631) (lf 3424553)) (node (lf 4228128799) (lf 1663175) (lf 136904835915945) (lf 3514795)) (node (lf 22542605918217) (lf 1679437) (lf 8855513644349823500462) (lf 15435874311))) (node (node (node (lf 647185) (lf 116560715481146) (lf 647185) (lf 647185)) (lf 33538661720085) (lf 136903762043093) (lf 3416479)) (node (lf 18143619768341) (lf 33539064504349) (lf 140202699612319) (lf 3506487)) (node (lf 1318945) (lf 1630279) (lf 130307900334251) (lf 3342701)) (node (lf 8560081976655523119240) (lf 8707854109071898132676) (lf 9445818463007429755056) (lf 13422960712))) (node (node (node (lf 663569) (lf 119860995244116) (lf 663569) (lf 663569)) (lf 34638307581975) (lf 122610379350227) (lf 3162383)) (node (lf 7969822186296669536392) (lf 8523341883) (lf 193520355377184) (lf 3342663)) (node (lf 3557072931) (lf 127008023109831) (lf 15906726061) (lf 3195259)) (node (lf 7315267629) (lf 16040714439) (lf 140754200363224) (lf 17046839422)))) (node (node (node (node (lf 565253) (lf 119858042454056) (lf 565253) (lf 565253)) (lf 7449468967) (lf 1744981) (lf 2089087)) (node (node (lf 117110136316053) (lf 139653412798566) (lf 117110136316053) (lf 117110136316053)) (lf 136901614297241) (lf 6241820701) (lf 3522841)) (node (lf 10537361557) (lf 4228358177) (lf 131407277777063) (lf 3473751)) (node (lf 88858040197222780681601030) (lf 8560262138234951729288) (lf 132507192058031) (lf 16643981317))) (node (node (node (lf 630801) (lf 139650057355316) (lf 630801) (lf 630801)) (lf 11215841098488869093392) (lf 188022797295686) (lf 141304358969585)) (node (lf 84023517438318590189256710) (lf 105015911276699) (lf 8523604055) (lf 3260721)) (node (lf 6375858207) (lf 1859787) (lf 132506789159081) (lf 3457381)) (node (lf 1333088032240467976) (lf 6241755205) (lf 132507192107241) (lf 17046683655))) (node (node (node (lf 9961593105864873607174) (lf 128655343566906) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1387141674136010772) (lf 136903762043033) (lf 3547567)) (node (lf 1261025489527685128) (lf 103916399665325) (lf 1004422578034032798) (lf 3309887)) (node (lf 2214830105) (lf 56630687948871) (lf 1071986469458690218) (lf 3342703)) (node (lf 1400875) (lf 6376005711) (lf 15168323762) (lf 14362484822))) (node (node (node (lf 1712273) (lf 136353669906516) (lf 1712273) (lf 1712273)) (lf 1396149973036613654) (lf 121510733439131) (lf 3293455)) (node (lf 10404224882845128286226) (lf 8523341871) (lf 1925347) (lf 3457353)) (node (lf 3557138469) (lf 40136939708425) (lf 1957999) (lf 3359103)) (node (lf 11879686315) (lf 5436465225) (lf 1153058409375531192) (lf 102264782405656)))) (node (node (node (node (lf 581639) (lf 136350717116456) (lf 581639) (lf 581639)) (lf 12819243183) (lf 186922681532436) (lf 69826438225983)) (node (node (lf 116560313417877) (lf 16644964472) (lf 116560313417877) (lf 116560313417877)) (lf 136901614182553) (lf 121510733455517) (lf 3391779)) (node (lf 12684894365) (lf 175926021685296) (lf 1071984270166999206) (lf 3277149)) (node (lf 127005338443943) (lf 14698520779) (lf 131407411994831) (lf 11274616839))) (node (node (node (lf 1417361) (lf 117659958689846) (lf 1417361) (lf 1417361)) (lf 132503030833321) (lf 122610110881991) (lf 3187075)) (node (lf 118209782161559) (lf 855787295844221082) (lf 52232909938767) (lf 3424565)) (node (lf 14966595743) (lf 5704851525) (lf 1080992019110232232) (lf 3408231)) (node (lf 128104447402149) (lf 14832738507) (lf 132507057856721) (lf 11275477032))) (node (node (node (lf 1433759) (lf 116561655005256) (lf 1433759) (lf 1433759)) (lf 99517816152213) (lf 136903761928345) (lf 3227913)) (node (lf 101715094462601) (lf 12685107357) (lf 6376104017) (lf 3440961)) (node (lf 88521290481808) (lf 14430052551) (lf 1941613) (lf 3408249)) (node (lf 129205167038635) (lf 7449862223) (lf 3080313) (lf 15436226662))) (node (node (node (lf 29138736029715) (lf 128657222615126) (lf 29138736029715) (lf 29138736029715)) (lf 105015642841239) (lf 999920078253867210) (lf 3195157)) (node (lf 120409073901723) (lf 105015911309487) (lf 23891312676) (lf 3211601)) (node (lf 12080971941) (lf 1477220814650114056) (lf 69826438324303) (lf 1187845)) (node (lf 11879686309) (lf 132505178595529) (lf 876635) (lf 119856968712216)))) (node (node (node (node (lf 79791760533807327459983364) (lf 109963242962996) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16040452267) (lf 121510330671253) (lf 141304358756543)) (node (lf 30238650343447) (lf 1116994424628641944) (lf 14832803997) (lf 3211559)) (node (lf 14832607389) (lf 1630405) (lf 136905372803303) (lf 3375457)) (node (lf 126455515512999) (lf 15772278987) (lf 140203773452495) (lf 13422362631))) (node (node (node (lf 1679533) (lf 16107618358) (lf 1679533) (lf 1679533)) (lf 12550840499) (lf 999917878962176150) (lf 3252619)) (node (lf 117659959230615) (lf 1548349) (lf 122610245099727) (lf 3359031)) (node (lf 12819095703) (lf 14295834821) (lf 7449976939) (lf 3539303)) (node (lf 128104447385737) (lf 15906513101) (lf 9445818464107210014896) (lf 12215001142))) (node (node (node (lf 1187857) (lf 128656283091016) (lf 1187857) (lf 1187857)) (lf 828761849185206420) (lf 1117012018962432152) (lf 3244301)) (node (lf 119307280490633) (lf 1564735) (lf 193520355475536) (lf 3342661)) (node (lf 1351717) (lf 127008023060679) (lf 16175177963) (lf 3506553)) (node (lf 128655344107691) (lf 13893198023) (lf 141303956185305) (lf 1966225))) (node (node (node (lf 29139004497941) (lf 126458467762266) (lf 29139004497941) (lf 29139004497941)) (lf 828762948696850582) (lf 999919527894007962) (lf 3211543)) (node (lf 119859250970779) (lf 140200551866527) (lf 61029808136231) (lf 3391829)) (node (lf 56627600613411) (lf 114912455614601) (lf 13503516619794991923246) (lf 12214255621)) (node (lf 15906218149) (lf 1080978823360086160) (lf 17248919773) (lf 136349643374616))))) (node (node (node (node (node (lf 73733) (lf 109962437656616) (lf 73733) (lf 73733)) (lf 4228259887) (lf 14698602707) (lf 17181802684)) (node (node (lf 83418980840616371454885892) (lf 128658296356966) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 136901614297269) (lf 51133398294605) (lf 3408153)) (node (lf 6241624093) (lf 1144019321196298398) (lf 1612349146650951718) (lf 3359063)) (node (lf 56628003266595) (lf 8560262142083443769540) (lf 132507192090799) (lf 15435874309))) (node (node (node (lf 109962438246537) (lf 128654940913716) (lf 109962438246537) (lf 109962438246537)) (lf 1450033) (lf 990910679573102740) (lf 140203706269886)) (node (lf 47832446984211) (lf 103916399648923) (lf 8523604059) (lf 3457321)) (node (lf 6375612447) (lf 1728711) (lf 128108608430249) (lf 3375461)) (node (lf 26940786663433) (lf 5436448837) (lf 9372026984762365821102) (lf 15704342535))) (node (node (node (lf 385055) (lf 117660227125306) (lf 385055) (lf 385055)) (lf 169328817643556) (lf 119311441764505) (lf 3449251)) (node (lf 18143619768329) (lf 4094074925) (lf 140202699579599) (lf 3522871)) (node (lf 2214846489) (lf 47834058006599) (lf 130307900137643) (lf 3211631)) (node (lf 8560118005452542083208) (lf 1695823) (lf 1859795) (lf 14227767313))) (node (node (node (lf 1187977) (lf 126458065109076) (lf 1187977) (lf 1187977)) (lf 170428463505446) (lf 122610379350219) (lf 3211535)) (node (lf 7969822190145161576584) (lf 4228309039) (lf 193520221159456) (lf 3375433)) (node (lf 29140078370853) (lf 1035945575865450695) (lf 16175177933) (lf 3219847)) (node (lf 4094009381) (lf 16040845519) (lf 140754200363192) (lf 92369177608216)))) (node (node (node (node (lf 73735) (lf 126455112319016) (lf 73735) (lf 73735)) (lf 7449600047) (lf 51132995510293) (lf 8523735135)) (node (node (lf 117110136348821) (lf 16108044394) (lf 117110136348821) (lf 117110136348821)) (lf 101716973658265) (lf 12839352759550854397980) (lf 3162395)) (node (lf 12684861595) (lf 4228259873) (lf 128108608413863) (lf 3490135)) (node (lf 88859811084653856798556166) (lf 8560262142083443769480) (lf 140203907735759) (lf 17046683653))) (node (node (node (lf 630813) (lf 102266795671606) (lf 630813) (lf 630813)) (lf 97318524526761) (lf 188022797295638) (lf 17249018097)) (node (lf 84023517546408279781031942) (lf 105015911211163) (lf 6376054815) (lf 3309873)) (node (lf 10805829787) (lf 1017928978064261316) (lf 136904835670185) (lf 3506533)) (node (lf 1333091880732508168) (lf 7315497029) (lf 132507192107185) (lf 10200743953))) (node (node (node (lf 1302673) (lf 16107651130) (lf 1302673) (lf 1302673)) (lf 103916265447603) (lf 136903762026697) (lf 3383707)) (node (lf 1261025489527668744) (lf 103916399665309) (lf 1144036915530088606) (lf 3350935)) (node (lf 270365) (lf 12027664488512367419398) (lf 1071986469458493610) (lf 3482023)) (node (lf 25841543503907) (lf 7449747535) (lf 2039929) (lf 14630469649))) (node (node (node (lf 1543675923) (lf 139652204838996) (lf 1543675923) (lf 1543675923)) (lf 101717107957911) (lf 121510733373595) (lf 3326223)) (node (lf 10404369013426501156891) (lf 8523341855) (lf 7315431461) (lf 3490121)) (node (lf 88253503491431971867082756) (lf 44535120453641) (lf 69826438324327) (lf 3383707)) (node (lf 11611234469) (lf 5436448841) (lf 1040491) (lf 109961363914776)))) (node (node (node (node (lf 1122313) (lf 139649252048936) (lf 1122313) (lf 1122313)) (lf 16040468655) (lf 1531274456545656852) (lf 1720444884026638398)) (node (node (lf 1237015) (lf 17047617662) (lf 1237015) (lf 1237015)) (lf 833265998702641304) (lf 14832853197) (lf 3522851)) (node (lf 14832378013) (lf 175926021685280) (lf 1044962122311188646) (lf 3342685)) (node (lf 127005875314855) (lf 15772262603) (lf 131407411994799) (lf 12080021511))) (node (node (node (lf 1679505) (lf 119858981978166) (lf 1679505) (lf 1679505)) (lf 797232803100295312) (lf 122610110881943) (lf 3195139)) (node (lf 118209782210711) (lf 855787295844155546) (lf 69825364451415) (lf 3473717)) (node (lf 10671579287) (lf 5704884293) (lf 1117020816129196200) (lf 3424615)) (node (lf 128105521160359) (lf 15906480331) (lf 141303419314385) (lf 12080021521))) (node (node (node (lf 1695903) (lf 117661166649416) (lf 1695903) (lf 1695903)) (lf 101716973625493) (lf 1117012018962530504) (lf 3326217)) (node (lf 119307280507017) (lf 12685058221) (lf 6376103969) (lf 3522881)) (node (lf 88521156264080) (lf 15503794375) (lf 7315742797) (lf 3424633)) (node (lf 129205167055019) (lf 14027448523) (lf 3080313) (lf 15704342545))) (node (node (node (lf 46730922074131) (lf 16107880534) (lf 46730922074131) (lf 46730922074131)) (lf 105015642742935) (lf 999920078253867162) (lf 3227925)) (node (lf 102265185861787) (lf 105015911309471) (lf 195720318058532) (lf 3260753)) (node (lf 12081004709) (lf 1477224663142154248) (lf 69826438324271) (lf 10200743941)) (node (lf 12685025453) (lf 132505178579145) (lf 876603) (lf 126454038577176)))) (node (node (node (node (lf 79791760605864921497911300) (lf 116560312827956) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12819226791) (lf 990910679573217476) (lf 140203773386943)) (node (lf 47830836387863) (lf 1531963) (lf 995415378645057692) (lf 3227943)) (node (lf 8117414157133615939732) (lf 1663173) (lf 132506789404873) (lf 3408225)) (node (lf 126456052433063) (lf 129207314800843) (lf 140203773452463) (lf 14227767303))) (node (node (node (lf 112161730035856) (lf 136351656640566) (lf 112161730035856) (lf 112161730035856)) (lf 12550856883) (lf 972895731106496662) (lf 3285391)) (node (lf 963870386419859607) (lf 4094124085) (lf 140202699612375) (lf 3408183)) (node (lf 14966579351) (lf 14295867589) (lf 7449960491) (lf 3178861)) (node (lf 128105521225897) (lf 14832738501) (lf 8892402629997261095088) (lf 12482723857))) (node (node (node (lf 139273) (lf 16107765832) (lf 139273) (lf 139273)) (lf 846776247694688404) (lf 1117012018828214424) (lf 3260685)) (node (lf 119309428007061) (lf 4228341815) (lf 1585318752055590944) (lf 3162439)) (node (lf 2751766563) (lf 14430101703) (lf 132507057873101) (lf 3539321)) (node (lf 1417261) (lf 14966972619) (lf 141303956185273) (lf 16643981329))) (node (node (node (lf 46731190542357) (lf 128657491050586) (lf 46731190542357) (lf 46731190542357)) (lf 855785096552431766) (lf 1810525) (lf 3227927)) (node (lf 2214830101) (lf 140200551833775) (lf 196819964190790) (lf 3424597)) (node (lf 30239724216359) (lf 128107668906183) (lf 13503584176538449985582) (lf 12482723845)) (node (lf 15906349229) (lf 1080978823225868432) (lf 17248919741) (lf 139648178307096))))) (node (node (node (node (node (lf 172037) (lf 116559507521576) (lf 172037) (lf 172037)) (lf 7449485359) (lf 1761491) (lf 17181671612)) (node (node (lf 99516339658901) (lf 16108011622) (lf 99516339658901) (lf 99516339658901)) (lf 101717107875993) (lf 51133398294557) (lf 3424537)) (node (lf 85837127663781805736280084) (lf 1144019320927797406) (lf 131407277777123) (lf 3408215)) (node (lf 56628540137507) (lf 7969930299079227113608) (lf 140203907735783) (lf 15704342533))) (node (node (node (lf 237585) (lf 16107601972) (lf 237585) (lf 237585)) (lf 3288719401) (lf 1761367) (lf 17249067257)) (node (lf 47832447049751) (lf 103916399583387) (lf 6376087583) (lf 3522857)) (node (lf 4228112407) (lf 1859783) (lf 136905372803273) (lf 3391845)) (node (lf 26940786647049) (lf 6241787981) (lf 9372026984762097385646) (lf 1966087))) (node (node (node (lf 647199) (lf 119859250413626) (lf 647199) (lf 647199)) (lf 169328817643540) (lf 136903762043081) (lf 3482023)) (node (lf 1261025489527685140) (lf 4094074909) (lf 140202699579551) (lf 3277117)) (node (lf 2214846489) (lf 56630151028807) (lf 131407411962027) (lf 3285391)) (node (lf 8560118009301034123400) (lf 5436465227) (lf 1859763) (lf 14228267092))) (node (node (node (lf 1319057) (lf 128657088397396) (lf 1319057) (lf 1319057)) (lf 170428463505430) (lf 122610379350171) (lf 3244303)) (node (lf 7969822190145161560200) (lf 4228309023) (lf 15772475619) (lf 3408201)) (node (lf 3020234789) (lf 1646665) (lf 16175177901) (lf 3309947)) (node (lf 7315234853) (lf 8781650092566125297862) (lf 140754200232120) (lf 98966247473176)))) (node (node (node (node (lf 188423) (lf 128654135607336) (lf 188423) (lf 188423)) (lf 11879702699) (lf 186923151433796) (lf 8523735103)) (node (node (lf 98966516727957) (lf 136355146301546) (lf 98966516727957) (lf 98966516727957)) (lf 136901614280873) (lf 121510733455565) (lf 3195163)) (node (lf 14832345243) (lf 4094042145) (lf 131407143297191) (lf 3539287)) (node (lf 88859811120685952419553286) (lf 8560262142083443753096) (lf 140203907735727) (lf 1187847))) (node (node (node (lf 9887797121271134814212) (lf 109963377180726) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 132503030849709) (lf 188022327394326) (lf 141304291852528)) (node (lf 100615985504407) (lf 102816351084699) (lf 8523604047) (lf 3375413)) (node (lf 10805829783) (lf 1613893) (lf 1117024664621465800) (lf 3539301)) (node (lf 1333091880732491784) (lf 7315628109) (lf 141303419363561) (lf 10201735192))) (node (node (node (lf 1433745) (lf 136351925076026) (lf 1433745) (lf 1433745)) (lf 101716973740181) (lf 119311307448473) (lf 3178761)) (node (lf 101715094462613) (lf 12685107381) (lf 1144036915530023070) (lf 3375425)) (node (lf 270361) (lf 12027736546106405347334) (lf 1062978719843958954) (lf 3252619)) (node (lf 102816082665643) (lf 6375989319) (lf 3080313) (lf 14630920282))) (node (node (node (lf 1234000593027235859) (lf 119861129461846) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 105015777091751) (lf 122610245066955) (lf 3522835)) (node (lf 102815008792731) (lf 69823216672815) (lf 23891640388) (lf 3342667)) (node (lf 99517413531813) (lf 44535120437257) (lf 61030076833871) (lf 3441023)) (node (lf 12684992683) (lf 12396576851988690042896) (lf 1040475) (lf 116558433779736)))) (node (node (node (node (lf 40134926082057) (lf 100067638165556) (lf 40134926082057) (lf 40134926082057)) (lf 11745452199) (lf 119311307530437) (lf 141304358887647)) (node (node (lf 30238247673875) (lf 139654620758136) (lf 30238247673875) (lf 30238247673875)) (lf 1116994424628740264) (lf 14832853149) (lf 3227941)) (node (lf 12684861589) (lf 175926021586976) (lf 1071984270166769830) (lf 3277151)) (node (lf 127005875364007) (lf 129207314784459) (lf 140203773485263) (lf 12214255623))) (node (node (node (lf 1417373) (lf 126456051843126) (lf 1417373) (lf 1417373)) (lf 1080961229026328720) (lf 122609976631447) (lf 3219847)) (node (lf 100066162573463) (lf 846779546229620890) (lf 69825364418591) (lf 3506485)) (node (lf 12819095707) (lf 11953868503918762827780) (lf 1117024664621220008) (lf 3457383)) (node (lf 101716168319113) (lf 14027432133) (lf 141303419314353) (lf 12080783412))) (node (node (node (lf 1695919) (lf 119860189937736) (lf 1695919) (lf 1695919)) (lf 846777897163571364) (lf 977398781112287384) (lf 3178765)) (node (lf 119309428007063) (lf 12685058205) (lf 6376005665) (lf 3547567)) (node (lf 2617548835) (lf 118211393167559) (lf 7315742765) (lf 3449251)) (node (lf 102266259734699) (lf 14966989007) (lf 3080313) (lf 15704662122))) (node (node (node (lf 46731190509587) (lf 136353804124246) (lf 46731190509587) (lf 46731190509587)) (lf 855785096552530086) (lf 999920078253801626) (lf 3277077)) (node (lf 119857371906203) (lf 140200551866551) (lf 195720318058532) (lf 3342673)) (node (lf 1368103) (lf 1477224663142137864) (lf 69826438291535) (lf 11274616837)) (node (lf 15906250925) (lf 941365585509941392) (lf 745531) (lf 128653061865496)))) (node (node (node (node (lf 110512261243017) (lf 117659824472116) (lf 110512261243017) (lf 110512261243017)) (lf 16040452263) (lf 990910679573217428) (lf 140754603065566)) (node (lf 47832447000599) (lf 105016045559979) (lf 1826911) (lf 3375401)) (node (lf 1302559) (lf 1728709) (lf 132506789404841) (lf 3440993)) (node (lf 1384489) (lf 15772377291) (lf 9372026984762366017742) (lf 14362001415))) (node (node (node (lf 253969) (lf 139650191573046) (lf 253969) (lf 253969)) (lf 102266796671155) (lf 999917328870719638) (lf 3326211)) (node (lf 117659959279767) (lf 4094124077) (lf 122610245099679) (lf 3424567)) (node (lf 14966841503) (lf 117111747322053) (lf 131407546245347) (lf 3195245)) (node (lf 6789194545579406164104) (lf 15906480325) (lf 9445818464107209818288) (lf 12483436602))) (node (node (node (lf 270353) (lf 139651399532616) (lf 270353) (lf 270353)) (lf 846777897163456660) (lf 1794139) (lf 3293453)) (node (lf 6789122479188201341064) (lf 4228341807) (lf 193520355475488) (lf 3211591)) (node (lf 29140078338083) (lf 15503843527) (lf 132507057873069) (lf 3162491)) (node (lf 3288703013) (lf 16040714443) (lf 141303956054201) (lf 16644186232))) (node (node (node (lf 46732801155093) (lf 16107913306) (lf 46732801155093) (lf 46732801155093)) (lf 855784546461073558) (lf 6241869909) (lf 3277079)) (node (lf 6241394717) (lf 140200551833759) (lf 196819964190758) (lf 3473749)) (node (lf 56628003282983) (lf 128106595147913) (lf 132507192090855) (lf 13422362629)) (node (lf 8707709976289488486564) (lf 14430150867) (lf 17248788669) (lf 98967321215016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x42c07a804d0079 0x226e04584209133 0x10f244ec1950a29 0xd0c281489f8166) (w 0xc742a448a1887e 0x199402548a38642 0x18d43b28664914b 0x624453c0030096)) (q (w 0xe6419648a9830e 0x10e2456c3511157 0x171c44e48af86b6 0x158c2b0803c913b) (w 0x22ce3b086f09163 0x193445ac7510b9d 0x10ac45cc705116f 0x22f631386209177))) (q (q (w 0x187a459c8b30cc5 0x1db435d48bf8c4e 0x994461c7511183 0x1d8432b48c58baa) (w 0xc463c02f0c62 0x13ac1cf854e9193 0x233631880029197 0x233e01786370cb1)) (q (w 0x189c31146658cca 0x234e16988b091a3 0x231a46ac4950079 0x1be2463c00302d6) (w 0x236620788d78c9a 0xa46dc0790821 0x139c2e548dd8c6a 0x190c358824691bf)))) (q (q (q (w 0x130c260805891c3 0x235e46b870491c7 0x1fc472c42d0822 0x60413248e7813e) (w 0x23ae199840e91d3 0x1caa476c09f04cd 0x1d6427788ef8c8e 0xbec263862491e3)) (q (w 0x23d6038841091e7 0x1b0447bc74d0e6d 0x29c05288a891f3 0x23f63b4875291f7) (w 0x18a430f48ff8e4e 0xcb2481c58d1203 0x24162078343065e 0x162483c32f09e5))) (q (q (w 0xad2484c2fb05f2 0xa9423a490b839e 0xed4301490d8b92 0x2446315861e921f) (w 0x244e1f1822100b1 0x24561ff84430875 0x13ca487c3b3121d 0xef401e49178666)) (q (w 0x246e3b687309233 0x247611c828504f5 0x175447ec8fd0d61 0x24862c385c0923f) (w 0x248e1ff84410879 0x12ce259834b0855 0x199c370c74f0dc1 0x1c243ab876e924b))))) (q (q (q (q (w 0x10ac1e984fc924f 0x1d642ec49298696 0x24b6375892b8c8e 0x1a92497c72709e5) (w 0x1c124492b9256 0x24ce3bc89318012 0x1d6234ec74f0d39 0x190c49749358e9a)) (q (w 0x24de2ea8753125f 0x13f249cc00b0012 0x12f421f4347868e 0x23fe47f85d49277) (w 0x24f627e891b0ea1 0x1ad249fc76d0ed5 0xa3c2f4494191de 0x25163b486fa9287))) (q (q (w 0x1c8c35b49478dce 0x252e12489498e02 0x2536395874d0dfd 0x1924380494f8826) (w 0x8e4140827a92a3 0x1da4358824892a7 0x1624aac5d50ea6 0x174a4abc4c70b1e)) (q (w 0x1bec4acc6430ea6 0x257632586b892b7 0x10fa48fc91f0489 0x24d4352495f897e) (w 0x258646086ae926b 0x1aec326869f0355 0x2c003841292c7 0x259e2c3862092cb)))) (q (q (q (w 0x1e02352c6470d49 0x23dc27f49698826 0xb3c159496b8eb2 0x25be1cf847892db) (w 0x6043c2851b0f11 0x1a3e3b2868e92e3 0x17424b9c13f060d 0x25d636986450eaa)) (q (w 0x25de3aa87570da5 0x1a3245bc8b70ed5 0x19143aa468d8ec2 0x1aec3b686ce92f3) (w 0x25ee19f841c8d9f 0x1a224bec5270bc5 0x159c01e497f8e46 0x260e3b487269303))) (q (q (w 0x1da435849858dce 0x19243ad85d2930f 0x261c36849898d12 0x263614285e69317) (w 0x178a4c7c34309f9 0x191438f49918a36 0x265610e80589327 0x255e31089570c45)) (q (w 0x265e262859b0c3d 0x266611e82f70565 0x13ca4c0c5651301 0x1c9c4cdc00b0012) (w 0x253c48b499d8c86 0x1a8e3ab86a2933f 0x140a353c64b0d4d 0x22d645a864d0e62)))))) (q (q (q (q (q (w 0x1c724d0c4d906ed 0x1a124d1c6fb0ed2 0x140a780cd133a 0x53c066499d800e) (w 0x269e2e3854a934b 0x26a6323872b1335 0x190602586410cd9 0x2552336c5650079)) (q (w 0x13f24d5c009000e 0xb5433649ad8692 0x246c392466d85ae 0x25c64b881aa935f) (w 0x1bfa4d8c76d0e09 0x1c224d4c9651352 0x249c21547098eae 0x26ce3b68724924f))) (q (q (w 0x25c6004800512e1 0x17a24dac5811221 0x1c1421549b78896 0x1e024ddc64d1373) (w 0x1e224d4c4511352 0x25a24dec78b0c5a 0x1cac279496988a2 0x17924dfc6ff0c8e)) (q (w 0x1c044b449c18522 0x92435b86490bc6 0x2400389c10ef2 0xa442f349698016) (w 0x1dec4b887769387 0x179c350828b0526 0x1de412486b10c86 0x1c4b489a91386)))) (q (q (q (w 0x26743ba89bd0012 0x25143a9477b8f16 0x25c625084de92d3 0x1baa496c92d06e5) (w 0x256c20946eb8e9a 0x26f628e85129353 0x23524e2c3590a21 0x125c07a48d5892e)) (q (w 0x10144e3c47b08e6 0x21e4221886c9393 0x273600b80cc9397 0x6624e7c58b0b81) (w 0xd8428885150b16 0x181424d898093a3 0x100423a49d38c0e 0x275e4a084f093ab))) (q (q (w 0x103a4ecc3290b95 0xccc4edc4ef129a 0x277e03f824693bb 0x10aa4f0c5c30fb5) (w 0x18cc46649e38692 0x279647f84ee919b 0x10424f3c33309dd 0x114c3d789e980fe)) (q (w 0x27b64f387c293d7 0x1f4a4f7c5ed0fc5 0x27c63ed858709fa 0x1efa4f9c657005d) (w 0x149428849f58bea 0x1a4314892093ef 0x17b43eb492180d6 0x27ee31487da93f3))))) (q (q (q (q (w 0x13c24fec56b0c42 0x14ac1c449ff8aa6 0x245c19787c30fb6 0x2806035806509e6) (w 0x672501c2bd0489 0x1d442ea87df0512 0xd0c28087310c9a 0xe240e4856b02ee)) (q (w 0x13c29585c10386 0x13e4035806900ca 0x191c3608268940b 0x14043dd8737013e) (w 0xd242b581770512 0x1ebc2e081c30392 0x110c22885290f96 0x1406035806900ca))) (q (q (w 0x10fa503c14f0195 0x138c065849f012a 0xffc22287af029e 0xd241b4836b0f96) (w 0x27d2504c4fd0686 0x1f2a505c62105ee 0xa64133844511f6 0x1e3c3b9805b0482)) (q (w 0x106412e4a0d8f76 0x1edc167823b0c0e 0x13416d8301141a 0x27f43f14a0d809e) (w 0x56c5058a0d0ada 0x15b43f1856f0ad6 0x282e15e831493fb 0x283e3df8a0d829e)))) (q (q (q (w 0x1eec14082f70f6e 0x1ebc31082db04ca 0x140c1a487cb088a 0x15ac2b687e313fa) (w 0x193439886bb1412 0x191438f86d30ea2 0x1d6c32486890eaa 0x1f1c28087df0baa)) (q (w 0xcbc50287c30666 0x138a4fec7d702b6 0x1ebc30f849f029e 0xda43f187cb088a) (w 0x140c2b5856d0692 0x27f40df817709fe 0x193432287310e3e 0x1942ea87510eaa))) (q (q (w 0x1f1c28087df00d2 0xcbc50287c30666 0x1c9c27787d702b6 0x27f603f84128a03) (w 0x281623e840f0f8d 0x1f3a504c07b048d 0x28142488a118be6 0x154c27686030df6)) (q (w 0x1f8a280c7d70a02 0xb9c18b4a058c52 0x17b45024a138292 0x99a280c7d70a02) (w 0x322502c2e7014e 0x14043ed4a1580ea 0x7940ef83188a03 0x1f5c49089ee942f))))))) (q (q (q (q (q (q (w 0x286e04f842e9433 0x14043e9851f1431 0x1996332804a8a03 0x18dc46e4a1d829a) (w 0x1ec0a580c68c6f 0x287e0a7831891bb 0xc34d87650c69 0x288616382468c6b)) (q (w 0x1f1a280c5010fb5 0x111c22187c30666 0x289650c87da9447 0x17d43f182f70f7d) (w 0x8ec4fa4a278bda 0x27d616789f49453 0x18b43014a2b84ae 0x28a412d8419145b))) (q (q (w 0x28c628d8920945f 0x1f5c519ca291455 0x1f4c49087e2946b 0x9a4133818105d2) (w 0x32c341864d0d76 0xa143dd809f029e 0x5c3ed8a350bc2 0xccc3e384510f5e)) (q (w 0x1ecc0b487b702b6 0x28d651187cb0a02 0x16c03a807d1191 0x97251bc78f0ee6) (w 0x2445148a3993ea 0x28d43e1844d08a6 0x1edc0ad87d70062 0x28d628087b302d2)))) (q (q (q (w 0x1ac034855313c1 0x177c2f084ef13c3 0x104c038825a9477 0x28bc3ed4a3d9452) (w 0x28be3eb84ef0aa6 0x28fe35d876d0d05 0x1f5c51e8a2f0f8d 0x1bec0ad8a351476)) (q (w 0x1ecc0b487b70e4e 0x69c0664a2f8a02 0x192436986890632 0x17643aa875b0c8a) (w 0xcd42774a35829e 0xaec51a45558aaa 0x1f5c51482569477 0xb743698314947b))) (q (q (w 0x8e43aa87bb0c8a 0x1c40a7825b0bb2 0xaec1678a3b0f7e 0x5a43db815b147a) (w 0x14043d98a2f0fbe 0x17544618266947b 0x1eec3df82dd1483 0x97c04a80b3059e)) (q (w 0x290e033806501be 0xccc52180710825 0x112422287c30f8e 0x1bec0ad8a3d0f5e) (w 0x28bc3ef81690f6e 0x1f1a51ec5010f66 0x112422287c313ce 0x29160c085029487))))) (q (q (q (q (w 0x12c08183eb09c9 0x18ec3388667010a 0x2b433c867d0c66 0xc5418c8127044e) (w 0x1c4036825d0576 0x8e40a780cd0196 0x1e3c3b9805b04c2 0x1822042c0170f6e)) (q (w 0x28a412e42278aa6 0x1a24042829a8c77 0x191432486d30e3e 0x1f0c2ec87550eb6) (w 0x1ecc3ef840b0882 0xa6a042c7af0f96 0x2b233ec25d0472 0x69c31980cb0cf2))) (q (q (w 0xc5418c865705c2 0x1efc0a78261005e 0xb3c14d807500fa 0x1a2433e82bb1476) (w 0x1d6c32286490da6 0x1dcc02d85d90eaa 0x15543d787b70f1e 0x1f2c51e80850f8e)) (q (w 0x1ecc0ad816902ce 0x1c9c51787df0a02 0x21401880910fae 0x5a451787cb147a) (w 0x1d60ad85010f66 0x103c23e89f50c11 0x290c3e3855309da 0x1f5c3e58075088a)))) (q (q (q (w 0x5a43db87270df6 0x28e203ac5010f66 0x28a4515808581ba 0x2b6213815b08b2) (w 0x18ce0b489f50f6d 0x5a43db80ad0fad 0x28bc03a85010f66 0x195e16e8266815b)) (q (w 0x8e43dd867d813e 0x28ae0a780c693eb 0x188c30486290ad1 0xcc24f84ab0fc6) (w 0x17d41644a39806a 0xbc32e863d0d8e 0x137c2718105074e 0x1f5c3b9805b1472))) (q (q (w 0x31451a831705b6 0x1c7c3698167034e 0x28ac20c87550c8a 0x1d6c324868900e2) (w 0x28bc3ef80ad0baa 0x14043d9816900ea 0x19243448071134a 0x28bc3ef85d50eb6)) (q (w 0x1edc0ad87d70c76 0x1d628087b302d2 0x1d43d7808b0c75 0x5a43db815b0fae) (w 0x18cc28087b3015a 0x1d63eb85010f66 0x14a43ed40ad92b2 0x1a403281c9018b)))))) (q (q (q (q (q (w 0x188c25e8a108a03 0xb6c17487cb0fc6 0x5dc1348265013e 0xa4c0e187bb0f5e) (w 0x1940b487b30512 0x17842ef815b00d2 0x18ee167825c8c67 0x5c066863d80e2)) (q (w 0x56c22387c3029e 0x1ebc14787b30d0a 0x18cc3db823b0522 0x190c35e80ad0fbe) (w 0x28aa322c7d700ea 0x19143e5809f0c7a 0x1eec342815b0476 0x1edc14887af050a))) (q (q (w 0x1d432186bd0c66 0x18f605687df0fae 0xaec03885c704b9 0xd0c18880cd0a2a) (w 0x288c3e18373029e 0x6043e587d3088e 0x27c0bb81a10346 0x1efc16e826704ca)) (q (w 0x1ecc3dd87af0c7a 0x1edc14782850522 0x56c3eb85e10c66 0x1b9c36886bd0d0a) (w 0x2b43ef80750c86 0x5a451987b680eb 0x1f7c03a85010f66 0x1d63eb815b015a)))) (q (q (q (w 0x13c2188c5a90b81 0xb3c04745018e4a 0x1f5c01885f50f7e 0x18f632586d48c67) (w 0x253a319c0c10c65 0x180a322c9e70666 0x18a4302464b8c52 0x154c3ed89ef0d13)) (q (w 0x13c2368c6330fae 0x174c3a986430e4e 0x1b9e4f787d68dab 0x2424a7c94d0829) (w 0xc431386070832 0x256436a87de92b3 0x18cc06080750dce 0x26b43e946338da2))) (q (q (w 0x51e0a384e28da3 0x17924acc4ab0fc5 0xaec3044a11851e 0x1f6c32589ee9457) (w 0x1c9c2788a2f8aa6 0x1f7c2e787530c86 0x28ba519c4510832 0x1c9c20884f108fa)) (q (w 0x173c3a986430df6 0x1ebc51980710f8e 0x1f7c3eb80750c66 0x28d647f8916945f) (w 0x1f0c4cfc333133d 0x28cc3e38a2f08a6 0x1f5c03886330f5e 0x18b44f0463380ea))))) (q (q (q (q (w 0x1f8c49086d0945f 0x1c9432687310bda 0x27842e084f10ad6 0x1ac03485df0bc2) (w 0x187a368c0750fae 0x10ac27e849f0ad6 0xd2431587050e62 0x1284385842a9467)) (q (w 0x124439b87cf0c8e 0x16fc2b5864b13e2 0x193439284f10aa6 0x146c3e983491466) (w 0x1ac034862b0bca 0x1f5c4f786d100ea 0x180c24887ce8da3 0x27bc3eb86270be6))) (q (q (w 0xd401986d10ad2 0x1f5c03a899f0f8e 0x27c62488472933f 0x1aba4cfc99f0f85) (w 0x15ac27e4a399362 0x15a449085c10fa6 0xcbc1c483430c06 0x1bfc208841308fa)) (q (w 0x1cac32686470e62 0xcc4f084f10e4a 0x1ac0348065006a 0x267c22687c700ea) (w 0x278637386270dce 0x278451dc5270fb5 0x128426d499f933e 0x1f0c51987d293c3)))) (q (q (q (w 0x19343ed85270a36 0x1b443e34a3d8e4a 0x1f6c29387c3122e 0x1f5c4f78075147a) (w 0x28be51787da8da3 0xc843db8a290b95 0x1f1c3d7831f00fe 0x1f0c22684530712)) (q (w 0x15ac27e83430692 0x18ac49085c10fa6 0x267c035806900ca 0x1c9432687310dce) (w 0x1d43688a2f09e2 0x156c2df499f8fae 0x1ac03485811453 0xb3c4c68300945f))) (q (q (w 0x91a51ec04f009a 0x27c03f842d1472 0x1934382842c9473 0xc40494a43813e) (w 0x292645c842c948f 0x91a525c09f0859 0x293620889499292 0x17543ef4a4f80fe)) (q (w 0x294e14287ba94a3 0x1efa52ac95b0821 0x26c43a84a57857a 0x296e03888e494b3) (w 0xd401884630939 0x25452d87ca88c7 0x297619987c294b7 0x297e04a8a490f95)))))))) (q (q (q (q (q (q (q (w 0x263405e829101cd 0x13452d8a5f0fbe 0x2fa05ec06700ca 0x24c0734a5b809a) (w 0x1940188a5b0516 0x1a140634a5b80ce 0x104437d814f0c86 0x1edc52d87af00fe)) (q (w 0x297c3ef8627017a 0x144026809509a2 0x2f63e3849f08fa 0x1c74342c14f09bd) (w 0x1fc20886fb0c86 0x296e0b482488e3b 0x104438086490d6e 0x38414980710f66))) (q (q (w 0x19c032871d0f5e 0x1c6c26f4a5f8f8e 0x53c21687050c9a 0x1eec3d78a61813e) (w 0x297c3db898d0522 0x14402684d10c4e 0x2f43e5849f08fa 0x298e0b484f294bf)) (q (w 0x134252fca5f0bcd 0x1440268a5f0c4e 0x264e4c9875494bf 0x29960a785d309be) (w 0x1ebc070807114a9 0x11f4033806514ca 0x297c3ef80bd093e 0xe1c52e40bd8f8e)))) (q (q (q (w 0xa5c17b82b894bb 0x14c4344808505b2 0x13c4500855302e2 0x1f5c27481d9015a) (w 0xcbc1c480df09d6 0x103c04a834300e2 0x1c9c216842b0822 0x193432187050df6)) (q (w 0xcc01887510ea6 0x1ac0338065009e 0x115422c85cf0b9a 0x2163e387cb0b9a) (w 0x19419383210711 0x235c20740ad80d6 0x28061a483330856 0x28043e18a3b0159))) (q (q (w 0x13a43e987c70f96 0x11f42e580850fbe 0x132c23380bd093e 0x216231804d00a2) (w 0x2b638687230d85 0x91c3dd823d14ad 0x192438286b71496 0x1fc37c87010c9a)) (q (w 0x2b44fa464993d6 0x8ec3dd87bf1496 0x115c32487b70472 0x19263e387cb0f5e) (w 0x1be4380c3431375 0xccc3e9840f0a2a 0xa4c3e181991402 0x178432484530516))))) (q (q (q (q (w 0x171c3e387cb009e 0x154415481d68c93 0x171c02780330c42 0xdf41c1832c93d7) (w 0x16443e98a010f86 0x1f2c23e86d113d6 0x192431385e50b8e 0x13fa1c1c7c708fa)) (q (w 0x241421549eb830e 0x193432187050df6 0x11f42e987510ea6 0xe0c3ef85c7093e) (w 0x2f4231849f010a 0x132c23287c70f96 0x134268804d00a2 0x2cc072408580a2))) (q (q (w 0xe0e2738548817b 0x16a2231c07f14a9 0x250448b45a98ab6 0x1cd2482c169048a) (w 0x1d5c35f47358eae 0x27d60c084fe8d7f 0x173a51dc07f0491 0x249402549939326)) (q (w 0x295e2a984ee924b 0x190e32186fb11d5 0x1a4316851b0b81 0x17ec2de4a5f80d6) (w 0x299e03580690b82 0x1efc3dd823d0565 0x18542f882db05d2 0x17fc31687df116e)))) (q (q (q (w 0x1a4533856b0b86 0x1522534c55b00d6 0x156c2d78a6b89d6 0x112c4e14a6d94d2) (w 0x5a43d787b714df 0xccc26f84f3029e 0x149c29487c30f66 0x1c943a885cf0fbe)) (q (w 0x151c15c4a718e36 0x1efc3dd823d0b96 0x185416d82e305d2 0x11f4538864d0ed6) (w 0x156c2df856b14d2 0x1b9c536806900d6 0x101423284670fb6 0xd401887e3093a))) (q (q (w 0x193604287c7093e 0x21432684bd0939 0x1f5a042c0350062 0x18a4326ca2f0be6) (w 0x1aea3b5c4bd0f9e 0x5a413284f11366 0x1b0413249b38302 0x13c2323c7370c8e)) (q (w 0xcbc2104a6982d2 0xa5c045829a94db 0x29ce03a86d494e3 0x13fc16d856b0c41) (w 0x1cc635d873104ca 0x172a536c07114d9 0x154c3024a7589d6 0x23c2104a778576)))))) (q (q (q (q (q (w 0x99c16e87be94f3 0x1dae3b587da94f7 0x133a53ec1690489 0x214028804d0922) (w 0x2a0614580e494ff 0x39a3b5c76b14fd 0x8ec1594a7f8116 0x2a162d385489507)) (q (w 0x14402684910995 0x10b2042c76b010a 0x114453f476b812a 0x29fe03380650522) (w 0xe7c46582af08f5 0x2541334a878b92 0x2a2e19784ee9513 0x22ba546c3870f85))) (q (q (w 0x1c8c39048af87fe 0x2a3e4fd86228e43 0x1f8a548c56b0b7d 0x53c2724a938bde) (w 0x1d3439b84fc952b 0xd2454bc42b0e16 0x24f649e85ce9533 0x992333c6670095)) (q (w 0x181254dc26711f6 0x190c3a94a9d8576 0x2b41334a9f8b9e 0x2a8604f8a4b05d2) (w 0x10e24adc95b081d 0x5c0d54aa387fe 0x3843d74aa58302 0x1f4c2b687d6954f)))) (q (q (q (w 0x15ac2df8a5f0ab6 0x170a554c06b00d2 0x13c0288a670b52 0x1f5a2d4c06b00d2) (w 0x15ac2b685bf0ab6 0x172a533c06b00d2 0x2ab61938aab847e 0x2a4e3e786291525)) (q (w 0x2a4c2f7864d0fc5 0xcec1c7464d8f9e 0x1c2a549c06b00ca 0x161c30f4aaf91ee) (w 0x19343ed4ab18c52 0x2ace2c8861e8c9b 0x2ad61b080b7087d 0x2ade11e839f1391))) (q (q (w 0x8f407a4ab98b96 0x3d255dc04d0062 0x2a3a55ec04d0062 0xba43dd4a8f810a) (w 0x2b0627587d6957f 0x99c3dd4ac38bda 0xcac2e54ac5812a 0xbdc13989c9158f)) (q (w 0x13f41a1843f158a 0x1d343b687370d76 0x15ac2e787590ea2 0x188c30f87d305b6) (w 0x21402686291562 0x9ce3ed864d080a 0x21402684eb1571 0x9cc373864d080a))))) (q (q (q (q (w 0xe7c2a446bb8f96 0x17b43eb84eb1573 0x17ec53384fc958b 0x1d643a68737158a) (w 0x1f4c1a1864d0b9e 0x1f4c1a1893c958b 0xd843f18ac50ad6 0x1b12562c2730fb6)) (q (w 0x2afc52046c58dae 0x214562843f012a 0x1f8c32687bb080a 0x9ce3e586bb04e6) (w 0x1ba235dc441115d 0x2aa43ed46e98eae 0x1b043a687370a0a 0xa4c3d9818104ce))) (q (q (w 0x25402687d3016e 0x179c1b087bb0686 0x1f7c21d843905d2 0x19343e5840504e6) (w 0x11ea282c7bb010a 0x18b43ed48af8646 0x9cc3ef85051483 0x2aec45745058fc6)) (q (w 0x1a1e3ab86869553 0x2aa42e584eb0dcd 0x193420285050872 0x10e2282c7cb010a) (w 0x2142028abb864e 0x22ba55fc64d0f96 0xc0455f85cb0556 0x189c31185e704e2)))) (q (q (q (w 0x13421d84390a0a 0x1f2c2028085009e 0x141613987df0c9a 0x1544465855b0b4d) (w 0xabc54783610dce 0xc8c23d8abd0556 0x21402780510b96 0xc9c32687cb080a)) (q (w 0xa1416782588dcf 0x1bfc20a807f0f6e 0x1d4279872b0e9a 0x24419589c91446) (w 0x11f42e384eb016e 0x12443e3804d0062 0x10fc282844b0f5e 0x1f7c32684050dce))) (q (q (w 0xcae3e5808504e6 0x1d4511894f09e5 0x1edc03f8ab708fa 0x10fc02680b70472) (w 0xcac2e580850dce 0x141422587af080a 0x1f1c3e582730fbe 0x172a139c64d0922)) (q (w 0x189c4f7432b8812 0x9cc3688a248a0b 0x1b9e3ab87288da3 0x172a282c5050bc5) (w 0x14143eb4729847a 0x146c3ed46d18da2 0x1bf2368c6d1129f 0x256432446fd8eae))))))) (q (q (q (q (q (q (w 0x17ec54785e30bca 0x11ec55e8a870556 0x21423e85cb073e 0x1b442738273084e) (w 0x10243268491129e 0xd2454646498c9a 0x1b4603580650686 0x28ca4e4c5271525)) (q (w 0x149c3e1833311b2 0x19243e9847d0a0a 0x193424887c704e6 0x28043e145058fae) (w 0x1f8c2d484ab0a4e 0x9cc32487d308fa 0x193424887c70c5a 0x28bc4cf85048b53))) (q (q (w 0x1416139862d0b52 0x1f6a2d4c14f0629 0x1b444dc45058a0a 0x256c3a8832f0eda) (w 0x9fa324c4ab0b9e 0x11ec55480f505ee 0x23ec20483230f76 0x140c2178177012a)) (q (w 0x1cdc38283871252 0x1d343b686d10f86 0x1d643a8832f0666 0xc43b985cf12b6) (w 0x1ac032805b009a 0x1f1c32487e30f1e 0x23664df840e8c93 0x5ec0b181cd02b1)))) (q (q (q (w 0xc025802f0106 0x18c433186590ce6 0x1bc437987610eca 0x1dcc29583ef0f66) (w 0x1f6c1b3878f00b6 0x137c0368149029a 0x304255842d09b6 0x1d4c3b486930696)) (q (w 0x173c3aa87570e3e 0x13ac19541cd8fbe 0x188a318c2390657 0x13fc0c087bb144e) (w 0x13c42a985bf0ad6 0x14ac3eb80750f66 0x1f8c3ed8629145e 0x1bec39b8411039a))) (q (q (w 0x1da43a683890e4e 0x1d4c3ac832f066a 0x1a403285cf12b6 0x115422c87c700d6) (w 0x11f404287df0c92 0x19342488505084e 0x1f7c45c82730686 0x1d1c33f41cd8a0a)) (q (w 0x26e602580a90cd2 0x82c47d806d095a 0x24a4281842f0856 0x1cdc382841109fa) (w 0x1da43a6876d0df6 0x173c3a987590ea2 0x192422c80c1039a 0x1e3c02d877308fa))))) (q (q (q (q (w 0x109c28287df010a 0x9cc32684910f8e 0x21455887da839b 0x19261628244810b) (w 0xbc041816582ca 0x1ecc3b286590ce6 0xe241a785250dbe 0xd0c03683c901fa)) (q (w 0x10ac21684db09be 0x1ac032805b0ee6 0x1f0c06087d30f1e 0x12ac04287e28cb3) (w 0x1c7c38284110cb2 0x1d5c3b686fb0d62 0xcbc19a83330ed2 0x256c3a987550ea2))) (q (q (w 0x14143ef847d0b9e 0x9cc32684910f8e 0x14743ed40858fa6 0x11643e1838f0cb3) (w 0x256c042832f0666 0x109c035806508fa 0x1f4c13984910f8e 0x73428287df0c9a)) (q (w 0x736336881c810b 0x20a2326c66d103d 0x45c16b841f0886 0x734326898107fe) (w 0x2a5a0e6c64b0c0e 0x2602326c3490942 0x26bc277466d822e 0x113442b467389fa)))) (q (q (q (w 0xd2433946b19102 0x1bee4a082448ce7 0xa24406816909de 0x105c19085cb047e) (w 0x90444485e30bca 0x17cc42d4417865e 0x11342f9888e8e0b 0x198a358c6b10e0a)) (q (w 0x17cc44046638ec2 0x1ac42f18755911e 0x260416984170ce6 0x154c15d8629065e) (w 0x161c2c0864b0b56 0x193438244178ad6 0x21f42fa88468c9b 0x11344c082d30c9a))) (q (q (w 0x17d4424464d8eaa 0x22144c082d30d63 0x19b420b84250c9a 0x15ac2c385810c96) (w 0x19360868478882f 0x1004211831d1302 0x105e20b864b0cda 0x238c23a832908ed)) (q (w 0x25062fa88428eab 0x219c325898105a6 0x105e2c08417135f 0x26ba4dfcaad087d) (w 0x4ec21f49af8b02 0x108c263831b0c46 0x289643b805907fe 0x1bee0b486fb14d1)))))) (q (q (q (q (q (w 0x1604513c5f510e5 0x110c4c082d3108a 0x19b451285ab0bc6 0x18a420b89af0c96) (w 0x104220bc58d0b1e 0x215c36b847f0e06 0x43412387550d72 0x163c3f6898100fe)) (q (w 0x1cc235cc64b0576 0xa240e187e902ee 0x1fc0ad87e50046 0x1d3435a8247048a) (w 0x13bc392872b0eda 0xaec35c8333120a 0x16ac2f285ad0aa6 0x188a3aac6290c96))) (q (q (w 0x26be02c8909098e 0x14a4512c6fb0f65 0x1ac034862b0b82 0x1cbc4ae82469467) (w 0x1f1c3d784f500fe 0x110c2258a2300ea 0x1edc51985ab0bc6 0x192c2a98a2f059e)) (q (w 0x109c13986070576 0x2a943dd4a338c56 0x1edc14782850f66 0x1d3435086b5048a) (w 0x13d4393872b0ed2 0x288c03a87af0f86 0x17942f1844b088e 0x18ac2c385ab0fa6)))) (q (q (q (w 0x66c13d44f58aa6 0xc042f084350472 0x181c027804d147a 0x14a416c842704e6) (w 0x187c3108a5f0b82 0x181c15d8a3309ea 0x1ac1398a2f0c96 0x109c018803300d2)) (q (w 0xee430142738c56 0x107a21ac5b307ee 0x203a27ac3ff0886 0x21622d9c80b0be6) (w 0x1bec2d94727920a 0x16fc2a9855b1447 0x28ce15d83010426 0x28cc51ec2fd00b1))) (q (q (w 0x12f42938529086a 0x188430f84c5098e 0xa52519c62b04e6 0xfda546c241147a) (w 0x2a3e2dd85c10aca 0x2a3414483010426 0x17942f1844b088e 0x188426284c71466)) (q (w 0x28ce139862b0c3e 0x11fc03f8949081d 0xccc3aa887b0fea 0x105c35c85870576) (w 0x43407a44178b9a 0x188c23a81370d73 0x112c20b84bd080a 0x28cc32585ab0bc6))))) (q (q (q (q (w 0x236220bc62b04e6 0x25260b487558666 0x105c08d824105b1 0x4ec48a849c951b) (w 0xec02c84c70c46 0x28cc2c6858f151a 0x105c08d862b04e6 0x11ec191843e882f)) (q (w 0x164546c1370276 0x12f42028623154b 0x1634139862b082e 0x25f220bca330b1e) (w 0x23ac420497d888e 0x1bfc15e8aa99086 0x5a4278872b0e9a 0x12f44e985b31446))) (q (q (w 0x178c29485ab0c3e 0x154c303847d04e6 0x25f420b86890ab6 0x1c1442b46ff8c56) (w 0x218a382c9db0666 0x276e421872b8bee 0x131448147058e0a 0x181c23e87049447)) (q (w 0x1c16315897d082e 0x163c556c2f90c41 0x1c144d7c9af156f 0x1c16511862b04e6) (w 0x154c34489af082d 0x18ac4be82730e0a 0x26bc37f44179446 0x18ac13984170886)))) (q (q (q (w 0x242451944179446 0x156c2c086890c42 0x1bfe51182730c56 0x131c21989950a2d) (w 0x2ac44c8851b0c42 0x288c139862b0b0e 0x105e37f84168867 0x16417f813b137d)) (q (w 0x188c30f89090b1e 0x90420b84bd080a 0x105e511862b04e6 0x188c30f858f1549) (w 0x9cc31584bd080a 0x191c27e46ff9446 0x26141b946478302 0x1c16199801709de))) (q (q (w 0x2616418882f0fd2 0x219442c87050fe9 0xa3c2d989850c8e 0x15ac2a985ab0bca) (w 0x103c4a383728e0b 0x1fd44068333002e 0x13f24a3c86510b2 0x1bb637687230e72)) (q (w 0xdca4c2c6470fd1 0x1bb619980170dda 0x20c24d7c647105d 0x26144d786ed0c8e) (w 0x180c23e89470b66 0x1a2412685e50a52 0xd0c19385cb0e0a 0x26fc21d843f0896))))))))) (q (q (q (q (q (q (q (q (w 0xb6c37f843312fa 0xbfc1398a231212 0x15ac09d8915136a 0x101c31584c70c3e) (w 0x936511827300b2 0x215a323c5f51031 0x17cc27786ed8666 0xda61b484da8e0b)) (q (w 0xa442e480b70879 0x56c12f825d0bc2 0x2074429836909ee 0x181c4e9847d0232) (w 0x260408d834312fa 0x140c38281cd0aa6 0x1d34392871b0e6e 0x99439886c10eda))) (q (q (w 0x1bfc20b85cd084e 0x127c17e805305b6 0x2a3c21a85bf0aa6 0x9cc30f8a2312fa) (w 0x934109858f0c56 0x156c2d941cd8302 0x16ce2fb887c89ef 0x16fc2ad84f7039a)) (q (w 0x163c1098a8f086a 0x25f451186ff049a 0x200a27bc62b04e6 0x156c27b884b039a) (w 0x84c54784350b7e 0x288c484824d0b1e 0x736315827312fa 0x20e427bc5f31069)))) (q (q (q (w 0x10d42df855b039a 0x163c10982fd151e 0x25f451186ff049a 0x21920e6c62b04e6) (w 0x181c4e9847d13ba 0x208c42c898105ae 0x154c20b8433039a 0x25f454784350b7e)) (q (w 0x163c31582731446 0x2a3c294824d0426 0x9cc126858f0426 0x255c511862b12fa) (w 0x73651182730c56 0x992126c5291421 0xeec1fb427385ba 0x95c08b8090882f))) (q (q (w 0x18ac2f1443384b6 0xe401d82d8886b 0x138c1e4842a8dff 0x6dc1c747058952) (w 0x126401e41b78372 0xbd448941b98936 0xc1402983028e37 0x434487803c8607)) (q (w 0x2754182c47303fa 0x1cc620084910c0e 0x1cde01c80370ad1 0x1b723a6c19504ed) (w 0x12ac21646dd8ec2 0x24261cd832c8edb 0x172a4a3c5ef10c5 0x12f43124957880a))))) (q (q (q (q (w 0x26be2f98866930b 0x17a24dfc3530871 0x8ec1584a118a5a 0xfbc459804a9447) (w 0x28ce22985e89167 0x137a547c09f0fdd 0x114c0724aa588fa 0x42c0494abd803e)) (q (w 0x14b422985ea957f 0x81410182648bd7 0x269e4d382b0958b 0x2b260bb809504d1) (w 0x27c13480ad0861 0xbc38c865e9597 0x83410582648cbf 0x2b3e27d8264959b))) (q (q (w 0x12a568c1f103b1 0x74c15846638cc6 0x2b56458860495a7 0x2b5e2ae855f0079) (w 0xaca56cc5ed10cd 0x43c1594adb8272 0x1ace3ab86b295bb 0x170a3abc4050871)) (q (w 0x170256fc5bb07b2 0x1d32570c3e507ae 0x7ac11b4ae3847a 0x2b9e0b781d895cb) (w 0x8da0a8c06702a1 0x19c0aa423780d2 0x54e033815282ab 0xfe211ac0690469)))) (q (q (q (w 0x1ac1fb43f980d6 0xff603583fc87ef 0x28ba1fdc06b07f5 0x1ac20b4a2f8c52) (w 0x2b960348ae4882f 0x20a574c1ed02e9 0x1400e4083800e 0xfbe03183ee803b)) (q (w 0x6a00cc0050031 0x2c19b4005800a 0xcde009834e8037 0x63a1a6c0130699) (w 0x440c5418f8022 0x636008818c8317 0x5b2054c00f0151 0x184115416d8012))) (q (q (w 0x2ae00780aa8457 0x2af21a7c23b12d9 0xa4c2f5496d8526 0x272622689c88bd7) (w 0x23ea454c0111151 0x18e400148fb801e 0xe31f80028c73 0xba31fc65d005d)) (q (w 0x1984017465b8cb6 0x1976334804a805f 0x1ba025c66b0095 0x1a44083406f8cde) (w 0x198634a8158820f 0x17e20acc69302b1 0x1d7c2fc46698ece 0x17e63b185f88cd7)))))) (q (q (q (q (q (w 0x41a337c7230e19 0x1b5c34541078e46 0x1be36b806e8d17 0x1c42330c6d70cc1) (w 0x1da40ac46918ed2 0x19e63b0867882b3 0x19aa349c7610d31 0x1d9439f466b8ec2)) (q (w 0x17e63b285f88d2b 0x19d2329c74f0ca5 0x1d3c34b46758e9e 0x18e63a786388d2f) (w 0x1bd234cc7470d55 0x1d1c31f46ab8e8e 0x19763a3865c8c7f 0x1952025c7190095))) (q (q (w 0x1b3434046558d9a 0xe36680028d03 0x72017c6cd005d 0x3400c401d801a) (w 0x1600680048033 0x6200ec05d0039 0x174002401980ba 0x1b361078ae4800b)) (q (w 0x2ad236bc5051459 0x13a44e846f5880e 0x1c460b384f08e1b 0x1c662a481f10aa1) (w 0x17a2391c39f0659 0x7e40b8473f8a42 0x10720fcc25b04b2 0x923a3c4210232)))) (q (q (q (w 0x13a4288402580ca 0x1d7e09e80be8e9f 0x29d23b0c13d0171 0x16c42a447638806) (w 0x15426447658b5e 0x14c26844c9899a 0x222c522883e899b 0x4e407a4767902a)) (q (w 0xfee1eb83fa8ed3 0x27461f083dd0659 0xf742a8871903ad 0x2b5c2a4471980ae) (w 0x2ad600b81ae945b 0x10f2218c09f0861 0xf841c64abd864e 0x131c02c4ae587ae))) (q (q (w 0xc6c21e4aeb898a 0x2bbe0e8854c95db 0x2bc643c84a11105 0x2bc425284ab10dd) (w 0x17c42f7884695e3 0x2bd615e8a7c95e7 0x2bde41084a1103d 0x2be62448335081d)) (q (w 0x180a57dc5530c05 0x243c19683bf077a 0x2bfe2fb888295fb 0x155c3884b018be2) (w 0x2c1614585e49607 0x138a3e7c7cf00b1 0x178a583c06300be 0xa2c2f34b098a42))))) (q (q (q (q (w 0x1272586c4511617 0x1c043a84b0f8236 0x2c464dd87508e03 0x9e2380c7010ba5) (w 0xfb426d4b138166 0x107258bc481162b 0x198c36c4b19888a 0x2c6e1f485be8db3)) (q (w 0x2c760bf817b114d 0x92258fc0b30875 0x260c4c384f314da 0x1992590c16914db) (w 0x178a591c7d10f46 0xbc3a14b258886 0x122458a4b278ab2 0x1fc4a589e8962b))) (q (q (w 0x2ca64b08af49297 0x2cae2458489119d 0x1932596c57f0a21 0x108c1df803d063a) (w 0x19360fe84010922 0xf4487876908f1 0x1004398864d022e 0x1244303860303fa)) (q (w 0x180c18284748c9b 0x5a448f43058c0e 0x1d263a4857a8e63 0x17c43f1864d10d9) (w 0x91a597cb01053a 0x2cce1618b318102 0xaf459ac1490629 0x16a44c58246966f)))) (q (q (q (w 0x1e452a498b80fe 0x229459586391673 0xcd420a4b3b8cce 0x198c45289f31656) (w 0x81c10581a8967b 0x17403081ae840f 0x11241ad843c967f 0x112c5854b418166)) (q (w 0x2d1616e883e9687 0x2bd25a3c2bd1315 0x2d262e98753130e 0x217a5a5c5f1102a) (w 0x140d54b4d920a 0x2d46329817b169f 0x1e44f9865b119a 0xcd40ee84110102))) (q (q (w 0x180c279847d11aa 0x154c47786a512a2 0x2bd437d86b50d6e 0x114c584888b02d2) (w 0x1eac3c68b4d06ce 0x1f8c15e80c10fc2 0x17c440a8b4b112e 0x180c2ad88949613)) (q (w 0x1adc4a889e908fa 0x2c243fe807f14b6 0x17c42fa88151122 0x2732584cb2f1602) (w 0x5c19988eb1342 0x254435a86eb00fe 0x27a24d0c6b712fe 0xccc1b94b2f9656))))))) (q (q (q (q (q (q (w 0x27cc03b86369697 0x2cac52a840f066a 0x181a03bc663114a 0x17c441546378576) (w 0x10aa584cb09169b 0x112c58f4b5387a2 0xfac2714b55880a 0x2d66036842c96af)) (q (w 0x2d6e09584a91149 0x23125aec7b700b1 0x1c452d4b5f8302 0xb0e1618a0896c3) (w 0x28261a183750f81 0x6aa5b1c10b011d 0x340088b6582d2 0x2da60cb851896cf))) (q (q (w 0x2dae27183a709bd 0x89a5b6c13908f1 0x2042084b6f8576 0x11ca5b9c48b16e3) (w 0x17ec2394b6d96da 0x112c5404b758a92 0x114c39f4a818166 0x1004248841e8e7f)) (q (w 0x2de6222841e96ef 0x10725bdc06d0155 0x137a5bec3ff0882 0x225a5bfc14d0206) (w 0x2e062f888151692 0x22525c1c6530cb5 0x2c245c08b858c5a 0xb8c2d44b098be2)))) (q (q (q (w 0x2e1e18e841c9703 0xc5a5c4c17b09fd 0x2c245a64b8b829e 0x1216242840e9613) (w 0x10ba5c6c02f0ded 0x2cfa5c7c013001e 0x7f416c4b9182d2 0x2e5603c86389727)) (q (w 0x23f62e988fd048d 0x15fc2894b9780fe 0x2e6e03982469733 0x2e76133820904d1) (w 0x2e7e1e7812b1149 0x18925d0c135016d 0x2cb25d1c4c50b36 0x58c4634b2d89ce))) (q (q (w 0x2e9617b82b0918f 0x247413b82f50171 0xb9c3314ba7850a 0xae25d4c267173a) (w 0x1af25d5c2b303de 0x11e2470c26711c2 0x11fc4f44bad81e2 0xb4c1df803c975f)) (q (w 0x1244303860305a2 0xefc3014bb18c9a 0xb4416981b9007a 0x2ed62f988909767) (w 0x180c16a82d71231 0xb5c01e49198c0a 0xd2c4534bb785aa 0x32c186826a9773))))) (q (q (q (q (w 0x1a9434586c5035a 0x5c50d870b0e1e 0x286e0c0809f0692 0x962557caaf0a05) (w 0x5ac2784bbb8116 0x2efe19a88c8977b 0x16443104bc18102 0x2f1614985e69787)) (q (w 0x26841244bc78896 0x2c40a849a182d2 0x2a425e4c0e701c6 0x13fc2a9822507d2) (w 0x23dc27781ad06ee 0x1b044c186a50dd6 0x2a460c082650d7a 0x53c4bac9750629))) (q (q (w 0x2f360b486d49797 0x9225e7ca9d0489 0xba41324bd1881a 0x2f560ea854a97a7) (w 0x2292324c16b0c91 0x18e25ebc8cf0252 0x404208416182c2 0x10425edc10517b3)) (q (w 0x2f6c18a80ff01fa 0xe941d3840e81ff 0x25a423e841097b7 0xb8459b49698bb2) (w 0x25ae4b585d0966f 0x23041344bdd8302 0x2f86053842c97bf 0xcda5f1c34b09f9)))) (q (q (q (w 0x23ec2164be58dc2 0x1b1e31f86c697cf 0x12445f4c4010845 0x174c52c842e97d7) (w 0xcc41d3837097db 0x15ce2b98662874f 0x2b2a5f7c1990a31 0x1fc4d04acb8692)) (q (w 0x2fc62508a4a9343 0x17a25f9c94513d1 0x4bc05f4bf58a46 0x282e16e8a0a97ef) (w 0x2cc252cca5913c5 0x8841834b31858e 0x2fee10b854a97f3 0xae25c1cb830031))) (q (q (w 0xb141234bfd83aa 0xb1c0a6897497ff 0x1be03c806e92eb 0xc4a600c1930a2d) (w 0xb1412281df83be 0x301631a818c9807 0xfba603c2f90561 0xc4a604c4e50796)) (q (w 0x55c12242038406 0x80e10482029817 0x30360a7807f018d 0x1892607c21d0335) (w 0x16bc3114c1185ee 0xf942a44c138c4a 0x152260bc473182b 0x10b260cc39d0b06)))))) (q (q (q (q (q (w 0x18a43114c1b8942 0x11f457d84ee983b 0x30860bb81c4983f 0x2fee0cd821f17f5) (w 0x9fa611c553179d 0xb6c3114c25816a 0x8a40b381a8984f 0x30a6250842a8453)) (q (w 0x5a44aa4c2b8692 0x30b609a80b892ab 0x259a617c6290c41 0x16545ea49678c52) (w 0x27c0634c3189ce 0x30d60b182489867 0x30de0b3815d1191 0x81c27f4c3989e2))) (q (q (w 0x78c467420782fe 0x30ee58e88a50352 0x30f621783cf0859 0x30dc61c82071875) (w 0x231e19a88c69873 0x2a8261dc4ab09b5 0xa3c0b84aa18956 0x146261fc25904ba)) (q (w 0x3da620c4e70b22 0x7b40eb4c43821e 0x311e22780e0988b 0x23a624c32f13c9) (w 0x43c15a4c4b889e 0x18dc1234c4d8236 0x2cbc328801c8c6f 0x1fc0a78bff019a)))) (q (q (q (w 0x313e02d8773165f 0x314630482bb0631 0x100421584a10f9d 0x314e027804d00a2) (w 0x23a62ac2390ec5 0xc941c54c57822e 0x53424584de98b3 0x268e4d1841098b7)) (q (w 0x3da62ec08118b6 0xd542884c5f811a 0x318e09e80b698c3 0x144a632c7bb00b1) (w 0x31a628f8c678326 0xb5e45882d70c0d 0x181c30182d31301 0x31b611d8bba98d7))) (q (q (w 0x31be1e0811b0079 0x31c61ff84430839 0x31ce14782910041 0xb3616582cd0079) (w 0x9e263ac23b04ae 0x2d3a607c27b181e 0x2ee4331815d0c9e 0x1a9427f8349159a)) (q (w 0x994093875911ee 0x230413480a5013e 0xb3c5114b4f8ea2 0x31de14485e49447) (w 0x275c57a4c798a52 0x14ac3ed49d782d2 0x31ee45a83490f86 0x1f3a63ec08b083d))))) (q (q (q (q (w 0x13402884010bde 0x1f3a63fc41f009e 0xc7c23f8c8188e6 0x1b44197831d081e) (w 0x13402887c70856 0xb3c5b14c83809e 0xd430489d51132 0x154c2f787cf0066)) (q (w 0x13c026805109de 0x3042e787531306 0xcbc368842a9133 0x13446418c7f1132) (w 0x182c213804d00a2 0x1d444d88753128a 0x1dac07048998b9e 0x1eea3b5c06700ca))) (q (q (w 0x1ecc1438c7b11f6 0xcbc54984f302d2 0xd241a586d10f86 0x292404a80e51376) (w 0x320c3b5808b16ba 0x13c3b988990f5e 0x1344033806500b6 0x109c3058051009a)) (q (w 0x26c43a989451306 0x21425585cf0ea2 0x194380838c8da3 0x1f4a380c4ab00d6) (w 0x1c0636887010cb2 0x3923b5c4ab1491 0x1fc5534899817e 0x19c032841300e2)))) (q (q (q (w 0x153c15386089527 0x13bc18e855308f2 0x1f5c200841d065e 0x17c42f687cf0f7e) (w 0x13c02680510bde 0x1f4c27389f8954f 0x56c31d46d18da2 0x8e42f889170f7e)) (q (w 0x3843d7809f0f76 0x104c54980710f6e 0x25403380650666 0x2a4c55387c69527) (w 0x173c3a98983128a 0x1dac38087c3010a 0xa0c07246d18da2 0x382380c06700ca))) (q (q (w 0x56c03881c31592 0x19c032891f048e 0x23043a9898700d2 0x1c1a3b5c5d10ea2) (w 0x267c3e54a939306 0x26c44f14aa7839a 0x187c392849f1593 0x154c2d587cb09de)) (q (w 0x1f1c1998603039a 0x1f4c3e18321083a 0x17143ed89910a4e 0x27e263dc5e30a0a) (w 0x1f8c28286030ab6 0x13ac2b44c7b98f6 0xcc01a8c7b0c06 0x2aec3e540358a0a)))))))) (q (q (q (q (q (q (q (w 0x31ee2e2849f0956 0xd456186270fc5 0x31fe15d824a806b 0x2862642c3270711) (w 0x28663ed84e70a36 0x14431681cd0621 0x1f6c0358069009e 0x18b42e143119432)) (q (w 0x1f6c03580690a7e 0x321e2ad85bc8a7f 0x1ac03483110a7e 0x1a464343118fb6) (w 0x256454b453f80d6 0xd2429f856b0b02 0xd418887cb133e 0xc4650c87d30fb6))) (q (q (w 0x176c28285ab0c05 0x28a43ed8311006a 0xd42ed806b00d2 0x27ba188c7db0622) (w 0x1f2c3eb87db039a 0x1f6c01a8311133e 0x1f0c2938c84806b 0x1ac0328321006a)) (q (w 0x13ac31940358fb6 0x127c2508c808623 0x27be37983ee92b3 0x3f450ccb8d07dd) (w 0x28a652c85ce81fb 0x1ac032832714b9 0xc4420e4a59865e 0xc4604285c50846)))) (q (q (q (w 0xc4252ec55313c9 0x13ac03a43118642 0x1d4c4c184f1171b 0xd43ef8c818b9e) (w 0x20403c88c8990b 0x58c2078413075e 0x16c3b984ed03ce 0x173c3a989450f1e)) (q (w 0xd43ef83110f8e 0x321e0f183129193 0xd43ef88c9123d 0x2142a986090576) (w 0x1efc2fa8ac09193 0x2142a98609059e 0x321446487b7190a 0xc840358065070e))) (q (q (w 0x82c5eb48c9864e 0x140c21783a70206 0x79c207841309fa 0x279c199834913c6) (w 0x24a446487c3122e 0x251437588f71362 0x1d4c3ac87511306 0x16c3b987cb0b9e)) (q (w 0x1f7c18887c70f1e 0xc9c21f43a7806a 0x127c1d385c5012a 0x1f8c30985a89193) (w 0x11243d787db0c96 0x2142a986090576 0x2f5e32587da9583 0x154c5608c7b0fc6))))) (q (q (q (q (w 0x154c5eb4c7b810a 0x4ac092831497af 0x49604286090576 0x5fc001801d1429) (w 0x1ebc0928667030a 0x1b8c37084490caa 0xd0c1e7834d0872 0x16c3b98c7b09fa)) (q (w 0xe9c21385c50f1e 0x25fc3ac88f7093e 0x173c3ae863d0eb6 0xc443e383671192) (w 0xd43ef86d50aa6 0xd0c56084388007 0x1b54001850309fe 0x23dc24f83a70b8a))) (q (q (w 0x173c3ae863d0eb2 0xe9a001c0350fbe 0x173c3ae863d18f6 0x10e2092c0350fbe) (w 0x13f41a186e3971a 0x127c1d385c5024a 0x1f7c2e7875911ee 0x1f1a092c003006a)) (q (w 0x13bc5c6831114b2 0x1d4c4c18003024a 0xe01a87df0b9e 0x1f0c48b83270dc5) (w 0x173c3a989830006 0x1f7c18887c70b8a 0xe24f83a7006a 0x4961d385c51575)))) (q (q (q (w 0x1ac0328327070d 0x12f43e746e38642 0x2e0453287e308fe 0x2e5c3db82cf0f7e) (w 0x13c02680510f5e 0x1d7431e8003074e 0x1f7c18887c70b9e 0x29ea001c2bb006a)) (q (w 0x192c3f148c9859e 0x99c3b5852f05d2 0x23245ae81690f66 0xaec00180b30f76) (w 0x10f42a980950c12 0x1f0c193891713ce 0x1d444c188c10dc6 0x13402885cf0ea6))) (q (q (w 0x1f1c04285c5009e 0xd43ef84f90622 0x1f7c6408125074e 0x2b0c3f18bd7006a) (w 0x13a43e94003810a 0x255c3e740038006 0xd63df823d0bde 0x146428881b50a6d)) (q (w 0xc461cf8472824b 0x10b21d3c3d316a5 0x17a2371c09d096e 0x6740df476b8516) (w 0x156c30148c98a46 0x17b43eb862d142b 0xc4252cc7db0a0a 0x1f3c04287cb080a)))))) (q (q (q (q (q (w 0x17bc24f84ab0fae 0x13402886150bda 0x22dc3dd82e9009e 0x296652c88b78fbe) (w 0x147c289817717a5 0x156c55c4a7b8006 0x1442f787cf0006 0x15b43eb804d009e)) (q (w 0x1d444608a7b0fa6 0x1f6c52c856b0ba2 0x18b42e04a7b8f76 0x15ac53d87df0a52) (w 0x1ac03487db14b2 0x18b446287de94b3 0xba40c087db14ce 0x29ee3dd8a590f66))) (q (q (w 0x1f5c167855b0c11 0x2ae62f885ed0f7e 0x5a45e68b6f123d 0x1340288ab916ba) (w 0x29643d98085009e 0x1f6a55cc7df0fb6 0x15ac55c8abb94be 0x299a53dca7b0fa6)) (q (w 0x27e2533c7db0c5a 0x27e63ed8a5f0afe 0x13fc39d86c517a5 0x27e445b4a5f8302) (w 0x1ecc53d8a5f0fa6 0x255a45bc7bb14b2 0x1efc3e787cb047a 0x18542f885ef0956)))) (q (q (q (w 0x13c026805114b3 0x2c243df4a7b8006 0x1f7a55cc23d0472 0x1dbc4bc85d113f2) (w 0x29624bcc8b714f6 0x1442e78751127e 0x22dc001804f009a 0x1442f8803493f3)) (q (w 0xd6001804f009a 0x1f1c252847f09bd 0x14420283ff0f9e 0x1ca252cc04f009a) (w 0xd445b4a7b8006 0x122461c8c4e806b 0x1ebc38e86e30132 0x320c48e845316ba))) (q (q (w 0x102c3b6809518b6 0x13c026877300a2 0x141445b878f00b6 0x1f6a04cc7c30956) (w 0x1f4c04c87c71392 0x14402684d10f96 0xd2c0bb87c30c16 0x1c844d684fd09fe)) (q (w 0x1a8c35987090e6a 0x1dc437386fd0d0e 0x1f2c25586150ede 0x1f4c4fc87df006a) (w 0x10043e7409992f2 0x13402885ef0b96 0x1f3a3b8c003009e 0x13402885ef0812))))) (q (q (q (q (w 0x8f400185cb009e 0x26417187bf116e 0x14fc2a98a728133 0x1f7c03580690b7a) (w 0x2ae43b88454923b 0x182c48e851f0a3a 0x109c45b80990ad6 0x123b8c7df0da2)) (q (w 0x1dc43ed491d8ca2 0x17c453d87be8ee3 0x12bc5ab4979916e 0x53c52c89789393) (w 0x27e60b4893692f3 0xa0c1438b5d0f66 0x134028807101be 0x22dc0338065009e))) (q (q (w 0x1d4c4a284130666 0x6a252cc3330b9e 0x29643e34a73861a 0x2ae60f0822a94b3) (w 0xd63b880350f95 0x1dc61d682c7164d 0x5a45e684f30496 0xa1c5ae8bff0f66)) (q (w 0x384072870100e2 0x13c026877300a2 0x260c033806500b6 0x2b062e78753130e) (w 0x11242228a590f85 0x2b0445b80b30fbe 0x15b43ef88b70166 0x22de04c80350fa6)))) (q (q (q (w 0x29661d783a909c9 0x2b060f181e90631 0x1c8445b89790f5d 0x22de3ef85cf0eb6) (w 0x12244bcc33512b5 0xd243e1844f0f8e 0x2dac0a787af0856 0x1d6c39087511362)) (q (w 0x8a43d94ac38b9e 0x13ec1a487c30a56 0x52433189f30856 0x1e3c02d8773029a) (w 0x1ecc1148b2a96a7 0x113c29586f30f8e 0x278c27d87c307de 0x16c3b987af0856))) (q (q (w 0x2b0c5a984e309be 0x1a943a889b10da2 0x15b43eb853f0eb2 0x15dc2bc87db0ad6) (w 0x173c3ad87210132 0x12ac3ef80350fa6 0x198a5abc8b70f96 0xd9c1f786f10dc6)) (q (w 0x138c5ab80c108b6 0x12ac3688ac316a6 0x1e3c02d88b70f96 0x1f6c29f85790aee) (w 0x2642b5856d0fae 0x1d444d887590d4a 0x1f4c2e7875b0e42 0x26201ac7df006a))))))) (q (q (q (q (q (w 0x1f4a29fc03514ce 0x15ac01a853f1576 0x8e42e540358132 0x14fe4b182688133) (w 0x108a368c403083d 0x56c36a46e38c66 0x258e2c389bc916f 0x1f6a4dec6270bc5)) (q (w 0xc01a87e312c6 0xaec12c496382ee 0x18f4063831500e2 0x53c3ad875d12fe) (w 0x25413b82db0ba6 0x254e0bb89530502 0x283e16d82f7141d 0x3dc05c840514f5))) (q (q (w 0xc543df82bb0566 0x3040268031141a 0xd43f18a0f029e 0x196c0b584f294cf) (w 0x1dcc2718b6b06de 0x285c115436f80b6 0xbc415e8a030632 0x1aa4364836f0256)) (q (w 0x8240c786930d3a 0x25406588dd14ce 0x1c8431e8a0f04fe 0x1d744c1898712fe) (w 0x53c2ec87530eb6 0x1f0c130817709f2 0x2d7401a87e312c6 0x13c02687b312a6)))) (q (q (q (w 0x18d40c5418f80a2 0x18f45cd8c0b0406 0x174c3a9875d130e 0x8f45ae87bf057a) (w 0x1dcc028818f0472 0x9843c7804f009a 0x2d7457a87be831f 0x1340288239047a)) (q (w 0x18a4303436f809e 0xb6c18a82bb0fb6 0x32c04a836f04fe 0x1d744c3897f0c7a) (w 0x53c2ec87530eb6 0xd43f18177010a 0x258c3e1818f002e 0xc4a78512831f))) (q (q (w 0x63e0c787df02ee 0x63c1b7c5870fb5 0x1f8a0c7c0350fc6 0x13c231ac03506de) (w 0x314c3e5469382ae 0x135c065469d87fe 0x229a354c09f0862 0x16c3b9809b012e)) (q (w 0xdd41f58a070f1e 0x1d643ad86eb12fe 0x5e40be80170baa 0x147c28d87b30fbe) (w 0x146428983430fb6 0x1f0c0bb80030c6a 0x5f60c787bb12c6 0x1f2a0c7c8df00e9))))) (q (q (q (w 0x25fc1ba86a906c2 0x1d443ad86eb1362 0xd0c00b85d50eb2 0x5a404c87b68c6b) (w 0x1a944d881ab0d3a 0xc2ea87590ea2 0x2140c7841c8d53 0xccc35487c6831f)) (q (w 0x18d43dd892d0686 0x5f600b817d0686 0x8e40c7c403031d 0x5a419787c70f6e) (w 0x154c27884ef13ce 0x170428f87b30b7e 0x1ac01a87e30b0e 0x132c30f463580d2))) (q (q (w 0x23fc31a81988d53 0x147c3d9817d0a32 0x1ac034804f0b82 0x28c43ef85870006) (w 0x13c20bec0350fc6 0x18a40be4635942e 0x5f63ed80350fc6 0xcec364c6e30839)) (w 0x6e38806 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1859729),(2,145140366901257),(12,145138219417609),(13,1459212463857270853),(14,145140367032329),(18,13423149193),(23,15089778950057228369924),(26,1187967),(37,14942214005766452543494),(55,15975263202939601338387),(58,128657424261157),(59,462804125310110506023558033732995158949892),(65,10182836931263069331474),(66,1810577),(76,124258908299445),(84,10256632915856673923090),(85,10256777031044749778962),(86,2810167),(94,65289927187904618030112904),(98,136904835408017),(126,1643068319514160925663707067973636),(127,1531399800871174173),(131,129660688624812113319378964),(146,614090803816416128958354473145),(163,1585318751249883161),(168,10805821596),(169,10805821592),(170,10805805208),(172,1878024136908111907),(176,14646917476850788777988),(178,169328347815977),(182,10773132750418941878306),(190,127003324391449),(197,10846928735012546469922),(198,10847144907794660253730),(199,8523355136538528849957),(219,65289669010055928265121957),(220,121510330466448),(230,140204444623063),(239,1441185969645920293),(252,828761849185239188),(257,175925887361063),(259,13209201878893743906852),(275,14765490285),(276,162730741145638),(277,1369121227842879528),(282,97318457409704),(283,131953275027628),(294,1153058409979224233),(313,170428262178854),(353,1387141124380139545),(358,918838240383246480),(363,9445800448058358931600),(385,139650796044470),(386,9445732885817544294544),(392,1058467972988494034),(405,15772377266),(411,1468229558850879559),(419,1612349146651025481),(422,1468220762757857351),(423,104466155479194),(436,12986931216838931570757),(439,140203773452433),(449,1071986469458731210),(467,188023938146383),(503,1513254010252525640),(507,114912791199944),(508,131955422773452),(509,131956362322120),(510,131955422757064),(523,130306155331784),(536,12617996332615760011289),(537,7822248249102035091608),(538,1148554810352271576),(561,544986138151395353),(578,1531273906789916740),(601,1540287703517159503),(612,139652943790294),(614,1144036915261587631),(634,1121517267924459668),(635,119858982117430),(640,27649736740),(642,16711917713),(671,2029326516585909895176),(682,195720251088973),(697,963155738054457713162245505030),(724,175926021685273),(729,128657491050555),(757,1153058407294771353),(764,1769983929903431738),(792,129207314604213),(793,128657424294033),(794,1603457396452466720),(795,1387249437482852372),(796,1787947744971767812),(797,842272648067317908),(798,3547457),(799,14794631044877875544068),(800,15089787958356128956422),(801,229254349103177),(802,59379332751380),(803,102266661855284),(804,20669964333),(805,140203907711196),(806,1153041915425800336),(809,3252489),(810,3350793),(811,170428262178838),(812,128108608430225),(813,14610163604140780027908),(814,14794640053176776130566),(815,14942204997467551956996),(816,1950081730946039843),(817,14351918195407746891782),(818,1582216129875072045039775274549252),(819,14610172612439680614406),(820,1819523525804507194),(821,1751969531393949754),(822,1085497815008977040),(823,3514711),(825,4058770141606545268804),(826,3252501),(828,3186967),(830,1396163717200535577),(832,3350807),(834,193520355475481),(835,3449113),(836,140203907711164),(837,3547417),(838,3186971),(839,3219739),(840,3416411),(841,195720317820963),(842,3219821),(843,3252517),(844,3285297),(846,1540348184710225990),(849,3449129),(850,3481897),(851,3547433),(852,77380661366790431497109662),(853,3285329),(856,126456320319590),(857,3449141),(860,103916332368027),(861,1040453574143418569),(863,3449143),(866,3547447),(867,11695578040494670872580),(868,8634067135526174490769),(870,16107577515),(871,2629943),(872,120960776315028),(874,8121057316),(875,136905372827793),(876,11990734953972924284934),(878,3187015),(880,3252551),(881,1053963273379586193),(883,3449189),(884,3449161),(885,3481929),(886,981894675970039877),(890,8523395679380804190360),(893,59377654865961),(894,3449173),(895,112712626946228),(896,7969817698090406297745),(898,1585455091161882656),(900,3449175),(902,8892375605649576738984),(904,195720317870121),(908,8781708649257959547066),(909,8818439988574923710608),(910,423388948212391961),(912,3514721),(913,8670987648569892716740),(915,69520613784884556629188649),(916,124258908332215),(917,119860995194939),(920,66524480446505),(922,3449191),(923,131957302050973),(927,1121523314298650777),(931,972894631594852509),(932,14905469169396917846062),(934,8523251547150365376681),(935,130857454854342),(938,50583239729188),(939,999919528296767686),(943,122609909285015),(944,122609909039255),(945,15772328114),(946,9482711950605160300746),(947,108208232837426736717086790),(948,122608030023835),(949,1121523865061089433),(950,188025011888150),(952,269902967644358118490337574916),(957,983045),(999,981897980142665818),(1100,534854781291855223646099546248),(1101,7969952822025031950489),(1102,8560329690579088072873),(1103,7969961829224420925593),(1104,108207052178267416849866790),(1105,130857723322565),(1106,14462598659850004201478),(1108,255039224175588326885526994948),(1109,8338914725097725542596),(1110,8338914725097725567172),(1111,999919527893983386),(1112,130307899752592),(1113,200569863221943473470368251910),(1114,66527366266918),(1115,11073953900),(1116,2809977),(1117,66526762426438),(1118,140204444598462),(1119,140204444598494),(1120,3383607),(1121,3088695),(1122,66524614680614),(1123,1724175668055445663579429754945540),(1124,5050896926984876032615944146944136),(1125,129758144454826),(1126,1751918947952803844),(1127,14499483139698522718212),(1128,140204444467390),(1129,1067482316988178576),(1130,121510733119632),(1131,2810197),(1132,50583239688228),(1133,1531274456545533971),(1134,1261037034668236822),(1135,129208120131762),(1136,2287666511357753344020),(1137,1148540515224240272),(1138,3468402264857574031380),(1139,28413151353713248679927833),(1140,1396172513494884393),(1141,186923151433801),(1142,1396163717401862169),(1143,3481957),(1144,25300926532),(1145,1148548761293119647),(1146,186926976696405),(1147,3481959),(1148,2941239),(1149,255041945107304749733985255428),(1150,66524480446484),(1152,140203907727582),(1153,140203907596495),(1154,382846104527872041),(1155,23892369444),(1156,8670987643621889065156),(1157,7010609527555657932954),(1158,8191345281054270775475),(1159,17181548747),(1160,1148554810352320734),(1161,1076469725167599760),(1162,1121518367436087446),(1163,195718774595620),(1164,1153051260200853648),(1165,3383655),(1166,215509111078921),(1167,66524480446500),(1168,1148550411701772433),(1169,968391031363518614),(1170,12064521930267762491398),(1171,210562785665094),(1172,1612476689999913039),(1173,2433145),(1175,27984953380),(1176,20669964293),(1177,20671004677),(1178,3088681),(1179,8120729636),(1180,991237),(1181,9408825884121859932310),(1182,66527836299334),(1183,3383679),(1184,116560715669588),(1185,1121523865061073065),(1186,3416405),(1187,119860995547220),(1188,414377899861647401),(1189,414377898519330841),(1190,2924885),(1192,3514709),(1194,66524010586132),(1195,124259512541362),(1196,544757093492065470148466434135),(1197,66526628192324),(1198,3547445),(1199,8080642293666678038678),(1200,2548021),(1202,22817710085),(1203,140203907670206),(1204,121504155738132),(1205,66527836299302),(1206,9187383865151929393302),(1207,1058466873409683610),(1208,1585317652476911648),(1209,1144036913717887150),(1210,66524614664221),(1211,3088705),(1212,66526628192333),(1213,8117540287063797637321),(1214,1153058409979502793),(1215,3514649),(1216,132507057225872),(1217,3416421),(1218,1148548761561784510),(1219,3416373),(1220,2302073),(1221,382840057213919257),(1222,1153058408301519029),(1223,196825936937063),(1224,1153058409979633880),(1225,2891897),(1226,927846537807249552),(1227,1153061707843297487),(1228,1148521271623344282),(1229,2916357),(1230,204805),(1231,9187564044874977255511),(1232,382846104058011673),(1233,194069977014292),(1234,153933305774088),(1235,71939794188723605458084010),(1236,66526158290964),(1237,8120606725),(1238,1612349146651091017),(1239,128657088274516),(1240,3383639),(1241,3984960624771434192937),(1242,1148554810352296158),(1243,1121523864993988761),(1244,1582161660512826952449269436645382),(1245,227055460081734),(1246,140204444549336),(1247,999917878962176201),(1248,1153058409375244441),(1249,1153058408301502617),(1250,8781695141208057831625),(1251,8191340772507713487006),(1252,1585336893124976672),(1253,9372067505057135509588),(1254,10330505466592283009044),(1255,77380144830941916288123055),(1256,1017936125426786500),(1257,1153054010053722256),(1258,999920078253891738),(1259,59377587757097),(1260,15168266418),(1261,119860996030548),(1262,59379802611785),(1263,1387155418501259289),(1264,1585317652476911696),(1265,1540287703718486089),(1266,8121057348),(1267,195720318197833),(1268,1531274456545533977),(1269,1612349146650828835),(1270,1603391428238344277),(1271,1765455589385273416),(1272,999919528095400138),(1273,14315015698961427202052),(1274,1612349146650828841),(1275,8781690634857973596329),(1276,66525017317417),(1277,17249067153),(1278,1531270607113986073),(1279,23892697124),(1280,3800452668132514504777),(1281,169328750534692),(1282,170430141227039),(1283,153933305790472),(1284,12101964941685715771400),(1285,1441184320042999840),(1286,1441185969578876953),(1288,1121515067961442473),(1289,175925551824927),(1290,140753663516892),(1292,200569863221943472370722406404),(1293,3800421132487614603289),(1294,1582216129875072058551673668288516),(1295,175925887369241),(1296,169328347684884),(1297,104466155479210),(1298,756684459239505973),(1299,128657222451259),(1300,544992186069606473),(1301,15839494205),(1302,72846562340430664325890192),(1303,140203907702929),(1305,1121523864054464665),(1306,66526158331940),(1307,43826697249820601424748565),(1308,28412966877251568434323481),(1309,1387155418031357977),(1310,9408767324130752315536),(1311,2547993),(1312,17249018001),(1313,1860038328989442073),(1314,1612345296145539113),(1315,116560313360529),(1316,66526762426390),(1317,1540282755446136857),(1318,414377898989232148),(1319,414377898989232153),(1320,25234964625),(1321,1121498024188715062),(1322,66526628192276),(1323,23892697156),(1324,193521361985568),(1325,169328347783188),(1326,15905792068),(1327,572017632728244265),(1328,423388948346626073),(1329,195717633581097),(1330,66526762467353),(1332,195720317935657),(1333,130857723322570),(1334,15385557452105359728676),(1335,1153058408234393753),(1336,9150544428997608276117),(1337,10920756240955117699105),(1338,15772303538),(1339,17180762173),(1340,65289853518029061671321752),(1342,169328817643561),(1343,1121513417351569553),(1344,9187446923243293974664),(1345,855787295844245658),(1346,5152326321881675633144491138433198),(1347,8707921670763829485747),(1348,170434436251703),(1349,23892369516),(1350,8191340775257029468319),(1351,7822104082230603603991),(1352,5192893576766296567813323763294216),(1353,2924887),(1354,193520221159449),(1355,495452590168531014),(1356,495452590168531017),(1357,6287802019077125167707374898692100),(1358,17181802557),(1359,66526628192329),(1360,69824827285529),(1361,999917878962200774),(1362,193528878317600),(1363,9408961006405942976657),(1364,12544740843207143424058),(1365,1017928976990388404),(1366,1153061708312830127),(1367,188573156950054),(1368,140203907670238),(1369,1153061708111864030),(1370,10920801280799883427865),(1371,1153061708514156719),(1372,1369127825113989160),(1374,1022435877099028630),(1375,116560313409685),(1376,175929175679008),(1378,170427993694255),(1379,14094524594),(1380,1860043277261791305),(1381,31133308234815862091333657),(1382,170431751839791),(1383,11437481281888174194743),(1384,130307832791211),(1385,8670825501939333480621),(1386,1153050709840855184),(1387,1085497818096042128),(1388,128657088569428),(1389,8228103644170304241823),(1390,8154316667875466035357),(1391,9445818463007429746864),(1392,9445818460807802511536),(1393,8523251548799699968169),(1394,8560293671679284551816),(1395,8633891473697612832933),(1396,12080996517),(1397,1148540514955804816),(1398,972895731106488470),(1399,8781713157803979694253),(1400,139652608213087),(1401,14631256191),(1402,169328750534697),(1403,981902378591313972),(1404,22817710157),(1405,17181671533),(1406,1153045763515326662),(1407,139652607492155),(1408,17047437371),(1409,195720250761257),(1410,1153058409375260825),(1411,23623090193),(1412,139650057699387),(1413,1153058408301519001),(1414,1153058408100192409),(1415,995415378645057725),(1416,207264250781766),(1417,7932955736791659724953),(1418,1585318751585804361),(1419,1585318751988457545),(1420,8117535783464170193049),(1421,9445818464107209556049),(1422,2089281320215179205195035031158788),(1423,8191327264458147291289),(1424,15385557452105359728681),(1425,4665206772184756009858194104090628),(1426,1153058409375523029),(1427,32947139636540034250833924),(1428,170978017976361),(1429,14499559723433250127876),(1430,1085496718383702214),(1431,56498437496288963642952000015119286276),(1432,169330495365149),(1433,1387155418434150429),(1434,175926021685279),(1435,175925820301343),(1436,544986138151395347),(1437,164710790219348615680687848509619228950532),(1438,462798143642073377909074563627525817286660),(1439,162730472669201),(1440,8523364151435908800665),(1441,1153058408234410137),(1442,1144014369366466619),(1443,382840057146810393),(1444,66524413337641),(1445,1477227411921223688),(1446,139650056806452),(1447,513162924891983709318919015405555116195844),(1448,983013855503596981728575774744),(1450,9187478468235586101401),(1452,1540282755445858323),(1453,118478235595455469220659206),(1454,927840490963058740),(1455,544992183921860649),(1456,169334790332457),(1457,98966449619093),(1458,1333094629511577608),(1459,162731278016519),(1460,8781690634857772146863),(1461,193520355352608),(1462,990912328639266975),(1464,1531274456545533981),(1465,186922681409565),(1466,636373119949940181953809105098),(1467,120411020501140),(1468,8117535783464169840788),(1469,10256777031044749778965),(1470,990910129817329860),(1471,193520354959381),(1473,188180185631259202587132502020),(1474,141304291860606),(1475,990910679573217483),(1476,1612349146650714147),(1477,175926021586969),(1479,22951944199),(1480,162731278016529),(1481,1067457028019355804),(1482,119989023781953949571006468),(1483,544982288182976537),(1484,8892389116999288766630),(1485,1387141674135920659),(1486,170427993677846),(1487,118478235523397875182731270),(1488,100065961246871),(1489,1148544913002586302),(1490,9408686257138436554922),(1491,616558823995375301377540800664),(1492,117579473290159396143366150),(1493,855786745484386458),(1494,8117553796212875288733),(1495,1531273906789720089),(1496,1153041915425890448),(1497,9445692340774500786320),(1498,139653681234011),(1499,112162871091344),(1500,17115575191167699038926681480905146372),(1501,7859159753297432559769),(1502,195720317935661),(1503,1724175665335251888982071854546948),(1504,14124447072712326717601454937149063172),(1505,1153061708111863998),(1506,1153058408301404313),(1507,1153058408234295449),(1508,65289927187889774153334920),(1509,66524614721561),(1510,66527701671977),(1511,1387249438556594212),(1512,11363613230904304377892),(1513,170432825581606),(1514,8781713157805590405295),(1516,1531274456545599517),(1517,186922681638989),(1518,544996034964021289),(1519,227052842434582),(1520,1540282755446136863),(1521,1612349146651091023),(1522,1787985132394184775),(1523,6936839128509930919050210349023236),(1524,990912328840544404),(1525,120410819035284),(1526,66526292525078),(1527,71939609680754869359984808),(1528,1540281106178695193),(1529,1878051627853062169),(1530,1121523315305283753),(1531,117659959304343),(1532,1144045709810909342),(1533,8707921675162345603239),(1534,8670825501388973662362),(1536,8781695141206178521257),(1537,1441321209710420013),(1538,252553672137058329290067722244),(1539,9408686257138100986026),(1540,106397868765997447428767776),(1542,1261054628464893974),(1543,8486331036855090610326),(1544,1148548761762881719),(1545,1148550411768807614),(1546,8707921672963121340618),(1547,584378731273521082861757259978),(1548,8892393622247847977167),(1549,188022595969046),(1550,140203907596478),(1551,195730250375236),(1552,8560118005452407636007),(1553,1387249430033768484),(1554,7932955736241568268447),(1555,140754602934335),(1556,188022595969094),(1557,1540287703517159497),(1558,117658147291287),(1559,140203907727550),(1560,1062978720179380399),(1561,10330568524683647590420),(1562,169328347734036),(1563,188179278826214023874459254788),(1564,32705069070835729072779641385776788362992352804868),(1565,1585336893997506640),(1566,188022327468054),(1567,9187325324955051458708),(1568,1148547113099509926),(1569,121510665896091),(1570,102266259726501),(1571,64382716206256697879199880),(1572,13221437548),(1573,8006846305223574782101),(1574,995399983804268701),(1576,1441281637894979616),(1578,129206911951029),(1579,103915929665685),(1580,8560262143732711194760),(1581,193520355418141),(1582,423388948212391965),(1583,8043739782374401204373),(1584,1071984270166999241),(1585,122607761555607),(1586,927841590474686518),(1587,8781695141208057569449),(1588,8892402627248079102121),(1589,1153054010523476112),(1590,7859159754946901352601),(1591,1067474620406661264),(1592,1121517267924459716),(1593,1121498024188706953),(1594,7527113856371033145488),(1595,1153058409375260841),(1596,1153058409979240617),(1598,8117540287063797440665),(1599,1387212592636002324),(1603,1441211808303513645)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2108301,get4 s2108301 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2108301 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7e2453c00318c1 0x229a47fc239050a 0x1f0c01a87e306de 0x5f43e1865902fa) (w 0xc94191895882fb 0x13402887cb0856 0x29521b7c343009e 0x3142f2465988fe)) (q (w 0x10d429389ec818b 0x28bc36b8aa70aa6 0x192a36bc0350fc6 0x1f8c4f388a78aa6) (w 0x24b63e387db006a 0x229e01a88a70fc5 0x5740d18a371349 0xd0c3d985030e22))) (q (q (w 0xcbc1c783870a56 0x229c27884ef00ea 0x1ac032892d0f86 0x23dc51787d70aaa) (w 0x17543ad897f0eb2 0x5f43e986d70fbe 0x1f1c3ed80350fc6 0x28bc37141a3810a)) (q (w 0x1b5e04280350fc6 0x128430f856b1531 0x10043e587cf0996 0x13bc19786c907fe) (w 0x180c2a986d70f86 0x1440428a2f0c52 0xd43f1804f009a 0x68c3ed817d0fa6)))) (q (q (q (w 0xc64102822a8347 0x8ec2e546d7862a 0x1f8c3138a508dc7 0x68c4778759006a) (w 0x1f2c5dc84308f9f 0x1c403f87c709ea 0xa243dd82e7048e 0x16c3b98163018a)) (q (w 0x26c40be87d30f1e 0x25745cd87cf0e4a 0x5a43d981a30e5e 0x1340288b5d048a) (w 0xc64102895d009e 0xc5416d8623093e 0x53c04286070576 0x173c3ef872f0c7a))) (q (q (w 0x1f8c0d188ef0eb2 0x179202dc7cf006a 0x1efc2d582dd14a6 0x188402d82cf0fb6) (w 0xaec0a7831505b6 0x173c3ef86030c0e 0x23bc3ac872f0c7a 0x1f8c04287cf0346)) (q (w 0xd243e5405b806a 0x1f1c364869d07fe 0x154c27789e7065e 0x1d4c4c180850c06) (w 0x28bc2e787511362 0x1c02062c0350fc6 0x6043db87bb0166 0x14ac28187b314d2))))) (q (q (q (q (w 0xe1c1c7834306de 0x13bc278832f00ea 0x3143e186030aa6 0x1d444c188f71362) (w 0x1942e787530eb2 0x21402d87af00d6 0x31601a87e3145e 0x1d420e85c9031d)) (q (w 0x279c278832f0f8e 0x17443a9898309de 0x16fc2a98a2f010a 0x1f0c034806b0b0e) (w 0xd43f189210a3a 0x1ae3ed80c50fa6 0x1f7a03ac65f0cd1 0x101449d406b80d6))) (q (q (w 0x316045825c810b 0x1aa0bec6c70591 0x1ae01a87e313f6 0x1aa0c7c2cf0c11) (w 0x8f416c86071482 0x141401980310472 0x23240e4403180d6 0x1a4032804f0526)) (q (w 0x2894035805b0f5e 0x2d74018803302ea 0x154c028804f009a 0x189c30382bb0c06) (w 0x1ac28280350fc6 0x39c22580be8067 0x19c032804d01be 0x1ac01982910062)))) (q (q (q (w 0x1f0a018c05b0f5e 0x29fc3e384530c8a 0x1c402d87af00d6 0x270a027c0330062) (w 0x16c3d7804f0c4e 0xcc01a87e300d6 0xcc0188251044e 0x1aa2018c06b0a0a)) (q (w 0x291c2f184010b56 0x172c02680510c66 0x141430180310006 0x1f8c3ed81cd145e) (w 0x382001c06b006a 0xc4cf8b0b017e 0x1ebc0338065009a 0x7343e58a2f00b6))) (q (q (w 0x1ac01a87e30fb6 0xc55389c28007 0x16c3d787db145e 0x189c01a87e300d6) (w 0xe01a87e300d6 0xc6045828d04b5 0x9ea019c2390865 0xd611c80b30506)) (q (w 0x13611e82f704ed 0x2872027c3ff0b95 0x1c412c40518292 0x196001899480b7) (w 0x271402cc00300b1 0x1a611e8ba480cf 0x31a2035c013173d 0x171455e41a38b16)))))) (q (q (q (q (q (w 0x9461f28718844f 0x2e9a164c7851645 0x4458e436f847a 0x10c60098bb8871f) (w 0x30da27ac009118d 0x15c2d045058012 0x42c01e459f8b3e 0x155c5de45a18006)) (q (w 0x19160018aea8c67 0x244a34ec21f00b1 0x28fc06346a98276 0x27c03f814f11da) (w 0x1b2611085a28d8f 0x187a380c5990c41 0x1c0238cc4c50b2e 0x1b1454d470185fa))) (q (q (w 0x44400f80e28ee7 0x9da3c7c15102a6 0xec41fc47af8322 0x4ec18043b187aa) (w 0x1ede0b488028f67 0x297a339c3330ce5 0x17c440c47bb8ada 0x1f0e58488188f7f)) (q (w 0x16fa3e3c09f0fcd 0x163430f422f845e 0x1f3e00f84588f97 0x20923e9c5f51049) (w 0xd5c21c47d78be6 0x1f7e2f7882a8fb7 0x3d23f1c5ed1055 0x167431248a7826a)))) (q (q (q (w 0x19bc25589e2918f 0x46412c48c98e72 0xc1678ad50c0e 0xc16b86029243) (w 0x125c5db8ad485af 0x21fa496c003092a 0x75a49dc84d0bee 0xb7454d494f8432)) (q (w 0x253e4a7854c92a7 0x153c2a4821b03ad 0xb3c1d984eb12b3 0xb5c30282d5176e) (w 0x22a427f49638006 0x156c496893a932b 0x1fea4cfc2d712c6 0x175441e887711da))) (q (q (w 0x23bc3ac87251182 0xbec02c871909e2 0x225a4e2c2db0aa6 0x271436a88810bde) (w 0x5c461f8281051a 0xadc12e821902b6 0x267c11d89211506 0x22c42b1810f0232)) (q (w 0x24b44b185530c02 0x1852490c00305ae 0x87c0cc496385d2 0x267e2e385150e9e) (w 0x9940d483090489 0x1cbc46086a712ba 0x6040b484f30e4a 0xc2609f8ada8353))))) (q (q (q (q (w 0x11cc4e2c10f114d 0x27b6202847b010a 0x1aa428949fb87be 0x1aa6001827b0a2a) (w 0xf446a839308e5 0x2da507c0030812 0x285e21c843f0892 0x287600188b10a95)) (q (w 0x187c4cb813f1479 0x2862512c0030c42 0x97a50cc4db16fe 0xb32517c1fd03f6) (w 0xba444a42cd8006 0xefc1e084229463 0xc0dc4a378b8a 0x28f60b288ce8373))) (q (q (w 0x2c4a471c00311c5 0x172420f4a3f850e 0x22c08981151776 0xffc2228420822b) (w 0x124c247803c9483 0x156c2a64a478006 0x2f614380bc94a3 0x14742c483590a2d)) (q (w 0x13c40f4824494a7 0xeb432d4a6782d6 0x91412484f30202 0xac409b8c4294f7) (w 0xc4694a7f856e 0x22c600188b091a7 0x244a01ec0030079 0xc01149138006)))) (q (q (q (w 0x8600180208047 0x260246ac00311a9 0xc4e949818006 0x19b6001866c93a7) (w 0x1c6a553c00315ad 0xc516471b8006 0x1936001864c945b 0x2b52182c0030609)) (q (w 0xc5db4abb8006 0x2b0e0018bb2957b 0x246256ac0031761 0xc63549198006) (w 0x2b6e0018c7495af 0x31ba575c00318e5 0x1f8c41240038006 0x77e0f281de8fc7))) (q (q (w 0x9720f2c1e9190d 0x2b5a538c25714e2 0xb440dc4b1d8c52 0x2c8e3148b1d13a6) (w 0xf25a9c5ef10f1 0x2dbe1698b5785a2 0x2e062e4808d04b9 0xadc5c6c13701ed)) (q (w 0x2e962ce8620973f 0x180c2b2c5651579 0xbf44634ba78c0e 0x180c24c8abc9763) (w 0x274c2b28bb38c0a 0x17d42f98846976f 0x113414485e89773 0xb445694bbd8a5a))))))) (q (q (q (q (q (q (w 0x2f5e2218aa295a7 0x2ffe14582890041 0x27044e184530a65 0x3c41cb803c9383) (w 0x7fa605c47508e6 0x9ea2dbc5b70b62 0x21c4c04c37832a 0xb3c0c78c4384b2)) (q (w 0x18063008c42989f 0x2adc310858d00b1 0x15ce2ba85729887 0x3032629c1d70a99) (w 0x101c21f4c61813e 0x38a635c64518d3 0x162637c02508aa 0x145a639c59b0b3a))) (q (q (w 0xdc0b84c758a4a 0x8da219c4330122 0x7ce0e381c503e6 0x1d3263dc64f0039) (w 0x31aa640c2390502 0x143e05a80530a1e 0x16234bc6970cb5 0x16fa641c5950b26)) (q (w 0xd8428c4c858426 0x32265368752990f 0x321a612c2ff1849 0x30946398c8b89d2) (w 0x31ce05a8c72991b 0x323e17f80af04f9 0x324602c835d18d5 0x324e29283551139)))) (q (q (q (w 0x34621180d10839 0x23a64ac19104f9 0x1623a3c4210e8e 0x326617e8c9785fe) (w 0x1f6a64dc6ad0dad 0x163c61747db8882 0x265c64c8622993b 0x324413a8518993f)) (q (w 0xbfc30c836109d2 0xd846354ca185fa 0x328431288c718e6 0x16743224c9f993e) (w 0x3232512ca25193e 0x171c6434c8d832e 0x1914646c197191a 0x762512ca250c2e))) (q (q (w 0x8f415c830903de 0x18a45db4c9f8272 0x328e27485189943 0xe2235dc6450d75) (w 0xd6c63a4ca5863a 0x329e0458a4098eb 0x162178c6cb05e1 0x10e421d83630162)) (q (w 0x32a60b7825e8d97 0x32ae201844518f9 0x162656c5910c49 0x23f2657c5830b0a) (w 0x11e2658c42300e2 0x2492659c401063a 0x994566834d024e 0x1d444608b4f04d2))))) (q (q (q (q (w 0x1d6447b84ff07a2 0x8ec31d49258302 0xb542b386048c77 0x32d62b884fe969f) (w 0x10241884cb782fe 0x32e609a80be8623 0x32ee01e83971459 0xf265ec8a904c9)) (q (w 0xa843044cbf85a6 0x33065b786088543 0x242661cad910d9 0x331612b825d051a) (w 0x180a150c2a108f1 0x2f344134cc78c5e 0x21da664c8111126 0xd2442e4ccb8956))) (q (q (w 0x15b454b4ccd910e 0x222c2f68884999f 0x2254255887499a3 0x3356255887099a7) (w 0x205266bc28f04ad 0x27e6415889713f2 0x18f42f685a90fed 0x17b44474cd98eba)) (q (w 0x20940b4880e99b7 0x337e4f1887299bb 0x21344138b470ff1 0x338e08580f499c3) (w 0x339609f813708ed 0x152a673c61b0c05 0x2232674c2210432 0x56c4974ceb8bda)))) (q (q (q (w 0xe041db8340925f 0x21442fa889099db 0x33c62f6884a99df 0x339c677ccef0be2) (w 0x339e18e840908e6 0x33ce260840908e5 0x2fba67acb31164d 0x337c4424cf78a46)) (q (w 0x26c42f68cdf90b6 0xc7420482a099f3 0xfda673cce70543 0x9621c0c381076e) (w 0x1edc40c4cfb851a 0x96e11c825a99fb 0x1dd267fc0570601 0x17c444b4775933a))) (q (q (w 0x2e82680c84f133b 0x340e21f84390896 0x253a682c31d08e5 0x942683c22115de) (w 0x16420484730642 0x339c18e8ce51a0e 0x34262008d0499cf 0x15342e282ad08f1)) (q (w 0xa846734d0b8a92 0x339e166825c8543 0x3436087813701e9 0x32643028abd1555) (w 0x33bc204861b0982 0xc842048d0d08f6 0x343e15083bd063a 0x4dc688c31d08f5)))))) (q (q (q (q (q (w 0x3436686847a9a27 0x321268ac0e10529 0x10246864c858442 0x3466150831d1a2f) (w 0x4fc190825100b1 0xa8468c84651a0e 0xf9402c4d0f9a1e 0x96e141825a9a33)) (q (w 0x97268dc28304ad 0x256c4214d1d8472 0x34066808b091a3f 0x348608c811b04b9) (w 0x97412b82830121 0x34962f8886c9a47 0x19402c82210a31 0x1ff2032c13f0976))) (q (q (w 0x349e436882b0e3a 0x3432694cb0910a1 0x169a686c409073e 0x34ae232854907ca) (w 0x1fac0c084ab1595 0x21444208849108a 0x162565c82d1006 0xab423d4d2d8276)) (q (w 0x339e11d8ce69a5f 0x15323abc4bd0ead 0x34c602c8caf073a 0x21ca689c13f1a25) (w 0x16341f34d338956 0xbe417d80590982 0x34de1f380589a6b 0x204c44487bb1079)))) (q (q (q (w 0x56c49b8897111e 0x86410982f303fe 0x34e64ad8cc28f77 0x10243dd8729060d) (w 0xcbc68982d11a6a 0xc8418d831d0812 0xd04295851d19da 0x343c15088d5077a)) (q (w 0x34d60e9854e8f77 0x343c15088d50f76 0xa842488321063a 0x11ec15585ca8f77) (w 0xbe426080589a77 0x21a44ad88929a7b 0x350623e832f1a7f 0x34623ddc2a10f76))) (q (q (w 0x12443dd4d19827e 0x84c0ff47bb8542 0x8ec0b94d438432 0x102469e8d3a82e7) (w 0x350c0b985ca9a77 0x235439482d1060e 0xd0429684091a76 0xc743dd82a1077a)) (q (w 0x343c2048d130642 0x2232150c2a10922 0x13ca3ddc8870ada 0x2fdc0714d0f99fa) (w 0x65c13f4bf781ce 0x34ee2f8884e9a27 0x1d826a2c13919c5 0x172413f82770506))))) (q (q (q (q (w 0x21144f188489a8f 0x351423c4d499082 0xba44164d4b88e6 0x16740c985189a9b) (w 0x9fc14380b89a9f 0x354602c819104ee 0x21226a9c0530b4d 0x17c44264d558be2)) (q (w 0x152410d854e9aaf 0x356e2fa888e9ab3 0x7e26aec5f50fed 0x1f1c40f4d5f8536) (w 0x20fc52587fc8f8f 0x358e6ad884e9ac3 0x35964d4810312b5 0x20ea6b3c2dd1061))) (q (q (w 0x1a5c0b64d6985ba 0x1a5e03f89a882db 0x219443089e310a5 0x20bc4f188369ad7) (w 0x8e414082569adb 0x35c625588449adf 0x305a60ac39d1829 0x22420f4c17873a)) (q (w 0x42608480f49ae7 0x10fa6bac13508ed 0x332c44b4d77826a 0x35d609e8d749997) (w 0x21424afc40512bd 0x2f7c37c4b45968a 0x35e60c0827297bf 0x172423c8b6d01e9)))) (q (q (q (w 0x95c14880909af7 0x5a446c4d7d84ba 0x356460b8a849aff 0x100418e8d4a950b) (w 0x360e66688749b03 0x2b2a266c0570999 0x6a44164acb9612 0x169a6c2c8031092)) (q (w 0x20ca2d3c5491ab2 0xba441b4d6d9ada 0x3626518883a9b0f 0x1ff26c5c1b30445) (w 0x217c43c883f1436 0x20fa6c6c88b102a 0x363e40a882b0352 0x36461f083e50a31))) (q (q (w 0x203a6c9c2e91071 0x260c2f6882514c6 0x153a531c5d10ea6 0x28e43fb42a7854e) (w 0x2ada6cac83910e6 0x23244d64d978c56 0x224442d88730f76 0x356402c48c9910a)) (q (w 0x305e2048b6d182e 0x36661eb83e50b7d 0x362e0e78d8b03fd 0x20f20c8c1910445) (w 0x5cc1584d9b85d2 0x367616682b082e7 0x14da0b9c1730b6d 0x30343fb45b79a9e)))))))) (q (q (q (q (q (q (q (w 0x2d5a6cfc82510ce 0x201a5abc609067a 0x14626d0c81d02d2 0x1fda6d1c2170436) (w 0x203c41288671342 0x28e43fc4da590b6 0x28e643488751076 0x1ae26d3c3e50b49)) (q (w 0x11e45b685cb054a 0xc741908b6d8c12 0x36ae2488da98812 0x18126d6c1d311a9) (w 0x18bc48c47658eca 0x149423e832f1a02 0x7bc3b285a70682 0x130c6d58dad12b2))) (q (q (w 0x232c60a8d5900b2 0xc846d48465077a 0x30560d4883c92b3 0x298c44488131052) (w 0x2eac541823d13f2 0x8e46914a6385a2 0x14ac5318cee9a03 0x298e19783410a3a)) (q (w 0x8be02c858f045d 0x130426186290702 0x298a1c0cda911aa 0x256423383bd0542) (w 0xe046d488d51b56 0x242e168890a8703 0x36a46d583811a81 0x256600b8a908703)))) (q (q (q (w 0xef429384910681 0x2362531c3811b52 0x363c43485ed19ba 0xd3c11e8a9199a2) (w 0x14846958cef1756 0x133419083410a5a 0xa8419788d50922 0x36a423383bd08fa)) (q (w 0x209a668ca630702 0x337640888691afe 0x189c48c83410a5a 0x11f41978cd10922) (w 0x298c1c08da9077a 0x33461de83409233 0x2352695cdab1b52 0x1642d38cef1216))) (q (q (w 0x12fc69585210642 0x298c48c84bd0976 0x36a423384650542 0x149c1a043818702) (w 0x298e29083409233 0x3672695c1cf1a6d 0x34de673823b03da 0x350640381811061)) (q (w 0x3676166823b1af9 0x2eaa464c5ed1191 0x2d126d7c5c908d6 0x169c6774db185c6) (w 0x5ca2d3c0f500aa 0x34ca0b9c5af1a56 0x30544094d2b8bda 0x5cc3024c159112))))) (q (q (q (q (w 0x33b418d82a10a56 0x3cc46a82d10682 0xef4204838108f6 0x5ce6d5831d1b52) (w 0xf9c02c822d1b15 0x3cc0b985310b3e 0xc6c15082d11a6a 0x11ec46a8ced0642)) (q (w 0xc746d484090702 0x7bc3b241739b56 0x23541908cef1196 0x34fc18e8da902e6) (w 0x36ac6d4847d065e 0x5cc6098d3e82e7 0xe0423e82a1065e 0x2a420b9cdab1b52))) (q (q (w 0x34d439485cb0476 0x2354190847d065e 0x5cc48c852d063a 0x36a41de83410812) (w 0x125c19085a71b56 0x102448c831d08f6 0xe046d58da9077a 0xa840b988d102e6)) (q (w 0x147469f41738702 0xef423e832f0682 0x8b66d4849102e6 0x102402c80f308f5) (w 0x8b42488a628543 0x8b66d483bd02e6 0x2a0c15b821903b1 0x167e6908d228703)))) (q (q (q (w 0x116a2d3c39900b1 0x1d9620e84230116 0x1072468c58517a9 0x100452384231896) (w 0x3c41c9803c9233 0x2a46204847508e6 0x33e25eac3530659 0xe6423d4ced9a56)) (q (w 0x13043e54cf98556 0xe661cc8cf29a67 0x10ea6c5cd9b112d 0x226a6cdc43f06fa) (w 0x36a6227889b8802 0x212a6d5c5f11085 0x2d8a6d9c8490ada 0x92a6dacbe9089e))) (q (q (w 0x31fa125c081058e 0x12445f4860900e2 0x29ec5ca824898ff 0x261c5e68b8902ca) (w 0x1d4c4c1875911ee 0x156253dc1690ba2 0x1cf6331873d14ce 0x1cf417681e519e9)) (q (w 0x18f44c38a7b0aee 0x23dc35282070eba 0x13cc5e683ad0eb2 0x5a42e887531306) (w 0x1d04125865e840f 0x81c433473d8ab2 0x8b43a9898718fe 0x2f340b485530ba2)))))) (q (q (q (q (q (w 0x1e1c4428825101e 0x29ee2f687d50f4a 0x5ee0bd834d0a05 0x125cac4b100ed) (w 0x7a432981af143e 0x199c388816703c6 0x184c1758b89172a 0x1c420b3c4b1095e)) (q (w 0x31fe03b81e383ca 0x2edc5be85b102e5 0x5fc63f4cf58922 0x59c30684ff1712) (w 0x12c44398cf510ce 0x254431e84ab095e 0x1d7435288f711de 0xd9c2e787590eb6))) (q (q (w 0x1e943ea8a7b0a6a 0x17b440788850f0e 0x33d60f6817098ff 0x288c1a780f11a46) (w 0x8ec16782db1b26 0x5f459a88a49a47 0x122469c4b35919e 0x78c59a4d39866a)) (q (w 0x18542bb85791a72 0x17c462d884b1a46 0x260c49f87210c7a 0x1d4c3a8875b0eba) (w 0x1f5412088670b9e 0x203c44287870f4a 0xcbc52b81729a47 0x17c40c7884a82e7)))) (q (q (q (w 0x348c2488bb70b62 0x29ee53d85ed18fe 0x1ba370c6e102f5 0xe5c1e14c7f81da) (w 0x302e46a8c0a9a47 0x34e600980110a05 0x13ba6dbc1d30079 0x260c0f14db9875e)) (q (w 0x78e3ae863d0ea6 0x36ee0bf857909fd 0x12c45ca86e10ccd 0x266c4a284ab095e) (w 0x36ec69c87531306 0x1c8a370c75911ee 0xfbc272472389d6 0x1b861b386e0972b))) (q (q (w 0x1a944a2816703c9 0x34e44cd875d0c7a 0x260c388875911ee 0x59e1b386e10ea6) (w 0x184272847d18a1 0x156c0b3806300be 0x1d7431e875b0e42 0x13941d284ee82cf)) (q (w 0x1d4c4c1814f14b2 0x302a370c75b0e42 0x210c418823d15a6 0x1c4616d82e305d2) (w 0xadc17981371a61 0x302c0e982d115a6 0x2d7c4218831047a 0x10142ad849f0be2))))) (q (q (q (q (w 0x2184202849f0e22 0x59e2e881670956 0x302c388c1d31195 0x17c44014a598ab6) (w 0x12ac404840514b2 0x35520b3c49f02ce 0x59c66a840514b2 0x59e53d8535093e)) (q (w 0xacc15880f11b6d 0x78c2bb8b3494b3 0x17c43ae863d0c2a 0xe1a628c751127e) (w 0x5740d74d318b6a 0x774186800500ee 0x11f446a84df14ca 0x182203bc6630c9e))) (q (q (w 0x2b4c65f415d957a 0x205c11e830d94b2 0xf0a52cc15d1032 0x12541e14cbf87ea) (w 0x36f62ad839707ea 0x136a6dfc46d056d 0x11f403b8dc18792 0xbb41748a5909fa)) (q (w 0x316c62882db0c1e 0x1a942f88539040e 0x260c4cd875b0e42 0x34e43a9894515f2) (w 0x173c3ac88f71b76 0x136c0ee80fc80ef 0x11f446a841109be 0x1c84583807681fb)))) (q (q (q (w 0x1de2ad85cf0eb6 0x16bc0e98dbf14a1 0x57411d892111aa 0x13ca103c55b157a) (w 0x261c12281650ee2 0x2f342e887531306 0x210c103881d1b42 0x17c403b87c50f02)) (q (w 0x8b46de853906ce 0x11f451540778ab6 0x1e459c82470ee3 0x156427784f109ea) (w 0x316c533865f0e82 0x1e4c3bb855b0a72 0x1d4c4c389830f62 0x1ffc2e7875b0e42))) (q (q (w 0x17c457c8803040e 0x201c2e78753128a 0x156c1168dbd00ee 0x1de0b38a7b0a6a) (w 0x2f3448f81e90e79 0x2124103882302d2 0x25144c385f115f2 0x8b46de85cf0ea6)) (q (w 0x1e1440688650ab6 0x14e429a80770fa2 0x18418b407794f6 0x123c1e1416780be) (w 0x15741cb83f5067e 0x20645e6880283d3 0x2fa42278c56840f 0x8b4304815d083a))))))) (q (q (q (q (q (q (w 0x7a420084910ab6 0x1de29a8a7b00ee 0x7a6275839f17a9 0x22941f7814909c1) (w 0x22941f78146891f 0x13862bb8be2828f 0xbc46786f7028d 0x160c697854c828f)) (q (w 0xbd41798059073a 0x101411681e88abb 0x1c4446a47779996 0x103450c47ff82ba) (w 0x261c390824902ca 0xcd42bb86bd0d86 0x30540c08a5f04ca 0x1f743c5883d1b16))) (q (q (w 0x204c0b4886b1112 0x171460c80589027 0xc342ae82f305ea 0x1ddc1b38813047a) (w 0x8b46de87ff1052 0x342a2aec0770a6a 0xe742c18a511b5a 0xc3409f82f300b2)) (q (w 0x20a42ae8813047a 0x8b46de83670ffe 0x34ec29a80770eee 0xb44427455d80ee) (w 0x2fa408b85f1007a 0x36f42ae84910c12 0x157611680770a6a 0x233c1e486f3091d)))) (q (q (q (w 0x1dde62d858389b6 0x157603b855d19b5 0x1dc2ae855b19b5 0x74c0b781fe80ef) (w 0xa822aec2cb0466 0x13ac1cf8c1911a2 0x204e00c83768fff 0x1572468c16f1989)) (q (w 0xd241ba455d8abe 0x2866031805d0f92 0x13923ffc55b0ffd 0x2c9a515c06300be) (w 0x29ee1d78a5983ce 0x28d447589e71aca 0x210c3de8bd58666 0x266c3ff85f11082))) (q (q (w 0x1d4c4a289830a72 0x305624f8be38b9e 0xe5c222815d16c5 0x2754239841d17d2) (w 0x156c2028c150922 0x74450e4c15893e 0x314625588549833 0x18344d68bd510c1)) (q (w 0x14ac4cd8c511432 0x1d4c4a289830a72 0x173c3ac88f70dd6 0x156c1168c1519aa) (w 0x12441884bd58a56 0x1dc24f8bd5182b 0x31463ff8d3a97ab 0x2aa25eacbd5093e))))) (q (q (q (q (w 0x30545f14ccb8be2 0xada5f1c0770a56 0xb440e98d350b8e 0x1d4c4a28ccb19ab) (w 0x124423284670b9e 0x332e2ad847d11aa 0x171c2a582a30c11 0x245c2458a588547)) (q (w 0x342a52cc8eb13ce 0x156c151830d073e 0x32ee2758cba9a17 0x15ac68580390076) (w 0x2b4c01c8cba9a17 0xa8e2ad82a3061a 0xb6c15185af1429 0x1d4449f8d0b0c2a))) (q (q (w 0x279a151cccb0b9e 0x35944ad898314f6 0x173c1998a350ea6 0x1df43de88411086) (w 0x14e429582a30be2 0xb4465887be8547 0x45c691815d007a 0x180c5f482bb0b6a)) (q (w 0x8b415184010c12 0xa8e2958ccb0ab6 0x2354232846719a9 0x1dc1518be28b5f) (w 0x29ee62882a397aa 0x2f562ad85af1981 0x2f5469185b50c05 0x2f562ad822d0b5e)))) (q (q (q (w 0x57416b85b51a45 0x34ea2dac55b045a 0xa8e1518a7b17aa 0x219a53dc5ed10b5) (w 0x251453d85ed11d6 0x12442e78bd58ea6 0x12245934be388fa 0x279c0f38bd50916)) (q (w 0x266c3ea8867146a 0x173c2f687531306 0x1d425eac52b14f6 0x23c2e7844519da) (w 0x16c420e8be9031e 0x11cc18280f1063a 0x2f8c5ea840113aa 0x2f5603b852b0546))) (q (q (w 0x197a5f1c4010839 0x156432187410916 0x2f546774c51962a 0x79c6284bd58546) (w 0x1f544338a3513ce 0x1d4c4c185ed1336 0x127c53d875b0e42 0x32c44124a7b8b9e)) (q (w 0x63c30482bb0bda 0x124456b85b1045a 0x33bc2958a7b0802 0x336c151807717aa) (w 0x161457740778546 0x32cc5f442a3954e 0x180c4c0866d021a 0x29ee24889d30cdb)))))) (q (q (q (q (q (w 0x29a2553c1cf0561 0x3d423b494d929a 0x2bbe10c82b281eb 0x217c0b4852b1029) (w 0x25144c388eb048a 0x2f5641585d10ea6 0x1e343f08bd902f9 0x13f41e7877697b3)) (q (w 0x4ac24747778ade 0x233c59a86630de6 0xb6c69b4b3593e6 0x534083831500e2) (w 0x205465b8777166a 0x1e343f083670a56 0x23dc0ee829d0f56 0x18f43ad87210eb2))) (q (q (w 0x41e12085cf0eba 0x3a408388d10a69 0x15541208bd90476 0x173c3a989451306) (w 0xa7443681dd112e 0x339a083c0771116 0x41c15b81ed11ea 0x173c3a989450476)) (q (w 0x41e03b886d112e 0x1bcc24784ad02f5 0x233c61c86dd119a 0x1ddc125817b93e6) (w 0x14ac40a8169196e 0x2ce4321824b90be 0x1c842aa81071056 0x260c4c386a511ee)))) (q (q (q (w 0x173c3a987590eb6 0x235424b886d03ba 0x1f8423e8491092a 0x222c44b87ab0f1a) (w 0x2b5a083c0771122 0x92a247c18f0b62 0x1e343f0864311b6 0x1a944c389450f56)) (q (w 0x1d6c390875911ee 0x260c2aa882b0c66 0x225c44885d10ea6 0x27e40b48bd08497) (w 0x2332321c82b102a 0x23460b189a900f2 0x14ac42f8333146a 0x92c24589f30c86))) (q (q (w 0x1e343f0886d0aaa 0x260c31989870f56 0x224444b85d10ea6 0x16c43044b359056) (w 0x123c59a89d317a3 0x1dc44587ff020e 0x13c40ad859e8fff 0x260c32f87410ab2)) (q (w 0xb84459459f8472 0xc541e582df1167 0x316c0a682c109ca 0x96a2cfc47d0b3e) (w 0x10543fe815b00e2 0x167c19a86e1126e 0x14ac40a8d79107e 0x1eac3c687e106ce))))) (q (q (q (q (w 0x23043a9894508fa 0x18f43ad87210ea2 0x167e43685cf0eba 0x167c59aca9f10bd) (w 0x77423e88511116 0x2f522cfc89710da 0x21b4428882b057a 0x1bcc0a48b9497ab)) (q (w 0x2e564f988cf0cc6 0xb0427288b30629 0x32dc3bb8b95029a 0x1f841b3852b102a) (w 0x1d6447b87ab0f1a 0x1d7431e875b0e42 0x167c2aa8b350b9e 0x173c3a9898317aa))) (q (q (w 0x124446a886d03ba 0x2144445889708fa 0x2f44303459f80ee 0x1ffe3ff859f0eef) (w 0x22ce16982d1141d 0x2af45ea4a0f8ffe 0x225c23e8491092a 0x16d62da8cee966b)) (q (w 0x1ffc03b8a0f166a 0x2f542448a5897a3 0x1f844368cef0a72 0x217c4a289830f1a) (w 0x2fa42e887530a56 0x1d4c038898302e6 0x1cc42e888fd102a 0xaec44b8bd11056)))) (q (q (q (w 0x1dc3ff8a0f166a 0x20fc49287668e63 0x283e2278c7c8fff 0x1eac3c687e10ffd) (w 0x2054445875911ee 0x41c2b38cd48fff 0x123c46a846508ce 0xc32083c731059e)) (q (w 0x190c125448f9b7a 0x225c2e88753130e 0x1cf416d81e28497 0x8f41258539091e) (w 0x5a45e687ff075a 0x1f84083882b13f2 0x5cc4c383670f1a 0x21b444587531306))) (q (q (w 0x225c29a88150ba2 0x2cd42cf41e380ee 0x78c69485b500ee 0x1b6400d41e380ee) (w 0x69427984ff079a 0x31c0938205034e 0x287c5b584e3019a 0x113c3fe814f1796)) (q (w 0x1ddc20e80710576 0x102c20084910846 0x1c8431e817303c6 0x1d744c188f712fe) (w 0x17443a987590eb6 0x127c44587ab0fc2 0x1cc429a8367102a 0x33ba0b9c077112e))))))))) (q (q (q (q (q (q (q (q (w 0x1d042ac8539020e 0x1e343f08c5b0cbe 0x1c8458a8a3503ce 0x260c4f3849f0eb6) (w 0x21b439885cf0ea6 0x5cc295885f112e 0x234441541a580ee 0x2c540f389f3034a)) (q (w 0x260c39089e718b6 0x28d42e787530eb6 0x1e343f0886d0666 0x1cc424f88970f56) (w 0x1dc0b9852b10be 0x696248866c82e7 0x41c0ae83931a95 0x16c41168be90802))) (q (q (w 0x5cc2488777034a 0x41c658882a820f 0xaec0d285b1045a 0x5cc20084910eee) (w 0x331203bc077112e 0x44c12c410781e2 0x28bc52341138222 0x6960b7803c82e7)) (q (w 0x2aea0d3c92d05ad 0x78e03b862f092e 0x23540f182d11aad 0x22c430441e380ee) (w 0x1dc31786068497 0x2dbc6ab448f83c6 0x180c4698d568a6b 0x123c0f180770c5e)))) (q (q (q (w 0x123e255896283c7 0x78e03b81e319d5 0x18122cfc44f0839 0x21922d8c49516de) (w 0x1fd423e849108c6 0x13c427a84ee8b6b 0x19b646986068c87 0x2fa236cc8b1092e)) (q (w 0xefc1da87319a96 0x181c30182cf157a 0x13d239ec4910802 0x1dc44a47ff80f2) (w 0x13b4209407783c6 0x13b617d805883c7 0x187a391c4090e45 0x34f430f48d1897a))) (q (q (w 0x341c02c492d85f6 0x258c232864a92c7 0x34cc30f86210986 0x1dc2c087110c52) (w 0x258c46a864a92c7 0xe7c60b496380ee 0x18a403b49f989d6 0x28be2c0861e943f)) (q (w 0x258a52ccce317d1 0x53c61949638ab6 0x2f463fb8839166b 0x18825eac4bd1519) (w 0x2f5402c4bd985fa 0x23446998c130b1e 0x216a5eac405097a 0x2aa42fa886711d6))))) (q (q (q (q (w 0x187c2d5864a9553 0x16ac23e8aa88b57 0x173c3a9894512c6 0x2aa603b8a1f14f6) (w 0x352260bc58f00b1 0x15943bb4c398bea 0x30e466f47778c96 0x2f54554849f1873)) (q (w 0x173c3a889b112c6 0x34b2554c077143e 0x366c6998c130b1e 0x2cea468c40511a2) (w 0x47c4948cb71712 0x16442188031032 0x21243de884b108a 0x1d6447b877d0f32))) (q (q (w 0x2e262e787511362 0x17d44128af5101d 0x15ac2c78b8917ab 0x173c3a989870c3e) (w 0x2d3c0ee852b14f6 0x23444b185ab11aa 0x1dc50f89031552 0x24a465b817a91a3)) (q (w 0x206462d833511b6 0x211468f88431006 0x1df43cc88491096 0x1a943a989451306) (w 0x1d444d8875911ee 0x173c3ad8721160e 0x23540ee8b4f17aa 0x1d4c4c38a7b08fa)))) (q (q (q (w 0x10345ca417b8b9e 0x24a42ab8cb714b6 0x20646878c5b0aaa 0x211442182071006) (w 0x1df43cc88491096 0x23dc3a989871306 0x2c1c3a889b10eb2 0x2f542e7875b0e42)) (q (w 0x261c53d817b0eee 0x127c25e85cf0ea6 0x2aa41b3852b11a2 0x5ee03b8a1f12c6) (w 0x187a103cbd110e5 0x304c17d8d33182e 0x1dde03b8a1f02f6 0xbec468cd3300b1))) (q (q (w 0x24b4310496385f2 0x130c260817b182e 0x5ee03b8a1f0eee 0x1dde3e88a190f81) (w 0x2342496c5f51089 0x28ba468c2ff05fa 0x1dc6b18a198c52 0x29442328a14943f)) (q (w 0x18746ad8a2f8432 0x18a44278a1f11c6 0x356a50fc17b00ee 0x32744714aa99432) (w 0x1dc4278a1f1552 0x258c311417b82f6 0xbe464e49638c52 0x5ec4b188e3143f)))))) (q (q (q (q (q (w 0x29644ea417b80ee 0x2fa409b8ce292c7 0x4b408449d593aa 0x35e447c8a448213) (w 0x34244b148f98692 0x2aa609b862494b3 0x1d5a5c4c5a30c49 0xf8c4fd475786ae)) (q (w 0x15402985a293f7 0xf8c1ef832c972b 0x2f5615e882697a3 0x31461888d0d0c49) (w 0x23542ff816f1add 0x331662880769977 0x2872665c5530c85 0x235424b8abb03de))) (q (q (w 0xeac6dc4cd5860a 0x13f41a1872299b7 0x3842da4cdf9046 0xdfc09a812d09fa) (w 0x1c8c23d834306fa 0x23542b1822d073e 0x14bc0498cdf00b2 0x16642cb856b02f6)) (q (w 0x23542b1822d092e 0x173c3ac88f700ee 0x1fd2096ccc50922 0x21c441b828d0cfa) (w 0xdfc36684fd037e 0x15ac39188cb0686 0x8b40f4819d02de 0x5ec29780770b32)))) (q (q (q (w 0x1d44460875911ee 0x69c65d884d0b9e 0x5ec46a8563025a 0x36d45f14077998a) (w 0x102403b8310825b 0x189203bc17b0a62 0x15467f41bf85fa 0x331639b86088b6b)) (q (w 0x1faa66fc5f51071 0x338e4168845166a 0x2232103c2070bea 0x341e4268cff8bea) (w 0x1fe203bc17b00ee 0x34264348827181a 0x1fda685c49112c5 0x35e44084d0f829e))) (q (q (w 0x348e4438d1f9076 0x210c40c8c0d0fd5 0x34b62fa880e981b 0x13ac66a839f16e9) (w 0x29403c88e096eb 0x2dd62048b7491c3 0x10443ffc0810ffd 0x34be2fa884e99ab)) (q (w 0x1dc4278b751ab5 0x1ccc5f987fa96eb 0x229c08484fd01c2 0x11ec1a1837d06fe) (w 0x15ac049839f0e46 0x21ac24b847d1052 0x1dca084c22d0922 0x13f454b873b0952))))) (q (q (q (q (w 0x20f439182dd0686 0x1f743d4878b1976 0x7a443b856b1112 0x4220f4c1a7045a) (w 0x14bc18888d50ac6 0x1dc5ba888902f6 0xc442fd81e88213 0x14c44278109034e)) (q (w 0x1dc5ba817b0a5e 0x1de03b8d630812 0x42623989c508f5 0x1620f4c9fb0d91) (w 0x7a4311437d9206 0x124418241e98c3e 0x23e4403473b8802 0x21b23b9c8531062))) (q (q (w 0x4223c5c8670ada 0x2412084c4390646 0x12ac5004889857a 0x23e611c8a74914f) (w 0x42620281090875 0x27164048905103d 0x22c148845117ed 0x2dd66aa888a93f7)) (q (w 0x217a5f9c59700b1 0x22525fbc86d0666 0x16d43644d398be2 0x1fe269dc6230c3e) (w 0x1ff26c5c869149e 0x354a527c86d149e 0x277442e4d5380aa 0x355c44a4d9b90d2)))) (q (q (q (w 0x21a4199885c9b5b 0x1c0417f8bf29b6b 0x181a380c6230c3e 0x23545d345658aca) (w 0x36b45f9c62d169e 0x1db44394db980ee 0x3d667280f49b77 0x2102672c5f11115)) (q (w 0x2c244228843114e 0x252440a48a79a52 0x2a5a6dec82b10be 0x28541a484ab1b66) (w 0x2c2423e88451082 0x18b46dc8d29114e 0x36b2453c0770a66 0x1dc4538db38a4e))) (q (q (w 0x21044d087ea9b7f 0x2c243e188431006 0x1dc5aa8db91b87 0x2d5603b8dbf1b66) (w 0x208c293888910b1 0x21244438865101a 0x22266dc807716aa 0x22245aac5291b59)) (q (w 0x114c585488980ee 0x229e4538b749617 0x229c2938dbf110d 0x229e03b8b5500ee) (w 0x217c40a89a10ff9 0x112c6e14b559056 0x1dc4538db90212 0x33825bac0771b66))))))) (q (q (q (q (q (q (w 0x42422588691b12 0x1dc4538b750a52 0x1812444c8891b72 0x125446a8abd03f6) (w 0x180c39b80f4914f 0xca07ac6270c46 0x229c4e08d3b050a 0x188c36483df01ea)) (q (w 0x189c5f981a7117e 0x34ea019c0771112 0x229c55e80331ade 0x1b241ef80f5092a) (w 0x188c45f8bf3034e 0xce44480770c4e 0x27062f380df08ad 0x24c4e085e11a29))) (q (q (w 0x326418087b30262 0x240c01285ab092e 0x188c1108527039a 0x1dc44488bf0c4e) (w 0x338443443018066 0x209c5ea8d8a8b57 0x345c07a47b3909a 0x1c0407ac6c907be)) (q (w 0x22fc31383010c46 0x347a4e0c88900ee 0x213444388271652 0xc044e08b299022) (w 0xf7c68b40338066 0x14a445f8d0d0d92 0xc0603b86270c46 0x189c18084090609)))) (q (q (q (w 0xce444803300ee 0x176c20f8d810839 0xcc200864d0922 0x1dcc430403380ee) (w 0x12ac38e40779086 0x1f0c42288430fd6 0x962180cb091a52 0xa4c2f4464d91ea)) (q (w 0x1f0e08580908ee7 0x22262028a8d00b1 0x216247ac15b1841 0x208c40687f51342) (w 0x2a3614985e49383 0x2dd66ac8c450a9d 0x188c699858f1111 0x2a3c43048898c3e))) (q (q (w 0x1f1c5a38d5c951f 0x2d1c3f447c7951e 0x367a5a3c831102e 0x1b0c4bf8c218bea) (w 0x1b0e5a387c704ce 0x20643f586c71059 0x1b0e3618843108a 0x203a03bc07710c9)) (q (w 0xaf42fa885b120a 0x21023e3c0770fa6 0x20b440181a90666 0x1dc3e388491032) (w 0xb6c361829308a6 0x189c2f185e50c46 0x2fcc50c81cd0066 0x189c3118d331932))))) (q (q (q (q (w 0x283436788ec80ef 0x20c4430881d0fde 0x16ac1498b288d87 0x1dc2f2862305b6) (w 0x3d22d5c0330c4e 0x189c31188bf00ee 0x3d631385ab0e02 0x3d40d382851a75)) (q (w 0xcc31385e500ee 0x1fac550882c80ef 0x33ba07ac84510a2 0x2b7c1fb45ab80ee) (w 0x18140fa86cf8b86 0x125424b88d51302 0x2d342f88a4e8e03 0x25f415d847d01ea))) (q (q (w 0x156c3028bf30e02 0x178a07ac62d142a 0x285438080f508a6 0x2c1418040f58c5a) (w 0x1c044be80f518f2 0x2fcc2d58a1508fa 0xc0603b80330c5a 0x1fe442e89a11021)) (q (w 0xed42b445ab904e 0x1f1e1498a328e03 0x1de03b83011b59 0x2be45338b270c85) (w 0x24162fa88668603 0x234631488d11839 0xc024bec0771ab5 0x260c5c785f50faa)))) (q (q (q (w 0x24c43a889b1128a 0x289c2e98753130e 0x261c1238b3100f2 0x25f415e85d30ea6) (w 0x325a4bec9050fa6 0x240c30f8c1d0b1e 0x62427f4a278c52 0x27cc3318a338ae2)) (q (w 0x293e57c8a671252 0x289c4168b31140a 0x23044d885ed10a2 0x260c4a2898711ee) (w 0x174c3a987590ea2 0x1e64422884b1032 0x1ef4424884f1086 0x25f603b897d0efa))) (q (q (w 0x17c43d587e10601 0x24c41238b3300f2 0x1d4c4c18945130e 0x2d3429c82bd0ba6) (w 0x25f450c899d1a4a 0x15e430a4adf80ee 0x28c59d4b3385d6 0xc061808a670002)) (q (w 0x1e643de877d0a72 0x10ac62d834b1666 0x24fc4d887210eda 0x1d6c4c18945130e) (w 0x174c25587530ea2 0x210c422881910a2 0x286456f8849109e 0x137a4bec07712fa)))))) (q (q (q (q (q (w 0x224a56fc4ad0292 0xc624bec97d00ee 0x199a5a3c05f00c2 0xa0b0cb3d02c2) (w 0x10dc3b0400383fa 0x10de2488be283fb 0x1f6a5f1c29d1b61 0x4fc69e47db87fe)) (q (w 0x3436686831099c3 0x26fa151c0370545 0x12f44f64d158b92 0x278623f89e093db) (w 0x34da032c4e900c9 0x10244564d178076 0x347e1108c96915b 0x313a62ec48b18b9))) (q (q (w 0x14c64f4c4f8476 0x32362ce8c8c993f 0x4b21c0c23b0701 0x182c464412d8922) (w 0x51e58381469193 0x99c05380a51979 0x1961b08064997b 0x25f264fc13f193d)) (q (w 0xeec1fc497d8482 0x34de46d86428777 0x2a92361cd670d85 0x154c35b86030e42) (w 0x31e440386fb15ea 0x9043f7814f0d86 0x10d2361c62d057a 0x2a32552c52708a6)))) (q (q (q (w 0x219a546c62d0a52 0x23540f785f514a2 0x180c3448c1708ca 0x2a3440389d70aa6) (w 0x1304316849f0d86 0x2c6a361cd250986 0x17d46ca4b1b844a 0x235411985ba982f)) (q (w 0x305c50a855b0b02 0x305e31582bd18f2 0xaf44ef8af50fc9 0x154c4eb8d2c8fcb) (w 0x3f2692c603142a 0x2c1c1a58d2515f2 0x26c44a887210856 0x34ee3f286af0d6e))) (q (q (w 0x149c3bd8367182e 0xb6c4c54c178c56 0x34f602c87f1193a 0x1f9469d8ac90d5d) (w 0x115c21a85290ef6 0x18ac15e8d3d182e 0x1f9626184c1093e 0x23541fb8981045d)) (q (w 0x18ac6928495092e 0x2712117c4c10986 0x8ba1fbc855057a 0x1b0c3f28aa5151a) (w 0x3d4677422f92fa 0x18b463c852901eb 0x8be11782411612 0x3d62938b0b01e9))))) (q (q (q (q (w 0x2a3442083331b09 0x20b436387eb154a 0x16464e82db05fa 0x33c2361c4c10986) (w 0x18b438e847d142a 0x2bea3f2c84310a2 0x260c60f49c588fa 0x1c1c1998a0115f7)) (q (w 0x1fac07a8d491082 0x210c31686c30fca 0x25f424f822f108a 0x8be2968c7681eb) (w 0xa2411784570bcd 0x1f9615e8a388d87 0x20443d989c513ad 0x189c3f286c30482))) (q (q (w 0x1b0e4be80f5093e 0x11f44c18ccb0c05 0x21744f18a010e0e 0x2ca44708c5d0bd6) (w 0x1e9c41d87d91ad2 0x1ece31382bd0482 0x278c5008afb0e0d 0x2c2c3f2c85d0666)) (q (w 0x1b0c43a87b30c4e 0x25f407a8869093e 0x4f4099896c8d87 0x7c2968ae509a2) (w 0x1b0c69c47b388a6 0x25846bc46c381ea 0x17e445248e195ea 0x21324b0c0a70bf3)))) (q (q (q (w 0x188207ac0f50d86 0x1ff2361c62b0b1e 0x1c9c40649c593d2 0x1b1c3fa8a8d154a) (w 0x1b0c16d82fd106e 0x212415e888710ca 0x21c426184c100b2 0x25f407a884919ca)) (q (w 0x170420b85ba81eb 0x2b605688ec882f 0x178a2e0c55b19dd 0x28bc64e47278a5a) (w 0x18a42fa888f0feb 0x267444988e30b1e 0x3d607a884f12fa 0x10c2476c2871929))) (q (q (w 0x2814132842b030e 0x1b0a4bec8c11362 0x28bc3e949d785fa 0x2fcc5ae86c30b1e) (w 0x1dc26084c30c56 0x1f4c5f98b4c8fa7 0x209c0d38cfe8fa7 0x1f4c69c87d30c4e)) (q (w 0x1efc41547d381ea 0x20645f9884c8f7f 0x192a3e9c0f50fa6 0x18a45a788d50aca) (w 0x3d441488930acb 0x8440ce40f58fa6 0x26720e2c1c9038a 0x3d63e9884f01ea)))))))) (q (q (q (q (q (q (q (w 0x27ca108c7ff0489 0x260430247d39806 0x2b5c24a849716de 0x173407a88298c5a) (w 0x28be17c84ec933b 0x1542156c2ad0a99 0x7542758ae5873e 0xe7c1504afb8b32)) (q (w 0x114c2968772969b 0x16c62d886028ee7 0x27a46cd85eb0ff1 0x1ec42f587ac96bb) (w 0x27a446d84f50eee 0x11f420686368eef 0x13bc5c784f10eee 0x1c245b9862714d2))) (q (q (w 0x1b9c37e86b30dd2 0x1fe43458c608c6f 0x8bc2f587031076 0x1372373cd9b16ba) (w 0x1bcc0a484ad07de 0x24a465b8a3d114a 0x1e9c3c48cdd066a 0x25745b988110fb2)) (q (w 0x1cbc48d89b112a2 0x204453487250e5a 0x309a373c9dd0dce 0x1fe451c86c7093e) (w 0x8be11785eb1076 0x127c339856b117d 0x19ce31387e510ba 0x19cc11786fb1021)))) (q (q (q (w 0x1b9c23e86070576 0x1c7c3138887111a 0x2cba117c8690c6e 0x18de37e86870d66) (w 0x154c4ce822f10e9 0x3d431385b10db2 0x8be4ce88270b9a 0x32f2339c23d0655)) (q (w 0x2674434468785d2 0x14b43e387f88dcf 0x1c244f1885d0c6e 0x18de0cf87d90f12) (w 0x23541cb8d750171 0x2b4c186827908a6 0x362411e82890bd2 0x51a296c52d05b6))) (q (q (w 0x53c2d48b6b058a 0x18542bb87730ff2 0x173407a83670a5a 0x225459987a70f12) (w 0x26741178cd3110e 0xdcc0f38b828a5b 0x1bac277891713fa 0x1c1c3858983128a)) (q (w 0x21742158333162a 0x17b4446852d199a 0x18dc369871f0ede 0x1f643c48895033e) (w 0x1b9c6698c5d110e 0x2d921b9c99d045e 0x8f4002827b02ee 0x1fe441d86510516))))) (q (q (q (q (w 0x1fc04a8687147a 0x2be452d876d09c2 0x1acc35f87090e6a 0x1f643c486fd0d46) (w 0x18de3398d888a5b 0x13ec467891d16c9 0x25742158af91476 0xb144d889510d4e)) (q (w 0x1bec392872d0e5e 0x30ea343c16914d2 0x79459383a9075e 0x223431b86150d0e) (w 0x1b4c38f876f0bda 0x1e2444a88870a5a 0xebe6698c5d0fb2 0xebc4f18a93122d))) (q (q (w 0x334c1b9881102d2 0x26742e680f5110e 0x1ec2117c6e7045e 0x52427143739722) (w 0x14b62f68872875f 0x8be4ce822f10e9 0x209a0a5c14b09bd 0x2f4a117c99d045e)) (q (w 0x188a31bc8311a82 0x1a8e261868785f6 0x9da353cc7b0195 0x2eac0ec4277847a) (w 0x1afe23682b48d67 0xb3401e80f10701 0x1b9e11d832a8da7 0x8ba374c9d109a1)))) (q (q (q (w 0x1b9e2e680f50dce 0x1ff20d3c627034d 0x1ba423946f3829e 0xefc1da80f30812) (w 0x23543698381031e 0xb3c11d8cd702de 0x3672374c5cd01ea 0xadc01d803719ea)) (q (w 0x185237dc23b0702 0x11ac371470b8f76 0x35f40b881fb031e 0x8ec37486fb01e2) (w 0x3d411782cf0dce 0x33b4280446b8b9a 0x1f0c2a987b3112a 0x23541c0818f1522))) (q (q (w 0x335c12c815b02de 0x8bc167823b051e 0x140637385cd01ea 0x2540388cd311c9) (w 0x11f41428c0f11fe 0x330c0b881fb031e 0xb3c37d80f11afa 0x173407a822f0476)) (q (w 0x2252374c6e70a02 0x177c2ee838d1192 0x12ac385472d95d6 0x104437c893f112a) (w 0xfe439681f900e2 0x330c374830700ae 0xb6c0c7860508fa 0x5c4511803b03f6)))))) (q (q (q (q (q (w 0x3cc0788d7d19ea 0x11ac19385010df6 0x3d4117823b059e 0x35f2235c6e70b9a) (w 0x18143038737114e 0x140611d82cf0c4e 0x173407a822f08d6 0x11ae1178bf30dce)) (q (w 0x11ac43c86e70a59 0x34cc351805888d7 0x1402296cd970c56 0x8bc235852d034e) (w 0x34d20d3c5cd01ea 0x16bc543422f8d7e 0x17ec5d6446b93f2 0x10141cf846b1162))) (q (q (w 0x16c2195c1a70656 0xcae195846b8db2 0xd02280c4470e4d 0x8540e3452d877e) (w 0x10e419184728b5f 0x2e8423d45b1880a 0x101421c843b0646 0x18241c98b6e8d7f)) (q (w 0x17b46c946d996da 0x18241e18b6e8dcf 0x1bee67588948dd3 0xbcc3d7432b8656) (w 0x12541fe4727847a 0x21b2396c47307ce 0xa24508472f96aa 0xcae1958dac8edb)))) (q (q (q (w 0x26da3bbc293136d 0x348c42647af8522 0xe2c1db83f88f67 0x56c0e143b7871a) (w 0x18b463c47c782ee 0x1014681847a8fcb 0x16e410a8234914f 0x20a419542158b86)) (q (w 0x239657782b69193 0x235423282a300b1 0x12ec195862d142a 0x69c4648077097e) (w 0xa8c4648cee8547 0x1e943ea86648547 0xf7c453432b8f0e 0x1a8c17b86c91226))) (q (q (w 0x189c45f846b0c46 0xa8c25e8077097a 0x18ac4444077834e 0x69c15184bd00ee) (w 0x69e54c89c080ef 0x2f14232c5330bc5 0x1b260e78a9088d7 0x35f2444cdbd10d9)) (q (w 0x2a0c15880f119ea 0xe4c1e148a78476 0x16414487268787 0x144c1f185148e4f) (w 0x23fe39481989193 0x1442489c8d51b5e 0x144248dc3df07b6 0x3cc48ec5150d3a))))) (q (q (q (q (w 0x267623984750646 0x274629189b78812 0x123a4f4c8b1150d 0x334c44a883b124e) (w 0xd0c289856b10ea 0x148c150832d0326 0x242c2d2448f80ee 0x2354191846d0a22)) (q (w 0x172c4f4848f124f 0x23541a08daf0e52 0x148c4e88497092a 0x123e03b84e900ee) (w 0x18224fec28915c5 0x172c605890d0ac6 0x18241538476921b 0x17241868561072e))) (q (q (w 0x274403b42a7921a 0x22c40e9822e861b 0x12545b788d5092e 0x14540c982a0845f) (w 0xc341178355124e 0x13a424780770a46 0x17b45aa430d80ee 0x21a2247c8691b4a)) (q (w 0x38c24745ab8b56 0x3c465c85dd0126 0x11d44ce823b0bb6 0x1dc39485cb060a) (w 0xa9c1868409004a 0x24c29089b68127 0x252442e409380ee 0x11f443488271022)))) (q (q (q (w 0xc3424a8b6f114e 0x169467b40e38126 0xcb4236890b054f 0xc1646a8daf045e) (w 0x38c2908355133d 0x23546d787290b96 0x13a418680770126 0x87c2d2409380ee)) (q (w 0x11ca071c5150a22 0x15c02a84090b4e 0x1cb2236c093061b 0x36bc5e8835f0b4e) (w 0x15424a88d50682 0x11b4247c07700ae 0x1b1c3fb45a58126 0x21cc6c98839104a))) (q (q (w 0x2f7a363c5ed10ce 0x20fc3fe840f013e 0xcbc363886d10f2 0x32e411d896d115a) (w 0x36bc4fe85cb08f6 0x125c46a891302a2 0x164c46481771236 0x1542d2852100ce)) (q (w 0x11f403b809300ae 0x24e03b84e908da 0x11b639483611a05 0x1486202847509d2) (w 0xd84688830501c5 0x1014117872908da 0x13a4247430589d2 0xc141b18439088e))))))) (q (q (q (q (w 0x1dc0498521080a 0xc1627480768127 0x2472236c35f1155 0x20a4049448f8646) (w 0x27a419180e28127 0x2674155849708f6 0x1462071c4090b96 0xc8c1538221043a)) (q (w 0x11d423d849713d2 0x38c2e587290556 0x13a404980770812 0x33e42e540e380ee) (w 0xc1404980e30812 0x157c2a540939052 0x271443640e383a6 0x148c20488fe854f))) (q (q (w 0x36441f083e50a22 0xaae049807700ae 0x2472182c6b30571 0x11e2290c4d106c2) (w 0xefc531455f8726 0x119c23886d9065a 0x157c5b745a580ee 0x169448582b511aa)) (q (w 0x13441b080651b46 0x1dc049852100b2 0x1486215887480cb 0x4fc37d822f12dd) (w 0xaac049806501e6 0xf9428840658812 0x20a4032409387c2 0x8be67a82b680cb)))) (q (q (q (w 0x19603b84e900c9 0xaae2cd835f0a21 0x3821afc3b907f1 0x3860788abf02a2) (w 0x1dc032859b117d 0x157e17c88c687f3 0x1942af83f900b1 0x44c0a843f980ee)) (q (w 0x16417c8ba48227 0xfe426080770c4e 0xa4439f43f980ca 0x1ace27485128b4b) (w 0x1941fc86270d45 0x1b1e132883a87f3 0x1b66204839f138d 0x123a219c43303f1))) (q (q (w 0x1aa43a6448f9236 0x319a354c1950512 0x315c21145958b2a 0x124439e860715aa) (w 0x2b5421b472d8802 0x1cb639684510e7b 0xa4444d822d0bd1 0x22c148817308a2)) (w 0x5ce228840118fa 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15906611389),(2,145140366901257),(12,145138219417609),(13,1459212463857270853),(14,145140367032329),(16,11275534473),(17,13423018121),(18,13423149193),(23,15089778950057228369924),(24,7859128224800700661913),(25,1049465171914481850),(26,968374537346662553),(30,13691617436),(37,14942214005766452543494),(38,1148520721666203814),(39,124259244089522),(40,193141617416390632146481496068),(44,13825851550),(45,846777897163571221),(50,1144051209248342203),(51,71939646596776409353797790),(52,1148521271623344298),(53,14462675234789779685392),(55,15975263202939601338387),(58,2555846080552074081696962081587204),(59,136904634491092),(65,10182836931263069331474),(66,1148538315932745878),(73,1044962122311393487),(76,124258908299445),(84,10256632915856673923090),(85,10256777031044749778962),(86,1544782505105088537),(94,65289927183393321821347976),(98,7859159751647963676825),(104,8117526774614708134039),(112,36391997910029561362161031851581554824),(113,8892402629447102455981),(122,8486488679886760657016),(126,479174069297456984038149078075613345087492),(127,1531399800871174173),(131,4442372646602786243501544275476635),(132,999919528296767674),(137,828761849185181854),(138,65289853400927223747420313),(146,614090803816416128958354473145),(150,8080633281519486927003),(163,479133192635847967051101789558443071291396),(165,1585318752055173145),(168,10805821596),(169,10805821592),(170,10805805208),(172,1878024136908111907),(174,129757137698997),(176,3791242392715865094499978275241368746807312388),(178,169328347815977),(179,21475344401),(182,1541591888941272553707278082113540),(185,1121516718034165913),(189,1117025214377279707),(190,188185324230183448801647394820),(197,10846928735012546469922),(198,10847144907794660253730),(199,129757137559733),(200,71938096854073946102120617),(209,1085494518957334697),(210,918833841128644764),(211,38219361806446256315535601871939608649),(212,463908148705927209),(219,65289669010055928265121957),(220,14832804012),(223,1148548761762848943),(226,70126183868684796863742088),(230,140204444623063),(239,175926021562405),(241,1531283802394238996),(242,175929175818285),(244,5192928280499046461524916219601082),(249,72544109294885952004866184),(252,828761849185239188),(254,122609707712663),(257,175925887361063),(259,84633441413123125353316372),(264,762596756419381987495850934278),(266,77380144848956864553386152),(275,124809067028630),(276,162730741145638),(277,1369121227842879528),(278,129758010237125),(279,6936818042712920203418),(282,97318457409704),(283,131953275027628),(293,129207381754012),(294,1153058409979224233),(296,1058470172212977850),(301,824258248618221716),(313,170428262178854),(315,855786745887121574),(336,8191340770308690239662),(337,1144051209986597076),(339,102768066568079616644972597),(341,1148545463832297679),(342,71939794188730202729177243),(353,1387141124380139545),(356,569483248557709473859642834972),(358,112162871140533),(363,140753260740789),(376,122106156644342787438133278),(384,2182528096533308155880859995368735913838593842278104612868),(385,139650796044470),(386,8633932013241554550938),(388,1004406083547447455),(390,122060556427471),(392,129207516233947),(405,579387977797812130688010534940),(411,1468229558850879559),(419,1612349146651025481),(422,1468220762757857351),(423,104466155479194),(431,131956228104398),(436,12986931216838931570757),(439,75263528319747961593839768),(441,162738995634193),(446,1148550411030216862),(448,8633923006042501120154),(449,1071986469458731210),(455,255039223659079492821659549700),(460,140202498285775),(467,188023938146383),(471,193520355377183),(472,16107839691),(475,72544109439018734414512264),(477,131957301846222),(481,8707854115119413436612),(503,1513254010252525640),(507,529898789746708007673102032949),(508,136903896236219),(509,131956362322120),(510,131955422757064),(523,77380144857964063674138800),(536,2089303612203088261587729672962052),(537,7822248249102035124376),(538,1148554810352271576),(539,120411020501188),(561,544986138151395353),(562,77380440014875343441166504),(565,77380440014875343441166489),(566,8523413695980216377540),(578,1531273906789916740),(583,1044962122311229598),(601,1540287703517159503),(612,139652943790294),(614,139652943757487),(624,1612358492499927119),(630,1148531167496462510),(634,210470662604424519479910858758),(635,119858982117430),(640,1153058408234557609),(642,22971103372340579086237702),(647,77077839584549566758051999),(656,1540363028318109766),(662,130306356609221),(666,131955087089791),(671,2029326516585909895176),(682,195720251088973),(686,8892389092256921264297),(687,1148544913472184495),(690,140203907571893),(697,117572721930475793989894150),(705,3925059116399015538713784497876054966666313732),(714,8671014676765800259753),(719,8117526774615044030617),(720,112161730027669),(722,1121523314298626201),(723,120410147766430),(724,175926021685273),(725,8855392028464831070360),(727,72241877839982844467003528),(728,999920078253916375),(729,128657491050555),(730,113812272791734),(731,5172628539734807906794770336891055),(736,139654151905466),(757,1153058407294771353),(764,2555846080552147868674356565639174),(768,72846525383869030970310809),(792,129207314604213),(793,195720250826797),(794,1603457396452466720),(795,93699573259368513571446868),(796,1787947744971767812),(797,102816485245076),(798,3547457),(799,14794631044877875544068),(800,15089787958356128956422),(801,881445952104505549421138804742),(802,140202699579566),(803,102266661855284),(804,20669964333),(805,140203907711196),(806,102765631471777043826049109),(809,3252489),(810,3350793),(811,170428262178838),(812,66526561083412),(813,14610163604140780027908),(814,14794640053176776130566),(815,14942204997467551956996),(816,1950081730946039843),(817,14351918195407746891782),(818,1582216129875072045039775274549252),(819,14610172612439680614406),(820,1819523525804507194),(821,1751969531393949754),(822,1153051812507123899),(823,3514711),(825,129207314636983),(826,3252501),(828,3186967),(830,1396163717200535577),(832,3350807),(834,193520355475481),(835,1153061707239088287),(836,140203907711164),(837,3547417),(838,3186971),(839,3219739),(840,3416411),(841,195720317820963),(842,3219821),(843,544982288719847449),(844,3285297),(846,131405465313438),(849,1153061707037761695),(850,3481897),(851,117276135003581472846323734),(852,75264192600716638376313001),(853,3285329),(856,126456320319590),(857,130857454854310),(860,103916332368027),(861,9408879927317589729454),(863,8191340775807120752792),(865,1148554810351927471),(866,3547447),(867,1396247838094508070),(868,8191345281054136459435),(869,69823657410009292986499225),(870,16107577515),(871,77380144848956864285180080),(872,120960776315028),(873,8634062626977201168556),(874,8121057316),(875,11807285334449135616032),(876,1058467972921114782),(878,3187015),(880,207264116482073),(881,124258908332213),(883,128655075303487),(884,8707854109071696756923),(885,3481929),(886,981894675970039877),(889,139648178307105),(890,8523395679380804190360),(893,17047617770),(894,3449173),(895,112712626946228),(896,1080994218401947820),(898,1585455091161882656),(900,3449175),(901,115461271264321231934701630),(902,8892375605649576738984),(904,1062978719374074029),(908,1153061708111732943),(909,1076469725167837367),(910,423388948212391961),(912,3514721),(913,129207314727108),(915,9187406393047214530718),(916,124258908332215),(917,119860995194939),(918,140754200256725),(919,76774611865835098239860862),(920,66499000712091072300875962),(922,3449191),(923,131957302050973),(925,140752388317397),(926,140752186966229),(931,7969952822025031942296),(932,14905469169396917846062),(935,130857454854342),(938,50583239729188),(939,9408825884671951364297),(943,122609909285015),(944,122609909039255),(945,15772328114),(946,614084758301793266685036757173),(947,108208232837426736717086790),(948,122608030023835),(949,1121523865061089433),(950,1121515067961434281),(952,15838453821),(953,136902687924377),(954,1245189),(955,1121523864993865881),(957,983045),(965,9371999948312939389012),(967,65289410679062857648423062),(983,1121523864993964185),(985,11438062316066811855016),(987,837761893560393765),(989,1080992568865448047),(991,139650460450868),(993,116558635663509),(995,8560081976653508829221),(997,1153061708514443471),(999,74961407666921880757280905),(1001,7870367300932083062545435076984836),(1003,128654940790836),(1005,999917329072120009),(1007,139650057068596),(1009,139653681676340),(1010,136905372393641),(1018,633902378027517762805140512943),(1023,25692219556204164505796614),(1033,99141657449598617896943640),(1092,76774611865835098239647836),(1100,534854781291855223646099546248),(1102,8560329690579088072873),(1103,7969961829224420925593),(1104,108207052178267416849866790),(1105,130857723322565),(1106,14462598659850004201478),(1108,255039224175588326885526994948),(1111,999919527893983386),(1112,15906726044),(1113,122060489072827),(1114,66527366266918),(1115,11073953900),(1116,2809977),(1117,66526762426438),(1118,140204444598462),(1119,140204444598494),(1120,3383607),(1121,3088695),(1122,66524614680614),(1123,1148544913472209071),(1125,129758144454826),(1126,1751918947952803844),(1127,14499483139698522718212),(1128,1148550411030585527),(1129,130307900022971),(1130,14832853164),(1131,2810197),(1132,50583239688228),(1133,1531274456545533971),(1134,1261037034668236822),(1135,129208120131762),(1136,463903200903602217),(1137,140202699612334),(1138,846779546229661850),(1139,28413151353713248679927833),(1140,1396172513494884393),(1141,186923151433801),(1142,7010587002960048496790),(1143,3481957),(1144,25300926532),(1145,1148548761293119647),(1146,8560118005450527793189),(1147,3481959),(1148,129206710624437),(1149,255041945107304749733985255428),(1150,66524480446484),(1152,140203907727582),(1153,140203907596495),(1154,128657088217147),(1155,23892369444),(1156,8670987643621889065156),(1157,855786745283059866),(1159,17181548747),(1160,1148554810352320734),(1162,1121518367436087446),(1163,195718774595620),(1164,66196547842207636906147996),(1166,8560329705973794521246),(1167,66524480446500),(1168,17181794485),(1169,968391031363518614),(1170,7646723457988056976607055422996484),(1172,1612476689999913039),(1173,2433145),(1174,117660227297366),(1175,27985748036),(1176,20669964293),(1177,20671004677),(1178,3088681),(1179,8120729636),(1180,991237),(1181,16107913402),(1182,66527836299334),(1183,3383679),(1184,116560715669588),(1185,1121523865061073065),(1186,3416405),(1187,119860995547220),(1189,414377898519330841),(1190,187473980727337),(1191,71939794188730202729169068),(1192,3514709),(1193,6287802019077125154196576016580612),(1194,66524010586132),(1195,124259512541362),(1196,5192893576766296567813323763294233),(1197,66526628192324),(1198,3547445),(1199,986406529182982294),(1200,171519927024729425192536324433333987704838),(1201,67103500542409780936261790),(1202,22817710085),(1203,140203907670206),(1204,121504155738132),(1205,66527836299302),(1208,1585317652476911648),(1209,1144036913717887150),(1210,66524614664221),(1211,3088705),(1212,66526628192333),(1213,8117540287063797637321),(1214,68623484603344481870584804328905768964),(1215,3514649),(1216,16175177884),(1217,3416421),(1218,1148548761561784510),(1219,3416373),(1220,2302073),(1221,382840057213919257),(1222,1153058408301519029),(1223,196825936937063),(1224,1153058409979633880),(1225,2891897),(1226,7261375016048658590300267094343684),(1227,1153061707843297487),(1228,1148521271623344282),(1229,2916357),(1230,4706091024657837537550369744863419),(1231,8560329690579020964008),(1232,382846104058011673),(1233,194069977014292),(1234,153933305774088),(1235,71939794188723605458084010),(1236,66526158290964),(1237,8120606725),(1238,1612349146651091017),(1239,128657088274516),(1240,3383639),(1241,3984960624771434192937),(1242,1148554810352296158),(1244,1582161660512826952449269436645382),(1245,227055460081734),(1246,140204444549336),(1247,999917878962176201),(1248,69520614136210963471056981),(1249,1153058408301502617),(1251,8191340772507713487006),(1252,1585336893124976672),(1253,9372067505057135509588),(1254,10330505466592283009044),(1255,77380144830941916288123055),(1257,140753663336636),(1258,67103500542409780936302778),(1259,1148554810351870127),(1260,15168266418),(1261,119860996030548),(1262,59379802611785),(1263,1387155418501259289),(1264,1585317102452645968),(1265,1540287703718486089),(1266,8121057348),(1267,195720318197833),(1269,1612349146650828835),(1270,9408825884121323061434),(1271,1765455589385273416),(1272,999919528095400138),(1273,14315015698961427202052),(1274,1612349146650828841),(1275,8781690634857973596329),(1276,129758144463067),(1277,75263528436841002149552264),(1279,23892697124),(1280,3800452668132514504777),(1281,169328750534692),(1282,170430141227039),(1283,153933305790472),(1284,12101964941685715771400),(1285,1441184320042999840),(1286,1441185969578876953),(1287,8117526774615043907737),(1289,175925551824927),(1290,140753663516892),(1291,67103316034430050258829470),(1292,140203907703006),(1293,3800421132487614603289),(1294,1071985919098437788),(1295,140203907309743),(1296,169328347684884),(1297,104466155479210),(1298,1148544913539522743),(1299,140203907596471),(1300,544992186069606473),(1301,23623073809),(1302,8892402629447102578844),(1303,140201558532283),(1304,139654083371063),(1305,1612347497383387183),(1306,66526158331940),(1307,1067477920552427668),(1308,594275904210571140566650159157),(1309,1387155418031357977),(1311,7932955736241568293017),(1312,968391031027605652),(1313,1860038328989442073),(1314,1612345296145539113),(1315,121510733455532),(1316,66526762426390),(1317,1540282755446136857),(1318,414377898989232148),(1319,17979801899743489780804128012716627198245723273025945826541572),(1320,1085498367852232874),(1321,1085494517682479270),(1322,66526628192276),(1323,23892697156),(1324,8191345281055881379998),(1325,169328347783188),(1326,15905792068),(1327,572017632728244265),(1328,423388948346626073),(1330,66526762467353),(1331,195733739708461),(1332,195720317935657),(1333,130857723322570),(1334,15385557452105359728676),(1335,1153058408234393753),(1336,614082641722238621718240624804),(1337,10920756240955117699105),(1338,15772303538),(1339,17180762173),(1340,65289853518029061671321752),(1341,140753663385813),(1342,169328817643561),(1343,8154442768665032409258),(1344,9187446923243293974664),(1345,855787295844245658),(1346,42207857228854686786719679103767298250),(1348,170434436251703),(1349,23892369516),(1350,136905372278937),(1351,7896161310237211942935),(1354,193520221159449),(1355,495452590168531014),(1356,495452590168531017),(1357,6287802019077125167707374898692100),(1358,17181802557),(1359,66526628192329),(1360,69824827285529),(1361,999917878962200774),(1362,1148554810352017561),(1363,7010609527555859275949),(1364,1148548761762652315),(1365,1017928976990388404),(1366,1153061708312830127),(1367,188573156950054),(1368,140203907670238),(1369,1153061708111864030),(1370,10920801280799883427865),(1371,1153061708514156719),(1372,1369127825113989160),(1373,140753260478620),(1374,13691756725),(1376,175929175679008),(1377,1153038615817199803),(1378,170427993694255),(1379,14094524594),(1380,1860043277261791305),(1381,5152301556430506447390798421229720),(1382,170431751839791),(1383,11437481281888174194743),(1384,130307832791211),(1387,140753663393979),(1388,128657088569428),(1389,918837140670292132),(1390,8154316667875466035357),(1391,193520221216799),(1392,9445818460807802511536),(1394,1071985919098839210),(1395,8633891473697612832933),(1396,12080996517),(1397,136901614280841),(1398,972895731106488470),(1400,139652608213087),(1401,14631256191),(1402,169328750534697),(1403,981902378591313972),(1404,22817710157),(1405,1148547112294113455),(1406,1153045763515326662),(1407,139652607492155),(1408,17047437371),(1409,195720250761257),(1410,1153058409375260825),(1411,23623090193),(1412,139650057699387),(1413,1153058407294886041),(1414,1153058408100192409),(1415,995415378645057725),(1416,207264250781766),(1417,7932955736791659724953),(1419,1585318751988457545),(1420,8117535783464170193049),(1421,9445818464107208777777),(1422,140203907580091),(1423,8191327264458147291289),(1424,15385557452105359728681),(1425,140203907522747),(1426,1153058409375523029),(1427,32947139636540034250833924),(1428,8855473085561676660904),(1429,14499559723433250127876),(1430,1085496718383702214),(1431,56498437496288963642952000015119286276),(1432,169330495365149),(1433,1720444883556876335),(1434,1261055728110739476),(1435,175925820301343),(1436,544986138151395347),(1437,164710790219348615680687848509619228950532),(1438,462798143642073377909074563627525817286660),(1439,162730472669201),(1440,8523364151435908800665),(1441,1153058408234410137),(1442,1144016572148334655),(1443,21475328017),(1444,66524413337641),(1445,1477227411921223688),(1446,8670969634171114709166),(1447,140753663074477),(1448,983013855503596981728575774744),(1449,139652338770006),(1451,8707854111820140208284),(1452,1540282755445858323),(1453,118478235595455469220659206),(1455,544992183921860649),(1456,169334790332457),(1457,98966449619093),(1458,1333094629511577608),(1459,162731278016519),(1460,8781690634857772146863),(1461,193520355352608),(1463,13691756731),(1464,1531274456545533981),(1465,186922681409565),(1466,8707921672961711882405),(1467,120411020501140),(1468,8117535783464169840788),(1469,10256777031044749778965),(1470,990910129817329860),(1471,193520354959381),(1472,7859263338287885222045),(1474,141304291860606),(1475,990910679573217483),(1476,631421964218832994419017760942),(1477,175926021586969),(1478,119859586498715),(1479,22951944199),(1480,162731278016529),(1481,1067457028019355804),(1482,1080995317913796767),(1483,544982288182976537),(1484,8892389116999288766630),(1485,1387141674135920659),(1486,170427993677846),(1487,65893504672012993299824796),(1488,100065961246871),(1489,1148544913002586302),(1490,1153061707843092655),(1491,140753663393973),(1492,117579473290159396143366150),(1494,8117553796212875288733),(1495,1531273906789720089),(1496,1148544913472151727),(1497,140753327792309),(1498,139653681234011),(1499,140753663336629),(1500,14631256171),(1501,7859159753297432559769),(1502,1121513418693992617),(1503,1724175665335251888982071854546948),(1504,14124447072712326717601454937149063172),(1505,1153061708111863998),(1506,1153058408301404313),(1507,1153058408234295449),(1508,65289927187889774153334920),(1509,66524614721561),(1510,66527701671977),(1511,1387249438556594212),(1513,170432825581606),(1514,131953475428411),(1515,1121518367436087494),(1516,1153061708312797359),(1517,186922681638989),(1518,544996034964021289),(1520,1540282755446136863),(1521,139650191056955),(1522,1787985132394184775),(1523,6936839128509930919050210349023236),(1524,990912328840544404),(1525,120410819035284),(1526,66526292525078),(1527,71939609680754869359984808),(1528,1540281106178695193),(1530,1121523315305283753),(1531,1144030867007455301),(1532,1144045709810909342),(1533,8707921675162345603239),(1534,8670825501388973662362),(1535,136901614297225),(1536,8781695141206178521257),(1537,1441321209710420013),(1538,252553672137058329290067722244),(1539,9408686257138100986026),(1540,106397868765997447428767776),(1541,8670969634171383144620),(1542,84632629630279792017752086),(1543,8486331036855090610326),(1544,1148548761762881719),(1545,1148550411768807614),(1546,129207516225749),(1548,8781708649254738043036),(1549,188022595969046),(1550,140203907596478),(1552,84633441404112625549664278),(1553,1387249430033768484),(1554,9408807852129016660127),(1556,188022595969094),(1557,1540287703517159497),(1558,117658147291287),(1559,140203907727550),(1560,1062978720179380399),(1561,10330568524683647590420),(1562,169328347734036),(1563,8523224525002509721750),(1564,103371791689222865970217054),(1565,1585336893997506640),(1566,188022327468054),(1567,9187325324955051458708),(1568,1148547113099509926),(1569,9445881516148173267102),(1570,102266259726501),(1571,64382716206256697879199880),(1572,13221437548),(1573,8006846305223574782101),(1574,995399983804268701),(1575,8892321538262712098969),(1576,9408911463510701727930),(1577,71939794188730202393526444),(1578,129206911951029),(1579,103915929665685),(1580,8560262143732711194760),(1581,193520355418141),(1582,51682751193117),(1583,8043739782374401204373),(1585,122607761555607),(1586,927841590474686518),(1588,122060220711062),(1589,1148536115768443030),(1590,7859159754946901352601),(1591,5030567484122876373856105905963156),(1592,1121517267924459716),(1593,9408915964910835785879),(1594,8781690628810659405990),(1596,1153058409979240617),(1598,8117540287063797440665),(1599,71950185134221700277074390439453442067),(1600,1040435979809628329),(1601,131407411994782),(1602,9445818463005819003055),(1603,1071983720075550886),(1604,13909817926208595599396),(1605,130857387614374),(1606,1148544913002389679),(1607,9408668240539762811033),(1608,1148536114157699222),(1609,1040442027123564713),(1611,1148531167496429742),(1612,140201558532279),(1613,14906410396426378215456),(1614,140203907334319),(1615,1053964920902049951),(1616,140203907522741),(1617,130857387475110),(1618,8560226110537645736072),(1619,968391031027835033),(1620,6936804533563641110676),(1621,990910129817165977),(1622,1148547113099706558),(1623,132507192090782),(1624,66498779337643686885818421),(1625,990912328840552602),(1626,1612347497383321638),(1627,1612347497383321641),(1629,9482621869813164056745),(1630,767553957406875630823654162436),(1631,72846488485888830205403332),(1632,129757137699003),(1634,1080992568194859165),(1635,1144050660902011100),(1636,1117024661064188012),(1638,1080990367828598855),(1639,4685954936513512529990),(1640,121510263587013),(1641,139654084608095),(1642,841827035144166993446876348422),(1644,13909898957461213659196),(1645,23891517517),(1647,128655074746422),(1648,1148540515224379579),(1649,84632703417257186367586324),(1651,918837140468826260),(1652,1062978719843868847),(1655,17047568570),(1657,1148538865957069002),(1658,11476992165),(1661,6936791021115222990996),(1662,837768498012176421),(1664,7822266264600257527964),(1666,999920078253867205),(1667,16108044474),(1668,10331257661748231208982),(1669,8191340774156578275486),(1670,1058467972921155770),(1671,128653061865505),(1673,8523251546600273993878),(1674,999917878962102451),(1675,855786745685713044),(1676,131406606360750),(1677,6936800029964349243545),(1678,846777347407642772),(1679,1148549310444986551),(1680,995395035397914781),(1683,76774611775747709710614620),(1684,1144016572014461054),(1685,128657222787167),(1686,128654135222312),(1687,136351925076075),(1688,636374026570472869088296730760),(1690,8707921672961711890605),(1691,7221379650771100442851810400665606),(1692,17047617595),(1695,1117024663211049028),(1696,7822239234750920949799),(1697,8707723493685574607012),(1698,122608030015637),(1699,67405510600343111440179366),(1700,103371644043204984734203962),(1701,8117553796212875280533),(1702,837769594772381754),(1703,9408879933363896836265),(1704,64685132263725575643144350),(1705,1144046262788341919),(1706,126456320483430),(1707,16107651199),(1711,74960116246199239473037460),(1712,103372529342778942411227223),(1713,136355146842232),(1714,66526158290973),(1715,954863182198333499),(1716,131953609662523),(1717,103371644043211582743494740),(1718,103371644043204984465768502),(1719,846777347407683748),(1720,963872583362273338),(1721,8117540287063797244057),(1723,8191322758108935348379),(1724,1396172513293557801),(1725,8117553791813754970268),(1726,75263454537274166670033052),(1727,414377899526103081),(1729,1080990368769048647),(1731,1035927978377003071),(1734,628943061087708304366296563838),(1735,76773504971112083230613572),(1736,1040455773703495846),(1737,1053942376886517823),(1740,9445818463006825767088),(1744,954862088324022309),(1745,1040455772025512107),(1746,70729982767761952366329962),(1747,9372026984762365960366),(1748,8080633281519486935193),(1749,116560715833428),(1754,131955624050757),(1755,1058458075168858268),(1757,12618626906386405867542),(1760,1585318752055582791)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2108301 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16be02c869d0b5d 0x1cb22f4c14f0fd5 0x323c02c472d8c4e 0x142e5d8859b0a16) (w 0x1ca239fc2fd1a25 0x13a4371474d89d2 0xb2c0f682b69053 0x162165c23b19ce)) (q (w 0x1674471489b955a 0x53418a48a79136 0xc6c274891c9157 0xa82456c4c10986) (w 0x352a150c4e90556 0x343465648c9873e 0x64c2a98cc891ff 0x13a424785130dd2))) (q (q (w 0x229c1fd861700b2 0x124426084c30e5a 0x1cb420084910eca 0x161c314889a8dd3) (w 0x1ba626084c30dd2 0x11cc44dc0f30b4d 0x100424888a788ea 0xaaa374c6e90abe)) (q (w 0x1ba2155c05909d2 0xc7415048ad915a 0xa8637488ad0abe 0x173c3a889b10a41) (w 0x22b61a188930dd3 0x14dc24f84e91a9e 0xa86471872d0542 0x164079849108e9)))) (q (q (q (w 0x157c20084e908da 0xc744f8490d8542 0xa84200890d1227 0x143415782228543) (w 0xabe274832d08f2 0xa862488b1d0541 0x11b6274846d00b1 0x100418d83230e61)) (q (w 0x13a4150872d0b6e 0x1cc2286c49111c6 0x100448e848f0636 0x143426184c10542) (w 0x16de6b486c68a1b 0x1aca286c4e90a19 0x1432359c59d0326 0x18a453d450d8922))) (q (q (w 0x2aaa286c50d0d8f 0x37431285070a16 0x10dc5f589d508b6 0x11cc18e87650542) (w 0x141e39684010a1a 0x141a285c9d50c49 0x23f444945078922 0x154c41386090576)) (q (w 0x172c11f889d1992 0x2fac03884e90646 0x11cc18e872d1562 0x11cc18e87650802) (w 0x141c28682a10802 0x226a150c4910e5a 0x12f423a84730abe 0x12f428545078802))))) (q (q (q (q (w 0x14246bb8a588a17 0x11d418e85070a16 0xa8425e840108e6 0x12441cc45078922) (w 0x12f42af88f300b2 0x13a4248899c8a17 0x12f4200850b0b36 0x257a283c2a10a0e)) (q (w 0xc744b1813506c2 0x100423a850708e6 0xa8624882a1097a 0x11c41c9890b0079) (w 0x116c04488e3065a 0x1cb42008beb086e 0xa8425e84c106ca 0x154c4f288928a0f))) (q (q (w 0x3c4197872d16ae 0x141e67085071966 0x3322285cac30c0d 0x56c3048553038a) (w 0x209c12382490576 0x14bc2e78753130e 0x171c13c88930eca 0x36c20e845b01a2)) (q (w 0x1074038845b01ba 0x338425e840117d2 0xc8415085070e5a 0x32c2068c4910a0e) (w 0x224c4268827057a 0x1cb420080db8eca 0x1da2283c0d1097a 0x2e4a286c6b9198a)))) (q (q (q (w 0x143465947318e6e 0x34426185070a1b 0x13f2068c6c70922 0x18942b585079b06) (w 0x173c3ac88f7110e 0x288c047844505f2 0x258c08582f90d92 0x11d41508beb086e)) (q (w 0x344239831d00a6 0x229a047c6c70802 0x1da6068808f0802 0x11cc3b4831d01b5) (w 0x36e396840101a2 0xf7c608831d1a15 0x111409a80591742 0x11d406d85b1087e))) (q (q (w 0x100406884730646 0x722047c6c7011e 0x23a06dc23302de 0x18a4449408f8922) (w 0x23c068872d0e76 0x3460b781c2811f 0x21d22d8cafb11c5 0x12f442e88871452)) (q (w 0x9e2150c2a1093e 0xcbc391473b8506 0x1cb415088928ed3 0x305404742a18d8e) (w 0x2d8c5f4408f8542 0x242a150c40108ea 0x23c19d8919025a 0x2cd43fc489b85f2)))))) (q (q (q (q (q (w 0x229e4d287e8913b 0x74453889d10e9 0x13bc00d86db0caa 0x1d6c4bf87531306) (w 0x67c538401b8bb2 0x1c436a801b02b6 0x9fc2e583a3146e 0x30b40e78217007a)) (q (w 0x8ec51182cf069e 0x154c39b889b141e 0xd9c39684010816 0x6e17c84bd011e) (w 0x24620e7c5250381 0x2dbc16882d3067e 0x6c047818f0c12 0x10746258be88037))) (q (q (w 0x13a42e546558802 0x6e00d88e28db7 0x226e29880210711 0x2fa432a81171989) (w 0x1ae46624655811e 0x130c28686548d73 0xe9426d450d8036 0x25fc10343ab8756)) (q (w 0x1c4103c5d90eb6 0x8e45634655941e 0x12f45f48d4b0caa 0x1004047850d0036) (w 0x6e248808f0676 0x242c3808c570c11 0x2fac096844f08f2 0xbe40478401086e)))) (q (q (q (w 0x1cb46b1450d91c6 0x1436248801b0a1a 0x143432ac33b011d 0x30cc52186828a1b) (w 0x85c13f814f107a 0x12f443b849f1446 0x8ec39688e305f2 0x23c6d487610ff6)) (q (w 0x1cb45f48071097a 0x6c396888f1a5e 0x6e32a84910a1a 0x124423a8d050259) (w 0x4b600d808f0802 0x7c415882f90b4d 0x63c23980f30e02 0x8ec2488475059e))) (q (q (w 0x143600d812d0802 0x2a9a2d3c6c9180d 0x1004489465585f2 0x10042cf82a08d07) (w 0x167e5ca8aa88543 0x81a341c01b0d05 0x36a427485cb0472 0x2fac038808f16fa)) (q (w 0x342c2cf84010922 0x6c200849108ea 0x358c341812d0a1a 0x232200dc72d0a1a) (w 0x10042488beb0b62 0xc4400d412d8036 0xa640e0401b825a 0xcec248801a825b))))) (q (q (q (q (w 0x24bc3a9401b811e 0x6461188190811f 0x10c2103c3730f69 0x147428b437382c6) (w 0x14740bd450d8b0e 0x167e00f81c28b0f 0xbec31245b18326 0x1b2600f8c468d07)) (q (w 0xcb200dc6c70035 0x1c041df84e9115a 0x12f424f803d0a5e 0xd0423882ae8d8f) (w 0xec48581f70caa 0x6c39b86c70a5e 0xbe431085fd0812 0x8b41e18cc0855f))) (q (q (w 0x16aa116c3fb055e 0x65c23c80bf01c2 0x11542748513091e 0x8b435980250036) (w 0x2fe25e84c30812 0xa94304852d0659 0xd9400d84710b96 0x3302070c4bd0982)) (q (w 0xbe448583930ad2 0x2172070c0e108f2 0x8b6304855313ce 0x2dbc2fe83210785) (w 0x1d4c4c18869045a 0xfec00d88930b9e 0x242a116c2f90c42 0x382152c8d508ce)))) (q (q (q (w 0xa9405f8409045a 0x23dc28340bf85f2 0x224c2e788870eb2 0x12f405f856b0b3a) (w 0x11e435c8d7a817f 0x3862e385190646 0x8fa0edc1f103b5 0x10242ce80e1032e)) (q (w 0x102405f86db0986 0x181c398860281c3 0x21741b48520832f 0x1d443ad89b10e42) (w 0x11f444985cf1a7e 0x6c25e849f01c2 0x1d444d88c3881c3 0x2fc07080f50b9e))) (q (q (w 0x2fe00d84bd093e 0x24da070c4090db5 0x8b60b48a5b081a 0x2044157c5251801) (w 0x18cc1a18583045a 0x209c2908af916e6 0x21a43d38789111a 0x261c4d88721160e)) (q (w 0x1d443ad8983128a 0x80424f85cf0ea6 0x167405f8367097a 0x21321a0c8930036) (w 0x281441d43658bea 0x1fe4331881111da 0x51c04a89f3045a 0x10b449486330b06))))))) (q (q (q (q (q (q (w 0x221c2908b7315f2 0x1e2443a888d104e 0x80417c88690f4e 0x1d4c4c389451306) (w 0x26c4460875911ee 0x1d6c3908b070ea2 0x8b668381478b9e 0x2b7c09384890fa5)) (q (w 0x261c33586690096 0xe4e482884286d3 0x233c1e1cbdb09b5 0x22940ac815f1656) (w 0x317450280a50862 0x8b20afc34b128a 0x2fc1b3801b093e 0x2fe44984bd0682))) (q (q (w 0x1cfa070c23b01c1 0x3841b2422d8472 0x5dc6514341817e 0x8b441c82dd04ca) (w 0x10ac2168343012a 0x26c41a088731096 0x127c2e787511182 0x2fc070859d097a)) (q (w 0x2fc0708d62845b 0x333421540e1845a 0x8b62e787511362 0x37406c83bb070d) (w 0x95c30480f10122 0xb3c1a782a50c76 0xbe411d84c10036 0x1b4c36a833902b6)))) (q (q (q (w 0xb3c0c786550aa6 0x155407e83650476 0x23dc4c188871252 0x1d6c3908b070eb2) (w 0x25144b2822d06ce 0x21a421583430ea6 0x1d444d8849f017e 0x2234070801b0b9e)) (q (w 0x2fe44984bd10ea 0x6c06cc3f91a0d 0x147c35940bf817e 0x20745a4880681bb) (w 0x28d2070c86b1086 0x213c07ec84119fa 0x4443af8c6e854b 0x1154261889902a2))) (q (q (w 0x44601284bd0036 0x36920a8c3f7103d 0xa9414b81110bea 0x3272070c01b01c2) (w 0x37450f80e105fa 0x22ec42240dd817e 0x186c2dd40e1909e 0x2ba40ba822303f6)) (q (w 0x76c2de41118b1e 0xa641bd82fd0322 0x4442d881c3039e 0x163c1188193055e) (w 0x154c15d86888223 0x33f44018bcd123e 0x203a0bac84f1032 0x17d444788251692))))) (q (q (q (q (w 0x161c50f811102ea 0x2fc2b280bf01ba 0x44650f80be81bb 0x18a420b82131939) (w 0x3740bd858f0982 0xfbc1d74175817e 0xbc46786f7114a 0x191c62d85550c66)) (q (w 0x25144b289830402 0x26c4215834b171e 0x1d6c3908b070d62 0x5d41b387530ea2) (w 0x37408885650726 0x64600d849f017e 0x10b416e80a512f9 0x1f54442884b1072))) (q (q (w 0x1d440c889b10f0e 0x127c3148bd90ba6 0x3d405f858f0402 0x37425e801b0222) (w 0x99411887c68323 0x2304696801f1406 0x1d445af87f1130e 0x174c16e8b970ea6)) (q (w 0x2f6440f8833057a 0x21c42c786290aca 0x64400d8861108a 0x5ec0ba811101ea) (w 0x2fc25e801b01ba 0x105c1bc89ce81bb 0x87410989910a2e 0x1dc361862b0a36)))) (q (q (q (w 0x6c05f858f01ba 0x127c58840bf8982 0x5dc2db40dd90c2 0x14841a18c4116d2) (w 0x1d4446089b1109a 0x12f42cc8afb093e 0x224c2e780bf09ce 0x166431487f48223)) (q (w 0x44605f811102eb 0x29405384310855 0x26c41328267030e 0x359c2ec87511182) (w 0x5ee3e287811062 0x91c59b8b5906e5 0x1e0440e82bd1406 0x261c4d8863d0f8a))) (q (q (w 0x1d4c3a8875d01ba 0x210c0bd86310b9e 0x80425e886115f6 0x3d4432801b093e) (w 0x2bec25e801b0222 0xd2c4b040dd817e 0x2114416842b085a 0x3d20bdc7991092)) (q (w 0x12f405f8afb0dd2 0x32f20c8c01b093e 0x221c41d8d690696 0x5ec460878910ea) (w 0x26c43ad8721160e 0x2bec07a85cf0ea2 0x12f410080bf0a72 0x117c305801b093e)))))) (q (q (q (q (q (w 0xd2c1b4417b8322 0x38440c842d18b6 0x1df43cc8849108a 0x14e4100860b08be) (w 0x18f43a889b10ea6 0x1d6c3908b070eba 0x127c57d80f50b9e 0x44406e817b0c62)) (q (w 0x38605f801b097a 0x26c45ac87691351 0x26e20c8c5cf0ea2 0x209c5ea8b37172e) (w 0x10b4443834b0322 0x18f43a889b10402 0x1d6c3908b070eba 0xd0c00982610b9e))) (q (q (w 0x12f407a86e910ea 0x18c400d849f15f6 0x44407080bf02f6 0x37605f817501ba) (w 0x139c2cc821915c9 0x1652070c01b00ee 0x2f0a088c4e70a46 0x6c03b80e10c4e)) (q (w 0x2fe47180bf01ba 0x14642048323138d 0xafc46740dd89d2 0x14c2af80dc81c3) (w 0x167405f88c7043a 0x5d61a58be681bb 0x5ee2d3865511a9 0x21a20c8c3b11949)))) (q (q (q (w 0x23044a941cf8036 0x24020edc5d90ea2 0x2fc0e782198b1e 0x8b41b38146839f) (w 0x2dcc3324147884e 0x208c25684a90c66 0x2dcc5274223910a 0x8c641d8827045b)) (q (w 0xa5e17c80bf0c49 0x1f4444285550445 0x12b43ec82308447 0x26c45c78223130e) (w 0x260c4a289650ea2 0x173c3ac88f70ea6 0x14c41db8ccc8463 0x2e46a880d701a6))) (q (q (w 0x8c411e804d04fe 0x88c27e8343111a 0x1a7410d8a23028e 0x25945c782970ad6) (w 0x260c4a288f71362 0x173c3a987590ea2 0x6c100805300ae 0xbe457d842701ba)) (q (w 0x341c0a3c893039e 0x88e25489528403 0x9cc11181750855 0x1f64443884d1076) (w 0x2e3c1008599037e 0x251446089b112ca 0x2fc2e787530ea2 0x109c00d814701ea))))) (q (q (q (q (w 0x2fc10c81cf01ba 0x51e2568be081bb 0x73e5f684fb04d1 0x2fc2af8219110d) (w 0x37410c88748403 0x16bc40840dd817e 0x14bc06a80d713ea 0x10e450b80b71076)) (q (w 0x14c27e8343010a 0x15c05f84050abe 0x37417c89850ad6 0x8642e9875911ee) (w 0x5ea06ec201017e 0x2fc06e823d1166 0x1b620bdcd0701bb 0x1f3c1c2420180a6))) (q (q (w 0x64618e83b10322 0x37410c820102f5 0x86444940dd817e 0x22fa06ec0dd017e) (w 0x6c06e80770b3a 0x36d469f40dd817e 0x164079847508fa 0x2ac405f80dd0036)) (q (w 0x5ee05f86250b36 0x267a100c59b00b1 0x5e40ac41918322 0x2043a989f3119a) (w 0x295419a87ff1672 0x20ec40888270b9e 0x1f643d387891126 0x6442928d3f10d2)))) (q (q (q (w 0x172c15a81dd0396 0xc8c23e85ff11aa 0x13a423a847b069e 0x6c06e820101e6) (w 0x2fc31286231562 0x11b20acc40902f6 0x5ee00d830d19a2 0x2fc0ac82fb00b2)) (q (w 0x26a20c8c40901ba 0x1c431d41cb8666 0x28d44d4815b0433 0x149415542238666) (w 0x77c278423181ba 0x13a41ac8bee852f 0x64411880dd00b2 0x1b520c8c15905f6))) (q (q (w 0x8040c841df83be 0x5660ac82fb01ba 0x166c02c80f30609 0x56460882f7047a) (w 0x1e7a0acc0bf01ba 0x646009800f17da 0x10aa100c5f51059 0x29461e42318952)) (q (w 0x1e7a14cc663119a 0xa96009800f085e 0x2be11c80af0e75 0x341a157c07d0821) (w 0x56605f8ab102b2 0xafe0c482e504c9 0x28ba118c34b0461 0x21a44a08c1d1206)))))))) (q (q (q (q (q (q (q (w 0xdf217ec0bf0036 0x221c186c6290d46 0x140c214815e8683 0x2cea0afc94512ca) (w 0x57c0c382631806 0x23dc4c381cf0a7a 0x1d6c39088c10eb2 0x25144b2875d0c7a)) (q (w 0x26c411881470ea6 0x5820afc5d30ea2 0x10c462d86610106 0x19c44b285030852) (w 0x23ec052809f0cc6 0x23dc3ae81cf0a7a 0x1d6c39088c10eb2 0x51c3a9894512ca))) (q (q (w 0x174c3a889b10462 0x15ac48087d902be 0x5865b98c7e82bf 0x288c1a78ae7020d) (w 0x584413823b059e 0x22a4347826705b6 0x1f6440888a511f6 0x41e4a2829d08be)) (q (w 0x307416d81671979 0x57c27f89f5020e 0x23043ac88f70036 0x25144b2875d0c7a) (w 0x26c411881470ea6 0x23dc51985d30ea2 0x26c415285d30eb2 0xd0417e85d30ea2)))) (q (q (q (w 0x41e05f80dd02b2 0x18a4351890318c9 0x37405f81071076 0x1ef41168818820f) (w 0x51c1b285650bea 0x23dc4d88965054a 0x1d444c18945130e 0x1ac42e987530eb2)) (q (w 0x564083820105fa 0x21d4186892c820f 0x41e06e80bf020e 0xa7457c8a6700e9) (w 0x1f543c3860b08be 0x25145b989871306 0x159441285d30ea6 0xc0203ac01b10ce))) (q (q (w 0x212c13986570312 0x26c45b9823100ea 0x260c4a289871182 0x174c41287530ea2) (w 0x20e444688850aca 0x1e1c3d287d510e6 0x56400d810710ce 0x41e186889280eb)) (q (w 0x2fc00d807501ea 0x76203ac15901ba 0x3c4680815f83da 0x5861678a23069e) (w 0x73e2d18c990c49 0x2fc44283410d61 0x240c64b420181ba 0x3072180cc1d05fb))))) (q (q (q (q (w 0x2fc06e81cf192e 0x35c298838c839f 0x254684828701a6 0x21740bb804d04fe) (w 0xbdc00d89ad09fe 0x1d6c47b897f047a 0xf640b085d30eb2 0x304417b856b07c6)) (q (w 0x240c100801b01ba 0x1d405f8159039e 0x58665d839881a7 0x73c48180d31a0d) (w 0x34e0ac8075017e 0x2fc069830110e9 0x224a069c07501ba 0x34c03a80bf11a2))) (q (q (w 0xa640528b9c80eb 0x34e32d89f30c72 0x33cc23d85fb0559 0x187c02c839d0812) (w 0x2fc06e86830c4a 0x5642cb8b4c82b3 0x15320acc0dd017e 0x33cc60585fb03a6)) (q (w 0x1d20e7c39d0812 0x73c30f415982b2 0xb942fc41cf8b2e 0x25940ed420185ba) (w 0x26c41188753128a 0x314214cc5cf0ea2 0x56403a82ad817e 0x13f41a581da8603)))) (q (q (q (w 0x1e74421883110ca 0x16442b587810f8a 0x6c2e7875911ee 0x8c41008a9a83b7) (w 0x51c46087bd1092 0x8062e787511362 0xb740b38299110d 0x2594100875d0c7a)) (q (w 0x8062e78753128a 0x1c8c23e832f12b5 0x2fc03a82998622 0x80441b84fd0686) (w 0x15ac29c860b08be 0x6442e7875911ee 0xc042c8815903b6 0x76e03a80bf1432))) (q (q (w 0x21a2100cc971959 0x6c03a80bf1432 0x208c66a8a028603 0x13ac23e840f0132) (w 0x21243e884090622 0x80605f80dd0402 0x23dc14cc98f0531 0x15ac10085cf0eb2)) (q (w 0x6444c38159055a 0x173c3a989450602 0x76e03a80bf03b6 0x2184312856b0531) (w 0x1d6447f887111ee 0x1d40ac801b0b9e 0x2fc68681db017e 0x31420edc15900ea)))))) (q (q (q (q (q (w 0x76c05f82018b2e 0x103a0edc07502b2 0x8464a289870422 0x6c0ed88ff01e9) (w 0x1d603a8159017e 0x17443ad897f1a11 0x25400d834f01eb 0x11ec191895f0162)) (q (w 0x307402c80f3080a 0x13b405f80dd00ea 0x158c388415981ba 0x337a0edc4051816) (w 0x1d44460884d0cae 0xd844af80950ba2 0x30742d1815900b2 0x37403a8985017e))) (q (q (w 0x31cc1b0808482b3 0x261460e85a302b2 0x56605f80dd00ea 0x4ec09b88af0109) (w 0x37402c8159080a 0x217209dc0bf00ea 0x76c47f415991d6 0xa6605f80750276)) (q (w 0x8fc3d9828d0381 0x232c4ab8c4503d6 0x117446a85fb033a 0xcc08483270622) (w 0x230431180dd03b6 0x1d405f8a190ea2 0xa6409d85cf0036 0x27b2019c07506a6)))) (q (q (q (w 0x1d40ed8033073e 0x221a019c13b017e 0x2d40428343127a 0x15ac50c80590066) (w 0x1d409d8299130a 0x3432019c0bf01ba 0x2fc019813b03b6 0x11240bd403380ea)) (q (w 0x10141b1843900aa 0x21402a80dd016e 0x1d405f803306c6 0x42613a8ca2816b) (w 0xd8c2cd8085016a 0x2d601980751746 0x35406b81f31021 0x21421c89f502ee))) (q (q (w 0x15ac1f1888709fe 0x14bc20280dd130a 0x2d42e7875911ee 0xcc03a80bf1206) (w 0x11cc23e815881ab 0x2fc481840507b6 0x35c544808481af 0x230443480d505b6)) (q (w 0x173c3a98751128a 0x1d4481801b1076 0x1d5a06ac0bf0066 0xcc03a80d50892) (w 0x6c22e86be81ab 0x35c1ab8a1681af 0x1d420280bf01aa 0x3d206ac03300aa))))) (q (q (q (q (w 0x25405980911a2e 0x11cc04288d5092e 0xbdc60883df07c6 0x1d4481801b080a) (w 0x35e05f80d50066 0x1d6c4bf8c211819 0x117444d85cf02c2 0x21421c80950166)) (q (w 0x271c1ed83d5063a 0x2d406a80d703d2 0x2fc4818055080a 0x1d600d803300ea) (w 0x2fc03a81cf0401 0x2fc08340338066 0x309203ac03301ba 0x1d469740858a1e))) (q (q (w 0x224a03ac033111e 0x1d401980bf1432 0x164455880d88067 0xcc00d8077117e) (w 0x34846be401b817e 0x1d62c78bd88067 0x2be411881470cc9 0x261c4d88a6716e6)) (q (w 0x1d4c3a88983128a 0xbdc31140b58baa 0x3562cc81be817f 0x33ba06bc2bb1961) (w 0x48413340d98036 0x51c43c40dd8246 0x185c30c814081eb 0x2340fd803c820f)))) (q (q (q (w 0x48611d825915b6 0x21b443c89e11105 0x1db45de844700ee 0x114408a80e68247) (w 0xe22073c08d0522 0xf0424e411587e2 0x132c00d84d08277 0x1641a88114828f)) (q (w 0x172419641158672 0x17bc44a41598b8e 0x270c0bdc62702c3 0x139c29186a8837f) (w 0x21a423f8a01110e 0x1dcc42e81bf08a2 0x17cc44682390942 0x15242c881608383))) (q (q (w 0x7e404388b10652 0x280444384e70b96 0x114442e886908fe 0x8e414584a108a6) (w 0x6fc0e085f3111a 0x70629185e4837f 0x920e7c0031765 0x17bc43f41db86fe)) (q (w 0x52e241814a83d3 0x2f5a0fcc3ff0e8d 0x80605b813d0636 0x8fe22183ff15d9) (w 0x2bcc13acaff10a1 0x17b42f7887c8533 0x8fa180c895055b 0x80622181f90402))))))) (q (q (q (q (q (q (w 0xc3621e8c630871 0x2f8c132431187fe 0xce634287f0865b 0x20b21a0c2e91069) (w 0x35321a5c83f0be2 0x2fe21a8cb4517c6 0xd6615b82b1026e 0x8ba1b2c47f14c1)) (q (w 0x18144c08d21021e 0x8ec3168ad7059e 0x220c2f88846845f 0xdce4a3886c86d3) (w 0x3821bdc5ef0fe5 0x17bc41f40e18582 0x20fc00d883486fb 0x1f821bfc4ab0942))) (q (q (w 0x12721c9c7cd0036 0xef412e8d210836 0x23942a18ad08733 0xb3467385a1056e) (w 0x4c408942cd8b8e 0xa4411c8a811626 0x39c0458bc88227 0x217a098c4430522)) (q (w 0x15fc07143b18bde 0x320c57240e389ce 0xdc0e98a1c876f 0xf5616d82648777) (w 0xf6e23f84a11401 0x8da1efc47f1295 0x17dc3f541f783ee 0x2e7c51142378fe6)))) (q (q (q (w 0x76c203843c87c7 0x112c08980b30376 0x104443141138f5e 0x6fc43a41db8bde) (w 0x18b463683f910fe 0x8ec14882570226 0x189c5c24113859e 0x8ec16783e287e3)) (q (w 0x2c407b838087c7 0x101c2e5822709d6 0x31b41fc844b0476 0x8ec1488259010e) (w 0x23941838a82844f 0x76a1fbc23b01ee 0x63c23e83f100e2 0xfdc02981d91162))) (q (q (w 0x95c0f686270226 0x21c63683f907c6 0x8ec167829104b2 0xd020edc76f0dfa) (w 0x15ac0ed86150bde 0x22c41ca84eb0a92 0x2bc41fb805303b2 0x189c08983f1044e)) (q (w 0x21c1f181ed007a 0x96412b8c6d07f2 0x44e11d82cf0522 0x44c30283c10c0d) (w 0x21c1f181ed007a 0x31b412b825907f2 0x44e11d82cf0522 0xf40edc119187d))))) (q (q (q (q (w 0xf0411d8a7f03e2 0x89e16786050c0e 0x1920edc03703b5 0x89c00d80658922) (w 0x30fa113c2cf0c0e 0xcc0f681db0122 0x6e40e983008067 0xb3c0328a7f0066)) (q (w 0x18b431381130476 0xc842e54033844e 0x177c200843700cb 0xdc0f8812107c6) (w 0x89c11d82cf0076 0x16820edc033031e 0xc0620e841f077e 0x8ec15b85df0806))) (q (q (w 0x1cd427f888687e3 0x22543dd870b0ede 0xf841b7874f02ee 0x13442ed83071b4e) (w 0x31c421b849f099a 0xed41df840108e6 0x9640908c5f0ac2 0xadc16d813707e2)) (q (w 0x44c11d82cf1446 0xcc0c7862d0c4e 0x71a1dac22703b6 0x33d42b081d9042e) (w 0x113412b81210046 0x8ec16785df0bb6 0x89c31686cd0226 0x22c404686d08243)))) (q (q (q (w 0xefc201841c838f 0x63c31681c70ad2 0x63c1da8121044e 0x5c2090c1db0066) (w 0x7a46c641c783f6 0x144c203831f18b2 0xb342a081990b96 0xdc39b82b711ca)) (q (w 0x9746be87c30072 0x2bac2ee85df038e 0x8ec167828f050a 0x63c31686270226) (w 0x89c09083f90066 0x7ee550837a83b7 0x7ee0fd85ef1069 0x21b444183650ff9))) (q (q (w 0x7ee57881fb107e 0x101c0fd8b5310dd 0x268a0fdc3f90b96 0x21b4441812308fe) (w 0x17bc43d412383d2 0xfa409183fc842f 0xdbc26483e7032a 0x1c9c3948407064a)) (q (w 0x151467a81fb05ea 0xadc54185430a82 0x2443e180390e6e 0x76c12b825900e2) (w 0xcc0c7812107f2 0x189c089823b059e 0x63a019c2270c5a 0xdc01d81f1093a)))))) (q (q (q (q (q (w 0x8ec16782b70702 0x24619987ec806f 0x16d431083e50c45 0x48e57a880a8243) (w 0x21040edc5f710ad 0x1fe42f5881083e3 0x12d466741fb90ba 0x441348796844f)) (q (w 0x4cc3c7428f801e 0x7c58f80b3017a 0x4ce1418b12817b 0x221c41d8bdd1021) (w 0x4b62cf812c859b 0x202442a89a110c1 0x6c43743658fe2 0xdbe2f885f710f2))) (q (q (w 0x1621bdc4e71731 0x35821dac58b0b12 0xefe43c82a711ae 0xf860ca851f06f5) (w 0x15241f3c3230a21 0x147c2bf84e70ab6 0x108c1ff845a87e3 0xd6c22e43f7884a)) (q (w 0x210a1fdc43f0876 0x129442f43fd8bee 0x24e049891c884b 0x10c602c81991b21) (w 0x4721c2c33b0709 0x5dc1ea412f825e 0x20546bc885087ab 0x222a21dc88b107e)))) (q (q (q (w 0x278c40f44478bde 0x17b443e44559036 0x262c15d86050ab6 0xd0443f8a8d0fe6) (w 0x117463c887e88bb 0xfe401985ef1042 0x14044ee885e88bb 0x277c15d86050aa6)) (q (w 0x1c0c4ae847d0ffa 0x20ac5e387fd175e 0xcc578845d1106 0x17cc3fb445d87f2) (w 0x11b62f9888c88cf 0x240c2cb847190fe 0x188c11082fb00b2 0x127c1fc845d0c3e))) (q (q (w 0x21840e6886888bb 0x218c25284a110da 0x1ca222ec3f908ba 0x1664322448f89d6) (w 0x1c6451786230c42 0x2e942638058897b 0x13064cb8a2f0c46 0x17bc410871d0fe5)) (q (w 0x11f426084c39a4e 0xa4c434845d0066 0x130a263c3f90382 0x4fc03344cb87f2) (w 0x2acc08884e71786 0xaaa088c5230b22 0x1812155c2fb05f2 0x2bf424e8b6f0e6e))))) (q (q (q (q (w 0xc1427483550b92 0x2e942cd81470272 0x44415586210c46 0xa4c26384570996) (w 0x11f429181c10bc6 0x21a422e83f90066 0x260c4a28d368223 0x154c54e82108557)) (q (w 0x131e4a282ab0822 0x11f43fc871d104d 0x132e434845d0066 0x26c443a89e3110d) (w 0x2174199840f0df2 0x44426585eb178e 0x446434845d08fa 0x132e3f4871d102d))) (q (q (w 0xdcc0e68bc70985 0xf1c23044c3839a 0x193c346866301d6 0x13741b38073003a) (w 0x32c46e8a05173a 0x1b1438f8457166a 0x1c242f186910d16 0x292c0a787070e1e)) (q (w 0x1f143ce87ef151e 0x218c4188a8d10c2 0x1f940cf829d103a 0x117408884c30a52) (w 0x761fc847d0066 0x2dba075ca8d0221 0x160430285b907ea 0x115c23383c78ab6)))) (q (q (q (w 0x1fcc2f783bf0bc6 0xefe1fc847d11ce 0x10d422b83c70fad 0x1f9c4108aa11056) (w 0xefe1fc8033077e 0xefc40f871d0fe1 0x3ac265847d0066 0x44426185290fca)) (q (w 0xfe423e803308ba 0x18b40bd401d803a 0x74316887f003a 0x4dc183401d87f2) (w 0x215a075c2b70562 0x58443f41118762 0xec63ef8820860f 0x18b4183c3f9060d))) (q (q (w 0x17dc42043bf8c4e 0xfd618e8a84878f 0x2b5a21ac47f1105 0x11765b7862d0932) (w 0x119e044811b083d 0xada261c2f317f9 0x14ac09644cb8476 0x196c5a88bbe825b)) (q (w 0x225c03b8434899b 0x1d6420588d90baa 0xc1221ac4f311de 0x8f438d827f026a) (w 0x13442fa885089a3 0xed40d183e11122 0x65427485150a26 0x148c3bb41a38a3e))))))))) (q (q (q (q (q (q (q (q (w 0x13761f2814689a3 0x13b6043828304b1 0x13ee3018b0f0c09 0x2bdc255801b1055) (w 0x4ec3024501903e 0xc7469a413b8c0e 0x24604887ee8a0f 0x202c287c5ef1029)) (q (w 0x14562fb88028a27 0xf8a290c5ed101d 0xb3c31d82b70216 0x93416c410b8476) (w 0x12641dc8215003a 0x856316811b0076 0x6c1518b2d01b1 0x1b3c226837909f6))) (q (q (w 0xf45b781f50b86 0x181408d85e3042a 0x200206cc62d0c06 0x21ea0fac81714fa) (w 0x212a10ac871096a 0xcc126cbb90b66 0x3642b388d50ab6 0xde615688888547)) (q (w 0xa9a226c55b0499 0xab44158815129a 0x235423e855308a6 0x18b42f185670372) (w 0x235423e83790ab6 0x156c15185670372 0x76462642a781b2 0x2b8448141d9849a)))) (q (q (q (w 0x76609f81d886f3 0x76431182fb0499 0x163c02c88d50c5a 0x159c2ad8981082e) (w 0x18b4153837901b2 0xa544cc824c83b3 0x260408788d50006 0x2442001c5670ab6)) (q (w 0xde602c81470b1e 0xa9c0ec8aa50005 0xa8c31685e501b2 0x188409f861e8007) (w 0xc00e824c83b3 0x159c0dc88d50ab6 0x2ed4441400381b2 0x159c46a82a3855a))) (q (q (w 0x482153c0d90ab6 0x51c11a801d18f2 0x188430f81d90426 0xc2d682a7039a) (w 0x3642b3862d0372 0x84e00d824c8007 0xc56b80d90ab6 0xc56b85c10c5a)) (q (w 0xf7a001c0d90c5a 0x84c67740d982d2 0xa9e1b2881e8427 0xd96316845d13a5) (w 0xde40ec85810499 0xd9456581218242 0x149c28d85290c5a 0xc29384570006))))) (q (q (q (q (w 0x14a414a862d0bce 0x29ec03b43df8006 0x105e001851b0c5a 0x280423e8a150499) (w 0x148e2fb887a88bb 0x76c291845d02a1 0x117442441518e56 0x54442188451082)) (q (w 0x146c29385290c5a 0x20320a8c4170006 0x146c29488231afe 0x20220edc0030666) (w 0x76c4f184550352 0x103c37c89b11ada 0x149c28d85290666 0x54456b847d0006))) (q (q (w 0x1a8426641db8c5a 0x2cc412484c700f2 0x59619a816902ca 0x14ec22acb73164d) (w 0x2544534822909fe 0x1adc47786a511ee 0x6a419a81650d6a 0x1f0441788590302)) (q (w 0x1e6c3bf881b100a 0x30428d852903b6 0xc293841707be 0x18b40a88ad708fa) (w 0x6041a48aae82a3 0x201c43288311ad6 0x14a40a8886110a6 0x546001851b0a4e)))) (q (q (q (w 0x76e39c866f13c5 0xf7e4108123108d 0x2914263c5151015 0x5441b281db0692) (w 0x76e0018529082e 0x133641685f71069 0x5441b2841703b6 0x76c291884883b7)) (q (w 0xd94001851b082e 0x238443841db82a2 0x211440f88331012 0xc28d852903b6) (w 0xd940f8815106ca 0x105c001852702a2 0x154c4c38bce82a3 0xba45e989b30d7a))) (q (q (w 0x216442f81690302 0x76e40d8805105e 0x5a45b2836b09e5 0x1af44c18181148a) (w 0xdae36088f70d4a 0x105c00185290a26 0x29dc5344513839a 0x76c289880103ea)) (q (w 0x146c2938151039a 0x260c31680030a52 0x105c1d886bd130e 0xec20fac151039a) (w 0x17bc40543b1882e 0xc29482e911d2 0x2fdc6c74513882e 0x149c289843b06ca)))))) (q (q (q (q (q (w 0x14a428d8151039a 0x1d5431b443b8006 0x18b456b836508fa 0xc294880102d2) (w 0x76c21d883f0696 0xc294851b0a4e 0x7340fa83b10c5a 0x105c10b41db82a2)) (q (w 0x76c44580030a36 0xc28d8151039a 0x21e422e888a82a3 0xdac5db881e83b7) (w 0x202443888451af2 0x10820fac8551066 0x245455180cf0636 0x29bc2f38151093e))) (q (q (w 0xe3a067c4510c5a 0x2f4a04ec0cb013a 0x220c410818106d6 0x85e405883510f6) (w 0x6041b58bd31b1d 0xc29483330a1e 0x105c10b837d0fbe 0x111c00185290a36)) (q (w 0x14a428d8417042e 0x11744e0434b8006 0x1c945788ac886fb 0x2084199816909e6) (w 0xe3e437880b10f6 0x20545fb81690869 0x14a41c785ef1056 0x105c00185270a36)))) (q (q (q (w 0x17bc397438f8816 0xd2c1c78b430763 0x149c294840b0c5a 0x26843f944358006) (w 0x14a421a880b1042 0xe3c5a184170006 0x35221a5c62d0696 0x23ac37c89b10be2)) (q (w 0x29bc57881db08fe 0xc293851b0c5a 0x76e1a58033082e 0xd2c019841715e5) (w 0x1ff44ac883e871f 0x18b41c788151116 0xccc001851b0a52 0xd2c019835103b6))) (q (q (w 0xa1411c8432871f 0xc29481db071e 0xcc1b4840b0696 0x105c08884170696) (w 0x7c2088c0030a4e 0x76e0018527082e 0x76c11780d91035 0x215c29488050fda)) (q (w 0x3660018527082e 0xbdc13c813d1885 0xa1605f828b047a 0x18b411784a102a2) (w 0x215420b88570a52 0xd2e0018527039a 0x16341bc8d1f015d 0x8d427d83b90b7e))))) (q (q (q (q (w 0x14a411c80750c02 0xa440e684170006 0x2be3168b4f174e 0x215c06c834b078d) (w 0x44420b80030a4e 0x18b4057812081b3 0x4440e6840b082e 0x127c4da824c815f)) (q (w 0x13ea1a5c41702a2 0x105c31686050dfe 0x102c20b80af089a 0x240c17d8378815f) (w 0xa140a8849f1826 0x14a431680af045e 0x2be08881cd0006 0x127c310856b034d))) (q (q (w 0x179c14a80bf05ee 0x18b41178457054e 0xc293851b0a52 0x36408881cd0816) (w 0xdf415341a7815e 0x14a424f8457131a 0x105c00185270a36 0x2bc06c81cd0816)) (q (w 0x2be088862d034e 0x1d405782fd1825 0x48408880030c5a 0x18b408881cd034e) (w 0xdbc42240af882e 0x80420b82371436 0xc293841703e2 0xc20b8529098e)))) (q (q (q (w 0x105c4ed8417099a 0xd2c44540d9815e 0x8040a882150223 0xc28d80d910ca) (w 0xec206cc0af082e 0x5c29f8a8f039a 0x20c43f78da11a82 0x214c431880710ca)) (q (w 0x146c29480d906ca 0x2bc20b80030a4e 0x2bc20b89da81b3 0x2eda090c0d90066) (w 0x2edc09041a78c5a 0x54206cc0d90c5a 0x14a401289fb042a 0x219406c84170a4e))) (q (q (w 0x48605780030a36 0x33e06c83ff019d 0x33c4fd81210221 0x149c06c8529004a) (w 0xc28d886506ca 0x19bc6154111815e 0x4861a48a450e72 0x21b440e836b0c6d)) (q (w 0x48443081cd14de 0x214c43188071062 0xc29385290c5a 0x44406c80af082e) (w 0x27ec25081508243 0x149c01280d9019e 0xf7c09080030a52 0xd9420b8733130e))))))) (q (q (q (q (q (q (w 0x9406c80cf13f6 0x48400185290a4e 0x9d425a82168403 0x8044d6856b117e) (w 0x44420b862d03ea 0x54424f851b06ca 0x9406c80cf13f6 0x48400185290a4e)) (q (w 0x149c090836503e2 0x278a067c4170006 0x2a5a06cc349155e 0xbfc2b58c1d093e) (w 0x26d2088c34903b2 0x2c0412689e3093e 0x21bc09186af1362 0x69c2fb887b1042))) (q (q (w 0x105c001851b0a52 0x2bc20b872b03b6 0x2bc5db88428243 0x2c6c1ba41238c5a) (w 0x1a7c372855b156a 0x2a644dd884b0ad6 0x5c1a484b5044e 0x1a2c5cd809c82a3)) (q (w 0x364383870f130e 0xf14250814f1856 0x4444e983790576 0x206467e815104ea) (w 0x2c343f580170246 0x211c4248843108a 0x4843de877d1006 0x146c294862d03b6)))) (q (q (q (w 0x33c05784170006 0x275c2a6878a802f 0xee42df8235041e 0x27fc27d803b121e) (w 0x2a5c383856b1306 0x128461581690692 0x218c403886510c2 0x2b5c1b2881d10a6)) (q (w 0x14a43168017045e 0x105c00185270a36 0xdca001c0cf015e 0x734057841706ca) (w 0x9b403240178006 0xffc2f381f9047e 0x2bc20b89db0886 0x18b406780031686))) (q (q (w 0x251c4e54017802e 0x73400b898d0886 0x105c3168003084e 0x51a001c0cf015e) (w 0x2f0c559813f04a2 0x189c260401789ce 0x165c2cc8058813b 0x33e26287ca815f)) (q (w 0x3da06cc00308e1 0x86c03482b905a6 0x18841f28b950b46 0x1a611e82f7017e) (w 0x1bea088c2930381 0x48606c801b0006 0x572091c3610e9d 0x2fd209fc0390e6e))))) (q (q (q (q (w 0x20ca0a8c4510526 0xba441541a786fe 0x7361da85168383 0x101c2258361113d) (w 0x4841db84ce83b7 0x4f421880571b46 0x13a41b08439087a 0x112c20381db09a2)) (q (w 0x6c04e893a827b 0xbe4218409d827a 0x2f0c559801703b2 0x2f0c17b84e70b22) (w 0x6c04e893b0242 0x355a00bc6270222 0x44600b8895060e 0x17bc43f8907086d))) (q (q (w 0x5a412286b511de 0x2ddc044824a827b 0x76622881210922 0x225409e82bb03d2) (w 0x21a40a8881108a2 0x11c2bd4017802e 0x6fc4fd4045808a 0x5440b9802510fe)) (q (w 0x209c2d2809d10ea 0x11c2058016808f 0xcfc29a40178222 0x17bc43f843703b2) (w 0x11e2298627112a 0x276303849b1575 0xb4446981b90c05 0x2ca406c8111813a)))) (q (q (q (w 0x5c02385eb0e7a 0x1d8a023c24108a6 0x355c090813d847a 0x5465868627112a) (w 0x114c4e14047808e 0x5cc3138d3882e7 0x21fa089c113109a 0x11c03b817382f6)) (q (w 0x5ee00b8113104e 0x2544534822908a9 0x1ad435b88ef0d4a 0x6a423f833502ca) (w 0x20ec0c080d90a72 0x21fc0bd81fb1616 0x209c023886900ee 0x1f643d387890226))) (q (q (w 0xd9c00b88870182 0x3662fb884c808f 0x27ea089c08b04b5 0xf2012c0250262) (w 0x5bc18f833d08ce 0xa4422880311776 0x6ec073803c8063 0x17fc12f40e782de)) (q (w 0x31f44a183bd01ce 0x114401885c90bce 0x544012808b0522 0x100c2104025808e) (w 0x96228808b004a 0x5ca018c01b10fd 0x11445e28451086e 0x100c5b0842081cf)))))) (q (q (q (q (q (w 0x209c073881108a2 0x189c2324025804a 0x221c0c082651462 0x92098c83b1022) (w 0x5c09886bd130e 0x39c0a88451008e 0x224249841e804b 0x11c00b853281cf)) (q (w 0x4c43138bc48263 0x4c622885ef112a 0x11442f789bd1129 0x13ac1fa41318262) (w 0x5c09084911162 0x1004073801b004a 0x96228813110fe 0x5c023862708d5))) (q (q (w 0x9403b887f02c2 0xf6c43a40e7802e 0x1dc43f80e70896 0x11c42e802510d2) (w 0x11c200bc017110e 0x2b3430a40258036 0xc4669404785de 0xf8a018c4270942)) (q (w 0x4640dc849103da 0x1642c9806680ef 0x191421c40e78b2a 0x4c60e088168233) (w 0x199a0a8c0170ff1 0x1a04377416585ca 0x14c0a380d482e7 0x16441c140d580ae)))) (q (q (q (w 0x4ce11c813282f7 0x13b20d4c23d0985 0x101c08c41bb8472 0x6fe130832c8233) (w 0x2252034c01b00d1 0x1e412441c18006 0xa1c22480bc83b3 0x76e0808414817b)) (q (w 0x9fa0f4c5ef10a1 0x331a0f6c1951926 0x173c3a9898314ae 0x7c624885cd065e) (w 0x2720fac491198d 0x7d445881170c5e 0x33bc2e681f117d6 0x25e20f8caf30c16))) (q (q (w 0xc42641f599b6 0x2740e782d683f3 0x7ee25883ae839f 0x2f02100c3431851) (w 0x83e208840f11b6 0x136c26f83a900a1 0x85609a80f680a3 0x10e405884e90125)) (q (w 0x732049c407087a 0xa0c5dd40b185ea 0x140c10584fc839b 0x89e1a98384842f) (w 0x128460d80c309bd 0x8be1ee85508453 0x2fc211bcbf1105d 0x21fc43a883b015a))))) (q (q (q (q (w 0x51c2af40ad82a2 0x1620a8c05700a6 0x8fe15882f505e6 0x107404488b116ad) (w 0x21d2126c403083e 0x9463fc883b0cfa 0x180a136c4910c11 0x103412342758cda)) (q (w 0xa465b98bbe850b 0x29e2149c56f13e9 0xa444ad42958676 0x173c3a9894511b6) (w 0xa9e2038b408523 0x1f62177cc0909bd 0x78c4f387c10a3a 0x3343d6808b0f8a))) (q (q (w 0x1d6c4c1894512fe 0x81c02f85d50ea6 0x1c459f805d033e 0xbf619d842083c7) (w 0xbfe2e88977168d 0x15fc28e8a090a31 0xc1e273805d00c6 0xd5462085f10fc1)) (q (w 0xbfa196c23b0f7a 0xd2612e833d8576 0x1bac1838537065a 0x56c0f185d50eb2) (w 0x81c0d68b3f02ee 0x17340cf806100ba 0x78e2e887590d4a 0x1f62103c5f10381)))) (q (q (q (w 0x78e0f187dd0a36 0xc1e3ee892b1721 0x1a940d6817706f5 0x18402e85d10eb2) (w 0x1f6400187dd03c6 0x174449a8b3e83c7 0xd2e15d8b46865b 0x59c17485f30725)) (q (w 0xd2c12b82830f72 0x25fc31e80cd0f5a 0x17c2e7875b0eba 0xfc0f1832b00ba) (w 0x10c0158041004e 0xd261a480710052 0x78c1a481210fb9 0xd2e0f181208693))) (q (q (w 0xd241aac7b5060e 0xd240ad832c8693 0x1072196c34b0fba 0x8ec10943498676) (w 0x78e1aa832d03c6 0x1f620c0c1810f71 0xc1e183832d8006 0x1c414180cd0f59)) (q (w 0xaec4bf825d04ae 0x17c2e882ff0eb6 0x8e419687dd00ba 0xbfe3da8b3f02b6) (w 0xd2e196892b0fb9 0xd2c0d682ff0301 0xb24030805d060e 0x10c013802b03c6)))))))) (q (q (q (q (q (q (w 0x9e01f80410052 0x17c031899309c5 0xae4c480ca8053 0x334038833d04b1) (w 0x17c2ec875b12fe 0x9c3d8828100ba 0xe4a01fc7ad0472 0x10e25080418956)) (q (w 0x1f143e489e10081 0xaec16d81cd0266 0x18f42718b47062e 0x18c3ad875d0e42) (w 0x174c11c806100be 0x194211403f807e 0x33403f87c507fe 0xacc51f8b630f5a))) (q (q (w 0xaf416d87bd047a 0x2d1c18b847d0576 0x1c8431e87c91456 0x1d6c3ae804312fe) (w 0x17402f85d30052 0x1ed401387b100c2 0x25dc0b34027807e 0x9c3dc82e90bae)) (q (w 0xa624f8c1c804f 0x18f418b82db160e 0x17c3ad875d0e42 0x9c3f087d900c2) (w 0x2b3c30a40278ba6 0x9c19687dc807f 0x10632286ca804f 0x9fc13c828717f5)))) (q (q (q (w 0x15411f80ea8087 0xe5401e405d80a6 0x224a02fc1d301de 0xc2431186270b02) (w 0x13ac07788b10a92 0xbec15982b100be 0x18e077824a80c3 0x19641384630ff1)) (q (w 0x12841188b591329 0x59454d40cb804e 0x27ac46d82310c72 0x9c41a882110de) (w 0x2a40b9839082cb 0x128460d846116b2 0x59443a82310196 0x19406080430322))) (q (q (w 0x1d6447b86910a72 0x10443a889b11182 0x1d4c4a2840f0016 0x33ec0b8400b8b9e) (w 0x8dc42a406580e2 0x6dc199809110ae 0x2fea048c4590536 0x194048827f0502)) (q (w 0x1c4005863b04b2 0xacc074840f0822 0x1d4c4a282b103a6 0x101c2e787511362) (w 0x5d4418400b8b96 0x29943f7804309fe 0x218c43084a11852 0x1d6447b800b0f02))))) (q (q (q (q (w 0x101c2e787511362 0xef444380270b96 0x18c23e81b90772 0x15ac2c0862700c2) (w 0x47c45885490c46 0x4d41848cad0036 0xf41d184eb00be 0xac40e982b301de)) (q (w 0x4c45a400b85f6 0x1e62021c7a90022 0xc3d3405f8be2 0x18e2e787a880c3) (w 0xaa021c0610085 0xae006800f029e 0x9a2032c0750c89 0x33a43224075801e))) (q (q (w 0x1e82048c6210c3e 0x281c3c840cb8bde 0x1840c887a881d3 0x1e820b2c42701df) (w 0x24a0b3c01b08fe 0x24e292835b0892 0xa3a0b9c02b0f21 0x1ea20bac5d51186)) (q (w 0x1e740b38061153e 0x3c15380e882cf 0x25fc02187a3001a 0x1e7c0b3879b0eb6) (w 0x1843d485d902ca 0x3a603087a902ea 0x4e00680131695 0x443a888c100e9)))) (q (q (q (w 0x10fc25d80ca80eb 0x1e9c1da8109080e 0xbcc17a805906c6 0x322065c0430f46) (w 0x32c09987910432 0x25fc07487ab001e 0x1a940d5815b0eb6 0x1e5c00680110eb2)) (q (w 0x3a43d5805f00ea 0x3c5b38794801f 0x1ea42e887590d4a 0x1843d4819100c2) (w 0x18e0308062801f 0xa9404980130f35 0x1d643a886eb1362 0x1e4c3ce80430f46))) (q (q (w 0x1ea40b98063001e 0xac3d4400f80c2 0x2cc0c8401380c2 0x1ea40b980610f52) (w 0x8f402f402b80c2 0x4c3c88287186e 0x4e02187a30056 0x6ac3ca815b0225)) (q (w 0x17443ac86a516ce 0x1843d48011001a 0x5cc0098793001e 0x102006c0610f52) (w 0x1e8c0078445191a 0x1843d481730086 0x100c077800d0f56 0x1843d48175001e)))))) (q (q (q (w 0x113c04582fc801b 0x17dc428400f8b92 0x4e49082ac8023 0x24da015c2150879) (w 0x139c0734041865e 0x6cc12f40438a4a 0x14640918199036a 0x321411a405f8472)) (q (w 0x9c45440618b7e 0x1d601389f280c7 0x196a064c027119d 0x9c01740cb804e) (w 0x39e013865e805f 0x12a074c0270c7d 0x1972025c00d004e 0x1902077c00d004e))) (q (q (w 0x198a089c00d004e 0x22920b2c027001a 0x23320b3c00d004e 0x3431c4173801a) (w 0x340138b5a82eb 0x9c0068b3c8303 0x6ae0138b2a8323 0x2ea2035c02700d5)) (w 0xd6c027001a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2040049),(2,145140366901257),(5,9408897926870947217567),(6,7),(7,959377233696678041),(8,139650460008539),(9,140752119570559),(11,16712073369),(12,145138219417609),(13,2089179),(14,1121517817478733993),(16,11275534473),(17,13423018121),(18,17114726634),(19,17),(20,140203907334239),(21,65894427130826514442191003),(23,1842014031989407748),(24,16106905687),(25,16711639221),(26,968374537346662553),(27,8634058127775620309146),(30,13691617436),(31,945879886450987580949627650103),(32,13221437476),(33,1058472919515340958),(34,1648378493627318303),(35,14094708658023879335983),(37,222656339492894),(38,1148520721666203814),(39,124259244089522),(40,58488242829943631997245614326657630212),(44,13825851550),(45,846777897163571221),(46,9371792768990681841823),(47,39549218670833575580309791867676246164),(48,633898146676459625115962146984),(49,31132717794871621934268420),(50,9445881516150388089015),(51,71939646596776409353797790),(52,77380661375806427918459063),(53,1765463285496799278),(55,15975263202939601338387),(58,1747438439814627332),(59,8154420250116736983189),(65,10182836931263069331474),(66,77077839584549566758142111),(71,25301393476),(72,77380661366800328511209687),(73,1040449724912836761),(76,124258908299445),(78,140753260683452),(84,10256632915856673923090),(85,10256777031044749778962),(86,9187559532479055839294),(87,140203773485214),(88,596757225156378520789454348454),(90,20106662739863287238427291234175336452),(94,7933045818130055897241),(95,1153061707239088311),(98,7859159751647963676825),(100,1769956437951479812),(101,1783467236833591300),(103,1153061708514386127),(104,70124376051731828506411144),(105,3813849393540614574374843813838518536883978244),(106,1148547111958536367),(107,66498779337643691449720885),(108,16107651163),(109,72846340749793457857699976),(110,170427993563167),(112,14499483149046451929092),(113,1085496718316232877),(115,1823999633479925764),(116,1805985234970443780),(117,76773726363573865208463530),(119,220457316237342),(122,12618716978378885750815),(126,60453153980267178712801338),(127,1531399800871174173),(131,77682892826165798889537686),(132,8781690619464139595927),(133,981887535252062372),(136,140753260683451),(137,224855362748446),(138,8560212598637439729800),(140,1148536666665304238),(144,2040042),(145,130857454854359),(146,614090803816416128958354473145),(150,5030634329559787679654067295273124),(151,66497856770734982150938772),(152,1144014372990345268),(153,968378385771700377),(157,1153041365602893980),(158,129206911983799),(159,1080992568194801821),(163,122609909481630),(165,1585318751988064281),(168,1148544912935313583),(169,10805821592),(170,10805805208),(172,111063963566259),(174,129757137698997),(175,128654538793125),(176,17047617627),(178,213860246470686),(179,215509513912350),(182,1541591888941272553707278082113540),(185,213857293451268),(186,218255339962372),(189,1148547663124029642),(190,188185324230183448801647394820),(192,1765463286570541102),(197,10846928735012546469922),(198,10847144907794660253730),(199,129757137559733),(200,6896229738623997239903726631813124),(203,9445813958307485270196),(209,9372031483960523825278),(210,918833841128644764),(211,117659958763574),(212,1058448729051619482),(213,1769965786551910404),(214,1752070684584370198),(220,14832804012),(221,846777347407585433),(223,1396255526421454886),(224,17047691390),(226,70126183868684796863742088),(227,15906177189),(229,66526158331924),(230,7859159752747676745881),(231,140753260683445),(236,1387155418031357971),(237,12544200348022021267485),(239,1441218408460304429),(242,175929175818285),(244,139650459721786),(246,8523301090044801261718),(248,1080981021040566393),(249,72544109294885952004866184),(250,195721190613069),(251,131957301584046),(252,16711630906),(253,193522569969695),(254,122609707712663),(256,188029843759191),(257,175925887361063),(259,17047691323),(263,6896247071900425673972406426845188),(264,1032469801194075023383621402630),(265,1917114),(266,119857237680279),(267,196819494158383),(273,842272644241465417),(275,8560262145932539855049),(276,106398090113414984043274261),(277,1369121227842879528),(278,2194800036589781467383316407802322656035854891725994639364),(279,8781708649257959547050),(280,188023401275471),(293,129207381754012),(294,8670960625323062288537),(296,11438062307270450151483),(301,824258248618221716),(310,129757070663868),(313,170428262178854),(314,140753260740795),(315,855786745887121574),(322,11363613230904304435253),(328,2454399368700709851127958395207684),(329,13208350698566318481449),(330,65289853518031810450391192),(331,1603457396452605997),(332,17047437498),(336,67103500542409781271888052),(337,17047568602),(341,1032474637155720488923407974406),(343,1531274456545337369),(351,170431214968879),(353,1387141124380139545),(357,7527113854721228750996),(358,8855473083361713397870),(363,140753260740789),(375,12988021087948956565536),(376,122106156644342787438133278),(382,972894631594893460),(384,71636972352453842398707867),(385,139650796044470),(386,8633932013241554550938),(388,1004406083547447455),(390,7969961829224420917400),(392,7969961830873688359064),(405,579387977797812130688010534940),(411,1468229558850879559),(412,12987471681780974321750),(416,981884782848458815),(419,1612349146651025481),(420,990910679573217481),(422,1468220762757857351),(423,104466155479194),(424,139650460467263),(428,76775607935975732257636522),(431,131956228104398),(448,8633923006042501120154),(460,66801195201436892100182180),(467,188023938146383),(469,193520355352645),(474,132507192058014),(477,1071985919098577069),(479,141303956013243),(481,12988039103448051523661),(490,170437121466423),(496,1085496718316200105),(499,1071984270166999243),(503,1513254010252525640),(504,132506923622569),(507,74961518342876125981769876),(508,136903896236219),(509,614088083142954120394057121942),(510,116560715538516),(530,1144024262890971208),(566,16108044379),(578,1531273906789916740),(583,129206710657207),(601,1540287703517159503),(606,1153061708111732923),(612,139652943790294),(613,846779546430947482),(622,131406606549150),(624,1612358492499927119),(634,210470662604424519479910858758),(635,119858982117430),(640,117659824545844),(642,22971103372340579086237702),(643,8707921672961376346285),(645,1153042465181704379),(646,9408924972109151125670),(656,128654135779368),(682,195720251088973),(686,8892389092256921264297),(697,117572721930475793989894150),(720,112161730027669),(724,175926021685273),(756,102264782405665),(768,72846525383869030970310809),(793,195720250826797),(794,1603457396452466720),(797,102816485245076),(798,3547457),(801,881445952104505549421138804742),(802,140202699579566),(804,20669964333),(805,140203907711196),(806,102765631471777043826049109),(809,3252489),(810,9408686257138100986029),(811,170428262178838),(812,66526561083412),(820,1819523525804507194),(825,129207314636983),(826,3252501),(828,3186967),(834,193520355475481),(835,1153061707239088287),(836,140203907711164),(838,3186971),(841,195720317820963),(842,3219821),(843,544982288719847449),(844,3285297),(850,3481897),(851,117276135003581472846323734),(853,3285329),(861,9408879927317589729454),(868,64382716246792943017574548),(874,8121057316),(875,11807285334449135616032),(878,3187015),(880,207264116482073),(881,124258908332213),(883,128655075303487),(885,3481929),(886,981894675970039877),(889,139648178307105),(890,8523395679380804190360),(893,17047617770),(898,1585455091161882656),(902,8892375605649576738984),(909,1076469725167837367),(912,3514721),(916,124258908332215),(932,14905469169396917846062),(934,127007687401655),(945,15772328114),(946,614084758301793266685036757173),(947,108208232837426736717086790),(949,1121523865061089433),(952,15838453821),(954,1245189),(957,983045),(985,11438062316066811855016),(987,837761893560393765),(991,139650460450868),(993,116558635663509),(1003,128654940790836),(1005,999917329072120009),(1009,139653681676340),(1033,99141657449598617896943640),(1044,127007687401653),(1104,108207052178267416849866790),(1105,130857723322565),(1109,175926021685277),(1112,15906726044),(1114,66527366266918),(1115,11073953900),(1116,2809977),(1117,66526762426438),(1118,140204444598462),(1119,140204444598494),(1120,3383607),(1122,66524614680614),(1123,1148544913472209071),(1125,129758144454826),(1129,130307900022971),(1134,1261037034668236822),(1135,129208120131762),(1138,846779546229661850),(1140,1396172513494884393),(1141,186923151433801),(1144,25300926532),(1145,1148548761293119647),(1146,8560118005450527793189),(1147,3481959),(1148,129206710624437),(1150,66524480446484),(1153,140203907596495),(1156,8670987643621889065156),(1163,195718774595620),(1167,66524480446500),(1168,17181794485),(1169,968391031363518614),(1170,7646723457988056976607055422996484),(1172,1612476689999913039),(1176,20669964293),(1177,20671004677),(1179,8120729636),(1180,991237),(1182,66527836299334),(1183,3383679),(1184,116560715669588),(1186,3416405),(1191,71939794188730202729169068),(1194,66524010586132),(1197,66526628192324),(1202,22817710085),(1203,140203907670206),(1204,121504155738132),(1205,66527836299302),(1208,1585317652476911648),(1209,1144036913717887150),(1210,66524614664221),(1213,8117540287063797637321),(1215,3514649),(1216,16175177884),(1217,3416421),(1219,3416373),(1228,1148521271623344282),(1229,2916357),(1234,153933305774088),(1235,71939794188723605458084010),(1236,66526158290964),(1237,8120606725),(1239,128657088274516),(1240,3383639),(1246,140204444549336),(1247,999917878962176201),(1252,1585336893124976672),(1254,10330505466592283009044),(1260,15168266418),(1262,59379802611785),(1264,1585317102452645968),(1265,1540287703718486089),(1266,8121057348),(1267,195720318197833),(1269,1612349146650828835),(1271,1765455589385273416),(1274,1612349146650828841),(1275,8781690634857973596329),(1276,129758144463067),(1281,169328750534692),(1282,170430141227039),(1285,1441184320042999840),(1286,1441185969578876953),(1289,175925551824927),(1290,140753663516892),(1294,1071985919098437788),(1296,169328347684884),(1297,104466155479210),(1298,1148544913539522743),(1299,140203907596471),(1302,8892402629447102578844),(1303,140201558532283),(1305,1612347497383387183),(1306,66526158331940),(1308,594275904210571140566650159157),(1309,1387155418031357977),(1312,968391031027605652),(1315,121510733455532),(1316,66526762426390),(1317,1540282755446136857),(1318,414377898989232148),(1320,1085498367852232874),(1321,1085494517682479270),(1322,66526628192276),(1326,15905792068),(1327,572017632728244265),(1330,66526762467353),(1331,195733739708461),(1332,195720317935657),(1333,130857723322570),(1334,15385557452105359728676),(1336,614082641722238621718240624804),(1337,10920756240955117699105),(1338,15772303538),(1345,855787295844245658),(1349,23892369516),(1354,193520221159449),(1359,66526628192329),(1361,999917878962200774),(1363,7010609527555859275949),(1368,140203907670238),(1371,1153061708514156719),(1372,1369127825113989160),(1373,140753260478620),(1374,13691756725),(1376,175929175679008),(1378,170427993694255),(1382,170431751839791),(1388,128657088569428),(1390,8154316667875466035357),(1400,139652608213087),(1402,169328750534697),(1404,22817710157),(1408,17047437371),(1409,195720250761257),(1410,1153058409375260825),(1412,139650057699387),(1413,1153058407294886041),(1419,1585318751988457545),(1420,8117535783464170193049),(1424,15385557452105359728681),(1425,140203907522747),(1426,1153058409375523029),(1427,32947139636540034250833924),(1431,56498437496288963642952000015119286276),(1432,169330495365149),(1433,1720444883556876335),(1434,1261055728110739476),(1435,175925820301343),(1436,544986138151395347),(1440,8523364151435908800665),(1447,140753663074477),(1451,8707854111820140208284),(1452,1540282755445858323),(1455,544992183921860649),(1457,98966449619093),(1461,193520355352608),(1463,13691756731),(1464,1531274456545533981),(1465,186922681409565),(1466,8707921672961711882405),(1467,120411020501140),(1468,8117535783464169840788),(1469,10256777031044749778965),(1470,990910129817329860),(1471,193520354959381),(1472,7859263338287885222045),(1475,990910679573217483),(1476,631421964218832994419017760942),(1477,175926021586969),(1478,119859586498715),(1488,100065961246871),(1489,1148544913002586302),(1491,140753663393973),(1494,8117553796212875288733),(1498,139653681234011),(1503,1724175665335251888982071854546948),(1505,1153061708111863998),(1509,66524614721561),(1510,66527701671977),(1513,170432825581606),(1515,1121518367436087494),(1522,1787985132394184775),(1528,1540281106178695193),(1531,1144030867007455301),(1533,8707921675162345603239),(1535,136901614297225),(1537,1441321209710420013),(1538,252553672137058329290067722244),(1542,84632629630279792017752086),(1543,8486331036855090610326),(1548,8781708649254738043036),(1549,188022595969046),(1550,140203907596478),(1553,1387249430033768484),(1556,188022595969094),(1557,1540287703517159497),(1558,117658147291287),(1559,140203907727550),(1560,1062978720179380399),(1562,169328347734036),(1563,8523224525002509721750),(1565,1585336893997506640),(1568,1148547113099509926),(1572,13221437548),(1574,995399983804268701),(1575,8892321538262712098969),(1577,71939794188730202393526444),(1578,129206911951029),(1580,8560262143732711194760),(1581,193520355418141),(1585,122607761555607),(1588,122060220711062),(1589,1148536115768443030),(1594,8781690628810659405990),(1600,1040435979809628329),(1603,1071983720075550886),(1604,13909817926208595599396),(1605,130857387614374),(1608,1148536114157699222),(1612,140201558532279),(1613,14906410396426378215456),(1615,1053964920902049951),(1616,140203907522741),(1619,968391031027835033),(1620,6936804533563641110676),(1621,990910129817165977),(1623,132507192090782),(1626,1612347497383321638),(1627,1612347497383321641),(1631,72846488485888830205403332),(1632,129757137699003),(1635,1144050660902011100),(1638,1080990367828598855),(1644,13909898957461213659196),(1645,23891517517),(1649,84632703417257186367586324),(1651,918837140468826260),(1652,1062978719843868847),(1658,11476992165),(1661,6936791021115222990996),(1671,128653061865505),(1674,999917878962102451),(1675,855786745685713044),(1676,131406606360750),(1677,6936800029964349243545),(1678,846777347407642772),(1680,995395035397914781),(1684,1144016572014461054),(1685,128657222787167),(1688,636374026570472869088296730760),(1690,8707921672961711890605),(1697,8707723493685574607012),(1698,122608030015637),(1699,67405510600343111440179366),(1705,1144046262788341919),(1706,126456320483430),(1711,74960116246199239473037460),(1712,103372529342778942411227223),(1714,66526158290973),(1716,131953609662523),(1718,103371644043204984465768502),(1719,846777347407683748),(1720,963872583362273338),(1721,8117540287063797244057),(1724,1396172513293557801),(1731,1035927978377003071),(1737,1053942376886517823),(1740,9445818463006825767088),(1749,116560715833428),(1755,1058458075168858268),(1757,12618626906386405867542),(1760,1585318752055582791)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2108301 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ce006802709e9 0x6d600680270a09 0x15ca0bec02702f9 0x24920dbc00d004e) (w 0x2cba0f1c00d004e 0x343214219804e 0x9c1164235804e 0x9c593422d801a)) (q (w 0x3401380b4846f 0x9c0068210816b 0x3401380d28423 0x5b6013816c81a7) (w 0x2efa11fc00d1809 0xaaa12fc00d004e 0x382134c00d004e 0x3410740e1804e))) (q (q (w 0x9c028420f804e 0x9c1484051801a 0x59403a400d801a 0x5ce0b98074804f) (w 0x7020f9c19d03e5 0xb1c455428f8bde 0xa964f188568523 0xa9e44b896b1115)) (q (w 0x1e343c2856d0f0d 0xab619f8b7c8557 0xc5c164c1e102f9 0x12c356822a85ff) (w 0xcb60d686a6860f 0x21d219ecd43154d 0x7fc0dc40318062 0x35cc458434b8c12)))) (q (q (q (w 0xa3465443558bf6 0x73611c81cc86b7 0x1f6a1b2c3ff16f1 0x14c0a34369898a) (w 0x14cc582405780ae 0xc43f41479616 0xdbe64485d086d7 0x2602075ccf501d5)) (q (w 0xd7448443738936 0x92c1cf8bac86bb 0x5ca1bac4010922 0x8520b9c0790102) (w 0xbec1824379821a 0x14245eb437b80a6 0xdf62ce8b250c8a 0x3221bfc4530ed5))) (q (q (w 0xe0e0b3809511ba 0x1bda1c2c4e70e51 0xcd4242438f8226 0xe4e03682668723) (w 0x2f20efc1e503bd 0x12c35640bd880e 0x135c0708314875f 0x37418a40e187da)) (q (w 0x18f43a888c105ce 0x43c01b40dd8eba 0x24201bc2cf0276 0x2462ad858109d6) (w 0x2adc02c86450d0d 0xa7c30240cf819e 0x156c48183dd0a9a 0xbec17c80590b1a))))) (q (q (q (q (w 0xbe66cc8902853f 0x20ea1d8c23911bd 0x308c27843b78006 0x27e21dcc983130e) (w 0xdd624883750bfa 0xc361ff83610619 0xef61db85cf1079 0x44440b8af51059)) (q (w 0x1d4c4c38ca10c52 0xf161db883d0bb2 0x20ea048c6290121 0x156c41d43c5878a) (w 0xf1c325883a878f 0x1c840a7897108fa 0x1fa441a83bd0eb6 0xef6220801b1066))) (q (q (w 0xef422d80911075 0x147c41d4091876e 0xd0c2c884e70a22 0x20d44198c291ada) (w 0x11140d388b90036 0xf144008091089e 0x13da048c3b7107a 0x24604888390036)) (q (w 0x4420d3c04b05e1 0x291c15042f186ea 0x20a150c49f15e2 0x29221bac4131aca) (w 0xede05382670256 0xef61b585cf1101 0x1372014c2f70051 0xbdc60e83c5993e)))) (q (q (q (w 0x21f21e3c2f7185e 0x89417c855b0bea 0x174c3ae863d0626 0x22043148847057a) (w 0xbe664c82db06d6 0x18429586ed12b5 0x1fcc14186010b72 0x218c5d3847d14ca)) (q (w 0x20846508b4f0472 0x326430e83d705f2 0xdac4408629144e 0x18842c0821280c3) (w 0xa92030c62900c2 0x894405823f025a 0x5dc0ab81a10406 0x9cc189815b16b2))) (q (q (w 0x26c431e8a03048e 0x1d443ae89871182 0x1e0c43785d30ea6 0xaf4120883505ba) (w 0x19fa096c36b1102 0x55e055822b0d32 0x28340d0820300da 0x9cc32b8c030626)) (q (w 0x220c030883505ba 0x280c12385f1166e 0x1d744c388c10c7a 0x211c15e87530ea2) (w 0xa96049887a847f 0x2204213823f0ba1 0x184441423f86d6 0x211c11f812d0be2)))))) (q (q (q (q (q (w 0x300c183831280c3 0x37415f8b5f0952 0x2ac441a887b05ba 0x18424f8299144e) (w 0x261c15e836b1102 0x1d7431e87511182 0x20d2096c8470ea6 0x1d7431e8a0b144e)) (q (w 0x8fe1b588810ba2 0x68403680c302ad 0x195c60183130406 0x18f4501824704e6) (w 0x4b406e89871182 0xef43a987510eba 0x8fc513883505ba 0x1b643f82bd053a))) (q (q (w 0xa74036849f00c1 0x18614e829910fe 0x6a4158837904fd 0x1b611e821b043e) (w 0xac415c82d30429 0x37634982648187 0x592096c2e702cd 0x88468c41578136)) (q (w 0x86e20183488343 0x10b210fc2cf0425 0x26a2093c1270256 0x26c063412b865e) (w 0x4e41bd409b828a 0x1b540ad8b80828b 0x22c42fe8b808443 0x12e40778716847f)))) (q (q (q (w 0xae624f8aa284e7 0x11f40dc800d10c5 0x18a414f862085a7 0x316c11a429f8b02) (w 0x269c0e981b885bb 0x35c30442e78c12 0xbe6650887e81af 0xbbc002830f035d)) (q (w 0x49c18a400591d6 0x19d41ba41af8292 0x9e212fc0cb04be 0xbdc0dd8999042a) (w 0x9ca0ddc23b0506 0x82c13542158796 0x82e33c816516f6 0xe4c04181011155))) (q (q (w 0x8da105c20b0ce2 0x299c5bf8937075a 0x9ae61a81630d26 0x136c21583c900a1) (w 0x9ce06489ee80a3 0x9e62a988f10779 0x9e40c782f90531 0x84a13cc423065e)) (q (w 0x92a183c2390ec6 0xbe414c82a3059e 0x9e62018279011a 0xa6468b8b8d0595) (w 0x6e424c849b05f2 0x74c085430f84f2 0x6e414c82a300ee 0x42e17c830f04f2))))) (q (q (q (q (w 0x22040858a5510c5 0x18a443f427986d6 0x2482187c60705f3 0xc3c167821305f2) (w 0x9e6038827908fa 0x10444a287530779 0x18bc2ad818f08fa 0x220c14c82a30026)) (q (w 0x42c431807104f2 0xb2418a427986d6 0x139430883a51716 0x1fcc0a7807d14ca) (w 0x2c0412087830506 0x18f43ad872114aa 0x1d4c4a2840f0eba 0xb3c11d82590ba6))) (q (q (w 0x156c0c7847d04f2 0xa8c44180130c5e 0x220408588630532 0x30c407542c986d6) (w 0x22044058b5f10f6 0xa8c2ad829906d6 0x3ae4418341106a 0xc5c25781e104e5)) (q (w 0x23ac57c84e5062a 0x1fcc0a7807d14ca 0xb241a080eb19f6 0x29544a287210c7a) (w 0x11f43a9875b0eba 0x18bc2ad818f0ba6 0x4c11d82cf0c76 0x1e0c44182990546)))) (q (q (q (w 0xdac440810b10c6 0xdc109401384f2 0x42c3148921174e 0x2882009c87f0026) (w 0x2dac26f80750206 0x259c1ea850c806f 0x20d4502822d10f6 0x260c3c18343078e)) (q (w 0x23dc3a98987128a 0x1d444d888c10eb2 0x218c14f887d077a 0x18a4067886f1646) (w 0x2084030884710fe 0x8b443d40eb8026 0x127c0148ab1106a 0x1e0c217842b0252))) (q (q (w 0x1d4c4c389451306 0x1d444d8875911ee 0x218c14f887d077a 0x18a4067886f1646) (w 0x2084030884710fe 0x58c0b940298026 0xccc51a86330826 0x2be401480eb10ae)) (q (w 0x2c8c14f886310fa 0x184423878310fe 0x25144c1836b1102 0x4c41083bd0ea6) (w 0x28d40f382368053 0x3ae5b98af913ce 0xbb417589c90095 0x1564148814d0e82))))))) (q (q (q (q (q (q (w 0x111415c4103846e 0xdc43f9886f0686 0xfb454a8c3b09b6 0x13bc0b5810319b6) (w 0x18f43ad872109e6 0x17b407588630eba 0x25143ac86eb1106 0x20841de87531306)) (q (w 0xdac3c188810026 0x8cc0ff410b8052 0x56c0b5c80b0253 0x74c2ff86d5179a) (w 0x42c19780d70372 0x100c088862f0ab6 0x220c2f680eb10c6 0xef43a98983128a))) (q (q (w 0x208403088470f06 0xa8c1b588810026 0x77408141e18052 0xcc406b81b903c2) (w 0x18bc2ad810b065e 0x3ac43184030222 0x220403088470f06 0x1d4c4a2898306d6)) (q (w 0x1d7431e875b0e42 0xa8c0098821077a 0x35e01488830bda 0xa44123861116fd) (w 0x13844374103858e 0xf8405e816510f6 0x1d6447b834105d6 0xa41518883077a)))) (q (q (q (w 0x42e0a787f30292 0x72456282871069 0x42c18982250456 0x56c0a787f3003e) (w 0x1d4c4c382450dae 0x1d7431e87511182 0x14ac0098821077a 0xa94578410b9016)) (q (w 0x230449f8047057e 0xa444183bd0ea2 0x21ec5788b328393 0x72441a83e1017a) (w 0x220c1de8751127e 0x21ba0e4c0290546 0x18541d38577054a 0x1d444d8893f095e))) (q (q (w 0x7860148883077a 0x78413981fb02c9 0x1e0c03a88570392 0x18f401488830206) (w 0x261c3ad87210eba 0x4c41083bd0ea6 0x86424682ee83c3 0x1c1443741e7829e)) (q (w 0xd041858165017a 0x1fcc0e481e105da 0x1c54405810b03ce 0xbc5e686ad0dee) (w 0x1e0c11b807501ce 0x25fc3a889b1128a 0xa444181030bda 0x1d6c390875d0c7a))))) (q (q (q (q (w 0x20841de8753130e 0x215c1b588810026 0x5a40b5410b81ae 0x211c0e9855b02b6) (w 0xa8c009882100c2 0x29943f9416b8052 0x2204220844f15e2 0x5ac1b7802906d6)) (q (w 0x100c304847d0372 0xe8c57c8b6f10c6 0x184423855b0216 0x215c01482a3128a) (w 0x1d4c4c3864901ae 0x22040098821077a 0xee43a940d786d6 0x18bc0098821077a))) (q (q (w 0xb4a085c36b0052 0x1d4c4c386490f06 0x22040098821077a 0x158c469860706d6) (w 0x4c4108061108e 0xdac014862f0546 0x3423e8cc682d7 0x44443141c982c6)) (q (w 0x42c0b1816b0392 0x1e0c32480d70c5e 0xa41518061108e 0x20841de8753130e) (w 0x4e1b588810026 0x4a2030c1b90435 0x42e16880d783a6 0x213a094c1c1112d)))) (q (q (q (w 0x189c034416b83f2 0xa3c00940698006 0xfe40ca804d0383 0xfe40e0404d8512) (w 0x189c13a80688393 0x786203848e80d3 0x7402680690391 0x1360f08120803b)) (q (w 0x30c13b81d50335 0x72600e83f9047a 0xbd41df81470171 0x51e0268003003a) (w 0xe1c13a805506bd 0x17845ff85dd0172 0xc7c0a381c90516 0xc00e8533064a))) (q (q (w 0x7546264055809a 0x9fc5fd819b1162 0xbdc1474147847a 0x177413a814703c3) (w 0x8f42e58055181e 0x13ac00e83f90026 0xfe40f0801280ab 0x4ee56e813a828f)) (q (w 0x4c0a38bc3051d 0x1540f0c3bf07f2 0x354c2ef80be80ab 0x7f418f811518b2) (w 0x151c0e48b6f0b96 0x8f461680c30566 0x840f0804d0006 0x1b400e805506fe)))))) (q (q (q (q (q (w 0x30e11e827f07f2 0xe22036c2f300d9 0x1c6c02c83d9063e 0x13ac06185cb05ea) (w 0x15411e837f0042 0xfe40f0806d0336 0x354c05c4021803a 0x9dc1458457137a)) (q (w 0x66c010814704fe 0xc00e823d00da 0xfe402681e100aa 0xfe445e81c0803b) (w 0x2fa00ec01d028e 0x7409040218c4e 0x4441be83c4803b 0x189c45e802100d2))) (q (q (w 0x1360e082f7003a 0x514168865500b1 0x840dc811107ca 0x8f40268627117a) (w 0x760e082f7003a 0x7600e86730241 0x442010c2f10381 0x1532010c0210c4e)) (q (w 0xaa026c3c10766 0x171c69a88cb0646 0xae0e982b1056a 0x28ba02ac021077d) (w 0x188445f82a9045e 0x8427583f90382 0x165c517406980aa 0x234c2a082b5051e)))) (q (q (q (w 0x22c402a8275021e 0x841fc801300d2 0x101c16d80ac80d3 0xfe4034813b0b96) (w 0xc46984eb003a 0x156010805504ea 0xc01880171471 0x70431386050576)) (q (w 0xcc001801d104e 0xe01083f900aa 0x321a00bc6270979 0x5c147401d8332) (w 0x841fc80130006 0x17dc0fc40038242 0x5e00d80290006 0x8600d85f70051))) (q (q (w 0xc0fc8017040d 0x5e08380ae8007 0x248a019c2530ec5 0x15668a835318c6) (w 0x1742034c01b0051 0x12441978399011e 0x8ec6558ca7059e 0x141c151406d8252)) (q (w 0x11145bb8a410642 0x23e3fe83650372 0x23a056c5d10251 0x22543fe836506e6) (w 0x6e408582a2811f 0x56c15d826d0c12 0x9241238981102a 0x23c038808912aa))))) (q (q (q (q (w 0x20ac0568753130e 0x22543fe812900da 0x15f4089874a80db 0x18841d9894e811f) (w 0x2d3c30282d7157a 0x156c314829f0b02 0x7bc2758a1c8173 0xa7c2c0811b05b2)) (q (w 0x1a243148a150172 0x79411b40b98ab6 0x30e0018536817f 0x116a083c0030a5d) (w 0xc449410b8006 0x46e001888e822b 0xa6a090c0030c5d 0xc092413b8006))) (q (q (w 0x5160018a70824b 0xfea0a3c0030ec9 0xc6af41c18006 0x78600183f68393) (w 0x5aa001c003054d 0x17b408d416b8be2 0x2cc143827a83cb 0x7e623d801283cf)) (q (w 0xd8464381a1087d 0x65461b827d0b8e 0x7ee23b80128343 0x6820fec4730025) (w 0xa20d0c0b3080e 0x1dea014c01b0be6 0x126415641ff9272 0x86e4d5877a840f)))) (q (q (q (w 0x89a0d0c2870341 0x13ac1ae42258882 0x8be01d82ca844f 0x5ca004c00902d9) (w 0x6c0dd4007800e 0x5b620182948037 0x1520b9c0930e19 0xb3408a4055801e)) (q (w 0x8461088a4c8377 0x8b202fc5c700bd 0x1004009422d83fe 0x91620280128467) (w 0x4a124c4090025 0xe7c0094253872e 0x9de25d801284db 0x4a13cc39d0025))) (q (q (w 0x12540094289897e 0xa3e24880128517 0x4a14ac4690025 0x3cc009429988de) (w 0x3c6078801281e7 0x4a14dc4970025 0x11e4009429f88ea 0xa8e22f84c88027)) (q (w 0x3ea152c45f0741 0x117c07b40fb88be 0x3e622f80f881ef 0x5ca153c45f0939) (w 0x110402a41739682 0xd410e813280ab 0xaa63eb8068843b 0x32d2156c56f068d)))))))) (q (q (q (q (q (q (q (w 0x19451342038406 0x158c17340658c52 0x11045178b6f00c2 0x209a030c369040e) (w 0x2762154c2a90172 0xac6273817b0472 0x1894463808500b1 0x31a2042ca251746)) (q (w 0x166c51283630212 0xd5c21f41099932 0xb1e20388f88573 0x66a164c14f0ff1) (w 0x96c13d80df0362 0x10442168071012a 0x1d4c3a889451362 0x46a06fc2830472))) (q (q (w 0x52401340298052 0x15c14f4027829a 0x9c18a419b860a 0x96e2f681288363) (w 0x4a213dc44f12f5 0x351400942cb83ca 0x122c15742cd83fa 0xa2413b8058855f)) (q (w 0x5ce28e817284ef 0x33d2169c2451051 0x1f0c12c825d0502 0xa061678a23069e) (w 0x57e26588e502bd 0xa608d802904b5 0x21212dc3ff1631 0x17cc08d40858212)))) (q (q (q (w 0x46e09a827e8213 0x7f209ac0f10025 0x17bc147427f84a6 0x1524129803c85cf) (w 0xbe61368a6a85e3 0x1c4a09bc13703f5 0x1822074c48d01d2 0xf40dc841f022e)) (q (w 0xb9409643058ad2 0x2fe3c380be825b 0x482185c2d506b5 0x32bc528430f9302) (w 0x191435d8b888627 0xc961b48655145e 0x722198c18f02d5 0x8ec2ae814500ee))) (q (q (w 0xd060e785ff0372 0xa42ad82e70661 0x42a014cca10252 0xc04211804f0676) (w 0x23408e840309d6 0x2c125856302a6 0xc06167823b031e 0x4be5d0812f016d)) (q (w 0x452198c4eb0dc5 0x16441f340298052 0xc7c20f417b82f6 0x484303431f83c2) (w 0xd262f78128868f 0xffc211808d061d 0x181c30485531892 0x42c18f430f8052))))) (q (q (q (q (w 0xa46248146863f 0x88418786090aa6 0x4844c085530052 0x2132110c6090c0e) (w 0x2a2c0a3425184a2 0x1d4c4c185530806 0xc3e30480290bb2 0x7de0fb819d0385)) (q (w 0x1a402980f711c9 0x7dc12a81f2869f 0x7cc0e3814483e7 0xc8408381e1069e) (w 0x32ac027802309d2 0x4fc304823b061e 0x4fe10982211942 0x8e42e58321028d))) (q (q (w 0x53c4e641c78806 0x35bc3fc885d1022 0x78403886d502b6 0x25fc0e3804f0642) (w 0x8e40e685d90eb6 0x32843048553027e 0x47209fc0290442 0x31ac029815301f6)) (q (w 0xc7c0f0831b025e 0x1a4125808d0602 0x154c624802881f7 0x22dc11f411d8c12) (w 0xa4655811d028e 0x4fc3048553039e 0x13ac11c804e823b 0x88408e831f01f6)))) (q (q (q (w 0x3ee09f824b011a 0x47625084a510f1 0x339c097c16f0391 0x4bc12e413f8476) (w 0xdb403188b4825f 0x2a5406380cd012e 0x1ff441f888b029e 0x129425384a3084a)) (q (w 0x1d6c4bf87750e42 0x4fc0dc40638ba6 0x3dc54140cd8932 0x2a8c21e8c9f04e2) (w 0xa3c03b8257064e 0x106411c84030936 0x17bc5da41478426 0x3da0a9c0fb051e))) (q (q (w 0x7ac2658a2305f6 0x514083819d0386 0x8ec32a80771052 0x100c24d81b9051e) (w 0x230401182511942 0x3ec65085d90ea2 0x11b4147416f8052 0x54e07d81531942)) (q (w 0x28741cd81d100b1 0x70e2758caf145a 0x2ec18180f90281 0x4840e181550682) (w 0xa8c0dc849b039e 0x30ac4454141851e 0x1c8419c85ef10be 0x174c3a8875b1362)))))) (q (q (q (q (q (w 0x4740a0823911be 0x100c147847d0052 0x17bc37984de838f 0x174c3ad872100c6) (w 0xa3c23e8029061a 0x54c0e3841900e2 0x100c275809901f6 0x2dd468e41c782a6)) (q (w 0xc8418e81411a6a 0x158c201810b0842 0xd8402f41c98372 0x3840b341f38afe) (w 0x299454a82bf0946 0x1ff441f888b10a2 0x18f42f7877510be 0x1d6c3ae88c10e42))) (q (q (w 0x47c0f985d30ea2 0x4bc1a881c300a6 0xa3c23e8029019a 0x126c0e781210372) (w 0x3ec0a981c70392 0x3da070c15318aa 0x8ec0e9822f00ba 0x71e2f7801080bb)) (q (w 0xa3c070808b00ba 0x3ec0dc81530936 0x15ac0e281ba80bb 0xc8c1b08549020e) (w 0x13c0198311049e 0x1064275809902de 0x54c0dc85630806 0x3ec02e8ca10046)))) (q (q (q (w 0x108400b88a28067 0x17a04cc10b0176 0x16441b08a1d03a2 0x3064648405f8b8e) (w 0x2de2e380b7015e 0x1d4446086571099 0x5c21080950122 0x7ac2a7854b063a)) (q (w 0x5c06887b2802f 0x41c05b8053033a 0x171c07c809900be 0x100c14780cd025e) (w 0x54c0dc8563039e 0x230424d81550046 0x17465085d90ea2 0x315401980fb0052))) (q (q (w 0x3dc117401782a6 0x22c24d828f0016 0x6e400b805d02a6 0x100c46f87b301f6) (w 0x2304045830b039a 0x6e400b85d90ea2 0x3ec02e8ca102a6 0x5ec3d940238052)) (q (w 0x230401185c70476 0xc2c06185d90ea2 0x328400b808b039a 0x6e40a9856300ba) (w 0xb3200bc02901f6 0x136a011c233170e 0x26043044033823a 0x1760468053868e))))) (q (q (q (q (w 0x17e3fe811d14c9 0x11f414780998bde 0x2a8a05bc02900ba 0x8941f980590612) (w 0xcf40a2852b06a6 0xf4220823b00ee 0x84c1b9808d040e 0x2dc02e828f02c2)) (q (w 0x51c2e54077802e 0x1dc02e823907fe 0xc74009405d816e 0x100c19d842280ef) (w 0x2ee00b805d016f 0xa3c23e80990051 0x110417e40998176 0x5c02e84030132))) (q (q (w 0xb6c511835080bb 0x100c02084208133 0x113c00780c502b6 0xa402e800f8116) (w 0x32840124041802e 0x2dc00b40418082 0x176020824b011a 0x25fc2f789a50ff9)) (q (w 0xe2a045c5d10eb6 0xd4c04580151a62 0x5c01481210282 0x106420d8071051e) (w 0x56020805d039e 0x8ec00580af0775 0x25fc2fb8ce28117 0x13a046c5d90eb6)))) (q (q (q (w 0x54045808d00aa 0x5c014807109d6 0x10402e81b9051e 0x1fac5f88844802b) (w 0x17643a889b10bee 0xcec0a084210122 0x5409f812f00aa 0x6e414780170052)) (q (w 0x10402e84030932 0x5c007804118aa 0x8c20f400f8052 0x2f2c3fe40158466) (w 0x8e10f800e802f 0x5c2f885e90629 0xa42e9875d0c7a 0x3c16783510576))) (q (q (w 0x1066b4884c802f 0xaec0208bcb0ff1 0xb3c00b8ca10052 0x3c1678307001e) (w 0xfac25184e2802f 0x4e46578c528053 0x94c0fe801300ae 0x71c2b084990466)) (q (w 0xb3c01181cf0242 0x126400b8cab05aa 0x213200bc00f157a 0x5c65082cf0042) (w 0x324096400f801e 0x865b18076802f 0x8e1198b8703f9 0x10618e83210a9d))))))) (q (q (q (q (q (q (w 0x44413d83551981 0x43403b8422809f 0x23f43f14055822e 0xaec088800f00af) (w 0x142c21180710c0e 0x4440f282e70242 0x65a02ec121112a 0x17bc02a408d801e)) (q (w 0x23404e86031162 0xb9c02e8121112a 0x224085405d912a 0x3c403b8423083a) (w 0x3c038805680ef 0x23603b80530576 0x26040468b570845 0x17bc03bc05d00ee))) (q (q (w 0x22442f98076811b 0x32ba03bc2cb011a 0x4c046c2f901e6 0xe542a4409184a6) (w 0x17bc048409d89d6 0x222c2bf809c816f 0x2dc42f88791856 0x2442e987511362)) (q (w 0x18245b780910692 0x1de02e80770ab6 0x1dc1478bb505ce 0x30ac071888a813b) (w 0x21e42e987511362 0x274173812910be 0x17403b828f0372 0x108c13682cc80ef)))) (q (q (q (w 0x15416c81ef0082 0x174007855b0c12 0x1dc109828f00ee 0x15400885ef00ab) (w 0xc740f0405580ee 0xa7c0fe844516c6 0x2dac07440238046 0xaec02b405d89be)) (q (w 0xd94044807100a6 0x1924081805d1a1e 0x1d744c387210c7a 0x1e1c2e787530eb6) (w 0x127c20587e30bda 0x3c02a828f0046 0x156c1298cc080af 0x4440ea81210626))) (q (q (w 0x15c0f24077851e 0x8c144827700ee 0x15e02a800f051e 0x1745bf810511f9) (w 0x1d6c4c187210c66 0x174c532814f0ea6 0x20ac094878d00da 0x9dc03b80571122)) (q (w 0xa3c011849f0512 0x15e02a800f0816 0x120437040778bde 0x2de1048002813b) (w 0x7205dc5f300ad 0x15fc27383f11862 0x1ec2418062803b 0x30425381670192))))) (q (q (q (q (w 0xdc0ab81ac80c7 0xafc04e8063006f 0x20fc324801d1116 0x1d4c4c388950f1a) (w 0x1c8401487511182 0x217c0a785d30eb6 0x23a00ec8910252 0x10fc1a184fd042e)) (q (w 0x72031c49f094e 0x2ec448855b027a 0x1dc415806d112a 0x7602a800f00ae) (w 0x32bc02bc55b05f1 0x8c109828903e2 0x3c00e8055051e 0xb3203bc01d02d6))) (q (q (w 0xa3c1b2825b063a 0x1de2f780768177 0x127c0a7807b00b9 0xa3c05d80230ffa) (w 0x17dc3c6882b0816 0x23f44c387210c92 0xaf405687530eb6 0x1dc415812910a2)) (q (w 0x100c0078055003a 0x2dbc19f82a0803b 0xa7c078805305a2 0x8e147800f093e) (w 0x156c304809116dd 0x15614781110242 0x1de02a800f0fc5 0xf4403dc04b0e91)))) (q (q (q (w 0x28140238615007e 0x21cc41c8d930856 0x26c4460893f0bda 0xaca05dc5d30ea2) (w 0x316147805301e2 0x9ec2118b630335 0x3c0628b6f067e 0x14a062c055051e)) (q (w 0x9ec20f8b6f0112 0xb1402e4053889e 0x33640818d0f0113 0x8f406282db0bda) (w 0x18f403b87750176 0x1d6c3ae89870e42 0x102c01185d30ea6 0x74147805300aa))) (q (q (w 0x2df4010841e80ef 0xa3c02980770882 0x7942f7801d001e 0x842f780548043) (w 0x192446e805c8043 0x16a202ac14f013e 0x31416d89750112 0x53c02a883f047a)) (q (w 0xa3c01180530ffa 0x1e34007882b0816 0x13ba011c8790252 0xf2413983ab0752) (w 0x11f44b88033029a 0x3584227804f0c92 0x21e4614878d06ce 0x9cc2714033823a)))))) (q (q (q (q (q (w 0x1c840a7809d0296 0x35c40a40538eb6 0x2c840dc85ff02b6 0x1ff4227804f14da) (w 0x222c259864900a6 0x4442ad8033070a 0x8c08e85f31122 0x20ac00e836710f2)) (q (w 0x261c4c188950f1a 0x25fc3a889b10ea6 0x1d7431e875b0e42 0x8e0078021015a) (w 0x2df4304832f14b9 0x8c00e820716de 0x5b2019c0210252 0x1b406080330936))) (q (q (w 0x3c01080230882 0x35c2010c403003a 0x1b243f540238be2 0x50c0a787b700e2) (w 0x25402e891f048e 0x10b408186490576 0x17c42ad88450c12 0x8c3df893103e2)) (q (w 0x74205828f0426 0x26c43a989870042 0x18f43ad87210ea2 0x17bc00785d30eba) (w 0x8414780148047 0x17bc00e80230882 0xeba00ac02102d6 0x17436b82df0952)))) (q (q (q (w 0x1ff40a78a0d0586 0x102c147841f089e 0x17dc59b82bd0f1a 0x1c84694819f10f2) (w 0x19243ae863d0eb6 0x1d4c4c3824700e2 0x20ac42882bd015a 0x17dc1474023801e)) (q (w 0x1c40118441083e 0x2b43a98987048e 0x3c4158851057a 0x8c2fb82328047) (w 0x74010801510a2 0x7650280d2802b 0x860a6848312e1 0x8e00a8b230061))) (q (q (w 0x20ec09680dd0039 0xd141c280c9046e 0x21744468ccd162e 0x2c8c0348c290042) (w 0x1d444d888c11306 0x261c324875b0e42 0xaa443a85d10ea6 0x261c49980690be6)) (q (w 0x5459185d10ea6 0x2c8c08a8023001e 0x27dc0cc401d802a 0xe142c884e71882) (w 0x6f41c6403182a2 0x50c1f4834b01ca 0x25c426d81d3003e 0x6e42ff881102b6))))) (q (q (q (q (w 0xd545908a6d08fa 0x14c3fc844f009e 0x44401888870966 0x1e242f98649111a) (w 0x1d4c4c383671646 0x306c04a875b0e42 0x10ac1a182a9003a 0x26c400a80690046)) (q (w 0x21d400785d30ea2 0x45200ec0151646 0x7600e80151646 0x8e00a8b230049) (w 0x191408c84450de9 0x48c64580c30326 0x8c2c888f306c2 0xc600e80151646))) (q (q (w 0x74018823d0109 0xe0c0314031802a 0x2745338037094e 0x1fe444382bf0052) (w 0x261c4c1883b0592 0x23043ac88f70ea6 0x1d6c390897f0ea2 0x266c034860b0ba2)) (q (w 0x21742e887531306 0x7415480230a72 0x54591800f0062 0x3c09e8022801f) (w 0x1041138a2e801f 0x126c2ff81d30056 0x4441aa824d0372 0x1a4007846d088a)))) (q (q (q (w 0x3e00e80151646 0xc9419d835302b1 0x2c8c0348305054a 0x81c5b783690882) (w 0x18430b89be8047 0x3c22080230222 0x2c8c08a8015003a 0x2132007c403002a)) (q (w 0x5400782130172 0x3e00a80690bee 0x560398097018d 0x1ea00ec1330501) (w 0xbc2011c3b7159a 0x29c52440299162 0x33d468d402b896e 0xc65118c810502))) (q (q (w 0x364c00ec23b0039 0x572019c00f05b6 0xa645880290076 0xde1e483cb1175) (w 0xee18b8ab90629 0x1d2020c48716e1 0x83405b404f8c66 0x2b62029c127034e)) (q (w 0xb3c3024055801e 0xa2c55e8aba80bb 0x1392030c2d70536 0x1de2031c0270356) (w 0x2dbc55d406d8436 0x213413a829b0516 0x1bec09085ef0be2 0x1b7c1a64073912a))))))))) (q (q (q (q (q (q (q (q (w 0x3ac0818a670192 0x25144c184af03ea 0x62a03bc93d130e 0xa2c13f4085979a) (w 0x25e2ab82968113 0xc5404ec33303b5 0x1d4031802707de 0x1bc42aa80970356)) (q (w 0x260c4a287210c7a 0x174c3a9875b0eba 0x29e169821280c7 0x3032027c555009d) (w 0x3f205bc1c1012a 0x1d3405b81a11682 0x216c0b981c0816f 0x20e413380eb012a))) (q (q (w 0x1b42f688251b26 0x23044bf85f1016e 0x1d443ad8983128a 0x29c02a85d30ea6) (w 0x91424f8073001e 0x18c0b340a79a56 0x12bc031c575036e 0x277205bc6130962)) (q (w 0x343c37082ef0ab2 0x1d043ad87210fee 0x12c408986f70096 0x1d7431e81df095e) (w 0x82c52a40bb8ba6 0x77c0d580bb0182 0x1d740b388c10c7a 0x22142e985790ea2)))) (q (q (q (w 0x12bc25580b71072 0xcaa05bc6130962 0x1b8418a82ef013a 0x44c37b87f71a1e) (w 0x1d6c3908753128a 0x173c3ae863d03be 0x2cc0bb88a0813b 0x77c0d54035806a)) (q (w 0x23dc31e8035013a 0x173c0b387590eba 0x2dc03188850af2 0x12bc24f82ab0c26) (w 0xea031c2410962 0x12c04ec0270d5a 0x297c15f8af90167 0x1e1c41c888503be))) (q (q (w 0x2514460863d0bda 0x173c3a987510eba 0x1f40be40b78dce 0x7d406381df062a) (w 0x17c404a87f71a1e 0x25fc31e843f006a 0x1d741a1898311ee 0x24f43a987590eb6)) (q (w 0x17b43c388850b9e 0x18c05b86110482 0x127c695824515b2 0x12bc25880a7001e) (w 0x209403b888480c7 0x12ac30685ed0f0e 0x18f43ad87210ea6 0x18c56c85d30eba))))) (q (q (q (q (w 0x18e2f7800f014e 0xc611e82cf0061 0x10ac30a83d10045 0x17b44398d931072) (w 0x1d4449f88c11362 0xa2c2d082588047 0x313c167823b0702 0x13e401185ce814f)) (q (w 0x2f3463a880e8047 0x3ac11b817710b6 0x209457c864917a6 0x212c30a82d30ad6) (w 0x17b43c38d931072 0x230439085f118b6 0x260c4a28987127e 0x8c3a987510eb6))) (q (q (w 0x9bc12b40238b9e 0x13c442d815b14a6 0xbd405f805913ce 0xc416782db05e6) (w 0x1d7431e898300e6 0x8f43ad872118b6 0x17b457c800f0426 0x2de3a9894500c6)) (q (w 0x203c0ca80b103d9 0x216c11b851d179a 0x2dc41280eb0c92 0x10ac04a8af90686) (w 0x17b443982131b76 0x25144c1807312ca 0x1d444d88753130e 0x18c3ad872118b6)))) (q (q (q (w 0x17b43a6884a8163 0x8c2f880b1048a 0x8e2e7806300aa 0x15dc5af80e70139) (w 0x2be430a81df008e 0x1e1c6c98839110a 0x1c8431e85ed18b6 0x1d744a2893f1182)) (q (w 0x173c3a987510eb6 0x5f40d7405595b2 0x8c43c381df0656 0x27612088850c1e) (w 0x5dc140828304f9 0x27430a84ff05b6 0x1d7431e875911ee 0x25462d823d0be2))) (q (q (w 0x36ec439894515f2 0x17b44428b331362 0x1d6c3908ad90426 0x1543a98751127e) (w 0x27600780630046 0x8dc19580a305b9 0x2be404e88250c92 0x260c4398dbb0462)) (q (w 0x26c43a98987128a 0x1e1c3ad872118b6 0x2b642f688851666 0x24fc0318023001e) (w 0x5f418a409d8ea2 0xd468780a383be 0xcc00e82f304ee 0x18f43ac88f70482)))))) (q (q (q (q (q (w 0x1c8462d85f10eba 0x27412287870eb6 0x84c2f6888503ea 0x18c0118ad900aa) (w 0xce3a98983001e 0x148410c80bd0fed 0x192442d823714d2 0x7d4019882501d6)) (q (w 0x1542f68787013a 0x1d4c4c389451306 0x1d6c3908c5b12fe 0x3c031802315b2) (w 0x2f2a011c5ef0b9e 0xcb2019c14f05fe 0x1d44460814f013e 0x29a02ac75b12fe))) (q (q (w 0x1ff400f828d01b6 0x217c28e819f00aa 0x2cd409d805a80ab 0x5e412f405b8182) (w 0x99c1328097014a 0x23043a989451306 0x18e3ae863d0ea2 0x1d4c4c18b03002e)) (q (w 0xbbc172838e802f 0x5c245814d01fe 0x88c02a881500b6 0x1cc120823b059e) (w 0x1c844bf88910f1a 0x2be43ae863d0eb6 0x3c4368753128a 0x83a00bc023107e)))) (q (q (q (w 0x99418b818309aa 0x3240b2812d158a 0x14045b9864900ea 0x21e407a84a9002e) (w 0x26c446089870f1a 0x84c3ae863d0ea2 0x21b43a9894515f2 0x156011883f001e)) (q (w 0x23ac34b84d31025 0x1bac3a989450666 0x5cc3fe405b8eb2 0x1e3402d885f0432) (w 0x25fc3a98987128a 0x103400240978eb6 0x1fc49b891f000b 0x194c04b895502d2))) (q (q (w 0x192401780cb0dee 0x91416987e316e6 0x261c3c6807300aa 0x1d6c39087590d4a) (w 0x1d4c4a28af90426 0x156007802310da 0xed428e84e900cd 0x88c17a82f310be)) (q (w 0x12018c86d0062 0x24dc48f86f70ca6 0x5a401780cb00fe 0x1d643528b7312aa) (w 0x251457c875b0e42 0xc441540058ea6 0x68c40a8b03000a 0x1e34039821300aa))))) (q (q (q (q (w 0x8c448800f10da 0x18d202ac7531306 0xb6c05140678aae 0x25e120829d003a) (w 0x2760be80e71935 0x1f4272809b0429 0x53c390897f0916 0x1d4c4c180668137)) (q (w 0x1d9a033c75d0c7a 0x3240cf8b5f00d6 0x20fc519809b013a 0x1d6447b875b0f1a) (w 0x260c2aa875d0c7a 0x222c0a780670ea6 0x2fdc04a82b88137 0x1f402c8415018e))) (q (q (w 0x25c17a82f30916 0x1e340a7809b003a 0x18f43ad897f128a 0x21b42aa849f0eba) (w 0x91421387531306 0x69200ec29d0482 0x313c12b80870516 0x8ec167828d19f6)) (q (w 0x80c0c08bca80fb 0x19c0be80c910f2 0x1e340a782af003a 0x18f43ac88f7128a) (w 0x21b444585550eba 0x7612087531306 0x9c37b81ab05dd 0x12b4118811302ce)))) (q (q (q (w 0x1d6c39087511362 0x20fc0f18766810f 0x21c43c8245006a 0x1f440a8b03196e) (w 0x23dc3c6801d0ffa 0x222c2aa849f0eb2 0x88c2fa87531306 0x76039800f10da)) (q (w 0x10a40c2806f02e9 0x3b42b8821712d6 0x23dc3ae84ad010e 0x18cc2aa80cb0eb2) (w 0x25145b9804f0d1a 0x24f2037c7531306 0x284c0b2856f079e 0x2f441f8a330456))) (q (q (w 0x8643fe806f10f2 0x194440a805b10be 0x39c06480050d5a 0x1f8c5b98633009e) (w 0x155410985f5003a 0x22443c680551116 0x260c007802310da 0x23dc3a98987128a)) (q (w 0x18f43ad897f0eb2 0xa4c41f401d8eba 0x19c04b809d04e6 0x1d6447b878d09c6) (w 0x1c8462d875d0c7a 0x21b42aa82410eb6 0x15614e87531306 0x91401a821d04ed))))))) (q (q (q (q (q (q (w 0x18c1318a72806b 0x5c40a8705036a 0x29407a8a4b00fa 0x2924018883f1ac2) (w 0x1e3403982d310f2 0x1d444d887590d4a 0x9043ad872118b6 0x224400e8af90426)) (q (w 0x8c4368753128a 0x14c0194017801e 0x1d7431e878d1496 0x2be43ad872118b6) (w 0x222c1188753128a 0x592018c7511362 0x32dc03a817d035e 0x1ff403e88151606))) (q (q (w 0x260c3c682310062 0x1d444d8875911ee 0x1c8462d875d0c7a 0x251457c82410eb6) (w 0x9a018c88b0ea6 0x2c0c65b89f50ade 0x1f401a8815107e 0x21e402a814f0ffa)) (q (w 0x88c00b888b0062 0x1cc10985f515f2 0x8c43688910f1a 0x1d4c4a28983001e) (w 0x5e00e875911ee 0x1d444d888c101a5 0x1e343a989870c92 0x124028403190f2)))) (q (q (q (w 0x245c36a840d066e 0xc40b18c35126e 0x20540d1883f01ea 0x1d444d88983000a) (w 0x1d436e88bb09f2 0x1e344c388790c92 0x2be43ad872118b6 0x1cc4368753128a)) (q (w 0x5c415800f003a 0x6cc34b40318046 0x261c0a780151476 0x563ad897f0ea6) (w 0xddc12184d90dad 0x2fdc4758a350396 0x1ff400c809310be 0x20540d1883f002a))) (q (q (w 0x18f43ac86eb000a 0x194407386ad0eba 0x1e344c386490192 0x21b43a9894515f2) (w 0x7462d80730062 0x3c436875b0e42 0x5601180171056 0x14ac14388f503b1)) (q (w 0x20fc054801f12d6 0x8b43fe8571102a 0x5240a78027000a 0x8c442f827309c6) (w 0x251443c8a4913c6 0x26c43ac88f7130e 0x19e42aa86330ea2 0x1d6c3908c5b009e))))) (q (q (q (q (w 0x21b43a989830f1a 0x1fc0e582188033 0x25fc3a98987128a 0x4ac1c540318eb6) (w 0x14ac224801f000e 0x24f44f5885f0686 0x284c0b3856f055a 0x1d6447b8a330456)) (q (w 0x1e40a875d0c7a 0x5dc4f3853b0005 0x8f405e81e710be 0xc43fe8007107e) (w 0x641098005102a 0x18cc07380c90d5a 0x20ac00a888b0aaa 0x1cc00e8c5b002e))) (q (q (w 0x8c43688910f1a 0x1c843a98983001e 0x8140b240058eb6 0xbbc18c83150de2) (w 0x12003c14d0202 0x173c01188910be6 0x1aac1f740058596 0x600080aa802b)) (q (w 0xe9c566803f00f5 0x12ac01586151176 0x6624483c2802f 0x762ad857f05f1) (w 0x36da00fc073000a 0x63c265829b0516 0x8e2ad808d059e 0xae25784b10165)))) (q (q (q (w 0x316c2bb80270139 0x7d40ef802b0c2a 0x24fc390863d0312 0x1d6c3ae88c51306) (w 0x175c5af87530ea2 0x17c4416877d1092 0x3c00f8dab0482 0x1cc002802306a2)) (q (w 0xae13681f8804f 0x127c2558861048a 0xd62b582f88067 0x24fc019803f8c2a) (w 0x23400785d30ea2 0xce00280730ab6 0x12c414f8b7b12d1 0x40c64049893e))) (q (q (w 0x12430a8047008a 0x1d145e682450062 0x8dc438867b0d36 0x99c5b98c030192) (w 0x208c57c801704ca 0x261c4a2806d106e 0x26c4460893f0ea6 0x174c3ae863d0ea2)) (q (w 0x13545bd8a548003 0x19fc356803b029e 0x12bc25880ef0096 0x99c15f803f0063) (w 0x24fc29c801711d2 0x18f43a889b11182 0x1cc2ad85d30eba 0x1dc4142403b800a)))))) (q (q (q (q (q (w 0xfe11b84ef04d2 0x205c57c81df16e6 0x14e401980010076 0x261c4a2898300da) (w 0x174c3ae863d0ea6 0x156c046801f004e 0x212000c00500e6 0x8dc34980338d36)) (q (w 0x299c00c896b0192 0xba4098883116e6 0x183c3088d8705d6 0x1b400285390002) (w 0x1d4c4c389451306 0x9c2e9875b0e42 0x642000c01f001e 0x8d420685770142))) (q (q (w 0x8dc006861509de 0x2dcc15f81870062 0x99c47481df15f2 0x2064424801704ca) (w 0x260c03685f1105a 0x230449f8753128a 0x1d7431e87511362 0x41a88dab0ba6)) (q (w 0x14e40078027003e 0x7d40734001800a 0x20ac5b98a670cd2 0x1e3429c829d0046) (w 0x1d4c4c389451306 0x8dc36a400d8bae 0xc52004c009002f 0x2200cc14d0582)))) (q (q (q (w 0x8dc4f2400995f2 0xaf40fa8211050a 0x35e40c380190012 0xd4442881df037e) (w 0x18f400f888b001a 0x260c4a289871182 0x175c3a987510eba 0x43c6886d107e)) (q (w 0x1429c8073001e 0x3614d803c8003 0xf413c829b0269 0x92417a81d300b2) (w 0x8f45b782b3056e 0x924048401f8352 0x23400f80238516 0xa540ae401f8ab6))) (q (q (w 0x152458482530762 0x156c2bf84e707c2 0x7c0078daa804f 0xc603980050002) (w 0xe404485c50051 0xa6414a802982ba 0x15fc27383b10a92 0x746aa40398ab6)) (q (w 0x1cc0028001003e 0x35c41228a748077 0x5f40d840458472 0x2ccc30a8c5b0aee) (w 0x1df40ef81f5008a 0x24fc3a989830482 0x18f43ad87210ea2 0x7d403a40478eba))))) (q (q (q (q (w 0x174c3a9898303fe 0xa2c01e81dd02ca 0x17c402340498536 0x14000801f0ba6) (w 0xee01d803100e6 0x77c14881f5007d 0x261c4c188190efa 0x173c3ae863d0ea6)) (q (w 0x14e4018803b0be2 0x14000801f0ab6 0x46c0fd403180e6 0x5740148253195e) (w 0x12201dc2390ab6 0x1c8462d847d1b82 0x4a01fc5cf0eb6 0x9dc09c80139a8e))) (q (q (w 0x94c17c8585195e 0x5dc01f815d0076 0x114307896b09fa 0xbb417582db0ab6) (w 0x21242e7875911ee 0x210c171801f0072 0x1da01cc01f05c6 0xca022c4ab0c26)) (q (w 0x25ac064823704d6 0x11430781f50c92 0x261c390863d16e6 0x1d744248983128a) (w 0x174c00e87530eb6 0x1df442180391032 0x3c01882e305d6 0x400f82610a72)))) (q (q (q (w 0x32ba00ec073000a 0xec0148253026e 0x70a018c55b02ba 0x6140044033823e) (w 0xf4019804902fe 0xf3c018829b0516 0xd400184fd02ee 0x1e342ad8539093e)) (q (w 0x1d6447b8753128a 0x7c42880190482 0x1d7431e888b03be 0x32fc5fb40098b9e) (w 0x94c11b84ef065e 0x156c29c815d0746 0xa0c32640338f1a 0x11f42ff86850ffa))) (q (q (w 0x640ef80090066 0x25144c1801f10a2 0x18f43ad87210ea6 0x18443685cf0eba) (w 0x5dc00140098472 0x156c01480310ad6 0xa61e9808e8033 0x5342ac89e705dd)) (q (w 0x12434a86f1005a 0x13f41e7806b02ca 0xa2c01e81dd0052 0x127c00c847d0536) (w 0x1d4c4c1888b0a72 0x1d6c390875911ee 0x214416f82e10b9e 0x5dc0094029803e)))))))) (q (q (q (q (q (w 0x32bc00182770272 0x94c02b856b0b0a 0xe2ad815d0032 0x12426d83cd09f9) (w 0x316c001847d007e 0xb6c17082df0052 0x2144013888b0012 0x23dc0398001003e)) (q (w 0x173c3ad87210eb2 0x74007886d000a 0x8d457c82368007 0x2cc415e824700f2) (w 0x261c001882b0c92 0x173c3a98983128a 0x743c6886d10a2 0x400f8539001e))) (q (q (w 0xaa000c073000a 0x1822001c55b011a 0x2dbc15a81d3001a 0x25cc2758ce88013) (w 0x23412480030012 0x8c00280730ab6 0x5ac03980050ab6 0x5aa001c0010252)) (q (w 0x40948003003e 0x17bc000c00500e6 0x33d414687fc8007 0x77c5608099029e) (w 0x1c0ad86d5046e 0x1c8431e863b04b2 0x1d6c3ae833500e2 0x175c4ad8a55153e)))) (q (q (q (w 0x1e3443684a3094e 0x429c800f0006 0x63c23e823b059e 0x1e03980050ab6) (w 0xd64087804d054d 0x18ec67d8cf5056e 0x299452a87fd00e2 0x11f4003800310da)) (q (w 0x3c167818f0476 0x403980050ab6 0x41a4800103d2 0xb1419a8016800f) (w 0x1e4108895b0366 0x196423f87530102 0x1e34436882b015a 0xd24004c5390bde))) (q (q (w 0x342fb8006801b 0x1e0008005001e 0x1ff40a782af012d 0xb3c12c828300be) (w 0x11fc3c680070472 0x1d7431e865900e2 0x174c3a9894515f2 0x3c001800110da)) (q (w 0xd2400080030022 0x3c00440038002 0xd240018001000a 0xe01280018002) (w 0x2604690810f02bd 0x2e9c167823b00ba 0x400186290426 0xbdc00d82808007))))) (q (q (q (w 0x8e4000800f059e 0x1e05c8868800b 0x26001800f0002 0x24000847f00d1) (w 0x10c0458170801b 0x411d800b09ce 0x8040924011859e 0x1a4273801110aa)) (q (w 0x8ec00580af0172 0x19da005c001059e 0x24a45ac8083002a 0x12845f889e10042) (w 0x2a7c44388751362 0x2c41d84110722 0x1044038863b04b2 0x251447b89b10e42))) (w 0x1d4c3ac87510eb6 0x8ec16782410b9e 0x2e4034800d153e 0x2600480010006)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,254),(1,1917109),(2,12550856885),(3,140203504861268),(4,963873136809779321),(7,213),(11,36573917095383922311921668),(23,1842014031989407748),(27,66526292615247),(32,1531273906789720093),(50,140203907539127),(52,2089050),(54,1474565),(90,299612622557033408260752130052),(92,17114734827),(101,1783467236833591300),(103,1153061708514386107),(106,1148547111958536367),(108,16107651163),(111,513184028333783163590768688144332356247637),(132,15704457307),(138,1966200),(217,3136257270044453732370),(265,1917114),(276,106398090113414984043274261),(340,17114234932),(344,9408902456312050671797),(351,170431214968879),(355,129207046168757),(408,129206710657205),(456,186923084324941),(472,1058472920119435445),(483,9408924973759290892471),(510,116560715538516),(804,20669964333),(874,8121057316),(912,3514721),(1117,66526762426438),(1120,3383607),(1167,66524480446500),(1184,116560715669588),(1186,3416405),(1197,66526628192324),(1202,22817710085),(1208,1585317652476911648),(1219,3416373),(1239,128657088274516),(1240,3383639),(1264,1585317102452645968),(1322,66526628192276),(1359,66526628192329),(1436,544986138151395347),(1522,1787985132394184775)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2108301 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0xc00484070661 0x1a405c80d88013 0x2600480030002 0x1a4004800507f9) (w 0x1542005c00f0002 0xac42b181d70652 0x142c884e70762 0x2a006c00101aa)) (q (w 0x46000806908fe 0x8a40a180df0fd5 0x26c442284a112e2 0x10443ad87210ea2) (w 0x342fb8753128a 0x242e7800501aa 0x403480110006 0x2400182c70016))) (q (q (w 0xc05c8114800b 0x33a001c0050002 0xdc5f240058c52 0x1c8416289e10196) (w 0x6cc3ad88bb123e 0x174c2508081066a 0x2a7c52a895b1672 0x17cc23f878710e6)) (q (w 0x17cc002888c8013 0xafc05a40058426 0x17cc004883910e6 0x1d4c4a289af12ca) (w 0x142e987511182 0x41548069001e 0x14e42ac40058006 0x192401787430daa)))) (q (q (q (w 0x261c03683910366 0x11fc2078b390082 0xaa42e98753128a 0x3c002800700d2) (w 0x21a2002c0030002 0xf1c4a04007801e 0x1c05c806510ce 0x1600780050002)) (q (w 0x6cc2f98649002d 0x261c23f8b39081e 0x25141c8804112ca 0xaa403485d30ea6) (w 0xe00280030002 0x1a400180b90211 0x181150002 0x0))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  intro h28 h32 h44 h48 h50 h52 h56 h58 h59 h61 h64 h81 h97 h114 h122 h123 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u33 := (R u97 Z1640 97)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2108301 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4033,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1110,(R u121 Z2096 121),(R u126 Z3204 126)⟩,⟨⟨Z440,Z4137,Z440,Z440⟩,Z1403,(R u48 Z2331 48),Z3430⟩,⟨(R u6 Z650 6),(R Z1581 u96 96),(R (R Z2617 u49 49) u52 52),Z3713⟩,⟨Z907,Z1837,Z2834,Z3917⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4054,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u71 Z1156 71),(R Z2167 u122 122),(R (R Z3259 u123 123) u125 125)⟩,⟨Z486,Z1457,(R u48 Z2383 48),Z3509⟩,⟨(R u7 Z691 7),(R u97 (R u65 Z1676 65) 97),Z2681,Z3762⟩,⟨Z952,(R Z1902 u69 69),Z2854,Z3961⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4078,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1269,Z2251,Z3328⟩,⟨Z527,(R u32 Z1484 32),Z2422,Z3577⟩,⟨Z735,(R (R Z1745 u66 66) u114 114),Z2730,Z3816⟩,⟨Z999,(R u70 Z1951 70),Z2910,Z3991⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4113,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1322,(R Z2298 u41 41),Z3380⟩,⟨Z575,(R u32 Z1537 32),(R (R u48 Z2459 48) u64 64),Z3645⟩,⟨(R u50 Z852 50),(R u97 Z1786 97),(R u126 Z2787 126),Z3866⟩,⟨(R u6 Z1071 6),(R u71 Z2002 71),Z3098,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4038,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1127 7),(R u121 (R u97 Z2107 97) 121),(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩,⟨⟨Z460,Z4155,Z460,Z460⟩,Z1410,(R u48 Z2340 48),Z3437⟩,⟨(R u70 Z661 70),(R u32 Z1589 32),Z2626,Z3719⟩,⟨Z916,Z1848,Z2838,(R Z3931 u56 56)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4060,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u32 Z1174 32),Z2188,(R u126 Z3292 126)⟩,⟨Z495,Z1465,(R u48 Z2387 48),Z3545⟩,⟨(R u7 Z704 7),(R u97 (R u65 Z1684 65) 97),Z2691,Z3778⟩,⟨(R (R Z973 u28 28) u52 52),(R u6 Z1921 6),Z2858,Z3973⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4084,(R u7 Z297 7),(R u7 Z297 7)⟩,(R (R (R Z1293 u25 25) u28 28) u58 58),Z2258,Z3337⟩,⟨(R (R Z551 u28 28) u44 44),(R Z1506 u62 62),(R Z2429 u112 112),Z3609⟩,⟨(R u48 (R u32 Z749 32) 48),Z1754,(R Z2747 u125 125),Z3824⟩,⟨Z1003,(R u7 Z1965 7),(R u121 Z2944 121),Z3995⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4119 u56 56),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R (R Z1346 u25 25) u28 28) u59 59),Z2307,Z3386⟩,⟨Z580,(R u32 Z1541 32),(R u121 (R u97 Z2528 97) 121),Z3654⟩,⟨(R u50 Z860 50),Z1800,(R Z2802 u114 114),Z3875⟩,⟨(R u6 Z1077 6),Z2011,(R (R Z3102 u122 122) u123 123),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4044 u56 56),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1142 71),(R (R (R Z2140 u41 41) u44 44) u58 58),(R u61 Z3227 61)⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z4161,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,Z1417,(R u126 Z2361 126),Z3456⟩,⟨(R u70 Z670 70),(R u32 (R Z1608 u28 28) 32),(R Z2641 u123 123),Z3735⟩,⟨Z929,(R (R Z1875 u5 5) u33 33),Z2843,Z3943⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4066,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1196,(R (R Z2195 u44 44) u59 59),Z3317⟩,⟨Z507,(R Z1476 u125 125),(R u48 Z2392 48),Z3564⟩,⟨(R u71 Z720 71),(R u50 Z1705 50),(R Z2695 u114 114),Z3784⟩,⟨Z980,(R u70 Z1935 70),Z2896,Z3981⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4089,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1301,Z2265,Z3352⟩,⟨Z557,(R u126 Z1516 126),(R Z2433 u112 112),Z3615⟩,⟨(R (R Z789 u96 96) u112 112),(R u97 Z1773 97),(R Z2752 u125 125),Z3858⟩,⟨Z1034,(R u7 Z1977 7),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4003⟩⟩,⟨⟨⟨Z421,Z4126,Z421,Z421⟩,Z1354,Z2317,Z3412⟩,⟨Z616,Z1560,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3689⟩,⟨(R (R (R Z894 u66 66) u81 81) u114 114),(R (R Z1820 u44 44) u52 52),Z2819,Z3885⟩,⟨(R u70 Z1093 70),Z2038,(R u61 (R u57 Z3118 57) 61),Z4022⟩⟩⟩,⟨⟨⟨⟨Z162,Z4049,Z162,Z162⟩,(R u71 Z1150 71),Z2156,Z3246⟩,⟨Z478,(R Z1424 u96 96),(R u126 Z2372 126),Z3498⟩,⟨(R u70 Z677 70),(R (R u32 (R Z1613 u28 28) 32) u64 64),(R Z2646 u123 123),Z3756⟩,⟨(R (R Z945 u67 67) u81 81),(R u97 Z1889 97),Z2847,Z3951⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4072,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u121 Z1246 121),(R Z2217 u123 123),Z3321⟩,⟨(R (R Z522 u67 67) u73 73),(R Z1480 u125 125),Z2408,Z3570⟩,⟨(R u71 Z727 71),(R u97 Z1720 97),Z2700,Z3791⟩,⟨Z992,(R u70 Z1946 70),Z2906,Z3985⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z4107,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,(R Z1318 u122 122),(R Z2272 u112 112),Z3373⟩,⟨Z567,(R Z1528 u96 96),(R u48 Z2450 48),Z3632⟩,⟨(R (R Z814 u25 25) u49 49),Z1778,(R (R Z2777 u56 56) u62 62),Z3862⟩,⟨(R (R Z1053 u69 69) u81 81),(R u71 Z1994 71),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z4007 u56 56)⟩⟩,⟨⟨⟨Z431,Z4131,Z431,Z431⟩,(R Z1371 u123 123),(R Z2327 u125 125),Z3422⟩,⟨(R (R Z631 u69 69) u73 73),Z1575,Z2594,Z3707⟩,⟨Z900,Z1830,Z2824,Z3907⟩,⟨(R u70 Z1100 70),(R Z2061 u112 112),(R (R u61 Z3129 61) u62 62),(R Z4028 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4034,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u7 Z1116 7),(R u121 (R u97 Z2098 97) 121),(R u126 (R (R Z3205 u122 122) u125 125) 126)⟩,⟨⟨Z442,Z4139,Z442,Z442⟩,Z1404,(R u48 Z2333 48),Z3432⟩,⟨(R u6 Z651 6),(R Z1582 u96 96),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3715⟩,⟨Z909,Z1839,Z2835,Z3921⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4057,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1158,(R Z2168 u122 122),(R (R Z3260 u123 123) u125 125)⟩,⟨Z487,Z1459,(R u48 Z2384 48),Z3510⟩,⟨(R u7 Z694 7),(R u97 (R u65 Z1679 65) 97),Z2682,Z3763⟩,⟨Z954,Z1905,Z2855,Z3967⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4079,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1286,Z2252,Z3331⟩,⟨Z528,Z1487,Z2424,Z3578⟩,⟨Z739,Z1746,Z2733,Z3817⟩,⟨Z1000,Z1952,Z2911,Z3992⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4114,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1339,Z2303,Z3382⟩,⟨Z577,(R u32 Z1538 32),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3651⟩,⟨(R u50 Z854 50),Z1789,(R u126 Z2788 126),Z3867⟩,⟨(R u6 Z1073 6),(R u71 Z2003 71),(R (R Z3099 u122 122) u123 123),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4039,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1129 7),Z2117,Z3211⟩,⟨⟨Z463,Z4157,Z463,Z463⟩,Z1411,(R u48 Z2342 48),Z3439⟩,⟨(R u70 Z664 70),(R u32 Z1590 32),Z2627,Z3721⟩,⟨Z919,Z1849,Z2839,Z3933⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4062,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1186 u56 56),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3295⟩,⟨Z496,Z1466,(R u48 Z2388 48),Z3548⟩,⟨(R u7 Z706 7),(R u97 (R u65 Z1685 65) 97),Z2692,Z3780⟩,⟨(R (R Z975 u28 28) u52 52),(R u6 Z1923 6),Z2886,Z3977⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4085,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R (R Z1295 u28 28) u58 58),Z2259,Z3339⟩,⟨(R (R Z552 u28 28) u44 44),Z1512,(R Z2430 u112 112),Z3611⟩,⟨(R u48 Z752 48),Z1763,(R Z2748 u125 125),Z3825⟩,⟨Z1004,(R u7 Z1967 7),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z3996⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4120,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1347 u28 28) u59 59),Z2309,Z3388⟩,⟨(R Z601 u5 5),(R u32 Z1543 32),(R u121 (R u97 Z2531 97) 121),Z3656⟩,⟨(R u50 Z863 50),Z1803,Z2806,Z3880⟩,⟨(R u70 Z1086 70),(R u48 Z2016 48),(R Z3103 u123 123),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4045,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1144 71),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3231⟩,⟨⟨(R (R Z472 u66 66) u73 73),(R Z4162 u56 56),(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,Z1421,Z2362,Z3479⟩,⟨(R u70 Z673 70),(R (R u32 (R Z1609 u28 28) 32) u64 64),(R Z2642 u123 123),Z3746⟩,⟨Z931,(R u97 Z1883 97),Z2844,Z3945⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4067,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1202,Z2201,Z3318⟩,⟨Z510,(R Z1477 u125 125),Z2393,Z3566⟩,⟨(R u71 Z721 71),(R u50 Z1707 50),(R Z2696 u114 114),Z3786⟩,⟨Z981,(R u70 Z1940 70),Z2897,Z3982⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4102,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1303,Z2269,Z3353⟩,⟨Z561,(R u126 Z1517 126),(R u48 Z2437 48),Z3616⟩,⟨(R (R Z790 u96 96) u112 112),(R u97 Z1774 97),Z2753,Z3859⟩,⟨Z1039,(R u7 Z1978 7),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4004⟩⟩,⟨⟨⟨Z424,Z4127,Z424,Z424⟩,Z1360,(R Z2323 u125 125),Z3413⟩,⟨Z622,Z1571,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3690⟩,⟨(R (R (R Z895 u66 66) u81 81) u114 114),(R (R Z1823 u44 44) u52 52),Z2820,Z3900⟩,⟨(R u70 Z1095 70),Z2043,(R u61 (R u57 Z3122 57) 61),Z4023⟩⟩⟩,⟨⟨⟨⟨Z163,Z4051,Z163,Z163⟩,(R u71 Z1152 71),Z2161,Z3247⟩,⟨Z480,(R Z1426 u96 96),(R u126 Z2374 126),Z3500⟩,⟨(R u70 Z679 70),(R u97 (R u65 Z1670 65) 97),Z2678,Z3758⟩,⟨(R (R Z947 u67 67) u81 81),(R u97 Z1890 97),Z2849,Z3955⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4073 u56 56),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u121 Z1249 121),(R Z2219 u123 123),Z3322⟩,⟨(R (R Z524 u67 67) u73 73),Z1481,Z2419,Z3572⟩,⟨(R u71 Z729 71),(R u97 Z1721 97),(R u61 Z2702 61),Z3792⟩,⟨Z993,(R u70 Z1947 70),Z2907,Z3986⟩⟩,⟨⟨⟨Z315,Z4108,Z315,Z315⟩,(R Z1319 u122 122),(R Z2274 u112 112),Z3375⟩,⟨Z568,Z1534,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3641⟩,⟨Z845,Z1780,(R u126 Z2781 126),Z3863⟩,⟨(R (R Z1055 u69 69) u81 81),(R u71 Z1997 71),Z3095,(R Z4008 u56 56)⟩⟩,⟨⟨⟨Z433,Z4134,Z433,Z433⟩,(R Z1372 u123 123),(R Z2328 u125 125),Z3424⟩,⟨(R (R Z632 u69 69) u73 73),Z1576,Z2613,Z3708⟩,⟨Z902,Z1832,(R Z2829 u56 56),Z3909⟩,⟨(R u70 Z1102 70),(R Z2062 u112 112),(R u126 Z3198 126),Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4036,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1118 7),(R u121 Z2102 121),(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨⟨Z446,Z4153,Z446,Z446⟩,Z1405,Z2334,Z3433⟩,⟨(R u6 Z653 6),(R Z1583 u96 96),(R (R Z2619 u52 52) u59 59),Z3716⟩,⟨Z911,Z1846,Z2836,Z3927⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4058,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1163,(R Z2169 u122 122),(R (R Z3263 u123 123) u125 125)⟩,⟨Z490,Z1460,(R u48 Z2385 48),Z3512⟩,⟨(R u7 Z695 7),(R u97 (R u65 Z1681 65) 97),Z2683,Z3775⟩,⟨Z957,(R u6 Z1918 6),Z2856,Z3969⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4080,(R u7 Z295 7),(R u7 Z295 7)⟩,(R (R (R Z1291 u25 25) u28 28) u58 58),Z2253,Z3333⟩,⟨Z532,(R u32 Z1492 32),Z2425,Z3579⟩,⟨(R u32 Z745 32),Z1751,Z2736,Z3820⟩,⟨Z1001,Z1958,(R u121 Z2942 121),Z3993⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4117,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R (R Z1344 u25 25) u28 28) u59 59),Z2304,Z3384⟩,⟨Z578,(R u32 Z1539 32),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3652⟩,⟨Z856,(R Z1797 u67 67),(R u126 Z2793 126),Z3868⟩,⟨(R u6 Z1074 6),(R u71 Z2004 71),(R (R Z3100 u122 122) u123 123),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4042,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1130 7),Z2135,(R u61 Z3225 61)⟩,⟨⟨Z466,(R Z4158 u56 56),Z466,Z466⟩,Z1415,(R Z2354 u62 62),Z3441⟩,⟨(R u70 Z667 70),(R u32 Z1595 32),Z2630,Z3722⟩,⟨Z921,Z1850,Z2840,Z3937⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4063,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1190,(R (R (R Z2193 u41 41) u44 44) u59 59),(R u126 Z3301 126)⟩,⟨Z500,Z1468,(R u48 Z2389 48),Z3550⟩,⟨(R u71 Z714 71),(R u97 Z1687 97),Z2693,Z3782⟩,⟨(R (R Z976 u28 28) u52 52),(R u6 Z1924 6),Z2889,Z3979⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4086 u56 56),(R u71 Z301 71),(R u71 Z301 71)⟩,Z1296,Z2263,Z3341⟩,⟨(R (R Z553 u28 28) u44 44),Z1513,(R Z2431 u112 112),Z3613⟩,⟨(R u48 (R u32 Z755 32) 48),(R Z1768 u33 33),(R Z2750 u125 125),Z3830⟩,⟨Z1005,(R u7 Z1968 7),Z3052,Z3997⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4122,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1351,Z2311,Z3390⟩,⟨(R Z604 u5 5),(R u32 Z1544 32),(R u50 Z2560 50),Z3658⟩,⟨Z866,Z1806,Z2817,Z3881⟩,⟨(R u70 Z1089 70),(R u48 Z2022 48),(R u61 (R u57 Z3116 57) 61),Z4020⟩⟩⟩,⟨⟨⟨⟨Z141,Z4047,Z141,Z141⟩,(R u71 Z1146 71),(R (R Z2143 u44 44) u58 58),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z474,(R Z4164 u56 56),Z474,Z474⟩,(R Z1422 u96 96),(R u126 Z2363 126),Z3486⟩,⟨(R u70 Z674 70),(R (R u32 (R Z1610 u28 28) 32) u64 64),(R Z2644 u123 123),Z3749⟩,⟨Z933,(R u97 Z1884 97),Z2845,Z3947⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4068,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1210 u96 96),Z2203,Z3319⟩,⟨Z519,(R Z1478 u125 125),Z2394,Z3568⟩,⟨(R u71 Z723 71),(R u50 Z1710 50),(R Z2697 u114 114),Z3787⟩,⟨Z986,(R u70 Z1941 70),Z2902,Z3983⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4103,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1309,(R Z2270 u112 112),Z3359⟩,⟨Z562,(R u126 Z1525 126),(R u48 Z2439 48),Z3619⟩,⟨(R (R Z791 u96 96) u112 112),(R u97 Z1775 97),(R u50 Z2759 50),Z3860⟩,⟨Z1045,(R u71 Z1988 71),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4005⟩⟩,⟨⟨⟨Z425,(R Z4128 u56 56),Z425,Z425⟩,Z1365,(R Z2325 u125 125),Z3415⟩,⟨(R (R Z627 u69 69) u73 73),Z1572,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3692⟩,⟨(R (R (R Z896 u66 66) u81 81) u114 114),(R (R Z1824 u44 44) u52 52),Z2821,Z3903⟩,⟨(R u70 Z1097 70),Z2049,(R u61 (R u57 Z3123 57) 61),Z4026⟩⟩⟩,⟨⟨⟨⟨Z164,Z4052,Z164,Z164⟩,(R u71 Z1153 71),(R Z2164 u122 122),Z3257⟩,⟨Z481,Z1428,(R Z2377 u112 112),Z3501⟩,⟨Z682,(R u97 (R u65 Z1673 65) 97),Z2679,Z3759⟩,⟨(R (R Z950 u67 67) u81 81),Z1892,Z2850,Z3957⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z4074,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,(R u121 Z1255 121),(R Z2220 u123 123),Z3324⟩,⟨(R Z525 u67 67),(R u32 Z1482 32),Z2420,Z3574⟩,⟨(R u71 Z730 71),(R u97 Z1724 97),(R u61 Z2715 61),Z3810⟩,⟨Z995,(R u70 Z1949 70),Z2908,Z3987⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4109 u56 56),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1320 u122 122),(R Z2275 u112 112),Z3376⟩,⟨Z569,(R u32 Z1535 32),(R u48 (R Z2457 u44 44) 48),Z3642⟩,⟨(R u50 Z849 50),(R u97 Z1783 97),Z2782,Z3864⟩,⟨Z1057,(R u71 Z1999 71),Z3096,Z4009⟩⟩,⟨⟨⟨Z434,Z4135,Z434,Z434⟩,(R Z1373 u123 123),Z2329,Z3425⟩,⟨(R u6 Z644 6),Z1578,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3710⟩,⟨Z903,Z1833,(R Z2830 u56 56),Z3911⟩,⟨(R u70 Z1103 70),(R Z2063 u112 112),(R u126 Z3199 126),Z4031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4037,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1120 7),(R u121 (R u97 Z2104 97) 121),(R u126 (R (R Z3207 u122 122) u125 125) 126)⟩,⟨⟨Z459,(R Z4154 u56 56),Z459,Z459⟩,Z1409,Z2336,Z3434⟩,⟨Z656,(R Z1585 u96 96),Z2621,Z3718⟩,⟨Z913,Z1847,Z2837,Z3929⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z4059 u56 56),(R u6 Z255 6),(R u6 Z255 6)⟩,(R u32 Z1168 32),Z2170,(R u126 Z3291 126)⟩,⟨Z493,Z1462,(R u48 Z2386 48),Z3515⟩,⟨(R u7 Z703 7),(R u97 (R u65 Z1682 65) 97),Z2690,Z3776⟩,⟨Z963,(R u6 Z1920 6),Z2857,(R Z3971 u56 56)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4081,(R u7 Z296 7),(R u7 Z296 7)⟩,(R (R (R Z1292 u25 25) u28 28) u58 58),Z2257,Z3335⟩,⟨(R (R Z550 u28 28) u44 44),(R u32 Z1493 32),Z2427,Z3602⟩,⟨(R u48 Z746 48),Z1752,Z2739,Z3823⟩,⟨Z1002,(R u7 Z1962 7),(R u121 Z2943 121),Z3994⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4118,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R (R Z1345 u25 25) u28 28) u59 59),Z2306,Z3385⟩,⟨Z579,(R u32 Z1540 32),(R u121 Z2525 121),Z3653⟩,⟨(R u50 Z858 50),Z1799,(R u126 Z2794 126),Z3871⟩,⟨(R u6 Z1076 6),Z2005,(R (R Z3101 u122 122) u123 123),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4043,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1139 71),(R (R (R Z2138 u41 41) u44 44) u58 58),(R u61 Z3226 61)⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z4159,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,Z1416,Z2360,Z3443⟩,⟨(R u70 Z668 70),(R u32 Z1601 32),Z2639,Z3724⟩,⟨Z923,Z1851,Z2841,Z3940⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4065,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1193,(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R Z3315 u96 96) u112 112)⟩,⟨Z506,Z1471,(R u48 Z2390 48),Z3563⟩,⟨(R u71 Z717 71),Z1693,(R Z2694 u114 114),Z3783⟩,⟨(R (R Z977 u28 28) u52 52),(R u6 Z1925 6),Z2890,Z3980⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4087,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1298,Z2264,Z3351⟩,⟨Z556,(R u126 Z1514 126),(R Z2432 u112 112),Z3614⟩,⟨(R u48 (R u32 Z758 32) 48),(R Z1769 u33 33),(R Z2751 u125 125),Z3854⟩,⟨Z1032,(R u7 Z1976 7),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3998⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),Z4123,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1353,Z2313,Z3410⟩,⟨Z609,Z1552,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3670⟩,⟨Z882,Z1812,Z2818,Z3883⟩,⟨(R u70 Z1091 70),(R Z2034 u56 56),(R u61 (R u57 Z3117 57) 61),Z4021⟩⟩⟩,⟨⟨⟨⟨Z161,Z4048,Z161,Z161⟩,(R u71 Z1148 71),Z2145,Z3245⟩,⟨⟨Z477,Z4166,Z477,Z477⟩,(R Z1423 u96 96),(R u126 Z2365 126),Z3491⟩,⟨(R u70 Z676 70),(R (R u32 (R Z1612 u28 28) 32) u64 64),(R Z2645 u123 123),Z3754⟩,⟨Z942,Z1886,Z2846,Z3949⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4071,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1213 u96 96),Z2209,Z3320⟩,⟨(R (R Z521 u67 67) u73 73),(R Z1479 u125 125),Z2401,Z3569⟩,⟨(R u71 Z726 71),(R Z1715 u33 33),(R Z2699 u114 114),Z3789⟩,⟨Z991,(R u70 Z1944 70),Z2903,Z3984⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4104,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1317 u122 122),(R Z2271 u112 112),Z3372⟩,⟨Z563,(R u126 Z1526 126),(R u48 Z2444 48),Z3620⟩,⟨(R u1 Z795 1),Z1777,(R u50 Z2760 50),Z3861⟩,⟨(R (R Z1051 u69 69) u81 81),(R u71 Z1993 71),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4006⟩⟩,⟨⟨⟨Z428,Z4129,Z428,Z428⟩,(R Z1370 u123 123),(R Z2326 u125 125),Z3417⟩,⟨(R (R Z628 u69 69) u73 73),Z1573,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3696⟩,⟨Z898,(R (R Z1825 u44 44) u52 52),Z2823,Z3905⟩,⟨(R u70 Z1099 70),(R Z2059 u112 112),(R u61 (R u57 Z3124 57) 61),Z4027⟩⟩⟩,⟨⟨⟨⟨Z187,Z4053,Z187,Z187⟩,(R u71 Z1155 71),(R Z2166 u122 122),(R (R Z3258 u123 123) u125 125)⟩,⟨Z484,Z1456,Z2382,Z3508⟩,⟨Z686,(R u97 (R u65 Z1675 65) 97),Z2680,Z3760⟩,⟨Z951,(R u97 Z1895 97),Z2853,Z3959⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4076,(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R Z1263 u73 73) u81 81),(R Z2222 u123 123),Z3327⟩,⟨(R (R Z526 u67 67) u73 73),(R u32 Z1483 32),Z2421,Z3575⟩,⟨(R u71 Z732 71),Z1730,Z2727,Z3811⟩,⟨Z998,(R u70 Z1950 70),Z2909,Z3988⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4112,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1321 u122 122),Z2276,Z3378⟩,⟨Z574,(R u32 Z1536 32),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3644⟩,⟨Z850,(R u97 Z1784 97),Z2783,Z3865⟩,⟨(R u6 Z1069 6),(R u71 Z2000 71),Z3097,Z4010⟩⟩,⟨⟨⟨Z437,(R Z4136 u56 56),Z437,Z437⟩,(R Z1374 u123 123),(R u48 Z2330 48),Z3427⟩,⟨(R u6 Z648 6),Z1579,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3712⟩,⟨Z905,Z1835,Z2833,Z3915⟩,⟨Z1105,(R u121 Z2093 121),(R u126 Z3200 126),Z4032⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
